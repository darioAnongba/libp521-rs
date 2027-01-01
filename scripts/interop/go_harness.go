package main

import (
	"bufio"
	"bytes"
	"encoding/hex"
	"fmt"
	"os"
	"os/exec"
	"strings"

	"github.com/roasbeef/libp521"
	"github.com/roasbeef/libp521/bip32"
	"github.com/roasbeef/libp521/schnorr"
	"github.com/roasbeef/libp521/schnorr/musig2"
)

type rustDriver struct {
	cmd    *exec.Cmd
	in     *bufio.Writer
	out    *bufio.Scanner
}

func startDriver(bin string) (*rustDriver, error) {
	cmd := exec.Command(bin)
	stdin, err := cmd.StdinPipe()
	if err != nil {
		return nil, err
	}
	stdout, err := cmd.StdoutPipe()
	if err != nil {
		return nil, err
	}
	cmd.Stderr = os.Stderr
	if err := cmd.Start(); err != nil {
		return nil, err
	}
	sc := bufio.NewScanner(stdout)
	sc.Buffer(make([]byte, 64*1024), 1024*1024)
	return &rustDriver{cmd: cmd, in: bufio.NewWriter(stdin), out: sc}, nil
}

func (d *rustDriver) call(line string) string {
	if _, err := fmt.Fprintln(d.in, line); err != nil {
		panic(err)
	}
	if err := d.in.Flush(); err != nil {
		panic(err)
	}
	if !d.out.Scan() {
		panic(fmt.Sprintf("driver EOF on %q: %v", line, d.out.Err()))
	}
	return strings.TrimSpace(d.out.Text())
}

func (d *rustDriver) close() {
	_, _ = fmt.Fprintln(d.in, "quit")
	_ = d.in.Flush()
	_ = d.cmd.Wait()
}

func mustHex(b []byte) string { return hex.EncodeToString(b) }

func mustDecode(s string) []byte {
	b, err := hex.DecodeString(s)
	if err != nil {
		panic(err)
	}
	return b
}

func makeRawScalar(seed byte) [66]byte {
	var raw [66]byte
	raw[0] = seed & 1
	for i := 1; i < 66; i++ {
		raw[i] = byte(int(seed)*31 + i*17 + 3)
	}
	return raw
}

func main() {
	if len(os.Args) != 2 {
		fmt.Fprintf(os.Stderr, "usage: %s <rust-driver-bin>\n", os.Args[0])
		os.Exit(1)
	}
	drv, err := startDriver(os.Args[1])
	if err != nil {
		panic(err)
	}
	defer drv.close()

	// 1. Core Schnorr bidirectional check (xSHA256 + cSHAKE128 + Batch).
	var batchGo []schnorr.BatchItem
	var batchRust [][3]string
	for i := 0; i < 16; i++ {
		raw := makeRawScalar(byte(i + 1))
		sk, err := p521.ParsePrivateKey(raw[:])
		if err != nil {
			panic(err)
		}
		skTyped := schnorr.SerializePrivateKey(sk)
		pkGo := schnorr.SerializePubKey(sk.PubKey())
		var aux [32]byte
		for j := range aux {
			aux[j] = byte(i*19 + j*7)
		}
		msg := []byte(fmt.Sprintf("go-rust-interop-message-%d", i))
		if i == 0 {
			msg = nil
		}
		msgHex := "-"
		if len(msg) > 0 {
			msgHex = mustHex(msg)
		}

		for _, tc := range []struct {
			name string
			opts []schnorr.SignOption
		}{
			{"xSHA256", []schnorr.SignOption{schnorr.CustomNonce(aux)}},
			{"cSHAKE128", []schnorr.SignOption{schnorr.CustomNonce(aux), schnorr.WithCSHAKE128()}},
		} {
			sigGo, err := schnorr.Sign(sk, msg, tc.opts...)
			if err != nil {
				panic(err)
			}
			res := strings.Fields(drv.call(fmt.Sprintf("sign %s %s %s %s", tc.name, mustHex(skTyped), mustHex(aux[:]), msgHex)))
			if len(res) != 3 || res[0] != "OK" {
				panic(fmt.Sprintf("Rust sign failed (%s #%d): %v", tc.name, i, res))
			}
			if res[1] != mustHex(pkGo) {
				panic(fmt.Sprintf("pk mismatch at #%d", i))
			}
			if res[2] != mustHex(sigGo.Serialize()) {
				panic(fmt.Sprintf("sig mismatch (%s #%d)", tc.name, i))
			}
			parsedSig, err := schnorr.ParseSignature(mustDecode(res[2]))
			if err != nil || !parsedSig.Verify(msg, sk.PubKey()) {
				panic(fmt.Sprintf("Go rejected Rust sig (%s #%d)", tc.name, i))
			}
			if drv.call(fmt.Sprintf("verify %s %s %s", mustHex(pkGo), msgHex, mustHex(sigGo.Serialize()))) != "OK" {
				panic(fmt.Sprintf("Rust rejected Go sig (%s #%d)", tc.name, i))
			}
			batchGo = append(batchGo, schnorr.BatchItem{PubKey: sk.PubKey(), Message: msg, Signature: parsedSig})
			batchRust = append(batchRust, [3]string{mustHex(pkGo), msgHex, mustHex(sigGo.Serialize())})
		}
	}
	ok, err := schnorr.BatchVerify(batchGo, nil)
	if err != nil || !ok {
		panic(fmt.Sprintf("Go BatchVerify failed: ok=%v err=%v", ok, err))
	}
	fmt.Fprintf(drv.in, "batch %d\n", len(batchRust))
	for _, item := range batchRust {
		fmt.Fprintf(drv.in, "%s %s %s\n", item[0], item[1], item[2])
	}
	_ = drv.in.Flush()
	if !drv.out.Scan() || strings.TrimSpace(drv.out.Text()) != "OK" {
		panic("Rust BatchVerifier failed on Go signatures")
	}

	// 2. Experimental Adaptor signatures (Go <-> Rust byte-for-byte).
	{
		skRaw := makeRawScalar(11)
		tRaw := makeRawScalar(22)
		sk, _ := p521.ParsePrivateKey(skRaw[:])
		tSec, _ := p521.ParsePrivateKey(tRaw[:])
		var aux [32]byte
		for j := range aux {
			aux[j] = byte(j * 5)
		}
		msg := []byte("adaptor-go-rust")
		preGo, err := schnorr.PreSign(sk, msg, tSec.PubKey(), schnorr.CustomNonce(aux))
		if err != nil {
			panic(err)
		}
		sigGo, err := preGo.AdaptVerified(tSec, msg, sk.PubKey(), tSec.PubKey())
		if err != nil {
			panic(err)
		}
		extGo, err := preGo.Extract(sigGo, tSec.PubKey())
		if err != nil {
			panic(err)
		}
		res := strings.Fields(drv.call(fmt.Sprintf("adaptor %s %s %s %s", mustHex(skRaw[:]), mustHex(tRaw[:]), mustHex(aux[:]), mustHex(msg))))
		if len(res) != 6 || res[0] != "OK" {
			panic(fmt.Sprintf("Rust adaptor failed: %v", res))
		}
		if res[3] != mustHex(preGo.Serialize()) || res[4] != mustHex(sigGo.Serialize()) || res[5] != mustHex(extGo.Serialize()) {
			panic("adaptor Go <-> Rust mismatch")
		}
	}

	// 3. Experimental HD derivation (Go <-> Rust byte-for-byte).
	{
		seed := bytes.Repeat([]byte{0x42}, 32)
		mGo, err := bip32.NewMaster(seed)
		if err != nil {
			panic(err)
		}
		hIdx := bip32.HardenedKeyStart + 7
		nIdx := uint32(42)
		c1Go, err := mGo.Derive(hIdx)
		if err != nil {
			panic(err)
		}
		c2Go, err := c1Go.Derive(nIdx)
		if err != nil {
			panic(err)
		}
		n1Go, err := c1Go.Neuter()
		if err != nil {
			panic(err)
		}
		p2Go, err := n1Go.Derive(nIdx)
		if err != nil {
			panic(err)
		}
		mPriv, _ := mGo.ECPrivKey()
		c1Priv, _ := c1Go.ECPrivKey()
		c2Priv, _ := c2Go.ECPrivKey()
		p2Pub, _ := p2Go.ECPubKey()
		res := strings.Fields(drv.call(fmt.Sprintf("hd %s %d %d", mustHex(seed), hIdx, nIdx)))
		if len(res) != 8 || res[0] != "OK" {
			panic(fmt.Sprintf("Rust hd failed: %v", res))
		}
		if res[1] != mustHex(mPriv.Serialize()) ||
			res[2] != mustHex(mGo.ChainCode()) ||
			res[3] != mustHex(c1Priv.Serialize()) ||
			res[4] != mustHex(c1Go.ChainCode()) ||
			res[5] != mustHex(c2Priv.Serialize()) ||
			res[6] != mustHex(c2Go.ChainCode()) ||
			res[7] != mustHex(schnorr.SerializePubKey(p2Pub)) {
			panic("HD Go <-> Rust mismatch")
		}
	}

	// 4. Experimental MuSig2 (plain + tweaked, Go <-> Rust byte-for-byte).
	for _, tweaked := range []bool{false, true} {
		sk1Raw := makeRawScalar(31)
		sk2Raw := makeRawScalar(43)
		sk1, _ := p521.ParsePrivateKey(sk1Raw[:])
		sk2, _ := p521.ParsePrivateKey(sk2Raw[:])
		var msg [32]byte
		var f1, f2 [32]byte
		for j := 0; j < 32; j++ {
			msg[j] = byte(j + 1)
			f1[j] = byte(0xa0 + j)
			f2[j] = byte(0x50 + j)
		}
		opts := []musig2.ContextOption{musig2.WithKnownSigners([]*p521.PublicKey{sk1.PubKey(), sk2.PubKey()})}
		tweakHex := "-"
		if tweaked {
			tw := makeRawScalar(7)
			opts = append(opts, musig2.WithTweaks(tw))
			tweakHex = mustHex(tw[:])
		}
		ctx1, err := musig2.NewContext(sk1, false, opts...)
		if err != nil {
			panic(err)
		}
		ctx2, err := musig2.NewContext(sk2, false, opts...)
		if err != nil {
			panic(err)
		}
		s1, err := ctx1.NewSession(musig2.WithMessage(msg), musig2.WithNonceReader(bytes.NewReader(f1[:])))
		if err != nil {
			panic(err)
		}
		s2, err := ctx2.NewSession(musig2.WithMessage(msg), musig2.WithNonceReader(bytes.NewReader(f2[:])))
		if err != nil {
			panic(err)
		}
		n1 := s1.PublicNonce()
		n2 := s2.PublicNonce()
		if _, err := s1.RegisterPubNonce(n2); err != nil {
			panic(err)
		}
		if _, err := s2.RegisterPubNonce(n1); err != nil {
			panic(err)
		}
		p1, err := s1.Sign(msg)
		if err != nil {
			panic(err)
		}
		p2, err := s2.Sign(msg)
		if err != nil {
			panic(err)
		}
		if _, err := s1.CombineSig(p2); err != nil {
			panic(err)
		}
		if _, err := s2.CombineSig(p1); err != nil {
			panic(err)
		}
		combKey, _ := ctx1.CombinedKey()
		sigGo := s1.FinalSig()

		res := strings.Fields(drv.call(fmt.Sprintf("musig2 %s %s %s %s %s %s",
			mustHex(msg[:]), tweakHex, mustHex(sk1Raw[:]), mustHex(sk2Raw[:]), mustHex(f1[:]), mustHex(f2[:]))))
		if len(res) != 5 || res[0] != "OK" {
			panic(fmt.Sprintf("Rust musig2 failed (tweaked=%v): %v", tweaked, res))
		}
		if res[1] != mustHex(schnorr.SerializePubKey(combKey)) ||
			res[2] != mustHex(n1[:]) ||
			res[3] != mustHex(n2[:]) ||
			res[4] != mustHex(sigGo.Serialize()) {
			panic(fmt.Sprintf("MuSig2 Go <-> Rust mismatch (tweaked=%v)", tweaked))
		}
	}

	fmt.Println("Go Roasbeef/libp521 interop OK: Schnorr (xSHA256/cSHAKE128/Batch-32) + Adaptor + HD + MuSig2 (plain & tweaked).")
}
