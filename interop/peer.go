// Test-only binary peer for tests/go.rs. Input is synthetic. Never use
// with wallet keys: the comparison includes private node material.
package main

import (
	"crypto/rand"
	"encoding/binary"
	"io"
	"os"

	p521 "github.com/roasbeef/libp521"
	"github.com/roasbeef/libp521/bip32"
	"github.com/roasbeef/libp521/schnorr"
	"github.com/roasbeef/libp521/schnorr/musig2"
)

func must[T any](v T, err error) T {
	if err != nil {
		panic(err)
	}
	return v
}

func read(n int) []byte {
	data := make([]byte, n)
	must(io.ReadFull(os.Stdin, data))
	return data
}

func send(fields ...[]byte) {
	for _, field := range fields {
		must(os.Stdout.Write(field))
	}
}

func main() {
	var id [1]byte
	for {
		_, err := io.ReadFull(os.Stdin, id[:])
		if err == io.EOF {
			return
		}
		if err != nil {
			panic(err)
		}
		if id[0] == 254 {
			_, err := schnorr.ParseSignature(read(schnorr.SignatureSize))
			if err == nil {
				send([]byte{1})
			} else {
				send([]byte{0})
			}
		} else if id[0] == 255 {
			parseCandidate()
		} else {
			compare(id[0])
		}
	}
}

// Interpret the same bytes as a point, a private key and a response.
// All-zero R is a valid finite point under the packed profile.
func parseCandidate() {
	data := read(66)
	point, pointErr := p521.ParsePacked(data)
	_, keyErr := p521.ParsePrivateKey(data)
	_, sigErr := schnorr.ParsePreSignature(append(make([]byte, 66), data...))
	var flags byte
	if pointErr == nil {
		flags |= 1
	}
	if keyErr == nil {
		flags |= 2
	}
	if sigErr == nil {
		flags |= 4
	}
	send([]byte{flags})
	if pointErr == nil {
		send(point.SerializePacked(), point.SerializeCompressed())
	}
}

func compare(id byte) {
	seed := read(32 + int(id))
	hard, normal := binary.BigEndian.Uint32(read(4)), binary.BigEndian.Uint32(read(4))
	msg := read(int(binary.BigEndian.Uint16(read(2))))
	aux, digest := [32]byte(read(32)), [32]byte(read(32))
	t := must(p521.ParsePrivateKey(read(66)))
	root := must(bip32.NewMaster(seed))
	parent := must(root.Derive(hard))
	child := must(parent.Derive(normal))
	for _, node := range []*bip32.ExtendedKey{root, parent, child} {
		send(must(node.ECPrivKey()).Serialize(), node.ChainCode())
	}
	watch := must(must(parent.Neuter()).Derive(normal))
	send(must(watch.ECPubKey()).SerializePacked(), watch.ChainCode())

	a, b := must(child.ECPrivKey()), must(parent.ECPrivKey())
	pub, point := a.PubKey(), t.PubKey()
	sig := must(schnorr.Sign(a, msg, schnorr.CustomNonce(aux)))
	pre := must(schnorr.PreSign(a, msg, point, schnorr.CustomNonce(aux)))
	completed := must(pre.AdaptVerified(t, msg, pub, point))
	send(sig.Serialize(), pre.Serialize(), completed.Serialize(), must(pre.Extract(completed, point)).Serialize())
	items := []schnorr.BatchItem{{PubKey: pub, Message: msg, Signature: sig}, {PubKey: pub, Message: msg, Signature: completed}}
	if !must(schnorr.BatchVerify(items, rand.Reader)) {
		panic("valid batch rejected")
	}
	items[0].Message = append([]byte{1}, msg...)
	if must(schnorr.BatchVerify(items, rand.Reader)) {
		panic("invalid batch accepted")
	}

	// Rust signs for a. Go signs for b. Neither side receives the other
	// signer's secret nonces. Rotate through all nine pairs of modes.
	opts := []musig2.ContextOption{musig2.WithKnownSigners([]*p521.PublicKey{pub, b.PubKey()})}
	if id%2 == 1 {
		opts = append(opts, musig2.WithTweaks([66]byte{65: id}, [66]byte{65: 17}))
	}
	ctx := must(musig2.NewContext(b, id%4 >= 2, opts...))
	send(must(ctx.CombinedKey()).SerializePacked())
	var s *musig2.Session
	switch id / 3 % 3 {
	case 0:
		s = must(ctx.NewSession(musig2.WithNonceReader(rand.Reader), musig2.WithMessage(digest)))
	case 1:
		s = must(ctx.NewSession(musig2.WithNonceReader(rand.Reader)))
	case 2:
		pair := must(musig2.GenNonces(b, rand.Reader))
		s = must(ctx.NewSession(musig2.WithPreGeneratedNonce(pair)))
	}
	nonce := s.PublicNonce()
	send(nonce[:])
	must(s.RegisterPubNonce([132]byte(read(132))))
	z := must(s.Sign(digest))
	if err := z.Encode(os.Stdout); err != nil {
		panic(err)
	}
	var peer musig2.PartialSignature
	if err := peer.Decode(os.Stdin); err != nil {
		panic(err)
	}
	if !must(s.CombineSig(&peer)) {
		panic("missing signature")
	}
	send(s.FinalSig().Serialize())
}
