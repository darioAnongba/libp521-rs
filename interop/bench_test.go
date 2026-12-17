// Match the public operations and inputs in benches/protocols.rs.
package main

import (
	"bytes"
	"crypto/rand"
	"testing"

	p521 "github.com/roasbeef/libp521"
	"github.com/roasbeef/libp521/bip32"
	"github.com/roasbeef/libp521/schnorr"
	"github.com/roasbeef/libp521/schnorr/musig2"
)

func BenchmarkProtocols(b *testing.B) {
	root := must(bip32.NewMaster(bytes.Repeat([]byte{42}, 32)))
	a := must(root.ECPrivKey())
	other := must(must(root.Derive(1)).ECPrivKey())
	pk := a.PubKey()
	msg := [32]byte(bytes.Repeat([]byte{7}, 32))
	sig := must(schnorr.Sign(a, msg[:])).Serialize()
	b.Run("schnorr/sign+self-verify", func(b *testing.B) {
		for b.Loop() {
			must(schnorr.Sign(a, msg[:]))
		}
	})
	b.Run("schnorr/verify", func(b *testing.B) {
		for b.Loop() {
			if !must(schnorr.ParseSignature(sig)).Verify(msg[:], pk) {
				b.Fatal("verify")
			}
		}
	})
	b.Run("hd/normal-private", func(b *testing.B) {
		for b.Loop() {
			must(root.Derive(42))
		}
	})
	b.Run("hd/hardened-private", func(b *testing.B) {
		for b.Loop() {
			must(root.Derive(bip32.HardenedKeyStart + 42))
		}
	})
	point := must(p521.ParsePrivateKey(bytes.Repeat([]byte{1}, 66))).PubKey()
	b.Run("adaptor/pre-sign", func(b *testing.B) {
		for b.Loop() {
			must(schnorr.PreSign(a, msg[:], point))
		}
	})
	var items [8]schnorr.BatchItem
	var raw [8][]byte
	for i := range items {
		m := bytes.Repeat([]byte{byte(i)}, 32)
		items[i] = schnorr.BatchItem{PubKey: pk, Message: m}
		raw[i] = must(schnorr.Sign(a, m)).Serialize()
	}
	b.Run("batch/verify-8", func(b *testing.B) {
		for b.Loop() {
			for i := range items {
				items[i].Signature = must(schnorr.ParseSignature(raw[i]))
			}
			if !must(schnorr.BatchVerify(items[:], rand.Reader)) {
				b.Fatal("batch")
			}
		}
	})
	roster := musig2.WithKnownSigners([]*p521.PublicKey{pk, other.PubKey()})
	alice := must(musig2.NewContext(a, false, roster))
	bob := must(musig2.NewContext(other, false, roster))
	b.Run("musig2/two-party-round", func(b *testing.B) {
		for b.Loop() {
			x := must(alice.NewSession(musig2.WithMessage(msg), musig2.WithNonceReader(rand.Reader)))
			y := must(bob.NewSession(musig2.WithMessage(msg), musig2.WithNonceReader(rand.Reader)))
			must(x.RegisterPubNonce(y.PublicNonce()))
			must(y.RegisterPubNonce(x.PublicNonce()))
			must(x.Sign(msg))
			if !must(x.CombineSig(must(y.Sign(msg)))) || x.FinalSig() == nil {
				b.Fatal("combine")
			}
		}
	})
}
