// Shared synthetic inputs for the standalone Go and three-way benchmarks.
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

type wallet struct {
	root        *bip32.ExtendedKey
	key         *p521.PrivateKey
	pk, adaptor *p521.PublicKey
	msg         [32]byte
	alice, bob  *musig2.Context
}

func newWallet() wallet {
	root := must(bip32.NewMaster(bytes.Repeat([]byte{42}, 32)))
	a := must(root.ECPrivKey())
	other := must(must(root.Derive(1)).ECPrivKey())
	pk := a.PubKey()
	roster := musig2.WithKnownSigners([]*p521.PublicKey{pk, other.PubKey()})
	return wallet{
		root: root, key: a, pk: pk,
		adaptor: must(p521.ParsePrivateKey(bytes.Repeat([]byte{1}, 66))).PubKey(),
		msg:     [32]byte(bytes.Repeat([]byte{7}, 32)),
		alice:   must(musig2.NewContext(a, false, roster)),
		bob:     must(musig2.NewContext(other, false, roster)),
	}
}

func (w *wallet) sign() []byte {
	return must(schnorr.Sign(w.key, w.msg[:])).Serialize()
}

func (w *wallet) presign() []byte {
	return must(schnorr.PreSign(w.key, w.msg[:], w.adaptor)).Serialize()
}

func (w *wallet) round() []byte {
	x := must(w.alice.NewSession(musig2.WithMessage(w.msg), musig2.WithNonceReader(rand.Reader)))
	y := must(w.bob.NewSession(musig2.WithMessage(w.msg), musig2.WithNonceReader(rand.Reader)))
	must(x.RegisterPubNonce(y.PublicNonce()))
	must(y.RegisterPubNonce(x.PublicNonce()))
	must(x.Sign(w.msg))
	if !must(x.CombineSig(must(y.Sign(w.msg)))) || x.FinalSig() == nil {
		panic("combine")
	}
	return x.FinalSig().Serialize()
}

func (w *wallet) protocols(b *testing.B) {
	sig := w.sign()
	b.Run("schnorr/sign+self-verify", func(b *testing.B) {
		for b.Loop() {
			w.sign()
		}
	})
	b.Run("schnorr/verify", func(b *testing.B) {
		for b.Loop() {
			if !must(schnorr.ParseSignature(sig)).Verify(w.msg[:], w.pk) {
				b.Fatal("verify")
			}
		}
	})
	b.Run("adaptor/pre-sign", func(b *testing.B) {
		for b.Loop() {
			w.presign()
		}
	})
	var items [8]schnorr.BatchItem
	var raw [8][]byte
	for i := range items {
		m := bytes.Repeat([]byte{byte(i)}, 32)
		items[i] = schnorr.BatchItem{PubKey: w.pk, Message: m}
		raw[i] = must(schnorr.Sign(w.key, m)).Serialize()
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
	b.Run("musig2/two-party-round", func(b *testing.B) {
		for b.Loop() {
			w.round()
		}
	})
}

// The original two-way comparison uses Extended keys without envelopes.
func BenchmarkProtocols(b *testing.B) {
	w := newWallet()
	w.protocols(b)
	b.Run("hd/normal-private", func(b *testing.B) {
		for b.Loop() {
			must(w.root.Derive(42))
		}
	})
	b.Run("hd/hardened-private", func(b *testing.B) {
		for b.Loop() {
			must(w.root.Derive(bip32.HardenedKeyStart + 42))
		}
	})
}
