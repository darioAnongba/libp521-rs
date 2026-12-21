// Compiled only inside a temporary copy of the pinned draft 4 module.
package main

import (
	"encoding/binary"
	"os"
	"testing"

	p521 "github.com/roasbeef/libp521"
	"github.com/roasbeef/libp521/bip32"
	"github.com/roasbeef/libp521/internal/curve"
	"github.com/roasbeef/libp521/schnorr"
)

const hardened = bip32.HardenedKeyStart + 42

// The pinned Go API exposes Derive but no envelope exporter. Match its
// TestHDTranscript layout for depth one. Start with the same warm parent
// point as Rust, and compute the fingerprint inside each measured call.
type parent struct {
	key    *bip32.ExtendedKey
	packed []byte
}

func (p parent) child(index uint32) [146]byte {
	child := must(p.key.Derive(index))
	id := curve.ShakeProfile().Expand(32, "hd/id", p.packed)
	out := [146]byte{'P', '5', '2', '1', 4, 1, 0, 1}
	copy(out[8:12], id[:4])
	binary.BigEndian.PutUint32(out[12:16], index)
	copy(out[16:80], child.ChainCode())
	if child.IsPrivate() {
		copy(out[80:], must(child.ECPrivKey()).Serialize())
	} else {
		out[6] = 1
		copy(out[80:], must(child.ECPubKey()).SerializePacked())
	}
	return out
}

func (w *wallet) parents() (parent, parent) {
	packed := w.pk.SerializePacked()
	return parent{w.root, packed}, parent{must(w.root.Neuter()), packed}
}

// One temporary record, read by interop/c/bench.rs before timing. Never
// store benchmark outputs as expected vectors or print private envelopes.
func TestWallet(t *testing.T) {
	w := newWallet()
	private, public := w.parents()
	normal, hard, watch := private.child(42), private.child(hardened), public.child(42)
	sig, joint := w.sign(), w.round()
	check := func(raw []byte, key *p521.PublicKey) {
		t.Helper()
		if !must(schnorr.ParseSignature(raw)).Verify(w.msg[:], key) {
			t.Fatal("invalid signature")
		}
		bad := append([]byte(nil), raw...)
		bad[len(bad)-1] ^= 1
		if parsed, err := schnorr.ParseSignature(bad); err == nil && parsed.Verify(w.msg[:], key) {
			t.Fatal("accepted changed response")
		}
	}
	check(sig, w.pk)
	check(joint, must(w.alice.CombinedKey()))
	var record []byte
	for _, field := range [][]byte{sig, w.presign(), normal[:], hard[:], watch[:], joint} {
		record = append(record, field...)
	}
	if err := os.WriteFile(os.Getenv("P521_GO_RECORD"), record, 0600); err != nil {
		t.Fatal(err)
	}
}

func BenchmarkWallet(b *testing.B) {
	w := newWallet()
	w.protocols(b)
	private, public := w.parents()
	b.Run("hd/node-normal-private", func(b *testing.B) {
		for b.Loop() {
			private.child(42)
		}
	})
	b.Run("hd/node-hardened-private", func(b *testing.B) {
		for b.Loop() {
			private.child(hardened)
		}
	})
	b.Run("hd/node-normal-public", func(b *testing.B) {
		for b.Loop() {
			public.child(42)
		}
	})
}
