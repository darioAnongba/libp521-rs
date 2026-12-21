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
// TestHDTranscript layout. Only warm workloads supply a packed parent.
// Fingerprint hashing is always inside the measured call.
type parent struct {
	key    *bip32.ExtendedKey
	packed []byte
}

func (p parent) child(index uint32) [146]byte {
	return p.envelope(must(p.key.Derive(index)), index, 1)
}

func (p parent) envelope(child *bip32.ExtendedKey, index uint32, depth byte) [146]byte {
	if p.packed == nil {
		// Derive doesn't expose the point it computes for normal children.
		p.packed = must(p.key.ECPubKey()).SerializePacked()
	}
	id := curve.ShakeProfile().Expand(32, "hd/id", p.packed)
	out := [146]byte{'P', '5', '2', '1', 4, 1, 0, depth}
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

var coldPath = [...]uint32{42}
var walletPath = [...]uint32{
	bip32.HardenedKeyStart + 84, bip32.HardenedKeyStart, bip32.HardenedKeyStart, 0, 42,
}

// The pinned ExtendedKey contains just key bytes and a chain code. Copy
// the master by value and start each walk without a cached parent point.
func walk(root bip32.ExtendedKey, indices []uint32, out [][146]byte) {
	key := &root
	for i, index := range indices {
		child := must(key.Derive(index))
		out[i] = parent{key: key}.envelope(child, index, byte(i+1))
		key = child
	}
}

func (p parent) siblings() [100][146]byte {
	var out [100][146]byte
	for i := range out {
		child := must(p.key.Derive(uint32(i)))
		out[i] = p.envelope(must(child.Neuter()), uint32(i), 1)
	}
	return out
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
	for _, field := range [][]byte{sig, w.presign(), normal[:], hard[:], watch[:]} {
		record = append(record, field...)
	}
	var cold [len(coldPath)][146]byte
	var path [len(walletPath)][146]byte
	walk(*w.root, coldPath[:], cold[:])
	walk(*w.root, walletPath[:], path[:])
	siblings := private.siblings()
	for _, nodes := range [][][146]byte{cold[:], path[:], siblings[:]} {
		for _, node := range nodes {
			record = append(record, node[:]...)
		}
	}
	record = append(record, joint...)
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
	b.Run("hd/cold-private", func(b *testing.B) {
		var out [len(coldPath)][146]byte
		for b.Loop() {
			walk(*w.root, coldPath[:], out[:])
		}
	})
	b.Run("hd/path-5", func(b *testing.B) {
		var out [len(walletPath)][146]byte
		for b.Loop() {
			walk(*w.root, walletPath[:], out[:])
		}
	})
	b.Run("hd/siblings-100", func(b *testing.B) {
		for b.Loop() {
			private.siblings()
		}
	})
}
