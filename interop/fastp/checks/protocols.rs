// Shared bare-metal and zero-import WebAssembly checks. Never use fixture
// entropy in an application. The two outputs come from pinned Lean vectors.
use super::{
    ADAPTED, COMBINED,
    fixture::{fresh, number},
};
use hashstone_fastp::{
    Extra, PublicKey, SigningKey, Work,
    adaptor::AdaptorSecret,
    musig2::{Roster, Session},
};

#[inline(never)]
pub fn run(c: &Extra<'_, 66>, w: &mut Work, mark: impl Fn(u32)) {
    let keys = [3, 5].map(|i| SigningKey::from_bytes(&number::<66>(i)).unwrap());
    let pks = keys.each_ref().map(|k| k.public_key(c, w).unwrap());
    let pk = PublicKey::parse(c, w, &pks[0]).unwrap();
    let secret = AdaptorSecret::from_bytes(&number::<66>(5)).unwrap();
    let point = PublicKey::parse(c, w, &pks[1]).unwrap();
    let message = b"libp521";
    mark(11);
    let pre = keys[0].pre_sign(c, w, message, &point, &number(4)).unwrap();
    mark(12);
    let signed = pre.adapt(c, w, &pk, message, &point, &secret).unwrap();
    mark(13);
    assert!(&signed == ADAPTED);
    let got = pre.extract(c, w, &pk, message, &point, &signed).unwrap();
    assert!(got.as_bytes() == secret.as_bytes());
    let roster = Roster::new(c, w, pks).unwrap();
    let msg = number(1);
    mark(14);
    let sessions = [0, 1].map(|i| {
        roster
            .start(c, w, &keys[i], msg, &mut fresh(8 + i as u8))
            .unwrap()
    });
    let pairs = sessions.each_ref().map(Session::public_nonce);
    let shares = sessions.map(|s| s.sign(c, w, &pairs).unwrap());
    let sig = roster.combine(c, w, &msg, &pairs, &shares).unwrap();
    mark(15);
    assert!(&sig == COMBINED);
    mark(16);
}
