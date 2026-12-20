use super::{
    HD,
    draft::hd::{HARDENED, Node, identifier},
};
use p521_bitcoin::Error;

fn expected(depth: usize, tag: &str) -> Vec<u8> {
    let (_, value) = HD
        .lines()
        .skip(6 * depth)
        .take(6)
        .filter_map(|line| line.split_once(' '))
        .find(|v| v.0 == tag)
        .unwrap();
    hex::decode(value).unwrap()
}

#[test]
fn checked_envelopes() {
    let root = Node::master(&std::array::from_fn::<_, 64, _>(|n| n as u8)).unwrap();
    let hard = root.child(HARDENED + 7).unwrap();
    let normal = hard.child(42).unwrap();
    let second = normal.child(17).unwrap();
    // The fixture repeats "hd/normal" for m/7'/42 and m/7'/42/17.
    for (depth, (tag, node)) in [
        ("master", &root),
        ("hardened", &hard),
        ("normal", &normal),
        ("normal", &second),
    ]
    .into_iter()
    .enumerate()
    {
        assert_eq!(usize::from(node.depth()), depth);
        let private = node.to_private();
        let public = node.neuter().to_public();
        assert_eq!(
            expected(depth, &format!("hd/{tag}.id")),
            identifier(node.extended().key.public_key())
        );
        assert_eq!(expected(depth, &format!("hd/{tag}.private")), *private);
        assert_eq!(expected(depth, &format!("hd/{tag}.public")), public);
        assert_eq!(
            Node::from_private(&private).unwrap().neuter().to_public(),
            public
        );
        assert_eq!(Node::from_public(&public).unwrap().to_public(), public);
        assert!(matches!(Node::from_public(&private), Err(Error::Envelope)));
        assert!(matches!(Node::from_private(&public), Err(Error::Envelope)));
    }
    let watch = Node::from_public(&hard.neuter().to_public()).unwrap();
    assert_eq!(watch.index(), HARDENED + 7);
    assert_eq!(watch.depth(), 1);
    assert_eq!(
        watch.child(42).unwrap().to_public(),
        normal.neuter().to_public()
    );
    assert_eq!(
        watch.child(42).unwrap().child(17).unwrap().to_public(),
        second.neuter().to_public()
    );
    assert!(matches!(watch.child(HARDENED), Err(Error::Hardened)));
}

#[test]
fn reject_bad_metadata_and_overflow() {
    let root = Node::master(&[42; 32]).unwrap();
    let mut public = root.neuter().to_public();
    for i in (0..7).chain(8..16) {
        let mut bad = public;
        bad[i] ^= 1;
        assert!(matches!(Node::from_public(&bad), Err(Error::Envelope)));
    }
    public[7] = 255;
    let last = Node::from_public(&public).unwrap();
    assert_eq!(last.parent_fingerprint(), [0; 4]);
    assert!(matches!(last.child(0), Err(Error::Depth)));
    public[80] |= 2;
    assert!(matches!(Node::from_public(&public), Err(Error::Point)));
    let mut secret = root.to_private();
    secret[7] = 255;
    assert!(matches!(
        Node::from_private(&secret).unwrap().child(0),
        Err(Error::Depth)
    ));
    secret[80..].fill(0);
    assert!(matches!(Node::from_private(&secret), Err(Error::Scalar)));
}

#[test]
fn envelope_chain_and_key_are_independent() {
    let root = Node::master(&[9; 32]).unwrap().child(HARDENED).unwrap();
    let original = root.to_private();
    let mut changed = original.clone();
    changed[16..80].fill(0xff);
    let other = Node::from_private(&changed).unwrap();
    assert_eq!(*other.to_private(), *changed);
    let public = other.neuter().to_public();
    let expected = root.neuter().to_public();
    assert_eq!(public[..16], expected[..16]);
    assert_eq!(public[16..80], [0xff; 64]);
    assert_eq!(public[80..], expected[80..]);
    assert_ne!(
        root.child(0).unwrap().neuter().to_public(),
        other.child(0).unwrap().neuter().to_public()
    );
    // A valid chain code cannot make a non-canonical secret scalar valid.
    changed[80] = 2;
    assert!(matches!(Node::from_private(&changed), Err(Error::Scalar)));
    changed[6] = 1;
    assert!(matches!(Node::from_private(&changed), Err(Error::Envelope)));
}
