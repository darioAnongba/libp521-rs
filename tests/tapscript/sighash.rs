//! Test-only P-521 BIP 342 extension. Key version 0x04 is specified by
//! bip-p521-tapscript independently of the wallet protocol draft.
use bitcoin::{
    Script, TapLeafHash, TapSighash, TapSighashType, Transaction, TxOut,
    hashes::{Hash, HashEngine},
    sighash::{Annex, Prevouts, SighashCache},
    taproot::LeafVersion,
};

pub struct Spend<'a> {
    pub tx: &'a Transaction,
    pub prev: &'a [TxOut],
    pub input: usize,
    pub script: &'a Script,
    pub annex: Option<&'a [u8]>,
}

impl Spend<'_> {
    pub fn sighash(
        &self,
        version: u8,
        pos: u32,
        ty: TapSighashType,
    ) -> Result<TapSighash, &'static str> {
        let Self {
            tx,
            prev,
            input,
            script,
            annex,
        } = *self;
        let leaf = TapLeafHash::from_script(script, LeafVersion::TapScript);
        let mut data = Vec::new();
        SighashCache::new(tx)
            .taproot_encode_signing_data_to(
                &mut data,
                input,
                &Prevouts::All(prev),
                annex.map(|a| Annex::new(a).unwrap()),
                Some((leaf, pos)),
                ty,
            )
            .map_err(|_| "invalid sighash arguments")?;
        // Validate the complete BIP 342 extension emitted by this rust-bitcoin
        // release before constructing the proposal's extension.
        let (base, suffix) = data.split_at(data.len() - 37);
        assert_eq!(&suffix[..32], leaf.as_byte_array());
        assert_eq!(suffix[32], 0);
        assert_eq!(suffix[33..], pos.to_le_bytes());
        let mut h = TapSighash::engine();
        h.input(base);
        h.input(leaf.as_byte_array());
        h.input(&[version]);
        h.input(&pos.to_le_bytes());
        Ok(TapSighash::from_engine(h))
    }
}
