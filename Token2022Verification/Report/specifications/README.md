# Protocol specifications

The documents in this directory are the published mathematical specifications used to define the algebraic checks of the sigma verifiers.
The copies preserve the original PDF bytes.
The documents were retrieved from `anza-xyz/agave` at revision `b4368042`, before removal of the documentation tree.
The [report provenance](../provenance.json) records the SHA-256 and Git blob identity of each copy.
The upstream documents are distributed under the [Apache 2.0 license](../../../LICENSE).

The following table relates the documents to the assessed protocols:

| Document | Subject |
| --- | --- |
| [Public-key proof](pubkey_proof.pdf) | Public-key validity. |
| [Zero proof](zero_proof.pdf) | Zero-ciphertext verification. |
| [Ciphertext–commitment equality](ciphertext_commitment_equality.pdf) | Equality of the value in a ciphertext and a commitment. |
| [Ciphertext–ciphertext equality](ciphertext_ciphertext_equality.pdf) | Equality of the values in two ciphertexts. |
| [Ciphertext validity](ciphertext_validity.pdf) | Grouped validity with two or three handles, used by the batched verifiers after combining instances. |
| [Percentage with cap](percentage_with_cap.pdf) | The maximum/equality OR-composition. |
| [Twisted ElGamal](twisted_elgamal.pdf) | The encryption scheme and notation underlying these protocols. |

The [verifier-correctness chapter](../verifier-correctness.md#documented-equations) states the equations used in the proofs.
