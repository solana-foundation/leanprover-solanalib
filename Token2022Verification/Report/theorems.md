# Theorem statements

The declarations below are proved in the direct Lean development.
Each block reproduces the declaration header through its conclusion, with the source spelling and all written binders.
The linked module supplies the namespace context, definitions and proof term.
The [verification report](README.md) states the meanings of A–D and the conditions used in the results.
The [validation record](validation.md) records the proof audit.

The following table links the results for each verifier:

| Verifier | A | B | C | D |
| --- | --- | --- | --- | --- |
| Public-key validity | [A](#public-key-validity-a) | [B](#public-key-validity-b) | [C](#public-key-validity-c) | [D](#public-key-validity-d) |
| Zero ciphertext | [A](#zero-ciphertext-a) | [B](#zero-ciphertext-b) | [C](#zero-ciphertext-c) | [D](#zero-ciphertext-d) |
| Ciphertext–commitment equality | [A](#ciphertext-commitment-equality-a) | [B](#ciphertext-commitment-equality-b) | [C](#ciphertext-commitment-equality-c) | [D](#ciphertext-commitment-equality-d) |
| Ciphertext–ciphertext equality | [A](#ciphertext-ciphertext-equality-a) | [B](#ciphertext-ciphertext-equality-b) | [C](#ciphertext-ciphertext-equality-c) | [D](#ciphertext-ciphertext-equality-d) |
| Grouped validity with two handles | [A](#grouped-validity-two-a) | [B](#grouped-validity-two-b) | [C](#grouped-validity-two-c) | [D](#grouped-validity-two-d) |
| Grouped validity with three handles | [A](#grouped-validity-three-a) | [B](#grouped-validity-three-b) | [C](#grouped-validity-three-c) | [D](#grouped-validity-three-d) |
| Batched grouped validity with two handles | [A](#batched-grouped-validity-two-a) | [B](#batched-grouped-validity-two-b) | [C](#batched-grouped-validity-two-c) | [D](#batched-grouped-validity-two-d) |
| Batched grouped validity with three handles | [A](#batched-grouped-validity-three-a) | [B](#batched-grouped-validity-three-b) | [C](#batched-grouped-validity-three-c) | [D](#batched-grouped-validity-three-d) |
| Percentage with cap | [A](#percentage-with-cap-a) | [B](#percentage-with-cap-b) | [C](#percentage-with-cap-c) | [D](#percentage-with-cap-d) |

<a id="public-key-validity"></a>

## Public-key validity

<a id="public-key-validity-a"></a>

### A

The theorem [`Solanalib.Math.SolanaZkSdk.PubkeyValidity.verify_direct_pointA`](../Solanalib/Math/SolanaZkSdk/PubkeyDirect.lean#L62) has the following signature:

<!-- statement:public-key-validity-a-1 -->
```lean
theorem verify_direct_pointA (transcript : PubkeyTranscript)
    (H pubkey : RistrettoPoint) (h p : Edwards.RistrettoGroup)
    (proof : PubkeyValidityProof) (state : transcript.State)
    (generatorRep : RistrettoRep H h) (pubkeyRep : RistrettoRep pubkey p)
    (responseValid : proof.z.WF)
    (accepted : (proof.verifyDirect transcript H pubkey state).1 = .ok ()) :
    ∃ (Y : RistrettoPoint) (y : Edwards.RistrettoGroup),
      RistrettoPoint.decompress proof.Y = some Y ∧ RistrettoRep Y y ∧
      y = scalarToField proof.z • h - directChallenge transcript H proof pubkey state • p
```

<a id="public-key-validity-b"></a>

### B

The theorem [`Solanalib.Math.SolanaZkSdk.PubkeyValidity.verify_direct_pointB`](../Solanalib/Math/SolanaZkSdk/PubkeyCompleteness.lean#L76) has the following signature:

<!-- statement:public-key-validity-b-1 -->
```lean
theorem verify_direct_pointB (transcript : PubkeyTranscript)
    (H pubkey Y : RistrettoPoint) (h p y : Edwards.RistrettoGroup)
    (proof : PubkeyValidityProof) (state : transcript.State)
    (generatorRep : RistrettoRep H h) (pubkeyRep : RistrettoRep pubkey p)
    (announcementRep : RistrettoRep Y y) (responseValid : proof.z.WF)
    (nonidentity : pubkey.isIdentity = false)
    (nonzeroEncoding : proof.Y ≠ PubkeyValidityProof.compressedIdentity)
    (decoded : RistrettoPoint.decompress proof.Y = some Y)
    (equation : accepts h p y (directChallenge transcript H proof pubkey state)
      (scalarToField proof.z)) :
    (proof.verifyDirect transcript H pubkey state).1 = .ok ()
```

<a id="public-key-validity-c"></a>

### C

The theorem [`Solanalib.Math.SolanaZkSdk.PubkeyValidity.verify_direct_pointC_key`](../Solanalib/Math/SolanaZkSdk/PubkeyCompleteness.lean#L23) has the following signature:

<!-- statement:public-key-validity-c-1 -->
```lean
theorem verify_direct_pointC_key (transcript : PubkeyTranscript)
    (H pubkey : RistrettoPoint) (proof : PubkeyValidityProof) (state : transcript.State)
    (identity : pubkey.isIdentity = true) :
    proof.verifyDirect transcript H pubkey state =
      (.error ⟨.IdentityPoint⟩,
        PubkeyValidityProof.prepare (PubkeyVerifierBackend.direct transcript H) pubkey state)
```

The theorem [`Solanalib.Math.SolanaZkSdk.PubkeyValidity.verify_direct_pointC_announcement`](../Solanalib/Math/SolanaZkSdk/PubkeyCompleteness.lean#L34) has the following signature:

<!-- statement:public-key-validity-c-2 -->
```lean
theorem verify_direct_pointC_announcement (transcript : PubkeyTranscript)
    (H pubkey : RistrettoPoint) (proof : PubkeyValidityProof) (state : transcript.State)
    (identity : proof.Y = PubkeyValidityProof.compressedIdentity) :
    (proof.verifyDirect transcript H pubkey state).1 ≠ .ok ()
```

<a id="public-key-validity-d"></a>

### D

The theorem [`Solanalib.Math.SolanaZkSdk.PubkeyValidity.honest_accepts_iff`](../Solanalib/Math/SolanaZkSdk/PubkeyCompletenessHonest.lean#L87) has the following signature:

<!-- statement:public-key-validity-d-1 -->
```lean
theorem honest_accepts_iff (transcript : PubkeyTranscript)
    (H pubkey : RistrettoPoint) (h p : Edwards.RistrettoGroup)
    (proof : PubkeyValidityProof) (state : transcript.State) (witness nonce : ZMod L)
    (generatorRep : RistrettoRep H h) (pubkeyRep : RistrettoRep pubkey p)
    (responseValid : proof.z.WF) (keyRelation : R h p witness)
    (announcement : EncodedPoint proof.Y (nonce • h))
    (response : scalarToField proof.z =
      directChallenge transcript H proof pubkey state * witness + nonce)
    (nonzeroGenerator : h ≠ 0) :
    (proof.verifyDirect transcript H pubkey state).1 = .ok () ↔
      witness ≠ 0 ∧ nonce ≠ 0
```

The theorem [`Solanalib.Math.SolanaZkSdk.PubkeyValidity.honest_keypair_accepts_iff`](../Solanalib/Math/SolanaZkSdk/PubkeyCompletenessHonest.lean#L106) has the following signature:

<!-- statement:public-key-validity-d-2 -->
```lean
theorem honest_keypair_accepts_iff (transcript : PubkeyTranscript)
    (H pubkey : RistrettoPoint) (h p : Edwards.RistrettoGroup)
    (proof : PubkeyValidityProof) (state : transcript.State) (secret nonce : ZMod L)
    (generatorRep : RistrettoRep H h) (pubkeyRep : RistrettoRep pubkey p)
    (responseValid : proof.z.WF) (keyRelation : R h p secret⁻¹)
    (announcement : EncodedPoint proof.Y (nonce • h))
    (response : scalarToField proof.z =
      directChallenge transcript H proof pubkey state * secret⁻¹ + nonce)
    (nonzeroGenerator : h ≠ 0) (nonzeroSecret : secret ≠ 0) :
    (proof.verifyDirect transcript H pubkey state).1 = .ok () ↔ nonce ≠ 0
```

<a id="zero-ciphertext"></a>

## Zero ciphertext

<a id="zero-ciphertext-a"></a>

### A

The theorem [`Solanalib.Math.SolanaZkSdk.ZeroCiphertext.verify_direct_pointA`](../Solanalib/Math/SolanaZkSdk/ZeroCiphertextDirect.lean#L117) has the following signature:

<!-- statement:zero-ciphertext-a-1 -->
```lean
theorem verify_direct_pointA (transcript other : SigmaTranscript)
    (proof : ZeroCiphertextProof) (H P C D : RistrettoPoint)
    (h p ct d : Edwards.RistrettoGroup) (state : transcript.State) (otherState : other.State)
    (hH : RistrettoRep H h) (hP : RistrettoRep P p) (hC : RistrettoRep C ct)
    (hD : RistrettoRep D d) (hz : proof.z.WF)
    (sameChallenge : directChallenge transcript proof P C D state =
      directChallenge other proof P C D otherState)
    (distinctWeights : directWeight transcript proof P C D state ≠
      directWeight other proof P C D otherState)
    (accepted : (proof.verifyDirect transcript H P C D state).1 = .ok ())
    (otherAccepted : (proof.verifyDirect other H P C D otherState).1 = .ok ()) :
    ∃ (YP YD : RistrettoPoint) (yp yd : Edwards.RistrettoGroup),
      RistrettoPoint.decompress proof.Y_P = some YP ∧
      RistrettoPoint.decompress proof.Y_D = some YD ∧
      RistrettoRep YP yp ∧ RistrettoRep YD yd ∧
      accepts h p ct d yp yd (directChallenge transcript proof P C D state)
        (scalarToField proof.z)
```

<a id="zero-ciphertext-b"></a>

### B

The theorem [`Solanalib.Math.SolanaZkSdk.ZeroCiphertext.verify_direct_pointB`](../Solanalib/Math/SolanaZkSdk/ZeroCiphertextHonest.lean#L54) has the following signature:

<!-- statement:zero-ciphertext-b-1 -->
```lean
theorem verify_direct_pointB (transcript : SigmaTranscript)
    (proof : ZeroCiphertextProof) (H P C D : RistrettoPoint)
    (h p ct d yp yd : Edwards.RistrettoGroup) (state : transcript.State)
    (hH : RistrettoRep H h) (hP : RistrettoRep P p) (hC : RistrettoRep C ct)
    (hD : RistrettoRep D d) (hz : proof.z.WF)
    (encodedP : EncodedPoint proof.Y_P yp) (encodedD : EncodedPoint proof.Y_D yd)
    (guards : Guards p ct d yp)
    (documented : accepts h p ct d yp yd (directChallenge transcript proof P C D state)
      (scalarToField proof.z)) :
    (proof.verifyDirect transcript H P C D state).1 = .ok ()
```

<a id="zero-ciphertext-c"></a>

### C

The theorem [`Solanalib.Specs.SolanaZkSdk.ZeroCiphertextProof.verify_reject_of_public_identity`](../Solanalib/Specs/SolanaZkSdk/ZeroCiphertextDirect.lean#L125) has the following signature:

<!-- statement:zero-ciphertext-c-1 -->
```lean
theorem verify_reject_of_public_identity (transcript : SigmaTranscript) (H : RistrettoPoint)
    (proof : ZeroCiphertextProof) (P C D : RistrettoPoint) (state : transcript.State)
    (identity : P.isIdentity = true ∨ C.isIdentity = true ∨ D.isIdentity = true) :
    proof.verifyDirect transcript H P C D state = (.error ⟨.IdentityPoint⟩, state)
```

The theorem [`Solanalib.Specs.SolanaZkSdk.ZeroCiphertextProof.verify_not_ok_of_announcement_identity`](../Solanalib/Specs/SolanaZkSdk/ZeroCiphertextDirect.lean#L143) has the following signature:

<!-- statement:zero-ciphertext-c-2 -->
```lean
theorem verify_not_ok_of_announcement_identity (transcript : SigmaTranscript)
    (H : RistrettoPoint) (proof : ZeroCiphertextProof) (P C D : RistrettoPoint)
    (state : transcript.State) (identity : Sigma.isIdentityEncoding proof.Y_P = true) :
    (proof.verifyDirect transcript H P C D state).1 ≠ .ok ()
```

<a id="zero-ciphertext-d"></a>

### D

The theorem [`Solanalib.Math.SolanaZkSdk.ZeroCiphertext.verify_direct_honest_iff`](../Solanalib/Math/SolanaZkSdk/ZeroCiphertextHonest.lean#L71) has the following signature:

<!-- statement:zero-ciphertext-d-1 -->
```lean
theorem verify_direct_honest_iff (transcript : SigmaTranscript)
    (proof : ZeroCiphertextProof) (H P C D : RistrettoPoint)
    (h p ct d : Edwards.RistrettoGroup) (state : transcript.State)
    (hH : RistrettoRep H h) (hP : RistrettoRep P p) (hC : RistrettoRep C ct)
    (hD : RistrettoRep D d) (hz : proof.z.WF) (secret nonce : ZMod L)
    (generatorNonzero : h ≠ 0) (witness : Witness h p ct d secret)
    (honestP : EncodedPoint proof.Y_P (nonce • p))
    (honestD : EncodedPoint proof.Y_D (nonce • d))
    (response : scalarToField proof.z =
      directChallenge transcript proof P C D state * secret + nonce) :
    (proof.verifyDirect transcript H P C D state).1 = .ok () ↔ ct ≠ 0 ∧ nonce ≠ 0
```

The theorem [`Solanalib.Math.SolanaZkSdk.ZeroCiphertext.verify_direct_honest_opening_iff`](../Solanalib/Math/SolanaZkSdk/ZeroCiphertextHonest.lean#L92) has the following signature:

<!-- statement:zero-ciphertext-d-2 -->
```lean
theorem verify_direct_honest_opening_iff (transcript : SigmaTranscript)
    (proof : ZeroCiphertextProof) (H P C D : RistrettoPoint)
    (h p ct d : Edwards.RistrettoGroup) (state : transcript.State)
    (hH : RistrettoRep H h) (hP : RistrettoRep P p) (hC : RistrettoRep C ct)
    (hD : RistrettoRep D d) (hz : proof.z.WF) (secret nonce opening : ZMod L)
    (generatorNonzero : h ≠ 0) (witness : Witness h p ct d secret)
    (commitment : ct = opening • h)
    (honestP : EncodedPoint proof.Y_P (nonce • p))
    (honestD : EncodedPoint proof.Y_D (nonce • d))
    (response : scalarToField proof.z =
      directChallenge transcript proof P C D state * secret + nonce) :
    (proof.verifyDirect transcript H P C D state).1 = .ok () ↔
      opening ≠ 0 ∧ nonce ≠ 0
```

<a id="ciphertext-commitment-equality"></a>

## Ciphertext–commitment equality

<a id="ciphertext-commitment-equality-a"></a>

### A

The theorem [`Solanalib.Math.SolanaZkSdk.CiphertextCommitmentEquality.verify_direct_pointA_three`](../Solanalib/Math/SolanaZkSdk/CiphertextCommitmentEquality.lean#L247) has the following signature:

<!-- statement:ciphertext-commitment-equality-a-1 -->
```lean
theorem verify_direct_pointA_three (transcript : SigmaTranscript) (generators : SigmaGenerators)
    (proof : CiphertextCommitmentEqualityProof) (input : Input)
    (state1 state2 state3 : transcript.State) (parameters : Parameters)
    (represented : Represented parameters generators input) (zsValid : proof.zs.WF)
    (accepted1 : (verifyDirect transcript generators proof input state1).1 = .ok ())
    (accepted2 : (verifyDirect transcript generators proof input state2).1 = .ok ())
    (accepted3 : (verifyDirect transcript generators proof input state3).1 = .ok ())
    (c12 : challenge transcript proof input state1 = challenge transcript proof input state2)
    (c13 : challenge transcript proof input state1 = challenge transcript proof input state3)
    (w12 : weight transcript proof input state1 ≠ weight transcript proof input state2)
    (w13 : weight transcript proof input state1 ≠ weight transcript proof input state3)
    (w23 : weight transcript proof input state2 ≠ weight transcript proof input state3) :
    ∃ Y0 Y1 Y2 y0 y1 y2,
      RistrettoPoint.decompress proof.Y0 = some Y0 ∧
      RistrettoPoint.decompress proof.Y1 = some Y1 ∧
      RistrettoPoint.decompress proof.Y2 = some Y2 ∧
      RistrettoRep Y0 y0 ∧ RistrettoRep Y1 y1 ∧ RistrettoRep Y2 y2 ∧
      Documented parameters y0 y1 y2 (challenge transcript proof input state1)
        (scalarToField proof.zs) (scalarToField proof.zx) (scalarToField proof.zr)
```

<a id="ciphertext-commitment-equality-b"></a>

### B

The theorem [`Solanalib.Math.SolanaZkSdk.CiphertextCommitmentEquality.verify_direct_pointB`](../Solanalib/Math/SolanaZkSdk/CiphertextCommitmentEquality.lean#L228) has the following signature:

<!-- statement:ciphertext-commitment-equality-b-1 -->
```lean
theorem verify_direct_pointB (transcript : SigmaTranscript) (generators : SigmaGenerators)
    (proof : CiphertextCommitmentEqualityProof) (input : Input) (state : transcript.State)
    (parameters : Parameters) (represented : Represented parameters generators input)
    (Y0 Y1 Y2 : RistrettoPoint) (y0 y1 y2 : Edwards.RistrettoGroup)
    (decode0 : RistrettoPoint.decompress proof.Y0 = some Y0)
    (decode1 : RistrettoPoint.decompress proof.Y1 = some Y1)
    (decode2 : RistrettoPoint.decompress proof.Y2 = some Y2)
    (rep0 : RistrettoRep Y0 y0) (rep1 : RistrettoRep Y1 y1) (rep2 : RistrettoRep Y2 y2)
    (zsValid : proof.zs.WF) (guards : Guards proof input)
    (equations : Documented parameters y0 y1 y2 (challenge transcript proof input state)
      (scalarToField proof.zs) (scalarToField proof.zx) (scalarToField proof.zr)) :
    (verifyDirect transcript generators proof input state).1 = .ok ()
```

<a id="ciphertext-commitment-equality-c"></a>

### C

The theorem [`Solanalib.Specs.SolanaZkSdk.CiphertextCommitmentEqualityProof.verify_reject_of_guard`](../Solanalib/Specs/SolanaZkSdk/CiphertextCommitmentEquality.lean#L207) has the following signature:

<!-- statement:ciphertext-commitment-equality-c-1 -->
```lean
theorem verify_reject_of_guard (transcript : SigmaTranscript) (generators : SigmaGenerators)
    (proof : CiphertextCommitmentEqualityProof) (input : Input) (state : transcript.State)
    (identity : input.pubkey.isIdentity = true ∨
      input.ciphertextCommitment.isIdentity = true ∨ input.handle.isIdentity = true ∨
      input.commitment.isIdentity = true ∨ Sigma.isIdentityEncoding proof.Y0 = true ∨
      Sigma.isIdentityEncoding proof.Y1 = true ∨ Sigma.isIdentityEncoding proof.Y2 = true) :
    (verifyDirect transcript generators proof input state).1 ≠ .ok ()
```

<a id="ciphertext-commitment-equality-d"></a>

### D

The theorem [`Solanalib.Math.SolanaZkSdk.CiphertextCommitmentEquality.honest_verify_iff`](../Solanalib/Math/SolanaZkSdk/CiphertextCommitmentEqualityHonest.lean#L71) has the following signature:

<!-- statement:ciphertext-commitment-equality-d-1 -->
```lean
theorem honest_verify_iff (transcript : SigmaTranscript) (generators : SigmaGenerators)
    (proof : CiphertextCommitmentEqualityProof) (input : Input) (state : transcript.State)
    (parameters : Parameters) (represented : Represented parameters generators input)
    (zsValid : proof.zs.WF) (s x r ys yx yr : ZMod L)
    (witness : Witness parameters s x r)
    (honest : HonestData proof parameters (challenge transcript proof input state) s x r ys yx yr) :
    (verifyDirect transcript generators proof input state).1 = .ok () ↔
      HonestGuardConditions parameters ys yx yr
```

The theorem [`Solanalib.Math.SolanaZkSdk.CiphertextCommitmentEquality.honest_verify_iff_nonzero_generator`](../Solanalib/Math/SolanaZkSdk/CiphertextCommitmentEqualityHonest.lean#L112) has the following signature:

<!-- statement:ciphertext-commitment-equality-d-2 -->
```lean
theorem honest_verify_iff_nonzero_generator (transcript : SigmaTranscript)
    (generators : SigmaGenerators) (proof : CiphertextCommitmentEqualityProof)
    (input : Input) (state : transcript.State) (parameters : Parameters)
    (represented : Represented parameters generators input) (zsValid : proof.zs.WF)
    (s x r ys yx yr : ZMod L) (witness : Witness parameters s x r)
    (honest : HonestData proof parameters (challenge transcript proof input state) s x r ys yx yr)
    (generatorNonzero : parameters.H ≠ 0) :
    (verifyDirect transcript generators proof input state).1 = .ok () ↔
      HonestConditions parameters ys yx yr
```

<a id="ciphertext-ciphertext-equality"></a>

## Ciphertext–ciphertext equality

<a id="ciphertext-ciphertext-equality-a"></a>

### A

The theorem [`Solanalib.Math.SolanaZkSdk.CiphertextCiphertextEquality.verify_direct_pointA_four`](../Solanalib/Math/SolanaZkSdk/CiphertextCiphertextEqualityDirect.lean#L249) has the following signature:

<!-- statement:ciphertext-ciphertext-equality-a-1 -->
```lean
theorem verify_direct_pointA_four (transcript : SigmaTranscript) (generators : SigmaGenerators)
    (proof : CiphertextCiphertextEqualityProof) (input : Input)
    (states : Fin 4 → transcript.State) (parameters : Parameters)
    (represented : Represented parameters generators input) (zsValid : proof.zs.WF)
    (accepted : ∀ i, (verifyDirect transcript generators proof input (states i)).1 = .ok ())
    (common : ∀ i, challenge transcript proof input (states i) =
      challenge transcript proof input (states 0))
    (distinct : Function.Injective fun i => weight transcript proof input (states i)) :
    Guards proof input ∧ ∃ Y0 Y1 Y2 Y3 y0 y1 y2 y3,
      RistrettoPoint.decompress proof.Y0 = some Y0 ∧
      RistrettoPoint.decompress proof.Y1 = some Y1 ∧
      RistrettoPoint.decompress proof.Y2 = some Y2 ∧
      RistrettoPoint.decompress proof.Y3 = some Y3 ∧
      RistrettoRep Y0 y0 ∧ RistrettoRep Y1 y1 ∧ RistrettoRep Y2 y2 ∧ RistrettoRep Y3 y3 ∧
      Documented parameters y0 y1 y2 y3 (challenge transcript proof input (states 0))
        (scalarToField proof.zs) (scalarToField proof.zx) (scalarToField proof.zr)
```

<a id="ciphertext-ciphertext-equality-b"></a>

### B

The theorem [`Solanalib.Math.SolanaZkSdk.CiphertextCiphertextEquality.verify_direct_pointB`](../Solanalib/Math/SolanaZkSdk/CiphertextCiphertextEqualityDirect.lean#L229) has the following signature:

<!-- statement:ciphertext-ciphertext-equality-b-1 -->
```lean
theorem verify_direct_pointB (transcript : SigmaTranscript) (generators : SigmaGenerators)
    (proof : CiphertextCiphertextEqualityProof) (input : Input) (state : transcript.State)
    (parameters : Parameters) (represented : Represented parameters generators input)
    (Y0 Y1 Y2 Y3 : RistrettoPoint) (y0 y1 y2 y3 : Edwards.RistrettoGroup)
    (decode0 : RistrettoPoint.decompress proof.Y0 = some Y0)
    (decode1 : RistrettoPoint.decompress proof.Y1 = some Y1)
    (decode2 : RistrettoPoint.decompress proof.Y2 = some Y2)
    (decode3 : RistrettoPoint.decompress proof.Y3 = some Y3)
    (rep0 : RistrettoRep Y0 y0) (rep1 : RistrettoRep Y1 y1)
    (rep2 : RistrettoRep Y2 y2) (rep3 : RistrettoRep Y3 y3)
    (zsValid : proof.zs.WF) (guards : Guards proof input)
    (equations : Documented parameters y0 y1 y2 y3 (challenge transcript proof input state)
      (scalarToField proof.zs) (scalarToField proof.zx) (scalarToField proof.zr)) :
    (verifyDirect transcript generators proof input state).1 = .ok ()
```

<a id="ciphertext-ciphertext-equality-c"></a>

### C

The theorem [`Solanalib.Specs.SolanaZkSdk.CiphertextCiphertextEqualityProof.verify_reject_of_guard`](../Solanalib/Specs/SolanaZkSdk/CiphertextCiphertextEquality.lean#L234) has the following signature:

<!-- statement:ciphertext-ciphertext-equality-c-1 -->
```lean
theorem verify_reject_of_guard (transcript : SigmaTranscript) (generators : SigmaGenerators)
    (proof : CiphertextCiphertextEqualityProof) (input : Input) (state : transcript.State)
    (identity : input.firstPubkey.isIdentity = true ∨ input.secondPubkey.isIdentity = true ∨
      input.firstCommitment.isIdentity = true ∨ input.firstHandle.isIdentity = true ∨
      Sigma.isIdentityEncoding proof.Y0 = true ∨ Sigma.isIdentityEncoding proof.Y1 = true ∨
      Sigma.isIdentityEncoding proof.Y2 = true ∨ Sigma.isIdentityEncoding proof.Y3 = true) :
    (verifyDirect transcript generators proof input state).1 ≠ .ok ()
```

<a id="ciphertext-ciphertext-equality-d"></a>

### D

The theorem [`Solanalib.Math.SolanaZkSdk.CiphertextCiphertextEquality.verify_honest_ok_iff`](../Solanalib/Math/SolanaZkSdk/CiphertextCiphertextEqualityHonest.lean#L73) has the following signature:

<!-- statement:ciphertext-ciphertext-equality-d-1 -->
```lean
theorem verify_honest_ok_iff (transcript : SigmaTranscript) (generators : SigmaGenerators)
    (proof : CiphertextCiphertextEqualityProof) (input : Input) (state : transcript.State)
    (parameters : Parameters) (represented : Represented parameters generators input)
    (zsValid : proof.zs.WF) (s x r ys yx yr : ZMod L)
    (witness : Witness parameters s x r)
    (honest : HonestData parameters proof s x r ys yx yr
      (challenge transcript proof input state)) :
    (verifyDirect transcript generators proof input state).1 = .ok () ↔
      parameters.Pf ≠ 0 ∧ parameters.Ps ≠ 0 ∧ parameters.Cf ≠ 0 ∧ parameters.Df ≠ 0 ∧
      ys • parameters.Pf ≠ 0 ∧ yx • parameters.G + ys • parameters.Df ≠ 0 ∧
      yx • parameters.G + yr • parameters.H ≠ 0 ∧ yr • parameters.Ps ≠ 0
```

The theorem [`Solanalib.Math.SolanaZkSdk.CiphertextCiphertextEquality.verify_honest_ok_iff_nonzero_generator`](../Solanalib/Math/SolanaZkSdk/CiphertextCiphertextEqualityHonest.lean#L114) has the following signature:

<!-- statement:ciphertext-ciphertext-equality-d-2 -->
```lean
theorem verify_honest_ok_iff_nonzero_generator (transcript : SigmaTranscript)
    (generators : SigmaGenerators) (proof : CiphertextCiphertextEqualityProof)
    (input : Input) (state : transcript.State) (parameters : Parameters)
    (represented : Represented parameters generators input) (zsValid : proof.zs.WF)
    (s x r ys yx yr : ZMod L) (witness : Witness parameters s x r)
    (honest : HonestData parameters proof s x r ys yx yr
      (challenge transcript proof input state)) (nonzeroH : parameters.H ≠ 0) :
    (verifyDirect transcript generators proof input state).1 = .ok () ↔
      parameters.Ps ≠ 0 ∧ parameters.Cf ≠ 0 ∧ parameters.Df ≠ 0 ∧ ys ≠ 0 ∧ yr ≠ 0 ∧
      yx • parameters.G + ys • parameters.Df ≠ 0 ∧
      yx • parameters.G + yr • parameters.H ≠ 0
```

<a id="grouped-validity-two"></a>

## Grouped validity with two handles

<a id="grouped-validity-two-a"></a>

### A

The theorem [`Solanalib.Math.SolanaZkSdk.GroupedValidity2.verify_pointA`](../Solanalib/Math/SolanaZkSdk/GroupedValidity2.lean#L277) has the following signature:

<!-- statement:grouped-validity-two-a-1 -->
```lean
theorem verify_pointA (T : SigmaTranscript) (generators : SigmaGenerators)
    (proof : Proof) (statement : Statement) (states : Fin 3 → T.State)
    (G H Pf Ps C Df Ds : RistrettoGroup) (c : ZMod L)
    (gRep : RistrettoRep generators.G G) (hRep : RistrettoRep generators.H H)
    (statementRep : StatementRep statement Pf Ps C Df Ds)
    (zrValid : proof.zr.WF) (zxValid : proof.zx.WF)
    (commonC : ∀ i, observedC T proof (hashContext T statement (states i)) = c)
    (different : Function.Injective
      (fun i => observedW T proof (hashContext T statement (states i))))
    (accepted : ∀ i, (verify T generators proof statement (states i)).1 = .ok ()) :
    ∃ Y0 Y1 Y2 : RistrettoGroup, Decoded proof Y0 Y1 Y2 ∧
      accepts G H Pf Ps C Df Ds Y0 Y1 Y2 c
        (scalarToField proof.zr) (scalarToField proof.zx)
```

<a id="grouped-validity-two-b"></a>

### B

The theorem [`Solanalib.Math.SolanaZkSdk.GroupedValidity2.verify_pointB`](../Solanalib/Math/SolanaZkSdk/GroupedValidity2.lean#L336) has the following signature:

<!-- statement:grouped-validity-two-b-1 -->
```lean
theorem verify_pointB (T : SigmaTranscript) (generators : SigmaGenerators)
    (proof : Proof) (statement : Statement) (state : T.State)
    (G H Pf Ps C Df Ds Y0 Y1 Y2 : RistrettoGroup)
    (gRep : RistrettoRep generators.G G) (hRep : RistrettoRep generators.H H)
    (statementRep : StatementRep statement Pf Ps C Df Ds)
    (zrValid : proof.zr.WF) (zxValid : proof.zx.WF) (decoded : Decoded proof Y0 Y1 Y2)
    (guardP : Pf ≠ 0) (guardC : C ≠ 0)
    (guard0 : Sigma.isIdentityEncoding proof.Y0 = false)
    (guard1 : Sigma.isIdentityEncoding proof.Y1 = false)
    (documented : accepts G H Pf Ps C Df Ds Y0 Y1 Y2
      (observedC T proof (hashContext T statement state))
      (scalarToField proof.zr) (scalarToField proof.zx)) :
    (verify T generators proof statement state).1 = .ok ()
```

<a id="grouped-validity-two-c"></a>

### C

The theorem [`Solanalib.Specs.SolanaZkSdk.GroupedValidity2.verify_reject_public`](../Solanalib/Specs/SolanaZkSdk/GroupedValidity2.lean#L174) has the following signature:

<!-- statement:grouped-validity-two-c-1 -->
```lean
theorem verify_reject_public (T : SigmaTranscript) (generators : SigmaGenerators)
    (proof : Proof) (statement : Statement) (state : T.State)
    (identity : statement.Pf.isIdentity = true ∨ statement.C.isIdentity = true) :
    verify T generators proof statement state = (.error ⟨.IdentityPoint⟩, state)
```

The theorem [`Solanalib.Specs.SolanaZkSdk.GroupedValidity2.verify_reject_announcement`](../Solanalib/Specs/SolanaZkSdk/GroupedValidity2.lean#L194) has the following signature:

<!-- statement:grouped-validity-two-c-2 -->
```lean
theorem verify_reject_announcement (T : SigmaTranscript) (generators : SigmaGenerators)
    (proof : Proof) (statement : Statement) (state : T.State)
    (identity : Sigma.isIdentityEncoding proof.Y0 = true ∨
      Sigma.isIdentityEncoding proof.Y1 = true) :
    (verify T generators proof statement state).1 ≠ .ok ()
```

<a id="grouped-validity-two-d"></a>

### D

The theorem [`Solanalib.Math.SolanaZkSdk.GroupedValidity2.honest_verify_iff`](../Solanalib/Math/SolanaZkSdk/GroupedValidity2Honest.lean#L97) has the following signature:

<!-- statement:grouped-validity-two-d-1 -->
```lean
theorem honest_verify_iff (T : SigmaTranscript) (generators : SigmaGenerators)
    (proof : Proof) (statement : Statement) (state : T.State)
    (G H Pf Ps C Df Ds : RistrettoGroup)
    (gRep : RistrettoRep generators.G G) (hRep : RistrettoRep generators.H H)
    (statementRep : StatementRep statement Pf Ps C Df Ds)
    (zrValid : proof.zr.WF) (zxValid : proof.zx.WF) (x r yr yx : ZMod L)
    (witness : R G H Pf Ps C Df Ds x r)
    (encoded0 : EncodedPoint proof.Y0 (yr • H + yx • G))
    (encoded1 : EncodedPoint proof.Y1 (yr • Pf))
    (encoded2 : EncodedPoint proof.Y2 (yr • Ps))
    (responseR : scalarToField proof.zr =
      observedC T proof (hashContext T statement state) * r + yr)
    (responseX : scalarToField proof.zx =
      observedC T proof (hashContext T statement state) * x + yx) :
    (verify T generators proof statement state).1 = .ok () ↔
      Pf ≠ 0 ∧ C ≠ 0 ∧ yr ≠ 0 ∧ yr • H + yx • G ≠ 0
```

<a id="grouped-validity-three"></a>

## Grouped validity with three handles

<a id="grouped-validity-three-a"></a>

### A

The theorem [`Solanalib.Math.SolanaZkSdk.GroupedValidity3.verify_pointA`](../Solanalib/Math/SolanaZkSdk/GroupedValidity3.lean#L383) has the following signature:

<!-- statement:grouped-validity-three-a-1 -->
```lean
theorem verify_pointA (transcript : SigmaTranscript) (generators : SigmaGenerators)
    (proof : Proof) (statement : Statement) (states : Fin 4 → transcript.State)
    (G H Pf Ps Pt C Df Ds Dt : RistrettoGroup)
    (gRep : RistrettoRep generators.G G) (hRep : RistrettoRep generators.H H)
    (statementRep : StatementRep statement Pf Ps Pt C Df Ds Dt)
    (zrValid : proof.zr.WF) (zxValid : proof.zx.WF) (c : ZMod L)
    (sameChallenge : ∀ i,
      directC transcript proof (hashContext transcript statement (states i)) = c)
    (distinctWeights : Function.Injective fun i =>
      directW transcript proof (hashContext transcript statement (states i)))
    (accepted : ∀ i, (verify transcript generators proof statement (states i)).1 = .ok ()) :
    ∃ Y0 Y1 Y2 Y3, Decoded proof Y0 Y1 Y2 Y3 ∧
      accepts G H Pf Ps Pt C Df Ds Dt Y0 Y1 Y2 Y3 c
        (scalarToField proof.zr) (scalarToField proof.zx)
```

<a id="grouped-validity-three-b"></a>

### B

The theorem [`Solanalib.Math.SolanaZkSdk.GroupedValidity3.verify_pointB`](../Solanalib/Math/SolanaZkSdk/GroupedValidity3.lean#L361) has the following signature:

<!-- statement:grouped-validity-three-b-1 -->
```lean
theorem verify_pointB (transcript : SigmaTranscript) (generators : SigmaGenerators)
    (proof : Proof) (statement : Statement) (state : transcript.State)
    (G H Pf Ps Pt C Df Ds Dt Y0 Y1 Y2 Y3 : RistrettoGroup)
    (gRep : RistrettoRep generators.G G) (hRep : RistrettoRep generators.H H)
    (statementRep : StatementRep statement Pf Ps Pt C Df Ds Dt)
    (decoded : Decoded proof Y0 Y1 Y2 Y3)
    (zrValid : proof.zr.WF) (zxValid : proof.zx.WF)
    (pfNonzero : Pf ≠ 0) (psNonzero : Ps ≠ 0) (commitmentNonzero : C ≠ 0)
    (guard0 : Sigma.isIdentityEncoding proof.Y0 = false)
    (guard1 : Sigma.isIdentityEncoding proof.Y1 = false)
    (guard2 : Sigma.isIdentityEncoding proof.Y2 = false)
    (checked : accepts G H Pf Ps Pt C Df Ds Dt Y0 Y1 Y2 Y3
      (directC transcript proof (hashContext transcript statement state))
      (scalarToField proof.zr) (scalarToField proof.zx)) :
    (verify transcript generators proof statement state).1 = .ok ()
```

<a id="grouped-validity-three-c"></a>

### C

The theorem [`Solanalib.Specs.SolanaZkSdk.GroupedValidity3.verify_reject_of_identity`](../Solanalib/Specs/SolanaZkSdk/GroupedValidity3.lean#L162) has the following signature:

<!-- statement:grouped-validity-three-c-1 -->
```lean
theorem verify_reject_of_identity (transcript : SigmaTranscript) (generators : SigmaGenerators)
    (proof : Proof) (statement : Statement) (state : transcript.State)
    (identity : statement.Pf.isIdentity = true ∨ statement.Ps.isIdentity = true ∨
      statement.C.isIdentity = true) :
    verify transcript generators proof statement state = (.error ⟨.IdentityPoint⟩, state)
```

The theorem [`Solanalib.Specs.SolanaZkSdk.GroupedValidity3.verify_reject_of_identity_announcement`](../Solanalib/Specs/SolanaZkSdk/GroupedValidity3.lean#L182) has the following signature:

<!-- statement:grouped-validity-three-c-2 -->
```lean
theorem verify_reject_of_identity_announcement (transcript : SigmaTranscript)
    (generators : SigmaGenerators) (proof : Proof) (statement : Statement)
    (state : transcript.State)
    (identity : Sigma.isIdentityEncoding proof.Y0 = true ∨
      Sigma.isIdentityEncoding proof.Y1 = true ∨ Sigma.isIdentityEncoding proof.Y2 = true) :
    ∃ error, (verify transcript generators proof statement state).1 = .error error
```

<a id="grouped-validity-three-d"></a>

### D

The theorem [`Solanalib.Math.SolanaZkSdk.GroupedValidity3.honest_verify_iff`](../Solanalib/Math/SolanaZkSdk/GroupedValidity3.lean#L442) has the following signature:

<!-- statement:grouped-validity-three-d-1 -->
```lean
theorem honest_verify_iff (transcript : SigmaTranscript) (generators : SigmaGenerators)
    (proof : Proof) (statement : Statement) (state : transcript.State)
    (G H Pf Ps Pt C Df Ds Dt : RistrettoGroup)
    (gRep : RistrettoRep generators.G G) (hRep : RistrettoRep generators.H H)
    (statementRep : StatementRep statement Pf Ps Pt C Df Ds Dt)
    (zrValid : proof.zr.WF) (zxValid : proof.zx.WF) (x r yr yx : ZMod L)
    (witness : R G H Pf Ps Pt C Df Ds Dt x r)
    (encoded0 : EncodedPoint proof.Y0 (yr • H + yx • G))
    (encoded1 : EncodedPoint proof.Y1 (yr • Pf))
    (encoded2 : EncodedPoint proof.Y2 (yr • Ps))
    (encoded3 : EncodedPoint proof.Y3 (yr • Pt))
    (responseR : scalarToField proof.zr =
      directC transcript proof (hashContext transcript statement state) * r + yr)
    (responseX : scalarToField proof.zx =
      directC transcript proof (hashContext transcript statement state) * x + yx) :
    (verify transcript generators proof statement state).1 = .ok () ↔
      Pf ≠ 0 ∧ Ps ≠ 0 ∧ C ≠ 0 ∧ yr ≠ 0 ∧ yr • H + yx • G ≠ 0
```

<a id="batched-grouped-validity-two"></a>

## Batched grouped validity with two handles

<a id="batched-grouped-validity-two-a"></a>

### A

The theorem [`Solanalib.Math.SolanaZkSdk.BatchedGroupedValidity2.accepts_of_verify_ok`](../Solanalib/Math/SolanaZkSdk/BatchedGroupedValidity2.lean#L184) has the following signature:

<!-- statement:batched-grouped-validity-two-a-1 -->
```lean
theorem accepts_of_verify_ok (transcript : SigmaTranscript) (generators : SigmaGenerators)
    (proof : Proof) (statement : Statement) (state0 state1 state2 : transcript.State)
    (G H Pf Ps Clo Chi Dflo Dfhi Dslo Dshi : RistrettoGroup)
    (gRep : RistrettoRep generators.G G) (hRep : RistrettoRep generators.H H)
    (rep : StatementRep statement Pf Ps Clo Chi Dflo Dfhi Dslo Dshi)
    (zrValid : proof.inner.zr.WF) (zxValid : proof.inner.zx.WF)
    (t1 : observedT transcript statement state1 = observedT transcript statement state0)
    (t2 : observedT transcript statement state2 = observedT transcript statement state0)
    (c1 : observedC transcript proof statement state1 =
      observedC transcript proof statement state0)
    (c2 : observedC transcript proof statement state2 =
      observedC transcript proof statement state0)
    (w01 : observedW transcript proof statement state0 ≠
      observedW transcript proof statement state1)
    (w02 : observedW transcript proof statement state0 ≠
      observedW transcript proof statement state2)
    (w12 : observedW transcript proof statement state1 ≠
      observedW transcript proof statement state2)
    (accepted0 : (verify transcript generators proof statement state0).1 = .ok ())
    (accepted1 : (verify transcript generators proof statement state1).1 = .ok ())
    (accepted2 : (verify transcript generators proof statement state2).1 = .ok ()) :
    ∃ Y0 Y1 Y2 : RistrettoGroup,
      GroupedValidity2.Decoded proof.inner Y0 Y1 Y2 ∧
      accepts G H Pf Ps Clo Chi Dflo Dfhi Dslo Dshi Y0 Y1 Y2
        (observedT transcript statement state0) (observedC transcript proof statement state0)
        (scalarToField proof.inner.zr) (scalarToField proof.inner.zx)
```

<a id="batched-grouped-validity-two-b"></a>

### B

The theorem [`Solanalib.Math.SolanaZkSdk.BatchedGroupedValidity2.verify_ok_of_accepts`](../Solanalib/Math/SolanaZkSdk/BatchedGroupedValidity2.lean#L126) has the following signature:

<!-- statement:batched-grouped-validity-two-b-1 -->
```lean
theorem verify_ok_of_accepts (transcript : SigmaTranscript) (generators : SigmaGenerators)
    (proof : Proof) (statement : Statement) (state : transcript.State)
    (G H Pf Ps Clo Chi Dflo Dfhi Dslo Dshi Y0 Y1 Y2 : RistrettoGroup)
    (gRep : RistrettoRep generators.G G) (hRep : RistrettoRep generators.H H)
    (rep : StatementRep statement Pf Ps Clo Chi Dflo Dfhi Dslo Dshi)
    (zrValid : proof.inner.zr.WF) (zxValid : proof.inner.zx.WF)
    (decoded : GroupedValidity2.Decoded proof.inner Y0 Y1 Y2)
    (firstKey : Pf ≠ 0) (lowCommitment : Clo ≠ 0) (highCommitment : Chi ≠ 0)
    (firstAnnouncement : Sigma.isIdentityEncoding proof.inner.Y0 = false)
    (secondAnnouncement : Sigma.isIdentityEncoding proof.inner.Y1 = false)
    (checked : accepts G H Pf Ps Clo Chi Dflo Dfhi Dslo Dshi Y0 Y1 Y2
      (observedT transcript statement state) (observedC transcript proof statement state)
      (scalarToField proof.inner.zr) (scalarToField proof.inner.zx)) :
    (verify transcript generators proof statement state).1 = .ok ()
```

<a id="batched-grouped-validity-two-c"></a>

### C

The theorem [`Solanalib.Specs.SolanaZkSdk.BatchedGroupedValidity2.verify_reject_public_identity`](../Solanalib/Specs/SolanaZkSdk/BatchedGroupedValidity2.lean#L86) has the following signature:

<!-- statement:batched-grouped-validity-two-c-1 -->
```lean
theorem verify_reject_public_identity (transcript : SigmaTranscript)
    (generators : SigmaGenerators) (proof : Proof) (statement : Statement)
    (state : transcript.State) (identity : publicIdentity statement = true) :
    verify transcript generators proof statement state = (.error ⟨.IdentityPoint⟩, state)
```

The theorem [`Solanalib.Specs.SolanaZkSdk.BatchedGroupedValidity2.verify_reject_announcement`](../Solanalib/Specs/SolanaZkSdk/BatchedGroupedValidity2.lean#L140) has the following signature:

<!-- statement:batched-grouped-validity-two-c-2 -->
```lean
theorem verify_reject_announcement (transcript : SigmaTranscript) (generators : SigmaGenerators)
    (proof : Proof) (statement : Statement) (state : transcript.State)
    (identity : Sigma.isIdentityEncoding proof.inner.Y0 = true ∨
      Sigma.isIdentityEncoding proof.inner.Y1 = true) :
    (verify transcript generators proof statement state).1 ≠ .ok ()
```

<a id="batched-grouped-validity-two-d"></a>

### D

The theorem [`Solanalib.Math.SolanaZkSdk.BatchedGroupedValidity2.honest_verify_iff`](../Solanalib/Math/SolanaZkSdk/BatchedGroupedValidity2Honest.lean#L60) has the following signature:

<!-- statement:batched-grouped-validity-two-d-1 -->
```lean
theorem honest_verify_iff (transcript : SigmaTranscript) (generators : SigmaGenerators)
    (proof : Proof) (statement : Statement) (state : transcript.State)
    (G H Pf Ps Clo Chi Dflo Dfhi Dslo Dshi : RistrettoGroup)
    (gRep : RistrettoRep generators.G G) (hRep : RistrettoRep generators.H H)
    (rep : StatementRep statement Pf Ps Clo Chi Dflo Dfhi Dslo Dshi)
    (zrValid : proof.inner.zr.WF) (zxValid : proof.inner.zx.WF)
    (xlo rlo xhi rhi yr yx : ZMod L)
    (low : GroupedValidity2.R G H Pf Ps Clo Dflo Dslo xlo rlo)
    (high : GroupedValidity2.R G H Pf Ps Chi Dfhi Dshi xhi rhi)
    (announcement0 : EncodedPoint proof.inner.Y0 (yr • H + yx • G))
    (announcement1 : EncodedPoint proof.inner.Y1 (yr • Pf))
    (announcement2 : EncodedPoint proof.inner.Y2 (yr • Ps))
    (responseR : scalarToField proof.inner.zr = observedC transcript proof statement state *
      (rlo + observedT transcript statement state * rhi) + yr)
    (responseX : scalarToField proof.inner.zx = observedC transcript proof statement state *
      (xlo + observedT transcript statement state * xhi) + yx) :
    (verify transcript generators proof statement state).1 = .ok () ↔
      Pf ≠ 0 ∧ Clo ≠ 0 ∧ Chi ≠ 0 ∧ yr ≠ 0 ∧ yr • H + yx • G ≠ 0
```

<a id="batched-grouped-validity-three"></a>

## Batched grouped validity with three handles

<a id="batched-grouped-validity-three-a"></a>

### A

The theorem [`Solanalib.Math.SolanaZkSdk.BatchedGroupedValidity3.verify_pointA`](../Solanalib/Math/SolanaZkSdk/BatchedGroupedValidity3.lean#L183) has the following signature:

<!-- statement:batched-grouped-validity-three-a-1 -->
```lean
theorem verify_pointA (transcript : SigmaTranscript) (generators : SigmaGenerators)
    (proof : Proof) (statement : Statement) (states : Fin 4 → transcript.State)
    (G H Pf Ps Pt Clo Chi Dflo Dfhi Dslo Dshi Dtlo Dthi : RistrettoGroup)
    (gRep : RistrettoRep generators.G G) (hRep : RistrettoRep generators.H H)
    (rep : StatementRep statement Pf Ps Pt Clo Chi Dflo Dfhi Dslo Dshi Dtlo Dthi)
    (zrValid : proof.inner.zr.WF) (zxValid : proof.inner.zx.WF) (t c : ZMod L)
    (sameBatching : ∀ i, observedT transcript statement (states i) = t)
    (sameChallenge : ∀ i, observedC transcript proof statement (states i) = c)
    (distinctWeights : Function.Injective fun i => observedW transcript proof statement (states i))
    (accepted : ∀ i, (verify transcript generators proof statement (states i)).1 = .ok ()) :
    ∃ Y0 Y1 Y2 Y3, GroupedValidity3.Decoded proof.inner Y0 Y1 Y2 Y3 ∧
      accepts G H Pf Ps Pt Clo Chi Dflo Dfhi Dslo Dshi Dtlo Dthi Y0 Y1 Y2 Y3 t c
        (scalarToField proof.inner.zr) (scalarToField proof.inner.zx)
```

<a id="batched-grouped-validity-three-b"></a>

### B

The theorem [`Solanalib.Math.SolanaZkSdk.BatchedGroupedValidity3.verify_of_accepts`](../Solanalib/Math/SolanaZkSdk/BatchedGroupedValidity3.lean#L121) has the following signature:

<!-- statement:batched-grouped-validity-three-b-1 -->
```lean
theorem verify_of_accepts (transcript : SigmaTranscript) (generators : SigmaGenerators)
    (proof : Proof) (statement : Statement) (state : transcript.State)
    (G H Pf Ps Pt Clo Chi Dflo Dfhi Dslo Dshi Dtlo Dthi Y0 Y1 Y2 Y3 : RistrettoGroup)
    (gRep : RistrettoRep generators.G G) (hRep : RistrettoRep generators.H H)
    (rep : StatementRep statement Pf Ps Pt Clo Chi Dflo Dfhi Dslo Dshi Dtlo Dthi)
    (decoded : GroupedValidity3.Decoded proof.inner Y0 Y1 Y2 Y3)
    (zrValid : proof.inner.zr.WF) (zxValid : proof.inner.zx.WF)
    (nonidentity : Pf ≠ 0 ∧ Ps ≠ 0 ∧ Clo ≠ 0 ∧ Chi ≠ 0)
    (announcements : Sigma.isIdentityEncoding proof.inner.Y0 = false ∧
      Sigma.isIdentityEncoding proof.inner.Y1 = false ∧
      Sigma.isIdentityEncoding proof.inner.Y2 = false)
    (checked : accepts G H Pf Ps Pt Clo Chi Dflo Dfhi Dslo Dshi Dtlo Dthi Y0 Y1 Y2 Y3
      (observedT transcript statement state) (observedC transcript proof statement state)
      (scalarToField proof.inner.zr) (scalarToField proof.inner.zx)) :
    (verify transcript generators proof statement state).1 = .ok ()
```

<a id="batched-grouped-validity-three-c"></a>

### C

The theorem [`Solanalib.Specs.SolanaZkSdk.BatchedGroupedValidity3.verify_reject_of_identity`](../Solanalib/Specs/SolanaZkSdk/BatchedGroupedValidity3.lean#L94) has the following signature:

<!-- statement:batched-grouped-validity-three-c-1 -->
```lean
theorem verify_reject_of_identity (transcript : SigmaTranscript) (generators : SigmaGenerators)
    (proof : Proof) (statement : Statement) (state : transcript.State)
    (identity : statement.Pf.isIdentity = true ∨ statement.Ps.isIdentity = true ∨
      statement.Clo.isIdentity = true ∨ statement.Chi.isIdentity = true) :
    verify transcript generators proof statement state = (.error ⟨.IdentityPoint⟩, state)
```

The theorem [`Solanalib.Specs.SolanaZkSdk.BatchedGroupedValidity3.verify_reject_of_identity_announcement`](../Solanalib/Specs/SolanaZkSdk/BatchedGroupedValidity3.lean#L102) has the following signature:

<!-- statement:batched-grouped-validity-three-c-2 -->
```lean
theorem verify_reject_of_identity_announcement (transcript : SigmaTranscript)
    (generators : SigmaGenerators) (proof : Proof) (statement : Statement)
    (state : transcript.State)
    (identity : Sigma.isIdentityEncoding proof.inner.Y0 = true ∨
      Sigma.isIdentityEncoding proof.inner.Y1 = true ∨
      Sigma.isIdentityEncoding proof.inner.Y2 = true) :
    (verify transcript generators proof statement state).1 ≠ .ok ()
```

<a id="batched-grouped-validity-three-d"></a>

### D

The theorem [`Solanalib.Math.SolanaZkSdk.BatchedGroupedValidity3.honest_verify_iff`](../Solanalib/Math/SolanaZkSdk/BatchedGroupedValidity3Honest.lean#L27) has the following signature:

<!-- statement:batched-grouped-validity-three-d-1 -->
```lean
theorem honest_verify_iff (transcript : SigmaTranscript) (generators : SigmaGenerators)
    (proof : Proof) (statement : Statement) (state : transcript.State)
    (G H Pf Ps Pt Clo Chi Dflo Dfhi Dslo Dshi Dtlo Dthi : RistrettoGroup)
    (gRep : RistrettoRep generators.G G) (hRep : RistrettoRep generators.H H)
    (rep : StatementRep statement Pf Ps Pt Clo Chi Dflo Dfhi Dslo Dshi Dtlo Dthi)
    (zrValid : proof.inner.zr.WF) (zxValid : proof.inner.zx.WF)
    (xlo rlo xhi rhi yr yx : ZMod L)
    (lo : GroupedValidity3.R G H Pf Ps Pt Clo Dflo Dslo Dtlo xlo rlo)
    (hi : GroupedValidity3.R G H Pf Ps Pt Chi Dfhi Dshi Dthi xhi rhi)
    (encoded0 : EncodedPoint proof.inner.Y0 (yr • H + yx • G))
    (encoded1 : EncodedPoint proof.inner.Y1 (yr • Pf))
    (encoded2 : EncodedPoint proof.inner.Y2 (yr • Ps))
    (encoded3 : EncodedPoint proof.inner.Y3 (yr • Pt))
    (responseR : scalarToField proof.inner.zr = observedC transcript proof statement state *
      (rlo + observedT transcript statement state * rhi) + yr)
    (responseX : scalarToField proof.inner.zx = observedC transcript proof statement state *
      (xlo + observedT transcript statement state * xhi) + yx) :
    (verify transcript generators proof statement state).1 = .ok () ↔
      Pf ≠ 0 ∧ Ps ≠ 0 ∧ Clo ≠ 0 ∧ Chi ≠ 0 ∧ yr ≠ 0 ∧ yr • H + yx • G ≠ 0
```

<a id="percentage-with-cap"></a>

## Percentage with cap

<a id="percentage-with-cap-a"></a>

### A

The theorem [`Solanalib.Math.SolanaZkSdk.PercentageWithCap.verify_direct_pointA`](../Solanalib/Math/SolanaZkSdk/PercentageWithCapDirect.lean#L180) has the following signature:

<!-- statement:percentage-with-cap-a-1 -->
```lean
theorem verify_direct_pointA (transcript : SigmaTranscript)
    (generators : SigmaGenerators) (proof : PercentageWithCapProof)
    (C_max C_delta C_claimed : RistrettoPoint) (max_value : UInt64)
    (g h cm cd cc : Edwards.RistrettoGroup) (states : Fin 3 → transcript.State)
    (hG : RistrettoRep generators.G g) (hH : RistrettoRep generators.H h)
    (hCm : RistrettoRep C_max cm) (hCd : RistrettoRep C_delta cd)
    (hCc : RistrettoRep C_claimed cc)
    (hcmax : proof.percentage_max_proof.c_max_proof.WF) (c : ZMod L)
    (sameChallenge : ∀ i : Fin 3,
      directChallenge transcript proof C_max C_delta C_claimed max_value (states i) = c)
    (distinctWeights : Function.Injective fun i : Fin 3 =>
      directWeight transcript proof C_max C_delta C_claimed max_value (states i))
    (accepted : ∀ i : Fin 3,
      (verifyDirect transcript generators proof C_max C_delta C_claimed max_value
        (states i)).1 = .ok ()) :
    RawGuards proof C_max C_delta C_claimed ∧
    ∃ (Y_max Y_delta Y_claimed : RistrettoPoint) (ym yd yc : Edwards.RistrettoGroup),
      decodeAnnouncements proof = some (Y_max, Y_delta, Y_claimed) ∧
      RistrettoRep Y_max ym ∧ RistrettoRep Y_delta yd ∧ RistrettoRep Y_claimed yc ∧
      accepts g h cm cd cc (max_value.toNat : ZMod L) ym yd yc c
        (scalarToField proof.percentage_max_proof.c_max_proof)
        (scalarToField proof.percentage_max_proof.z_max_proof)
        (scalarToField proof.percentage_equality_proof.z_x)
        (scalarToField proof.percentage_equality_proof.z_delta)
        (scalarToField proof.percentage_equality_proof.z_claimed)
```

<a id="percentage-with-cap-b"></a>

### B

The theorem [`Solanalib.Math.SolanaZkSdk.PercentageWithCap.verify_direct_pointB`](../Solanalib/Math/SolanaZkSdk/PercentageWithCapHonest.lean#L83) has the following signature:

<!-- statement:percentage-with-cap-b-1 -->
```lean
theorem verify_direct_pointB (transcript : SigmaTranscript)
    (generators : SigmaGenerators) (proof : PercentageWithCapProof)
    (C_max C_delta C_claimed : RistrettoPoint) (max_value : UInt64)
    (g h cm cd cc ym yd yc : Edwards.RistrettoGroup) (state : transcript.State)
    (hG : RistrettoRep generators.G g) (hH : RistrettoRep generators.H h)
    (hCm : RistrettoRep C_max cm) (hCd : RistrettoRep C_delta cd)
    (hCc : RistrettoRep C_claimed cc)
    (hYm : EncodedPoint proof.percentage_max_proof.Y_max_proof ym)
    (hYd : EncodedPoint proof.percentage_equality_proof.Y_delta yd)
    (hYc : EncodedPoint proof.percentage_equality_proof.Y_claimed yc)
    (hcmax : proof.percentage_max_proof.c_max_proof.WF)
    (sourceGuards : guards cm cd cc ym yd yc)
    (equations : accepts g h cm cd cc (max_value.toNat : ZMod L) ym yd yc
      (directChallenge transcript proof C_max C_delta C_claimed max_value state)
      (scalarToField proof.percentage_max_proof.c_max_proof)
      (scalarToField proof.percentage_max_proof.z_max_proof)
      (scalarToField proof.percentage_equality_proof.z_x)
      (scalarToField proof.percentage_equality_proof.z_delta)
      (scalarToField proof.percentage_equality_proof.z_claimed)) :
    (verifyDirect transcript generators proof C_max C_delta C_claimed max_value state).1 =
      .ok ()
```

<a id="percentage-with-cap-c"></a>

### C

The theorem [`Solanalib.Specs.SolanaZkSdk.PercentageWithCapProof.verifyDirect_reject_public_identity`](../Solanalib/Specs/SolanaZkSdk/PercentageWithCap.lean#L282) has the following signature:

<!-- statement:percentage-with-cap-c-1 -->
```lean
theorem verifyDirect_reject_public_identity (transcript : SigmaTranscript)
    (generators : SigmaGenerators) (proof : PercentageWithCapProof)
    (C_max C_delta C_claimed : RistrettoPoint) (max_value : UInt64)
    (state : transcript.State)
    (identity : C_max.isIdentity = true ∨ C_delta.isIdentity = true ∨
      C_claimed.isIdentity = true) :
    verifyDirect transcript generators proof C_max C_delta C_claimed max_value state =
      (.error ⟨.IdentityPoint⟩, state)
```

The theorem [`Solanalib.Specs.SolanaZkSdk.PercentageWithCapProof.verifyDirect_reject_announcement_identity`](../Solanalib/Specs/SolanaZkSdk/PercentageWithCap.lean#L293) has the following signature:

<!-- statement:percentage-with-cap-c-2 -->
```lean
theorem verifyDirect_reject_announcement_identity (transcript : SigmaTranscript)
    (generators : SigmaGenerators) (proof : PercentageWithCapProof)
    (C_max C_delta C_claimed : RistrettoPoint) (max_value : UInt64)
    (state : transcript.State)
    (identity : Sigma.isIdentityEncoding proof.percentage_max_proof.Y_max_proof = true ∨
      Sigma.isIdentityEncoding proof.percentage_equality_proof.Y_delta = true ∨
      Sigma.isIdentityEncoding proof.percentage_equality_proof.Y_claimed = true) :
    (verifyDirect transcript generators proof C_max C_delta C_claimed max_value state).1 ≠
      .ok ()
```

<a id="percentage-with-cap-d"></a>

### D

The theorem [`Solanalib.Math.SolanaZkSdk.PercentageWithCap.verify_direct_honest_iff`](../Solanalib/Math/SolanaZkSdk/PercentageWithCapHonest.lean#L110) has the following signature:

<!-- statement:percentage-with-cap-d-1 -->
```lean
theorem verify_direct_honest_iff (transcript : SigmaTranscript)
    (generators : SigmaGenerators) (proof : PercentageWithCapProof)
    (C_max C_delta C_claimed : RistrettoPoint) (max_value : UInt64)
    (g h cm cd cc ym yd yc : Edwards.RistrettoGroup) (state : transcript.State)
    (hG : RistrettoRep generators.G g) (hH : RistrettoRep generators.H h)
    (hCm : RistrettoRep C_max cm) (hCd : RistrettoRep C_delta cd)
    (hCc : RistrettoRep C_claimed cc)
    (hYm : EncodedPoint proof.percentage_max_proof.Y_max_proof ym)
    (hYd : EncodedPoint proof.percentage_equality_proof.Y_delta yd)
    (hYc : EncodedPoint proof.percentage_equality_proof.Y_claimed yc)
    (hcmax : proof.percentage_max_proof.c_max_proof.WF)
    (honest : Honest g h cm cd cc (max_value.toNat : ZMod L) ym yd yc
      (directChallenge transcript proof C_max C_delta C_claimed max_value state)
      (scalarToField proof.percentage_max_proof.c_max_proof)
      (scalarToField proof.percentage_max_proof.z_max_proof)
      (scalarToField proof.percentage_equality_proof.z_x)
      (scalarToField proof.percentage_equality_proof.z_delta)
      (scalarToField proof.percentage_equality_proof.z_claimed)) :
    (verifyDirect transcript generators proof C_max C_delta C_claimed max_value state).1 =
        .ok () ↔ guards cm cd cc ym yd yc
```

The theorem [`Solanalib.Math.SolanaZkSdk.PercentageWithCap.verify_direct_honest_max_iff`](../Solanalib/Math/SolanaZkSdk/PercentageWithCapHonest.lean#L136) has the following signature:

<!-- statement:percentage-with-cap-d-2 -->
```lean
theorem verify_direct_honest_max_iff (transcript : SigmaTranscript)
    (generators : SigmaGenerators) (proof : PercentageWithCapProof)
    (C_max C_delta C_claimed : RistrettoPoint) (max_value : UInt64)
    (g h cm cd cc : Edwards.RistrettoGroup) (state : transcript.State)
    (rp ceq ymax : ZMod L)
    (hG : RistrettoRep generators.G g) (hH : RistrettoRep generators.H h)
    (hCm : RistrettoRep C_max cm) (hCd : RistrettoRep C_delta cd)
    (hCc : RistrettoRep C_claimed cc)
    (witness : cm = (max_value.toNat : ZMod L) • g + rp • h)
    (hYm : EncodedPoint proof.percentage_max_proof.Y_max_proof (ymax • h))
    (hYd : EncodedPoint proof.percentage_equality_proof.Y_delta
      (scalarToField proof.percentage_equality_proof.z_x • g +
        scalarToField proof.percentage_equality_proof.z_delta • h - ceq • cd))
    (hYc : EncodedPoint proof.percentage_equality_proof.Y_claimed
      (scalarToField proof.percentage_equality_proof.z_x • g +
        scalarToField proof.percentage_equality_proof.z_claimed • h - ceq • cc))
    (hcmax : proof.percentage_max_proof.c_max_proof.WF)
    (subchallenge : scalarToField proof.percentage_max_proof.c_max_proof =
      directChallenge transcript proof C_max C_delta C_claimed max_value state - ceq)
    (response : scalarToField proof.percentage_max_proof.z_max_proof =
      ymax + scalarToField proof.percentage_max_proof.c_max_proof * rp) :
    (verifyDirect transcript generators proof C_max C_delta C_claimed max_value state).1 =
        .ok () ↔
      cm ≠ 0 ∧ cd ≠ 0 ∧ cc ≠ 0 ∧ ymax • h ≠ 0 ∧
      scalarToField proof.percentage_equality_proof.z_x • g +
        scalarToField proof.percentage_equality_proof.z_delta • h - ceq • cd ≠ 0 ∧
      scalarToField proof.percentage_equality_proof.z_x • g +
        scalarToField proof.percentage_equality_proof.z_claimed • h - ceq • cc ≠ 0
```

The theorem [`Solanalib.Math.SolanaZkSdk.PercentageWithCap.verify_direct_honest_eq_iff`](../Solanalib/Math/SolanaZkSdk/PercentageWithCapHonest.lean#L171) has the following signature:

<!-- statement:percentage-with-cap-d-3 -->
```lean
theorem verify_direct_honest_eq_iff (transcript : SigmaTranscript)
    (generators : SigmaGenerators) (proof : PercentageWithCapProof)
    (C_max C_delta C_claimed : RistrettoPoint) (max_value : UInt64)
    (g h cm cd cc : Edwards.RistrettoGroup) (state : transcript.State)
    (x rd rc yx ydelta yclaimed : ZMod L)
    (hG : RistrettoRep generators.G g) (hH : RistrettoRep generators.H h)
    (hCm : RistrettoRep C_max cm) (hCd : RistrettoRep C_delta cd)
    (hCc : RistrettoRep C_claimed cc)
    (witnessDelta : cd = x • g + rd • h) (witnessClaimed : cc = x • g + rc • h)
    (hYm : EncodedPoint proof.percentage_max_proof.Y_max_proof
      (scalarToField proof.percentage_max_proof.z_max_proof • h -
        scalarToField proof.percentage_max_proof.c_max_proof •
          (cm - (max_value.toNat : ZMod L) • g)))
    (hYd : EncodedPoint proof.percentage_equality_proof.Y_delta (yx • g + ydelta • h))
    (hYc : EncodedPoint proof.percentage_equality_proof.Y_claimed (yx • g + yclaimed • h))
    (hcmax : proof.percentage_max_proof.c_max_proof.WF)
    (responseX : scalarToField proof.percentage_equality_proof.z_x = yx +
      (directChallenge transcript proof C_max C_delta C_claimed max_value state -
        scalarToField proof.percentage_max_proof.c_max_proof) * x)
    (responseDelta : scalarToField proof.percentage_equality_proof.z_delta = ydelta +
      (directChallenge transcript proof C_max C_delta C_claimed max_value state -
        scalarToField proof.percentage_max_proof.c_max_proof) * rd)
    (responseClaimed : scalarToField proof.percentage_equality_proof.z_claimed = yclaimed +
      (directChallenge transcript proof C_max C_delta C_claimed max_value state -
        scalarToField proof.percentage_max_proof.c_max_proof) * rc) :
    (verifyDirect transcript generators proof C_max C_delta C_claimed max_value state).1 =
        .ok () ↔
      cm ≠ 0 ∧ cd ≠ 0 ∧ cc ≠ 0 ∧
      scalarToField proof.percentage_max_proof.z_max_proof • h -
        scalarToField proof.percentage_max_proof.c_max_proof •
          (cm - (max_value.toNat : ZMod L) • g) ≠ 0 ∧
      yx • g + ydelta • h ≠ 0 ∧ yx • g + yclaimed • h ≠ 0
```

## Further results

<a id="constructor-acceptance"></a>

### Acceptance of the zero-ciphertext constructor

The theorem [`Solanalib.Math.SolanaZkSdk.ZeroCiphertext.verify_create_with_nonce_opening_iff`](../Solanalib/Math/SolanaZkSdk/ZeroCiphertextConstructor.lean#L78) has the following signature:

<!-- statement:constructor-acceptance -->
```lean
theorem verify_create_with_nonce_opening_iff (transcript : SigmaTranscript)
    (H P C D : RistrettoPoint) (h p ct d : Edwards.RistrettoGroup)
    (secret nonce : Scalar.Value) (opening : ZMod L) (state : transcript.State)
    (hH : RistrettoRep H h) (hP : RistrettoRep P p) (hC : RistrettoRep C ct)
    (hD : RistrettoRep D d) (hnonce : nonce.WF) (generatorNonzero : h ≠ 0)
    (witness : Witness h p ct d (scalarToField secret)) (commitment : ct = opening • h) :
    ((ZeroCiphertextProof.createWithNonce transcript P C D secret nonce state).1.verifyDirect
      transcript H P C D state).1 = .ok () ↔ opening ≠ 0 ∧ scalarToField nonce ≠ 0
```

<a id="constructor-zero-nonce"></a>

### Rejection of the zero-ciphertext constructor at zero nonce

The theorem [`Solanalib.Math.SolanaZkSdk.ZeroCiphertext.verify_create_with_nonce_zero_not_ok`](../Solanalib/Math/SolanaZkSdk/ZeroCiphertextConstructor.lean#L109) has the following signature:

<!-- statement:constructor-zero-nonce -->
```lean
theorem verify_create_with_nonce_zero_not_ok (transcript : SigmaTranscript)
    (H P C D : RistrettoPoint) (secret : Scalar.Value) (state : transcript.State)
    {p : Edwards.RistrettoGroup} (hP : RistrettoRep P p) :
    ((ZeroCiphertextProof.createWithNonce transcript P C D secret Scalar.ZERO state).1.verifyDirect
      transcript H P C D state).1 ≠ .ok ()
```

<a id="constructor-disclosure"></a>

### Recovery of the secret from a zero-nonce response

The theorem [`Solanalib.Math.SolanaZkSdk.ZeroCiphertext.create_with_nonce_zero_recovers_secret`](../Solanalib/Math/SolanaZkSdk/ZeroCiphertextConstructor.lean#L131) has the following signature:

<!-- statement:constructor-disclosure -->
```lean
theorem create_with_nonce_zero_recovers_secret (transcript : SigmaTranscript)
    (P C D : RistrettoPoint) (secret : Scalar.Value) (state : transcript.State)
    (challengeNonzero : directChallenge transcript
      (ZeroCiphertextProof.createWithNonce transcript P C D secret Scalar.ZERO state).1
      P C D state ≠ 0) :
    scalarToField
      (ZeroCiphertextProof.createWithNonce transcript P C D secret Scalar.ZERO state).1.z /
      directChallenge transcript
        (ZeroCiphertextProof.createWithNonce transcript P C D secret Scalar.ZERO state).1
        P C D state =
      scalarToField secret
```

<a id="public-key-zero-nonce"></a>

### A constructed public-key proof rejected at zero nonce

The theorem [`Solanalib.Math.SolanaZkSdk.PubkeyValidity.exists_honest_zero_nonce_rejection`](../Solanalib/Math/SolanaZkSdk/PubkeyCompletenessHonest.lean#L159) has the following signature:

<!-- statement:public-key-zero-nonce -->
```lean
theorem exists_honest_zero_nonce_rejection (transcript : PubkeyTranscript)
    (H : RistrettoPoint) (h : Edwards.RistrettoGroup) (state : transcript.State)
    (generatorRep : RistrettoRep H h) (nonzeroGenerator : h ≠ 0) :
    ∃ proof : PubkeyValidityProof,
      proof.z.WF ∧ EncodedPoint proof.Y ((0 : ZMod L) • h) ∧
      scalarToField proof.z = directChallenge transcript H proof H state * 1 + 0 ∧
      accepts h h ((0 : ZMod L) • h) (directChallenge transcript H proof H state)
        (scalarToField proof.z) ∧
      proof.verifyDirect transcript H H state =
        (.error ⟨.Transcript .ValidationError⟩,
          PubkeyValidityProof.prepare (PubkeyVerifierBackend.direct transcript H) H state)
```

<a id="nonce-cancellation"></a>

### Cancellation with nonzero nonces

The theorem [`Solanalib.Math.SolanaZkSdk.CiphertextCommitmentEquality.nonzero_nonces_can_cancel`](../Solanalib/Math/SolanaZkSdk/CiphertextCommitmentEqualityHonest.lean#L160) has the following signature:

<!-- statement:nonce-cancellation -->
```lean
theorem nonzero_nonces_can_cancel (G H : Edwards.RistrettoGroup) (coefficient : ZMod L)
    (generatorRelation : H = coefficient • G) (generatorNonzero : H ≠ 0) :
    (1 : ZMod L) ≠ 0 ∧ coefficient ≠ 0 ∧ (-1 : ZMod L) ≠ 0 ∧
      coefficient • G + (-1 : ZMod L) • H = 0
```

<a id="batch-two-identity"></a>

### Conditional acceptance of an identity combined commitment with two handles

The theorem [`Solanalib.Math.SolanaZkSdk.BatchedGroupedValidity2.accepts_with_identity_combination`](../Solanalib/Math/SolanaZkSdk/BatchedGroupedValidity2Honest.lean#L135) has the following signature:

<!-- statement:batch-two-identity -->
```lean
theorem accepts_with_identity_combination (transcript : SigmaTranscript)
    (generators : SigmaGenerators) (proof : Proof) (statement : Statement)
    (state : transcript.State) (G H : RistrettoGroup)
    (gRep : RistrettoRep generators.G G) (hRep : RistrettoRep generators.H H)
    (rep : StatementRep statement H 0 G G 0 0 0 0)
    (zrValid : proof.inner.zr.WF) (zxValid : proof.inner.zx.WF)
    (gNonzero : G ≠ 0) (hNonzero : H ≠ 0)
    (batching : observedT transcript statement state = -1)
    (encoded0 : EncodedPoint proof.inner.Y0 H)
    (encoded1 : EncodedPoint proof.inner.Y1 H)
    (encoded2 : EncodedPoint proof.inner.Y2 0)
    (responseR : scalarToField proof.inner.zr = 1)
    (responseX : scalarToField proof.inner.zx = 0) :
    (verify transcript generators proof statement state).1 = .ok () ∧
      (combine statement (batchChallenge transcript statement state).1).C.isIdentity = true
```

<a id="batch-three-identity"></a>

### Conditional acceptance of an identity combined commitment with three handles

The theorem [`Solanalib.Math.SolanaZkSdk.BatchedGroupedValidity3.accepts_with_identity_combination`](../Solanalib/Math/SolanaZkSdk/BatchedGroupedValidity3Honest.lean#L123) has the following signature:

<!-- statement:batch-three-identity -->
```lean
theorem accepts_with_identity_combination (transcript : SigmaTranscript)
    (generators : SigmaGenerators) (proof : Proof) (statement : Statement)
    (state : transcript.State) (G H : RistrettoGroup)
    (gRep : RistrettoRep generators.G G) (hRep : RistrettoRep generators.H H)
    (rep : StatementRep statement H H 0 G G 0 0 0 0 0 0)
    (zrValid : proof.inner.zr.WF) (zxValid : proof.inner.zx.WF)
    (gNonzero : G ≠ 0) (hNonzero : H ≠ 0)
    (batching : observedT transcript statement state = -1)
    (encoded0 : EncodedPoint proof.inner.Y0 H)
    (encoded1 : EncodedPoint proof.inner.Y1 H)
    (encoded2 : EncodedPoint proof.inner.Y2 H)
    (encoded3 : EncodedPoint proof.inner.Y3 0)
    (responseR : scalarToField proof.inner.zr = 1)
    (responseX : scalarToField proof.inner.zx = 0) :
    (verify transcript generators proof statement state).1 = .ok () ∧
      (combine statement (batchChallenge transcript statement state).1).C.isIdentity = true
```
