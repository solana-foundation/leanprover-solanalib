# Verification of sigma protocols

The confidential-token proof system uses sigma protocols to establish facts about encrypted values, commitments and public keys.
Each verifier processes public points and proof data, obtains challenges from a transcript, and checks equations through curve operations.
Its result also depends on point decoding and explicit checks for the group identity.
This report examines nine such verifiers and the selected Dalek operations that they call, connecting their execution to the documented mathematical protocols.

This public development presents implementations hand-ported from Rust to purely functional Lean, together with their mathematical proofs and tests against the original Rust code.
This presentation protects the proprietary Harmonic technology used for Rust verification.
**Harmonic holds formal proofs for the actual Rust verifier implementations under the assumptions of that verification.**
[Section 2](#2-rust-implementation-and-public-lean-development) explains the relationship between the internal Rust proofs, the public Lean development and the comparison evidence.

## 1. Verification scope

The verification follows the path from the protocol equations to the implemented acceptance decision.
Properties A and B describe the two directions of that relationship, C identifies the consequences of the identity checks, and D examines proof data constructed from a witness and nonce values.
We use the following labels throughout the report:

| Property | Statement | Subject |
| --- | --- | --- |
| **A** | The specified accepting executions imply the documented equations. | Verifier execution and its observed challenges. |
| **B** | The documented equations imply acceptance under the implemented guards and the stated representation and decoding conditions. | Arbitrary proof data satisfying the algebraic check. |
| **C** | An identity at any guarded input forces rejection. | Each implemented public-point and announcement guard. |
| **D** | The witness and honest proof formulas satisfy the documented equations; acceptance holds exactly under the stated guard conditions. | Proofs formed from a witness, with all nonce values admitted. |

The accepting executions in A have a specific mathematical role.
Public-key validity has one equation, which can be recovered from one accepting execution.
The other families combine several equations into a weighted sum, so recovering every equation uses two, three or four accepting executions at pairwise-distinct folding weights.
These executions keep the proof, public inputs and primary challenge fixed; the batched families also keep the instance challenge fixed.
The literal theorem statements record these premises together with the guard, representation and decoding conditions used in B–D.

The following table identifies all nine verifier families and links each property to its proved Lean statements:

| Verifier | A | B | C | D |
| --- | --- | --- | --- | --- |
| Public-key validity | [A](theorems.md#public-key-validity-a) | [B](theorems.md#public-key-validity-b) | [C](theorems.md#public-key-validity-c) | [D](theorems.md#public-key-validity-d) |
| Zero ciphertext | [A](theorems.md#zero-ciphertext-a) | [B](theorems.md#zero-ciphertext-b) | [C](theorems.md#zero-ciphertext-c) | [D](theorems.md#zero-ciphertext-d) |
| Ciphertext–commitment equality | [A](theorems.md#ciphertext-commitment-equality-a) | [B](theorems.md#ciphertext-commitment-equality-b) | [C](theorems.md#ciphertext-commitment-equality-c) | [D](theorems.md#ciphertext-commitment-equality-d) |
| Ciphertext–ciphertext equality | [A](theorems.md#ciphertext-ciphertext-equality-a) | [B](theorems.md#ciphertext-ciphertext-equality-b) | [C](theorems.md#ciphertext-ciphertext-equality-c) | [D](theorems.md#ciphertext-ciphertext-equality-d) |
| Grouped validity with two handles | [A](theorems.md#grouped-validity-two-a) | [B](theorems.md#grouped-validity-two-b) | [C](theorems.md#grouped-validity-two-c) | [D](theorems.md#grouped-validity-two-d) |
| Grouped validity with three handles | [A](theorems.md#grouped-validity-three-a) | [B](theorems.md#grouped-validity-three-b) | [C](theorems.md#grouped-validity-three-c) | [D](theorems.md#grouped-validity-three-d) |
| Batched grouped validity with two handles | [A](theorems.md#batched-grouped-validity-two-a) | [B](theorems.md#batched-grouped-validity-two-b) | [C](theorems.md#batched-grouped-validity-two-c) | [D](theorems.md#batched-grouped-validity-two-d) |
| Batched grouped validity with three handles | [A](theorems.md#batched-grouped-validity-three-a) | [B](theorems.md#batched-grouped-validity-three-b) | [C](theorems.md#batched-grouped-validity-three-c) | [D](theorems.md#batched-grouped-validity-three-d) |
| Percentage with cap | [A](theorems.md#percentage-with-cap-a) | [B](theorems.md#percentage-with-cap-b) | [C](theorems.md#percentage-with-cap-c) | [D](theorems.md#percentage-with-cap-d) |

## 2. Rust implementation and public Lean development

The public presentation uses a hand port of the assessed Rust implementations into purely functional Lean, allowing readers to inspect the implementation, mathematical definitions, theorem statements and proof terms within this repository.
This presentation protects the proprietary Harmonic technology used for Rust verification.
Harmonic maintains internal A–D proofs for the actual Rust verifier implementations under their stated verification assumptions.
Correspondence between that hand port and the original Rust code is supported by source review and direct comparison tests.

The hand port follows the sequence of operations in Rust: public-input checks, transcript updates, challenge generation, scalar calculations, point decoding and the final group check.
Each Lean verifier returns a result together with the transcript state reached by the execution, so an early return retains the effects of the operations performed before it.
The implementation also preserves the particular Dalek algorithms selected by the Rust calls, including serial field arithmetic, coordinate representations, lookup-table operations and the separate scalar and multiscalar multiplication paths.
This fidelity includes the identity checks responsible for rejection of some honestly constructed proof data.

The mathematical proofs then give meaning to these concrete operations.
They build on the existing field, Edwards-curve and Ristretto development and establish that the direct Lean scalar and point algorithms compute the required mathematical values under explicit representation bounds.
The [Full Dalek verification run on Aristotle](https://aristotle.harmonic.fun/projects/03b697fc-d071-426b-baf2-138bfe42bf93) provides a supporting record of the verification work on Rust Dalek and its individual properties.
The verifier proofs use those operation theorems to relate the implemented checks to the protocol equations.
The D equivalences state the exact acceptance conditions for honest formulas, including the zero-nonce and cancellation cases described below.

The comparison harness executes the original Rust verifier bodies with authenticated dependencies and compares their results with the direct Lean implementations.
It also replays the transcript events recorded by Lean through Merlin, checking the challenge bytes and final transcript probes reached on successful and failing paths.
The Dalek campaigns compare low-level outputs and use independent field and group arithmetic to check the mathematical results.
The complete corpus of 197,131 case observations passed with Rust 1.98.1, the compiler pinned by the assessed Agave 4.4.2 release.
The [validation receipt](../Evidence/zk-verifier-validation.json) records the compiler identity, input hashes and results of these comparisons.
These finite results support source correspondence for the tested inputs; a universal theorem relating the hand port to Rust execution remains an additional verification obligation.
The [validation record](validation.md) gives the source versions, execution profiles, case counts and reproduction commands.

## 3. Findings

### Acceptance and the documented equations

Each verifier evaluates a group expression derived from its documented equations.
For protocols with several equations, the implementation combines their residuals using powers of a transcript-derived folding weight.
We prove the exact relationship between this expression and the multiscalar computation performed by the direct implementation.
An accepting execution therefore establishes a vanishing folded residual at the challenges observed in that execution.

The conditions of A follow from this folding step.
Evaluations at the required distinct weights determine the component residuals, which gives every documented equation for the fixed proof and public inputs.
For B, the documented equations make all residuals zero, so the folded check succeeds once the implemented guards and representation conditions hold.
This argument admits a zero primary challenge and a zero folding weight in B and D.

A describes a family of accepting executions with the stated common challenges and distinct weights.
A cryptographic argument that supplies such a family in a Fiat–Shamir experiment remains a separate obligation.
The [verifier-correctness chapter](verifier-correctness.md#acceptance-and-folding) gives the equations and the number of executions required for each family.

### Identity guards

The Rust implementations explicitly reject the group identity in selected public inputs and announcements.
We prove rejection for every position subject to such a check, following the order of the implemented guards and transcript operations.
The linked C statements also record the error and transcript state where those are characterized, making the effect of an early return visible in the result.

The accepted input domain depends on the precise set of guarded positions.
Grouped validity permits an identity final auditor key and announcement, zero ciphertext permits an identity announcement associated with the handle, and ciphertext–ciphertext equality permits identity commitment and handle points in the second ciphertext.
The batched verifiers check the original commitments before verifying the combined instance.
The commitment of that combined instance may be identity under the conditions of the corresponding acceptance results.
These cases are part of the assessed source behavior and appear in the complete [guard table](verifier-correctness.md#identity-guards).

### Acceptance of honest proofs

An honest proof is described by a witness, announcement formulas and response formulas at a designated challenge.
These formulas admit every nonce value, including zero, and we prove that they satisfy the documented equations throughout that domain.
Applying the actual verifier checks then yields an exact characterization of acceptance: the D theorems state the necessary and sufficient conditions in their conclusions.
Each of the nine families has honest inputs that trigger an implemented identity guard.

The resulting conditions describe both zero values and cancellation between scalar multiples.
For example, an announcement formed from two nonzero nonces can still be identity when its point terms cancel.
The exact point-sum conditions also describe accepted inputs with zero values in permitted positions, such as a zero opening nonce in an equality proof when the corresponding announcement remains nonidentity.
This gives a precise account of the honest inputs admitted by the source guards.
The [verifier-correctness chapter](verifier-correctness.md#acceptance-of-honest-proofs) states the conditions for each family and links them to the full witness and representation premises.

### Zero-nonce disclosure

For zero ciphertext, the honest announcement has the form $Y_P = yP$, and the response has the form $z = y + cs$, where $y$ is the nonce, $s$ is the secret and $c$ is the constructor challenge.
Choosing $y = 0$ produces an identity announcement, which causes the verifier to reject the proof, and a response satisfying $z = cs$.
Whenever the constructor challenge is nonzero, that response reveals the secret field value through $z / c = s$.

This case illustrates the importance of auditing theorem premises.
A completeness theorem with a nonidentity premise on $Y_P$ covers honest proofs with a nonzero nonce: for honest data with $P \ne 0$, that premise is equivalent to $y \ne 0$.
The zero-nonce case lies outside such a theorem, leaving a completeness gap for a constructor that admits zero.
An audit of honest acceptance must therefore establish which guard conditions follow from the witness and which impose further restrictions on the generated proof data.

The public development proves the response equation for the direct constructor with its nonce supplied as an input.
It also proves rejection of the zero-nonce output and gives the exact acceptance criterion for a zero-value ciphertext: under the stated witness, generator and representation premises, both the commitment opening and the nonce must be nonzero.
The disclosure theorem uses the challenge computed by the constructor, which remains available even when the verifier returns before reaching a challenge operation.
Random sampling and the probability of selecting zero remain obligations for a complete prover analysis.
The [constructor results](theorems.md#further-results) provide the declarations, and the [verifier-correctness chapter](verifier-correctness.md#zero-nonce-construction) explains their hypotheses.

## 4. Verification boundary

The linked proofs establish properties of the direct Lean implementations under their written premises.
Applying these public results to Rust uses the source correspondence supported by review and finite comparisons, and applying them to a deployed executable additionally requires correspondence between the assessed source and that executable.
The [deployment review](../Evidence/zk-verifier-deployment-review.md) records the observed mainnet artifact, its source attribution and the relevant runtime dependency selection.

The representation premises describe the concrete values on which the operation proofs apply.
For public points, [`RistrettoRep`](../../Math/Solanalib/Math/Curve25519Dalek/RistrettoBridge.lean#L18) includes the Edwards and Ristretto conditions, a nonzero coordinate denominator and field limbs below `2^53`.
For announcements, [`EncodedPoint`](../../Math/Solanalib/Math/Curve25519Dalek/RistrettoRepFacts.lean#L32) relates the bytes to compression of a represented group element and admits the identity.
The required stored-scalar invariants use [`Scalar.Value.WF`](../../Math/Solanalib/Specs/Curve25519Dalek/Scalar.lean#L58).
These premises appear separately from the protocol guards in the [theorem catalog](theorems.md), so readers can identify both the representation domain and the conditions governing acceptance.

The transcript interface supplies immutable append and challenge transitions, and the verifier receives already constructed generator points through the interfaces in [`SigmaCommon`](../Solanalib/Specs/SolanaZkSdk/SigmaCommon.lean).
The proofs therefore reason about the values and states produced by those supplied operations.
Formal correctness of Merlin/STROBE and construction of the hash-derived generator remain external obligations, together with challenge distributions, random sampling, complete prover execution and zero-knowledge security.

The formal Dalek operation results cover the serial/u64 profile, and the ordinary host replay supplies finite comparison evidence for the selected host execution.
Extending the formal result to SIMD implementations, runtime dispatch, timing security or physical memory erasure requires further verification of those behaviors.

## 5. Report artifacts

The report can be read from the mathematical account of verifier behavior through to the literal declarations and validation evidence.
The following files provide those views and identify the source material used by each:

| File | Content |
| --- | --- |
| [Verifier correctness](verifier-correctness.md) | The documented equations, folding argument, identity guards and exact acceptance conditions. |
| [Theorem statements](theorems.md) | Literal headers of 56 proved declarations, with links to their definitions and proof terms. |
| [Validation](validation.md) | Source versions, formal audits, comparison counts and reproduction commands. |
| [Protocol specifications](specifications/README.md) | The published mathematical specifications used for the documented checks. |
| [Provenance](provenance.json) | Source hashes, declaration locations and hashes of the quoted statements. |
