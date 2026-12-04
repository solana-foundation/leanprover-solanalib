# Verifier correctness

The A–D results connect the direct Lean implementations of the nine sigma verifiers to their protocol equations and acceptance conditions.
This chapter develops that connection in the order needed to understand it: the mathematical meaning of the inputs, the equations checked by the implementation, the identity guards, and the consequences for honestly constructed proof data.
The [report overview](README.md#1-verification-scope) defines the four obligations, and the [theorem catalog](theorems.md) gives their literal declarations with every premise.
The published mathematical specifications are retained in the [specification directory](specifications/README.md).

## Mathematical setting

The scalar field is $F = \mathbb{Z}/\ell\mathbb{Z}$, with $\ell = 2^{252} + 27742317777372353535851937790883648493$.
The group is the quotient of the even Edwards points by the order-four torsion subgroup, which gives the mathematical setting for Ristretto operations.
We reuse the Lean construction of this group and the proof that its order is $\ell$ in the [Ristretto group module](../../Math/Solanalib/Math/Curve25519Dalek/Ristretto/Group.lean).
The concrete operation proofs relate the represented Dalek values to elements of this group, allowing the verifier computations to be interpreted as the equations below.

The symbols $G$ and $H$ denote the represented value and blinding generators.
A public key is denoted by $P$, a commitment by $C$, and a decryption handle by $D$.
A secret key $s$ satisfies $sP = H$.
A ciphertext with value $x$ and opening $r$ has commitment $C = xG + rH$ and handle $D = rP$.
The symbols $Y_i$ denote announcements, and the symbols $z_i$ denote responses.
The primary challenge is denoted by $c$.
The scalar $w$ folds the equations, and the scalar $t$ combines the two instances in batched verification.
All scalar expressions below are evaluated in $F$.

## Documented equations

Each specification describes a check involving the public inputs, the announcements and responses in the proof, and the primary challenge.
The following table states those checks for the base protocols:

| Protocol | Documented check |
| --- | --- |
| Public-key validity | $Y = zH - cP$. |
| Zero ciphertext | $Y_P = zP - cH$ and $Y_D = zD - cC$. |
| Ciphertext–commitment equality | $Y_0 = z_s P - cH$; $Y_1 = z_x G + z_s D - cC_{\mathrm{ct}}$; $Y_2 = z_x G + z_r H - cC_{\mathrm{comm}}$. |
| Ciphertext–ciphertext equality | $Y_0 = z_s P_f - cH$; $Y_1 = z_x G + z_s D_f - cC_f$; $Y_2 = z_x G + z_r H - cC_s$; $Y_3 = z_r P_s - cD_s$. |
| Grouped validity with two handles | $Y_0 = z_r H + z_x G - cC$; $Y_1 = z_r P_f - cD_f$; $Y_2 = z_r P_s - cD_s$. |
| Grouped validity with three handles | $Y_0 = z_r H + z_x G - cC$; $Y_1 = z_r P_f - cD_f$; $Y_2 = z_r P_s - cD_s$; $Y_3 = z_r P_t - cD_t$. |
| Percentage with cap | $Y_{\max} = z_{\max} H - c_{\max}(C_{\max} - mG)$; $Y_\delta = z_x G + z_\delta H - c_{\mathrm{eq}} C_\delta$; $Y_{\mathrm{claimed}} = z_x G + z_{\mathrm{claimed}} H - c_{\mathrm{eq}} C_{\mathrm{claimed}}$, with $c_{\mathrm{eq}} = c - c_{\max}$. |

The repeated response coefficients express the shared witnesses in these equations.
For example, the response $z_x$ occurs in both commitment equations of ciphertext–commitment equality, reflecting the common value asserted by the protocol.
The percentage verifier uses the same response $z_x$ in the delta and claimed-value equations for the same reason.

Each batched verifier first uses the instance challenge $t$ to compute $C(t) = C_{\mathrm{lo}} + tC_{\mathrm{hi}}$ and $D_i(t) = D_{i,\mathrm{lo}} + tD_{i,\mathrm{hi}}$.
It then applies the grouped-validity equations to those combined points.
This order determines the scope of A for batching: the result gives the documented equations of the combined instance at the fixed value of $t$.

## Acceptance and folding

We define a residual as the right side of a documented equation minus its announcement.
The ordinary folded check has the form

$$E_0 + wE_1 + w^2 E_2 + \cdots = 0.$$

The percentage verifier uses the source sign convention

$$-E_{\max} + wE_\delta + w^2 E_{\mathrm{claimed}} = 0.$$

The direct Dalek proofs identify the implemented multiscalar operation with this group sum.
An accepting execution has therefore reached a zero folded residual after passing the implemented guards and successfully decoding the announcements.
This interpretation supplies the common starting point for A and B.

For B, every documented equation makes its corresponding residual zero, so the folded check succeeds for every folding weight, including zero.
The guard, representation and decoding conditions then establish successful execution of the whole verifier.
For A, the proof gathers the vanishing folded residuals from executions at distinct weights and applies a Vandermonde argument to recover the individual equations.
The required number of weights follows from the number of residuals in the folded expression.
The following table gives the number of accepting executions used for that recovery:

| Verifier | Accepting executions for A |
| --- | ---: |
| Public-key validity | 1 |
| Zero ciphertext | 2 |
| Ciphertext–commitment equality | 3 |
| Ciphertext–ciphertext equality | 4 |
| Grouped validity with two handles | 3 |
| Grouped validity with three handles | 4 |
| Batched grouped validity with two handles | 3 |
| Batched grouped validity with three handles | 4 |
| Percentage with cap | 3 |

The proof object, public inputs and primary challenge are fixed across these executions.
The two batched families also fix the instance challenge.
A probabilistic Fiat–Shamir argument providing the required accepting executions remains a separate obligation.

## Identity guards

The identity guards add concrete conditions to the algebraic check.
Public-point guards test identity through the point representation, and announcement guards compare compressed bytes with the identity encoding before appending those bytes to the transcript.
The remaining announcement encodings proceed to decompression, where malformed encodings can cause a later failure.
We prove C for the following complete guard sets:

| Verifier | Guarded public points | Guarded announcements |
| --- | --- | --- |
| Public-key validity | $P$ | $Y$ |
| Zero ciphertext | $P$, $C$, $D$ | $Y_P$ |
| Ciphertext–commitment equality | $P$, $C_{\mathrm{ct}}$, $D$, $C_{\mathrm{comm}}$ | $Y_0$, $Y_1$, $Y_2$ |
| Ciphertext–ciphertext equality | $P_f$, $P_s$, $C_f$, $D_f$ | $Y_0$, $Y_1$, $Y_2$, $Y_3$ |
| Grouped validity with two handles | $P_f$, $C$ | $Y_0$, $Y_1$ |
| Grouped validity with three handles | $P_f$, $P_s$, $C$ | $Y_0$, $Y_1$, $Y_2$ |
| Batched grouped validity with two handles | $P_f$, $C_{\mathrm{lo}}$, $C_{\mathrm{hi}}$ | $Y_0$, $Y_1$ |
| Batched grouped validity with three handles | $P_f$, $P_s$, $C_{\mathrm{lo}}$, $C_{\mathrm{hi}}$ | $Y_0$, $Y_1$, $Y_2$ |
| Percentage with cap | $C_{\max}$, $C_\delta$, $C_{\mathrm{claimed}}$ | $Y_{\max}$, $Y_\delta$, $Y_{\mathrm{claimed}}$ |

The raw rejection statements leave the other inputs unrestricted, so they also cover proof data with several simultaneous faults.
In such a case, the first failure reached in source order determines the error and returned transcript state.
Public-key validity absorbs the context and domain separator before its public identity check; the other eight families perform their public identity checks before context absorption.
The statements that characterize an exact error and state retain this ordering, including the transcript effects of the operations completed before rejection.

The guard sets permit several protocol cases involving identity points.
The handle announcement $Y_D$ may be identity in zero ciphertext.
The second ciphertext in ciphertext–ciphertext equality may have identity commitment and handle points.
The final auditor key and announcement, together with every handle, may be identity in grouped validity.

For the batched verifiers, the placement of the guards matters because combining two nonidentity points can produce identity.
The code guards the two component commitments and permits an identity combined commitment in the internal grouped verification.
The [two-handle](theorems.md#batch-two-identity) and [three-handle](theorems.md#batch-three-identity) results prove acceptance under the stated representation and honest-formula conditions with observed batch challenge $t = -1$.
These theorems describe acceptance conditional on that observed challenge; obtaining the challenge from a particular transcript provider remains part of the provider analysis.

## Acceptance of honest proofs

The predicates for honest proofs specify the witness relations, announcement formulas and response formulas for each protocol.
They admit every nonce value and identity encodings, so the algebraic proof of the documented equations covers zero nonces and cancelling point terms.
The D equivalences then state exactly which of these honest inputs the implemented guards admit.
Putting the necessary and sufficient conditions in the conclusions makes the rejection cases visible when reading the theorem.

The scalar $y$ denotes a single nonce.
The scalars $y_s$, $y_x$ and $y_r$ denote the nonces associated with the secret, value and opening responses.
The representations of the public points and generators remain premises.
The required canonical stored scalars are the response $z$ in public-key validity and zero ciphertext, the response $z_s$ in the equality verifiers, the responses $z_r$ and $z_x$ in grouped and batched validity, and the transmitted challenge $c_{\max}$ in percentage with cap.
The source operations establish the remaining intermediate scalar invariants.

Under those representation conditions and the corresponding witness and honest proof formulas, the following conditions are equivalent to acceptance:

| Verifier | Exact condition in D |
| --- | --- |
| Public-key validity | For $P = aH$ and $Y = yH$, acceptance holds iff $a \ne 0$ and $y \ne 0$, under $H \ne 0$. A consistent keypair with nonzero secret gives the condition $y \ne 0$. |
| Zero ciphertext | For $sP = H$ and $C = sD$, acceptance holds iff $C \ne 0$ and $y \ne 0$, under $H \ne 0$. A zero-value commitment $C = rH$ gives the condition $r \ne 0$ and $y \ne 0$. |
| Ciphertext–commitment equality | Under $H \ne 0$, acceptance holds iff $C_{\mathrm{ct}} \ne 0$, $D \ne 0$, $C_{\mathrm{comm}} \ne 0$, $y_s \ne 0$, $y_x G + y_s D \ne 0$, and $y_x G + y_r H \ne 0$. |
| Ciphertext–ciphertext equality | Under $H \ne 0$, acceptance holds iff $P_s \ne 0$, $C_f \ne 0$, $D_f \ne 0$, $y_s \ne 0$, $y_r \ne 0$, $y_x G + y_s D_f \ne 0$, and $y_x G + y_r H \ne 0$. |
| Grouped validity with two handles | Acceptance holds iff $P_f \ne 0$, $C \ne 0$, $y_r \ne 0$, and $y_r H + y_x G \ne 0$. |
| Grouped validity with three handles | Acceptance holds iff $P_f \ne 0$, $P_s \ne 0$, $C \ne 0$, $y_r \ne 0$, and $y_r H + y_x G \ne 0$. |
| Batched grouped validity with two handles | Acceptance holds iff $P_f \ne 0$, $C_{\mathrm{lo}} \ne 0$, $C_{\mathrm{hi}} \ne 0$, $y_r \ne 0$, and $y_r H + y_x G \ne 0$. |
| Batched grouped validity with three handles | Acceptance holds iff $P_f \ne 0$, $P_s \ne 0$, $C_{\mathrm{lo}} \ne 0$, $C_{\mathrm{hi}} \ne 0$, $y_r \ne 0$, and $y_r H + y_x G \ne 0$. |
| Percentage with cap | In either honest branch, acceptance holds iff $C_{\max}$, $C_\delta$, $C_{\mathrm{claimed}}$, $Y_{\max}$, $Y_\delta$ and $Y_{\mathrm{claimed}}$ are all nonzero. |

The witness and honest-formula records in the [theorem catalog](theorems.md) carry the full equations underlying each row.
For ciphertext–commitment equality, the witness is $sP = H$, $C_{\mathrm{ct}} = xG + sD$, and $C_{\mathrm{comm}} = xG + rH$.
For ciphertext–ciphertext equality, it is $sP_f = H$, $C_f = xG + sD_f$, $C_s = xG + rH$, and $D_s = rP_s$.
For grouped validity, it is $C = xG + rH$ and $D_i = rP_i$.
For batching, each original instance has its own value and opening, and the response formulas use $x_{\mathrm{lo}} + t x_{\mathrm{hi}}$ and $r_{\mathrm{lo}} + t r_{\mathrm{hi}}$.

The nonzero point-sum conditions capture the value of each announcement after combining its scalar multiples.
The [cancellation theorem](theorems.md#nonce-cancellation) gives an algebraic instance in which two nonzero nonces produce an identity sum, explaining why the sum itself appears in the acceptance condition.
These exact conditions also identify accepted inputs with zero values in selected positions.
For example, ciphertext–commitment equality permits $y_r = 0$ when the corresponding announcement $y_x G$ is nonzero, and grouped validity permits zero handles, a zero opening, and a zero value nonce whenever the remaining conditions in the table hold.

The percentage result covers the maximum branch and the equality branch.
In the maximum branch, the witness is $C_{\max} = mG + r_p H$.
The real announcement is $Y_{\max} = y_{\max}H$, the challenge share is $c_{\max} = c - c_{\mathrm{eq}}$, and the response is $z_{\max} = y_{\max} + c_{\max}r_p$.
The simulated equality announcements satisfy the two remaining documented equations.
In the equality branch, the witness opens $C_\delta$ and $C_{\mathrm{claimed}}$ to the same value.
The real announcements are $Y_\delta = y_x G + y_\delta H$ and $Y_{\mathrm{claimed}} = y_x G + y_{\mathrm{claimed}} H$.
The maximum announcement is formed by simulation of its documented equation.
The [branch statements](theorems.md#percentage-with-cap-d) retain each formula and its representation hypotheses.

## Zero-nonce construction

The zero-nonce finding concerns how the prover constructs a response from its secret and randomness.
The direct function [`ZeroCiphertextProof.createWithNonce`](../Solanalib/Specs/SolanaZkSdk/ZeroCiphertextDirect.lean#L109) makes that part of the source constructor available for verification with the nonce supplied as an input.
It computes the announcements with the Dalek point operations, compresses them, obtains the primary challenge from the constructor transcript, and computes the scalar response in the source order.

For a zero nonce, the equations are

$$Y_P = 0, \qquad Y_D = 0, \qquad z = cs.$$

The represented public key and the implemented announcement guard establish rejection of this output.
The [zero-nonce rejection theorem](theorems.md#constructor-zero-nonce) states that result.
For a nonzero constructor challenge, the [secret-recovery theorem](theorems.md#constructor-disclosure) proves

$$z / c = s.$$

The secret-recovery theorem concerns the response produced by the constructor and requires a nonzero constructor challenge.
Its conclusion gives the secret field value recoverable from those two values.
This choice of challenge is significant because the verifier can return during announcement validation before reaching a challenge operation: the constructor has already computed the challenge used in the disclosed response.

The [constructor acceptance theorem](theorems.md#constructor-acceptance) retains the witness equation, point representations, canonical nonce, nonzero generator and the zero-value commitment formula.
Its conclusion states that acceptance is equivalent to a nonzero opening and a nonzero nonce.
Random sampling and the probability of selecting zero belong to the complete prover and remain external to this deterministic constructor result.

The [public-key counterexample](theorems.md#public-key-zero-nonce) also constructs a proof from the honest zero-nonce formulas and proves rejection with the specified error and transcript state.

## Dalek operation proofs

The verifier proofs rely on the mathematical meaning of the concrete scalar and point operations reached by the code.
The [Full Dalek run on Aristotle](https://aristotle.harmonic.fun/projects/03b697fc-d071-426b-baf2-138bfe42bf93) records the associated Rust verification work and its individual properties.
In this public development, the following Lean proofs connect the direct operation implementations to field arithmetic and the Ristretto group:

| Operations | Proof sources |
| --- | --- |
| Scalar arithmetic, reduction and canonicality | [Scalar operations](../../Math/Solanalib/Math/Curve25519Dalek/ScalarOperations.lean), [wide reduction](../../Math/Solanalib/Math/Curve25519Dalek/ScalarWide.lean), [constructors](../../Math/Solanalib/Math/Curve25519Dalek/ScalarConstructors.lean). |
| Serial field arithmetic and root calculations | [Field multiplication](../../Math/Solanalib/Math/Curve25519Dalek/FieldMultiplication.lean), [squaring](../../Math/Solanalib/Math/Curve25519Dalek/FieldSquaring.lean), [inverse-square-root completeness](../../Math/Solanalib/Math/Curve25519Dalek/FieldSqrtComplete.lean). |
| Ristretto encoding and decoding | [Decoding](../../Math/Solanalib/Math/Curve25519Dalek/RistrettoDecoding.lean), [encoding](../../Math/Solanalib/Math/Curve25519Dalek/RistrettoEncoding.lean), [roundtrip](../../Math/Solanalib/Math/Curve25519Dalek/RistrettoRoundtrip.lean). |
| Point addition, subtraction and variable-base multiplication | [Ristretto operations](../../Math/Solanalib/Math/Curve25519Dalek/RistrettoOperations.lean), [variable-base multiplication](../../Math/Solanalib/Math/Curve25519Dalek/VariableBase.lean). |
| Variable-time and constant-time multiscalar multiplication | [Variable-time Straus](../../Math/Solanalib/Math/Curve25519Dalek/StrausGeneric.lean), [Ristretto multiscalar interpretation](../../Math/Solanalib/Math/Curve25519Dalek/RistrettoMsm.lean), [constant-time Straus](../../Math/Solanalib/Math/Curve25519Dalek/ConstantTimeStraus.lean). |

The selected variable-time sigma calls use the width-five Straus algorithm.
The zero-ciphertext verifier uses the six-term constant-time multiscalar operation.
The batched verifiers also use variable-base scalar multiplication when combining instances.
The proofs preserve these source algorithms and establish their group interpretations.
The names of the constant-time algorithms identify the source implementations; timing security remains an external obligation.
