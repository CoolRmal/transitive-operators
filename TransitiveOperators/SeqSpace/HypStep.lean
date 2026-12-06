module

public import TransitiveOperators.SeqSpace.ConstructionStep
public import TransitiveOperators.SeqSpace.HypLemmas
public import TransitiveOperators.SeqSpace.HypStepAux
public import TransitiveOperators.Hypercyclic.Step

/-!
# One step of the sequence-space power recursion (§10 merged into the steps of §7 at `K = {0}`)

The recursion of `SeqSpace/Construction.lean` at `K = {0}`, with the power stage of the draft
merged into the middle of each step, exactly as `Hypercyclic/Step.lean` does for `L^p`. The state
at level `m` is a `SeqPowStage`: a `SeqStage` together with the radius `rreq` that the power
stage of step `m - 1` requests of level `m` (field `SeqPowRecord.lip_le`, a requirement on *later*
steps that the numbers of a `SeqStage` cannot carry, since `SeqStepOut.rmin_eq` fixes `rmin` of
the next stage). One step produces a `SeqPowStepOut`: a `SeqStepOut` at `K = {0}` with `V = 0`
and `r ≤ rreq`, plus the data of the power stage: time `μ`, Taylor degree `deg`, tolerance
`ξ ≤ (1/2)^m`, the estimates `est`, `bnd`, `bnd_ny`, and the request `rreq'` for the next level.

`exists_seqPowStepOut` is a leaf; its docstring gives the order of choices and the leaves of
`SeqSpace/HypLemmas.lean` it combines.
-/

@[expose] public section

noncomputable section

open Polynomial
open scoped ENNReal NNReal

namespace TransitiveOperators

/-- The state of the sequence-space power recursion at level `m`: a stage of the recursion of
§7 and the radius requested of level `m` by the power stage of step `m - 1`. -/
structure SeqPowStage (p : ℝ≥0∞) [Fact (1 ≤ p)] (m : ℕ) extends SeqStage p m where
  /-- the radius requested by the previous power stage -/
  rreq : ℝ
  rreq_pos : 0 < rreq

/-- Level `0`: the stage `SeqStage.zero` and no request. -/
def SeqPowStage.zero (p : ℝ≥0∞) [Fact (1 ≤ p)] : SeqPowStage p 0 :=
  ⟨SeqStage.zero p, 1, one_pos⟩

/-- What step `m` of the sequence-space power recursion produces: a step of §7 at `K = {0}`
with `V = 0` that meets the request `st.rreq`, and the power stage of the step. -/
structure SeqPowStepOut (p : ℝ≥0∞) [Fact (1 ≤ p)] (α ω : ℕ → ℝ) {m : ℕ} (st : SeqPowStage p m)
    extends SeqStepOut p α ω {0} st.toSeqStage where
  V_eq_zero : V = 0
  r_le_rreq : r ≤ st.rreq
  /-- the time of the power stage -/
  μ : ℕ
  /-- the Taylor degree -/
  deg : ℕ
  /-- the tolerance -/
  ξ : ℝ
  ξ_le : ξ ≤ (1 / 2) ^ m
  tail_le : expTail ((μ : ℝ) * (5 + 1)) deg ≤ ξ
  /-- the power estimate on the old level -/
  est : ∀ x : FinLp p (Fin st.d),
    ‖aeval nx.T (expPoly ((μ : ℂ) * Complex.I) deg - 1 - sched m) (S.Jlin x)‖ ≤ ξ * ‖x‖
  /-- the bound of the power returns, in the norm of the level -/
  bnd : ‖aeval nx.T (expPoly ((μ : ℂ) * Complex.I) deg - 1)‖ ≤ powBound 5 (sched m)
  /-- the bound of the power returns, in the auxiliary norm of the level -/
  bnd_ny : ∀ z, ‖nx.G (aeval nx.T (expPoly ((μ : ℂ) * Complex.I) deg - 1) z)‖ ≤
    powBound 5 (sched m) * ‖nx.G z‖
  /-- the radius requested of level `m + 1` -/
  rreq' : ℝ
  rreq'_pos : 0 < rreq'
  lip_le : lipConst (expPoly ((μ : ℂ) * Complex.I) deg - 1) (5 + 1) * rreq' ≤ ξ

/-- The next state of the sequence-space power recursion. -/
def SeqPowStepOut.next {p : ℝ≥0∞} [Fact (1 ≤ p)] {α ω : ℕ → ℝ} {m : ℕ} {st : SeqPowStage p m}
    (o : SeqPowStepOut p α ω st) : SeqPowStage p (m + 1) :=
  ⟨o.nx, o.rreq', o.rreq'_pos⟩

/-- **One step of the sequence-space power recursion** (§10, l. 2134–2229, merged into the step
of §7, l. 716–759, 1258–1289, 1349–1388, at `K = {0}`).

Order of the choices (`d = st.d`, `T = st.T`, `‖·‖_Y = ‖st.G ·‖`, `P = sched m`,
`ξ = (1/2)^m`, `ε = (1/2)^(m+1)`); steps 1–8 of `exists_seqStepOut` are repeated with the
changes indicated.

0. *No middle block*: `L = 3 d + 1` (so `2 d ≤ L`, `3 d ≤ L`), `U = 0`, so the middle action of
   the coupling is `midOp p d 0 = 0` (`midOp_zero`) on `k = 4 L - 2 d ≥ 1` coordinates; the
   middle action of the step is `V = 0` on the `k + N` coordinates of the enlarged middle.
   `res_V` (`res_zero`), `eig` (`eig_zero`) and `poly` (`poly_zero`) are immediate, and every
   request of the stage is met.
1. *Resolvents, modified representatives, radius* (steps 1–3 of `exists_seqStepOut` without
   `exists_seqMiddle`): `B`, the family `q` of `exists_modFamily_uniform` at `K = {0}`, the radius
   `r` additionally capped by `st.rreq` (`r_le_rreq`), the requests `ρreq'`, `ηreq'`, `Dreq'`,
   `Areq'` and `mod`.
2. *Coordinates* (`exists_seqPowCoordStep` with `a = α m`, `w = ω m`): `G'`, `S` on
   `ℓ^p(Fin (d + d + k))` and, for every `N`, the enlargement `G'' = G' ⊕ 1`, `S''` on
   `ℓ^p(Fin (d + d + (k + N)))`.
3. *Coupling* (`exists_seqCoupling` for `S`, `U = 0`): `θ = (1/2)^(m+2) min st.rmin r`; a cyclic
   nilpotent `T'` with `‖T' - S.diag T 0 T‖ ≤ θ / 2` in both norms, the lift `Λ` with the margin
   `η_lift = min_N` of the margins of `exists_liftField` (tolerance `ε / 4`), and the range
   conditions. Hence `‖T'‖ ≤ 5` in both norms.
4. *Fields on the unenlarged level*: lifted fields `Q_N` (`exists_liftField`) and new terms
   `Q'_N` (`exists_stepHField`), both with tolerance `ε / 4`, test radius `m + 2`; auxiliary
   bounds `st.Pbd N + ε / 4 + Mq_N` (`Mq_N = 0` for the inactive groups).
5. *Transfer margins* (`exists_seqTransferField` for `Q_N + Q'_N`, `MultField.add`, test radius
   `m + 2`, `δ = ε / 2`): `η_N`, chosen before `N` is known; `η_tr = min_N η_N`.
6. *Power stage* (`exists_seqPowerBlock` for `T'`, `G'`, `P`, with
   `η = min (θ / 2) (min η_tr (ξ / 4 / (lipConst P 6 + 1)))`): `μ` and `N`; then `G''`, `S''` of
   step 2 for this `N`, and `T''` on `ℓ^p(Fin (d + d + (k + N)))` (`d + d + (k + N) =
   (d + d + k) + N`). `inc`, `inc_ny`: `‖T'' - S''.diag T 0 T‖ ≤ η + θ / 2 ≤ θ` in both norms,
   since `S''.diag T 0 T = zeroExt ∘ S.diag T 0 T ∘ zeroExt` and `‖G' (zeroExt z)‖ ≤ ‖G'' z‖`
   (`IsExtOne`, `norm_zeroExt_le`); `‖T''‖ ≤ 5 - (1/2)^(m+1)` in both norms as `θ ≤ (1/2)^m / 4`.
7. *Transferred fields and the next stage*: `Q''_N` from step 5 for `T''`; `nx = st.succ S'' …`
   with `T''`, the fields `Q''_N`, auxiliary bounds `st.Pbd N + ε / 4 + Mq_N + ε / 2`,
   `rmin = min st.rmin r` and the requests of step 1. `approx` and `diff`: the estimates of the
   fields on the unenlarged level (`ε / 4 + ε / 4`) plus the transfer (`ε / 2`), with
   `S''.dmap F = zeroExt ∘ S.dmap F ∘ zeroExt`, `stepH α st S'' N = zeroExt ∘ stepH α st S N ∘
   zeroExt` and `‖G'' (zeroExt y)‖ = ‖G' y‖`; `Pbd_le` from `ε / 4 + ε / 2 ≤ ε`.
8. *The power fields* (`exists_seqPowerFields` with `n = d + d + (k + N)`, `ξ`, `η`): `deg`,
   `tail_le`, `est` (with `S''.Jlin x = zeroExt (S.Jlin x)`, both extensions by zero, and
   `‖S.Jlin x‖ = ‖x‖`), `bnd`, `bnd_ny`; `rreq' = ξ / (lipConst (expPoly (μ i) deg - 1) 6 + 1)`
   and `lip_le`.

About 450 lines (the proof of `exists_seqStepOut` is 260). -/
theorem exists_seqPowStepOut (p : ℝ≥0∞) [Fact (1 ≤ p)] (α ω : ℕ → ℝ) (hα0 : ∀ m, 0 < α m)
    (hα1 : ∀ m, α m < 1) (hω : ∀ m, 0 < ω m) {m : ℕ} (st : SeqPowStage p m) :
    Nonempty (SeqPowStepOut p α ω st) := by
  sorry

end TransitiveOperators
