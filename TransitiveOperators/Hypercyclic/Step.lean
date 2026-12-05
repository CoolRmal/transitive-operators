module

public import TransitiveOperators.Spectrum.ConstructionStep
public import TransitiveOperators.Hypercyclic.PowerLemma
public import TransitiveOperators.Hypercyclic.Orbit

/-!
# One step of the power recursion (§10 merged into the steps of §3 at `K = {0}`)

The recursion of `Spectrum/Construction.lean` at `K = {0}`, with the power stage of the draft
merged into each ordinary step. The state at level `m` is a `PowStage`: a `Stage` of §7 together
with the radius `rreq` that the power stage of step `m - 1` requests of level `m` (field
`PowRecord.lip_le`: the future increments must be small against the Lipschitz constant of
`z ↦ e^{i μ z}` on the ball of radius `6`, a requirement on *later* steps that the numbers of a
`Stage` cannot carry, since `StepOut.rmin_eq` fixes `rmin` of the next stage). One step produces a
`PowStepOut`: a `StepOut` at `K = {0}` with `V = 0` and `r ≤ rreq`, plus the data of the power
stage of the step: time `μ`, Taylor degree `deg`, tolerance `ξ = (1/2)^m`, the estimates `est`,
`bnd`, and the request `rreq'` for the next level.

## The step (`exists_powStepOut`), in the order of choices

Stage `st` at level `m` with nilpotent `T` on `d` coordinates, `P = sched m`, `ξ = (1/2)^m`.

0. *No middle block*: `L = 2 d + 1`, `U = 0` (no path lemma at `K = {0}`), `V = 0`. Then `res_V`,
   `eig` (any unit vector of the middle) and `poly` (`aeval 0 q = 0` for `q(0) = 0`) are trivial.
1. *Resolvent bound, modified representatives, radius*: as in `exists_stepOut`
   (`exists_modFamily_uniform` at `K = {0}`), but with `r = min (r of exists_stepOut) st.rreq`.
2. *Coupling*: `θ = (1/2)^(m+2) min st.rmin r`, `ηl = (1/2)^(m+2) st.etaFac`; a basis `fs` of
   the actions of `T` with constant `Clin` (`exists_lift_basis`, from `T` alone); `lemma2A_op`
   with `V₁ = V₂ = 0`, tolerance `θ / 2` and lift tolerance `ηl / (2 Clin)` gives a cyclic
   nilpotent `S` on `Fin 4 × Fin L` with exact reachability of the last slot; fix lifts `ks i`,
   `ks' i` of the basis pairs `(fs i (T), 0)`, `(0, fs i (T))` for `S`.
3. *Margins*, chosen on the old step, before the number `N` of new coordinates is known:
   `exists_intro_family` for `S` (with `(1/2)^m / 8`) gives finitely many witnesses `F`. With
   `Λ` the largest `lipConst f 6` over `f ∈ F` and the `ks i`, `ks' i`, put
   `δ = min (θ / 2) (min_i ηl ‖fs i (T)‖ / (2 Clin (Λ + 1))) ((1/2)^m / (8 (Λ + 1)))
   (ξ / (4 (lipConst P 6 + 1)))`. These margins only involve polynomials and the number
   `‖s - S ⊕ 0‖`, so they transfer to the enlarged step on `Fin (4 L) ⊕ Fin N` whatever `N` is
   (`f(S ⊕ 0) = f(S) ⊕ 0` for `f(0) = 0`, and the targets and `diag` of the enlarged step are
   those of the old step `⊕ 0`). A margin obtained from an existential perturbation lemma
   applied to the enlarged step would depend on `N`, which is chosen after it: circular.
4. *Power stage*: `exists_powerBlock` for `S` (reindexed to `Fin (4 L)`), `P`, and
   `η = min δ (ξ / 4) (1/2)` gives `μ₀`; take `μ = μ₀`, and `N`, `s`, `Z`. Then
   `T' = s` reindexed to `Fin (4 L + N)`, children the two slots.
5. *Degree and request*: `deg` with `expTail (6 μ) deg ≤ ξ / 4` (`exists_expTail_le`);
   `rreq' = ξ / (lipConst (expPoly (μ i) deg - 1) 6 + 1)`.

The fields: `inc` from `θ / 2 + δ ≤ θ`; `lift` from `OrdStep.lift_of_basis` on the enlarged
step (the basis lifts `ks i (s) ≈ ks i (S) ⊕ 0` have tolerance `2 · ηl / (2 Clin)`, so every pair
has tolerance `Clin · ηl / Clin = ηl`); `intro` from `intro_of_family`
(`(1/2)^m/8 + (1/2)^m/8 = (1/2)^m/4`, `Mbd = max_F ‖f(S)‖ + 1`);
`est`: on `J x` (supported in the old coordinates)
`e^{iμ s} - 1 - P(s) = (e^{iμ s} - ((1 + P(S)) ⊕ Z)) + (0 ⊕ (Z - 1)) + (P(S ⊕ 0) - P(s))`,
the middle term vanishes on `J x`, so the error is at most `η + lipConst P 6 · δ + expTail ≤ ξ`;
`bnd`: `‖e^{iμ s} - 1‖ ≤ max (‖P(S)‖, ‖Z‖ + 1) + η ≤ powBound 5 P - 1/2`, plus the tail.
`‖T'‖ ≤ 5 - (1/2)^(m+1)` as in `exists_stepOut`.

Block computations needed in the proof (not yet stated): `coordStep` on `Fin (4 L + N)` with the
slot children is the old `coordStep` with `N` more middle coordinates, `diag (A, 0, B)` is the old
one `⊕ 0`, and block-diagonal operators on `ℓ^p` direct sums have the larger of the two norms.
-/

@[expose] public section

noncomputable section

open Polynomial Matrix
open scoped ENNReal

namespace TransitiveOperators

section stable

variable {p : ℝ≥0∞} {E M E' : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E] [NormedAddCommGroup M] [NormedSpace ℂ M] [FiniteDimensional ℂ M]
  [NormedAddCommGroup E'] [NormedSpace ℂ E'] [FiniteDimensional ℂ E'] (S : OrdStep p E M E')

/-- **New target families with finitely many witnesses.** The compactness argument behind
`OrdStep.exists_intro_bound` gives finitely many polynomials serving all targets; unlike a bound
on `‖f(t)‖`, this survives small perturbations of `t` (`OrdStep.intro_of_family`). -/
theorem OrdStep.exists_intro_family (t : E' →L[ℂ] E')
    (hreach : ∀ z : E', S.fst z ≠ 0 → ∀ w : E, ∃ f : ℂ[X], f.coeff 0 = 0 ∧
      aeval t f z = S.tri 0 0 w)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ F : Finset ℂ[X], (∀ f ∈ F, f.coeff 0 = 0) ∧
      ∀ b : E, ‖b‖ = 1 → ∀ z : E', ∃ f ∈ F, ‖aeval t f z - S.target b z‖ ≤ ε * ‖z‖ := by
  sorry

omit [FiniteDimensional ℂ E] [FiniteDimensional ℂ M] [FiniteDimensional ℂ E'] in
/-- Finitely many witnesses survive a perturbation of `t` that is small against their Lipschitz
constants. -/
theorem OrdStep.intro_of_family {t t' : E' →L[ℂ] E'} {F : Finset ℂ[X]} {ε C δ : ℝ}
    (hF : ∀ b : E, ‖b‖ = 1 → ∀ z : E', ∃ f ∈ F, ‖aeval t f z - S.target b z‖ ≤ ε * ‖z‖)
    (ht : ‖t‖ ≤ C) (ht' : ‖t'‖ ≤ C) (hδ : ∀ f ∈ F, lipConst f C * ‖t' - t‖ ≤ δ)
    (b : E) (hb : ‖b‖ = 1) (z : E') :
    ∃ f ∈ F, ‖aeval t' f‖ ≤ ‖aeval t f‖ + δ ∧
      ‖aeval t' f z - S.target b z‖ ≤ (ε + δ) * ‖z‖ := by
  obtain ⟨f, hfF, hf⟩ := hF b hb z
  have hd : ‖aeval t' f - aeval t f‖ ≤ δ := (norm_aeval_sub_aeval_le f ht' ht).trans (hδ f hfF)
  refine ⟨f, hfF, ?_, ?_⟩
  · calc ‖aeval t' f‖ = ‖aeval t f + (aeval t' f - aeval t f)‖ := by congr 1; abel
      _ ≤ ‖aeval t f‖ + ‖aeval t' f - aeval t f‖ := norm_add_le _ _
      _ ≤ ‖aeval t f‖ + δ := by linarith
  · calc ‖aeval t' f z - S.target b z‖ =
          ‖(aeval t' f - aeval t f) z + (aeval t f z - S.target b z)‖ := by
          rw [_root_.sub_apply]; congr 1; abel
      _ ≤ ‖(aeval t' f - aeval t f) z‖ + ‖aeval t f z - S.target b z‖ := norm_add_le _ _
      _ ≤ δ * ‖z‖ + ε * ‖z‖ := add_le_add (((aeval t' f - aeval t f).le_opNorm z).trans
          (mul_le_mul_of_nonneg_right hd (norm_nonneg _))) hf
      _ = (ε + δ) * ‖z‖ := by ring

/-- **A basis of the actions `f(t)`, `f(0) = 0`, with coefficients bounded by the operator
norm.** The actions form a finite-dimensional space; take a basis `fs i (t)` of it, and use the
equivalence of the operator norm with the norm `∑ ‖a i‖ ‖fs i (t)‖` (the argument at the start of
the proof of `lemma2A_op`). The constant `Clin` depends on `t` only, so the power step can fix it
before it knows the enlarged step. -/
theorem exists_lift_basis (t : E →L[ℂ] E) :
    ∃ (Clin : ℝ) (n : ℕ) (fs : Fin n → ℂ[X]), 1 ≤ Clin ∧ (∀ i, (fs i).coeff 0 = 0) ∧
      (∀ i, aeval t (fs i) ≠ 0) ∧ ∀ f : ℂ[X], f.coeff 0 = 0 → ∃ a : Fin n → ℂ,
        aeval t f = ∑ i, a i • aeval t (fs i) ∧
        ∑ i, ‖a i‖ * ‖aeval t (fs i)‖ ≤ Clin * ‖aeval t f‖ := by
  sorry

/-- **Linear lifts.** If the pairs `(fs i (t), 0)` and `(0, fs i (t))` of a basis as in
`exists_lift_basis` have lifts `ks i (s)`, `ks' i (s)` of relative tolerance `η`, then every pair
`(f(t), g(t))` has the lift `∑ (a i ks i + b i ks' i)(s)` of tolerance `Clin η`. Only finitely
many lifts are involved, so this survives perturbations of `s` that are small against their
Lipschitz constants, and extra middle coordinates on which `s` vanishes do not matter. -/
theorem OrdStep.lift_of_basis {t : E →L[ℂ] E} {s : E' →L[ℂ] E'} {Clin η : ℝ} {n : ℕ}
    {fs ks ks' : Fin n → ℂ[X]}
    (hbasis : ∀ f : ℂ[X], f.coeff 0 = 0 → ∃ a : Fin n → ℂ,
      aeval t f = ∑ i, a i • aeval t (fs i) ∧
      ∑ i, ‖a i‖ * ‖aeval t (fs i)‖ ≤ Clin * ‖aeval t f‖)
    (hks : ∀ i, (ks i).coeff 0 = 0) (hks' : ∀ i, (ks' i).coeff 0 = 0) (hη : 0 ≤ η)
    (hk : ∀ i, ‖aeval s (ks i) - S.diag (aeval t (fs i)) 0 0‖ ≤ η * ‖aeval t (fs i)‖)
    (hk' : ∀ i, ‖aeval s (ks' i) - S.diag 0 0 (aeval t (fs i))‖ ≤ η * ‖aeval t (fs i)‖)
    (f g : ℂ[X]) (hf : f.coeff 0 = 0) (hg : g.coeff 0 = 0) :
    ∃ k : ℂ[X], k.coeff 0 = 0 ∧
      ‖aeval s k - S.diag (aeval t f) 0 (aeval t g)‖ ≤
        Clin * η * (‖aeval t f‖ + ‖aeval t g‖) := by
  obtain ⟨a, haf, ha⟩ := hbasis f hf
  obtain ⟨b, hbg, hb⟩ := hbasis g hg
  refine ⟨∑ i, (a i • ks i + b i • ks' i), ?_, ?_⟩
  · simp [hks, hks']
  -- `(A, B) ↦ diag A 0 B` is linear
  let Φ : (E →L[ℂ] E) × (E →L[ℂ] E) →ₗ[ℂ] (E' →L[ℂ] E') :=
    { toFun := fun AB => S.diag AB.1 0 AB.2
      map_add' := fun AB AB' => by rw [S.diag_add, add_zero]; rfl
      map_smul' := fun r AB => by rw [RingHom.id_apply, S.diag_smul, smul_zero]; rfl }
  have hΦ : ∀ A B, Φ (A, B) = S.diag A 0 B := fun _ _ => rfl
  have hpair : (aeval t f, aeval t g) = ∑ i, (a i • (aeval t (fs i), (0 : E →L[ℂ] E)) +
      b i • ((0 : E →L[ℂ] E), aeval t (fs i))) := by
    refine Prod.ext ?_ ?_ <;> simp [haf, hbg, Prod.fst_sum, Prod.snd_sum]
  have hdiag : S.diag (aeval t f) 0 (aeval t g) =
      ∑ i, (a i • S.diag (aeval t (fs i)) 0 0 + b i • S.diag 0 0 (aeval t (fs i))) := by
    rw [← hΦ, hpair, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_add, map_smul, map_smul, hΦ, hΦ]
  have heq : aeval s (∑ i, (a i • ks i + b i • ks' i)) - S.diag (aeval t f) 0 (aeval t g) =
      ∑ i, (a i • (aeval s (ks i) - S.diag (aeval t (fs i)) 0 0) +
        b i • (aeval s (ks' i) - S.diag 0 0 (aeval t (fs i)))) := by
    rw [hdiag, map_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [map_add, map_smul, smul_sub]
    abel
  rw [heq]
  calc _ ≤ ∑ i, (‖a i‖ * (η * ‖aeval t (fs i)‖) + ‖b i‖ * (η * ‖aeval t (fs i)‖)) := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [norm_smul]; exact mul_le_mul_of_nonneg_left (hk i) (norm_nonneg _)
        · rw [norm_smul]; exact mul_le_mul_of_nonneg_left (hk' i) (norm_nonneg _)
    _ = η * (∑ i, ‖a i‖ * ‖aeval t (fs i)‖) + η * (∑ i, ‖b i‖ * ‖aeval t (fs i)‖) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        ring
    _ ≤ η * (Clin * ‖aeval t f‖) + η * (Clin * ‖aeval t g‖) :=
        add_le_add (mul_le_mul_of_nonneg_left ha hη) (mul_le_mul_of_nonneg_left hb hη)
    _ = Clin * η * (‖aeval t f‖ + ‖aeval t g‖) := by ring

end stable

/-- The state of the power recursion at level `m`: a stage of the recursion of §7 and the radius
requested of level `m` by the power stage of step `m - 1`. -/
structure PowStage (p : ℝ≥0∞) [Fact (1 ≤ p)] (m : ℕ) extends Stage p m where
  /-- the radius requested by the previous power stage -/
  rreq : ℝ
  rreq_pos : 0 < rreq

/-- Level `0`: the stage `Stage.zero` and no request. -/
def PowStage.zero (p : ℝ≥0∞) [Fact (1 ≤ p)] : PowStage p 0 := ⟨Stage.zero p, 1, one_pos⟩

/-- What step `m` of the power recursion produces: a step of §7 at `K = {0}` with `V = 0` that
meets the request `st.rreq`, and the power stage of the step. -/
structure PowStepOut (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤) {m : ℕ} (st : PowStage p m)
    extends StepOut p hp {0} st.toStage where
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
    ‖aeval (matOp p nx.T) (expPoly ((μ : ℂ) * Complex.I) deg - 1 - sched m)
      ((coordStep p hp ch).J x)‖ ≤ ξ * ‖x‖
  /-- the bound of the power returns -/
  bnd : ‖aeval (matOp p nx.T) (expPoly ((μ : ℂ) * Complex.I) deg - 1)‖ ≤ powBound 5 (sched m)
  /-- the radius requested of level `m + 1` -/
  rreq' : ℝ
  rreq'_pos : 0 < rreq'
  lip_le : lipConst (expPoly ((μ : ℂ) * Complex.I) deg - 1) (5 + 1) * rreq' ≤ ξ

/-- The next state of the power recursion. -/
def PowStepOut.next {p : ℝ≥0∞} [Fact (1 ≤ p)] {hp : p ≠ ⊤} {m : ℕ} {st : PowStage p m}
    (o : PowStepOut p hp st) : PowStage p (m + 1) :=
  ⟨o.nx, o.rreq', o.rreq'_pos⟩

/-- **One step of the power recursion** (see the module docstring for the order of choices). -/
theorem exists_powStepOut (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤) {m : ℕ} (st : PowStage p m) :
    Nonempty (PowStepOut p hp st) := by
  sorry

end TransitiveOperators
