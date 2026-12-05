module

public import TransitiveOperators.Polynomial.Twist

/-!
# Prescribed prime divisors on a record (§12, Theorem `prime`)

Section 12 of the manuscript ("Recovering an operator from a polynomial image", "Preserving the
exclusions"). The data `PolyData P 𝔯` on a record for `K = {0}` with zero middle actions are

* for every `ℓ ∈ P` a twist by `e^{2πi/ℓ}` (`Twist.lean`; the power `G ^ (q / ℓ)` of the gradings
  of order `q`, from the first level at which `ℓ ∣ q`);
* the *recovery estimates*: every admissible `f` (no constant term, positive degree, not a
  polynomial in `z ^ ℓ` for `ℓ ∈ P`) and every `ε > 0` have a level `m` and a polynomial `r`
  with `r(0) = 0`, `‖(r ∘ f - z)(t m)‖ ≤ ε` and `lipConst (r ∘ f - z) (bound + 1) · r m ≤ ε`.

On the limit `T` (with `‖T - R m‖ ≤ r m` and `R m` extending `t m` with zero middles) the
recovery estimates give `‖r(f(T)) - T‖ ≤ 2 ε` (`norm_aeval_T_le`), so every closed
`f(T)`-invariant subspace is `T`-invariant and `f(T)` is transitive
(`isTransitive_aeval_of_approx`). Constants are never transitive, and the twists exclude the
polynomials in `z ^ ℓ` (`TwistData.not_isTransitive_aeval_expand`).
-/

@[expose] public section

noncomputable section

open Filter Topology Polynomial
open scoped ENNReal NNReal

namespace TransitiveOperators

/-- The polynomials whose transitivity is forced: no constant term, positive degree, and not a
polynomial in `z ^ ℓ` for any `ℓ ∈ P`. -/
def Admissible (P : Set ℕ) (f : ℂ[X]) : Prop :=
  f.coeff 0 = 0 ∧ 0 < f.natDegree ∧ ∀ ℓ ∈ P, f ∉ Set.range (expand ℂ ℓ)

/-- Removing the constant term of a nonconstant polynomial outside the excluded subalgebras gives
an admissible polynomial. -/
theorem admissible_sub_C {P : Set ℕ} {f : ℂ[X]} (hf : 0 < f.natDegree)
    (hfP : ∀ ℓ ∈ P, f ∉ Set.range (expand ℂ ℓ)) : Admissible P (f - C (f.coeff 0)) := by
  refine ⟨by simp, by rwa [natDegree_sub_C], fun ℓ hℓ ⟨h, hh⟩ => hfP ℓ hℓ ⟨h + C (f.coeff 0), ?_⟩⟩
  rw [map_add, hh, expand_C, sub_add_cancel]

/-- If `T` is transitive and is a norm limit of polynomials in `g(T)`, then `g(T)` is
transitive: every closed `g(T)`-invariant subspace is `T`-invariant. -/
theorem isTransitive_aeval_of_approx {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {T : X →L[ℂ] X} (hT : IsTransitive T) {g : ℂ[X]}
    (h : ∀ ε : ℝ, 0 < ε → ∃ r : ℂ[X], ‖aeval T (r.comp g) - T‖ ≤ ε) :
    IsTransitive (aeval T g) := by
  intro M hM hinv
  refine hT M hM fun x hx => ?_
  have hmem : ∀ r : ℂ[X], aeval T (r.comp g) x ∈ M := fun r => by
    rw [aeval_comp]
    exact cyclicSubspace_le hM hinv hx (aeval_mem_cyclicSubspace _ x r)
  rw [← SetLike.mem_coe, ← hM.closure_eq]
  refine Metric.mem_closure_iff.2 fun ε hε => ?_
  obtain ⟨r, hr⟩ := h (ε / (‖x‖ + 1)) (by positivity)
  refine ⟨aeval T (r.comp g) x, hmem r, ?_⟩
  rw [dist_eq_norm, ← sub_apply]
  calc ‖(T - aeval T (r.comp g)) x‖ ≤ ‖T - aeval T (r.comp g)‖ * ‖x‖ :=
        (T - aeval T (r.comp g)).le_opNorm x
    _ ≤ ε / (‖x‖ + 1) * ‖x‖ := by rw [norm_sub_rev]; gcongr
    _ < ε := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
        nlinarith [norm_nonneg x]

/-- The data of the prime construction on a record. -/
structure PolyData (P : Set ℕ) {p : ℝ≥0∞} {K : Set ℂ} (𝔯 : SpecRecord p K) where
  V_eq_zero : ∀ m, 𝔯.V m = 0
  /-- the twists excluding the polynomials in `z ^ ℓ` -/
  twist : ∀ ℓ ∈ P, TwistData 𝔯 (rootQ ℓ)
  /-- the recovery estimates -/
  recov : ∀ f : ℂ[X], Admissible P f → ∀ ε : ℝ, 0 < ε → ∃ (m : ℕ) (r : ℂ[X]), r.coeff 0 = 0 ∧
    ‖aeval (𝔯.t m) (r.comp f - X)‖ ≤ ε ∧ lipConst (r.comp f - X) (𝔯.bound + 1) * 𝔯.r m ≤ ε

namespace PolyData

variable {P : Set ℕ} {p : ℝ≥0∞} {K : Set ℂ} {𝔯 : SpecRecord p K} (𝔭 : PolyData P 𝔯)
  {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] {𝔈 : TowerEmbedding 𝔯.J X}
  {R : ℕ → X →L[ℂ] X} (hR : ∀ m, 𝔈.ExtendsOp m (𝔯.iterDiag 𝔯.V m (𝔯.t m)) (R m))
  {T : X →L[ℂ] X} (hT : Tendsto R atTop (𝓝 T))
include 𝔭 hR hT

/-- A polynomial without constant term is estimated at the limit through any level: `R m`
extends `t m` with zero middles, and `‖T - R m‖ ≤ r m`. -/
theorem norm_aeval_T_le {b : ℂ[X]} (hb0 : b.coeff 0 = 0) (m : ℕ) :
    ‖aeval T b‖ ≤ ‖aeval (𝔯.t m) b‖ + lipConst b (𝔯.bound + 1) * 𝔯.r m := by
  have hRm : ‖aeval (R m) b‖ ≤ ‖aeval (𝔯.t m) b‖ := by
    have hext := TowerEmbedding.ExtendsOp.aeval 𝔈 (hR m) b
    refine TowerEmbedding.ExtendsOp.norm_le 𝔈 hext fun k hk => ?_
    show ‖aeval (𝔯.iterDiag 𝔯.V m (𝔯.t m) k) b‖ ≤ ‖aeval (𝔯.t m) b‖
    rw [𝔯.aeval_iterDiag _ _ _ _ hk]
    refine 𝔯.norm_iterDiag_le _ _ le_rfl (fun j _ => ?_) k hk
    rw [𝔭.V_eq_zero j, ← coeff_zero_eq_aeval_zero', hb0, map_zero, norm_zero]
    exact norm_nonneg _
  have hRle : ‖R m‖ ≤ 𝔯.bound + 1 := (𝔯.norm_R_le hR m).trans (by linarith)
  have hTR : ‖T - R m‖ ≤ 𝔯.r m := (𝔯.norm_sub_R_le_mul hR hT m).trans
    (mul_le_of_le_one_right (𝔯.r_pos m).le (pow_le_one₀ (by norm_num) (by norm_num)))
  have hTle : ‖T‖ ≤ 𝔯.bound + 1 := by
    have h1 : ‖T‖ ≤ ‖R m‖ + ‖T - R m‖ := norm_le_norm_add_norm_sub' T (R m)
    have h2 := 𝔯.norm_sub_R_le hR hT m
    have h3 : ((1 : ℝ) / 2) ^ (m + 1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    linarith [𝔯.norm_R_le hR m]
  calc ‖aeval T b‖ ≤ ‖aeval (R m) b‖ + ‖aeval T b - aeval (R m) b‖ :=
        norm_le_norm_add_norm_sub' _ _
    _ ≤ ‖aeval (𝔯.t m) b‖ + lipConst b (𝔯.bound + 1) * ‖T - R m‖ :=
        add_le_add hRm (norm_aeval_sub_aeval_le b hTle hRle)
    _ ≤ ‖aeval (𝔯.t m) b‖ + lipConst b (𝔯.bound + 1) * 𝔯.r m := by
        gcongr
        exact lipConst_nonneg _ (by linarith [𝔯.bound_nonneg])

end PolyData

/-- **Prescribed prime divisors on a record.** A record for `K = {0}` with the data of the prime
construction, and a dense embedding of its tower in an infinite-dimensional Banach space `X`,
give a quasinilpotent `T` on `X` such that `f(T)` is transitive exactly when `f` is nonconstant
and not a polynomial in `z ^ ℓ` for any `ℓ ∈ P`. -/
theorem PolyData.exists_prime {P : Set ℕ} (hP : ∀ ℓ ∈ P, ℓ.Prime) {p : ℝ≥0∞}
    {𝔯 : SpecRecord p {0}} (𝔭 : PolyData P 𝔯) {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] [CompleteSpace X] (hX : ¬ FiniteDimensional ℂ X)
    (𝔈 : TowerEmbedding 𝔯.J X) :
    ∃ T : X →L[ℂ] X, spectrum ℂ T = {0} ∧
      ∀ f : ℂ[X], IsTransitive (aeval T f) ↔
        0 < f.natDegree ∧ ∀ ℓ ∈ P, f ∉ Set.range (expand ℂ ℓ) := by
  obtain ⟨R, hR⟩ := 𝔯.exists_ref 𝔈
  obtain ⟨T, hT⟩ := 𝔯.exists_tendsto_R hR
  have hσ : spectrum ℂ T = {0} :=
    (𝔯.spectrum_subset hR hT isCompact_singleton (Set.singleton_nonempty 0)).antisymm
      (𝔯.subset_spectrum hR hT)
  have htr : IsTransitive T := 𝔯.isTransitive hR hT
  refine ⟨T, hσ, fun f => ⟨fun hf => ⟨?_, ?_⟩, fun ⟨hdeg, hfP⟩ => ?_⟩⟩
  · -- scalars are not transitive
    refine Nat.pos_of_ne_zero fun hdeg => ?_
    rw [eq_C_of_natDegree_eq_zero hdeg, aeval_C] at hf
    exact hf.ne_algebraMap (one_lt_rank_of_not_finiteDimensional hX) _ rfl
  · -- the exclusions
    rintro ℓ hℓ ⟨h, rfl⟩
    obtain ⟨Û, hÛ⟩ := (𝔭.twist ℓ hℓ).exists_extendsOp 𝔈
    have hprim := isPrimitiveRoot_rootQ (hP ℓ hℓ).ne_zero
    exact (𝔭.twist ℓ hℓ).not_isTransitive_aeval_expand hR hÛ hT hprim.pow_eq_one
      (hprim.ne_one (hP ℓ hℓ).one_lt) h hf
  · -- the recovery
    have hadm := admissible_sub_C hdeg hfP
    set g := f - C (f.coeff 0) with hgdef
    have hg : aeval T g = aeval T f - algebraMap ℂ (X →L[ℂ] X) (f.coeff 0) := by
      simp [hgdef]
    rw [← isTransitive_sub_algebraMap_iff (aeval T f) (f.coeff 0), ← hg]
    refine isTransitive_aeval_of_approx htr fun ε hε => ?_
    obtain ⟨m, r, hr0, hrm, hlip⟩ := 𝔭.recov g hadm (ε / 2) (by positivity)
    refine ⟨r, ?_⟩
    have hg0 : g.eval 0 = 0 := by rw [← coeff_zero_eq_eval_zero]; exact hadm.1
    have hb0 : (r.comp g - Polynomial.X).coeff 0 = 0 := by
      rw [coeff_zero_eq_eval_zero, eval_sub, eval_comp, hg0, eval_X,
        ← coeff_zero_eq_eval_zero, hr0, sub_zero]
    have key := 𝔭.norm_aeval_T_le hR hT hb0 m
    rw [map_sub, aeval_X] at key
    linarith

end TransitiveOperators
