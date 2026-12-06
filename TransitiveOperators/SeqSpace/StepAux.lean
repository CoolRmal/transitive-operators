module

public import TransitiveOperators.SeqSpace.StepLemmas

/-!
# Auxiliary facts for one step of the sequence-space recursion

* The extension estimate and the auxiliary bound of `diag` at a single step
  (`SeqStep.norm_diag_le_of_ny`, `SeqStep.ny_diag_le_of_ny`): in difference coordinates
  `diag A W A` acts as `A` on the head (`X`-norm), as `A` on the difference (`Y`-norm) and as
  `W` on the middle (manuscript l. 457–460). These are the one-step versions of
  `SeqTower.norm_diag_le` and `SeqTower.ny_diag_le`.
* Keeping the last slot: `(1 - a)^{1/p} ‖lst z‖_Y ≤ ‖z‖_Y` at a single step.
* Sums of multiplier fields, and their growth.
* Lower bounds give inverses with norm control (finite dimension).
* Intertwining: `π X = Y π` implies `π f(X) = f(Y) π` for polynomials `f`.
-/

@[expose] public section

noncomputable section

open Polynomial
open scoped ENNReal NNReal

namespace TransitiveOperators

namespace SeqStep

variable {p : ℝ≥0∞} [Fact (1 ≤ p)] {a w : ℝ} {E M E' : Type*} [NormedAddCommGroup E]
  [NormedSpace ℂ E] [FiniteDimensional ℂ E] [NormedAddCommGroup M] [NormedSpace ℂ M]
  [FiniteDimensional ℂ M] [NormedAddCommGroup E'] [NormedSpace ℂ E'] [FiniteDimensional ℂ E']
  {ny : E → ℝ} {ny' : E' → ℝ} (S : SeqStep p a w E M E' ny ny')

set_option linter.unusedSectionVars false

theorem fst_zero : S.fst 0 = 0 := by
  simp [fst]

theorem lst_zero : S.lst 0 = 0 := by
  simp [lst]

/-- **The extension estimate at one step** (l. 457–460). -/
theorem norm_diag_apply_le_of_ny (hw : 0 ≤ w) (hny : ∀ y, 0 ≤ ny y) {A : E →L[ℂ] E}
    {W : M →L[ℂ] M} {C : ℝ} (hC : 0 ≤ C) (hA : ‖A‖ ≤ C) (hAy : ∀ y, ny (A y) ≤ C * ny y)
    (hW : ‖W‖ ≤ C) (z : E') : ‖S.diag A W A z‖ ≤ C * ‖z‖ := by
  have hsub : A (S.fst z) - A (S.lst z) = A (S.fst z - S.lst z) := (map_sub A _ _).symm
  calc ‖S.diag A W A z‖
      = pcomb p ‖A (S.lst z)‖ (w * ny (A (S.fst z - S.lst z))) ‖W (S.mid z)‖ := by
        rw [S.diag_apply, S.norm_tri, hsub]
    _ ≤ pcomb p (C * ‖S.lst z‖) (C * (w * ny (S.fst z - S.lst z))) (C * ‖S.mid z‖) := by
        refine pcomb_le_pcomb ?_ ?_ ?_
        · rw [abs_norm, abs_of_nonneg (mul_nonneg hC (norm_nonneg _))]
          exact A.le_of_opNorm_le hA _
        · rw [abs_of_nonneg (mul_nonneg hw (hny _)),
            abs_of_nonneg (mul_nonneg hC (mul_nonneg hw (hny _)))]
          calc w * ny (A (S.fst z - S.lst z)) ≤ w * (C * ny (S.fst z - S.lst z)) :=
                mul_le_mul_of_nonneg_left (hAy _) hw
            _ = C * (w * ny (S.fst z - S.lst z)) := by ring
        · rw [abs_norm, abs_of_nonneg (mul_nonneg hC (norm_nonneg _))]
          exact W.le_of_opNorm_le hW _
    _ = C * ‖z‖ := by rw [pcomb_smul hC, S.norm_eq' z]

theorem norm_diag_le_of_ny (hw : 0 ≤ w) (hny : ∀ y, 0 ≤ ny y) {A : E →L[ℂ] E}
    {W : M →L[ℂ] M} {C : ℝ} (hC : 0 ≤ C) (hA : ‖A‖ ≤ C) (hAy : ∀ y, ny (A y) ≤ C * ny y)
    (hW : ‖W‖ ≤ C) : ‖S.diag A W A‖ ≤ C :=
  ContinuousLinearMap.opNorm_le_bound _ hC (S.norm_diag_apply_le_of_ny hw hny hC hA hAy hW)

/-- The auxiliary bound of `diag A W B` at one step. -/
theorem ny_diag_le_of_ny (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hny : ∀ y, 0 ≤ ny y)
    {A B : E →L[ℂ] E} {W : M →L[ℂ] M} {C : ℝ} (hC : 0 ≤ C) (hA : ∀ y, ny (A y) ≤ C * ny y)
    (hB : ∀ y, ny (B y) ≤ C * ny y) (hW : ‖W‖ ≤ C) (z : E') :
    ny' (S.diag A W B z) ≤ C * ny' z := by
  have h1 : 0 ≤ pw p a := pw_nonneg p ha0
  have h2 : 0 ≤ pw p (1 - a) := pw_nonneg p (by linarith)
  calc ny' (S.diag A W B z)
      = pcomb p (pw p a * ny (A (S.fst z))) (pw p (1 - a) * ny (B (S.lst z)))
          ‖W (S.mid z)‖ := by rw [S.diag_apply, S.ny_tri]
    _ ≤ pcomb p (C * (pw p a * ny (S.fst z))) (C * (pw p (1 - a) * ny (S.lst z)))
          (C * ‖S.mid z‖) := by
        refine pcomb_le_pcomb ?_ ?_ ?_
        · rw [abs_of_nonneg (mul_nonneg h1 (hny _)),
            abs_of_nonneg (mul_nonneg hC (mul_nonneg h1 (hny _)))]
          calc pw p a * ny (A (S.fst z)) ≤ pw p a * (C * ny (S.fst z)) :=
                mul_le_mul_of_nonneg_left (hA _) h1
            _ = C * (pw p a * ny (S.fst z)) := by ring
        · rw [abs_of_nonneg (mul_nonneg h2 (hny _)),
            abs_of_nonneg (mul_nonneg hC (mul_nonneg h2 (hny _)))]
          calc pw p (1 - a) * ny (B (S.lst z)) ≤ pw p (1 - a) * (C * ny (S.lst z)) :=
                mul_le_mul_of_nonneg_left (hB _) h2
            _ = C * (pw p (1 - a) * ny (S.lst z)) := by ring
        · rw [abs_norm, abs_of_nonneg (mul_nonneg hC (norm_nonneg _))]
          exact W.le_of_opNorm_le hW _
    _ = C * ny' z := by rw [pcomb_smul hC, S.ny_eq' z]

/-- Keeping the last slot at one step: `(1 - a)^{1/p} ‖lst z‖_Y ≤ ‖z‖_Y`. -/
theorem pw_mul_ny_lst_le_of_ny (z : E') : pw p (1 - a) * ny (S.lst z) ≤ ny' z := by
  rw [S.ny_eq' z]
  exact (le_abs_self _).trans (abs_le_pcomb_mid _ _ _)

end SeqStep

/-! ### Multiplier fields -/

section MultField

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {t : E →L[ℂ] E}

theorem MultField.add {P Q : E → (E →L[ℂ] E)} (hP : MultField t P) (hQ : MultField t Q) :
    MultField t fun z => P z + Q z where
  mem z := by
    obtain ⟨f, hf0, hf⟩ := hP.mem z
    obtain ⟨g, hg0, hg⟩ := hQ.mem z
    exact ⟨f + g, by rw [coeff_add, hf0, hg0, add_zero], by rw [hf, hg, map_add]⟩
  lip := by
    obtain ⟨L₁, h₁⟩ := hP.lip
    obtain ⟨L₂, h₂⟩ := hQ.lip
    exact ⟨L₁ + L₂, h₁.add h₂⟩
  supp := by
    obtain ⟨R₁, h₁⟩ := hP.supp
    obtain ⟨R₂, h₂⟩ := hQ.supp
    exact ⟨max R₁ R₂, fun z hz => by
      rw [h₁ z ((le_max_left _ _).trans hz), h₂ z ((le_max_right _ _).trans hz), add_zero]⟩

/-- A multiplier field grows at most linearly. -/
theorem MultField.exists_norm_le {P : E → (E →L[ℂ] E)} (hP : MultField t P) :
    ∃ C₀ C₁ : ℝ, 0 ≤ C₀ ∧ 0 ≤ C₁ ∧ ∀ z, ‖P z‖ ≤ C₀ + C₁ * ‖z‖ := by
  obtain ⟨L, hL⟩ := hP.lip
  refine ⟨‖P 0‖, L, norm_nonneg _, L.2, fun z => ?_⟩
  have h := hL.dist_le_mul z 0
  rw [dist_eq_norm, dist_eq_norm, sub_zero] at h
  calc ‖P z‖ = ‖P 0 + (P z - P 0)‖ := by rw [add_sub_cancel]
    _ ≤ ‖P 0‖ + ‖P z - P 0‖ := norm_add_le _ _
    _ ≤ ‖P 0‖ + L * ‖z‖ := by linarith

end MultField

/-! ### Inverses from lower bounds -/

/-- In finite dimension a lower bound `c ‖x‖ ≤ ‖A x‖` makes `A` invertible with
`‖A⁻¹‖ ≤ c⁻¹`. -/
theorem isUnit_and_norm_inverse_le_of_lowerBound {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [FiniteDimensional ℂ E] {A : E →L[ℂ] E} {c : ℝ} (hc : 0 < c)
    (h : ∀ x, c * ‖x‖ ≤ ‖A x‖) : IsUnit A ∧ ‖Ring.inverse A‖ ≤ c⁻¹ := by
  have hinj : Function.Injective (A : E →ₗ[ℂ] E) := by
    intro x y hxy
    have h1 := h (x - y)
    rw [map_sub, show A x - A y = 0 from sub_eq_zero.2 hxy, norm_zero] at h1
    have h2 : ‖x - y‖ = 0 :=
      le_antisymm (nonpos_of_mul_nonpos_right h1 hc) (norm_nonneg _)
    exact sub_eq_zero.1 (norm_eq_zero.1 h2)
  have hsurj := LinearMap.injective_iff_surjective.1 hinj
  let e : E ≃L[ℂ] E :=
    (LinearEquiv.ofBijective (A : E →ₗ[ℂ] E) ⟨hinj, hsurj⟩).toContinuousLinearEquiv
  have he : (e : E →L[ℂ] E) = A := by
    ext x
    rfl
  have hu : IsUnit A := ⟨e.toUnit, he⟩
  refine ⟨hu, ?_⟩
  have hinv : Ring.inverse A = (e.symm : E →L[ℂ] E) := by
    rw [← he, show (e : E →L[ℂ] E) = ((e.toUnit : (E →L[ℂ] E)ˣ) : E →L[ℂ] E) from rfl,
      Ring.inverse_unit]
    rfl
  rw [hinv]
  refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.2 hc.le) fun y => ?_
  have h1 := h (e.symm y)
  have h2 : A (e.symm y) = y := by
    rw [← he]
    exact e.apply_symm_apply y
  rw [h2] at h1
  exact (le_inv_mul_iff₀ hc).2 h1

/-! ### Intertwining -/

/-- If `π X = Y π`, then `π f(X) = f(Y) π` for every polynomial `f`. -/
theorem comp_aeval_eq_aeval_comp {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (π : E →L[ℂ] F) {X : E →L[ℂ] E} {Y : F →L[ℂ] F}
    (h : ∀ x, π (X x) = Y (π x)) (f : ℂ[X]) (x : E) : π (aeval X f x) = aeval Y f (π x) := by
  have hpow : ∀ n : ℕ, ∀ x, π ((X ^ n) x) = (Y ^ n) (π x) := by
    intro n
    induction n with
    | zero => intro x; rfl
    | succ n ih =>
      intro x
      rw [pow_succ, pow_succ, mul_apply_eq_comp, mul_apply_eq_comp, ih,
        h]
  induction f using Polynomial.induction_on' generalizing x with
  | add f g hf hg =>
    rw [map_add, map_add, add_apply, add_apply, map_add,
      hf, hg]
  | monomial n b =>
    rw [aeval_monomial, aeval_monomial, mul_apply_eq_comp,
      mul_apply_eq_comp, Algebra.algebraMap_eq_smul_one,
      Algebra.algebraMap_eq_smul_one, smul_apply,
      smul_apply, one_apply_eq_self,
      one_apply_eq_self, map_smul, hpow]

end TransitiveOperators
