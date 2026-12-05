module

public import Mathlib

/-!
# The Calkin algebra

For a complex Banach space `X`, the compact operators form a closed two-sided ideal
`compactIdeal X` of `X →L[ℂ] X`. The quotient `CalkinAlgebra X` is a complex Banach algebra: the
quotient norm is submultiplicative, and the quotient of a Banach space by a closed subspace is
complete. Mathlib provides the quotient ring by a two-sided ideal and the quotient normed space;
here they are combined into `NormedRing` and `NormedAlgebra` instances. Completeness of
`CalkinAlgebra X` is then found by instance search (`Submodule.Quotient.completeSpace`).

Main results: `isUnit_calkinMk_iff` (units of the Calkin algebra are the images of the operators
invertible modulo the compact operators) and `nontrivial_calkinAlgebra` (the Calkin algebra of an
infinite-dimensional space is nonzero).
-/

@[expose] public section

noncomputable section

open Filter Topology Metric

namespace TransitiveOperators

variable (X : Type*) [NormedAddCommGroup X] [NormedSpace ℂ X]

/-- The ideal of compact operators on `X`. -/
def compactIdeal : Ideal (X →L[ℂ] X) where
  carrier := {f | IsCompactOperator f}
  add_mem' hf hg := hf.add hg
  zero_mem' := isCompactOperator_zero
  smul_mem' c _ hf := hf.clm_comp c

variable {X}

@[simp]
theorem mem_compactIdeal {f : X →L[ℂ] X} : f ∈ compactIdeal X ↔ IsCompactOperator f :=
  Iff.rfl

instance : (compactIdeal X).IsTwoSided :=
  ⟨fun b hf => hf.comp_clm b⟩

instance isClosed_compactIdeal [CompleteSpace X] :
    IsClosed (compactIdeal X : Set (X →L[ℂ] X)) :=
  isClosed_setOfPred_isCompactOperator

variable (X) in
/-- The Calkin algebra `L(X)/K(X)`. -/
abbrev CalkinAlgebra : Type _ := (X →L[ℂ] X) ⧸ compactIdeal X

/-- The quotient map onto the Calkin algebra. -/
abbrev calkinMk : (X →L[ℂ] X) →ₐ[ℂ] CalkinAlgebra X :=
  Ideal.Quotient.mkₐ ℂ (compactIdeal X)

theorem calkinMk_eq_zero_iff {f : X →L[ℂ] X} : calkinMk f = 0 ↔ IsCompactOperator f :=
  Ideal.Quotient.eq_zero_iff_mem

theorem calkinMk_surjective : Function.Surjective (calkinMk : (X →L[ℂ] X) → CalkinAlgebra X) :=
  Ideal.Quotient.mkₐ_surjective ℂ _

theorem norm_calkinMk_le (f : X →L[ℂ] X) : ‖calkinMk f‖ ≤ ‖f‖ :=
  Submodule.Quotient.norm_mk_le _ f

/-- The quotient norm on the Calkin algebra is submultiplicative. -/
theorem norm_mul_le_calkin (x y : CalkinAlgebra X) : ‖x * y‖ ≤ ‖x‖ * ‖y‖ := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have := ((nhds_basis_ball.prod_nhds nhds_basis_ball).tendsto_iff nhds_basis_ball).mp
    (continuous_mul.tendsto (‖x‖, ‖y‖)) ε hε
  simp only [Set.mem_prod, mem_ball, and_imp, Prod.forall, Prod.exists] at this
  rcases this with ⟨ε₁, ε₂, ⟨h₁, h₂⟩, h⟩
  obtain ⟨⟨a, rfl, ha⟩, ⟨b, rfl, hb⟩⟩ := Submodule.Quotient.norm_mk_lt x h₁,
    Submodule.Quotient.norm_mk_lt y h₂
  simp only [dist, abs_sub_lt_iff] at h
  specialize h ‖a‖ ‖b‖ ⟨by linarith, by linarith [Submodule.Quotient.norm_mk_le (compactIdeal X) a]⟩
    ⟨by linarith, by linarith [Submodule.Quotient.norm_mk_le (compactIdeal X) b]⟩
  calc
    _ ≤ ‖a * b‖ := Submodule.Quotient.norm_mk_le (compactIdeal X) (a * b)
    _ ≤ ‖a‖ * ‖b‖ := norm_mul_le a b
    _ ≤ _ := (sub_lt_iff_lt_add'.mp h.1).le

instance seminormedRing : SeminormedRing (CalkinAlgebra X) :=
  { Submodule.Quotient.seminormedAddCommGroup (compactIdeal X),
    Ideal.Quotient.ring (compactIdeal X) with
    norm_mul_le := norm_mul_le_calkin }

instance normedAlgebra : NormedAlgebra ℂ (CalkinAlgebra X) :=
  { Submodule.Quotient.normedSpace (compactIdeal X) ℂ, Ideal.Quotient.algebra ℂ with }

variable [CompleteSpace X]

instance normedRing : NormedRing (CalkinAlgebra X) :=
  { seminormedRing, Submodule.Quotient.normedAddCommGroup (compactIdeal X) with }

omit [CompleteSpace X] in
theorem continuous_calkinMk : Continuous (calkinMk : (X →L[ℂ] X) → CalkinAlgebra X) :=
  continuous_quot_mk

omit [CompleteSpace X] in
theorem isUnit_calkinMk_iff {T : X →L[ℂ] X} :
    IsUnit (calkinMk T) ↔
      ∃ B : X →L[ℂ] X, IsCompactOperator (T * B - 1 : X →L[ℂ] X) ∧
        IsCompactOperator (B * T - 1 : X →L[ℂ] X) := by
  constructor
  · rintro ⟨u, hu⟩
    obtain ⟨B, hB⟩ := calkinMk_surjective (↑u⁻¹ : CalkinAlgebra X)
    refine ⟨B, ?_, ?_⟩
    · rw [← calkinMk_eq_zero_iff, map_sub, map_mul, map_one, hB, ← hu, Units.mul_inv, sub_self]
    · rw [← calkinMk_eq_zero_iff, map_sub, map_mul, map_one, hB, ← hu, Units.inv_mul, sub_self]
  · rintro ⟨B, h1, h2⟩
    rw [← calkinMk_eq_zero_iff, map_sub, map_mul, map_one, sub_eq_zero] at h1 h2
    exact isUnit_iff_exists.mpr ⟨calkinMk B, h1, h2⟩

omit [CompleteSpace X] in
theorem nontrivial_calkinAlgebra (hX : ¬ FiniteDimensional ℂ X) : Nontrivial (CalkinAlgebra X) := by
  refine nontrivial_of_ne 1 0 fun h => hX ?_
  rw [← map_one calkinMk, calkinMk_eq_zero_iff] at h
  exact FiniteDimensional.of_isCompactOperator_id (𝕜 := ℂ) h

end TransitiveOperators
