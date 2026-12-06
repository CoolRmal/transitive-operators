module

public import TransitiveOperators.Approx.Diagonal
public import TransitiveOperators.Approx.InvertibleInterpolation

/-!
# Invertible paths in the bounded block algebra

Uniform invertible perturbations and controlled paths for the individual blocks
give corresponding results in the bounded block algebra.
-/

@[expose] public section

noncomputable section

open Set
open scoped ENNReal NNReal

namespace TransitiveOperators

section BoundedSum

variable {ι : Type*} {B : ι → Type*} [∀ i, CStarAlgebra (B i)] [∀ i, Nontrivial (B i)]

/-- If all coordinate spectra are finite, invertible perturbations with a uniform
bound on their inverses give invertible perturbations in the bounded sum algebra. -/
theorem exists_unit_norm_sub_lt_of_lp_finite_spectra
    [∀ i, PartialOrder (B i)] [∀ i, StarOrderedRing (B i)]
    (a : lp B ∞) (hσ : ∀ i, (spectrum ℂ (a i)).Finite) {ε : ℝ} (hε : 0 < ε) :
    ∃ b : lp B ∞, IsUnit b ∧ ‖b - a‖ < ε := by
  classical
  choose b hb hbinv using fun i ↦
    exists_unit_with_controlled_inverse_of_finite_spectrum (a i) (hσ i) (half_pos hε)
  let c : lp B ∞ := ⟨fun i ↦ (b i : B i), memℓp_infty_iff.mpr ⟨‖a‖ + ε / 2, by
    rintro _ ⟨i, rfl⟩
    calc
      ‖(b i : B i)‖ ≤ ‖(b i : B i) - a i‖ + ‖a i‖ := norm_le_norm_sub_add _ _
      _ ≤ ε / 2 + ‖a‖ := add_le_add (hb i).le (lp.norm_apply_le_norm ENNReal.top_ne_zero a i)
      _ = _ := add_comm _ _⟩⟩
  let d : lp B ∞ := ⟨fun i ↦ (↑(b i)⁻¹ : B i),
    memℓp_infty_iff.mpr ⟨(ε / 2 / 2)⁻¹, by
      rintro _ ⟨i, rfl⟩
      exact hbinv i⟩⟩
  have hcd : c * d = 1 := lp.ext (funext fun i ↦ Units.mul_inv (b i))
  have hdc : d * c = 1 := lp.ext (funext fun i ↦ Units.inv_mul (b i))
  refine ⟨c, ⟨⟨c, d, hcd, hdc⟩, rfl⟩, ?_⟩
  exact (lp.norm_le_of_forall_le (half_pos hε).le fun i ↦ (hb i).le).trans_lt (half_lt_self hε)

/-- If all coordinates have finite spectrum, a unitary in the bounded sum has a continuous
unitary path to the identity with weighted control on the displacement. -/
theorem exists_continuous_controlled_unitary_path_lp
    {u : lp B ∞} (hu : u ∈ unitary (lp B ∞)) (hσ : ∀ i, (spectrum ℂ (u i)).Finite) :
    ∃ U : ℝ → lp B ∞, U 0 = 1 ∧ U 1 = u ∧ (∀ t, U t ∈ unitary (lp B ∞)) ∧ Continuous U ∧
      ∀ t ∈ Icc (0 : ℝ) 1, ∀ P : lp B ∞, ‖(U t - 1) * P‖ ≤ ‖(u - 1) * P‖ := by
  obtain ⟨U, hU₀, hU₁, hunit, hLip, hP⟩ :=
    exists_controlled_unitary_path_lp hu hσ
  refine ⟨U, hU₀, hU₁, hunit, ?_, hP⟩
  apply (show LipschitzWith ⟨Real.pi, Real.pi_pos.le⟩ U from ?_).continuous
  apply lipschitzWith_iff_dist_le_mul.mpr
  intro x y
  rw [dist_eq_norm, dist_eq_norm]
  change ‖U x - U y‖ ≤ Real.pi * ‖x - y‖
  exact hLip y x

end BoundedSum

end TransitiveOperators
