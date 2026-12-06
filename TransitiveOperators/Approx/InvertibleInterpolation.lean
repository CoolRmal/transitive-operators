module

public import TransitiveOperators.Approx.FiniteSpectrumUnitaryPath
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Abs
public import Mathlib.Order.Interval.Set.Infinite

/-!
# Controlled interpolation of invertible elements

Interpolating the positive parts of the polar decompositions and taking a controlled
unitary path between their unitary parts gives an invertible path that stays close
to the endpoints even when their inverse norms are large.
-/

@[expose] public section

noncomputable section

open Set
open scoped CStarAlgebra ENNReal NNReal

namespace TransitiveOperators

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

private theorem exists_unitary_mul_cfcAbs {a : A} (ha : IsUnit a) :
    ∃ u ∈ unitary A, u * CFC.abs a = a := by
  have hp : IsUnit (CFC.abs a) := by
    unfold CFC.abs
    exact (CFC.isUnit_sqrt_iff _ (star_mul_self_nonneg _)).mpr (ha.star.mul ha)
  let p := hp.unit
  have hpval : (p : A) = CFC.abs a := hp.unit_spec
  have hpstar : star p = p := by
    apply Units.ext
    change star (p : A) = p
    rw [hpval]
    exact (CFC.abs_nonneg a).isSelfAdjoint.star_eq
  let u := a * (↑p⁻¹ : A)
  have hu : IsUnit u := ha.mul (@Units.isUnit _ _ p⁻¹)
  have hstar : star u * u = 1 := by
    change star (a * (↑p⁻¹ : A)) * (a * (↑p⁻¹ : A)) = 1
    rw [star_mul, ← Units.coe_star_inv, hpstar]
    calc
      _ = (↑p⁻¹ : A) * (star a * a) * (↑p⁻¹ : A) := by simp only [mul_assoc]
      _ = (↑p⁻¹ : A) * ((p : A) * (p : A)) * (↑p⁻¹ : A) := by
        rw [hpval, CFC.abs_mul_abs]
      _ = 1 := by simp [← mul_assoc]
  refine ⟨u, hu.mem_unitary_of_star_mul_self hstar, ?_⟩
  rw [← hpval]
  simp [u, mul_assoc]

/-- An element with finite spectrum has a nearby invertible perturbation whose inverse norm
is bounded solely by the distance allowed for the perturbation. -/
theorem exists_unit_with_controlled_inverse_of_finite_spectrum [Nontrivial A]
    (a : A) (hσ : (spectrum ℂ a).Finite) {ε : ℝ} (hε : 0 < ε) :
    ∃ b : Aˣ, ‖(b : A) - a‖ < ε ∧ ‖(↑b⁻¹ : A)‖ ≤ (ε / 2)⁻¹ := by
  let δ := ε / 2
  have hδ : 0 < δ := half_pos hε
  have hs : ((fun t : ℝ ↦ (t : ℂ)) ⁻¹' spectrum ℂ a).Finite :=
    hσ.preimage Complex.ofReal_injective.injOn
  obtain ⟨t, ht, htσ⟩ := (Ioo_infinite hδ).exists_notMem_finite hs
  let a' := a - algebraMap ℂ A (t : ℂ)
  have ha' : IsUnit a' := IsUnit.sub_iff.mp (spectrum.notMem_iff.mp htσ)
  obtain ⟨u, hu, huu⟩ := exists_unitary_mul_cfcAbs ha'
  let p := CFC.abs a'
  let d := (isStrictlyPositive_algebraMap (A := A) hδ).isUnit.unit
  have hd : (d : A) = δ • (1 : A) := by
    rw [IsUnit.unit_spec, Algebra.algebraMap_eq_smul_one]
  have hd₀ : 0 ≤ (d : A) := (isStrictlyPositive_algebraMap (A := A) hδ).nonneg
  let q := ((isStrictlyPositive_algebraMap (A := A) hδ).nonneg_add (CFC.abs_nonneg a')).isUnit.unit
  have hq : (q : A) = p + (d : A) := by rw [IsUnit.unit_spec, IsUnit.unit_spec]
  have hqle : (d : A) ≤ q := by rw [hq]; exact le_add_of_nonneg_left (CFC.abs_nonneg _)
  let u' := Unitary.toUnits (⟨u, hu⟩ : unitary A)
  let b := u' * q
  refine ⟨b, ?_, ?_⟩
  · have he : (b : A) - a = u * (d : A) - t • (1 : A) := by
      change u * (q : A) - a = _
      rw [hq, mul_add, show u * p = a' from huu]
      have he' : algebraMap ℂ A (t : ℂ) = t • (1 : A) := by
        rw [Algebra.algebraMap_eq_smul_one]
        exact (RCLike.real_smul_eq_coe_smul (K := ℂ) t (1 : A)).symm
      unfold a'
      rw [he']
      abel
    rw [he]
    calc
      _ ≤ ‖u * (d : A)‖ + ‖t • (1 : A)‖ := norm_sub_le _ _
      _ = δ + t := by
        rw [CStarRing.norm_mem_unitary_mul _ hu, hd, norm_smul, norm_smul,
          norm_one, mul_one, mul_one, Real.norm_of_nonneg hδ.le, Real.norm_of_nonneg ht.1.le]
      _ < ε := by dsimp [δ] at ht ⊢; linarith [ht.2]
  · have hd_inv : (↑d⁻¹ : A) = δ⁻¹ • (1 : A) := by
      apply left_inv_eq_right_inv (Units.inv_mul d)
      rw [hd, smul_mul_smul_comm, one_mul, mul_inv_cancel₀ hδ.ne', one_smul]
    have hqinv : 0 ≤ (↑q⁻¹ : A) := CFC.inv_nonneg_of_nonneg q (hd₀.trans hqle)
    have hnorm := CStarAlgebra.norm_le_norm_of_le_of_nonneg
      (CStarAlgebra.inv_le_inv hd₀ hqle) hqinv
    calc
      ‖(↑b⁻¹ : A)‖ = ‖(↑q⁻¹ : A) * star u‖ := by
        change ‖(↑(u' * q)⁻¹ : A)‖ = _
        rw [mul_inv_rev, Units.val_mul]
        rfl
      _ = ‖(↑q⁻¹ : A)‖ := CStarRing.norm_mul_mem_unitary _ (Unitary.star_mem_iff.mpr hu)
      _ ≤ ‖(↑d⁻¹ : A)‖ := hnorm
      _ = δ⁻¹ := by rw [hd_inv, norm_smul, norm_one, mul_one, Real.norm_of_nonneg (by positivity)]

/-- Controlled unitary paths give paths between invertible elements, with displacement
bounded by the distance between the elements and the distance between their absolute values. -/
theorem exists_controlled_invertible_path
    (hpath : ∀ u : A, u ∈ unitary A → ∃ U : ℝ → A,
      U 0 = 1 ∧ U 1 = u ∧ (∀ t, U t ∈ unitary A) ∧ Continuous U ∧
      ∀ t ∈ Icc (0 : ℝ) 1, ∀ P : A, ‖(U t - 1) * P‖ ≤ ‖(u - 1) * P‖)
    {a b : A} (ha : IsUnit a) (hb : IsUnit b) :
    ∃ Y : ℝ → A, Y 0 = a ∧ Y 1 = b ∧ Continuous Y ∧
      ∀ t ∈ Icc (0 : ℝ) 1, IsUnit (Y t) ∧
        ‖Y t - a‖ ≤ ‖b - a‖ + 2 * ‖CFC.abs b - CFC.abs a‖ := by
  let p := CFC.abs a
  let q := CFC.abs b
  have hp : IsStrictlyPositive p :=
    (CFC.isUnit_sqrt_iff_isStrictlyPositive (a := star a * a)).mpr
      ((ha.star.mul ha).isStrictlyPositive (star_mul_self_nonneg _))
    |>.isStrictlyPositive (CFC.abs_nonneg _)
  have hq : IsStrictlyPositive q :=
    (CFC.isUnit_sqrt_iff_isStrictlyPositive (a := star b * b)).mpr
      ((hb.star.mul hb).isStrictlyPositive (star_mul_self_nonneg _))
    |>.isStrictlyPositive (CFC.abs_nonneg _)
  obtain ⟨u, hu, hua⟩ := exists_unitary_mul_cfcAbs ha
  obtain ⟨v, hv, hvb⟩ := exists_unitary_mul_cfcAbs hb
  have hrel : star u * v ∈ unitary A := mul_mem (Unitary.star_mem_iff.mpr hu) hv
  obtain ⟨U, hU₀, hU₁, hunit, hcont, hestimate⟩ := hpath _ hrel
  let Q (t : ℝ) : A := (1 - t) • p + t • q
  have hQ (t : ℝ) (ht : t ∈ Icc 0 1) : IsStrictlyPositive (Q t) := by
    rcases ht.1.eq_or_lt with h | h
    · simpa [Q, ← h] using hp
    · exact (hq.smul h).nonneg_add (smul_nonneg (sub_nonneg.mpr ht.2) hp.nonneg)
  let Y (t : ℝ) : A := (u * U t) * Q t
  refine ⟨Y, by simp [Y, Q, hU₀, p, hua], ?_, by unfold Y Q; fun_prop, ?_⟩
  · simp [Y, Q, hU₁, ← mul_assoc, Unitary.mul_star_self_of_mem hu, q, hvb]
  · intro t ht
    have huU : u * U t ∈ unitary A := mul_mem hu (hunit t)
    refine ⟨(Unitary.toUnits ⟨_, huU⟩).isUnit.mul (hQ t ht).isUnit, ?_⟩
    have hdiff : Y t - a = (u * U t) * (Q t - p) + u * ((U t - 1) * p) := by
      simp only [Y, mul_sub, sub_mul, one_mul, ← mul_assoc]
      abel_nf
      rw [show u * p = a from hua]
    have hdiffQ : Q t - p = t • (q - p) := by
      simp only [Q, sub_smul, one_smul, smul_sub]
      abel
    have hqbound : ‖Q t - p‖ ≤ ‖q - p‖ := by
      rw [hdiffQ, norm_smul, Real.norm_of_nonneg ht.1]
      exact mul_le_of_le_one_left (norm_nonneg _) ht.2
    have hR : ‖(star u * v - 1) * p‖ = ‖v * p - a‖ := by
      rw [← CStarRing.norm_mem_unitary_mul _ hu]
      congr 1
      calc
        _ = (u * star u) * (v * p) - u * p := by noncomm_ring
        _ = _ := by rw [Unitary.mul_star_self_of_mem hu, one_mul, show u * p = a from hua]
    have hP : v * p - a = v * (p - q) + (b - a) := by
      rw [mul_sub, show v * q = b from hvb]
      abel
    calc
      _ ≤ ‖(u * U t) * (Q t - p)‖ + ‖u * ((U t - 1) * p)‖ :=
        hdiff ▸ norm_add_le _ _
      _ ≤ ‖q - p‖ + ‖(star u * v - 1) * p‖ := by
        rw [CStarRing.norm_mem_unitary_mul _ huU, CStarRing.norm_mem_unitary_mul _ hu]
        exact add_le_add hqbound (hestimate t ht p)
      _ = ‖q - p‖ + ‖v * (p - q) + (b - a)‖ := by rw [hR, hP]
      _ ≤ ‖q - p‖ + (‖v * (p - q)‖ + ‖b - a‖) := by
        exact add_le_add_right (norm_add_le _ _) _
      _ = _ := by rw [CStarRing.norm_mem_unitary_mul _ hv, norm_sub_rev p q]; ring

end TransitiveOperators
