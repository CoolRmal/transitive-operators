module

public import TransitiveOperators.Approx.SpectralFeedback
public import Mathlib.Analysis.Normed.Algebra.GelfandFormula

/-!
# Uniform resolvent bounds for scalar-block extensions
-/

@[expose] public section

noncomputable section

namespace TransitiveOperators

open ContinuousLinearMap Set

universe u v

variable {H : Type u} [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]

/-- On a compact subset of the resolvent set, perturbations of scalar-block extensions
preserve invertibility uniformly when all scalar entries have a common distance bound
from the compact set. -/
theorem exists_norm_sub_scalarBlock_stability (A : H →L[ℂ] H) {S : Set ℂ}
    (hS : IsCompact S) (hA : ∀ z ∈ S, z ∉ spectrum ℂ A) {m : ℝ} (hm : 0 < m) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (ι : Type v) [Fintype ι] (d : ι → ℂ),
      (∀ i z, z ∈ S → m ≤ ‖d i - z‖) →
      ∀ B : WithLp 2 (H × PiLp 2 (fun _ : ι ↦ H)) →L[ℂ]
          WithLp 2 (H × PiLp 2 (fun _ : ι ↦ H)),
        ‖B - coupledOp A (scalarBlockDiagonal d) 0 0‖ < ε →
        ∀ z ∈ S, z ∉ spectrum ℂ B := by
  have hcont : ContinuousOn (fun z ↦ ‖resolvent A z‖) S := by
    intro z hz
    exact (spectrum.hasDerivAt_resolvent_const_left
      (spectrum.notMem_iff.mp (hA z hz))).continuousAt.norm.continuousWithinAt
  obtain ⟨M, hM⟩ := hS.bddAbove_image hcont
  let L := max 1 (max M m⁻¹)
  have hL : 0 < L := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨L⁻¹, inv_pos.mpr hL, ?_⟩
  intro ι _ d hd B hB z hz
  let Y := PiLp 2 (fun _ : ι ↦ H)
  let X := WithLp 2 (H × Y)
  let R := resolvent A z
  let e (i : ι) := (z - d i)⁻¹
  let B₀ : X →L[ℂ] X := coupledOp A (scalarBlockDiagonal d) 0 0
  let Q : X →L[ℂ] X := coupledOp R (scalarBlockDiagonal e) 0 0
  let C : X →L[ℂ] X := algebraMap ℂ (X →L[ℂ] X) z - B₀
  have hQ : ‖Q‖ ≤ L := by
    apply norm_coupledOp_scalarBlockDiagonal_le
    · exact (hM (Set.mem_image_of_mem _ hz)).trans ((le_max_left _ _).trans (le_max_right _ _))
    · intro i
      rw [show e i = (z - d i)⁻¹ from rfl, norm_inv, norm_sub_rev]
      exact (inv_le_inv₀ (hm.trans_le (hd i z hz)) hm).mpr (hd i z hz) |>.trans
        ((le_max_right _ _).trans (le_max_right _ _))
  have hne (i : ι) : z - d i ≠ 0 := by
    rw [← norm_pos_iff, norm_sub_rev]
    exact hm.trans_le (hd i z hz)
  let U := (spectrum.notMem_iff.mp (hA z hz)).unit
  have hU : (↑U : H →L[ℂ] H) = algebraMap ℂ (H →L[ℂ] H) z - A :=
    IsUnit.unit_spec _
  have hR : R = (↑U⁻¹ : H →L[ℂ] H) := spectrum.resolvent_eq (spectrum.notMem_iff.mp (hA z hz))
  have hUx (x : H) : U.val x = z • x - A x := by rw [hU]; rfl
  have hB₀x (x : X) : B₀ x = WithLp.toLp 2 (A x.fst, scalarBlockDiagonal d x.snd) := by
    have h := coupledOp_apply A (scalarBlockDiagonal d) 0 0 x
    simpa only [B₀, zero_apply, add_zero, zero_add] using h
  have hCx (x : X) : C x = WithLp.toLp 2 (U.val x.fst,
      WithLp.toLp 2 fun i ↦ (z - d i) • x.snd i) := by
    rw [show C x = z • x - B₀ x from by rw [show C = _ from rfl, sub_apply,
      ContinuousLinearMap.algebraMap_apply], hB₀x]
    apply WithLp.ofLp_injective
    refine Prod.ext ?_ ?_
    · exact (hUx x.fst).symm
    · ext i
      change z • x.snd i - d i • x.snd i = (z - d i) • x.snd i
      exact (sub_smul _ _ _).symm
  have hQx (x : X) : Q x = WithLp.toLp 2 (R x.fst,
      WithLp.toLp 2 fun i ↦ e i • x.snd i) := by
    have h := coupledOp_apply R (scalarBlockDiagonal e) 0 0 x
    exact h.trans (by simp only [zero_apply, add_zero, zero_add]; rfl)
  have hCQ : C * Q = 1 := by
    apply ContinuousLinearMap.ext
    intro x
    change C (Q x) = x
    rw [hCx, hQx]
    apply WithLp.ofLp_injective
    refine Prod.ext ?_ ?_
    · change U.val (R x.fst) = x.fst
      rw [hR]
      exact DFunLike.congr_fun U.val_inv x.fst
    · ext i
      change (z - d i) • (e i • x.snd i) = x.snd i
      rw [smul_smul, show e i = (z - d i)⁻¹ from rfl, mul_inv_cancel₀ (hne i), one_smul]
  have hQC : Q * C = 1 := by
    apply ContinuousLinearMap.ext
    intro x
    change Q (C x) = x
    rw [hQx, hCx]
    apply WithLp.ofLp_injective
    refine Prod.ext ?_ ?_
    · change R (U.val x.fst) = x.fst
      rw [hR]
      exact DFunLike.congr_fun U.inv_val x.fst
    · ext i
      change e i • ((z - d i) • x.snd i) = x.snd i
      rw [smul_smul, show e i = (z - d i)⁻¹ from rfl, inv_mul_cancel₀ (hne i), one_smul]
  have hnorm : ‖Q * (B - B₀)‖ < 1 := calc
    _ ≤ ‖Q‖ * ‖B - B₀‖ := norm_mul_le _ _
    _ ≤ L * ‖B - B₀‖ := mul_le_mul_of_nonneg_right hQ (norm_nonneg _)
    _ < L * L⁻¹ := mul_lt_mul_of_pos_left hB hL
    _ = 1 := mul_inv_cancel₀ hL.ne'
  apply spectrum.notMem_iff.mpr
  have hfactor : algebraMap ℂ (X →L[ℂ] X) z - B = C * (1 - Q * (B - B₀)) := by
    rw [mul_sub, mul_one, ← mul_assoc, hCQ, one_mul]
    dsimp only [C]
    abel
  exact hfactor ▸ (show IsUnit (C * (1 - Q * (B - B₀))) from
    (Units.isUnit (⟨C, Q, hCQ, hQC⟩ : (X →L[ℂ] X)ˣ)).mul (Units.oneSub _ hnorm).isUnit)

end TransitiveOperators
