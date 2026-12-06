module

public import TransitiveOperators.Approx.TriangularSpectrum
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Spectral perturbations from auxiliary diagonal blocks

Rational operator-valued corrections with finitely many simple poles can be represented
as the Schur complement of a bounded operator on a larger Hilbert space. The total norm
of the residues bounds the size of the coupling to the additional diagonal blocks.
-/

@[expose] public section

noncomputable section

namespace TransitiveOperators

open ContinuousLinearMap

section Banach

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y]

/-- Elimination of an invertible diagonal block in a system of two operator equations. -/
theorem bijective_coupled_iff {A : X →L[ℂ] X} {D : Y →L[ℂ] Y}
    (U : Y →L[ℂ] X) (V : X →L[ℂ] Y) (R : Y →L[ℂ] Y)
    (hDR : D * R = 1) (hRD : R * D = 1) :
    Function.Bijective (fun x : X × Y ↦ (A x.1 + U x.2, V x.1 + D x.2)) ↔
      Function.Bijective (A - U.comp (R.comp V)) := by
  have hD (y : Y) : D (R y) = y := DFunLike.congr_fun hDR y
  have hR (y : Y) : R (D y) = y := DFunLike.congr_fun hRD y
  have hsolve (x : X) (y v : Y) :
      V x + D y = v ↔ y = R (v - V x) := by
    constructor
    · intro h
      rw [← h, add_comm, add_sub_cancel_right, hR]
    · intro h
      rw [h, hD, add_comm, sub_add_cancel]
  have hfirst (x : X) (v : Y) :
      A x + U (R (v - V x)) = (A - U.comp (R.comp V)) x + U (R v) := by
    simp only [map_sub, sub_apply, comp_apply]
    abel
  constructor
  · intro ⟨hinj, hsurj⟩
    constructor
    · intro x x' h
      have he : (x, -(R (V x))) = (x', -(R (V x'))) := by
        apply hinj
        change A x - U (R (V x)) = A x' - U (R (V x')) at h
        simpa only [map_neg, hD, add_neg_cancel, _root_.sub_eq_add_neg, and_true, Prod.mk.injEq]
          using h
      exact congrArg Prod.fst he
    · intro u
      obtain ⟨⟨x, y⟩, h⟩ := hsurj (u, 0)
      have hy := (hsolve x y 0).mp (congrArg Prod.snd h)
      have hx := congrArg Prod.fst h
      change A x + U y = u at hx
      rw [hy, hfirst, map_zero, map_zero, add_zero] at hx
      exact ⟨x, hx⟩
  · intro ⟨hinj, hsurj⟩
    constructor
    · rintro ⟨x, y⟩ ⟨x', y'⟩ h
      let v := V x + D y
      have hy := (hsolve x y v).mp rfl
      have hy' := (hsolve x' y' v).mp (congrArg Prod.snd h).symm
      have hx := congrArg Prod.fst h
      change A x + U y = A x' + U y' at hx
      rw [hy, hy', hfirst, hfirst, add_left_inj] at hx
      have hxx' := hinj hx
      exact Prod.ext hxx' (by rw [hy, hy', hxx'])
    · rintro ⟨u, v⟩
      obtain ⟨x, hx⟩ := hsurj (u - U (R v))
      refine ⟨(x, R (v - V x)), Prod.ext ?_ ((hsolve x _ v).mpr rfl)⟩
      change A x + U (R (v - V x)) = u
      rw [hfirst, hx, sub_add_cancel]

end Banach

section Factorization

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
variable {ι : Type*} [Fintype ι]

omit [NormedSpace ℂ H] in
private theorem sum_norm_mul_le_sqrt_sum_mul_norm (r : ι → ℝ) (x : PiLp 2 fun _ : ι ↦ H) :
    ∑ i, r i * ‖x i‖ ≤ √(∑ i, r i ^ 2) * ‖x‖ := by
  rw [PiLp.norm_eq_of_L2]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _

/-- A rational correction with finitely many poles factors through a scalar diagonal block.
The row and column factors have norms at most the square root of the sum of the norms of
the residues. -/
theorem exists_rational_feedback_factors (C : ι → H →L[ℂ] H) :
    ∃ (U : (PiLp 2 fun _ : ι ↦ H) →L[ℂ] H) (V : H →L[ℂ] (PiLp 2 fun _ : ι ↦ H)),
      ‖U‖ ≤ √(∑ i, ‖C i‖) ∧ ‖V‖ ≤ √(∑ i, ‖C i‖) ∧
      (∀ (a : ι → ℂ) x,
        U (WithLp.toLp 2 (fun i ↦ a i • (V x) i)) = ∑ i, a i • C i x) ∧
      ∀ F : Submodule ℂ H, (∀ i x, x ∈ F → C i x ∈ F) →
        (∀ x : PiLp 2 fun _ : ι ↦ H, (∀ i, x i ∈ F) → U x ∈ F) ∧
        (∀ x ∈ F, ∀ i, (V x) i ∈ F) := by
  classical
  let r (i : ι) : ℝ := √‖C i‖
  have hr (i : ι) : 0 ≤ r i := Real.sqrt_nonneg _
  have hr₂ (i : ι) : r i ^ 2 = ‖C i‖ := Real.sq_sqrt (norm_nonneg _)
  let S (i : ι) : H →L[ℂ] H := ((r i : ℂ)⁻¹) • C i
  have hS (i : ι) : ‖S i‖ = r i := by
    have hn : ‖(r i : ℂ)⁻¹‖ = (r i)⁻¹ := by
      rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (hr i)]
    rw [show ‖S i‖ = _ from norm_smul _ _, hn, ← hr₂]
    by_cases hz : r i = 0
    · simp [hz]
    · rw [pow_two, ← mul_assoc, inv_mul_cancel₀ hz, one_mul]
  have hSr (i : ι) (x : H) : (r i : ℂ) • S i x = C i x := by
    by_cases hz : r i = 0
    · have hc : C i = 0 := norm_eq_zero.mp (by rw [← hr₂, hz, zero_pow (by decide)])
      simp [hc, hz]
    · change (r i : ℂ) • ((r i : ℂ)⁻¹ • C i x) = C i x
      rw [smul_smul, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hz), one_smul]
  let Uₗ : (PiLp 2 fun _ : ι ↦ H) →ₗ[ℂ] H :=
    { toFun := fun x ↦ ∑ i, S i (x i)
      map_add' := fun x y ↦ by simp only [PiLp.add_apply, map_add, Finset.sum_add_distrib]
      map_smul' := fun c x ↦ by
        simp only [PiLp.smul_apply, map_smul, Finset.smul_sum, RingHom.id_apply] }
  let Vₗ : H →ₗ[ℂ] (PiLp 2 fun _ : ι ↦ H) :=
    { toFun := fun x ↦ WithLp.toLp 2 (fun i ↦ (r i : ℂ) • x)
      map_add' := fun x y ↦ by ext i; exact smul_add _ _ _
      map_smul' := fun c x ↦ by ext i; exact smul_comm _ _ _ }
  let M : ℝ := √(∑ i, ‖C i‖)
  have hU (x : PiLp 2 fun _ : ι ↦ H) : ‖Uₗ x‖ ≤ M * ‖x‖ := by
    calc
      _ ≤ ∑ i, ‖S i (x i)‖ := norm_sum_le _ _
      _ ≤ ∑ i, r i * ‖x i‖ := by
        apply Finset.sum_le_sum
        intro i _
        rw [← hS]
        exact (S i).le_opNorm _
      _ ≤ √(∑ i, r i ^ 2) * ‖x‖ := sum_norm_mul_le_sqrt_sum_mul_norm r x
      _ = M * ‖x‖ := by simp only [hr₂, M]
  have hV (x : H) : ‖Vₗ x‖ ≤ M * ‖x‖ := by
    change ‖WithLp.toLp 2 (fun i ↦ (r i : ℂ) • x)‖ ≤ M * ‖x‖
    rw [PiLp.norm_eq_of_L2]
    simp only [norm_smul, Complex.norm_real, Real.norm_of_nonneg (hr _), mul_pow,
      hr₂, ← Finset.sum_mul, Real.sqrt_mul (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _),
      Real.sqrt_sq (norm_nonneg _), M, le_refl]
  refine ⟨Uₗ.mkContinuous M hU, Vₗ.mkContinuous M hV, ?_, ?_, ?_, ?_⟩
  · exact LinearMap.mkContinuous_norm_le _ (Real.sqrt_nonneg _) _
  · exact LinearMap.mkContinuous_norm_le _ (Real.sqrt_nonneg _) _
  · intro a x
    change (∑ i, S i (a i • ((r i : ℂ) • x))) = ∑ i, a i • C i x
    simp only [map_smul, hSr]
  · intro F hF
    constructor
    · intro x hx
      change ∑ i, ((r i : ℂ)⁻¹) • C i (x i) ∈ F
      exact F.sum_mem fun i _ ↦ F.smul_mem _ (hF i _ (hx i))
    · intro x hx i
      exact F.smul_mem (r i : ℂ) hx

end Factorization

section Realization

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
variable {ι : Type*} [Fintype ι]

local notation "K" => (PiLp 2 fun _ : ι ↦ H)
local notation "W" => (WithLp 2 (H × K))

/-- The finite diagonal with scalar entries `a i` and copies of `H` as its summands. -/
def scalarBlockDiagonal (a : ι → ℂ) : K →L[ℂ] K :=
  let e := PiLp.continuousLinearEquiv 2 ℂ (fun _ : ι ↦ H)
  e.symm.toContinuousLinearMap.comp
    ((ContinuousLinearMap.pi fun i ↦ a i • ContinuousLinearMap.proj i).comp
      e.toContinuousLinearMap)

omit [Fintype ι] in
@[simp]
theorem scalarBlockDiagonal_apply (a : ι → ℂ) (x : K) (i : ι) :
    scalarBlockDiagonal a x i = a i • x i := rfl

def coupledOp (A : H →L[ℂ] H) (D : K →L[ℂ] K)
    (U : K →L[ℂ] H) (V : H →L[ℂ] K) : W →L[ℂ] W :=
  let e := WithLp.prodContinuousLinearEquiv 2 ℂ H K
  let M := (A.comp (fst ℂ H K) + U.comp (snd ℂ H K)).prod
    (V.comp (fst ℂ H K) + D.comp (snd ℂ H K))
  e.symm.toContinuousLinearMap.comp (M.comp e.toContinuousLinearMap)

/-- Coordinate formula for a coupled operator. -/
theorem coupledOp_apply (A : H →L[ℂ] H) (D : K →L[ℂ] K)
    (U : K →L[ℂ] H) (V : H →L[ℂ] K) (x : W) :
    coupledOp A D U V x = WithLp.toLp 2 (A x.fst + U x.snd, V x.fst + D x.snd) := rfl

/-- A scalar-block extension has operator norm at most a common norm bound. -/
theorem norm_coupledOp_scalarBlockDiagonal_le (A : H →L[ℂ] H) (d : ι → ℂ) {M : ℝ}
    (hA : ‖A‖ ≤ M) (hd : ∀ i, ‖d i‖ ≤ M) :
    ‖coupledOp A (scalarBlockDiagonal d) 0 0‖ ≤ M := by
  let D : K →L[ℂ] K := scalarBlockDiagonal d
  have hM := (norm_nonneg A).trans hA
  have hD (x : K) : ‖D x‖ ≤ M * ‖x‖ := by
    apply le_of_sq_le_sq _ (mul_nonneg hM (norm_nonneg _))
    simp only [PiLp.norm_sq_eq_of_L2, mul_pow, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    rw [show D x i = d i • x i from rfl, norm_smul, mul_pow]
    gcongr
    exact hd i
  refine opNorm_le_bound _ hM fun x ↦ ?_
  have hX : coupledOp A D 0 0 x = WithLp.toLp 2 (A x.fst, D x.snd) := by
    change WithLp.toLp 2 (A x.fst + 0, 0 + D x.snd) = _
    simp only [add_zero, zero_add]
  have hAx : ‖A x.fst‖ ≤ M * ‖x.fst‖ :=
    (A.le_opNorm _).trans (mul_le_mul_of_nonneg_right hA (norm_nonneg _))
  apply le_of_sq_le_sq _ (mul_nonneg hM (norm_nonneg _))
  rw [hX, WithLp.prod_norm_sq_eq_of_L2, mul_pow, WithLp.prod_norm_sq_eq_of_L2 x, mul_add]
  change ‖A x.fst‖ ^ 2 + ‖D x.snd‖ ^ 2 ≤ _
  grw [hAx, hD, mul_pow, mul_pow]

/-- Rational operator-valued feedback can be realized by a small perturbation of a direct sum
with a fixed diagonal operator. Away from the poles, invertibility is governed exactly by the
feedback-corrected pencil. -/
theorem exists_operator_rational_feedback [CompleteSpace H] (A : H →L[ℂ] H)
    (d : ι → ℂ) (C : ι → H →L[ℂ] H) :
    ∃ B : W →L[ℂ] W,
      ‖B - coupledOp A (scalarBlockDiagonal d) 0 0‖ ≤ √(∑ i, ‖C i‖) ∧
      (∀ z : ℂ, (∀ i, d i ≠ z) →
        (z ∉ spectrum ℂ B ↔ IsUnit
          (A - algebraMap ℂ (H →L[ℂ] H) z - ∑ i, (d i - z)⁻¹ • C i))) ∧
      ∀ F : Submodule ℂ H, (∀ x ∈ F, A x ∈ F) →
        (∀ i x, x ∈ F → C i x ∈ F) →
        ∀ x : W, x.fst ∈ F → (∀ i, x.snd i ∈ F) →
          (B x).fst ∈ F ∧ ∀ i, (B x).snd i ∈ F := by
  classical
  obtain ⟨U, V, hU, hV, hUV, hF⟩ := exists_rational_feedback_factors C
  let D : K →L[ℂ] K := scalarBlockDiagonal d
  let B := coupledOp A D U V
  refine ⟨B, ?_, ?_, ?_⟩
  · let M : ℝ := √(∑ i, ‖C i‖)
    have hM : 0 ≤ M := Real.sqrt_nonneg _
    refine opNorm_le_bound _ hM fun x ↦ ?_
    have hB : (B - coupledOp A D 0 0) x = WithLp.toLp 2 (U x.snd, V x.fst) := by
      change WithLp.toLp 2 (A x.fst + U x.snd, V x.fst + D x.snd) -
        WithLp.toLp 2 (A x.fst + 0, 0 + D x.snd) = _
      apply (WithLp.prodContinuousLinearEquiv 2 ℂ H K).injective
      change (A x.fst + U x.snd - (A x.fst + 0), V x.fst + D x.snd - (0 + D x.snd)) =
        (U x.snd, V x.fst)
      simp only [add_zero, zero_add, add_sub_cancel_left, add_sub_cancel_right]
    have hx₁ : ‖V x.fst‖ ≤ M * ‖x.fst‖ :=
      (V.le_opNorm _).trans (mul_le_mul_of_nonneg_right hV (norm_nonneg _))
    have hx₂ : ‖U x.snd‖ ≤ M * ‖x.snd‖ :=
      (U.le_opNorm _).trans (mul_le_mul_of_nonneg_right hU (norm_nonneg _))
    apply le_of_sq_le_sq _ (mul_nonneg hM (norm_nonneg _))
    rw [hB, WithLp.prod_norm_sq_eq_of_L2, mul_pow, WithLp.prod_norm_sq_eq_of_L2 x, mul_add]
    change ‖U x.snd‖ ^ 2 + ‖V x.fst‖ ^ 2 ≤ _
    grw [hx₁, hx₂, mul_pow, mul_pow]
    rw [add_comm]
  · intro z hz
    let D' := D - algebraMap ℂ (K →L[ℂ] K) z
    let R : K →L[ℂ] K := scalarBlockDiagonal (fun i ↦ (d i - z)⁻¹)
    have hD' (x : K) (i : ι) : D' x i = (d i - z) • x i := by
      change d i • x i - z • x i = _
      exact (sub_smul _ _ _).symm
    have hDR : D' * R = 1 := by
      ext x i
      change D' (R x) i = x i
      rw [hD', show R x i = (d i - z)⁻¹ • x i from rfl, smul_smul,
        mul_inv_cancel₀ (sub_ne_zero.mpr (hz i)), one_smul]
    have hRD : R * D' = 1 := by
      ext x i
      change (d i - z)⁻¹ • (D' x i) = x i
      rw [hD', smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr (hz i)), one_smul]
    have hcomp : U.comp (R.comp V) = ∑ i, (d i - z)⁻¹ • C i := by
      ext x
      have hR : R (V x) = WithLp.toLp 2 (fun i ↦ (d i - z)⁻¹ • (V x) i) := by
        ext i
        exact scalarBlockDiagonal_apply _ _ _
      simpa only [comp_apply, sum_apply, smul_apply, hR] using
        hUV (fun i ↦ (d i - z)⁻¹) x
    let A' := A - algebraMap ℂ (H →L[ℂ] H) z
    let e := WithLp.prodContinuousLinearEquiv 2 ℂ H K
    have hB : ⇑(B - algebraMap ℂ (W →L[ℂ] W) z) =
        e.symm ∘ (fun x : H × K ↦ (A' x.1 + U x.2, V x.1 + D' x.2)) ∘ e := by
      funext x
      apply e.injective
      change (A x.fst + U x.snd - z • x.fst, V x.fst + D x.snd - z • x.snd) =
        (A x.fst - z • x.fst + U x.snd, V x.fst + (D x.snd - z • x.snd))
      exact Prod.ext (by abel_nf) (by abel_nf)
    rw [spectrum.notMem_iff, IsUnit.sub_iff,
      ContinuousLinearMap.isUnit_iff_bijective, ContinuousLinearMap.isUnit_iff_bijective, hB]
    rw [e.symm.bijective.of_comp_iff', Function.Bijective.of_comp_iff _ e.bijective]
    rw [← hcomp]
    exact bijective_coupled_iff U V R hDR hRD
  · intro F hA hC x hx hy
    obtain ⟨hU', hV'⟩ := hF F hC
    change A x.fst + U x.snd ∈ F ∧ ∀ i, (V x.fst) i + d i • x.snd i ∈ F
    exact ⟨F.add_mem (hA _ hx) (hU' _ hy),
      fun i ↦ F.add_mem (hV' _ hx i) (F.smul_mem _ (hy i))⟩

end Realization

end TransitiveOperators
