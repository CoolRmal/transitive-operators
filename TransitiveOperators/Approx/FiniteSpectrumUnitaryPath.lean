module

public import Mathlib.Analysis.CStarAlgebra.Unitary.Connected
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Unitary
public import Mathlib.Analysis.CStarAlgebra.lpSpace
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Controlled paths of finite-spectrum unitaries

A finite-spectrum unitary is joined to the identity along the shortest scalar arcs
on its spectrum. The path has a uniform Lipschitz bound, and multiplication on
the right by any fixed element preserves the bound on displacement.
-/

@[expose] public section

noncomputable section

open Complex Set
open scoped ENNReal

namespace TransitiveOperators

private def unitaryArc (t : ℝ) (z : ℂ) : ℂ :=
  Complex.exp (Complex.I * ((t * Complex.arg z : ℝ) : ℂ))

private theorem unitaryArc_zero (z : ℂ) : unitaryArc 0 z = 1 := by simp [unitaryArc]

private theorem unitaryArc_one {z : ℂ} (hz : ‖z‖ = 1) : unitaryArc 1 z = z := by
  simpa [unitaryArc, mul_comm Complex.I, hz] using norm_mul_exp_arg_mul_I z

private theorem norm_unitaryArc (t : ℝ) (z : ℂ) : ‖unitaryArc t z‖ = 1 :=
  Complex.norm_exp_I_mul_ofReal _

private theorem norm_unitaryArc_sub_le (z : ℂ) (s t : ℝ) :
    ‖unitaryArc t z - unitaryArc s z‖ ≤ Real.pi * ‖t - s‖ := by
  have hdiff : unitaryArc t z - unitaryArc s z =
      (unitaryArc (t - s) z - 1) * unitaryArc s z := by
    rw [sub_mul, one_mul]
    unfold unitaryArc
    rw [← exp_add]
    congr 2
    push_cast
    ring
  rw [hdiff, norm_mul, norm_unitaryArc, mul_one]
  calc
    _ ≤ ‖(t - s) * Complex.arg z‖ := Real.norm_exp_I_mul_ofReal_sub_one_le
    _ ≤ _ := by
      rw [norm_mul, mul_comm Real.pi, Real.norm_eq_abs (Complex.arg z)]
      gcongr
      exact Complex.abs_arg_le_pi z

private theorem norm_unitaryArc_sub_one_le {z : ℂ} (hz : ‖z‖ = 1)
    {t : ℝ} (ht : t ∈ Icc 0 1) : ‖unitaryArc t z - 1‖ ≤ ‖z - 1‖ := by
  have htarget : ‖z - 1‖ = ‖unitaryArc 1 z - 1‖ := by rw [unitaryArc_one hz]
  rw [htarget]
  simp only [unitaryArc, Complex.norm_exp_I_mul_ofReal_sub_one, one_mul]
  have harg : |Complex.arg z / 2| ≤ Real.pi / 2 := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact div_le_div_of_nonneg_right (Complex.abs_arg_le_pi z) (by norm_num)
  have htarg : |t * Complex.arg z / 2| ≤ |Complex.arg z / 2| := by
    rw [mul_div_assoc, abs_mul, abs_of_nonneg ht.1]
    exact mul_le_of_le_one_left (abs_nonneg _) ht.2
  simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  have hp : Real.pi / 2 ≤ Real.pi := half_le_self Real.pi_pos.le
  rw [Real.abs_sin_eq_sin_abs_of_abs_le_pi (htarg.trans (harg.trans hp)),
    Real.abs_sin_eq_sin_abs_of_abs_le_pi (harg.trans hp)]
  gcongr
  exact Real.sin_le_sin_of_le_of_le_pi_div_two
    ((neg_nonpos.mpr (by positivity)).trans (abs_nonneg _)) harg htarg

variable {A : Type*} [CStarAlgebra A]

/-- A finite-spectrum unitary admits a path whose Lipschitz constant is at most π.
The displacement from the identity along the path is controlled even after weighting
on the right by an arbitrary element of the algebra. -/
theorem exists_controlled_unitary_path_of_finite_spectrum {u : A} (hu : u ∈ unitary A)
    (hσ : (spectrum ℂ u).Finite) :
    ∃ U : ℝ → A, U 0 = 1 ∧ U 1 = u ∧ (∀ t, U t ∈ unitary A) ∧
      (∀ s t, ‖U t - U s‖ ≤ Real.pi * ‖t - s‖) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, ∀ P : A, ‖(U t - 1) * P‖ ≤ ‖(u - 1) * P‖ := by
  have hnorm : IsStarNormal u := isStarNormal_of_mem_unitary hu
  have hz (z : ℂ) (hz : z ∈ spectrum ℂ u) : ‖z‖ = 1 :=
    spectrum.norm_eq_one_of_unitary hu hz
  let U (t : ℝ) : A := cfc (unitaryArc t) u
  have hsub (s t : ℝ) : U t - U s = cfc (fun z ↦ unitaryArc t z - unitaryArc s z) u :=
    (cfc_sub _ _ u (hσ.continuousOn _) (hσ.continuousOn _)).symm
  have hsub₀ (t : ℝ) : U t - 1 = cfc (fun z ↦ unitaryArc t z - 1) u := by
    unfold U
    rw [← cfc_const_one ℂ u, ← cfc_sub _ _ u (hσ.continuousOn _) (hσ.continuousOn _)]
  refine ⟨U, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [U, unitaryArc_zero, cfc_const_one]
  · unfold U
    conv_rhs => rw [← cfc_id' ℂ u]
    exact cfc_congr fun z hz' ↦ unitaryArc_one (hz z hz')
  · intro t
    unfold U
    apply (cfc_unitary_iff _ u hnorm (hσ.continuousOn _)).mpr
    intro z _
    rw [RCLike.star_def, Complex.conj_mul', norm_unitaryArc]
    norm_num
  · intro s t
    rw [hsub]
    exact norm_cfc_le (by positivity) fun z _ ↦ norm_unitaryArc_sub_le z s t
  · intro t ht P
    let q (z : ℂ) := (unitaryArc t z - 1) / (z - 1)
    have hq : ‖cfc q u‖ ≤ 1 := by
      apply norm_cfc_le (by norm_num)
      intro z hz'
      by_cases he : z = 1
      · simp [q, he]
      · unfold q
        rw [norm_div, div_le_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr he)), one_mul]
        exact norm_unitaryArc_sub_one_le (hz z hz') ht
    have hfac : U t - 1 = cfc q u * (u - 1) := by
      have hx : u - 1 = cfc (fun z : ℂ ↦ z - 1) u := by
        conv_lhs => rw [← cfc_id' ℂ u, ← cfc_const_one ℂ u]
        exact (cfc_sub _ _ u (hσ.continuousOn _) (hσ.continuousOn _)).symm
      rw [hsub₀, hx,
        ← cfc_mul _ _ u (hσ.continuousOn _) (hσ.continuousOn _)]
      apply cfc_congr
      intro z _
      by_cases he : z = 1
      · simp [q, he, unitaryArc]
      · exact (div_mul_cancel₀ _ (sub_ne_zero.mpr he)).symm
    rw [hfac, mul_assoc]
    exact (norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) hq)

/-- Bounded sums of finite-spectrum unitaries admit controlled paths even when the full
spectrum is infinite. The coordinate paths share a common Lipschitz constant. -/
theorem exists_controlled_unitary_path_lp {ι : Type*} {B : ι → Type*}
    [∀ i, CStarAlgebra (B i)] [∀ i, Nontrivial (B i)]
    {u : lp B ∞} (hu : u ∈ unitary (lp B ∞)) (hσ : ∀ i, (spectrum ℂ (u i)).Finite) :
    ∃ U : ℝ → lp B ∞, U 0 = 1 ∧ U 1 = u ∧ (∀ t, U t ∈ unitary (lp B ∞)) ∧
      (∀ s t, ‖U t - U s‖ ≤ Real.pi * ‖t - s‖) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, ∀ P : lp B ∞, ‖(U t - 1) * P‖ ≤ ‖(u - 1) * P‖ := by
  classical
  have hu' (i : ι) : u i ∈ unitary (B i) :=
    Unitary.mem_iff.mpr ⟨congrArg (fun x : lp B ∞ ↦ x i) (Unitary.star_mul_self_of_mem hu),
      congrArg (fun x : lp B ∞ ↦ x i) (Unitary.mul_star_self_of_mem hu)⟩
  choose V hV₀ hV₁ hVu hVl hVp using
    fun i ↦ exists_controlled_unitary_path_of_finite_spectrum (hu' i) (hσ i)
  let U (t : ℝ) : lp B ∞ :=
    ⟨fun i ↦ V i t, memℓp_infty_iff.mpr ⟨1, by
      rintro _ ⟨i, rfl⟩
      exact (CStarRing.norm_of_mem_unitary (hVu i t)).le⟩⟩
  refine ⟨U, ?_, ?_, ?_, ?_, ?_⟩
  · ext i
    exact hV₀ i
  · ext i
    exact hV₁ i
  · intro t
    exact Unitary.mem_iff.mpr ⟨lp.ext (funext fun i ↦ Unitary.star_mul_self_of_mem (hVu i t)),
      lp.ext (funext fun i ↦ Unitary.mul_star_self_of_mem (hVu i t))⟩
  · intro s t
    exact lp.norm_le_of_forall_le (by positivity) fun i ↦ hVl i s t
  · intro t ht P
    refine lp.norm_le_of_forall_le (norm_nonneg _) fun i ↦ (hVp i t ht (P i)).trans ?_
    exact lp.norm_apply_le_norm ENNReal.top_ne_zero ((u - 1) * P) i

end TransitiveOperators
