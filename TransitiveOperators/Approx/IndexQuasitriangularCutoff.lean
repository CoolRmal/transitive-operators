module

public import TransitiveOperators.Analysis.LavrentievPompeiu
public import TransitiveOperators.Approx.FiniteSpectrumApprox
public import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# A cutoff representation of the identity by the resolvent

An area integral of the resolvent against the Cauchy–Riemann derivative of a cutoff
represents the identity whenever the cutoff is identically one near the spectrum.
-/

@[expose] public section

noncomputable section

open Complex ContinuousLinearMap Filter MeasureTheory Set Topology
open scoped Interval

namespace TransitiveOperators

open Lavrentiev Riesz

/-- Cut off inside an open neighborhood of a compact set, with a plateau on a neighborhood
of the compact set itself. -/
theorem exists_contDiff_complex_cutoff {K U : Set ℂ} (hK : IsCompact K) (hU : IsOpen U)
    (hKU : K ⊆ U) :
    ∃ χ : ℂ → ℂ, ContDiff ℝ 1 χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ U ∧
      ∀ z ∈ K, χ =ᶠ[𝓝 z] fun _ ↦ 1 := by
  obtain ⟨L, hL, hKL, hLU⟩ := exists_compact_between hK hU hKU
  obtain ⟨M, hM, hKM, hML⟩ := exists_compact_between hK isOpen_interior hKL
  obtain ⟨f, hf, _, hfs, hf₁⟩ := exists_contDiff_support_eq_eq_one_iff
    (n := 1) isOpen_interior hM.isClosed hML
  let χ (z : ℂ) : ℂ := f z
  have hs : Function.support χ = interior L := by
    simpa [χ, Function.support] using hfs
  have ht : tsupport χ ⊆ L := closure_minimal (hs ▸ interior_subset) hL.isClosed
  refine ⟨χ, ofRealCLM.contDiff.comp hf, hL.of_isClosed_subset isClosed_closure ht, ht.trans hLU,
    fun z hz ↦ ?_⟩
  filter_upwards [isOpen_interior.mem_nhds (hKM hz)] with w hw
  change (f w : ℂ) = 1
  exact_mod_cast (hf₁ w).mp (interior_subset hw)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private theorem sqSum_resolvent_eq_two_pi_I_of_isInner (T : H →L[ℂ] H)
    (g : Grid) (hd : 0 < g.δ) (q : ℤ × ℤ)
    (hσ : ∀ z ∈ spectrum ℂ T, g.IsInner q z) :
    g.sqSum {q} (resolvent T) = (2 * Real.pi * I) • (1 : H →L[ℂ] H) := by
  classical
  let Q : Finset (ℤ × ℤ) := {q}
  have hQ (p) : p ∈ Q ↔ (g.square p ∩ spectrum ℂ T).Nonempty ∨ p = q := by
    refine ⟨fun h ↦ Or.inr (Finset.mem_singleton.mp h), ?_⟩
    rintro (⟨z, hz, hzt⟩ | hp)
    · exact Finset.mem_singleton.mpr ((hσ z hzt).eq_of_mem_square hd hz)
    · exact Finset.mem_singleton.mpr hp
  have hbd (z) (hz : z ∈ g.bdrySet Q) : z ∉ spectrum ℂ T := by
    intro hzt
    obtain ⟨_, _, _, p, hp, hzp⟩ := g.exists_of_mem_bdrySet hz
    exact hp ((hQ p).mpr (Or.inl ⟨z, hzp, hzt⟩))
  have hbd' (z) (hz : z ∈ g.bdrySet (Grid.nbhd Q)) : z ∉ spectrum ℂ T := by
    intro hzt
    exact g.notMem_bdrySet_nbhd hd (Finset.mem_singleton_self q) (hσ z hzt).mem_square hz
  let P := g.riesz Q T
  have hP : IsIdempotentElem P :=
    g.isIdempotentElem_riesz hd (Grid.subset_nbhd Q) hbd hbd'
      (fun p _ hp z hz hzt ↦ hp ((hQ p).mpr (Or.inl ⟨z, hz, hzt⟩)))
      (fun _ hp _ hz ↦ g.notMem_bdrySet_nbhd hd hp hz)
      (fun p hp p' h₁ h₂ ↦ Grid.mem_nbhd.mpr ⟨p, hp, h₁, h₂⟩)
  have hc : Commute P T := Grid.commute_riesz hbd
  have hK : MapsTo T P.ker P.ker := (hP.commute_iff.mp hc).2
  have hKinv (x : H) : (1 - P) x ∈ P.ker := by
    change P (x - P x) = 0
    rw [map_sub, show P (P x) = P x from congrArg (fun A : H →L[ℂ] H ↦ A x) hP.eq, sub_self]
  have hKone (x : H) (hx : x ∈ P.ker) : (1 - P) x = x := by
    change P x = 0 at hx
    change x - P x = x
    rw [hx, sub_zero]
  have hPc : Commute (1 - P) T := (Commute.one_left T).sub_left hc
  have hKσ : spectrum ℂ (T.restrict hK) = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr fun z ↦ ?_
    by_cases hzT : z ∈ spectrum ℂ T
    · have hzbd : z ∉ g.bdrySet Q := fun hb ↦ hbd z hb hzT
      let S := -((2 * Real.pi * I)⁻¹ • g.bdry Q (fun w ↦ (z - w)⁻¹ • resolvent T w))
      apply notMem_spectrum_restrict_of_mul_eq_projection hK hKinv hKone hPc
        (((Grid.commute_bdry_smul_resolvent hbd hzbd).smul_right _).neg_right :
          Commute _ S)
      have hs := Grid.mul_bdry_eq hbd hzbd
      rw [Grid.sqSum_inv_sub_of_isInner hd (Finset.mem_singleton_self q) (hσ z hzT)] at hs
      dsimp only [S, P, Grid.riesz]
      rw [mul_neg, mul_smul_comm, hs, smul_sub, smul_smul,
        inv_mul_cancel₀ Grid.two_pi_I_ne_zero, one_smul, neg_sub]
    · let D := algebraMap ℂ (H →L[ℂ] H) z - T
      have hD : Commute D (1 - P) :=
        ((Algebra.commute_algebraMap_left z (1 - P)).symm.sub_right hPc).symm
      apply notMem_spectrum_restrict_of_mul_eq_projection hK hKinv hKone hPc
        (hD.mul_right (commute_ringInverse (Commute.refl D)))
      change D * ((1 - P) * Ring.inverse D) = 1 - P
      rw [← mul_assoc, hD.eq, mul_assoc,
        Ring.mul_inverse_cancel _ (spectrum.notMem_iff.mp hzT), mul_one]
  have htriv : Subsingleton P.ker := by
    let : CompleteSpace P.ker := P.isClosed_ker.completeSpace_coe
    rcases subsingleton_or_nontrivial P.ker with h | h
    · exact h
    · exact False.elim ((spectrum.nonempty (T.restrict hK)).ne_empty hKσ)
  have hPone : P = 1 := by
    apply ContinuousLinearMap.ext
    intro x
    have h := congrArg Subtype.val (htriv.elim (⟨(1 - P) x, hKinv x⟩ : P.ker) 0)
    exact (sub_eq_zero.mp (show x - P x = 0 from h)).symm
  change g.riesz Q T = 1 at hPone
  rw [Grid.riesz] at hPone
  simpa only [smul_smul, mul_inv_cancel₀ Grid.two_pi_I_ne_zero, one_smul] using
    congrArg ((2 * Real.pi * I) • ·) hPone

private theorem dbar_eq_zero_of_eventuallyEq_one {χ : ℂ → ℂ} {z : ℂ}
    (hz : χ =ᶠ[𝓝 z] fun _ ↦ 1) : dbar χ z = 0 := by
  simp [dbar, hz.fderiv_eq]

private theorem cutoff_resolvent_derivative (T : H →L[ℂ] H) {χ : ℂ → ℂ}
    (hχ : Differentiable ℝ χ) (hχ₁ : ∀ z ∈ spectrum ℂ T, χ =ᶠ[𝓝 z] fun _ ↦ 1) :
    let F : ℂ → (H →L[ℂ] H) := fun z ↦ (χ z - 1) • resolvent T z
    Differentiable ℝ F ∧ ∀ z,
      I • fderiv ℝ F z 1 - fderiv ℝ F z I = (2 * I) • (dbar χ z • resolvent T z) := by
  dsimp only
  let F : ℂ → (H →L[ℂ] H) := fun z ↦ (χ z - 1) • resolvent T z
  have hF (z) : DifferentiableAt ℝ F z ∧
      I • fderiv ℝ F z 1 - fderiv ℝ F z I = (2 * I) • (dbar χ z • resolvent T z) := by
    by_cases hz : z ∈ spectrum ℂ T
    · have he : F =ᶠ[𝓝 z] fun _ ↦ 0 := (hχ₁ z hz).mono fun w hw ↦ by simp [F, hw]
      have hzD := (hasFDerivAt_const (𝕜 := ℝ) (0 : H →L[ℂ] H) z).congr_of_eventuallyEq he
      refine ⟨hzD.differentiableAt, ?_⟩
      simp [he.fderiv_eq, dbar_eq_zero_of_eventuallyEq_one (hχ₁ z hz)]
    · have hD := (differentiableAt_resolvent hz).hasFDerivAt.restrictScalars ℝ
      have hχD := (hχ z).hasFDerivAt.sub_const (1 : ℂ)
      have hFD := hχD.smul hD
      change HasFDerivAt F _ z at hFD
      refine ⟨hFD.differentiableAt, ?_⟩
      rw [hFD.fderiv]
      simp only [add_apply, smul_apply, ContinuousLinearMap.coe_restrictScalars',
        ContinuousLinearMap.smulRight_apply]
      have hDI : fderiv ℂ (resolvent T) z I = I • fderiv ℂ (resolvent T) z 1 := by
        rw [← (fderiv ℂ (resolvent T) z).map_smul I (1 : ℂ), smul_eq_mul, mul_one]
      rw [hDI, smul_add, smul_comm I (χ z - 1), add_sub_add_left_eq_sub]
      rw [smul_smul, ← sub_smul, smul_smul, dbar]
      congr 1
      calc
        _ = I * (fderiv ℝ χ z 1) + I ^ 2 * (fderiv ℝ χ z I) := by rw [I_sq]; ring
        _ = _ := by ring
  exact ⟨fun z ↦ (hF z).1, fun z ↦ (hF z).2⟩

/-- The product of the cutoff derivative with the resolvent is continuous, including at the
spectrum, where the derivative vanishes on a neighborhood. -/
theorem continuous_dbar_smul_resolvent (T : H →L[ℂ] H) {χ : ℂ → ℂ}
    (hχ : ContDiff ℝ 1 χ) (hχ₁ : ∀ z ∈ spectrum ℂ T, χ =ᶠ[𝓝 z] fun _ ↦ 1) :
    Continuous (fun z ↦ dbar χ z • resolvent T z) := by
  refine continuous_iff_continuousAt.mpr fun z ↦ ?_
  by_cases hz : z ∈ spectrum ℂ T
  · have he : (fun z ↦ dbar χ z • resolvent T z) =ᶠ[𝓝 z] fun _ ↦ 0 := by
      filter_upwards [(hχ₁ z hz).eventuallyEq_nhds] with w hw
      rw [dbar_eq_zero_of_eventuallyEq_one hw, zero_smul]
    exact continuousAt_const.congr he.symm
  · exact (continuous_dbar hχ).continuousAt.smul (continuousAt_resolvent hz)

omit [CompleteSpace H] in
private theorem tsupport_dbar_smul_resolvent_subset (T : H →L[ℂ] H) (χ : ℂ → ℂ) :
    tsupport (fun z ↦ dbar χ z • resolvent T z) ⊆ tsupport χ := by
  refine (closure_mono (t := Function.support (dbar χ)) ?_).trans ?_
  · intro z hz hd
    exact hz (by simp [hd])
  · refine (closure_mono (t := Function.support (fderiv ℝ χ)) ?_).trans
      (tsupport_fderiv_subset ℝ)
    intro z hz hD
    exact hz (by simp [dbar, hD])

/-- A complex area integral on a rectangle is the iterated integral in real coordinates. -/
theorem integral_rect_complex_eq_iterated {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {f : ℂ → E} {z w : ℂ}
    (hre : z.re ≤ w.re) (him : z.im ≤ w.im)
    (hi : IntegrableOn f (Icc z.re w.re ×ℂ Icc z.im w.im)) :
    (∫ y in Icc z.re w.re ×ℂ Icc z.im w.im, f y) =
      ∫ x in z.re..w.re, ∫ y in z.im..w.im, f (x + y * I) := by
  let e := measurableEquivRealProd.symm
  have hp : MeasurePreserving e volume volume := volume_preserving_equiv_real_prod.symm
  have hpre : e ⁻¹' (Icc z.re w.re ×ℂ Icc z.im w.im) =
      Icc z.re w.re ×ˢ Icc z.im w.im := rfl
  have hi' := (hp.integrableOn_comp_preimage e.measurableEmbedding).mpr hi
  rw [hpre, Measure.volume_eq_prod] at hi'
  rw [← hp.setIntegral_preimage_emb e.measurableEmbedding, hpre, Measure.volume_eq_prod]
  change (∫ p in Icc z.re w.re ×ˢ Icc z.im w.im, (f ∘ e) p ∂volume.prod volume) = _
  rw [setIntegral_prod _ hi', intervalIntegral.integral_of_le hre, ← integral_Icc_eq_integral_Ioc]
  simp only [intervalIntegral.integral_of_le him, ← integral_Icc_eq_integral_Ioc,
    Function.comp_apply, e, measurableEquivRealProd_symm_apply, mk_eq_add_mul_I]

/-- Area-integral formula for the identity, with a compactly supported cutoff equal to one
near the spectrum. -/
theorem integral_dbar_smul_resolvent (T : H →L[ℂ] H) {χ : ℂ → ℂ}
    (hχ : ContDiff ℝ 1 χ) (hχc : HasCompactSupport χ)
    (hχ₁ : ∀ z ∈ spectrum ℂ T, χ =ᶠ[𝓝 z] fun _ ↦ 1) :
    ∫ z, dbar χ z • resolvent T z = (-Real.pi : ℂ) • (1 : H →L[ℂ] H) := by
  let F : ℂ → (H →L[ℂ] H) := fun z ↦ (χ z - 1) • resolvent T z
  let G : ℂ → (H →L[ℂ] H) := fun z ↦ dbar χ z • resolvent T z
  obtain ⟨hFdiff, hFderiv⟩ := cutoff_resolvent_derivative T (hχ.differentiable one_ne_zero) hχ₁
  have hFderiv' (x) : I • fderiv ℝ F x 1 - fderiv ℝ F x I = (2 * I) • G x := hFderiv x
  have hGc : HasCompactSupport G :=
    hχc.isCompact.of_isClosed_subset isClosed_closure (tsupport_dbar_smul_resolvent_subset T χ)
  have hGcont : Continuous G := continuous_dbar_smul_resolvent T hχ hχ₁
  have hGi : Integrable G := hGcont.integrable_of_hasCompactSupport hGc
  obtain ⟨s, hs⟩ := hχc.isCompact.isBounded.subset_closedBall (0 : ℂ)
  let r := max s ‖T‖ + 1
  have hr : 0 < r := by dsimp [r]; linarith [le_max_right s ‖T‖, norm_nonneg T]
  let g : Grid := ⟨2 * r, ⟨-r, -r⟩⟩
  let q : ℤ × ℤ := (0, 0)
  let z := g.corner q
  let w := g.corner (q + (1, 1))
  have hre : z.re ≤ w.re := by
    simp only [z, w, g, q, Grid.corner, Grid.x, Prod.fst_add, zero_add, Int.cast_one,
      Int.cast_zero, one_mul, zero_mul, add_zero]
    linarith
  have him : z.im ≤ w.im := by
    simp only [z, w, g, q, Grid.corner, Grid.y, Prod.snd_add, zero_add, Int.cast_one,
      Int.cast_zero, one_mul, zero_mul, add_zero]
    linarith
  have hinner (x : ℂ) (hx : ‖x‖ < r) : g.IsInner q x := by
    simp only [Grid.IsInner, Grid.x, Grid.y, g, q, zero_add, Int.cast_zero, Int.cast_one,
      zero_mul, one_mul, add_zero]
    obtain ⟨hr₁, hr₂⟩ := abs_lt.mp ((abs_re_le_norm x).trans_lt hx)
    obtain ⟨hi₁, hi₂⟩ := abs_lt.mp ((abs_im_le_norm x).trans_lt hx)
    exact ⟨hr₁, by linarith, hi₁, by linarith⟩
  have hsupport (x) (hx : x ∈ tsupport χ) : g.IsInner q x := by
    have hsx := hs hx
    rw [Metric.mem_closedBall, dist_zero_right] at hsx
    apply hinner
    dsimp [r]
    linarith [le_max_left s ‖T‖]
  have hsq : g.square q = Icc z.re w.re ×ℂ Icc z.im w.im := by
    change [[z.re, w.re]] ×ℂ [[z.im, w.im]] = _
    rw [uIcc_of_le hre, uIcc_of_le him]
  have hci : ∀ x, x ∉ g.square q → G x = 0 := fun x hx ↦
    image_eq_zero_of_notMem_tsupport fun hg ↦
      hx (hsupport x (tsupport_dbar_smul_resolvent_subset T χ hg)).mem_square
  have hχbd (x) (hx : x ∈ g.bdrySet {q}) : χ x = 0 := by
    apply image_eq_zero_of_notMem_tsupport
    intro hxχ
    obtain ⟨_, _, _, p, hp, hxp⟩ := g.exists_of_mem_bdrySet hx
    exact hp (Finset.mem_singleton.mpr ((hsupport x hxχ).eq_of_mem_square (by
      change 0 < 2 * r; positivity) hxp))
  have hboundary : g.sqSum {q} F = -(g.sqSum {q} (resolvent T)) := by
    simp only [Grid.sqSum_eq_bdry]
    calc
      _ = g.bdry {q} (fun x ↦ (-1 : ℂ) • resolvent T x) :=
        g.bdry_congr (fun x hx ↦ by simp [F, hχbd x hx])
      _ = _ := by rw [g.bdry_const_smul, neg_one_smul]
  have hrect (x) (hx : x ∈ spectrum ℂ T) : g.IsInner q x := by
    apply hinner
    dsimp [r]
    linarith [spectrum.norm_le_norm_of_mem hx, le_max_right s ‖T‖]
  rw [sqSum_resolvent_eq_two_pi_I_of_isInner T g (by change 0 < 2 * r; positivity) q hrect]
    at hboundary
  simp only [Grid.sqSum, Finset.sum_singleton] at hboundary
  change rectIntegral F z w = -((2 * Real.pi * I) • (1 : H →L[ℂ] H)) at hboundary
  have hint : IntegrableOn (fun x ↦ (2 * I) • G x) (Icc z.re w.re ×ℂ Icc z.im w.im) :=
    (hGi.smul (2 * I)).integrableOn
  have hstokes := Complex.integral_boundary_rect_of_differentiableOn_real F z w
    hFdiff.differentiableOn (by simpa only [hFderiv', uIcc_of_le hre, uIcc_of_le him] using hint)
  change rectIntegral F z w = _ at hstokes
  simp_rw [hFderiv'] at hstokes
  rw [← integral_rect_complex_eq_iterated hre him hint, ← hsq,
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx ↦ by rw [hci x hx, smul_zero]),
    integral_smul, hboundary, ← neg_smul] at hstokes
  have hcancel : (2 * I : ℂ) ≠ 0 := mul_ne_zero (by norm_num) I_ne_zero
  rw [show -(2 * (Real.pi : ℂ) * I) = (2 * I) * (-Real.pi : ℂ) by ring, mul_smul] at hstokes
  exact (smul_right_injective _ hcancel) hstokes.symm

end TransitiveOperators
