module

public import TransitiveOperators.Analysis.Lavrentiev

/-!
# Plane integrals for the Cauchy transform

The polar form of Cauchy–Pompeiu gives an integral representation of the primitive of
a compactly supported Wirtinger derivative. The singularity of its inverse-distance
kernel has uniformly small mass on disks of small radius.
-/

@[expose] public section

noncomputable section

open Complex Set Metric MeasureTheory
open scoped ENNReal NNReal ComplexConjugate InnerProductSpace

namespace TransitiveOperators.Lavrentiev

private theorem norm_radial_add_sub (w : ℂ) (p : ℝ × ℝ) :
    ‖w + (p.1 : ℂ) * exp (p.2 * I) - w‖ = |p.1| := by
  rw [add_sub_cancel_left, norm_mul, norm_exp_ofReal_mul_I, mul_one, norm_real, Real.norm_eq_abs]

/-- Conversion of the polar Cauchy–Pompeiu identity to the plane. -/
theorem integral_dbar_mul_inv_sub {G : ℂ → ℂ} (hG : ContDiff ℝ 1 G)
    (hGc : HasCompactSupport G) (w : ℂ) :
    ∫ z : ℂ, dbar G z * (z - w)⁻¹ = -(Real.pi * G w) := by
  rw [← integral_target_polar (fun z => dbar G z * (z - w)⁻¹) w,
    ← integral_dbar_polar hG hGc w]
  apply setIntegral_congr_fun polarCoord.open_target.measurableSet
  intro p hp
  rw [polarCoord_target] at hp
  have hr : (p.1 : ℂ) ≠ 0 := ofReal_ne_zero.mpr hp.1.ne'
  simp only [add_sub_cancel_left, Complex.real_smul, mul_inv_rev, ← exp_neg]
  field_simp

/-- The mass of the inverse-distance singularity on a disk depends only on the radius. -/
theorem lintegral_ball_enorm_inv_sub (w : ℂ) {r : ℝ} (hr : 0 < r) :
    ∫⁻ z in ball w r, ‖(z - w)⁻¹‖ₑ = ENNReal.ofReal (2 * Real.pi * r) := by
  let f := (ball w r).indicator (fun z : ℂ => ‖(z - w)⁻¹‖ₑ)
  rw [← lintegral_indicator Metric.isOpen_ball.measurableSet]
  change ∫⁻ z, f z = _
  rw [← lintegral_add_left_eq_self f w, ← Complex.lintegral_comp_polarCoord_symm]
  let S := Ioo (0 : ℝ) r ×ˢ Ioo (-Real.pi) Real.pi
  have hS : MeasurableSet S := measurableSet_Ioo.prod measurableSet_Ioo
  have hST : S ⊆ polarCoord.target := fun p hp => by
    rw [polarCoord_target]
    exact ⟨hp.1.1, hp.2⟩
  calc
    _ = ∫⁻ p in polarCoord.target, S.indicator 1 p := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem polarCoord.open_target.measurableSet] with p hp
      have hp0 : 0 < p.1 := (show p ∈ Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi by
        rwa [← polarCoord_target]).1
      have hθ : p.2 ∈ Ioo (-Real.pi) Real.pi :=
        (show p ∈ Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi by rwa [← polarCoord_target]).2
      have hnorm := norm_radial_add_sub w p
      rw [abs_of_pos hp0] at hnorm
      rw [polarCoord_symm_eq]
      change ENNReal.ofReal p.1 * f _ = _
      by_cases h : p.1 < r
      · rw [indicator_of_mem (show p ∈ S from ⟨⟨hp0, h⟩, hθ⟩)]
        have hb : w + (p.1 : ℂ) * exp (p.2 * I) ∈ ball w r := by
          rw [mem_ball, dist_eq_norm, hnorm]
          exact h
        dsimp only [f]
        rw [indicator_of_mem hb, ← ofReal_norm, norm_inv, hnorm, ENNReal.ofReal_inv_of_pos hp0]
        exact ENNReal.mul_inv_cancel (by simp [hp0]) (by simp)
      · rw [indicator_of_notMem (show p ∉ S from fun he => h he.1.2)]
        have hb : w + (p.1 : ℂ) * exp (p.2 * I) ∉ ball w r := by
          rwa [mem_ball, dist_eq_norm, hnorm]
        simp [f, indicator_of_notMem hb]
    _ = volume S := by rw [lintegral_indicator_one hS, Measure.restrict_apply hS, inter_eq_left.mpr hST]
    _ = _ := by
      simp only [S, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo, sub_zero]
      rw [← ENNReal.ofReal_mul hr.le]
      congr 1
      ring

end TransitiveOperators.Lavrentiev

namespace TransitiveOperators

section IntegralKernel

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {μ : Measure X} {ν : Measure Y} [SFinite μ] [SFinite ν]

omit [SFinite ν] in
private theorem lintegral_mul_sq_le (k : Y → ℝ≥0∞) (f : Y → ℂ)
    (hk : Measurable k) (hf : Measurable f) :
    (∫⁻ y, k y * ‖f y‖ₑ ∂ν) ^ 2 ≤
      (∫⁻ y, k y ∂ν) * (∫⁻ y, k y * ‖f y‖ₑ ^ 2 ∂ν) := by
  have hs := ENNReal.lintegral_mul_norm_pow_le (μ := ν) hk.aemeasurable
    (hg := (hk.mul (hf.eNorm.pow_const 2)).aemeasurable) (p := 1 / 2) (q := 1 / 2)
    (by norm_num) (by norm_num) (by norm_num)
  have hhalf (u : ℝ≥0∞) : (u ^ (1 / 2 : ℝ)) ^ 2 = u := by
    rw [← ENNReal.rpow_two, ← ENNReal.rpow_mul]
    norm_num
  have hprod (u v : ℝ≥0∞) :
      u ^ (1 / 2 : ℝ) * (u * v ^ 2) ^ (1 / 2 : ℝ) = u * v := by
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
    rw [← mul_assoc, ← pow_two, hhalf, ← ENNReal.rpow_two, ← ENNReal.rpow_mul]
    norm_num
  simp only [Pi.mul_apply] at hs
  simp_rw [hprod] at hs
  simpa only [mul_pow, hhalf] using pow_le_pow_left' hs 2

/-- Schur's test for square-integrable functions, in terms of the energy integral. -/
theorem lintegral_sq_enorm_integral_kernel_le {K : X × Y → ℂ} (hK : Measurable K)
    {f : Y → ℂ} (hf : Measurable f) {M : ℝ≥0∞}
    (hrow : ∀ x : X, (∫⁻ y, ‖K (x, y)‖ₑ ∂ν) ≤ M)
    (hcol : ∀ y : Y, (∫⁻ x, ‖K (x, y)‖ₑ ∂μ) ≤ M) :
    (∫⁻ x, ‖∫ y, K (x, y) * f y ∂ν‖ₑ ^ 2 ∂μ) ≤ M ^ 2 * (∫⁻ y, ‖f y‖ₑ ^ 2 ∂ν) := by
  have hmeas : Measurable (fun p : X × Y => ‖K p‖ₑ * ‖f p.2‖ₑ ^ 2) :=
    hK.eNorm.mul ((hf.comp measurable_snd).eNorm.pow_const 2)
  calc
    _ ≤ ∫⁻ x, M * (∫⁻ y, ‖K (x, y)‖ₑ * ‖f y‖ₑ ^ 2 ∂ν) ∂μ := by
      apply lintegral_mono
      intro x
      have he := eNorm_integral_le_lintegral_eNorm (μ := ν) (fun y => K (x, y) * f y)
      simp_rw [eNorm_mul] at he
      refine (pow_le_pow_left' he 2).trans ((lintegral_mul_sq_le _ _
        (hK.eNorm.comp (measurable_const.prodMk measurable_id)) hf).trans ?_)
      simpa only [Function.comp_apply, id_eq] using
        (show (∫⁻ y, ‖K (x, y)‖ₑ ∂ν) * _ ≤ M * _ from by gcongr; exact hrow x)
    _ = M * (∫⁻ x, ∫⁻ y, ‖K (x, y)‖ₑ * ‖f y‖ₑ ^ 2 ∂ν ∂μ) :=
      lintegral_const_mul _ hmeas.lintegral_prod_right'
    _ = M * (∫⁻ y, (∫⁻ x, ‖K (x, y)‖ₑ ∂μ) * ‖f y‖ₑ ^ 2 ∂ν) := by
      rw [lintegral_lintegral_swap hmeas.aemeasurable]
      congr 1
      apply lintegral_congr
      intro y
      exact lintegral_mul_const _ (hK.eNorm.comp (measurable_id.prodMk measurable_const))
    _ ≤ M * (∫⁻ y, M * ‖f y‖ₑ ^ 2 ∂ν) := by
      gcongr with y
      exact hcol y
    _ = _ := by
      rw [lintegral_const_mul _ (hf.eNorm.pow_const 2), pow_two, mul_assoc]

end IntegralKernel

section L2Kernel

universe u

variable {X Y : Type u} [MeasurableSpace X] [MeasurableSpace Y]
  {μ : Measure X} {ν : Measure Y} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
  {K : X × Y → ℂ} (hK : Measurable K) {M : ℝ≥0}
  (hrow : ∀ x : X, (∫⁻ y, ‖K (x, y)‖ₑ ∂ν) ≤ M)
  (hcol : ∀ y : Y, (∫⁻ x, ‖K (x, y)‖ₑ ∂μ) ≤ M)

include hK hcol in
private theorem integrable_kernel_mul (f : Lp ℂ 2 ν) :
    Integrable (fun p : X × Y => K p * f p.2) (μ.prod ν) := by
  have hm := hK.mul ((Lp.stronglyMeasurable f).measurable.comp measurable_snd)
  refine ⟨hm.aestronglyMeasurable, hasFiniteIntegral_iff_eNorm.mpr ?_⟩
  simp_rw [eNorm_mul]
  have hm' : Measurable (fun p : X × Y => ‖K p‖ₑ * ‖f p.2‖ₑ) :=
    hK.eNorm.mul ((Lp.stronglyMeasurable f).measurable.eNorm.comp measurable_snd)
  rw [lintegral_prod_symm (fun p : X × Y => ‖K p‖ₑ * ‖f p.2‖ₑ) hm'.aemeasurable]
  have hi := ((Lp.memLp f).integrable (by norm_num)).hasFiniteIntegral
  refine lt_of_le_of_lt ?_ (ENNReal.mul_lt_top (ENNReal.coe_lt_top (r := M))
    (hasFiniteIntegral_iff_eNorm.mp hi))
  rw [← lintegral_const_mul _ (Lp.stronglyMeasurable f).measurable.eNorm]
  apply lintegral_mono
  intro y
  change (∫⁻ x, ‖K (x, y)‖ₑ * ‖f y‖ₑ ∂μ) ≤ (M : ℝ≥0∞) * ‖f y‖ₑ
  have hy : Measurable (fun x : X => ‖K (x, y)‖ₑ) :=
    hK.eNorm.comp (measurable_id.prodMk measurable_const)
  rw [lintegral_mul_const _ hy]
  gcongr
  exact hcol y

include hK hrow hcol in
private theorem eLpNorm_integral_kernel_le (f : Lp ℂ 2 ν) :
    eLpNorm (fun x => ∫ y, K (x, y) * f y ∂ν) 2 μ ≤ (M : ℝ≥0∞) * ‖f‖ₑ := by
  have he := lintegral_sq_enorm_integral_kernel_le hK (Lp.stronglyMeasurable f).measurable hrow hcol
  have hs' := (hK.mul ((Lp.stronglyMeasurable f).measurable.comp measurable_snd)).stronglyMeasurable
  have hs'' : StronglyMeasurable (fun x => ∫ y, K (x, y) * f y ∂ν) :=
    StronglyMeasurable.integral_prod_right (show StronglyMeasurable
      (Function.uncurry (fun x y => K (x, y) * f y)) from hs')
  have hnorm {β : Type u} [MeasurableSpace β] {ξ : Measure β} {g : β → ℂ}
      (hg : AEStronglyMeasurable g ξ) :
      eLpNorm g 2 ξ ^ (2 : ℕ) = ∫⁻ x, ‖g x‖ₑ ^ (2 : ℕ) ∂ξ := by
    simpa only [ENNReal.coe_ofNat, NNReal.coe_ofNat, ENNReal.rpow_two] using
      (eLpNorm_nnreal_pow_eq_lintegral (p := 2) (by norm_num) hg)
  apply (ENNReal.pow_le_pow_left_iff (n := 2) (by decide)).mp
  calc
    _ = ∫⁻ x, ‖∫ y, K (x, y) * f y ∂ν‖ₑ ^ (2 : ℕ) ∂μ :=
      hnorm hs''.aestronglyMeasurable
    _ ≤ _ := by
      rw [mul_pow, Lp.eNorm_def, hnorm (ξ := ν) (Lp.stronglyMeasurable f).aestronglyMeasurable]
      exact he

include hK hrow hcol in
private theorem memLp_integral_kernel (f : Lp ℂ 2 ν) :
    MemLp (fun x => ∫ y, K (x, y) * f y ∂ν) 2 μ := by
  have hs := (hK.mul ((Lp.stronglyMeasurable f).measurable.comp measurable_snd)).stronglyMeasurable
  have h : AEStronglyMeasurable (fun x => ∫ y, K (x, y) * f y ∂ν) μ :=
    (StronglyMeasurable.integral_prod_right (ν := ν) (show StronglyMeasurable
    (Function.uncurry (fun x y => K (x, y) * f y)) from hs)).aestronglyMeasurable
  refine (memLp_iff_eLpNorm_of_pos (by norm_num : (0 : ℝ≥0∞) < 2)).mpr ?_
  exact (eLpNorm_integral_kernel_le hK hrow hcol f).trans_lt
    (ENNReal.mul_lt_top ENNReal.coe_lt_top eNorm_lt_top)

/-- The bounded operator on (L²) associated to a measurable kernel satisfying Schur's test. -/
@[no_expose] def l2IntegralKernel : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 μ :=
  let F := fun f : Lp ℂ 2 ν => (memLp_integral_kernel hK hrow hcol f).toLp
    (fun x => ∫ y, K (x, y) * f y ∂ν)
  let hF := fun f => (memLp_integral_kernel hK hrow hcol f).coeFn_toLp
  let L : Lp ℂ 2 ν →ₗ[ℂ] Lp ℂ 2 μ :=
    { toFun := F
      map_add' := fun f g => by
        apply Lp.ext
        filter_upwards [hF (f + g), hF f, hF g, Lp.coeFn_add (F f) (F g),
          (integrable_kernel_mul hK hcol f).prod_right_ae,
          (integrable_kernel_mul hK hcol g).prod_right_ae] with x hx hf hg hsum hif hig
        change (F f + F g) x = F f x + F g x at hsum
        change F f x = _ at hf
        change F g x = _ at hg
        rw [hx, hsum, hf, hg, ← integral_add hif hig]
        apply integral_congr_ae
        filter_upwards [Lp.coeFn_add f g] with y hy
        change (f + g) y = f y + g y at hy
        rw [hy, mul_add]
      map_smul' := fun c f => by
        apply Lp.ext
        filter_upwards [hF (c • f), hF f, Lp.coeFn_smul c (F f)] with x hx hf hsmul
        change (c • F f) x = c • F f x at hsmul
        change F f x = _ at hf
        rw [RingHom.id_apply, hx, hsmul, hf, ← integral_smul]
        apply integral_congr_ae
        filter_upwards [Lp.coeFn_smul c f] with y hy
        change (c • f) y = c • f y at hy
        rw [hy, smul_eq_mul, smul_eq_mul, mul_left_comm] }
  L.mkContinuous M fun f => by
    change ‖F f‖ ≤ _
    dsimp only [F]
    rw [Lp.norm_toLp]
    have h := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top eNorm_ne_top)
      (eLpNorm_integral_kernel_le hK hrow hcol f)
    simpa only [ENNReal.toReal_mul, ENNReal.coe_toReal, toReal_eNorm] using h

theorem coeFn_l2IntegralKernel (f : Lp ℂ 2 ν) :
    ⇑(l2IntegralKernel hK hrow hcol f) =ᵐ[μ] fun x => ∫ y, K (x, y) * f y ∂ν :=
  (memLp_integral_kernel hK hrow hcol f).coeFn_toLp

theorem norm_l2IntegralKernel_le : ‖l2IntegralKernel hK hrow hcol‖ ≤ (M : ℝ) := by
  refine ContinuousLinearMap.opNorm_le_bound _ M.coe_nonneg fun f => ?_
  rw [Lp.norm_def, eLpNorm_congr_ae (coeFn_l2IntegralKernel hK hrow hcol f)]
  have h := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top eNorm_ne_top)
    (eLpNorm_integral_kernel_le hK hrow hcol f)
  simpa only [ENNReal.toReal_mul, ENNReal.coe_toReal, toReal_eNorm] using h

/-- Kernel subtraction commutes with the associated bounded operators. -/
theorem l2IntegralKernel_sub {L : X × Y → ℂ} (hL : Measurable L) {N D : ℝ≥0}
    (hrL : ∀ x : X, (∫⁻ y, ‖L (x, y)‖ₑ ∂ν) ≤ N)
    (hcL : ∀ y : Y, (∫⁻ x, ‖L (x, y)‖ₑ ∂μ) ≤ N)
    (hrD : ∀ x : X, (∫⁻ y, ‖(K - L) (x, y)‖ₑ ∂ν) ≤ D)
    (hcD : ∀ y : Y, (∫⁻ x, ‖(K - L) (x, y)‖ₑ ∂μ) ≤ D) :
    l2IntegralKernel hK hrow hcol - l2IntegralKernel hL hrL hcL =
      l2IntegralKernel (hK.sub hL) hrD hcD := by
  apply ContinuousLinearMap.ext
  intro f
  rw [sub_apply]
  apply Lp.ext
  filter_upwards [Lp.coeFn_sub (l2IntegralKernel hK hrow hcol f) (l2IntegralKernel hL hrL hcL f),
    coeFn_l2IntegralKernel hK hrow hcol f, coeFn_l2IntegralKernel hL hrL hcL f,
    coeFn_l2IntegralKernel (hK.sub hL) hrD hcD f, (integrable_kernel_mul hK hcol f).prod_right_ae,
    (integrable_kernel_mul hL hcL f).prod_right_ae] with x hsub hk hl hd hki hli
  change _ = (l2IntegralKernel hK hrow hcol f) x - (l2IntegralKernel hL hrL hcL f) x at hsub
  rw [hsub, hk, hl, hd, ← integral_sub hki hli]
  simp only [Pi.sub_apply, sub_mul]

end L2Kernel

section L2Rows

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]

private theorem norm_Lp_le_of_ae_norm_le (u : Lp ℂ 2 μ) {b : ℝ}
    (hb : 0 ≤ b) (hu : ∀ᵐ x ∂μ, ‖u x‖ ≤ b) :
    ‖u‖ ≤ ((μ univ) ^ (2 : ℝ)⁻¹).toReal * b := by
  have h := eLpNorm_le_of_ae_bound (p := 2) (Lp.aestronglyMeasurable u) hu
  have htop : (μ univ ^ (2 : ℝ≥0∞).toReal⁻¹ * ENNReal.ofReal b) ≠ ⊤ := by finiteness
  simpa [Lp.norm_def, ENNReal.toReal_mul, ENNReal.toReal_ofReal hb] using
    ENNReal.toReal_mono htop h

/-- A kernel operator is compact if its evaluation rows lie almost everywhere in a compact
subset of the source Hilbert space. Finite-dimensional row projections give finite-rank
approximants. -/
theorem isCompactOperator_of_ae_compact_l2_rows
    {Y : Type*} [MeasurableSpace Y] {ν : Measure Y}
    (T : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 μ) (r : X → Lp ℂ 2 ν)
    {A : Set (Lp ℂ 2 ν)} (hA : IsCompact A) (hr : ∀ᵐ x ∂μ, r x ∈ A)
    (hT : ∀ f : Lp ℂ 2 ν, ⇑(T f) =ᵐ[μ] fun x => ⟪r x, f⟫_ℂ) :
    IsCompactOperator T := by
  apply isClosed_setOfPred_isCompactOperator.closure_subset
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  let C := ((μ univ) ^ (2 : ℝ)⁻¹).toReal
  let δ := ε / (C + 1)
  have hC : 0 ≤ C := ENNReal.toReal_nonneg
  have hδ : 0 < δ := div_pos hε (by positivity)
  obtain ⟨F, -, hF, hcov⟩ := hA.finite_cover_balls hδ
  let E := Submodule.span ℂ F
  let : FiniteDimensional ℂ E := FiniteDimensional.span_of_finite ℂ hF
  let P := E.starProjection
  let U := T.comp P
  have hU : IsCompactOperator U := by
    change IsCompactOperator ((T.comp E.subtypeL).comp E.orthogonalProjectionOnto)
    exact (isCompactOperator_of_locallyCompactSpace_rng (T.comp E.subtypeL)).comp_clm
      E.orthogonalProjectionOnto
  refine ⟨U, hU, ?_⟩
  rw [dist_eq_norm]
  refine (ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hC hδ.le) fun f => ?_).trans_lt ?_
  · rw [sub_apply]
    have h := norm_Lp_le_of_ae_norm_le (T f - U f)
      (mul_nonneg hδ.le (norm_nonneg f)) ?_
    · exact h.trans_eq (mul_assoc C δ ‖f‖).symm
    filter_upwards [hr, hT f, hT (P f), Lp.coeFn_sub (T f) (U f)] with x hx hxf hxpf hdiff
    obtain ⟨y, hy, hnear⟩ := mem_iUnion₂.mp (hcov hx)
    have hdist : ‖r x - P (r x)‖ ≤ δ := by
      rw [← dist_eq_norm, E.dist_starProjection_eq_infDist]
      exact (Metric.infDist_le_dist_of_mem (Submodule.subset_span hy)).trans (mem_ball.mp hnear).le
    change (T f - U f) x = (T f) x - (U f) x at hdiff
    change (U f) x = _ at hxpf
    rw [hdiff, hxf, hxpf, ← E.inner_starProjection_left_eq_right, ← inner_sub_left]
    exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hdist (norm_nonneg f))
  · dsimp [δ]
    rw [← mul_div_assoc, div_lt_iff₀ (by positivity : 0 < C + 1)]
    nlinarith

end L2Rows

section ContinuousKernel

variable {μ : Measure ℂ} [IsFiniteMeasure μ] {S : Set ℂ} (hS : IsCompact S)
  (hμ : ∀ᵐ z ∂μ, z ∈ S) {K : ℂ × ℂ → ℂ} (hK : Continuous K) {M : ℝ≥0}
  (hrow : ∀ x : ℂ, (∫⁻ y, ‖K (x, y)‖ₑ ∂μ) ≤ M)
  (hcol : ∀ y : ℂ, (∫⁻ x, ‖K (x, y)‖ₑ ∂μ) ≤ M)

include hS hμ in
/-- Continuous kernels are compact on the square-integrable functions of a finite measure
supported on a compact set. -/
theorem isCompactOperator_l2IntegralKernel_of_continuous :
    IsCompactOperator (l2IntegralKernel hK.measurable hrow hcol) := by
  classical
  obtain ⟨R, hR⟩ := ((hS.prod hS).image hK.norm).bddAbove
  have hmem (x : S) : MemLp (fun y => conj (K (x, y))) 2 μ := by
    apply MemLp.of_bound ((Complex.continuous_conj.comp
      (hK.comp (continuous_const.prodMk continuous_id))).aestronglyMeasurable) R
    filter_upwards [hμ] with y hy
    change ‖conj (K (x, y))‖ ≤ R
    rw [Complex.norm_conj]
    exact hR ⟨(x, y), ⟨x.2, hy⟩, rfl⟩
  let r (x : S) := (hmem x).toLp (fun y => conj (K (x, y)))
  have hr : Continuous r := by
    let C := ((μ univ) ^ (2 : ℝ)⁻¹).toReal
    have hC : 0 ≤ C := ENNReal.toReal_nonneg
    have huc := Metric.uniformContinuousOn_iff.mp
      ((hS.prod hS).uniformContinuousOn_of_continuous hK.continuousOn)
    refine Metric.continuous_iff.mpr fun x ε hε => ?_
    let d := ε / (C + 1)
    have hd : 0 < d := div_pos hε (by positivity)
    obtain ⟨t, ht, hKt⟩ := huc d hd
    refine ⟨t, ht, fun x' hx' => ?_⟩
    rw [dist_eq_norm]
    have hnorm : ‖r x' - r x‖ ≤ C * d := by
      apply norm_Lp_le_of_ae_norm_le _ hd.le
      filter_upwards [hμ, (hmem x').coeFn_toLp, (hmem x).coeFn_toLp,
        Lp.coeFn_sub (r x') (r x)] with y hy hy' hxy hsub
      change (r x' - r x) y = r x' y - r x y at hsub
      rw [hsub, hy', hxy, ← map_sub, Complex.norm_conj, ← dist_eq_norm]
      apply (hKt ((x' : ℂ), y) ⟨x'.2, hy⟩ ((x : ℂ), y) ⟨x.2, hy⟩ _).le
      simpa [Prod.dist_eq, Subtype.dist_eq] using hx'
    refine hnorm.trans_lt ?_
    dsimp [d]
    rw [← mul_div_assoc, div_lt_iff₀ (by positivity : 0 < C + 1)]
    nlinarith
  let r' (x : ℂ) := if hx : x ∈ S then r ⟨x, hx⟩ else 0
  let : CompactSpace S := isCompact_iff_compactSpace.mp hS
  apply isCompactOperator_of_ae_compact_l2_rows _ r'
    (isCompact_range hr)
  · filter_upwards [hμ] with x hx
    exact ⟨⟨x, hx⟩, by simp [r', hx]⟩
  · intro f
    filter_upwards [hμ, coeFn_l2IntegralKernel hK.measurable hrow hcol f] with x hx hh
    rw [hh, show r' x = r ⟨x, hx⟩ by simp [r', hx], L2.inner_def]
    apply integral_congr_ae
    filter_upwards [(hmem ⟨x, hx⟩).coeFn_toLp] with y hy
    change r ⟨x, hx⟩ y = _ at hy
    rw [RCLike.inner_apply, hy, starRingEnd_self_apply, mul_comm]

end ContinuousKernel

section PlaneKernel

open Lavrentiev

private theorem norm_regInv_le_norm_inv (δ : ℝ) (z : ℂ) :
    ‖regInv δ z‖ ≤ ‖z⁻¹‖ := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp [regInv]
  have hn := norm_pos_iff.mpr hz
  have hmax : 0 < max (‖z‖ ^ 2) (δ ^ 2) := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  rw [regInv, norm_div, norm_conj, norm_real, Real.norm_eq_abs, abs_of_pos hmax, norm_inv]
  apply (div_le_iff₀ hmax).mpr
  calc
    _ = ‖z‖⁻¹ * ‖z‖ ^ 2 := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)

private theorem lintegral_inv_sub_le {μ : Measure ℂ} [IsFiniteMeasure μ]
    (hμ : μ ≤ volume) (w : ℂ) :
    ∫⁻ z, ‖(z - w)⁻¹‖ₑ ∂μ ≤ ENNReal.ofReal (2 * Real.pi) + μ univ := by
  let k := fun z : ℂ => ‖(z - w)⁻¹‖ₑ
  let b := ball w 1
  have hm : Measurable (b.indicator k) :=
    (measurable_id.sub_const w).inv.eNorm.indicator Metric.isOpen_ball.measurableSet
  calc
    _ ≤ ∫⁻ z, b.indicator k z + 1 ∂μ := by
      apply lintegral_mono
      intro z
      change k z ≤ b.indicator k z + 1
      by_cases hz : z ∈ b
      · simp [indicator_of_mem hz]
      · rw [indicator_of_notMem hz, zero_add]
        change z ∉ ball w 1 at hz
        rw [mem_ball, dist_eq_norm, not_lt] at hz
        rw [show k z = ‖(z - w)⁻¹‖ₑ from rfl, ← ofReal_norm, norm_inv]
        exact ENNReal.ofReal_le_one.mpr (inv_le_one_of_one_le₀ hz)
    _ = (∫⁻ z, b.indicator k z ∂μ) + μ univ := by
      rw [lintegral_add_left hm, lintegral_one]
    _ ≤ _ := by
      gcongr
      calc
        _ ≤ ∫⁻ z, b.indicator k z ∂volume := lintegral_mono' hμ le_rfl
        _ = _ := by
          rw [lintegral_indicator Metric.isOpen_ball.measurableSet]
          change (∫⁻ z in ball w 1, ‖(z - w)⁻¹‖ₑ) = _
          rw [lintegral_ball_enorm_inv_sub w (by norm_num), mul_one]

private theorem lintegral_regInv_sub_le {μ : Measure ℂ} (hμ : μ ≤ volume)
    (w : ℂ) {δ : ℝ} (hδ : 0 < δ) :
    ∫⁻ z, ‖(z - w)⁻¹ - regInv δ (z - w)‖ₑ ∂μ ≤ ENNReal.ofReal (4 * Real.pi * δ) := by
  let B := ball w δ
  let k (z : ℂ) := ‖(z - w)⁻¹‖ₑ
  calc
    _ ≤ ∫⁻ z, 2 * B.indicator k z ∂μ := by
      apply lintegral_mono
      intro z
      change ‖(z - w)⁻¹ - regInv δ (z - w)‖ₑ ≤ 2 * B.indicator k z
      by_cases hz : z ∈ B
      · rw [indicator_of_mem hz, two_mul]
        refine eNorm_sub_le.trans ?_
        gcongr
        simp only [k, ← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal (norm_regInv_le_norm_inv _ _)
      · have hd : δ ≤ ‖z - w‖ := by simpa [B, mem_ball, dist_eq_norm] using hz
        simp [indicator_of_notMem hz, regInv_eq_inv hδ.le hd]
    _ ≤ ∫⁻ z, 2 * B.indicator k z ∂volume := lintegral_mono' hμ le_rfl
    _ = _ := by
      have hB : Measurable (B.indicator k) :=
        (measurable_id.sub_const w).inv.eNorm.indicator Metric.isOpen_ball.measurableSet
      rw [lintegral_const_mul _ hB, lintegral_indicator Metric.isOpen_ball.measurableSet]
      change 2 * (∫⁻ z in ball w δ, ‖(z - w)⁻¹‖ₑ) = _
      rw [lintegral_ball_enorm_inv_sub w hδ]
      rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
        ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
      congr 1
      ring

/-- The conjugate Cauchy transform is compact on square-integrable functions of planar
measure restricted to a bounded measurable set. -/
theorem exists_compact_conjCauchyTransform {Ω : Set ℂ} (hΩ : MeasurableSet Ω)
    (hb : Bornology.IsBounded Ω) :
    let μ := (volume : Measure ℂ).restrict Ω
    ∃ T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ, IsCompactOperator T ∧
      ∀ f : Lp ℂ 2 μ, ⇑(T f) =ᵐ[μ] fun x => ∫ y, conj ((y - x)⁻¹) * f y ∂μ := by
  let μ := (volume : Measure ℂ).restrict Ω
  obtain ⟨R, hR⟩ := hb.subset_closedBall 0
  let S := closedBall (0 : ℂ) R
  have hS : IsCompact S := isCompact_closedBall _ _
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr
    ((measure_mono hR).trans_lt hS.measure_lt_top).ne
  have ha : ∀ᵐ z ∂μ, z ∈ S := (ae_restrict_mem hΩ).mono hR
  have hμ : μ ≤ volume := Measure.restrict_le_self
  let K (p : ℂ × ℂ) := conj ((p.2 - p.1)⁻¹)
  have hK : Measurable K := Complex.continuous_conj.measurable.comp
    (measurable_snd.sub measurable_fst).inv
  let M := (ENNReal.ofReal (2 * Real.pi) + μ univ).toNNReal
  have hM : (M : ℝ≥0∞) = ENNReal.ofReal (2 * Real.pi) + μ univ :=
    ENNReal.coe_toNNReal (by finiteness)
  have hrow (x : ℂ) : ∫⁻ y, ‖K (x, y)‖ₑ ∂μ ≤ M := by
    simp only [K, RCLike.eNorm_conj, hM]
    exact lintegral_inv_sub_le hμ x
  have hcol (y : ℂ) : ∫⁻ x, ‖K (x, y)‖ₑ ∂μ ≤ M := by
    simp only [K, RCLike.eNorm_conj, hM]
    simpa only [← neg_sub y, inv_neg, eNorm_neg] using lintegral_inv_sub_le hμ y
  let T := l2IntegralKernel hK hrow hcol
  refine ⟨T, ?_, coeFn_l2IntegralKernel hK hrow hcol⟩
  apply isClosed_setOfPred_isCompactOperator.closure_subset
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  let δ := ε / (8 * Real.pi)
  have hδ : 0 < δ := div_pos hε (by positivity)
  let L (p : ℂ × ℂ) := conj (regInv δ (p.2 - p.1))
  have hL : Continuous L := Complex.continuous_conj.comp
    ((continuous_regInv hδ).comp (continuous_snd.sub continuous_fst))
  have hdom (p : ℂ × ℂ) : ‖L p‖ₑ ≤ ‖K p‖ₑ := by
    simp only [L, K, ← ofReal_norm, norm_conj]
    exact ENNReal.ofReal_le_ofReal (norm_regInv_le_norm_inv _ _)
  have hrL (x : ℂ) : ∫⁻ y, ‖L (x, y)‖ₑ ∂μ ≤ M :=
    (lintegral_mono fun y => hdom (x, y)).trans (hrow x)
  have hcL (y : ℂ) : ∫⁻ x, ‖L (x, y)‖ₑ ∂μ ≤ M :=
    (lintegral_mono fun x => hdom (x, y)).trans (hcol y)
  let U := l2IntegralKernel hL.measurable hrL hcL
  have hU : IsCompactOperator U :=
    isCompactOperator_l2IntegralKernel_of_continuous hS ha hL hrL hcL
  refine ⟨U, hU, ?_⟩
  let D := Real.toNNReal (4 * Real.pi * δ)
  have hD : (D : ℝ≥0∞) = ENNReal.ofReal (4 * Real.pi * δ) := rfl
  have hrD (x : ℂ) : ∫⁻ y, ‖(K - L) (x, y)‖ₑ ∂μ ≤ D := by
    simpa only [K, L, Pi.sub_apply, ← map_sub, RCLike.eNorm_conj, hD]
      using lintegral_regInv_sub_le hμ x hδ
  have hcD (y : ℂ) : ∫⁻ x, ‖(K - L) (x, y)‖ₑ ∂μ ≤ D := by
    have hneg (z : ℂ) : regInv δ (-z) = -regInv δ z := by
      simp [regInv, neg_div]
    simp only [K, L, Pi.sub_apply, ← map_sub, RCLike.eNorm_conj, hD]
    refine le_trans ?_ (lintegral_regInv_sub_le hμ y hδ)
    apply le_of_eq (lintegral_congr fun x => ?_)
    rw [show y - x = -(x - y) by abel, inv_neg, hneg]
    rw [show -((x - y)⁻¹) - -regInv δ (x - y) =
      -((x - y)⁻¹ - regInv δ (x - y)) by abel, eNorm_neg]
  rw [dist_eq_norm, l2IntegralKernel_sub hK hrow hcol hL.measurable hrL hcL hrD hcD]
  refine (norm_l2IntegralKernel_le (hK.sub hL.measurable) hrD hcD).trans_lt ?_
  rw [Real.coe_toNNReal _ (by positivity : 0 ≤ 4 * Real.pi * δ)]
  dsimp [δ]
  have hp : (8 * Real.pi) ≠ 0 := by positivity
  calc
    _ = ε / 2 := by field_simp; norm_num
    _ < ε := by linarith

/-- On compactly supported tests, the conjugate Cauchy transform inverts the conjugate
Wirtinger derivative up to the factor `-π`. -/
theorem exists_compact_inverse_complexPartial {Ω : Set ℂ} (hΩ : MeasurableSet Ω)
    (hb : Bornology.IsBounded Ω) :
    let μ := (volume : Measure ℂ).restrict Ω
    ∃ T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ, IsCompactOperator T ∧
      ∀ (G : ℂ → ℂ), ContDiff ℝ 1 G → HasCompactSupport G → tsupport G ⊆ Ω →
        ∀ f : Lp ℂ 2 μ, (⇑f =ᵐ[μ] fun z => conj (dbar (fun w => conj (G w)) z)) →
          ⇑(T f) =ᵐ[μ] fun z => -((Real.pi : ℂ) * G z) := by
  obtain ⟨T, hTc, hT⟩ := exists_compact_conjCauchyTransform hΩ hb
  refine ⟨T, hTc, ?_⟩
  intro G hG hGc hGΩ f hf
  let V := fun w => conj (G w)
  have hV : ContDiff ℝ 1 V := Complex.conjCLE.contDiff.comp hG
  have hVc : HasCompactSupport V := hGc.comp_left (map_zero (starRingEnd ℂ))
  have hVs : tsupport V ⊆ Ω := (tsupport_comp_subset (map_zero (starRingEnd ℂ)) G).trans hGΩ
  have hds : tsupport (dbar V) ⊆ Ω := by
    refine (closure_minimal ?_ isClosed_closure).trans hVs
    intro x hx
    by_contra h
    have hD := image_eq_zero_of_notMem_tsupport
      (fun hx' => h (tsupport_fderiv_subset ℝ hx') : x ∉ tsupport (fderiv ℝ V))
    exact hx (by simp [dbar, hD])
  filter_upwards [hT f] with z hz
  rw [hz]
  calc
    _ = ∫ y in Ω, conj (dbar V y * (y - z)⁻¹) := by
      apply integral_congr_ae
      filter_upwards [hf] with y hy
      rw [hy, map_mul, mul_comm]
    _ = conj (∫ y, dbar V y * (y - z)⁻¹) := by
      rw [integral_conj]
      congr 1
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro y hy
      rw [image_eq_zero_of_notMem_tsupport (fun h => hy (hds h)), zero_mul]
    _ = _ := by
      rw [integral_dbar_mul_inv_sub hV hVc]
      simp [V]

end PlaneKernel

end TransitiveOperators
