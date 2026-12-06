module

public import TransitiveOperators.Analysis.Lavrentiev

/-!
# Polynomial Runge approximation on compact sets with connected complement

A compactly supported smooth extension of a holomorphic function has Cauchy–Pompeiu
density supported away from the given compact set. Pushing each of the resulting
Cauchy kernels to infinity yields polynomial approximation.
-/

@[expose] public section

noncomputable section

open Complex Set Metric MeasureTheory Filter Topology

namespace TransitiveOperators.Lavrentiev

variable {K U : Set ℂ}

theorem goodPole_of_compl_connected [CompactSpace K] (hc : IsConnected Kᶜ) :
    ∀ ζ ∉ K, GoodPole K ζ := by
  have hk : IsCompact K := isCompact_iff_compactSpace.mpr inferInstance
  rcases K.eq_empty_or_nonempty with h0 | hne
  · exact fun ζ _ => ⟨0, Subalgebra.zero_mem _, fun w =>
      (Set.eq_empty_iff_forall_notMem.1 h0 w w.2).elim⟩
  let G := {ζ | ζ ∉ K ∧ GoodPole K ζ}
  let B := {ζ | ζ ∉ K ∧ ¬ GoodPole K ζ}
  have hball {ζ : ℂ} (hζ : ζ ∉ K) : ball ζ (infDist ζ K / 2) ⊆ Kᶜ := by
    intro w hw
    rw [mem_ball] at hw
    exact fun hwK => by linarith [infDist_le_dist_of_mem (x := ζ) hwK, dist_comm w ζ,
      (hk.isClosed.notMem_iff_infDist_pos hne).mp hζ]
  have hG : IsOpen G := by
    rw [isOpen_iff_mem_nhds]
    rintro ζ ⟨hζK, hζ⟩
    have hd := (hk.isClosed.notMem_iff_infDist_pos hne).mp hζK
    refine mem_of_superset (ball_mem_nhds ζ (half_pos hd)) fun w hw =>
      ⟨hball hζK hw, hζ.of_lt_infDist ?_⟩
    rw [mem_ball, dist_eq_norm] at hw
    linarith
  have hB : IsOpen B := by
    rw [isOpen_iff_mem_nhds]
    rintro ζ ⟨hζK, hζ⟩
    have hd := (hk.isClosed.notMem_iff_infDist_pos hne).mp hζK
    refine mem_of_superset (ball_mem_nhds ζ (half_pos hd)) fun w hw =>
      ⟨hball hζK hw, fun hg => hζ (hg.of_lt_infDist ?_)⟩
    rw [mem_ball] at hw
    rw [← dist_eq_norm, dist_comm ζ w]
    linarith [infDist_le_infDist_add_dist (x := ζ) (y := w) (s := K), dist_comm ζ w]
  have hGB : Disjoint G B := Set.disjoint_left.mpr fun _ hx hy => hy.2 hx.2
  have hcover : Kᶜ ⊆ G ∪ B := fun ζ hζ => by
    by_cases hgood : GoodPole K ζ
    · exact Or.inl ⟨hζ, hgood⟩
    · exact Or.inr ⟨hζ, hgood⟩
  rcases hc.isPreconnected.subset_or_subset hG hB hGB hcover with h | h
  · exact fun ζ hζ => (h hζ).2
  · obtain ⟨r, hr⟩ := hk.isBounded.subset_closedBall (0 : ℂ)
    let ζ : ℂ := ((|r| + 1 : ℝ) : ℂ)
    have hn : ‖ζ‖ = |r| + 1 := by
      change ‖((|r| + 1 : ℝ) : ℂ)‖ = |r| + 1
      rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have hnorm : ∀ w ∈ K, ‖w‖ ≤ |r| := fun w hw => by
      have hwr := hr hw
      rw [mem_closedBall, dist_zero_right] at hwr
      exact hwr.trans (le_abs_self _)
    have hfar : |r| < ‖ζ‖ := by rw [hn]; linarith
    exact ((h (show ζ ∉ K from fun hz => hfar.not_ge (hnorm ζ hz))).2
      (goodPole_of_norm_lt (abs_nonneg _) hnorm hfar)).elim

private theorem dbar_eq_zero_of_differentiableAt {f : ℂ → ℂ} {z : ℂ}
    (hf : DifferentiableAt ℂ f z) : dbar f z = 0 := by
  let L := fderiv ℂ f z
  have hi : L I = I * L 1 := by
    calc L I = L (I • (1 : ℂ)) := by simp
         _ = I * L 1 := map_smul L I 1
  simp only [dbar, hf.fderiv_restrictScalars ℝ]
  change (L 1 + I * L I) / 2 = 0
  rw [hi, ← mul_assoc, I_mul_I, neg_one_mul, add_neg_cancel, zero_div]

private theorem exists_contDiff_eq_near_of_analyticOnNhd {f : ℂ → ℂ}
    (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) (hf : AnalyticOnNhd ℂ f U) :
    ∃ G : ℂ → ℂ, ∃ η > 0, ContDiff ℝ 1 G ∧ HasCompactSupport G ∧
      EqOn G f K ∧ ∀ ζ ∈ thickening η K, dbar G ζ = 0 := by
  obtain ⟨L, hL, hKL, hLU⟩ := exists_compact_between hK hU hKU
  obtain ⟨F, hF, hKF, hFL⟩ := exists_compact_between hK isOpen_interior hKL
  obtain ⟨χ, hχ, _, hχsupp, hχone⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n := 1) isOpen_interior hF.isClosed hFL
  let G := fun z => (χ z : ℂ) * f z
  have hGzero : ∀ z ∉ L, G z = 0 := fun z hz => by
    have hχ0 : χ z = 0 := Function.notMem_support.mp fun hs => hz (interior_subset (hχsupp ▸ hs))
    simp [G, hχ0]
  have hGsmooth : ContDiff ℝ 1 G := by
    rw [contDiff_iff_contDiffAt]
    intro z
    by_cases hz : z ∈ U
    · exact ((ofRealCLM.contDiff.comp hχ).contDiffAt).mul
        ((hf z hz).contDiffAt.restrict_scalars ℝ)
    · have hzL : z ∉ L := fun hzL => hz (hLU hzL)
      apply (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
      filter_upwards [hL.isClosed.isOpen_compl.mem_nhds hzL] with w hw
      exact hGzero w hw
  have hGc : HasCompactSupport G := HasCompactSupport.intro hL hGzero
  obtain ⟨η, hη, hηF⟩ := hK.exists_thickening_subset_open isOpen_interior hKF
  have hGF : EqOn G f F := fun z hz => by simp [G, (hχone _).mp hz]
  refine ⟨G, η, hη, hGsmooth, hGc, fun z hz => hGF (interior_subset (hKF hz)), ?_⟩
  intro z hz
  have hzi : z ∈ interior F := hηF hz
  have hzU : z ∈ U := hLU (interior_subset (hFL (interior_subset hzi)))
  have he : G =ᶠ[𝓝 z] f :=
    Filter.mem_of_superset (isOpen_interior.mem_nhds hzi) fun w hw => hGF (interior_subset hw)
  rw [dbar, he.fderiv_eq]
  exact dbar_eq_zero_of_differentiableAt (hf z hzU).differentiableAt

/-- The restriction of a function holomorphic on a neighborhood of a compact set with connected
complement lies in the uniform closure of the polynomials. -/
theorem mem_polyClosure_of_analyticOnNhd [CompactSpace K]
    (hc : IsConnected Kᶜ) (hU : IsOpen U) (hKU : K ⊆ U) {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f U) :
    (⟨fun w : K => f w, (hf.continuousOn.mono hKU).domRestrict⟩ : C(K, ℂ)) ∈ polyClosure K := by
  have hk : IsCompact K := isCompact_iff_compactSpace.mpr inferInstance
  rcases K.eq_empty_or_nonempty with h0 | hne
  · convert Subalgebra.zero_mem (polyClosure K)
    ext w
    exact (Set.eq_empty_iff_forall_notMem.1 h0 w w.2).elim
  obtain ⟨G, η, hη, hG, hGc, hGK, hGb⟩ := exists_contDiff_eq_near_of_analyticOnNhd hk hU hKU hf
  let Ψ₀ : C(ℂ × K, ℂ) := ⟨fun p => dbar G p.1 * regInv η (p.1 - p.2),
    ((continuous_dbar hG).comp continuous_fst).mul
      ((continuous_regInv hη).comp (continuous_fst.sub (continuous_subtypeVal.comp continuous_snd)))⟩
  have hΨ (ζ : ℂ) (w : K) : Ψ₀.curry ζ w = dbar G ζ * (ζ - w)⁻¹ := by
    change dbar G ζ * regInv η (ζ - w) = _
    by_cases hz : ζ ∈ thickening η K
    · simp [hGb ζ hz]
    · have h₁ : η ≤ infDist ζ K :=
        le_of_not_gt fun h => hz ((mem_thickening_iff_infDist_lt hne).mpr h)
      have h₂ : infDist ζ K ≤ ‖ζ - w‖ := by
        rw [← dist_eq_norm]
        exact infDist_le_dist_of_mem w.2
      rw [regInv_eq_inv hη.le (h₁.trans h₂)]
  have hΨP (ζ : ℂ) : Ψ₀.curry ζ ∈ polyClosure K := by
    by_cases hζ : ζ ∈ K
    · have hz := hGb ζ (self_subset_thickening hη K hζ)
      have h0 : Ψ₀.curry ζ = 0 := by ext w; simp [hΨ, hz]
      rw [h0]
      exact Subalgebra.zero_mem _
    · obtain ⟨F, hF, hFw⟩ := goodPole_of_compl_connected hc ζ hζ
      have he : Ψ₀.curry ζ = dbar G ζ • F := by
        ext w
        rw [hΨ, _root_.smul_apply, hFw, smul_eq_mul]
      rw [he]
      exact Subalgebra.smul_mem _ hF _
  have hΨc : HasCompactSupport (Ψ₀.curry : ℂ → C(K, ℂ)) := by
    refine (hasCompactSupport_dbar hGc).mono fun ζ hζ => ?_
    rw [Function.mem_support] at hζ ⊢
    intro hz
    apply hζ
    ext w
    simp [hΨ, hz]
  have hΨi : Integrable (Ψ₀.curry : ℂ → C(K, ℂ)) :=
    Ψ₀.curry.continuous.integrable_of_hasCompactSupport hΨc
  have hπ : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have he : (⟨fun w : K => f w, (hf.continuousOn.mono hKU).domRestrict⟩ : C(K, ℂ)) =
      -((Real.pi : ℂ)⁻¹) • ∫ ζ, Ψ₀.curry ζ := by
    ext w
    rw [_root_.smul_apply, ContinuousMap.integral_apply hΨi,
      ← integral_target_polar (fun ζ => Ψ₀.curry ζ w) (w : ℂ)]
    have hpolar : ∫ p in polarCoord.target,
        p.1 • Ψ₀.curry ((w : ℂ) + p.1 * exp (p.2 * I)) w =
        ∫ p in polarCoord.target,
          dbar G ((w : ℂ) + p.1 * exp (p.2 * I)) * exp (-(p.2 * I)) := by
      apply setIntegral_congr_fun polarCoord.open_target.measurableSet
      intro p hp
      rw [polarCoord_target] at hp
      have hp1 : (p.1 : ℂ) ≠ 0 := ofReal_ne_zero.2 (ne_of_gt hp.1)
      simp only [hΨ, add_sub_cancel_left, exp_neg, Complex.real_smul]
      field_simp
    rw [hpolar, integral_dbar_polar hG hGc]
    change f w = -((Real.pi : ℂ)⁻¹) * -((Real.pi : ℂ) * G w)
    rw [hGK w.2]
    field_simp
  rw [he]
  exact Subalgebra.smul_mem _ (integral_mem_polyClosure hΨP) _

/-- Polynomial Runge approximation with a uniform error bound on the compact set. -/
theorem exists_polynomial_uniform_approx_of_analyticOnNhd
    (hK : IsCompact K) (hKc : IsConnected Kᶜ) (hU : IsOpen U) (hKU : K ⊆ U)
    {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f U) {ε : ℝ} (hε : 0 < ε) :
    ∃ p : Polynomial ℂ, ∀ w ∈ K, ‖p.eval w - f w‖ < ε := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let F : C(K, ℂ) := ⟨fun w : K => f w, (hf.continuousOn.mono hKU).domRestrict⟩
  have hF : F ∈ closure (polynomialFunctions K : Set C(K, ℂ)) :=
    mem_polyClosure_of_analyticOnNhd hKc hU hKU hf
  obtain ⟨P, ⟨p, _, rfl⟩, hp⟩ := Metric.mem_closure_iff.mp hF ε hε
  refine ⟨p, fun w hw => ?_⟩
  change dist F (p.toContinuousMapOn K) < ε at hp
  have hp' : dist (p.toContinuousMapOn K) F < ε := (dist_comm _ _).trans_lt hp
  have h := (ContinuousMap.dist_apply_le_dist (f := p.toContinuousMapOn K) (g := F)
    ⟨w, hw⟩).trans_lt hp'
  rw [dist_eq_norm, Polynomial.toContinuousMapOn_apply, Polynomial.toContinuousMap_apply] at h
  exact h

end TransitiveOperators.Lavrentiev
