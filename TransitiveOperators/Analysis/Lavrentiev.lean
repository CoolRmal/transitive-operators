module

public import TransitiveOperators.Analysis.LavrentievPole
public import TransitiveOperators.Analysis.LavrentievPompeiu

/-!
# Lavrentiev's theorem for compact sets of measure zero (Hartogs–Rosenthal + Runge)

Let `K ⊆ ℂ` be compact of Lebesgue measure zero such that every `ζ ∉ K` is a good pole
(`w ↦ (ζ - w)⁻¹` is a uniform limit of polynomials on `K`). Then `conj` is a uniform limit of
polynomials on `K` (`conj_mem_polyClosure`), hence so is every continuous function on `K`
(`polyClosure_eq_top_of_conj_mem`, by Stone–Weierstrass). With `goodPole_of_logs` this gives
`polyClosure_eq_top`: it suffices that `w ↦ w - ζ` has a continuous logarithm on `K` for every
`ζ ∉ K`.

To approximate `conj`, take `G = χ₀ · conj` with a smooth bump `χ₀ = 1` near `K`, so that
`G ∈ C¹_c` and `G = conj` on `K`. By the polar Cauchy–Pompeiu formula, for `w ∈ K`,
`-π conj w = ∫ H_w` with `H_w(r, θ) = ∂̄G(w + r e^{iθ}) e^{-iθ}`. Split `H_w = χ H_w + (1 - χ) H_w`
with the cutoff `χ = nbhdCutoff K η`, equal to `1` on the `η`-neighbourhood of `K` and `0` off
its `2η`-neighbourhood:

* the near part is at most `M (2πρ + (1/ρ) ∫ χ)` for every `ρ > 0` (`integral_target_le`), where
  `M = sup |∂̄G|`, and `∫ χ` is at most the area of the closed `2η`-neighbourhood of `K`, which
  tends to `0` with `η` since `K` is null;
* the far part is `∫ (1 - χ(ζ)) ∂̄G(ζ) (ζ - w)⁻¹ dA(ζ)`, the value at `w` of a Bochner integral in
  `C(K, ℂ)` of a continuous compactly supported function with values in the closed subspace
  `P(K)` (`integral_mem_polyClosure`), hence the restriction to `K` of an element of `P(K)`.
  To make the integrand continuous we use `regInv η u = conj u / max (|u|², η²)` in place of
  `u⁻¹`; the two agree where `1 - χ ≠ 0` (`farPart_eq`).
-/

@[expose] public section

noncomputable section

open Complex Set Metric MeasureTheory Filter Topology
open scoped ComplexConjugate

namespace TransitiveOperators.Lavrentiev

variable {K : Set ℂ}

/-- If `conj` lies in `P(K)`, then `P(K)` is everything (Stone–Weierstrass). -/
theorem polyClosure_eq_top_of_conj_mem [CompactSpace K]
    (h : star (ContinuousMap.restrict K (ContinuousMap.id ℂ)) ∈ polyClosure K) :
    polyClosure K = ⊤ := by
  have hP : IsClosed (polyClosure K : Set C(K, ℂ)) :=
    (polynomialFunctions K).isClosed_topologicalClosure
  refine eq_top_iff.2 fun f _ => ContinuousMap.induction_on_of_compact
    (p := (· ∈ polyClosure K)) (fun r => ?_) restrict_id_mem_polyClosure h
    (fun _ _ => Subalgebra.add_mem _) (fun _ _ => Subalgebra.mul_mem _)
    (fun g hg => hP.mem_of_frequently_of_tendsto (f := id) hg tendsto_id) f
  show ContinuousMap.const K r ∈ polyClosure K
  have hr : ContinuousMap.const K r = algebraMap ℂ C(K, ℂ) r := by ext; simp
  rw [hr]
  exact Subalgebra.algebraMap_mem _ r

/-! ### The cutoff and the regularised kernel -/

/-- A continuous cutoff, `1` on the `η`-neighbourhood of `K` and `0` off its
`2η`-neighbourhood. -/
def nbhdCutoff (K : Set ℂ) (η : ℝ) (ζ : ℂ) : ℝ :=
  max 0 (min 1 (2 - infDist ζ K / η))

theorem continuous_nbhdCutoff (K : Set ℂ) (η : ℝ) : Continuous (nbhdCutoff K η) :=
  continuous_const.max (continuous_const.min
    (continuous_const.sub ((continuous_infDist_pt K).div_const η)))

theorem nbhdCutoff_nonneg (K : Set ℂ) (η : ℝ) (ζ : ℂ) : 0 ≤ nbhdCutoff K η ζ :=
  le_max_left _ _

theorem nbhdCutoff_le_one (K : Set ℂ) (η : ℝ) (ζ : ℂ) : nbhdCutoff K η ζ ≤ 1 :=
  max_le zero_le_one (min_le_left _ _)

theorem lt_infDist_of_nbhdCutoff_lt_one {η : ℝ} (hη : 0 < η) {ζ : ℂ}
    (h : nbhdCutoff K η ζ < 1) : η < infDist ζ K := by
  by_contra h'
  push Not at h'
  have h1 : infDist ζ K / η ≤ 1 := (div_le_one hη).2 h'
  exact (not_le.2 h) (le_max_of_le_right (le_min le_rfl (by linarith)))

theorem nbhdCutoff_eq_zero {η : ℝ} (hη : 0 < η) {ζ : ℂ} (h : 2 * η ≤ infDist ζ K) :
    nbhdCutoff K η ζ = 0 := by
  have h1 : 2 ≤ infDist ζ K / η := by rw [le_div_iff₀ hη]; linarith
  exact max_eq_left (min_le_of_right_le (by linarith))

theorem mem_cthickening_of_nbhdCutoff_ne_zero (hK : K.Nonempty) {η : ℝ} (hη : 0 < η) {ζ : ℂ}
    (h : nbhdCutoff K η ζ ≠ 0) : ζ ∈ cthickening (2 * η) K := by
  refine thickening_subset_cthickening _ _ ((mem_thickening_iff_infDist_lt hK).2 ?_)
  by_contra h'
  exact h (nbhdCutoff_eq_zero hη (not_lt.1 h'))

theorem hasCompactSupport_nbhdCutoff (hKc : IsCompact K) (hK : K.Nonempty) {η : ℝ}
    (hη : 0 < η) : HasCompactSupport (nbhdCutoff K η) :=
  HasCompactSupport.intro hKc.cthickening fun _ hζ => by
    by_contra h
    exact hζ (mem_cthickening_of_nbhdCutoff_ne_zero hK hη h)

theorem integral_nbhdCutoff_le (hKc : IsCompact K) (hK : K.Nonempty) {η : ℝ} (hη : 0 < η) :
    ∫ ζ, nbhdCutoff K η ζ ≤ volume.real (cthickening (2 * η) K) := by
  have hm : MeasurableSet (cthickening (2 * η) K) := isClosed_cthickening.measurableSet
  rw [← integral_indicator_one hm]
  refine integral_mono ((continuous_nbhdCutoff K η).integrable_of_hasCompactSupport
    (hasCompactSupport_nbhdCutoff hKc hK hη))
    ((integrable_indicator_iff hm).2 (integrableOn_const hKc.cthickening.measure_lt_top.ne))
    fun ζ => ?_
  by_cases h : ζ ∈ cthickening (2 * η) K
  · rw [indicator_of_mem h, Pi.one_apply]
    exact nbhdCutoff_le_one K η ζ
  · rw [indicator_of_notMem h]
    by_contra h'
    exact h (mem_cthickening_of_nbhdCutoff_ne_zero hK hη (not_le.1 h').ne')

/-- `u ↦ u⁻¹`, made continuous inside the disc of radius `η`: `conj u / max (|u|², η²)`. -/
def regInv (η : ℝ) (u : ℂ) : ℂ :=
  conj u / ((max (‖u‖ ^ 2) (η ^ 2) : ℝ) : ℂ)

theorem continuous_regInv {η : ℝ} (hη : 0 < η) : Continuous (regInv η) := by
  have h : ∀ u : ℂ, ((max (‖u‖ ^ 2) (η ^ 2) : ℝ) : ℂ) ≠ 0 := fun u =>
    ofReal_ne_zero.2 (lt_max_of_lt_right (by positivity)).ne'
  exact continuous_conj.div₀ (continuous_ofReal.comp
    ((continuous_norm.pow 2).max continuous_const)) h

theorem regInv_eq_inv {η : ℝ} (hη : 0 ≤ η) {u : ℂ} (h : η ≤ ‖u‖) : regInv η u = u⁻¹ := by
  have h2 : η ^ 2 ≤ ‖u‖ ^ 2 := pow_le_pow_left₀ hη h 2
  rw [regInv, max_eq_left h2, inv_def, normSq_eq_norm_sq, div_eq_mul_inv, ofReal_inv]

/-- The integrand of the far part, with the kernel `(ζ - w)⁻¹` regularised. -/
def farPart (K : Set ℂ) (η : ℝ) (G : ℂ → ℂ) (ζ w : ℂ) : ℂ :=
  ((1 - nbhdCutoff K η ζ : ℝ) : ℂ) * dbar G ζ * regInv η (ζ - w)

theorem farPart_eq {η : ℝ} (hη : 0 < η) (G : ℂ → ℂ) (ζ : ℂ) {w : ℂ} (hw : w ∈ K) :
    farPart K η G ζ w = ((1 - nbhdCutoff K η ζ : ℝ) : ℂ) * dbar G ζ * (ζ - w)⁻¹ := by
  rcases (nbhdCutoff_le_one K η ζ).lt_or_eq with h | h
  · rw [farPart, regInv_eq_inv hη.le]
    have h1 := lt_infDist_of_nbhdCutoff_lt_one hη h
    have h2 : infDist ζ K ≤ dist ζ w := infDist_le_dist_of_mem hw
    rw [dist_eq_norm] at h2
    linarith
  · simp [farPart, h]

/-! ### Integrals in polar coordinates centred at `w` -/

/-- Polar coordinates centred at `w`. -/
theorem integral_target_polar {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Φ : ℂ → E) (w : ℂ) :
    ∫ p in polarCoord.target, p.1 • Φ (w + p.1 * exp (p.2 * I)) = ∫ ζ, Φ ζ := by
  rw [← integral_add_left_eq_self Φ w,
    ← Complex.integral_comp_polarCoord_symm (fun ζ => Φ (w + ζ))]
  simp only [polarCoord_symm_eq]

/-- A function vanishing off a compact set vanishes far out on all rays from `w`. -/
theorem exists_forall_ray_eq_zero {E : Type*} [Zero E] {Φ : ℂ → E} (hΦ : HasCompactSupport Φ)
    (w : ℂ) : ∃ R₀ : ℝ, ∀ p : ℝ × ℝ, R₀ ≤ p.1 → Φ (w + p.1 * exp (p.2 * I)) = 0 := by
  obtain ⟨R₁, hR₁⟩ := hΦ.isCompact.isBounded.subset_closedBall 0
  refine ⟨R₁ + ‖w‖ + 1, fun p hp => image_eq_zero_of_notMem_tsupport fun hmem => ?_⟩
  have h1 := hR₁ hmem
  rw [mem_closedBall, dist_zero_right] at h1
  have h2 : ‖(p.1 : ℂ) * exp (p.2 * I)‖ = |p.1| := by simp [norm_exp_ofReal_mul_I]
  have h3 : ‖(p.1 : ℂ) * exp (p.2 * I)‖ ≤ ‖w + p.1 * exp (p.2 * I)‖ + ‖w‖ := by
    calc ‖(p.1 : ℂ) * exp (p.2 * I)‖ = ‖(w + p.1 * exp (p.2 * I)) - w‖ := by ring_nf
      _ ≤ ‖w + p.1 * exp (p.2 * I)‖ + ‖w‖ := norm_sub_le _ _
  have h4 := le_abs_self p.1
  linarith

/-- **The near-part bound.** If `0 ≤ φ ≤ 1` is continuous with compact support and `ρ > 0`, then
`∫∫ φ(w + r e^{iθ}) dr dθ ≤ 2πρ + (1/ρ) ∫ φ`: split at `r = ρ`, and use `1 ≤ r/ρ` beyond. -/
theorem integral_target_le {φ : ℂ → ℝ} (hφ : Continuous φ) (hφc : HasCompactSupport φ)
    (hφ0 : ∀ ζ, 0 ≤ φ ζ) (hφ1 : ∀ ζ, φ ζ ≤ 1) (w : ℂ) {ρ : ℝ} (hρ : 0 < ρ) :
    ∫ p in polarCoord.target, φ (w + p.1 * exp (p.2 * I)) ≤
      2 * Real.pi * ρ + (∫ ζ, φ ζ) / ρ := by
  set S : Set (ℝ × ℝ) := Ioo 0 ρ ×ˢ Ioo (-Real.pi) Real.pi with hSdef
  have hS : MeasurableSet S := measurableSet_Ioo.prod measurableSet_Ioo
  have hST : S ⊆ polarCoord.target := by
    rw [polarCoord_target]
    exact prod_mono Ioo_subset_Ioi_self subset_rfl
  have hvolS : volume S = ENNReal.ofReal (2 * Real.pi * ρ) := by
    rw [hSdef, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo, Real.volume_Ioo,
      ← ENNReal.ofReal_mul (by linarith)]
    congr 1
    ring
  obtain ⟨R₀, hR₀⟩ := exists_forall_ray_eq_zero hφc w
  have hc : Continuous fun p : ℝ × ℝ => φ (w + p.1 * exp (p.2 * I)) := hφ.comp (by fun_prop)
  have hi1 : IntegrableOn (fun p : ℝ × ℝ => φ (w + p.1 * exp (p.2 * I))) polarCoord.target :=
    integrableOn_target hc hR₀
  have hi2 : IntegrableOn (fun p : ℝ × ℝ => p.1 * φ (w + p.1 * exp (p.2 * I)))
      polarCoord.target :=
    integrableOn_target (R₀ := R₀) (continuous_fst.mul hc) fun p hp => by
      rw [hR₀ p hp, mul_zero]
  have hi3' : Integrable (S.indicator (1 : ℝ × ℝ → ℝ)) :=
    (integrable_indicator_iff hS).2
      (integrableOn_const (by rw [hvolS]; exact ENNReal.ofReal_ne_top))
  have hi3 : IntegrableOn (S.indicator 1) polarCoord.target := hi3'.integrableOn
  calc ∫ p in polarCoord.target, φ (w + p.1 * exp (p.2 * I))
      ≤ ∫ p in polarCoord.target,
          (S.indicator 1 p + p.1 * φ (w + p.1 * exp (p.2 * I)) / ρ) := by
        refine setIntegral_mono_on hi1 (Integrable.add hi3 (Integrable.div_const hi2 ρ))
          polarCoord.open_target.measurableSet fun p hp => ?_
        rw [polarCoord_target] at hp
        have h0 := hφ0 (w + p.1 * exp (p.2 * I))
        have h5 : 0 ≤ p.1 * φ (w + p.1 * exp (p.2 * I)) / ρ :=
          div_nonneg (mul_nonneg (le_of_lt hp.1) h0) hρ.le
        rcases lt_or_ge p.1 ρ with h | h
        · rw [indicator_of_mem (show p ∈ S from ⟨⟨hp.1, h⟩, hp.2⟩), Pi.one_apply]
          linarith [hφ1 (w + p.1 * exp (p.2 * I))]
        · have h3 : (0 : ℝ) ≤ S.indicator 1 p := indicator_nonneg (fun _ _ => zero_le_one) _
          have h4 : φ (w + p.1 * exp (p.2 * I)) ≤ p.1 * φ (w + p.1 * exp (p.2 * I)) / ρ := by
            rw [le_div_iff₀ hρ, mul_comm]
            exact mul_le_mul_of_nonneg_right h h0
          exact le_add_of_nonneg_of_le h3 h4
    _ = volume.real S + (∫ p in polarCoord.target, p.1 * φ (w + p.1 * exp (p.2 * I))) / ρ := by
        rw [integral_add hi3 (Integrable.div_const hi2 ρ), integral_div,
          integral_indicator_one hS, measureReal_restrict_apply hS, inter_eq_left.2 hST]
    _ = 2 * Real.pi * ρ + (∫ ζ, φ ζ) / ρ := by
        rw [measureReal_def, hvolS, ENNReal.toReal_ofReal (by positivity),
          ← integral_target_polar φ w]
        simp only [smul_eq_mul]

/-- **The near part.** For `w ∈ K`, `π G(w) + ∫ farPart(ζ, w) dA(ζ)` is minus the integral of
`χ H_w` over the polar target, which is small when `K` has a thin neighbourhood. -/
theorem norm_add_integral_farPart_le {G : ℂ → ℂ} (hG : ContDiff ℝ 1 G)
    (hGc : HasCompactSupport G) {M : ℝ} (hM : ∀ ζ, ‖dbar G ζ‖ ≤ M) (hKc : IsCompact K)
    (hK : K.Nonempty) {η : ℝ} (hη : 0 < η) {ρ : ℝ} (hρ : 0 < ρ) {w : ℂ} (hw : w ∈ K) :
    ‖Real.pi * G w + ∫ ζ, farPart K η G ζ w‖ ≤
      M * (2 * Real.pi * ρ + volume.real (cthickening (2 * η) K) / ρ) := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  obtain ⟨H, hHdef⟩ : ∃ H : ℝ × ℝ → ℂ,
      ∀ p, H p = dbar G (w + p.1 * exp (p.2 * I)) * exp (-(p.2 * I)) := ⟨_, fun _ => rfl⟩
  obtain ⟨c, hcdef⟩ : ∃ c : ℝ × ℝ → ℝ,
      ∀ p, c p = nbhdCutoff K η (w + p.1 * exp (p.2 * I)) := ⟨_, fun _ => rfl⟩
  have hc0 : ∀ p, 0 ≤ c p := fun p => by rw [hcdef]; exact nbhdCutoff_nonneg K η _
  have hpt : Continuous fun p : ℝ × ℝ => w + (p.1 : ℂ) * exp (p.2 * I) := by fun_prop
  have hHc : Continuous H := by
    rw [funext hHdef]
    exact ((continuous_dbar hG).comp hpt).mul (by fun_prop)
  have hcc : Continuous c := by
    rw [funext hcdef]
    exact (continuous_nbhdCutoff K η).comp hpt
  obtain ⟨R₀, hR₀⟩ := exists_forall_ray_eq_zero (hasCompactSupport_dbar hGc) w
  have hH0 : ∀ p : ℝ × ℝ, R₀ ≤ p.1 → H p = 0 := fun p hp => by
    rw [hHdef, hR₀ p hp, zero_mul]
  have hi1 : IntegrableOn (fun p => (c p : ℂ) * H p) polarCoord.target :=
    integrableOn_target (R₀ := R₀) ((continuous_ofReal.comp hcc).mul hHc) fun p hp => by
      simp only [hH0 p hp, mul_zero]
  have hi2 : IntegrableOn (fun p => ((1 - c p : ℝ) : ℂ) * H p) polarCoord.target :=
    integrableOn_target (R₀ := R₀)
      ((continuous_ofReal.comp (continuous_const.sub hcc)).mul hHc) fun p hp => by
      simp only [hH0 p hp, mul_zero]
  obtain ⟨R₂, hR₂⟩ := exists_forall_ray_eq_zero (hasCompactSupport_nbhdCutoff hKc hK hη) w
  have hi3 : IntegrableOn c polarCoord.target :=
    integrableOn_target (R₀ := R₂) hcc fun p hp => by rw [hcdef, hR₂ p hp]
  -- the Cauchy–Pompeiu formula, split into the near and the far part
  have hCP : ∫ p in polarCoord.target, H p = -(Real.pi * G w) := by
    rw [funext hHdef]
    exact integral_dbar_polar hG hGc w
  have hsplit : ∫ p in polarCoord.target, H p =
      (∫ p in polarCoord.target, (c p : ℂ) * H p) +
        ∫ p in polarCoord.target, ((1 - c p : ℝ) : ℂ) * H p := by
    rw [← integral_add hi1 hi2]
    congr 1
    ext p
    push_cast
    ring
  -- the far part in Cartesian coordinates
  have hfar : ∫ p in polarCoord.target, ((1 - c p : ℝ) : ℂ) * H p =
      ∫ ζ, farPart K η G ζ w := by
    rw [← integral_target_polar (fun ζ => farPart K η G ζ w) w]
    refine setIntegral_congr_fun polarCoord.open_target.measurableSet fun p hp => ?_
    rw [polarCoord_target] at hp
    have hp1 : (p.1 : ℂ) ≠ 0 := ofReal_ne_zero.2 (ne_of_gt hp.1)
    simp only [hHdef, hcdef, farPart_eq hη G _ hw, add_sub_cancel_left, exp_neg,
      Complex.real_smul]
    field_simp
  have heq : (Real.pi : ℂ) * G w + ∫ ζ, farPart K η G ζ w =
      -∫ p in polarCoord.target, (c p : ℂ) * H p := by
    rw [← hfar]
    linear_combination -hsplit + hCP
  rw [heq, norm_neg]
  calc ‖∫ p in polarCoord.target, (c p : ℂ) * H p‖
      ≤ ∫ p in polarCoord.target, M * c p := by
        refine norm_integral_le_of_norm_le (Integrable.const_mul hi3 M)
          (Eventually.of_forall fun p => ?_)
        have h1 : ‖exp (-(p.2 * I))‖ = 1 := by
          rw [← neg_mul, ← ofReal_neg, norm_exp_ofReal_mul_I]
        rw [norm_mul, norm_real, Real.norm_eq_abs, abs_of_nonneg (hc0 p), hHdef, norm_mul, h1,
          mul_one, mul_comm]
        exact mul_le_mul_of_nonneg_right (hM _) (hc0 p)
    _ = M * ∫ p in polarCoord.target, c p := integral_const_mul M _
    _ ≤ M * (2 * Real.pi * ρ + (∫ ζ, nbhdCutoff K η ζ) / ρ) := by
        refine mul_le_mul_of_nonneg_left ?_ hM0
        rw [funext hcdef]
        exact integral_target_le (continuous_nbhdCutoff K η)
          (hasCompactSupport_nbhdCutoff hKc hK hη) (nbhdCutoff_nonneg K η)
          (nbhdCutoff_le_one K η) w hρ
    _ ≤ M * (2 * Real.pi * ρ + volume.real (cthickening (2 * η) K) / ρ) :=
        mul_le_mul_of_nonneg_left (add_le_add le_rfl (div_le_div_of_nonneg_right
          (integral_nbhdCutoff_le hKc hK hη) hρ.le)) hM0

/-! ### Hartogs–Rosenthal -/

/-- A Bochner integral of functions in the closed subalgebra `P(K)` lies in `P(K)`. -/
theorem integral_mem_polyClosure [CompactSpace K] {Ψ : ℂ → C(K, ℂ)}
    (hΨ : ∀ ζ, Ψ ζ ∈ polyClosure K) : ∫ ζ, Ψ ζ ∈ polyClosure K := by
  let P : Submodule ℂ C(K, ℂ) := (polyClosure K).toSubmodule
  have : CompleteSpace P :=
    (polynomialFunctions K).isClosed_topologicalClosure.completeSpace_coe
  have h := LinearIsometry.integral_comp_comm (μ := volume) P.subtypeₗᵢ
    (fun ζ => (⟨Ψ ζ, hΨ ζ⟩ : P))
  have h2 : ∫ ζ, Ψ ζ = P.subtypeₗᵢ (∫ ζ, (⟨Ψ ζ, hΨ ζ⟩ : P)) := h
  rw [h2]
  exact (∫ ζ, (⟨Ψ ζ, hΨ ζ⟩ : P)).2

/-- A `C¹` function with compact support which equals `conj` on a given compact set. -/
theorem exists_contDiff_eq_conj (hK : IsCompact K) :
    ∃ G : ℂ → ℂ, ContDiff ℝ 1 G ∧ HasCompactSupport G ∧ ∀ w ∈ K, G w = conj w := by
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
  let χ₀ : ContDiffBump (0 : ℂ) := ⟨|R| + 1, |R| + 2, by positivity, by linarith⟩
  refine ⟨fun ζ => (χ₀ ζ : ℂ) * conj ζ, ?_, ?_, fun w hw => ?_⟩
  · exact (ofRealCLM.contDiff.comp χ₀.contDiff).mul conjCLE.contDiff
  · exact (χ₀.hasCompactSupport.comp_left ofReal_zero).mul_right
  · have h1 : w ∈ closedBall (0 : ℂ) χ₀.rIn := by
      have := hR hw
      rw [mem_closedBall] at this ⊢
      show dist w 0 ≤ |R| + 1
      linarith [le_abs_self R]
    simp [χ₀.one_of_mem_closedBall h1]

/-- **Hartogs–Rosenthal**: on a compact null set all of whose complementary points are good poles,
`conj` is a uniform limit of polynomials. -/
theorem conj_mem_polyClosure [CompactSpace K] (hvol : volume K = 0)
    (hpole : ∀ ζ ∉ K, GoodPole K ζ) :
    star (ContinuousMap.restrict K (ContinuousMap.id ℂ)) ∈ polyClosure K := by
  have hK : IsCompact K := isCompact_iff_compactSpace.2 ‹_›
  rcases K.eq_empty_or_nonempty with hK0 | hKne
  · convert Subalgebra.zero_mem (polyClosure K)
    ext w
    exact (Set.eq_empty_iff_forall_notMem.1 hK0 w w.2).elim
  obtain ⟨G, hG, hGc, hGK⟩ := exists_contDiff_eq_conj hK
  obtain ⟨M, hM⟩ := (continuous_dbar hG).bounded_above_of_compact_support
    (hasCompactSupport_dbar hGc)
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have hP : IsClosed (polyClosure K : Set C(K, ℂ)) :=
    (polynomialFunctions K).isClosed_topologicalClosure
  rw [← SetLike.mem_coe, ← hP.closure_eq, Metric.mem_closure_iff]
  intro δ hδ
  -- the parameters `ρ` and `η`
  obtain ⟨ρ, hρ, hMρ⟩ : ∃ ρ > 0, M * ρ ≤ δ / 4 := by
    refine ⟨δ / (4 * (M + 1)), div_pos hδ (by linarith), ?_⟩
    rw [mul_div_assoc', div_le_div_iff₀ (by linarith) (by norm_num)]
    nlinarith
  obtain ⟨η, hη, hηV⟩ : ∃ η > 0, volume.real (cthickening (2 * η) K) < ρ * ρ := by
    have h := tendsto_measure_cthickening_of_isCompact (μ := volume) hK
    rw [hvol] at h
    obtain ⟨ε, hε, hball⟩ := eventually_nhds_iff_ball.1
      (h.eventually (gt_mem_nhds (ENNReal.ofReal_pos.2 (mul_pos hρ hρ))))
    refine ⟨ε / 4, by positivity, ?_⟩
    rw [measureReal_def]
    refine ENNReal.toReal_lt_of_lt_ofReal (hball _ ?_)
    rw [mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos (by positivity)]
    linarith
  set V := volume.real (cthickening (2 * η) K) with hV
  have hV0 : 0 ≤ V := measureReal_nonneg
  -- the far part, as a continuous family of continuous functions on `K`
  let Ψ₀ : C(ℂ × K, ℂ) := ⟨fun p => farPart K η G p.1 p.2,
    ((continuous_ofReal.comp (continuous_const.sub
      ((continuous_nbhdCutoff K η).comp continuous_fst))).mul
      ((continuous_dbar hG).comp continuous_fst)).mul
      ((continuous_regInv hη).comp
        (continuous_fst.sub (continuous_subtypeVal.comp continuous_snd)))⟩
  have hΨ : ∀ ζ (w : K), Ψ₀.curry ζ w = farPart K η G ζ w := fun _ _ => rfl
  have hΨP : ∀ ζ, Ψ₀.curry ζ ∈ polyClosure K := by
    intro ζ
    rcases (nbhdCutoff_le_one K η ζ).lt_or_eq with h | h
    · have hζK : ζ ∉ K := fun hζK => by
        have h1 := lt_infDist_of_nbhdCutoff_lt_one hη h
        rw [infDist_zero_of_mem hζK] at h1
        linarith
      obtain ⟨F, hF, hFw⟩ := hpole ζ hζK
      have h1 : Ψ₀.curry ζ = (((1 - nbhdCutoff K η ζ : ℝ) : ℂ) * dbar G ζ) • F := by
        ext w
        rw [hΨ, farPart_eq hη G ζ w.2, _root_.smul_apply, hFw, smul_eq_mul]
      rw [h1]
      exact Subalgebra.smul_mem _ hF _
    · have h1 : Ψ₀.curry ζ = 0 := by
        ext w
        simp [hΨ, farPart, h]
      rw [h1]
      exact Subalgebra.zero_mem _
  have hΨc : HasCompactSupport (Ψ₀.curry : ℂ → C(K, ℂ)) := by
    refine (hasCompactSupport_dbar hGc).mono fun ζ hζ => ?_
    rw [Function.mem_support] at hζ ⊢
    intro h0
    apply hζ
    ext w
    simp [hΨ, farPart, h0]
  have hΨi : Integrable (Ψ₀.curry : ℂ → C(K, ℂ)) :=
    Ψ₀.curry.continuous.integrable_of_hasCompactSupport hΨc
  refine ⟨-((Real.pi : ℂ)⁻¹) • ∫ ζ, Ψ₀.curry ζ,
    Subalgebra.smul_mem _ (integral_mem_polyClosure hΨP) _, ?_⟩
  have hC : M * (2 * Real.pi * ρ + V / ρ) / Real.pi < δ := by
    have h1 : V / ρ ≤ ρ := by rw [div_le_iff₀ hρ]; exact hηV.le
    have h2 : M * (2 * Real.pi * ρ + V / ρ) ≤ (M * ρ) * (2 * Real.pi + 1) := by
      have := mul_le_mul_of_nonneg_left h1 hM0
      nlinarith
    have h3 : (M * ρ) * (2 * Real.pi + 1) ≤ δ / 4 * (2 * Real.pi + 1) :=
      mul_le_mul_of_nonneg_right hMρ (by positivity)
    rw [div_lt_iff₀ Real.pi_pos]
    nlinarith [mul_lt_mul_of_pos_left Real.pi_gt_three hδ]
  have hC0 : 0 ≤ M * (2 * Real.pi * ρ + V / ρ) / Real.pi := by positivity
  refine lt_of_le_of_lt ((ContinuousMap.dist_le hC0).2 fun w => ?_) hC
  have hπ : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have h1 : star (ContinuousMap.restrict K (ContinuousMap.id ℂ)) w -
      (-((Real.pi : ℂ)⁻¹) • ∫ ζ, Ψ₀.curry ζ) w =
      (Real.pi : ℂ)⁻¹ * (Real.pi * G w + ∫ ζ, farPart K η G ζ w) := by
    rw [_root_.smul_apply, ContinuousMap.integral_apply hΨi, hGK w w.2]
    simp only [hΨ, ContinuousMap.star_apply, ContinuousMap.restrict_apply,
      ContinuousMap.id_apply, smul_eq_mul, starRingEnd_apply]
    field_simp
    ring
  rw [dist_eq_norm, h1, norm_mul, norm_inv, norm_real, Real.norm_eq_abs,
    abs_of_pos Real.pi_pos, inv_mul_eq_div]
  exact div_le_div_of_nonneg_right
    (norm_add_integral_farPart_le hG hGc hM hK hKne hη hρ w.2) Real.pi_pos.le

/-- **Lavrentiev's theorem** for compact null sets along which every `w - ζ`, `ζ ∉ K`, has a
continuous logarithm: polynomials are dense in `C(K, ℂ)`. -/
theorem polyClosure_eq_top [CompactSpace K] (hvol : volume K = 0)
    (hlog : ∀ ζ ∉ K, ∃ L : ℂ → ℂ, ContinuousOn L K ∧ ∀ w ∈ K, exp (L w) = w - ζ) :
    polyClosure K = ⊤ :=
  polyClosure_eq_top_of_conj_mem (conj_mem_polyClosure hvol (goodPole_of_logs hlog))

end TransitiveOperators.Lavrentiev
