module

public import TransitiveOperators.Spectrum.Construction
public import TransitiveOperators.Basic.Spectrum

/-!
# Prescribed spectra on `L^p[0,1]`

The spectrum of a transitive operator on `L^p[0,1]` is compact, nonempty and connected
(`IsTransitive.isConnected_spectrum`). Conversely, a nonempty compact connected `K` is moved by
an affine map `z ↦ a z + b` (`a ≠ 0`) into `closedBall (-1) 1` with `0` in the image (take a
point `z₀` of `K` of largest modulus and the map `z ↦ z / z₀ - 1`, or the identity if
`K = {0}`); the construction of §7 gives a transitive operator with the image as spectrum, and
the inverse affine map moves it back.
-/

@[expose] public section

noncomputable section

open scoped ENNReal Pointwise

namespace TransitiveOperators

/-- A nonempty compact set is moved by an affine map into `closedBall (-1) 1` with `0` in the
image. -/
theorem exists_affine_normalize {K : Set ℂ} (hK : IsCompact K) (hK₀ : K.Nonempty) :
    ∃ a b : ℂ, a ≠ 0 ∧ (fun z => a * z + b) '' K ⊆ Metric.closedBall (-1) 1 ∧
      (0 : ℂ) ∈ (fun z => a * z + b) '' K := by
  obtain ⟨z₀, hz₀, hmax⟩ := hK.exists_isMaxOn hK₀ continuous_norm.continuousOn
  have hle : ∀ z ∈ K, ‖z‖ ≤ ‖z₀‖ := isMaxOn_iff.mp hmax
  by_cases h : z₀ = 0
  · -- `K = {0}`: the identity works
    refine ⟨1, 0, one_ne_zero, ?_, ⟨z₀, hz₀, by simp [h]⟩⟩
    rintro _ ⟨z, hz, rfl⟩
    have hz0 : z = 0 := norm_le_zero_iff.mp (by simpa [h] using hle z hz)
    simp [hz0]
  · -- `z ↦ z / z₀ - 1` maps `K ⊆ closedBall 0 ‖z₀‖` into `closedBall (-1) 1` and `z₀` to `0`
    refine ⟨z₀⁻¹, -1, inv_ne_zero h, ?_, ⟨z₀, hz₀, by simp [h]⟩⟩
    rintro _ ⟨z, hz, rfl⟩
    simp only [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_right, norm_mul, norm_inv]
    exact inv_mul_le_one_of_le₀ (hle z hz) (norm_nonneg _)

theorem nontrivial_funLp (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤) : Nontrivial (FunLp p) := by
  have hμ : (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)) Set.univ = 1 := by simp
  -- the constant function `1` has norm `1`
  let f : FunLp p := MeasureTheory.indicatorConstLp p MeasurableSet.univ
    (by rw [hμ]; exact ENNReal.one_ne_top) (1 : ℂ)
  have hf : ‖f‖ = 1 := by
    rw [MeasureTheory.norm_indicatorConstLp (zero_lt_one.trans_le Fact.out).ne' hp]
    simp [MeasureTheory.measureReal_def, hμ]
  refine nontrivial_of_ne f 0 fun h => ?_
  rw [h, norm_zero] at hf
  exact zero_ne_one hf

/-- **Prescribed spectra on `L^p[0,1]`** (§7, function-space case). -/
theorem spectraOfTransitiveAreContinua_funLp (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤) :
    SpectraOfTransitiveAreContinua (FunLp p) := by
  have := nontrivial_funLp p hp
  intro K
  constructor
  · rintro ⟨T, hT, rfl⟩
    exact ⟨spectrum.isCompact ℂ T, hT.isConnected_spectrum⟩
  · rintro ⟨hK, hKc⟩
    obtain ⟨a, b, ha, hsub, h0⟩ := exists_affine_normalize hK hKc.nonempty
    have hcont : Continuous fun z : ℂ => a * z + b := by fun_prop
    obtain ⟨𝔯, ⟨𝔈⟩⟩ := exists_specRecord_funLp p hp (hK.image hcont)
      (hKc.image _ hcont.continuousOn) h0 hsub
    obtain ⟨T, hT, hσ⟩ := 𝔯.exists_isTransitive_spectrum_eq (hK.image hcont)
      (hKc.nonempty.image _) 𝔈
    -- move the spectrum back by the inverse affine map `w ↦ a⁻¹ (w - b)`
    refine ⟨a⁻¹ • (T - algebraMap ℂ (FunLp p →L[ℂ] FunLp p) b),
      (isTransitive_smul_iff _ (inv_ne_zero ha)).mpr
        ((isTransitive_sub_algebraMap_iff T b).mpr hT), ?_⟩
    have hsmul : spectrum ℂ (a⁻¹ • (T - algebraMap ℂ (FunLp p →L[ℂ] FunLp p) b)) =
        a⁻¹ • spectrum ℂ (T - algebraMap ℂ (FunLp p →L[ℂ] FunLp p) b) :=
      spectrum.smul_eq_smul _ _ (spectrum.nonempty _)
    rw [hsmul, ← spectrum.sub_singleton_eq, hσ]
    ext w
    simp only [Set.mem_smul_set, Set.sub_singleton, Set.mem_image, smul_eq_mul]
    constructor
    · rintro ⟨_, ⟨_, ⟨z, hz, rfl⟩, rfl⟩, rfl⟩
      simpa [ha] using hz
    · intro hw
      exact ⟨_, ⟨_, ⟨w, hw, rfl⟩, rfl⟩, by simp [ha]⟩

end TransitiveOperators
