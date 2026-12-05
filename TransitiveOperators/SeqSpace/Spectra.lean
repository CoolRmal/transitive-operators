module

public import TransitiveOperators.SeqSpace.Construction
public import TransitiveOperators.SeqSpace.Weights
public import TransitiveOperators.Spectrum.FunLp

/-!
# Prescribed spectra on `ℓ^p` and `c₀`

The targets `spectra_seqLp` and `spectra_c0` of `Main.lean`. Necessity is
`IsTransitive.isConnected_spectrum`. For sufficiency a nonempty compact connected `K` is
normalized by an affine map (`exists_affine_normalize`), the recursion (`exists_seqRecord_seqLp`,
`exists_seqRecord_c0`) and the limit argument (`SeqRecord.exists_isTransitive_spectrum_eq`) give
a transitive operator with the normalized spectrum, and the inverse affine map moves it back
(`spectraOfTransitiveAreContinua_of_normalized`, the proof of
`spectraOfTransitiveAreContinua_funLp` for a general Banach space). The weight certificates:

* `ℓ^p`, `1 < p < ∞`: `α m = 1/(m+2)`, `ω m = 1` (`seqWeights_lp`, manuscript §4);
* `ℓ^1`: `α m = 1 - √((m+1)/(m+2))`, `ω m = 1/√(m+2)` (`seqWeights_l1`, §5);
* `c₀`: the weights of `ℓ^p` with `p = ∞` (`seqWeights_c0`, §5).
-/

@[expose] public section

noncomputable section

open scoped ENNReal Pointwise

namespace TransitiveOperators

/-- The prescribed-spectrum theorem on a nontrivial Banach space reduces to the normalized sets
`0 ∈ K ⊆ closedBall (-1) 1`. -/
theorem spectraOfTransitiveAreContinua_of_normalized {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] [CompleteSpace X] [Nontrivial X]
    (h : ∀ K : Set ℂ, IsCompact K → IsConnected K → (0 : ℂ) ∈ K →
      K ⊆ Metric.closedBall (-1) 1 → ∃ T : X →L[ℂ] X, IsTransitive T ∧ spectrum ℂ T = K) :
    SpectraOfTransitiveAreContinua X := by
  intro K
  constructor
  · rintro ⟨T, hT, rfl⟩
    exact ⟨spectrum.isCompact ℂ T, hT.isConnected_spectrum⟩
  · rintro ⟨hK, hKc⟩
    obtain ⟨a, b, ha, hsub, h0⟩ := exists_affine_normalize hK hKc.nonempty
    have hcont : Continuous fun z : ℂ => a * z + b := by fun_prop
    obtain ⟨T, hT, hσ⟩ := h _ (hK.image hcont) (hKc.image _ hcont.continuousOn) h0 hsub
    -- move the spectrum back by the inverse affine map `w ↦ a⁻¹ (w - b)`
    refine ⟨a⁻¹ • (T - algebraMap ℂ (X →L[ℂ] X) b),
      (isTransitive_smul_iff _ (inv_ne_zero ha)).mpr
        ((isTransitive_sub_algebraMap_iff T b).mpr hT), ?_⟩
    have hsmul : spectrum ℂ (a⁻¹ • (T - algebraMap ℂ (X →L[ℂ] X) b)) =
        a⁻¹ • spectrum ℂ (T - algebraMap ℂ (X →L[ℂ] X) b) :=
      spectrum.smul_eq_smul _ _ (spectrum.nonempty _)
    rw [hsmul, ← spectrum.sub_singleton_eq, hσ]
    ext w
    simp only [Set.mem_smul_set, Set.sub_singleton, Set.mem_image, smul_eq_mul]
    constructor
    · rintro ⟨_, ⟨_, ⟨z, hz, rfl⟩, rfl⟩, rfl⟩
      simpa [ha] using hz
    · intro hw
      exact ⟨_, ⟨_, ⟨w, hw, rfl⟩, rfl⟩, by simp [ha]⟩

/-- **Prescribed spectra on `ℓ^p`**, `1 ≤ p < ∞` (§4, §5 and §7). -/
theorem spectraOfTransitiveAreContinua_seqLp (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤) :
    SpectraOfTransitiveAreContinua (SeqLp p) := by
  have := nontrivial_seqLp p
  refine spectraOfTransitiveAreContinua_of_normalized fun K hK hKc h0 hK1 => ?_
  rcases eq_or_ne p 1 with rfl | hp1
  · have hw := seqWeights_l1
    obtain ⟨𝔯, ⟨𝔈⟩⟩ := exists_seqRecord_seqLp 1 hp l1Alpha l1Omega hw.α_pos hw.α_lt_one
      hw.ω_pos hK hKc h0 hK1
    exact 𝔯.exists_isTransitive_spectrum_eq hw hK hKc.nonempty 𝔈
  · have hw := seqWeights_lp p (lt_of_le_of_ne Fact.out hp1.symm) hp
    obtain ⟨𝔯, ⟨𝔈⟩⟩ := exists_seqRecord_seqLp p hp lpAlpha lpOmega hw.α_pos hw.α_lt_one
      hw.ω_pos hK hKc h0 hK1
    exact 𝔯.exists_isTransitive_spectrum_eq hw hK hKc.nonempty 𝔈

/-- **Prescribed spectra on `c₀`** (§5 and §7). -/
theorem spectraOfTransitiveAreContinua_c0 : SpectraOfTransitiveAreContinua C0 := by
  have := nontrivial_c0
  refine spectraOfTransitiveAreContinua_of_normalized fun K hK hKc h0 hK1 => ?_
  have hw := seqWeights_c0
  obtain ⟨𝔯, ⟨𝔈⟩⟩ := exists_seqRecord_c0 lpAlpha lpOmega hw.α_pos hw.α_lt_one hw.ω_pos hK hKc
    h0 hK1
  exact 𝔯.exists_isTransitive_spectrum_eq hw hK hKc.nonempty 𝔈

end TransitiveOperators
