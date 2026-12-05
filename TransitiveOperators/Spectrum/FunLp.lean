module

public import TransitiveOperators.Spectrum.Construction
public import TransitiveOperators.Basic.Spectrum

/-!
# Prescribed spectra on `L^p[0,1]`

The spectrum of a transitive operator on `L^p[0,1]` is compact, nonempty and connected
(`IsTransitive.isConnected_spectrum`). Conversely, a nonempty compact connected `K` is moved by
an affine map `z ↦ a z + b` (`a ≠ 0`) into `closedBall (-1) 1` with `0` in the image (take a
point of `K` farthest from a point `c ∉ K` and rotate); the construction of §7 gives a
transitive operator with the image as spectrum, and the inverse affine map moves it back.
-/

@[expose] public section

noncomputable section

open scoped ENNReal

namespace TransitiveOperators

/-- A nonempty compact set is moved by an affine map into `closedBall (-1) 1` with `0` in the
image. -/
theorem exists_affine_normalize {K : Set ℂ} (hK : IsCompact K) (hK₀ : K.Nonempty) :
    ∃ a b : ℂ, a ≠ 0 ∧ (fun z => a * z + b) '' K ⊆ Metric.closedBall (-1) 1 ∧
      (0 : ℂ) ∈ (fun z => a * z + b) '' K := by
  sorry

theorem nontrivial_funLp (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤) : Nontrivial (FunLp p) := by
  sorry

/-- **Prescribed spectra on `L^p[0,1]`** (§7, function-space case). -/
theorem spectraOfTransitiveAreContinua_funLp (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤) :
    SpectraOfTransitiveAreContinua (FunLp p) := by
  sorry

end TransitiveOperators
