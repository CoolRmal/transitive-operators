module

public import TransitiveOperators.Analysis.LavrentievPole
public import TransitiveOperators.Analysis.LavrentievPompeiu

/-!
# Lavrentiev's theorem for compact sets of measure zero (Hartogs–Rosenthal + Runge)

Let `K ⊆ ℂ` be compact of Lebesgue measure zero such that every `ζ ∉ K` is a good pole
(`w ↦ (ζ - w)⁻¹` is a uniform limit of polynomials on `K`). Then every continuous function on `K`
is a uniform limit of polynomials (`polyClosure_eq_top_of_goodPole`). With `goodPole_of_logs`
this gives `polyClosure_eq_top`: it suffices that `w ↦ w - ζ` has a continuous logarithm on `K`
for every `ζ ∉ K`.

By Stone–Weierstrass it suffices to approximate `conj`. Take `G = χ₀ · conj` with a smooth bump
`χ₀ = 1` near `K`, so that `G ∈ C¹_c` and `G = conj` on `K`. By the polar Cauchy–Pompeiu formula,
for `w ∈ K`, `-π conj w = ∫ H_w` with `H_w(r, θ) = ∂̄G(w + r e^{iθ}) e^{-iθ}`. Split
`H_w = χ H_w + (1 - χ) H_w` with a cutoff `χ` equal to `1` on the `η`-neighbourhood of `K` and
`0` off its `2η`-neighbourhood:

* the near part is at most `M (2πρ + (1/ρ) ∫ χ)` for every `ρ > 0`, and `∫ χ` is at most the area
  of the `2η`-neighbourhood of `K`, which tends to `0` with `η` since `K` is null;
* the far part is `∫ (1 - χ(ζ)) ∂̄G(ζ) (ζ - w)⁻¹ dA(ζ)`, the value at `w` of a Bochner integral in
  `C(K, ℂ)` of a continuous compactly supported function with values in the closed subspace
  `P(K)`; hence it is the restriction to `K` of an element of `P(K)`.
-/

@[expose] public section

noncomputable section

open Complex Set Metric MeasureTheory Filter Topology

namespace TransitiveOperators.Lavrentiev

variable {K : Set ℂ}

/-- If `conj` lies in `P(K)`, then `P(K)` is everything (Stone–Weierstrass). -/
theorem polyClosure_eq_top_of_conj_mem [CompactSpace K]
    (h : star (ContinuousMap.restrict K (ContinuousMap.id ℂ)) ∈ polyClosure K) :
    polyClosure K = ⊤ := by
  sorry

/-- **Hartogs–Rosenthal**: on a compact null set all of whose complementary points are good poles,
`conj` is a uniform limit of polynomials. -/
theorem conj_mem_polyClosure [CompactSpace K] (hvol : volume K = 0)
    (hpole : ∀ ζ ∉ K, GoodPole K ζ) :
    star (ContinuousMap.restrict K (ContinuousMap.id ℂ)) ∈ polyClosure K := by
  sorry

/-- **Lavrentiev's theorem** for compact null sets along which every `w - ζ`, `ζ ∉ K`, has a
continuous logarithm: polynomials are dense in `C(K, ℂ)`. -/
theorem polyClosure_eq_top [CompactSpace K] (hvol : volume K = 0)
    (hlog : ∀ ζ ∉ K, ∃ L : ℂ → ℂ, ContinuousOn L K ∧ ∀ w ∈ K, exp (L w) = w - ζ) :
    polyClosure K = ⊤ :=
  polyClosure_eq_top_of_conj_mem (conj_mem_polyClosure hvol (goodPole_of_logs hlog))

end TransitiveOperators.Lavrentiev
