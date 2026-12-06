module

public import TransitiveOperators.Analysis.LavrentievLog

/-!
# Pushing poles (Runge)

For a compact set `K ⊆ ℂ`, `polyClosure K` is the uniform closure `P(K)` of the polynomial
functions in `C(K, ℂ)`, and `GoodPole K ζ` says that `w ↦ (ζ - w)⁻¹` belongs to `P(K)`.

* `goodPole_of_mul_eq`: if `a, x ∈ P(K)`, `‖x‖ < 1` and `a(w) (ζ - w) = 1 - x(w)` on `K`, then
  `(ζ - w)⁻¹ = a(w) ∑ x(w)ⁿ` and `ζ` is a good pole (`P(K)` is a closed subalgebra).
* `goodPole_of_norm_lt`: points beyond `sup_K |w|` are good poles (geometric series in `w / ζ`).
* `GoodPole.of_lt_infDist`: if `ζ₀` is a good pole and `|ζ - ζ₀| < dist(ζ₀, K)`, so is `ζ`
  (geometric series in `(ζ₀ - ζ) / (ζ₀ - w)`).
* `goodPole_of_logs`: if `w ↦ w - ζ` has a continuous logarithm on `K` for every `ζ ∉ K`, then
  every `ζ ∉ K` is a good pole. The bad poles form a bounded set whose frontier lies in `K`, which
  `false_of_log_of_frontier_subset` rules out; this replaces the connectedness of `ℂ \ K`.
-/

@[expose] public section

noncomputable section

open Complex Set Metric Filter Topology

namespace TransitiveOperators.Lavrentiev

/-- The uniform closure `P(K)` of the polynomial functions on `K`. -/
abbrev polyClosure (K : Set ℂ) [CompactSpace K] : Subalgebra ℂ C(K, ℂ) :=
  (polynomialFunctions K).topologicalClosure

/-- `ζ` is a good pole for `K`: the function `w ↦ (ζ - w)⁻¹` on `K` belongs to `P(K)`. -/
def GoodPole (K : Set ℂ) [CompactSpace K] (ζ : ℂ) : Prop :=
  ∃ F ∈ polyClosure K, ∀ w : K, F w = (ζ - w)⁻¹

variable {K : Set ℂ}

/-- The geometric series criterion for good poles. -/
theorem goodPole_of_mul_eq [CompactSpace K] {ζ : ℂ} {a x : C(K, ℂ)} (ha : a ∈ polyClosure K)
    (hx : x ∈ polyClosure K) (hxn : ‖x‖ < 1) (hax : ∀ w : K, a w * (ζ - w) = 1 - x w) :
    GoodPole K ζ := by
  sorry

/-- Points beyond `sup_K |w|` are good poles. -/
theorem goodPole_of_norm_lt [CompactSpace K] {R : ℝ} (hR0 : 0 ≤ R) (hR : ∀ w ∈ K, ‖w‖ ≤ R)
    {ζ : ℂ} (hζ : R < ‖ζ‖) : GoodPole K ζ := by
  sorry

/-- **Pushing a pole**: a point closer to a good pole `ζ₀` than `ζ₀` is to `K` is a good pole. -/
theorem GoodPole.of_lt_infDist [CompactSpace K] {ζ₀ ζ : ℂ} (h : GoodPole K ζ₀)
    (hζ : ‖ζ - ζ₀‖ < infDist ζ₀ K) : GoodPole K ζ := by
  sorry

/-- **Runge's theorem for trees**: if `w ↦ w - ζ` has a continuous logarithm on the compact set
`K` for every `ζ ∉ K`, then every `ζ ∉ K` is a good pole. -/
theorem goodPole_of_logs [CompactSpace K]
    (hlog : ∀ ζ ∉ K, ∃ L : ℂ → ℂ, ContinuousOn L K ∧ ∀ w ∈ K, exp (L w) = w - ζ) :
    ∀ ζ ∉ K, GoodPole K ζ := by
  sorry

end TransitiveOperators.Lavrentiev
