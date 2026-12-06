module

public import TransitiveOperators.Analysis.Lavrentiev

/-!
# Polynomial approximation of inverse branches on stars (§12)

The analytic input of `exists_comp_near_id` (`Polynomial/Star.lean`): if a polynomial `f` with
`f(0) = 0` is injective on a star `K`, then `r(f(z))` approximates `z` uniformly on `K` for some
polynomial `r` with `r(0) = 0`.

The image `K' = f(K)` is compact, `f` restricted to `K` is a homeomorphism onto `K'` with inverse
`g`, and `K'` has measure zero (a differentiable image of a null set). For `ζ ∉ K'` the function
`z ↦ f(z) - ζ` has a continuous logarithm on the star-shaped set `K`, so `w ↦ w - ζ` has one on
`K'` (compose with `g`). Lavrentiev's theorem for null sets (`Lavrentiev.polyClosure_eq_top`)
gives polynomials `p` close to `g` on `K'`, and `r = p - p(0)` works because `g(0) = 0`.

The results are stated for any compact null set which is star-shaped with respect to `0`
(`exists_comp_near_id_of_starShaped`) and for the stars of `Polynomial/Star.lean`, written out
with an arbitrary ratio `ω` (`exists_comp_near_id_of_rays`).
-/

@[expose] public section

noncomputable section

open Complex Set Metric MeasureTheory Polynomial

namespace TransitiveOperators

/-- **Inverse branches on star-shaped null sets.** If `f(0) = 0` and `f` is injective on a compact
null set `K` which is star-shaped with respect to `0`, then for every `ε > 0` some polynomial `r`
with `r(0) = 0` satisfies `‖r(f(z)) - z‖ < ε` on `K`. -/
theorem exists_comp_near_id_of_starShaped {K : Set ℂ} (hK : IsCompact K) (h0 : 0 ∈ K)
    (hstar : ∀ z ∈ K, ∀ t : ℝ, 0 ≤ t → t ≤ 1 → (t : ℂ) * z ∈ K) (hvol : volume K = 0)
    {f : ℂ[X]} (hf0 : f.coeff 0 = 0) (hinj : Set.InjOn (fun z => f.eval z) K) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ r : ℂ[X], r.coeff 0 = 0 ∧ ∀ z ∈ K, ‖(r.comp f).eval z - z‖ < ε := by
  sorry

/-- **Inverse branches on stars**: `exists_comp_near_id` of `Polynomial/Star.lean`, with the
star `⋃_{k < q} ω^k e^{iθ} [0, h]` written out for an arbitrary `ω`. -/
theorem exists_comp_near_id_of_rays {q : ℕ} (hq : 0 < q) {θ h : ℝ} (hh : 0 < h) {ω : ℂ}
    {f : ℂ[X]} (hf0 : f.coeff 0 = 0)
    (hinj : Set.InjOn (fun z => f.eval z)
      {z | ∃ k < q, ∃ s ∈ Set.Icc (0 : ℝ) h, z = (s : ℂ) * Complex.exp (θ * Complex.I) * ω ^ k})
    {ε : ℝ} (hε : 0 < ε) :
    ∃ r : ℂ[X], r.coeff 0 = 0 ∧ ∀ z ∈ {z | ∃ k < q, ∃ s ∈ Set.Icc (0 : ℝ) h,
      z = (s : ℂ) * Complex.exp (θ * Complex.I) * ω ^ k}, ‖(r.comp f).eval z - z‖ < ε := by
  sorry

end TransitiveOperators
