module

public import TransitiveOperators.Inversion.PowBound
public import TransitiveOperators.Path.BlockForm

/-!
# Finite correction of inverse moments (Lemma `cyclic-correction` of §8)

Let `0 < r < s < 1` and let `(a_k)_{k ≥ 0}` be a sequence (the manuscript's `a_{k+1}`) with
`∑ s^(k+1) |a_k| < ∞`. On an arbitrarily large finite `ℓ^p` space (`1 ≤ p ≤ ∞`) there are a
nilpotent `U`, a unit vector `e₀` and a functional `g` with `g e₀ = 0`,
`‖g‖ ≤ ∑ r^(k+1) |a_k|` and `∑_k s^(k+1) |a_k + g((1+U)^{-(k+1)} e₀)| ≤ ε`, where `B = 1 + U`
is close to a model `C ⊕ (1 + D)`:

* `C` is the weighted cyclic shift on `M` coordinates with `N` weights `r` and `M - N` weights
  `r^{-N/(M-N)}` (product `1`, so `C^M = 1`); `g(C^{-(k+1)} e₀) = -a_k` for `k < N` and the
  sequence is `M`-periodic, so the moment sum for the model is at most the tail of `a` plus
  `s^M/(1 - s^M) ∑ s^(k+1) |a_k|`; `‖C^{-i}‖ ≤ r^{-N}` (products of consecutive inverse
  weights);
* `C = W diag(ζ) W⁻¹` with `ζ` the `M`-th roots of unity (a Vandermonde matrix); the block form
  of the path lemma (`exists_blockForm`, with `K` the circle `|z + 1| = 1` and `ν = ζ - 1`)
  gives a nilpotent `δ'`-close to `diag(ζ - 1) ⊕ D`, `D` a block model of width `ε'`, and
  conjugation by `W ⊕ 1` gives `U`;
* `1 + D` is bounded above by `1 + ε'` and below by `1 - ε'` (blocks `(1 + λ) + E` with
  `|1 + λ| = 1`), so `‖B₀^{-i}‖ ≤ max (1, r^{-N}) (1 - ε')^{-i}`, and
  `exists_inverse_moment_perturb` passes the moment estimate from `B₀` to `B`;
* `‖B‖ ≤ 1 + δ`, `‖B y‖ ≥ (r - δ) ‖y‖`, and the columns of `W` give approximate eigenvectors
  of `B` for every point of the unit circle (the roots of unity are `2π/M`-dense).
-/

@[expose] public section

noncomputable section

open scoped ENNReal

namespace TransitiveOperators

/-- **Finite correction of inverse moments.** -/
theorem exists_correction (p : ℝ≥0∞) [Fact (1 ≤ p)] {r s : ℝ} (hr : 0 < r) (hrs : r < s)
    (hs : s < 1) {δ ε κ : ℝ} (hδ : 0 < δ) (hε : 0 < ε) (hκ : 0 < κ) (a : ℕ → ℂ)
    (ha : Summable fun k => s ^ (k + 1) * ‖a k‖) (L₀ : ℕ) :
    ∃ (L : ℕ) (U : FinLp p (Fin L) →L[ℂ] FinLp p (Fin L)) (e₀ : FinLp p (Fin L))
      (g : FinLp p (Fin L) →L[ℂ] ℂ),
      L₀ ≤ L ∧ IsNilpotent U ∧ ‖e₀‖ = 1 ∧ g e₀ = 0 ∧ ‖g‖ ≤ ∑' k, r ^ (k + 1) * ‖a k‖ ∧
      ‖1 + U‖ ≤ 1 + δ ∧ (∀ y, (r - δ) * ‖y‖ ≤ ‖(1 + U) y‖) ∧
      (∀ ν : ℂ, ‖ν‖ = 1 → ∃ c : FinLp p (Fin L), ‖c‖ = 1 ∧ ‖(1 + U) c - ν • c‖ ≤ κ) ∧
      ∀ n : ℕ, ∑ k ∈ Finset.range n,
        s ^ (k + 1) * ‖a k + g ((Ring.inverse (1 + U) ^ (k + 1)) e₀)‖ ≤ ε := by
  sorry

end TransitiveOperators
