module

public import Mathlib

/-!
# Lemma 7A: matching Taylor coefficients while staying small on `K`

Section 7 of the manuscript normalizes a nonempty compact connected `K` so that
`0 ∈ K ⊆ {z : |1 + z| ≤ 1}`. Then `h(z) = 1 + z/2` satisfies `|h| ≤ 1` on `K` with equality only
at `0`, so `z^k h(z)^N → 0` uniformly on `K` for `k ≥ 1`. Correcting the coefficients of `z, …,
z^{d-1}` one at a time by terms `c z^k h^N` gives, for every polynomial `p` with `p(0) = 0`, a
polynomial `q` with `z^d ∣ q - p` and `sup_K |q| < η`. Since `q - p` is divisible by `z^d`, `q`
acts like `p` on every nilpotent matrix of order at most `d`.
-/

@[expose] public section

noncomputable section

open Polynomial

namespace TransitiveOperators

/-- **Lemma 7A** of the manuscript. -/
theorem exists_X_pow_dvd_sub_forall_norm_eval_lt {K : Set ℂ} (hK : IsCompact K)
    (hK1 : K ⊆ Metric.closedBall (-1) 1) (p : ℂ[X]) (hp : p.coeff 0 = 0) (d : ℕ) {η : ℝ}
    (hη : 0 < η) :
    ∃ q : ℂ[X], X ^ d ∣ q - p ∧ q.coeff 0 = 0 ∧ ∀ z ∈ K, ‖q.eval z‖ < η := by
  sorry

end TransitiveOperators
