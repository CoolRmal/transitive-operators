module

public import Mathlib

/-!
# The interpolation lemma

Manuscript §4, l. 674–715 (statement l. 674–682, proof l. 684–715), used with `k = 2d - 1` in
§4 and with `k = 4d - 1` in §7 (l. 1279–1282).

**Statement.** Let `S` be a cyclic nilpotent on a finite-dimensional space `E` and
`I(S) = {f(S) : f(0) = 0}`. If `H : E → E` is Lipschitz with bounded support, its closed
support avoids `ran S^{k+1}` and its values lie in `ran S^{2k+1}`, then for every `η > 0`
there is a Lipschitz, boundedly supported multiplier field `P : E → I(S)` with
`sup ‖P(z) z - H(z)‖ ≤ η` and `Lip(z ↦ P(z) z - H(z)) ≤ η`.

The manuscript states the error as `sup ‖E‖_X + Lip_Y(E) < η` for the two norms of a level;
since all norms of a finite-dimensional space are equivalent, the one-norm statement here
implies it (apply it with `η / C` for the equivalence constant `C`).

**Proof sketch** (l. 684–715). Identify `E` with `R = ℂ[s]/(s^n)` by a cyclic vector, so that
`S` is multiplication by `s`, `I(S) = s R`, `ran S^j = s^j R`, and `ord z` (lowest nonzero
degree) is `≤ k` iff `z ∉ ran S^{k+1}`. Induction on `k`.
*`k = 0`*: on the support `z` is a unit; `P(z) = H(z) z^{-1} ∈ s R` (extended by `0`) is exact,
and Lipschitz because inversion is Lipschitz on compact sets of units and `H` vanishes off its
support.
*`k ≥ 1`*: write `z = w + v` (degrees `< k` and `≥ k`), `v = s^k h`, `H = s^{2k} D₀`,
`D₀ ∈ s R`. Where `w = 0` the constant coefficient of `h` is nonzero; choose `r₀, c₀ > 0` with
`|h₀| ≥ c₀` on the support where `‖w‖ ≤ 2 r₀`, and a compactly supported Lipschitz `L` with
values in `s R` and `L(z) v² = H(z)` there (cut `D₀ h^{-2}` off in `|h₀|`). For `0 < r < r₀` and
the radial cutoff `χ_r(w)` (`1` on `‖w‖ ≤ r`, `0` on `‖w‖ ≥ 2 r`), the multiplier
`χ_r(w) L(z) (v - w)` gives `χ_r H - χ_r L w²`, an error with sup `O(r²)` and Lipschitz constant
`O(r)`; the rest `(1 - χ_r) H` is supported where `‖w‖ ≥ r`, i.e. `ord z ≤ k - 1`, and takes
values in `s^{2k+1} R ⊆ s^{2(k-1)+1} R`, so the induction hypothesis applies to it.
-/

@[expose] public section

noncomputable section

open Polynomial
open scoped NNReal

namespace TransitiveOperators

/-- **The interpolation lemma** (manuscript l. 674–715). -/
theorem exists_interpolation {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] {S : E →L[ℂ] E} (hS : IsNilpotent S)
    (hcyc : ∃ e : E, Submodule.span ℂ (Set.range fun j : ℕ => (S ^ j) e) = ⊤) (k : ℕ)
    {H : E → E} {LH : ℝ≥0} (hH : LipschitzWith LH H) {R : ℝ} (hR : ∀ z, R ≤ ‖z‖ → H z = 0)
    (havoid : ∀ z ∈ tsupport H, z ∉ LinearMap.range ((S ^ (k + 1) : E →L[ℂ] E) : E →ₗ[ℂ] E))
    (hval : ∀ z, H z ∈ LinearMap.range ((S ^ (2 * k + 1) : E →L[ℂ] E) : E →ₗ[ℂ] E))
    {η : ℝ} (hη : 0 < η) :
    ∃ P : E → (E →L[ℂ] E), (∀ z, ∃ f : ℂ[X], f.coeff 0 = 0 ∧ P z = aeval S f) ∧
      (∃ LP : ℝ≥0, LipschitzWith LP P) ∧ (∃ R' : ℝ, ∀ z, R' ≤ ‖z‖ → P z = 0) ∧
      (∀ z, ‖P z z - H z‖ ≤ η) ∧ LipschitzWith (Real.toNNReal η) fun z => P z z - H z := by
  sorry

end TransitiveOperators
