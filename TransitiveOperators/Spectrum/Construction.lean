module

public import TransitiveOperators.Spectrum.Record
public import TransitiveOperators.Spectrum.StepLemmas
public import TransitiveOperators.Path.PathLemma
public import TransitiveOperators.Tower.CoordStep

/-!
# The recursion of §7 on `L^p` towers

For a compact connected `K` with `0 ∈ K ⊆ closedBall (-1) 1` the recursion produces a
`SpecRecord p K` on the coordinates of a binary splitting tree, so that the tower embeds densely
into `L^p[0,1]` (`BinTree.exists_towerEmbedding`). With
`SpecRecord.exists_isTransitive_spectrum_eq` this gives transitive operators on `L^p[0,1]` with
spectrum `K`.

## The recursion

Level `m` is `ℓ^p` on `d m` coordinates with a cyclic nilpotent matrix `T m`
(`t m = matOp p (T m)`); level `0` is one coordinate with `T 0 = 0`. Fixed in advance: `ε n = (1/2)^n`,
`γ m = min 1 (ε m / 2)`, the bound `5` for all `‖t m‖` and `‖V m‖` (`‖z‖ ≤ 2` on `K`), and the
invariant `‖t m‖ ≤ 5 - (1/2)^m`. Step `m` (from level `m` to level `m + 1`) chooses, in order:

1. *Lemma 7A data for `t m`* (`exists_modFamily` with `δ` small against
   `A m = C · 3 · max_{n<m} Mbd n`): the polynomials `q`, the radius `ρ'`, and from them
   `Λ m ≥ max_i lipConst (q i) 6 · A m`; `B m = max (∑_{j<d} 5^j (m+1)^{j+1}) (2 (m+1))`
   (`isUnit_sub_of_pow_eq_zero`, `|w| ≥ 1/(m+1)` on the zones as `0 ∈ K`); and
   `r m = min (γ m / Λ m) (1 / (2 B m))`.
2. *The middle block*: `exists_pathNilpotent` with `κ + η ≤ 2/(m+1)`, `ρ ≤ min (1/(m+1))` of all
   radii `ρ'` requested so far, `4 η < 1/(m+1)`, `η` below all requests `1 / (2 A j)`, the
   family containing all `q` requested so far (degree and coefficient bounds), and size
   `L ≥ 2 d m`. The middle action `V m` is `U` on lists `1` and `3` and `0` on the rest of
   lists `0` and `2` (the middle coordinates of `Fin 4 × Fin L`).
3. *The coupling*: `lemma2A_op` with `t = T m`, `V₁ = V₂ = U`,
   `θ (m+1) = (1/2)^(m+2) · min 1 (min_{i ≤ m} r i)` and
   `η (m+1) = (1/2)^(m+2) · min 1 (min_{n < m} ε n / (6 Mbd n + 1))`, giving `T (m+1)` on
   `Fin 4 × Fin L` (reindexed to `Fin (4 L)`); the children of coordinate `i` are its places in
   the first slot (list `0`) and in the last slot (list `2`).
4. *The new target family*: `OrdStep.exists_intro_bound` with `ε m / 4` gives `Mbd m`.

All requests of a step concern later steps only through finitely many numbers (minima of the
radii, `r` and `ε n / (6 Mbd n + 1)`, maxima of the `Mbd n`, the polynomial family), so the
state of the recursion is level `m` together with these numbers. The fields of the record then
follow: `inc`, `lift` from `lemma2A_op`; `intro` from step 4; `res_t` from step 1; `res_V`, `eig`
and the bound on `V` from the path lemma; `mod` from step 1 and the polynomial bound of every
later path lemma.
-/

@[expose] public section

noncomputable section

open Polynomial
open scoped ENNReal

namespace TransitiveOperators

/-- **The recursion of §7.** For compact connected `K` with `0 ∈ K ⊆ closedBall (-1) 1` there is
a record on a tower that embeds densely into `L^p[0,1]`. -/
theorem exists_specRecord_funLp (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤) {K : Set ℂ}
    (hK : IsCompact K) (hKc : IsConnected K) (h0 : 0 ∈ K)
    (hK1 : K ⊆ Metric.closedBall (-1) 1) :
    ∃ 𝔯 : SpecRecord p K, Nonempty (TowerEmbedding 𝔯.J (FunLp p)) := by
  sorry

end TransitiveOperators
