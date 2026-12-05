module

public import TransitiveOperators.Statement
public import TransitiveOperators.Tower.Extend
public import TransitiveOperators.Tower.Coord
public import TransitiveOperators.FunLp.Density

/-!
# The finite levels of a splitting tree sit densely in `L^p[0,1]`

Section 3 of the manuscript ("The limit of the finite spaces"): every scalar coordinate present
initially, or born later as a new root, starts a tree; at step `m` every coordinate is replaced
by its `k m` children, with coefficients multiplied by `(k m)^{-1/p}` (`treeJ`). Partition
`[0,1]` up to null sets into countably many intervals of positive length, one per root, and
represent a coordinate by the indicator of its descendant interval divided by the `p`-th root of
its length; the children of a coordinate are the `k m` equal consecutive parts of its interval.
Then the level embeddings are isometries into `L^p[0,1]` compatible with `treeJ`, and the union of
their ranges is dense, because every root interval is split into ever finer equal parts
(infinitely many steps have `k m ≥ 2`) and the root intervals exhaust `[0,1]`.

`SplitTree` records the combinatorial data; `SplitTree.exists_towerEmbedding` is the statement.
Measure theory enters the project only here. The intervals are built in
`TransitiveOperators.FunLp.Intervals` (`TreeInterval.intv`), the level embeddings in
`TransitiveOperators.FunLp.Levels` (`TreeInterval.levelEmb`) and their density in
`TransitiveOperators.FunLp.Density` (`TreeInterval.dense_levelEmb`).
-/

@[expose] public section

noncomputable section

open scoped ENNReal

namespace TransitiveOperators

/-- Combinatorial data of a tower of finite `ℓ^p` spaces in which, at step `m`, every coordinate
of level `m` has `k m` children at level `m + 1` (via `ch m`), and the remaining coordinates of
level `m + 1` are new roots. -/
structure SplitTree where
  /-- the coordinates of level `m` -/
  ι : ℕ → Type
  [fintype : ∀ m, Fintype (ι m)]
  [decEq : ∀ m, DecidableEq (ι m)]
  /-- the number of children at step `m` -/
  k : ℕ → ℕ
  k_pos : ∀ m, 0 < k m
  /-- the children of the coordinates of level `m` -/
  ch : ∀ m, ι m × Fin (k m) ↪ ι (m + 1)
  nonempty : Nonempty (ι 0)
  /-- every step creates a new root -/
  roots : ∀ m, ∃ i : ι (m + 1), i ∉ Set.range (ch m)
  /-- infinitely many steps split every coordinate -/
  splits : ∀ N, ∃ m, N ≤ m ∧ 2 ≤ k m

attribute [instance] SplitTree.fintype SplitTree.decEq

namespace SplitTree

variable (𝔗 : SplitTree) (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤)

/-- The embedding of level `m` into level `m + 1`. -/
def J (m : ℕ) : FinLp p (𝔗.ι m) →ₗᵢ[ℂ] FinLp p (𝔗.ι (m + 1)) :=
  treeJIsometry p hp (𝔗.k_pos m) (𝔗.ch m)

/-- The finite levels of a splitting tree embed compatibly, isometrically and densely into
`L^p[0,1]`. -/
theorem exists_towerEmbedding : Nonempty (TowerEmbedding (𝔗.J p hp) (FunLp p)) :=
  ⟨{ ι := TreeInterval.levelEmb 𝔗.ch p hp
     ι_J := fun m x ↦ TreeInterval.levelEmb_treeJ 𝔗.ch p hp (𝔗.k_pos m) x
     dense := TreeInterval.dense_levelEmb 𝔗.ch p 𝔗.nonempty 𝔗.k_pos 𝔗.roots 𝔗.splits hp }⟩

end SplitTree

end TransitiveOperators
