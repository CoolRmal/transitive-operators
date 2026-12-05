module

public import TransitiveOperators.Tower.Step
public import TransitiveOperators.FunLp.Embedding

/-!
# Ordinary steps in coordinates, and binary splitting trees

For a binary splitting `ch : ι × Fin 2 ↪ ι'` (every coordinate of `ι` has two children in `ι'`;
the other coordinates of `ι'` are new roots), `coordStep p hp ch` is the ordinary step
`ℓ^p(ι') = ℓ^p(ι) ⊕_p ℓ^p(roots) ⊕_p ℓ^p(ι)` whose first and last components are read off the
first and the second children. Its embedding `J` is `treeJ` (`coordStep_J`).

A `BinTree` is a sequence of binary splittings. It is a `SplitTree`, so its levels embed densely
into `L^p[0,1]` (`FunLp/Embedding.lean`), and it is a `StepTower`, with the same embeddings
(`BinTree.stepTower_J`). This is how the construction of §7 produces a tower inside `L^p[0,1]`.
-/

@[expose] public section

noncomputable section

open scoped ENNReal

namespace TransitiveOperators

/-- The new roots of a binary splitting: the coordinates that are not children. -/
abbrev Roots {ι ι' : Type*} (ch : ι × Fin 2 ↪ ι') : Type _ := {i' : ι' // i' ∉ Set.range ch}

/-- The ordinary step in coordinates: `u = x ∘ ch (·, 0)`, `c = x` on the roots and
`v = x ∘ ch (·, 1)`. -/
def coordStep (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤) {ι ι' : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype ι'] [DecidableEq ι'] (ch : ι × Fin 2 ↪ ι') :
    OrdStep p (FinLp p ι) (FinLp p (Roots ch)) (FinLp p ι') := by
  sorry

section coordStep

variable (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤) {ι ι' : Type*} [Fintype ι] [DecidableEq ι]
  [Fintype ι'] [DecidableEq ι'] (ch : ι × Fin 2 ↪ ι')

theorem coordStep_fst (x : FinLp p ι') (i : ι) : (coordStep p hp ch).fst x i = x (ch (i, 0)) := by
  sorry

theorem coordStep_mid (x : FinLp p ι') (r : Roots ch) : (coordStep p hp ch).mid x r = x r.1 := by
  sorry

theorem coordStep_lst (x : FinLp p ι') (i : ι) : (coordStep p hp ch).lst x i = x (ch (i, 1)) := by
  sorry

theorem coordStep_J : (coordStep p hp ch).J = treeJIsometry p hp two_pos ch := by
  sorry

end coordStep

/-- A sequence of binary splittings: the coordinates of the towers of §3 and §7. -/
structure BinTree where
  /-- the coordinates of level `m` -/
  ι : ℕ → Type
  [fintype : ∀ m, Fintype (ι m)]
  [decEq : ∀ m, DecidableEq (ι m)]
  /-- the two children of the coordinates of level `m` -/
  ch : ∀ m, ι m × Fin 2 ↪ ι (m + 1)
  nonempty : Nonempty (ι 0)
  /-- every step creates a new root -/
  roots : ∀ m, ∃ i : ι (m + 1), i ∉ Set.range (ch m)

attribute [instance] BinTree.fintype BinTree.decEq

namespace BinTree

variable (𝔅 : BinTree)

/-- A binary splitting tree is a splitting tree with two children at every step. -/
def toSplitTree : SplitTree where
  ι := 𝔅.ι
  k _ := 2
  k_pos _ := two_pos
  ch := 𝔅.ch
  nonempty := 𝔅.nonempty
  roots := 𝔅.roots
  splits N := ⟨N, le_rfl, le_rfl⟩

variable (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤)

/-- The tower of ordinary steps in the coordinates of a binary splitting tree. -/
def stepTower : StepTower p where
  E m := FinLp p (𝔅.ι m)
  M m := FinLp p (Roots (𝔅.ch m))
  step m := coordStep p hp (𝔅.ch m)

theorem stepTower_J : (𝔅.stepTower p hp).J = 𝔅.toSplitTree.J p hp := by
  sorry

/-- The levels of a binary splitting tree embed compatibly, isometrically and densely into
`L^p[0,1]`. -/
theorem exists_towerEmbedding :
    Nonempty (TowerEmbedding (𝔅.stepTower p hp).J (FunLp p)) := by
  sorry

end BinTree

end TransitiveOperators
