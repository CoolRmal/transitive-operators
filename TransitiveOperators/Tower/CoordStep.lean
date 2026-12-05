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

/-- The coordinates of the next level are the children and the new roots. -/
def splitEquiv {ι ι' : Type*} (ch : ι × Fin 2 ↪ ι') : (ι × Fin 2) ⊕ Roots ch ≃ ι' :=
  (Equiv.sumCongr (Equiv.ofInjective ch ch.injective) (Equiv.refl _)).trans
    (@Equiv.sumCompl ι' (· ∈ Set.range ch) (Classical.decPred _))

theorem splitEquiv_inl {ι ι' : Type*} (ch : ι × Fin 2 ↪ ι') (q : ι × Fin 2) :
    splitEquiv ch (Sum.inl q) = ch q :=
  rfl

theorem splitEquiv_inr {ι ι' : Type*} (ch : ι × Fin 2 ↪ ι') (r : Roots ch) :
    splitEquiv ch (Sum.inr r) = r.1 :=
  rfl

/-- The coordinates `(x ∘ ch (·, 0), x on the roots, x ∘ ch (·, 1))` of a vector `x` of the next
level. -/
def coordEquiv (p : ℝ≥0∞) {ι ι' : Type*} (ch : ι × Fin 2 ↪ ι') :
    FinLp p ι' ≃ₗ[ℂ] FinLp p ι × FinLp p (Roots ch) × FinLp p ι where
  toFun x := (WithLp.toLp p fun i => x (ch (i, 0)), WithLp.toLp p fun r => x r.1,
    WithLp.toLp p fun i => x (ch (i, 1)))
  invFun y := WithLp.toLp p fun i' =>
    Sum.elim (fun q : ι × Fin 2 => if q.2 = 0 then y.1 q.1 else y.2.2 q.1) (fun r => y.2.1 r)
      ((splitEquiv ch).symm i')
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv x := by
    ext i'
    obtain ⟨s, rfl⟩ := (splitEquiv ch).surjective i'
    simp only [Equiv.symm_apply_apply]
    rcases s with ⟨i, j⟩ | r
    · fin_cases j <;> rfl
    · rfl
  right_inv y := by
    have h0 : ∀ i, (splitEquiv ch).symm (ch (i, 0)) = Sum.inl (i, 0) := fun i =>
      (splitEquiv ch).symm_apply_eq.mpr rfl
    have h1 : ∀ i, (splitEquiv ch).symm (ch (i, 1)) = Sum.inl (i, 1) := fun i =>
      (splitEquiv ch).symm_apply_eq.mpr rfl
    have hr : ∀ r : Roots ch, (splitEquiv ch).symm r.1 = Sum.inr r := fun r =>
      (splitEquiv ch).symm_apply_eq.mpr rfl
    ext i <;> simp [h0, h1, hr]

/-- `‖x‖^p = Σ ‖x i‖^p` in a finite `ℓ^p` space, `0 < p < ∞`. -/
theorem norm_rpow_eq_sum_finLp {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤) {κ : Type*} [Fintype κ]
    (x : FinLp p κ) : ‖x‖ ^ p.toReal = ∑ k, ‖x k‖ ^ p.toReal := by
  have ht : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hp
  rw [PiLp.norm_eq_sum ht, ← Real.rpow_mul (Finset.sum_nonneg fun _ _ => by positivity),
    one_div_mul_cancel ht.ne', Real.rpow_one]

/-- The ordinary step in coordinates: `u = x ∘ ch (·, 0)`, `c = x` on the roots and
`v = x ∘ ch (·, 1)`. -/
def coordStep (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤) {ι ι' : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype ι'] [DecidableEq ι'] (ch : ι × Fin 2 ↪ ι') :
    OrdStep p (FinLp p ι) (FinLp p (Roots ch)) (FinLp p ι') where
  equiv := coordEquiv p ch
  norm_rpow z := by
    simp only [norm_rpow_eq_sum_finLp hp]
    rw [← (splitEquiv ch).sum_comp, Fintype.sum_sum_type, Fintype.sum_prod_type]
    simp only [splitEquiv_inl, splitEquiv_inr, Fin.sum_univ_two, Finset.sum_add_distrib]
    change _ = ∑ i, ‖z (ch (i, 0))‖ ^ p.toReal + ∑ r : Roots ch, ‖z r.1‖ ^ p.toReal +
      ∑ i, ‖z (ch (i, 1))‖ ^ p.toReal
    ring

section coordStep

variable (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤) {ι ι' : Type*} [Fintype ι] [DecidableEq ι]
  [Fintype ι'] [DecidableEq ι'] (ch : ι × Fin 2 ↪ ι')

theorem coordStep_fst (x : FinLp p ι') (i : ι) : (coordStep p hp ch).fst x i = x (ch (i, 0)) :=
  rfl

theorem coordStep_mid (x : FinLp p ι') (r : Roots ch) : (coordStep p hp ch).mid x r = x r.1 :=
  rfl

theorem coordStep_lst (x : FinLp p ι') (i : ι) : (coordStep p hp ch).lst x i = x (ch (i, 1)) :=
  rfl

theorem coordStep_J : (coordStep p hp ch).J = treeJIsometry p hp two_pos ch := by
  set S := coordStep p hp ch
  have ha : ((scale p : ℝ) : ℂ) = (((2 : ℕ) : ℝ) ^ (-(1 / p.toReal)) : ℝ) := by
    rw [scale, Nat.cast_ofNat]
  ext x i'
  change S.J x i' = treeJ p ch x i'
  by_cases hi : i' ∈ Set.range ch
  · obtain ⟨⟨c, j⟩, rfl⟩ := hi
    rw [treeJ_apply_ch, ← ha]
    fin_cases j
    · change S.fst (S.J x) c = _
      rw [OrdStep.J_apply, OrdStep.fst_tri]
      rfl
    · change S.lst (S.J x) c = _
      rw [OrdStep.J_apply, OrdStep.lst_tri]
      rfl
  · rw [treeJ_apply_of_not_mem p ch x hi]
    change S.mid (S.J x) ⟨i', hi⟩ = 0
    rw [OrdStep.J_apply, OrdStep.mid_tri]
    rfl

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
  funext m
  exact coordStep_J p hp (𝔅.ch m)

/-- The levels of a binary splitting tree embed compatibly, isometrically and densely into
`L^p[0,1]`. -/
theorem exists_towerEmbedding :
    Nonempty (TowerEmbedding (𝔅.stepTower p hp).J (FunLp p)) := by
  obtain ⟨e⟩ := 𝔅.toSplitTree.exists_towerEmbedding p hp
  refine ⟨{ ι := e.ι, ι_J := fun m x => ?_, dense := e.dense }⟩
  rw [𝔅.stepTower_J p hp]
  exact e.ι_J m x

end BinTree

end TransitiveOperators
