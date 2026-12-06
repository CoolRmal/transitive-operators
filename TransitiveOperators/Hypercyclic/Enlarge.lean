module

public import TransitiveOperators.Spectrum.Middle

/-!
# Enlarging a level by new coordinates

The power step of §10 appends the `N` coordinates of the finite power lemma to the coordinates
`ι` of a step of §7: the new level is `ι''` with `σ : ι ⊕ κ ≃ ι''` (in the construction
`finSumFinEquiv : Fin (4 L) ⊕ Fin N ≃ Fin (4 L + N)`), and the children of the old level are
moved along `σ ∘ inl` (`inlEmb σ`), so the new coordinates are extra roots of the step.

* `extLp σ`, `resLp σ`: extension by zero and restriction, with `‖extLp σ x‖ = ‖x‖` and
  `‖resLp σ y‖ ≤ ‖y‖` (`p < ∞`); `extOp σ A = extLp σ ∘ A ∘ resLp σ`, `‖extOp σ A‖ ≤ ‖A‖`.
* `coordStep_trans_*`: the enlarged step has the first and last components, the targets, the
  embedding `J` and the operators `diag A 0 B` of the old step, extended by zero.
* `matOp_reindex_fromBlocks_*`: a block-diagonal matrix `M ⊕ Z` acts on extended vectors through
  `M`, and `M ⊕ 0` is `extOp σ (matOp M)`; the same for polynomials without constant term.
-/

@[expose] public section

noncomputable section

open Polynomial Matrix
open scoped ENNReal

namespace TransitiveOperators

/-- The embedding `σ ∘ inl` of the old coordinates. -/
def inlEmb {ι κ ι'' : Type*} (σ : ι ⊕ κ ≃ ι'') : ι ↪ ι'' :=
  Function.Embedding.inl.trans σ.toEmbedding

theorem inlEmb_apply {ι κ ι'' : Type*} (σ : ι ⊕ κ ≃ ι'') (i : ι) : inlEmb σ i = σ (Sum.inl i) :=
  rfl

section enlarge

variable (p : ℝ≥0∞) [Fact (1 ≤ p)] {ι κ ι'' : Type*} [Fintype ι] [Fintype ι''] (σ : ι ⊕ κ ≃ ι'')

/-- Extension by zero: `x` on the coordinates `σ (inl i)`, `0` on the coordinates `σ (inr k)`. -/
def extLp : FinLp p ι →L[ℂ] FinLp p ι'' :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => WithLp.toLp p fun j => Sum.elim (fun i => x i) (fun _ => 0) (σ.symm j)
      map_add' := fun x y => by
        ext j
        obtain ⟨s, rfl⟩ := σ.surjective j
        rcases s with i | k <;> simp
      map_smul' := fun c x => by
        ext j
        obtain ⟨s, rfl⟩ := σ.surjective j
        rcases s with i | k <;> simp }

/-- Restriction to the coordinates `σ (inl i)`. -/
def resLp : FinLp p ι'' →L[ℂ] FinLp p ι :=
  LinearMap.toContinuousLinearMap
    { toFun := fun y => WithLp.toLp p fun i => y (σ (Sum.inl i))
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

@[simp] theorem extLp_apply_inl (x : FinLp p ι) (i : ι) : extLp p σ x (σ (Sum.inl i)) = x i := by
  simp [extLp]

@[simp] theorem extLp_apply_inr (x : FinLp p ι) (k : κ) : extLp p σ x (σ (Sum.inr k)) = 0 := by
  simp [extLp]

@[simp] theorem resLp_apply (y : FinLp p ι'') (i : ι) : resLp p σ y i = y (σ (Sum.inl i)) :=
  rfl

@[simp] theorem resLp_extLp (x : FinLp p ι) : resLp p σ (extLp p σ x) = x := by
  ext i
  simp

/-- `A` acting on the coordinates `σ (inl i)`, zero on the others. -/
def extOp (A : FinLp p ι →L[ℂ] FinLp p ι) : FinLp p ι'' →L[ℂ] FinLp p ι'' :=
  (extLp p σ).comp (A.comp (resLp p σ))

theorem extOp_apply (A : FinLp p ι →L[ℂ] FinLp p ι) (y : FinLp p ι'') :
    extOp p σ A y = extLp p σ (A (resLp p σ y)) :=
  rfl

theorem extOp_sub (A B : FinLp p ι →L[ℂ] FinLp p ι) :
    extOp p σ (A - B) = extOp p σ A - extOp p σ B := by
  ext1 y
  simp [extOp_apply]

section norm

variable [Fintype κ]

theorem norm_extLp (hp : p ≠ ⊤) (x : FinLp p ι) : ‖extLp p σ x‖ = ‖x‖ := by
  have ht : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hp
  rw [← Real.rpow_left_inj (norm_nonneg _) (norm_nonneg _) ht.ne', norm_rpow_eq_sum_finLp hp,
    norm_rpow_eq_sum_finLp hp, ← σ.sum_comp, Fintype.sum_sum_type]
  simp [Real.zero_rpow ht.ne']

theorem norm_resLp_le (hp : p ≠ ⊤) (y : FinLp p ι'') : ‖resLp p σ y‖ ≤ ‖y‖ := by
  have ht : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hp
  rw [← Real.rpow_le_rpow_iff (norm_nonneg _) (norm_nonneg _) ht, norm_rpow_eq_sum_finLp hp,
    norm_rpow_eq_sum_finLp hp, ← σ.sum_comp, Fintype.sum_sum_type]
  simp only [resLp_apply]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => by positivity)

theorem norm_extOp_le (hp : p ≠ ⊤) (A : FinLp p ι →L[ℂ] FinLp p ι) : ‖extOp p σ A‖ ≤ ‖A‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun y => by
    rw [extOp_apply, norm_extLp p σ hp]
    exact (A.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (norm_resLp_le p σ hp y) (norm_nonneg _))

/-! ### Block-diagonal matrices -/

variable [DecidableEq ι] [DecidableEq κ] [DecidableEq ι'']

omit [DecidableEq κ] in
theorem matOp_reindex_fromBlocks_extLp (M : Matrix ι ι ℂ) (Z : Matrix κ κ ℂ) (x : FinLp p ι) :
    matOp p (reindex σ σ (fromBlocks M 0 0 Z)) (extLp p σ x) = extLp p σ (matOp p M x) := by
  ext j
  obtain ⟨s, rfl⟩ := σ.surjective j
  rw [matOp_reindex_apply, Equiv.symm_apply_apply]
  have hx : (fun s' => extLp p σ x (σ s')) = Sum.elim (fun i => x i) 0 := by
    funext s'
    rcases s' with i | k <;> simp
  rw [hx, fromBlocks_mulVec]
  rcases s with i | k
  · simp [matOp_apply_apply]
  · simp

omit [DecidableEq κ] in
theorem matOp_reindex_fromBlocks_zero (M : Matrix ι ι ℂ) :
    matOp p (reindex σ σ (fromBlocks M 0 0 (0 : Matrix κ κ ℂ))) = extOp p σ (matOp p M) := by
  ext1 y
  ext j
  obtain ⟨s, rfl⟩ := σ.surjective j
  rw [matOp_reindex_apply, Equiv.symm_apply_apply, fromBlocks_mulVec, extOp_apply]
  rcases s with i | k
  · simp [matOp_apply_apply, Function.comp_def]
    rfl
  · simp

theorem aeval_matOp_reindex_fromBlocks_zero (M : Matrix ι ι ℂ) {f : ℂ[X]}
    (hf : f.coeff 0 = 0) :
    aeval (matOp p (reindex σ σ (fromBlocks M 0 0 (0 : Matrix κ κ ℂ)))) f =
      extOp p σ (aeval (matOp p M) f) := by
  have h0 : aeval (0 : Matrix κ κ ℂ) f = 0 := by
    rw [← coeff_zero_eq_aeval_zero', hf, map_zero]
  rw [aeval_matOp, aeval_reindex, aeval_fromBlocks_diag, h0, matOp_reindex_fromBlocks_zero,
    aeval_matOp]

end norm

/-! ### The enlarged step -/

section step

variable [DecidableEq ι] [DecidableEq ι''] (hp : p ≠ ⊤) {ι₀ : Type*} [Fintype ι₀]
  [DecidableEq ι₀] (ch : ι₀ × Fin 2 ↪ ι)

theorem coordStep_trans_fst (y : FinLp p ι'') :
    (coordStep p hp (ch.trans (inlEmb σ))).fst y = (coordStep p hp ch).fst (resLp p σ y) := by
  ext i
  rw [coordStep_fst, coordStep_fst, resLp_apply]
  rfl

theorem coordStep_trans_lst (y : FinLp p ι'') :
    (coordStep p hp (ch.trans (inlEmb σ))).lst y = (coordStep p hp ch).lst (resLp p σ y) := by
  ext i
  rw [coordStep_lst, coordStep_lst, resLp_apply]
  rfl

theorem coordStep_trans_tri_zero (u v : FinLp p ι₀) :
    (coordStep p hp (ch.trans (inlEmb σ))).tri u 0 v =
      extLp p σ ((coordStep p hp ch).tri u 0 v) := by
  refine PiLp.ext (forall_coord (ch := ch.trans (inlEmb σ)) (fun i => ?_) (fun i => ?_)
    (fun r => ?_))
  · rw [coordStep_tri_apply_zero, Function.Embedding.trans_apply, inlEmb_apply,
      extLp_apply_inl, coordStep_tri_apply_zero]
  · rw [coordStep_tri_apply_one, Function.Embedding.trans_apply, inlEmb_apply,
      extLp_apply_inl, coordStep_tri_apply_one]
  · rw [coordStep_tri_apply_root, PiLp.zero_apply]
    obtain ⟨s, hs⟩ := σ.surjective r.1
    rcases s with a | k
    · have ha : a ∉ Set.range ch := by
        rintro ⟨q, rfl⟩
        exact r.2 ⟨q, by rw [Function.Embedding.trans_apply, inlEmb_apply, hs]⟩
      rw [← hs, extLp_apply_inl,
        coordStep_tri_apply_root p hp ch u 0 v ⟨a, ha⟩, PiLp.zero_apply]
    · rw [← hs, extLp_apply_inr]

theorem coordStep_trans_target (b : FinLp p ι₀) (y : FinLp p ι'') :
    (coordStep p hp (ch.trans (inlEmb σ))).target b y =
      extLp p σ ((coordStep p hp ch).target b (resLp p σ y)) := by
  rw [OrdStep.target, OrdStep.target, coordStep_trans_fst, coordStep_trans_tri_zero]

theorem coordStep_trans_J (x : FinLp p ι₀) :
    (coordStep p hp (ch.trans (inlEmb σ))).J x = extLp p σ ((coordStep p hp ch).J x) := by
  rw [OrdStep.J_apply, OrdStep.J_apply, coordStep_trans_tri_zero]

theorem coordStep_trans_diag (A B : FinLp p ι₀ →L[ℂ] FinLp p ι₀) :
    (coordStep p hp (ch.trans (inlEmb σ))).diag A 0 B =
      extOp p σ ((coordStep p hp ch).diag A 0 B) := by
  ext1 y
  rw [OrdStep.diag_apply, extOp_apply, OrdStep.diag_apply, zero_apply, zero_apply,
    coordStep_trans_fst, coordStep_trans_lst,
    coordStep_trans_tri_zero]

end step

end enlarge

end TransitiveOperators
