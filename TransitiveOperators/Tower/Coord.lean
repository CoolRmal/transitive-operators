module

public import Mathlib

/-!
# Finite `ℓ^p` spaces with coordinates, and splitting coordinates into children

`FinLp p ι` is the finite `ℓ^p` space on the coordinates `ι`. In the manuscript's function-space
constructions every coordinate of a level has `k` *children* at the next level (`k = 2` at an
ordinary step, `k = 1` at an intermediate step), given by an injection `ch : ι × Fin k ↪ ι'`;
the remaining coordinates of the next level are new *roots*. The embedding
`treeJ p ch x` gives every child of `i` the value `k^{-1/p} x i` and the other coordinates `0`;
it is an isometry for `1 ≤ p < ∞` (`norm_treeJ`). For `k = 2` this is the manuscript's
`J x = (a x, 0, a x)` with `a = 2^{-1/p}`.
-/

@[expose] public section

noncomputable section

open scoped ENNReal

namespace TransitiveOperators

/-- The finite `ℓ^p` space `ℓ^p(ι)` of complex vectors indexed by `ι`. -/
abbrev FinLp (p : ℝ≥0∞) (ι : Type*) : Type _ := PiLp p (fun _ : ι => ℂ)

/-- Spreading a vector over `k` children: coordinate `ch (i, j)` gets `k^{-1/p} x i`, the other
coordinates are `0`. -/
def treeJ (p : ℝ≥0∞) {ι ι' : Type*} [Fintype ι] [DecidableEq ι'] {k : ℕ}
    (ch : ι × Fin k ↪ ι') : FinLp p ι →ₗ[ℂ] FinLp p ι' where
  toFun x := WithLp.toLp p fun i' => ∑ c : ι, ∑ j : Fin k,
    if ch (c, j) = i' then (((k : ℝ) ^ (-(1 / p.toReal)) : ℝ) : ℂ) * x c else 0
  map_add' x y := by
    ext i'
    simp only [PiLp.add_apply, mul_add, ite_add_zero, Finset.sum_add_distrib]
  map_smul' r x := by
    ext i'
    simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum, mul_ite, mul_zero,
      mul_left_comm]

theorem treeJ_apply_ch (p : ℝ≥0∞) {ι ι' : Type*} [Fintype ι] [DecidableEq ι'] {k : ℕ}
    (ch : ι × Fin k ↪ ι') (x : FinLp p ι) (c : ι) (j : Fin k) :
    treeJ p ch x (ch (c, j)) = (((k : ℝ) ^ (-(1 / p.toReal)) : ℝ) : ℂ) * x c := by
  classical
  change ∑ c' : ι, ∑ j' : Fin k, (if ch (c', j') = ch (c, j) then
    (((k : ℝ) ^ (-(1 / p.toReal)) : ℝ) : ℂ) * x c' else 0) = _
  rw [← Fintype.sum_prod_type']
  simp only [Prod.mk.eta, EmbeddingLike.apply_eq_iff_eq, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true]

theorem treeJ_apply_of_not_mem (p : ℝ≥0∞) {ι ι' : Type*} [Fintype ι] [DecidableEq ι'] {k : ℕ}
    (ch : ι × Fin k ↪ ι') (x : FinLp p ι) {i' : ι'} (hi' : i' ∉ Set.range ch) :
    treeJ p ch x i' = 0 :=
  Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => ite_eq_right fun h => hi' ⟨_, h⟩

theorem norm_treeJ (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤) {ι ι' : Type*} [Fintype ι]
    [Fintype ι'] [DecidableEq ι'] {k : ℕ} (hk : 0 < k) (ch : ι × Fin k ↪ ι') (x : FinLp p ι) :
    ‖treeJ p ch x‖ = ‖x‖ := by
  have ht : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hp
  have hk' : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hk.ne'
  have ha : ((k : ℝ) ^ (-(1 / p.toReal))) ^ p.toReal = (k : ℝ)⁻¹ := by
    rw [← Real.rpow_mul (Nat.cast_nonneg k), neg_mul, one_div_mul_cancel ht.ne',
      Real.rpow_neg_one]
  have h0 : ∀ i' ∉ Set.range ch, ‖treeJ p ch x i'‖ ^ p.toReal = 0 := fun i' hi' => by
    rw [treeJ_apply_of_not_mem p ch x hi', norm_zero, Real.zero_rpow ht.ne']
  rw [PiLp.norm_eq_sum ht, PiLp.norm_eq_sum ht]
  congr 1
  calc ∑ i', ‖treeJ p ch x i'‖ ^ p.toReal
      = ∑ q : ι × Fin k, ‖treeJ p ch x (ch q)‖ ^ p.toReal :=
        (Fintype.sum_of_injective ch ch.injective _ _ h0 fun _ => rfl).symm
    _ = ∑ q : ι × Fin k, (k : ℝ)⁻¹ * ‖x q.1‖ ^ p.toReal := by
        refine Finset.sum_congr rfl fun ⟨c, j⟩ _ => ?_
        rw [treeJ_apply_ch, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg k) _),
          Real.mul_rpow (Real.rpow_nonneg (Nat.cast_nonneg k) _) (norm_nonneg _), ha]
    _ = ∑ c, ‖x c‖ ^ p.toReal := by
        rw [Fintype.sum_prod_type]
        simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
          mul_inv_cancel₀ hk']

/-- `treeJ` as a linear isometry. -/
def treeJIsometry (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤) {ι ι' : Type*} [Fintype ι]
    [Fintype ι'] [DecidableEq ι'] {k : ℕ} (hk : 0 < k) (ch : ι × Fin k ↪ ι') :
    FinLp p ι →ₗᵢ[ℂ] FinLp p ι' where
  toLinearMap := treeJ p ch
  norm_map' := norm_treeJ p hp hk ch

end TransitiveOperators
