module

public import TransitiveOperators.Statement
public import TransitiveOperators.Tower.Coord
public import TransitiveOperators.FunLp.Intervals

/-!
# The level embeddings of a splitting tree into `L^p[0,1]`

With the intervals `I_c = intv ch m c` of `TransitiveOperators.FunLp.Intervals`, a vector `x` of
level `m` is represented by the step function `∑ c, x c |I_c|^{-1/p} 1_{I_c}` (`levelFun`). Since
the intervals of a level are pairwise disjoint and lie in `[0,1]`, this is a linear isometry
`levelEmb : FinLp p (ι m) →ₗᵢ[ℂ] L^p[0,1]` for `1 ≤ p < ∞` (`norm_levelLin`). Since the interval
of `c` is the disjoint union of the `k m` intervals of its children, each of length `|I_c| / k m`,
the level embeddings are compatible with `treeJ` (`levelEmb_treeJ`).
-/

@[expose] public section

noncomputable section

open Function MeasureTheory
open scoped ENNReal

namespace TransitiveOperators

namespace TreeInterval

variable {ι : ℕ → Type} [∀ m, Fintype (ι m)] [∀ m, DecidableEq (ι m)] {k : ℕ → ℕ}
  (ch : ∀ m, ι m × Fin (k m) ↪ ι (m + 1)) (p : ℝ≥0∞)

theorem volume_intv (m : ℕ) (c : ι m) : volume (intv ch m c) = ENNReal.ofReal (len ch m c) := by
  rw [intv, Real.volume_Ico, add_sub_cancel_left]

theorem restrict_intv (m : ℕ) (c : ι m) :
    volume.restrict (Set.Icc (0 : ℝ) 1) (intv ch m c) = ENNReal.ofReal (len ch m c) := by
  rw [Measure.restrict_apply (measurableSet_intv ch m c),
    Set.inter_eq_left.2 (intv_subset_Icc ch m c), volume_intv]

/-- The coefficient `|I_c|^{-1/p}` normalizing the indicator of the interval `I_c` in `L^p`. -/
def coef (m : ℕ) (c : ι m) : ℝ := len ch m c ^ (-(1 / p.toReal))

theorem coef_pos (m : ℕ) (c : ι m) : 0 < coef ch p m c :=
  Real.rpow_pos_of_pos (len_pos ch m c) _

/-- The normalizing coefficients of the children: `k^{-1/p} |I_c / k|^{-1/p} = |I_c|^{-1/p}`. -/
theorem rpow_mul_coef_ch (m : ℕ) (c : ι m) (j : Fin (k m)) :
    (k m : ℝ) ^ (-(1 / p.toReal)) * coef ch p (m + 1) (ch m (c, j)) = coef ch p m c := by
  have hk : (0 : ℝ) < k m := Nat.cast_pos.2 j.pos
  rw [coef, coef, len_ch, Real.div_rpow (len_nonneg ch m c) hk.le,
    mul_div_cancel₀ _ (Real.rpow_pos_of_pos hk _).ne']

/-- The function representing the vector `x` of level `m`:
`t ↦ ∑ c, x c |I_c|^{-1/p} 1_{I_c}(t)`. -/
def levelFun (m : ℕ) (x : FinLp p (ι m)) : ℝ → ℂ :=
  fun t ↦ ∑ c, (intv ch m c).indicator (fun _ ↦ x c * (coef ch p m c : ℂ)) t

theorem memLp_levelFun (m : ℕ) (x : FinLp p (ι m)) :
    MemLp (levelFun ch p m x) p (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
  memLp_sum_indicator p (measurableSet_intv ch m) (fun _ ↦ measure_ne_top _ _) _

theorem levelFun_add (m : ℕ) (x y : FinLp p (ι m)) :
    levelFun ch p m (x + y) = levelFun ch p m x + levelFun ch p m y := by
  funext t
  simp only [levelFun, Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  by_cases ht : t ∈ intv ch m c <;> simp [ht, add_mul]

theorem levelFun_smul (m : ℕ) (a : ℂ) (x : FinLp p (ι m)) :
    levelFun ch p m (a • x) = a • levelFun ch p m x := by
  funext t
  simp only [levelFun, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  by_cases ht : t ∈ intv ch m c <;> simp [ht, mul_assoc]

/-- A sum over the coordinates of level `m + 1` of terms vanishing at the new roots is a sum
over the children. -/
theorem sum_eq_sum_ch {M : Type*} [AddCommMonoid M] (m : ℕ) (g : ι (m + 1) → M)
    (hg : ∀ i ∈ newRoots ch m, g i = 0) : ∑ i, g i = ∑ c, ∑ j : Fin (k m), g (ch m (c, j)) := by
  exact (Fintype.sum_of_injective (ch m) (ch m).injective (fun cj ↦ g (ch m cj)) g
    (fun i hi ↦ hg i ((mem_newRoots ch).2 hi)) fun _ ↦ rfl).symm.trans
    (Fintype.sum_prod_type _)

/-- The level functions are compatible with `treeJ`. -/
theorem levelFun_treeJ {m : ℕ} (hk : 0 < k m) (x : FinLp p (ι m)) :
    levelFun ch p (m + 1) (treeJ p (ch m) x) = levelFun ch p m x := by
  funext t
  refine (sum_eq_sum_ch ch m _ fun i hi ↦ ?_).trans (Finset.sum_congr rfl fun c _ ↦ ?_)
  · simp [treeJ_apply_of_not_mem p (ch m) x ((mem_newRoots ch).1 hi)]
  · rw [← sum_indicator_intv_ch ch hk c _ t]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have h : treeJ p (ch m) x (ch m (c, j)) * (coef ch p (m + 1) (ch m (c, j)) : ℂ) =
        x c * (coef ch p m c : ℂ) := by
      rw [treeJ_apply_ch, ← rpow_mul_coef_ch ch p m c j]
      push_cast
      ring
    rw [h]

/-- The level embedding as a linear map into `L^p[0,1]`. -/
def levelLin (m : ℕ) : FinLp p (ι m) →ₗ[ℂ] FunLp p where
  toFun x := (memLp_levelFun ch p m x).toLp _
  map_add' x y := by
    rw [← MemLp.toLp_add]
    exact MemLp.toLp_congr _ _ (Filter.EventuallyEq.of_eq (levelFun_add ch p m x y))
  map_smul' a x := by
    rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
    exact MemLp.toLp_congr _ _ (Filter.EventuallyEq.of_eq (levelFun_smul ch p m a x))

theorem levelLin_apply (m : ℕ) (x : FinLp p (ι m)) :
    levelLin ch p m x = (memLp_levelFun ch p m x).toLp _ := rfl

theorem coeFn_levelLin (m : ℕ) (x : FinLp p (ι m)) :
    levelLin ch p m x =ᵐ[volume.restrict (Set.Icc (0 : ℝ) 1)] levelFun ch p m x :=
  MemLp.coeFn_toLp (memLp_levelFun ch p m x)

theorem eNorm_mul_coef_rpow (hp0 : p ≠ 0) (hp : p ≠ ⊤) (m : ℕ) (c : ι m) (z : ℂ) :
    ‖z * (coef ch p m c : ℂ)‖ₑ ^ p.toReal * volume.restrict (Set.Icc (0 : ℝ) 1) (intv ch m c) =
      ENNReal.ofReal (‖z‖ ^ p.toReal) := by
  have hq : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  have hc := coef_pos ch p m c
  have hl := len_pos ch m c
  rw [← ofReal_norm, restrict_intv, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq.le,
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc,
    Real.mul_rpow (norm_nonneg _) hc.le, coef, ← Real.rpow_mul hl.le,
    show -(1 / p.toReal) * p.toReal = -1 by field_simp, Real.rpow_neg_one, mul_assoc,
    inv_mul_cancel₀ hl.ne', mul_one]

variable [Fact (1 ≤ p)]

/-- The level embeddings are isometric. -/
theorem norm_levelLin (hp : p ≠ ⊤) (m : ℕ) (x : FinLp p (ι m)) : ‖levelLin ch p m x‖ = ‖x‖ := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : (1 : ℝ≥0∞) ≤ p)).ne'
  have hq : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  rw [levelLin_apply, Lp.norm_toLp]
  unfold levelFun
  rw [eLpNorm_sum_indicator hp0 hp
    (measurableSet_intv ch m) (pairwise_disjoint_intv ch m), PiLp.norm_eq_sum hq]
  simp_rw [eNorm_mul_coef_rpow ch p hp0 hp m]
  rw [← ENNReal.ofReal_sum_of_nonneg fun c _ ↦ by positivity,
    ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
    ENNReal.toReal_ofReal (by positivity)]

/-- The level embedding `FinLp p (ι m) → L^p[0,1]`, a linear isometry. -/
def levelEmb (hp : p ≠ ⊤) (m : ℕ) : FinLp p (ι m) →ₗᵢ[ℂ] FunLp p where
  toLinearMap := levelLin ch p m
  norm_map' := norm_levelLin ch p hp m

theorem levelEmb_apply (hp : p ≠ ⊤) (m : ℕ) (x : FinLp p (ι m)) :
    levelEmb ch p hp m x = levelLin ch p m x := rfl

/-- The level embeddings are compatible with `treeJ`. -/
theorem levelEmb_treeJ (hp : p ≠ ⊤) {m : ℕ} (hk : 0 < k m) (x : FinLp p (ι m)) :
    levelEmb ch p hp (m + 1) (treeJ p (ch m) x) = levelEmb ch p hp m x :=
  MemLp.toLp_congr (memLp_levelFun ch p (m + 1) _) (memLp_levelFun ch p m x)
    (Filter.EventuallyEq.of_eq (levelFun_treeJ ch p hk x))

end TreeInterval

end TransitiveOperators
