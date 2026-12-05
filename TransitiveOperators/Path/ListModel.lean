module

public import TransitiveOperators.Path.LpBlock

/-!
# The one-list model of the finite path lemma

On `ℓ^p` of the list `{0, …, 3l}` let `J` be the forward shift (`e_i ↦ e_{i+1}`, the last vector
killed) and `P₀` the coordinate projection onto `e₀`. Let `φ` be the trapezoid which vanishes at
both ends, rises and falls with slope `1/l` and equals `1` on `[l, 2l]`; put `v = l^{-1/p} φ` and
`f = φ / (l^{-1/p} Σ φ²)`, so that `v₀ = f₀ = 0`, `f ⬝ v = 1`, `‖v‖ ≤ 4`, `|f ⬝ x| ≤ 4 ‖x‖`,
and `Jv - v`, `fJ - f` are `O(1/l)`, uniformly in `1 ≤ p ≤ ∞` (for `p = ∞`, `l^{-1/p} = 1`).

The matrix `W = 1 - (e₀ - v) ⊗ (e₀* - f)` is an involution with `W e₀ = v` and `e₀* W = f`, so
`C = W J W` is nilpotent, `C e₀ - e₀ = W (Jv - v)` and `(C y)₀ = (fJ - f)(W y)` when `y₀ = 0`.
Hence (`exists_listModel`) `‖(1 - P₀) C (1 - P₀)‖ ≤ 676` and `‖C - C̃‖ ≤ 208 / l` for
`C̃ = P₀ + (1 - P₀) C (1 - P₀)`, as `C - C̃ = (C - 1) P₀ + P₀ C (1 - P₀)`.
-/

@[expose] public section

noncomputable section

open Matrix WithLp
open scoped ENNReal

namespace TransitiveOperators

/-! ### The trapezoid -/

/-- The trapezoid `k ↦ min(k, 3l - k, l)/l` on `ℕ`. -/
def trap (l k : ℕ) : ℝ := ((min (min k (3 * l - k)) l : ℕ) : ℝ) / l

theorem trap_nonneg (l k : ℕ) : 0 ≤ trap l k := by
  unfold trap
  positivity

theorem trap_le_one {l : ℕ} (hl : 0 < l) (k : ℕ) : trap l k ≤ 1 := by
  unfold trap
  rw [div_le_one (by exact_mod_cast hl)]
  exact_mod_cast min_le_right _ _

theorem trap_zero (l : ℕ) : trap l 0 = 0 := by
  simp [trap]

theorem trap_of_le {l k : ℕ} (h : 3 * l ≤ k) : trap l k = 0 := by
  simp [trap, Nat.sub_eq_zero_of_le h]

theorem abs_trap_succ_sub_le {l : ℕ} (hl : 0 < l) (k : ℕ) :
    |trap l (k + 1) - trap l k| ≤ 1 / l := by
  unfold trap
  rw [← sub_div, abs_div, abs_of_pos (by exact_mod_cast hl : (0 : ℝ) < l)]
  gcongr
  have h1 : min (min (k + 1) (3 * l - (k + 1))) l ≤ min (min k (3 * l - k)) l + 1 := by omega
  have h2 : min (min k (3 * l - k)) l ≤ min (min (k + 1) (3 * l - (k + 1))) l + 1 := by omega
  have h1' : ((min (min (k + 1) (3 * l - (k + 1))) l : ℕ) : ℝ) ≤
      ((min (min k (3 * l - k)) l : ℕ) : ℝ) + 1 := by exact_mod_cast h1
  have h2' : ((min (min k (3 * l - k)) l : ℕ) : ℝ) ≤
      ((min (min (k + 1) (3 * l - (k + 1))) l : ℕ) : ℝ) + 1 := by exact_mod_cast h2
  rw [abs_le]
  constructor <;> linarith

theorem trap_eq_one {l k : ℕ} (hl : 0 < l) (h1 : l ≤ k) (h2 : k ≤ 2 * l) : trap l k = 1 := by
  have : min (min k (3 * l - k)) l = l := by omega
  rw [trap, this, div_self (by exact_mod_cast hl.ne')]

theorem le_sum_trap_sq {l : ℕ} (hl : 0 < l) :
    (l : ℝ) ≤ ∑ i : Fin (3 * l + 1), trap l i ^ 2 := by
  rw [Fin.sum_univ_eq_sum_range (fun i => trap l i ^ 2)]
  have h : ∑ k ∈ Finset.Ico l (2 * l), trap l k ^ 2 = l := by
    rw [Finset.sum_congr rfl fun k hk => by
      rw [trap_eq_one hl (Finset.mem_Ico.1 hk).1 (Finset.mem_Ico.1 hk).2.le, one_pow]]
    rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one]
    norm_cast
    omega
  rw [← h]
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun k hk => ?_) fun _ _ _ => by positivity
  simp only [Finset.mem_Ico, Finset.mem_range] at hk ⊢
  omega

/-! ### Exponent bookkeeping -/

theorem toReal_inv_nonneg (p : ℝ≥0∞) : 0 ≤ p.toReal⁻¹ := inv_nonneg.2 ENNReal.toReal_nonneg

theorem toReal_inv_le_one (p : ℝ≥0∞) [Fact (1 ≤ p)] : p.toReal⁻¹ ≤ 1 := by
  rcases p.dichotomy with rfl | hp
  · simp
  · exact inv_le_one_of_one_le₀ hp

/-- `l^{-1/p} (4l)^{1/p} ≤ 4`. -/
theorem flat_bound_one (p : ℝ≥0∞) [Fact (1 ≤ p)] {l : ℕ} (hl : 0 < l) :
    (l : ℝ) ^ (-p.toReal⁻¹) * (4 * l) ^ p.toReal⁻¹ ≤ 4 := by
  have hl' : (0 : ℝ) < l := by exact_mod_cast hl
  rw [Real.mul_rpow (by norm_num) hl'.le, Real.rpow_neg hl'.le, mul_comm, mul_assoc,
    mul_inv_cancel₀ (Real.rpow_pos_of_pos hl' _).ne', mul_one]
  calc (4 : ℝ) ^ p.toReal⁻¹ ≤ 4 ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (toReal_inv_le_one p)
    _ = 4 := Real.rpow_one 4

/-- `(l^{1/p} / l) (4l)^{1 - 1/p} ≤ 4`. -/
theorem flat_bound_two (p : ℝ≥0∞) [Fact (1 ≤ p)] {l : ℕ} (hl : 0 < l) :
    (l : ℝ) ^ p.toReal⁻¹ / l * (4 * l) ^ (1 - p.toReal⁻¹) ≤ 4 := by
  have hl' : (0 : ℝ) < l := by exact_mod_cast hl
  rw [Real.mul_rpow (by norm_num) hl'.le]
  have : (l : ℝ) ^ p.toReal⁻¹ / l * (4 ^ (1 - p.toReal⁻¹) * l ^ (1 - p.toReal⁻¹)) =
      4 ^ (1 - p.toReal⁻¹) * (l ^ p.toReal⁻¹ * l ^ (1 - p.toReal⁻¹) / l) := by ring
  rw [this, ← Real.rpow_add hl', add_sub_cancel, Real.rpow_one, div_self hl'.ne', mul_one]
  calc (4 : ℝ) ^ (1 - p.toReal⁻¹) ≤ 4 ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [toReal_inv_nonneg p])
    _ = 4 := Real.rpow_one 4

theorem card_fin_le {l : ℕ} (hl : 0 < l) (e : ℝ) (he : 0 ≤ e) :
    ((Fintype.card (Fin (3 * l + 1)) : ℕ) : ℝ) ^ e ≤ (4 * l) ^ e := by
  rw [Fintype.card_fin]
  refine Real.rpow_le_rpow (by positivity) ?_ he
  have : (1 : ℝ) ≤ l := by exact_mod_cast hl
  push_cast
  linarith

/-! ### The shift -/

/-- The forward shift `e_i ↦ e_{i+1}` on `Fin n` (the last vector is killed). -/
def listShift (n : ℕ) : Matrix (Fin n) (Fin n) ℂ := fun i j => if (i : ℕ) = j + 1 then 1 else 0

theorem listShift_mulVec_apply (n : ℕ) (x : Fin n → ℂ) (i : Fin n) :
    (listShift n *ᵥ x) i = ∑ j : Fin n, if (i : ℕ) = (j : ℕ) + 1 then x j else 0 := by
  simp only [mulVec, dotProduct, listShift, ite_mul, one_mul, zero_mul]

theorem listShift_pow_mulVec_eq_zero (n k : ℕ) (x : Fin n → ℂ) (i : Fin n) (hi : (i : ℕ) < k) :
    (listShift n ^ k *ᵥ x) i = 0 := by
  induction k generalizing i with
  | zero => omega
  | succ k ih =>
    rw [pow_succ', ← mulVec_mulVec, listShift_mulVec_apply]
    refine Finset.sum_eq_zero fun j _ => ?_
    split_ifs with h
    · exact ih j (by omega)
    · rfl

theorem listShift_pow_self (n : ℕ) : listShift n ^ n = 0 := by
  ext i j
  have := listShift_pow_mulVec_eq_zero n n (Pi.single j 1) i i.2
  rwa [mulVec_single_one] at this

theorem listShift_mulVec_zero (n : ℕ) (x : Fin (n + 1) → ℂ) : (listShift (n + 1) *ᵥ x) 0 = 0 := by
  rw [listShift_mulVec_apply]
  exact Finset.sum_eq_zero fun j _ => by simp

theorem listShift_mulVec_succ (n : ℕ) (x : Fin (n + 1) → ℂ) (k : Fin n) :
    (listShift (n + 1) *ᵥ x) k.succ = x k.castSucc := by
  rw [listShift_mulVec_apply, Finset.sum_eq_single k.castSucc]
  · simp
  · intro j _ hj
    rw [ite_eq_right]
    intro h
    apply hj
    ext
    simp only [Fin.val_succ, Fin.val_castSucc] at h ⊢
    omega
  · simp

theorem vecMul_listShift_apply (n : ℕ) (f : Fin n → ℂ) (j : Fin n) :
    (f ᵥ* listShift n) j = ∑ i : Fin n, if (i : ℕ) = (j : ℕ) + 1 then f i else 0 := by
  simp only [vecMul, dotProduct, listShift, mul_ite, mul_one, mul_zero]

/-- The shift is a contraction on `ℓ^p`. -/
theorem norm_listShift_mulVec_le (p : ℝ≥0∞) [Fact (1 ≤ p)] (n : ℕ) (x : Fin (n + 1) → ℂ) :
    ‖(toLp p (listShift (n + 1) *ᵥ x) : FinLp p (Fin (n + 1)))‖ ≤
      ‖(toLp p x : FinLp p (Fin (n + 1)))‖ := by
  rw [← norm_comp_embedding (Fin.succEmb n) (toLp p (listShift (n + 1) *ᵥ x))]
  · have : (toLp p fun a => (toLp p (listShift (n + 1) *ᵥ x) : FinLp p (Fin (n + 1)))
        (Fin.succEmb n a) : FinLp p (Fin n)) =
        toLp p fun a => (toLp p x : FinLp p (Fin (n + 1))) (Fin.castSuccEmb a) := by
      ext a
      simp [listShift_mulVec_succ]
    rw [this]
    exact norm_comp_embedding_le _ _
  · intro i hi
    have hi0 : i = 0 := by
      by_contra h
      exact hi ⟨i.pred h, by simp⟩
    subst hi0
    exact listShift_mulVec_zero n x

/-! ### The flat vector, the flat functional and the involution -/

section Flat

variable (p : ℝ≥0∞) (l : ℕ)

/-- The amplitude `l^{-1/p}` of the flat vector (`1` for `p = ∞`). -/
def flatAmp : ℝ := (l : ℝ) ^ (-p.toReal⁻¹)

/-- `Σ_i φ(i)²` over the list. -/
def trapSq : ℝ := ∑ i : Fin (3 * l + 1), trap l i ^ 2

/-- The flat vector `v = l^{-1/p} φ`. -/
def flatVec : Fin (3 * l + 1) → ℂ := fun i => ((flatAmp p l * trap l i : ℝ) : ℂ)

/-- The coefficient vector of the flat functional `f = φ / (l^{-1/p} Σ φ²)`. -/
def flatFun : Fin (3 * l + 1) → ℂ := fun i => ((trap l i / (flatAmp p l * trapSq l) : ℝ) : ℂ)

/-- The involution `W = 1 - (e₀ - v) ⊗ (e₀* - f)`. -/
def flatW : Matrix (Fin (3 * l + 1)) (Fin (3 * l + 1)) ℂ :=
  1 - vecMulVec (Pi.single 0 1 - flatVec p l) (Pi.single 0 1 - flatFun p l)

/-- The nilpotent `C = W J W` of the one-list model. -/
def flatC : Matrix (Fin (3 * l + 1)) (Fin (3 * l + 1)) ℂ :=
  flatW p l * listShift (3 * l + 1) * flatW p l

variable {p l}

theorem flatAmp_pos (hl : 0 < l) : 0 < flatAmp p l :=
  Real.rpow_pos_of_pos (by exact_mod_cast hl) _

theorem trapSq_pos (hl : 0 < l) : 0 < trapSq l :=
  (Nat.cast_pos.2 hl).trans_le (le_sum_trap_sq hl)

theorem flatVec_zero : flatVec p l 0 = 0 := by
  simp [flatVec, trap_zero]

theorem flatFun_zero : flatFun p l 0 = 0 := by
  simp [flatFun, trap_zero]

theorem flatFun_dotProduct_flatVec (hl : 0 < l) : flatFun p l ⬝ᵥ flatVec p l = 1 := by
  have ha := (flatAmp_pos (p := p) hl).ne'
  have hS := (trapSq_pos hl).ne'
  have h : ∑ i : Fin (3 * l + 1), trap l i / (flatAmp p l * trapSq l) *
      (flatAmp p l * trap l i) = 1 := by
    calc ∑ i : Fin (3 * l + 1), trap l i / (flatAmp p l * trapSq l) * (flatAmp p l * trap l i)
        = ∑ i : Fin (3 * l + 1), trap l i ^ 2 / trapSq l :=
          Finset.sum_congr rfl fun i _ => by field_simp
      _ = 1 := by rw [← Finset.sum_div, ← trapSq, div_self hS]
  simp only [dotProduct, flatFun, flatVec, ← Complex.ofReal_mul]
  rw [← Complex.ofReal_sum, h, Complex.ofReal_one]

theorem dotProduct_e0_sub (g y : Fin (3 * l + 1) → ℂ) :
    (Pi.single 0 1 - g) ⬝ᵥ y = y 0 - g ⬝ᵥ y := by
  rw [sub_dotProduct, single_one_dotProduct]

theorem flatW_mulVec (y : Fin (3 * l + 1) → ℂ) : flatW p l *ᵥ y =
    y - (y 0 - flatFun p l ⬝ᵥ y) • (Pi.single 0 1 - flatVec p l) := by
  rw [flatW, sub_mulVec, one_mulVec, vecMulVec_mulVec, op_smul_eq_smul, dotProduct_e0_sub]

theorem flatW_mul_flatW (hl : 0 < l) : flatW p l * flatW p l = 1 := by
  set X := vecMulVec (Pi.single 0 1 - flatVec p l) (Pi.single 0 1 - flatFun p l) with hXdef
  have hwu : (Pi.single 0 1 - flatFun p l) ⬝ᵥ (Pi.single 0 1 - flatVec p l) = 2 := by
    rw [dotProduct_e0_sub, dotProduct_sub, dotProduct_single_one, flatFun_zero,
      flatFun_dotProduct_flatVec hl, Pi.sub_apply, flatVec_zero, Pi.single_eq_same]
    norm_num
  have hX : X * X = X + X := by
    rw [hXdef, vecMulVec_mul_vecMulVec, hwu]
    ext i j
    simp only [vecMulVec_apply, Pi.smul_apply, smul_eq_mul, Matrix.add_apply]
    ring
  show (1 - X) * (1 - X) = 1
  rw [sub_mul, mul_sub, mul_sub, one_mul, mul_one, one_mul, hX]
  abel

theorem flatW_mulVec_e0 : flatW p l *ᵥ Pi.single 0 1 = flatVec p l := by
  rw [flatW_mulVec, dotProduct_single_one, flatFun_zero, Pi.single_eq_same, sub_zero, one_smul,
    sub_sub_cancel]

theorem flatW_mulVec_flatVec (hl : 0 < l) : flatW p l *ᵥ flatVec p l = Pi.single 0 1 := by
  rw [← flatW_mulVec_e0, mulVec_mulVec, flatW_mul_flatW hl, one_mulVec]

theorem flatW_mulVec_apply_zero (y : Fin (3 * l + 1) → ℂ) :
    (flatW p l *ᵥ y) 0 = flatFun p l ⬝ᵥ y := by
  rw [flatW_mulVec]
  simp [flatVec_zero]

theorem flatFun_dotProduct_flatW (hl : 0 < l) (y : Fin (3 * l + 1) → ℂ) :
    flatFun p l ⬝ᵥ (flatW p l *ᵥ y) = y 0 := by
  rw [← flatW_mulVec_apply_zero, mulVec_mulVec, flatW_mul_flatW hl, one_mulVec]

theorem flatC_pow (hl : 0 < l) (k : ℕ) :
    flatC p l ^ (k + 1) = flatW p l * listShift (3 * l + 1) ^ (k + 1) * flatW p l := by
  induction k with
  | zero => simp [flatC]
  | succ k ih =>
    rw [pow_succ, ih, flatC]
    calc flatW p l * listShift (3 * l + 1) ^ (k + 1) * flatW p l *
          (flatW p l * listShift (3 * l + 1) * flatW p l)
        = flatW p l * listShift (3 * l + 1) ^ (k + 1) * (flatW p l * flatW p l) *
            listShift (3 * l + 1) * flatW p l := by simp only [mul_assoc]
      _ = flatW p l * listShift (3 * l + 1) ^ (k + 1 + 1) * flatW p l := by
          rw [flatW_mul_flatW hl, mul_one, pow_succ _ (k + 1)]
          simp only [mul_assoc]

theorem isNilpotent_flatC (hl : 0 < l) : IsNilpotent (flatC p l) :=
  ⟨3 * l + 1, by rw [flatC_pow hl, listShift_pow_self, mul_zero, zero_mul]⟩

theorem norm_flatFun_coeff_le (hl : 0 < l) (i : Fin (3 * l + 1)) :
    ‖flatFun p l i‖ ≤ (l : ℝ) ^ p.toReal⁻¹ / l := by
  have ha := flatAmp_pos (p := p) hl
  have hS := trapSq_pos hl
  have hl' : (0 : ℝ) < l := by exact_mod_cast hl
  rw [flatFun, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (div_nonneg (trap_nonneg _ _) (by positivity))]
  calc trap l i / (flatAmp p l * trapSq l) ≤ 1 / (flatAmp p l * l) := by
        gcongr
        · exact trap_le_one hl _
        · exact le_sum_trap_sq hl
    _ = (l : ℝ) ^ p.toReal⁻¹ / l := by
        rw [flatAmp, Real.rpow_neg hl'.le, one_div, mul_inv, inv_inv, div_eq_mul_inv]

/-! ### Norm estimates -/

variable [Fact (1 ≤ p)]

/-- `‖v‖ ≤ 4`. -/
theorem norm_flatVec_le (hl : 0 < l) :
    ‖(toLp p (flatVec p l) : FinLp p (Fin (3 * l + 1)))‖ ≤ 4 := by
  have ha := flatAmp_pos (p := p) hl
  refine (norm_le_mul_card_rpow ha.le fun i => ?_).trans ?_
  · rw [PiLp.toLp_apply, flatVec, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg ha.le (trap_nonneg _ _))]
    exact mul_le_of_le_one_right ha.le (trap_le_one hl _)
  · calc flatAmp p l * ((Fintype.card (Fin (3 * l + 1)) : ℕ) : ℝ) ^ p.toReal⁻¹
        ≤ flatAmp p l * (4 * l) ^ p.toReal⁻¹ :=
          mul_le_mul_of_nonneg_left (card_fin_le hl _ (toReal_inv_nonneg p)) ha.le
      _ ≤ 4 := flat_bound_one p hl

/-- `|f ⬝ x| ≤ 4 ‖x‖`. -/
theorem norm_flatFun_dotProduct_le (hl : 0 < l) (x : FinLp p (Fin (3 * l + 1))) :
    ‖flatFun p l ⬝ᵥ ofLp x‖ ≤ 4 * ‖x‖ := by
  refine (norm_dotProduct_le (by positivity) (norm_flatFun_coeff_le hl) x).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg x)
  calc (l : ℝ) ^ p.toReal⁻¹ / l * ((Fintype.card (Fin (3 * l + 1)) : ℕ) : ℝ) ^
        (1 - p.toReal⁻¹)
      ≤ (l : ℝ) ^ p.toReal⁻¹ / l * (4 * l) ^ (1 - p.toReal⁻¹) :=
        mul_le_mul_of_nonneg_left
          (card_fin_le hl _ (by linarith [toReal_inv_le_one p])) (by positivity)
    _ ≤ 4 := flat_bound_two p hl

/-- `‖W y‖ ≤ 26 ‖y‖`. -/
theorem norm_flatW_mulVec_le (hl : 0 < l) (y : Fin (3 * l + 1) → ℂ) :
    ‖(toLp p (flatW p l *ᵥ y) : FinLp p (Fin (3 * l + 1)))‖ ≤
      26 * ‖(toLp p y : FinLp p (Fin (3 * l + 1)))‖ := by
  set Y : FinLp p (Fin (3 * l + 1)) := toLp p y
  have hu : ‖(toLp p (Pi.single 0 1 - flatVec p l) : FinLp p (Fin (3 * l + 1)))‖ ≤ 5 := by
    rw [toLp_sub]
    refine (norm_sub_le _ _).trans ?_
    rw [PiLp.toLp_single, PiLp.norm_single, norm_one]
    linarith [norm_flatVec_le (p := p) hl]
  have hw : ‖y 0 - flatFun p l ⬝ᵥ y‖ ≤ 5 * ‖Y‖ := by
    refine (norm_sub_le _ _).trans ?_
    have h1 : ‖y 0‖ ≤ ‖Y‖ := PiLp.norm_apply_le Y 0
    have h2 := norm_flatFun_dotProduct_le hl Y
    linarith
  rw [flatW_mulVec, toLp_sub, toLp_smul]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul]
  calc ‖Y‖ + ‖y 0 - flatFun p l ⬝ᵥ y‖ *
        ‖(toLp p (Pi.single 0 1 - flatVec p l) : FinLp p (Fin (3 * l + 1)))‖
      ≤ ‖Y‖ + 5 * ‖Y‖ * 5 := by gcongr
    _ = 26 * ‖Y‖ := by ring

/-- `‖C y‖ ≤ 676 ‖y‖`. -/
theorem norm_flatC_mulVec_le (hl : 0 < l) (y : Fin (3 * l + 1) → ℂ) :
    ‖(toLp p (flatC p l *ᵥ y) : FinLp p (Fin (3 * l + 1)))‖ ≤
      676 * ‖(toLp p y : FinLp p (Fin (3 * l + 1)))‖ := by
  rw [flatC, ← mulVec_mulVec, ← mulVec_mulVec]
  calc _ ≤ 26 * ‖(toLp p (listShift (3 * l + 1) *ᵥ flatW p l *ᵥ y) :
        FinLp p (Fin (3 * l + 1)))‖ := norm_flatW_mulVec_le hl _
    _ ≤ 26 * ‖(toLp p (flatW p l *ᵥ y) : FinLp p (Fin (3 * l + 1)))‖ := by
        gcongr
        exact norm_listShift_mulVec_le p _ _
    _ ≤ 26 * (26 * ‖(toLp p y : FinLp p (Fin (3 * l + 1)))‖) := by
        gcongr
        exact norm_flatW_mulVec_le hl _
    _ = 676 * ‖(toLp p y : FinLp p (Fin (3 * l + 1)))‖ := by ring

/-- `‖Jv - v‖ ≤ 4 / l`. -/
theorem norm_shift_flatVec_sub_le (hl : 0 < l) :
    ‖(toLp p (listShift (3 * l + 1) *ᵥ flatVec p l - flatVec p l) :
      FinLp p (Fin (3 * l + 1)))‖ ≤ 4 / l := by
  have ha := flatAmp_pos (p := p) hl
  have hl' : (0 : ℝ) < l := by exact_mod_cast hl
  have hentry : ∀ i : Fin (3 * l + 1),
      ‖(listShift (3 * l + 1) *ᵥ flatVec p l - flatVec p l) i‖ ≤ flatAmp p l / l := by
    intro i
    rw [Pi.sub_apply]
    refine Fin.cases ?_ (fun k => ?_) i
    · rw [listShift_mulVec_zero, flatVec_zero, sub_zero, norm_zero]
      positivity
    · rw [listShift_mulVec_succ, flatVec, flatVec, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_eq_abs, ← mul_sub, abs_mul, abs_of_pos ha, div_eq_mul_one_div]
      gcongr
      rw [abs_sub_comm]
      simpa using abs_trap_succ_sub_le hl k
  refine (norm_le_mul_card_rpow (by positivity) fun i => hentry i).trans ?_
  calc flatAmp p l / l * ((Fintype.card (Fin (3 * l + 1)) : ℕ) : ℝ) ^ p.toReal⁻¹
      ≤ flatAmp p l / l * (4 * l) ^ p.toReal⁻¹ :=
        mul_le_mul_of_nonneg_left (card_fin_le hl _ (toReal_inv_nonneg p)) (by positivity)
    _ = (flatAmp p l * (4 * l) ^ p.toReal⁻¹) / l := by ring
    _ ≤ 4 / l := div_le_div_of_nonneg_right (flat_bound_one p hl) hl'.le

/-- `|(fJ - f) ⬝ x| ≤ (4 / l) ‖x‖`. -/
theorem norm_shift_flatFun_sub_dotProduct_le (hl : 0 < l) (x : FinLp p (Fin (3 * l + 1))) :
    ‖(flatFun p l ᵥ* listShift (3 * l + 1) - flatFun p l) ⬝ᵥ ofLp x‖ ≤ 4 / l * ‖x‖ := by
  have ha := flatAmp_pos (p := p) hl
  have hS := trapSq_pos hl
  have hl' : (0 : ℝ) < l := by exact_mod_cast hl
  have hc : ∀ j : Fin (3 * l + 1), (flatFun p l ᵥ* listShift (3 * l + 1)) j =
      ((trap l (j + 1) / (flatAmp p l * trapSq l) : ℝ) : ℂ) := by
    intro j
    rw [vecMul_listShift_apply]
    by_cases hj : (j : ℕ) + 1 < 3 * l + 1
    · rw [Finset.sum_eq_single ⟨j + 1, hj⟩]
      · simp [flatFun]
      · intro i _ hi
        rw [ite_eq_right]
        intro h
        exact hi (Fin.ext h)
      · simp
    · rw [Finset.sum_eq_zero fun i _ => ?_, trap_of_le (by omega), zero_div,
        Complex.ofReal_zero]
      rw [ite_eq_right]
      intro h
      have := i.2
      omega
  have hentry : ∀ j : Fin (3 * l + 1),
      ‖(flatFun p l ᵥ* listShift (3 * l + 1) - flatFun p l) j‖ ≤
        (l : ℝ) ^ p.toReal⁻¹ / l / l := by
    intro j
    rw [Pi.sub_apply, hc, flatFun, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      ← sub_div, abs_div, abs_of_pos (by positivity : 0 < flatAmp p l * trapSq l)]
    calc |trap l (j + 1) - trap l j| / (flatAmp p l * trapSq l)
        ≤ (1 / l) / (flatAmp p l * l) := by
          gcongr
          · exact abs_trap_succ_sub_le hl j
          · exact le_sum_trap_sq hl
      _ = (l : ℝ) ^ p.toReal⁻¹ / l / l := by
          rw [flatAmp, Real.rpow_neg hl'.le]
          field_simp
  refine (norm_dotProduct_le (by positivity) hentry x).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg x)
  calc (l : ℝ) ^ p.toReal⁻¹ / l / l * ((Fintype.card (Fin (3 * l + 1)) : ℕ) : ℝ) ^
        (1 - p.toReal⁻¹)
      ≤ (l : ℝ) ^ p.toReal⁻¹ / l / l * (4 * l) ^ (1 - p.toReal⁻¹) :=
        mul_le_mul_of_nonneg_left
          (card_fin_le hl _ (by linarith [toReal_inv_le_one p])) (by positivity)
    _ = ((l : ℝ) ^ p.toReal⁻¹ / l * (4 * l) ^ (1 - p.toReal⁻¹)) / l := by ring
    _ ≤ 4 / l := div_le_div_of_nonneg_right (flat_bound_two p hl) hl'.le

end Flat

/-! ### The model `C̃ = P₀ + (1 - P₀) C (1 - P₀)` -/

section Model

variable {n : ℕ}

/-- The compression `(1 - P₀) C (1 - P₀)` of `C` to the coordinates other than `0`. -/
def listCore (C : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  (1 - single 0 0 1) * C * (1 - single 0 0 1)

/-- The model `C̃ = P₀ + (1 - P₀) C (1 - P₀)` of `C`. -/
def listModel (C : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  single 0 0 1 + listCore C

theorem one_sub_single_mulVec_apply (y : Fin (n + 1) → ℂ) (i : Fin (n + 1)) :
    ((1 - single 0 0 (1 : ℂ)) *ᵥ y) i = if i = 0 then 0 else y i := by
  rw [sub_mulVec, one_mulVec, single_mulVec, Pi.sub_apply]
  by_cases hi : i = 0
  · subst hi
    simp
  · simp [hi]

theorem single_mulVec_eq_smul (y : Fin (n + 1) → ℂ) :
    single (0 : Fin (n + 1)) 0 (1 : ℂ) *ᵥ y = y 0 • Pi.single 0 1 := by
  rw [single_mulVec, one_mul, ← Pi.single_smul', smul_eq_mul, mul_one]
  rfl

theorem listCore_apply (C : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (i j : Fin (n + 1)) :
    listCore C i j = if i = 0 ∨ j = 0 then 0 else C i j := by
  simp only [listCore, Matrix.mul_apply, Matrix.sub_apply, Matrix.one_apply, single_apply]
  by_cases hi : i = 0 <;> by_cases hj : j = 0 <;> simp [hi, hj, Finset.sum_ite_eq, eq_comm]

theorem listModel_apply (C : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (i j : Fin (n + 1)) :
    listModel C i j =
      if i = 0 ∧ j = 0 then 1 else if i = 0 ∨ j = 0 then 0 else C i j := by
  rw [listModel, Matrix.add_apply, listCore_apply, single_apply]
  by_cases hi : i = 0 <;> by_cases hj : j = 0 <;> simp [hi, hj, eq_comm]

theorem norm_one_sub_single_mulVec_le (p : ℝ≥0∞) [Fact (1 ≤ p)] (y : Fin (n + 1) → ℂ) :
    ‖(toLp p ((1 - single 0 0 (1 : ℂ)) *ᵥ y) : FinLp p (Fin (n + 1)))‖ ≤
      ‖(toLp p y : FinLp p (Fin (n + 1)))‖ := by
  refine norm_le_norm_of_norm_apply_le fun i => ?_
  simp only [one_sub_single_mulVec_apply]
  split_ifs <;> simp

end Model

section Main

variable {p : ℝ≥0∞} [Fact (1 ≤ p)] {l : ℕ}

theorem norm_listCore_flatC_le (hl : 0 < l) : ‖lpOp p (listCore (flatC p l))‖ ≤ 676 := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun x => ?_
  rw [lpOp_apply, listCore, ← mulVec_mulVec, ← mulVec_mulVec]
  calc _ ≤ ‖(toLp p (flatC p l *ᵥ (1 - single 0 0 1) *ᵥ ofLp x) :
        FinLp p (Fin (3 * l + 1)))‖ := norm_one_sub_single_mulVec_le p _
    _ ≤ 676 * ‖(toLp p ((1 - single 0 0 1) *ᵥ ofLp x) : FinLp p (Fin (3 * l + 1)))‖ :=
        norm_flatC_mulVec_le hl _
    _ ≤ 676 * ‖x‖ := by
        gcongr
        exact norm_one_sub_single_mulVec_le p _

theorem norm_flatC_sub_listModel_le (hl : 0 < l) :
    ‖lpOp p (flatC p l - listModel (flatC p l))‖ ≤ 208 / l := by
  have hl' : (0 : ℝ) < l := by exact_mod_cast hl
  have hsplit : flatC p l - listModel (flatC p l) = (flatC p l - 1) * single 0 0 1 +
      single 0 0 1 * flatC p l * (1 - single 0 0 1) := by
    simp only [listModel, listCore]
    noncomm_ring
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
  rw [lpOp_apply, hsplit, add_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec]
  obtain ⟨y', hy'def⟩ : ∃ y', (1 - single (0 : Fin (3 * l + 1)) 0 (1 : ℂ)) *ᵥ ofLp x = y' :=
    ⟨_, rfl⟩
  have hy' : y' 0 = 0 := by simp [← hy'def, one_sub_single_mulVec_apply]
  have hY : ‖(toLp p y' : FinLp p (Fin (3 * l + 1)))‖ ≤ ‖x‖ := by
    rw [← hy'def]
    exact norm_one_sub_single_mulVec_le p _
  rw [hy'def]
  -- the first term: `(C - 1) P₀ y = y₀ W (Jv - v)`
  have h1 : (flatC p l - 1) *ᵥ (single 0 0 1 *ᵥ ofLp x) =
      ofLp x 0 • (flatW p l *ᵥ (listShift (3 * l + 1) *ᵥ flatVec p l - flatVec p l)) := by
    rw [single_mulVec_eq_smul, mulVec_smul, sub_mulVec, one_mulVec, flatC, ← mulVec_mulVec,
      ← mulVec_mulVec, flatW_mulVec_e0, mulVec_sub, flatW_mulVec_flatVec hl]
  -- the second term: `P₀ C y' = ((fJ - f) ⬝ W y') e₀` as `y'₀ = 0`
  have h2 : single (0 : Fin (3 * l + 1)) 0 1 *ᵥ (flatC p l *ᵥ y') =
      ((flatFun p l ᵥ* listShift (3 * l + 1) - flatFun p l) ⬝ᵥ (flatW p l *ᵥ y')) •
        Pi.single 0 1 := by
    rw [single_mulVec_eq_smul]
    congr 1
    rw [flatC, ← mulVec_mulVec, ← mulVec_mulVec, flatW_mulVec_apply_zero, sub_dotProduct,
      flatFun_dotProduct_flatW hl, hy', sub_zero]
    exact dotProduct_mulVec _ _ _
  rw [h1, h2, toLp_add, toLp_smul, toLp_smul]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, PiLp.toLp_single, PiLp.norm_single, norm_one, mul_one]
  have e1 : ‖ofLp x 0‖ * ‖(toLp p (flatW p l *ᵥ (listShift (3 * l + 1) *ᵥ flatVec p l -
      flatVec p l)) : FinLp p (Fin (3 * l + 1)))‖ ≤ ‖x‖ * (26 * (4 / l)) := by
    refine mul_le_mul (PiLp.norm_apply_le x 0) ?_ (norm_nonneg _) (norm_nonneg _)
    refine (norm_flatW_mulVec_le hl _).trans ?_
    exact mul_le_mul_of_nonneg_left (norm_shift_flatVec_sub_le hl) (by norm_num)
  have e2 : ‖(flatFun p l ᵥ* listShift (3 * l + 1) - flatFun p l) ⬝ᵥ (flatW p l *ᵥ y')‖ ≤
      4 / l * (26 * ‖x‖) := by
    refine (norm_shift_flatFun_sub_dotProduct_le hl (toLp p (flatW p l *ᵥ y'))).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact (norm_flatW_mulVec_le hl y').trans (mul_le_mul_of_nonneg_left hY (by norm_num))
  calc _ ≤ ‖x‖ * (26 * (4 / l)) + 4 / l * (26 * ‖x‖) := add_le_add e1 e2
    _ = 208 / l * ‖x‖ := by ring

/-- **The one-list model.** For every `δ > 0` there is a nilpotent `C` on a list with
`‖C - C̃‖ ≤ δ` and `‖(1 - P₀) C (1 - P₀)‖ ≤ 676`, where `C̃ = P₀ + (1 - P₀) C (1 - P₀)`. -/
theorem exists_listModel (p : ℝ≥0∞) [Fact (1 ≤ p)] {δ : ℝ} (hδ : 0 < δ) :
    ∃ (n : ℕ) (C : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ), IsNilpotent C ∧
      ‖lpOp p (C - listModel C)‖ ≤ δ ∧ ‖lpOp p (listCore C)‖ ≤ 676 := by
  obtain ⟨l, hl⟩ := exists_nat_gt (208 / δ)
  have hl0 : 0 < l := by
    have : (0 : ℝ) < 208 / δ := by positivity
    exact_mod_cast this.trans hl
  refine ⟨3 * l, flatC p l, isNilpotent_flatC hl0, (norm_flatC_sub_listModel_le hl0).trans ?_,
    norm_listCore_flatC_le hl0⟩
  have hl' : (0 : ℝ) < l := by exact_mod_cast hl0
  rw [div_le_iff₀ hl']
  rw [div_lt_iff₀ hδ] at hl
  linarith

end Main

end TransitiveOperators
