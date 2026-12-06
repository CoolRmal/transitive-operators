module

public import Mathlib

/-!
# The weighted cycle of the finite correction

On `Fin (m + 1)` (indices mod `m + 1`) let `P` be the cyclic shift `(P x)_i = x_{i+1}`. With
`ω = e^{2πi/(m+1)}` and `ζ_j = ω^j` the transposed Vandermonde matrix `V_{ij} = ζ_j^i` satisfies
`P V = V diag(ζ)` and is invertible (`ζ` is injective), so `P = V diag(ζ) V⁻¹`. The roots `ζ_j`
are `2π/(m+1)`-dense in the unit circle (`exists_cycEig_near`).

The weighted cycle is `C = Δ P Δ⁻¹` for the positive diagonal `Δ_i = r^{-f(i)}`, where
`f(i) = min(i, c (m + 1 - i))` and `c = N/(m + 1 - N)`. Then `Δ_0 = 1`, `Δ_i = r^{-i}` for
`i ≤ N`, `1 ≤ Δ ≤ r^{-N}`, and `C` is the weighted shift with weights `Δ_i/Δ_{i+1}` between `r`
and `r^{-c}` (`cycWeight_div_le`, `le_cycWeight_div`).
-/

@[expose] public section

noncomputable section

open Matrix Complex
open scoped Real

namespace TransitiveOperators

variable (m : ℕ)

/-! ### Roots of unity and the Vandermonde matrix -/

/-- The primitive root `ω = e^{2πi/(m+1)}`. -/
def cycRoot : ℂ := exp (2 * π * I / (m + 1 : ℕ))

theorem isPrimitiveRoot_cycRoot : IsPrimitiveRoot (cycRoot m) (m + 1) :=
  isPrimitiveRoot_exp (m + 1) (Nat.succ_ne_zero m)

/-- The eigenvalues `ζ_j = ω^j` of the cyclic shift. -/
def cycEig (j : Fin (m + 1)) : ℂ := cycRoot m ^ (j : ℕ)

theorem cycEig_injective : Function.Injective (cycEig m) := fun i j h =>
  Fin.ext ((isPrimitiveRoot_cycRoot m).pow_inj i.isLt j.isLt h)

theorem norm_cycEig (j : Fin (m + 1)) : ‖cycEig m j‖ = 1 := by
  rw [cycEig, norm_pow, (isPrimitiveRoot_cycRoot m).norm'_eq_one (Nat.succ_ne_zero m), one_pow]

theorem cycEig_pow_card (j : Fin (m + 1)) : cycEig m j ^ (m + 1) = 1 := by
  rw [cycEig, ← pow_mul, mul_comm, pow_mul, (isPrimitiveRoot_cycRoot m).pow_eq_one, one_pow]

/-- The cyclic shift `(P x)_i = x_{i+1}`. -/
def cycShift : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ := fun i j => if j = i + 1 then 1 else 0

theorem cycShift_apply (i j : Fin (m + 1)) :
    cycShift m i j = if j = Equiv.addRight 1 i then 1 else 0 :=
  rfl

/-- The transposed Vandermonde matrix `V_{ij} = ζ_j^i`. -/
def cycVandermonde : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ := (vandermonde (cycEig m))ᵀ

theorem cycVandermonde_apply (i j : Fin (m + 1)) :
    cycVandermonde m i j = cycEig m j ^ (i : ℕ) :=
  rfl

theorem isUnit_det_cycVandermonde : IsUnit (cycVandermonde m).det := by
  rw [isUnit_iff_ne_zero, cycVandermonde, det_transpose]
  exact det_vandermonde_ne_zero_iff.2 (cycEig_injective m)

theorem cycShift_mul_cycVandermonde :
    cycShift m * cycVandermonde m = cycVandermonde m * diagonal (cycEig m) := by
  ext i j
  rw [Matrix.mul_apply, mul_diagonal]
  simp only [cycShift, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true, cycVandermonde_apply]
  rw [← pow_succ, pow_eq_pow_mod ((i : ℕ) + 1) (cycEig_pow_card m j)]
  congr 1
  rw [Fin.val_add_one]
  split_ifs with h
  · subst h
    simp
  · rw [Nat.mod_eq_of_lt (by have := Fin.val_lt_last h; omega)]

/-- **Diagonalization of the cyclic shift.** -/
theorem cycShift_eq :
    cycShift m = cycVandermonde m * diagonal (cycEig m) * (cycVandermonde m)⁻¹ := by
  rw [← cycShift_mul_cycVandermonde, mul_assoc,
    mul_nonsing_inv _ (isUnit_det_cycVandermonde m), mul_one]

/-- The roots of unity are `2π/(m+1)`-dense in the unit circle. -/
theorem exists_cycEig_near {ν : ℂ} (hν : ‖ν‖ = 1) :
    ∃ j, ‖cycEig m j - ν‖ ≤ 2 * π / (m + 1) := by
  have hM : (0 : ℝ) < m + 1 := by positivity
  set x : ℝ := arg ν * (m + 1) / (2 * π) with hx
  set n : ℤ := ⌊x⌋ with hn
  obtain ⟨t, ht0, htlt, htq⟩ : ∃ t : ℤ, 0 ≤ t ∧ t < (m : ℤ) + 1 ∧
      t = n - ((m : ℤ) + 1) * (n / ((m : ℤ) + 1)) :=
    ⟨_, Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ (by omega), Int.emod_def _ _⟩
  set y : ℝ := 2 * π * (n - x) / (m + 1) with hy
  refine ⟨⟨t.toNat, by omega⟩, ?_⟩
  have hνe : ν = exp (arg ν * I) := by
    conv_lhs => rw [← norm_mul_exp_arg_mul_I ν, hν]
    simp
  clear_value y
  have key : cycEig m ⟨t.toNat, by omega⟩ = ν * exp (I * y) := by
    rw [cycEig, cycRoot, ← exp_natCast_mul, hνe, ← exp_add, exp_eq_exp_iff_exists_int]
    refine ⟨-(n / ((m : ℤ) + 1)), ?_⟩
    have hcast : ((t.toNat : ℕ) : ℂ) = ((n - ((m : ℤ) + 1) * (n / ((m : ℤ) + 1)) : ℤ) : ℂ) := by
      rw [← htq, ← Int.cast_natCast, Int.toNat_of_nonneg ht0]
    rw [Fin.val_mk, hcast, hy, hx]
    push_cast
    have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    have hM' : ((m : ℂ) + 1) ≠ 0 := by exact_mod_cast hM.ne'
    field_simp
    ring
  have hyle : ‖y‖ ≤ 2 * π / (m + 1) := by
    have h1 : (n : ℝ) ≤ x := Int.floor_le x
    have h2 : x < n + 1 := Int.lt_floor_add_one x
    rw [hy, Real.norm_eq_abs, abs_div, abs_of_pos hM, abs_mul, abs_of_pos Real.two_pi_pos]
    refine div_le_div_of_nonneg_right (mul_le_of_le_one_right Real.two_pi_pos.le ?_) hM.le
    rw [abs_le]
    constructor <;> linarith
  rw [key, ← mul_sub_one, norm_mul, hν, one_mul]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le.trans hyle

/-! ### The weights -/

variable (r : ℝ) (N : ℕ)

/-- The exponent `f(i) = min(i, c (m + 1 - i))` with `c = N/(m + 1 - N)`. -/
def cycExp (i : Fin (m + 1)) : ℝ := min (i : ℝ) (N / ((m : ℝ) + 1 - N) * ((m : ℝ) + 1 - i))

/-- The diagonal `Δ_i = r^{-f(i)}`. -/
def cycWeight (i : Fin (m + 1)) : ℝ := r ^ (-cycExp m N i)

variable {m N}

section Exp

variable (hN : N ≤ m)
include hN

theorem cycExp_nonneg (i : Fin (m + 1)) : 0 ≤ cycExp m N i := by
  have hi : (i : ℝ) ≤ m := by exact_mod_cast Nat.lt_succ_iff.1 i.isLt
  have hNm : (N : ℝ) ≤ m := by exact_mod_cast hN
  refine le_min (Nat.cast_nonneg _) (mul_nonneg (div_nonneg (Nat.cast_nonneg _) ?_) ?_) <;>
    linarith

theorem cycExp_le (i : Fin (m + 1)) : cycExp m N i ≤ N := by
  have hNm : (N : ℝ) ≤ m := by exact_mod_cast hN
  by_cases hiN : (i : ℝ) ≤ N
  · exact (min_le_left _ _).trans hiN
  · refine (min_le_right _ _).trans ?_
    have hpos : (0 : ℝ) < m + 1 - N := by linarith
    have hiN' : (N : ℝ) ≤ i := le_of_lt (not_le.1 hiN)
    calc (N : ℝ) / (m + 1 - N) * (m + 1 - i) ≤ N / (m + 1 - N) * (m + 1 - N) :=
          mul_le_mul_of_nonneg_left (by linarith) (div_nonneg (Nat.cast_nonneg _) hpos.le)
      _ = N := div_mul_cancel₀ _ hpos.ne'

theorem cycExp_of_le {i : Fin (m + 1)} (hi : (i : ℕ) ≤ N) : cycExp m N i = i := by
  have hNm : (N : ℝ) ≤ m := by exact_mod_cast hN
  have hiN : (i : ℝ) ≤ N := by exact_mod_cast hi
  have hpos : (0 : ℝ) < m + 1 - N := by linarith
  refine min_eq_left ?_
  rw [div_mul_eq_mul_div, le_div_iff₀ hpos]
  nlinarith

theorem cycExp_zero : cycExp m N 0 = 0 := by
  rw [cycExp_of_le hN (by simp)]
  simp

/-- The increments of `f` lie in `[-c, 1]`. -/
theorem cycExp_succ_sub_mem (i : Fin (m + 1)) :
    -(N / ((m : ℝ) + 1 - N)) ≤ cycExp m N (i + 1) - cycExp m N i ∧
      cycExp m N (i + 1) - cycExp m N i ≤ 1 := by
  have hNm : (N : ℝ) ≤ m := by exact_mod_cast hN
  have hpos : (0 : ℝ) < m + 1 - N := by linarith
  have hc : 0 ≤ (N : ℝ) / (m + 1 - N) := div_nonneg (Nat.cast_nonneg _) hpos.le
  set c := (N : ℝ) / (m + 1 - N) with hcdef
  by_cases hi : i = Fin.last m
  · subst hi
    have h0 : Fin.last m + 1 = 0 := Fin.last_add_one m
    rw [h0, cycExp_zero hN]
    have hl : cycExp m N (Fin.last m) = min (m : ℝ) c := by
      simp [cycExp, Fin.val_last, hcdef]
    rw [hl]
    constructor
    · linarith [min_le_right (m : ℝ) c]
    · linarith [le_min (Nat.cast_nonneg m : (0 : ℝ) ≤ m) hc]
  · have hv : ((i + 1 : Fin (m + 1)) : ℕ) = (i : ℕ) + 1 := by
      rw [Fin.val_add_one, ite_eq_right_iff.2 fun h => absurd h hi]
    simp only [cycExp, hv, Nat.cast_add, Nat.cast_one, ← hcdef]
    set t : ℝ := (i : ℝ)
    constructor
    · refine le_sub_iff_add_le.2 (le_min ?_ ?_)
      · linarith [min_le_left t (c * (m + 1 - t))]
      · nlinarith [min_le_right t (c * (m + 1 - t))]
    · refine sub_le_iff_le_add.2 ?_
      rcases min_choice t (c * (m + 1 - t)) with h | h <;> rw [h]
      · linarith [min_le_left (t + 1) (c * (m + 1 - (t + 1)))]
      · nlinarith [min_le_right (t + 1) (c * (m + 1 - (t + 1)))]

end Exp

section Weight

variable (hN : N ≤ m) {r} (hr : 0 < r) (hr1 : r < 1)
include hN hr hr1

omit hN hr1 in
theorem cycWeight_pos (i : Fin (m + 1)) : 0 < cycWeight m r N i := Real.rpow_pos_of_pos hr _

theorem one_le_cycWeight (i : Fin (m + 1)) : 1 ≤ cycWeight m r N i :=
  Real.one_le_rpow_of_pos_of_le_one_of_nonpos hr hr1.le (neg_nonpos.2 (cycExp_nonneg hN i))

theorem cycWeight_le (i : Fin (m + 1)) : cycWeight m r N i ≤ (r ^ N)⁻¹ := by
  rw [← Real.rpow_natCast, ← Real.rpow_neg hr.le]
  exact Real.rpow_le_rpow_of_exponent_ge hr hr1.le (neg_le_neg (cycExp_le hN i))

omit hr1 in
theorem cycWeight_of_le {i : Fin (m + 1)} (hi : (i : ℕ) ≤ N) :
    cycWeight m r N i = (r ^ (i : ℕ))⁻¹ := by
  rw [cycWeight, cycExp_of_le hN hi, Real.rpow_neg hr.le, Real.rpow_natCast]

omit hr hr1 in
theorem cycWeight_zero : cycWeight m r N 0 = 1 := by
  rw [cycWeight, cycExp_zero hN, neg_zero, Real.rpow_zero]

omit hN hr1 in
theorem cycWeight_div_eq (i : Fin (m + 1)) :
    cycWeight m r N i / cycWeight m r N (i + 1) =
      r ^ (cycExp m N (i + 1) - cycExp m N i) := by
  rw [cycWeight, cycWeight, ← Real.rpow_sub hr]
  ring_nf

theorem le_cycWeight_div (i : Fin (m + 1)) :
    r ≤ cycWeight m r N i / cycWeight m r N (i + 1) := by
  rw [cycWeight_div_eq hr]
  conv_lhs => rw [← Real.rpow_one r]
  exact Real.rpow_le_rpow_of_exponent_ge hr hr1.le (cycExp_succ_sub_mem hN i).2

theorem cycWeight_div_le (i : Fin (m + 1)) :
    cycWeight m r N i / cycWeight m r N (i + 1) ≤ r ^ (-(N / ((m : ℝ) + 1 - N))) := by
  rw [cycWeight_div_eq hr]
  exact Real.rpow_le_rpow_of_exponent_ge hr hr1.le (cycExp_succ_sub_mem hN i).1

end Weight

/-! ### The weighted cycle -/

variable (m N)

/-- The weighted cycle `C = Δ P Δ⁻¹`. -/
def cycWShift : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ :=
  diagonal (fun i => (cycWeight m r N i : ℂ)) * cycShift m *
    diagonal (fun i => ((cycWeight m r N i)⁻¹ : ℂ))

theorem cycWShift_apply (i j : Fin (m + 1)) :
    cycWShift m r N i j = if j = Equiv.addRight 1 i then
      ((cycWeight m r N i / cycWeight m r N (i + 1) : ℝ) : ℂ) else 0 := by
  rw [cycWShift, mul_diagonal, diagonal_mul, cycShift_apply]
  split_ifs with h
  · rw [h, Equiv.coe_addRight]
    push_cast
    ring
  · simp

end TransitiveOperators
