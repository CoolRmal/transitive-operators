module

public import TransitiveOperators.Inversion.CorrectionOps
public import TransitiveOperators.Inversion.Cycle

/-!
# The model of the finite correction: inverse orbit, functional and moments

For the model `B₀ = C ⊕ Y` on `ℓ^p(Fin (m + 1) ⊕ κ)`, with `C = Δ P Δ⁻¹` the weighted cycle,
the vectors `v_n = Δ_n e_n` (`n` mod `m + 1`) satisfy `B₀ v_{n+1} = v_n`, so
`B₀^{-n} e₀ = v_n` once `B₀` is invertible (`ringInverse_pow_cycVec`). The functional
`g = ∑_{1 ≤ i ≤ N} -r^i a_{i-1} e_i^*` has `‖g‖ ≤ ∑ r^(k+1) |a_k|`, `g v_0 = 0`,
`g v_{k+1} = -a_k` for `k < N` and `g v_{k+1} = 0` for `N ≤ k ≤ m`. Hence the moment sum of the
model is at most the tail `∑_{k ≥ N} s^(k+1) |a_k|` plus `‖g‖ r^{-N} s^(m+2)/(1 - s)`
(`sum_moment_model_le`).
-/

@[expose] public section

noncomputable section

open Matrix WithLp Fin.NatCast
open scoped ENNReal

namespace TransitiveOperators

variable (p : ℝ≥0∞) [Fact (1 ≤ p)] (m : ℕ) (r : ℝ) (N : ℕ) (κ : Type*) [Fintype κ]
  [DecidableEq κ]

/-- The orbit vectors `v_n = Δ_n e_n` (indices mod `m + 1`) on `Fin (m + 1) ⊕ κ`. -/
def cycVec (n : ℕ) : FinLp p (Fin (m + 1) ⊕ κ) :=
  PiLp.single p (Sum.inl (n : Fin (m + 1))) (cycWeight m r N n : ℂ)

variable {p m r N κ}

theorem norm_cycVec (hr : 0 < r) (n : ℕ) : ‖cycVec p m r N κ n‖ = cycWeight m r N n := by
  rw [cycVec, PiLp.norm_single, Complex.norm_real, Real.norm_of_nonneg
    (cycWeight_pos hr _).le]

omit [Fact (1 ≤ p)] [Fintype κ] in
theorem cycVec_zero (hN : N ≤ m) : cycVec p m r N κ 0 = PiLp.single p (Sum.inl 0) 1 := by
  rw [cycVec, Nat.cast_zero, cycWeight_zero hN, Complex.ofReal_one]

/-- `B₀ v_{n+1} = v_n`. -/
theorem lpOp_cycVec_succ (hr : 0 < r) (Y : Matrix κ κ ℂ) (n : ℕ) :
    lpOp p (fromBlocks (cycWShift m r N) 0 0 Y) (cycVec p m r N κ (n + 1)) =
      cycVec p m r N κ n := by
  ext i
  rw [lpOp_apply_apply, Finset.sum_eq_single (Sum.inl ((n + 1 : ℕ) : Fin (m + 1)))]
  · rw [cycVec, cycVec, PiLp.single_apply, PiLp.single_apply, if_pos rfl]
    rcases i with i | i
    · rw [fromBlocks_apply₁₁, cycWShift_apply, Equiv.coe_addRight, Nat.cast_succ]
      by_cases h : i = n
      · subst h
        rw [if_pos rfl, if_pos rfl, ← Complex.ofReal_mul,
          div_mul_cancel₀ _ (cycWeight_pos hr _).ne']
      · rw [if_neg (fun h' => h (add_right_cancel h').symm), if_neg (by simpa using h), zero_mul]
    · rw [fromBlocks_apply₂₁, Matrix.zero_apply, zero_mul, if_neg (by simp)]
  · intro b _ hb
    rw [cycVec, PiLp.single_apply, if_neg hb, mul_zero]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- The inverse orbit: `B₀^{-n} v_0 = v_n`. -/
theorem ringInverse_pow_cycVec (hr : 0 < r) (Y : Matrix κ κ ℂ)
    (hB : IsUnit (lpOp p (fromBlocks (cycWShift m r N) 0 0 Y))) (n : ℕ) :
    (Ring.inverse (lpOp p (fromBlocks (cycWShift m r N) 0 0 Y)) ^ n) (cycVec p m r N κ 0) =
      cycVec p m r N κ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, ← lpOp_cycVec_succ hr Y n, ← mul_apply_eq_comp,
      Ring.inverse_mul_cancel _ hB, one_apply_eq_self]

/-! ### The functional -/

variable (r) in
/-- The coefficients `g(e_n) = -r^n a_{n-1}` for `1 ≤ n ≤ N`, and `0` otherwise. -/
def corrCoeff (a : ℕ → ℂ) (N n : ℕ) : ℂ :=
  if 1 ≤ n ∧ n ≤ N then -((r : ℂ) ^ n * a (n - 1)) else 0

variable (p m r N κ) in
/-- The functional `g = ∑_n g(e_n) e_n^*` on the cycle block. -/
def corrFun (a : ℕ → ℂ) : FinLp p (Fin (m + 1) ⊕ κ) →L[ℂ] ℂ :=
  ∑ i : Fin (m + 1), corrCoeff r a N i • PiLp.proj p (fun _ => ℂ) (Sum.inl i)

omit [Fact (1 ≤ p)] [Fintype κ] [DecidableEq κ] in
theorem corrFun_apply (a : ℕ → ℂ) (y : FinLp p (Fin (m + 1) ⊕ κ)) :
    corrFun p m r N κ a y = ∑ i : Fin (m + 1), corrCoeff r a N i * y (Sum.inl i) := by
  simp [corrFun]

omit [Fact (1 ≤ p)] [Fintype κ] in
theorem corrFun_single (a : ℕ → ℂ) (j : Fin (m + 1)) (b : ℂ) :
    corrFun p m r N κ a (PiLp.single p (Sum.inl j) b) = corrCoeff r a N j * b := by
  rw [corrFun_apply, Finset.sum_eq_single j]
  · rw [PiLp.single_apply, if_pos rfl]
  · intro i _ hi
    rw [PiLp.single_apply, if_neg (by simpa using hi), mul_zero]
  · intro h
    exact absurd (Finset.mem_univ _) h

omit [DecidableEq κ] in
theorem norm_corrFun_le (hr : 0 < r) {s : ℝ} (hrs : r < s) (a : ℕ → ℂ)
    (ha : Summable fun k => s ^ (k + 1) * ‖a k‖) :
    ‖corrFun p m r N κ a‖ ≤ ∑' k, r ^ (k + 1) * ‖a k‖ := by
  have har : Summable fun k => r ^ (k + 1) * ‖a k‖ :=
    ha.of_nonneg_of_le (fun k => by positivity) fun k => by gcongr
  have hsum : ∑ i : Fin (m + 1), ‖corrCoeff r a N i‖ ≤ ∑' k, r ^ (k + 1) * ‖a k‖ := by
    rw [Fin.sum_univ_eq_sum_range (fun n => ‖corrCoeff r a N n‖), Finset.sum_range_succ']
    have h0 : corrCoeff r a N 0 = 0 := by simp [corrCoeff]
    rw [h0, norm_zero, add_zero]
    refine le_trans (Finset.sum_le_sum fun k _ => ?_)
      (har.sum_le_tsum (Finset.range m) fun k _ => by positivity)
    rw [corrCoeff]
    split_ifs
    · rw [norm_neg, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr.le,
        Nat.add_sub_cancel]
    · rw [norm_zero]
      positivity
  refine ContinuousLinearMap.opNorm_le_bound _ ((norm_nonneg _).trans
    (Finset.single_le_sum (fun i _ => norm_nonneg _) (Finset.mem_univ 0)) |>.trans hsum)
    fun y => ?_
  rw [corrFun_apply]
  calc ‖∑ i : Fin (m + 1), corrCoeff r a N i * y (Sum.inl i)‖
      ≤ ∑ i : Fin (m + 1), ‖corrCoeff r a N i‖ * ‖y‖ := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (PiLp.norm_apply_le y _) (norm_nonneg _)
    _ ≤ (∑' k, r ^ (k + 1) * ‖a k‖) * ‖y‖ := by
        rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right hsum (norm_nonneg _)

theorem corrFun_cycVec_zero (hN : N ≤ m) (a : ℕ → ℂ) :
    corrFun p m r N κ a (cycVec p m r N κ 0) = 0 := by
  rw [cycVec_zero hN, corrFun_single]
  simp [corrCoeff]

theorem corrFun_cycVec_of_lt (hN : N ≤ m) (hr : 0 < r) (a : ℕ → ℂ) {k : ℕ}
    (hk : k < N) : corrFun p m r N κ a (cycVec p m r N κ (k + 1)) = -a k := by
  have hv : (((k + 1 : ℕ) : Fin (m + 1)) : ℕ) = k + 1 := by
    rw [Fin.val_natCast, Nat.mod_eq_of_lt (by omega)]
  rw [cycVec, corrFun_single, cycWeight_of_le hN hr (by omega), hv, corrCoeff,
    if_pos ⟨by omega, by omega⟩, Nat.add_sub_cancel]
  have hrk : (r : ℂ) ^ (k + 1) ≠ 0 := pow_ne_zero _ (by exact_mod_cast hr.ne')
  push_cast
  field_simp

theorem corrFun_cycVec_of_le (a : ℕ → ℂ) {k : ℕ} (hk : N ≤ k) (hkm : k ≤ m) :
    corrFun p m r N κ a (cycVec p m r N κ (k + 1)) = 0 := by
  rw [cycVec, corrFun_single, corrCoeff, if_neg, zero_mul]
  rw [Fin.val_natCast]
  rcases Nat.lt_or_ge (k + 1) (m + 1) with h | h
  · rw [Nat.mod_eq_of_lt h]
    omega
  · rw [show k + 1 = m + 1 by omega, Nat.mod_self]
    omega

/-! ### The moments of the model -/

/-- A finite sum over `k ≥ N` is at most the tail series. -/
theorem sum_range_ite_le_tsum {f : ℕ → ℝ} (hf0 : ∀ k, 0 ≤ f k) (hf : Summable f) (N n : ℕ) :
    ∑ k ∈ Finset.range n, (if N ≤ k then f k else 0) ≤ ∑' j, f (j + N) := by
  rw [← Finset.sum_filter]
  have hfil : (Finset.range n).filter (fun k => N ≤ k) = Finset.Ico N n := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    omega
  rw [hfil, Finset.sum_Ico_eq_sum_range]
  simp_rw [add_comm N]
  exact ((summable_nat_add_iff N).2 hf).sum_le_tsum _ fun j _ => hf0 _

/-- **The moments of the model.** -/
theorem sum_moment_model_le (hN : N ≤ m) (hr : 0 < r) (hr1 : r < 1) {s : ℝ} (hs0 : 0 ≤ s)
    (hs : s < 1) (a : ℕ → ℂ) (ha : Summable fun k => s ^ (k + 1) * ‖a k‖) {G : ℝ}
    (hG : ‖corrFun p m r N κ a‖ ≤ G) (n : ℕ) :
    ∑ k ∈ Finset.range n, s ^ (k + 1) * ‖a k + corrFun p m r N κ a (cycVec p m r N κ (k + 1))‖
      ≤ (∑' j, s ^ (j + N + 1) * ‖a (j + N)‖) + G * (r ^ N)⁻¹ * (s ^ (m + 2) / (1 - s)) := by
  have hG0 : 0 ≤ G := (norm_nonneg _).trans hG
  have hR0 : 0 ≤ (r ^ N)⁻¹ := by positivity
  have hterm : ∀ k, s ^ (k + 1) * ‖a k + corrFun p m r N κ a (cycVec p m r N κ (k + 1))‖ ≤
      (if N ≤ k then s ^ (k + 1) * ‖a k‖ else 0) +
        (if m + 1 ≤ k then G * (r ^ N)⁻¹ * s ^ (k + 1) else 0) := by
    intro k
    by_cases hkN : N ≤ k
    · rw [if_pos hkN]
      by_cases hkm : m + 1 ≤ k
      · rw [if_pos hkm]
        have hv : ‖corrFun p m r N κ a (cycVec p m r N κ (k + 1))‖ ≤ G * (r ^ N)⁻¹ := by
          refine ((corrFun p m r N κ a).le_opNorm _).trans ?_
          rw [norm_cycVec hr]
          exact mul_le_mul hG (cycWeight_le hN hr hr1 _) (cycWeight_pos hr _).le hG0
        calc s ^ (k + 1) * ‖a k + corrFun p m r N κ a (cycVec p m r N κ (k + 1))‖
            ≤ s ^ (k + 1) * (‖a k‖ + G * (r ^ N)⁻¹) := by
              gcongr
              exact (norm_add_le _ _).trans (by gcongr)
          _ = _ := by ring
      · rw [if_neg hkm, add_zero, corrFun_cycVec_of_le a hkN (by omega), add_zero]
    · rw [if_neg hkN, corrFun_cycVec_of_lt hN hr a (by omega), add_neg_cancel, norm_zero,
        mul_zero, zero_add]
      split_ifs <;> positivity
  have hgeom : Summable fun k : ℕ => G * (r ^ N)⁻¹ * s ^ (k + 1) :=
    ((summable_geometric_of_lt_one hs0 hs).mul_left s |>.congr fun k => by ring).mul_left _
  calc _ ≤ ∑ k ∈ Finset.range n, ((if N ≤ k then s ^ (k + 1) * ‖a k‖ else 0) +
        (if m + 1 ≤ k then G * (r ^ N)⁻¹ * s ^ (k + 1) else 0)) := Finset.sum_le_sum fun k _ =>
          hterm k
    _ = _ := Finset.sum_add_distrib
    _ ≤ (∑' j, s ^ (j + N + 1) * ‖a (j + N)‖) +
        ∑' j, G * (r ^ N)⁻¹ * s ^ (j + (m + 1) + 1) := by
        gcongr
        · exact sum_range_ite_le_tsum (fun k => by positivity) ha N n
        · exact sum_range_ite_le_tsum (fun k => by positivity) hgeom (m + 1) n
    _ = _ := by
        congr 1
        rw [tsum_mul_left]
        congr 1
        have : (fun j : ℕ => s ^ (j + (m + 1) + 1)) = fun j => s ^ (m + 2) * s ^ j := by
          ext j
          ring
        rw [this, tsum_mul_left, tsum_geometric_of_lt_one hs0 hs]
        ring

end TransitiveOperators
