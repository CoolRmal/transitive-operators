module

public import Mathlib

/-!
# A lower bound for Krylov chains

If `T ^ n` is large on a vector while `T ^ (n + 1)` is small in operator norm, the resulting
Krylov chain has a dimension-independent lower bound. The proof rescales the coefficients and
chooses a maximal rescaled coefficient. Applying the complementary power of `T` separates
that term from the earlier coefficients and from the small higher powers of `T`.
-/

@[expose] public section

namespace TransitiveOperators

open scoped BigOperators

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [Nontrivial X]

private theorem norm_apply_pow_le_of_le {T : X →L[ℂ] X} {B : ℝ} (hB : ‖T‖ ≤ B)
    {v : X} (hv : ‖v‖ ≤ 1) (j : ℕ) : ‖(T ^ j) v‖ ≤ B ^ j := by
  calc
    ‖(T ^ j) v‖ ≤ ‖T ^ j‖ * ‖v‖ := (T ^ j).le_opNorm v
    _ ≤ ‖T ^ j‖ := mul_le_of_le_one_right (norm_nonneg _) hv
    _ ≤ ‖T‖ ^ j := norm_pow_le T j
    _ ≤ B ^ j := pow_le_pow_left₀ (norm_nonneg _) hB j

/-- If `T ^ n` is large on `v`, and `T ^ (n + 1)` sufficiently small, then every coefficient
of the first `n + 1` orbit vectors is bounded in terms of the norm of their linear combination. -/
theorem krylovChain_lower_bound {n : ℕ} (T : X →L[ℂ] X) (v : X) (hv : ‖v‖ ≤ 1)
    {B c r : ℝ} (hB : ‖T‖ ≤ B) (hB1 : 1 ≤ B) (hc : 0 < c)
    (hr : 0 < r) (hr1 : r ≤ 1) (hlarge : c ≤ ‖(T ^ n) v‖)
    (hsmall₁ : r * B ^ n ≤ c / (2 * (n + 1)))
    (hsmall₂ : ‖T ^ (n + 1)‖ * B ^ n ≤ c / (2 * (n + 1)) * r ^ n)
    (a : Fin (n + 1) → ℂ) (i : Fin (n + 1)) :
    (c / 2) * r ^ n * ‖a i‖ ≤ B ^ n * ‖∑ k, a k • (T ^ (k : ℕ)) v‖ := by
  classical
  set e : ℝ := c / (2 * (n + 1))
  have he : 0 ≤ e := by dsimp [e]; positivity
  have hen : (n + 1 : ℝ) * e = c / 2 := by
    dsimp [e]
    field_simp
  obtain ⟨j, _, hj⟩ := Finset.exists_max_image Finset.univ
    (fun k : Fin (n + 1) => r ^ (k : ℕ) * ‖a k‖) (Finset.univ_nonempty)
  have hmax (k : Fin (n + 1)) : r ^ (k : ℕ) * ‖a k‖ ≤ r ^ (j : ℕ) * ‖a j‖ :=
    hj k (Finset.mem_univ k)
  have hall (k : Fin (n + 1)) : r ^ n * ‖a k‖ ≤ ‖a j‖ := by
    calc
      r ^ n * ‖a k‖ ≤ r ^ (k : ℕ) * ‖a k‖ := mul_le_mul_of_nonneg_right
        (pow_le_pow_of_le_one hr.le hr1 (by omega)) (norm_nonneg _)
      _ ≤ r ^ (j : ℕ) * ‖a j‖ := hmax k
      _ ≤ ‖a j‖ := mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ hr.le hr1)
  have hprior (k : Fin (n + 1)) (hkj : k < j) : ‖a k‖ ≤ r * ‖a j‖ := by
    apply le_of_mul_le_mul_left ?_ (pow_pos hr (k : ℕ))
    calc
      r ^ (k : ℕ) * ‖a k‖ ≤ r ^ (j : ℕ) * ‖a j‖ := hmax k
      _ ≤ r ^ ((k : ℕ) + 1) * ‖a j‖ := mul_le_mul_of_nonneg_right
        (pow_le_pow_of_le_one hr.le hr1 (by omega)) (norm_nonneg _)
      _ = r ^ (k : ℕ) * (r * ‖a j‖) := by rw [pow_succ, mul_assoc]
  set w : Fin (n + 1) → X := fun k => a k • (T ^ (n - (j : ℕ) + (k : ℕ))) v
  have herror (k : Fin (n + 1)) (hkj : k ≠ j) : ‖w k‖ ≤ e * ‖a j‖ := by
    rw [show ‖w k‖ = ‖a k‖ * ‖(T ^ (n - (j : ℕ) + (k : ℕ))) v‖ from norm_smul _ _]
    rcases lt_or_gt_of_ne hkj with hlt | hgt
    · have hpow : ‖(T ^ (n - (j : ℕ) + (k : ℕ))) v‖ ≤ B ^ n :=
        (norm_apply_pow_le_of_le hB hv _).trans (pow_le_pow_right₀ hB1 (by omega))
      calc
        ‖a k‖ * ‖(T ^ (n - (j : ℕ) + (k : ℕ))) v‖ ≤ (r * ‖a j‖) * B ^ n :=
          mul_le_mul (hprior k hlt) hpow (norm_nonneg _) (by positivity)
        _ = (r * B ^ n) * ‖a j‖ := by ring
        _ ≤ e * ‖a j‖ := mul_le_mul_of_nonneg_right hsmall₁ (norm_nonneg _)
    · have hexp : n - (j : ℕ) + (k : ℕ) = (n + 1) + ((k : ℕ) - ((j : ℕ) + 1)) := by omega
      have hpow : ‖(T ^ (n - (j : ℕ) + (k : ℕ))) v‖ ≤ ‖T ^ (n + 1)‖ * B ^ n := by
        rw [hexp, pow_add, mul_apply_eq_comp]
        apply ((T ^ (n + 1)).le_opNorm _).trans
        exact mul_le_mul_of_nonneg_left ((norm_apply_pow_le_of_le hB hv _).trans
          (pow_le_pow_right₀ hB1 (by omega))) (norm_nonneg _)
      calc
        ‖a k‖ * ‖(T ^ (n - (j : ℕ) + (k : ℕ))) v‖ ≤ ‖a k‖ * (‖T ^ (n + 1)‖ * B ^ n) :=
          mul_le_mul_of_nonneg_left hpow (norm_nonneg _)
        _ ≤ ‖a k‖ * (e * r ^ n) := mul_le_mul_of_nonneg_left hsmall₂ (norm_nonneg _)
        _ = e * (r ^ n * ‖a k‖) := by ring
        _ ≤ e * ‖a j‖ := mul_le_mul_of_nonneg_left (hall k) he
  have hwj : c * ‖a j‖ ≤ ‖w j‖ := by
    dsimp [w]
    rw [show n - (j : ℕ) + (j : ℕ) = n by omega, norm_smul, mul_comm c]
    exact mul_le_mul_of_nonneg_left hlarge (norm_nonneg _)
  have hsum : ‖∑ k ∈ Finset.univ.erase j, w k‖ ≤ (c / 2) * ‖a j‖ := by
    calc
      ‖∑ k ∈ Finset.univ.erase j, w k‖ ≤ ∑ k ∈ Finset.univ.erase j, ‖w k‖ := norm_sum_le _ _
      _ ≤ ∑ k ∈ Finset.univ.erase j, e * ‖a j‖ :=
        Finset.sum_le_sum fun k hk => herror k (Finset.ne_of_mem_erase hk)
      _ ≤ ∑ _k : Fin (n + 1), e * ‖a j‖ :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => by positivity
      _ = (c / 2) * ‖a j‖ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          Nat.cast_add, Nat.cast_one]
        rw [← mul_assoc, hen]
  have hjLower : (c / 2) * ‖a j‖ ≤ ‖∑ k, w k‖ := by
    have heq : (∑ k, w k) - ∑ k ∈ Finset.univ.erase j, w k = w j := by
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j), add_sub_cancel_left]
    have := hwj.trans (heq ▸ norm_sub_le (∑ k, w k) (∑ k ∈ Finset.univ.erase j, w k))
    linarith
  have hwSum : (∑ k, w k) = (T ^ (n - (j : ℕ))) (∑ k, a k • (T ^ (k : ℕ)) v) := by
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [map_smul, ← mul_apply_eq_comp, ← pow_add]
  calc
    (c / 2) * r ^ n * ‖a i‖ ≤ (c / 2) * ‖a j‖ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (hall i) (by positivity)
    _ ≤ ‖∑ k, w k‖ := hjLower
    _ ≤ B ^ n * ‖∑ k, a k • (T ^ (k : ℕ)) v‖ := by
      rw [hwSum]
      refine ((T ^ (n - (j : ℕ))).le_opNorm _).trans ?_
      exact mul_le_mul_of_nonneg_right ((norm_pow_le _ _).trans <|
        (pow_le_pow_left₀ (norm_nonneg _) hB _).trans
          (pow_le_pow_right₀ hB1 (by omega))) (norm_nonneg _)

end TransitiveOperators
