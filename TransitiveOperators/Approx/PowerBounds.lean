module

public import TransitiveOperators.Basic.PolyLip

/-!
# Bounds for powers of perturbations and of compressions

Two elementary facts about powers, used to control the powers of compressions and of small
perturbations in the approximation of quasinilpotent operators by nilpotent ones.

* **POW.** In a normed ring, `‖xⁿ - yⁿ‖ ≤ n ‖x - y‖ max(‖x‖, ‖y‖)ⁿ⁻¹`. This is the form
  `‖aʲ - bʲ‖ ≤ j Cʲ⁻¹ ‖a - b‖` for `‖a‖, ‖b‖ ≤ C` already proved in `Basic/PolyLip.lean`
  (`norm_pow_sub_pow_le`, by the identity `aʲ⁺¹ - bʲ⁺¹ = a (aʲ - bʲ) + (a - b) bʲ` from `j = 1` on,
  so `‖1‖ = 1` is not needed and operators on a possibly trivial space are covered), with
  `C = max(‖x‖, ‖y‖)`. Mathlib's identity `Commute.geom_sum₂_mul` needs `x` and `y` to commute.
* **COMP.** If `(1 - p) a p = 0`, that is, `a` leaves the range of `p` invariant, then `a p = p a p`
  and `(1 - p) a = (1 - p) a (1 - p)`. Hence `(p a p)ᵐ = (a p)ᵐ = aᵐ p = p aᵐ p` and
  `((1 - p) a (1 - p))ᵐ = ((1 - p) a)ᵐ = (1 - p) aᵐ = (1 - p) aᵐ (1 - p)` for `m ≥ 1` (no
  idempotency is needed for these identities). For an orthogonal projection `P` on a Hilbert
  space, this gives `‖(P T P)ᵐ‖ ≤ ‖Tᵐ‖` and `‖((1 - P) T (1 - P))ᵐ‖ ≤ ‖Tᵐ‖`.

## Main results

* `norm_pow_sub_pow_le_max` (POW) and its corollary `norm_pow_le_of_norm_sub_le`.
* `corner_pow_eq_of_triangular`, `corner_pow_eq_of_triangular'` (COMP, algebraic form).
* `norm_corner_pow_le_of_triangular` (COMP, norm form).
-/

@[expose] public section

noncomputable section

namespace TransitiveOperators

section POW

variable {A : Type*} [NormedRing A]

/-- **POW.** In a normed ring, `‖xⁿ - yⁿ‖ ≤ n ‖x - y‖ max(‖x‖, ‖y‖)ⁿ⁻¹` (no `‖1‖ = 1` needed).
This is `norm_pow_sub_pow_le` of `Basic/PolyLip.lean` with `C = max(‖x‖, ‖y‖)`. -/
theorem norm_pow_sub_pow_le_max (x y : A) (n : ℕ) :
    ‖x ^ n - y ^ n‖ ≤ n * ‖x - y‖ * max ‖x‖ ‖y‖ ^ (n - 1) :=
  (norm_pow_sub_pow_le (le_max_left ‖x‖ ‖y‖) (le_max_right ‖x‖ ‖y‖) n).trans_eq (by ring)

/-- A corollary of POW: if `‖x - y‖ ≤ δ` and `‖x‖, ‖y‖ ≤ C`, then `‖xⁿ‖ ≤ ‖yⁿ‖ + n δ Cⁿ⁻¹`. -/
theorem norm_pow_le_of_norm_sub_le {x y : A} {δ C : ℝ} (hxy : ‖x - y‖ ≤ δ) (hx : ‖x‖ ≤ C)
    (hy : ‖y‖ ≤ C) (n : ℕ) : ‖x ^ n‖ ≤ ‖y ^ n‖ + n * δ * C ^ (n - 1) := by
  have hC : 0 ≤ C := (norm_nonneg x).trans hx
  calc ‖x ^ n‖ = ‖(x ^ n - y ^ n) + y ^ n‖ := by rw [sub_add_cancel]
    _ ≤ ‖x ^ n - y ^ n‖ + ‖y ^ n‖ := norm_add_le _ _
    _ ≤ n * C ^ (n - 1) * ‖x - y‖ + ‖y ^ n‖ := by
        gcongr
        exact norm_pow_sub_pow_le hx hy n
    _ ≤ n * C ^ (n - 1) * δ + ‖y ^ n‖ := by gcongr
    _ = ‖y ^ n‖ + n * δ * C ^ (n - 1) := by ring

end POW

section COMP

variable {R : Type*} [Ring R] {p a : R}

/-- If `a e = e a e`, then `(e a e)ᵐ = e aᵐ e` for `m ≥ 1`: both equal `aᵐ e`. -/
theorem corner_pow_eq_of_mul_eq {e : R} (h : a * e = e * a * e) {m : ℕ} (hm : 1 ≤ m) :
    (e * a * e) ^ m = e * a ^ m * e := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  -- `(a e)ᵏ⁺¹ = aᵏ⁺¹ e` and `aᵏ⁺¹ e = e aᵏ⁺¹ e`
  have h1 : ∀ k : ℕ, (a * e) ^ (k + 1) = a ^ (k + 1) * e := by
    intro k
    induction k with
    | zero => rw [zero_add, pow_one, pow_one]
    | succ k ih =>
      calc (a * e) ^ (k + 1 + 1) = (a * e) ^ (k + 1) * (a * e) := pow_succ _ _
        _ = a ^ (k + 1) * (e * a * e) := by rw [ih]; simp only [mul_assoc]
        _ = a ^ (k + 1) * (a * e) := by rw [← h]
        _ = a ^ (k + 1 + 1) * e := by rw [pow_succ a (k + 1)]; simp only [mul_assoc]
  have h2 : ∀ k : ℕ, a ^ (k + 1) * e = e * a ^ (k + 1) * e := by
    intro k
    induction k with
    | zero => rw [zero_add, pow_one]; exact h
    | succ k ih =>
      calc a ^ (k + 1 + 1) * e = a ^ (k + 1) * (a * e) := by
            rw [pow_succ a (k + 1), mul_assoc]
        _ = a ^ (k + 1) * e * a * e := by rw [h]; simp only [mul_assoc]
        _ = e * a ^ (k + 1) * (e * a * e) := by rw [ih]; simp only [mul_assoc]
        _ = e * a ^ (k + 1 + 1) * e := by rw [← h, pow_succ a (k + 1)]; simp only [mul_assoc]
  rw [← h, h1]
  exact h2 k

/-- If `e a = e a e`, then `(e a e)ᵐ = e aᵐ e` for `m ≥ 1`: both equal `e aᵐ`. -/
theorem corner_pow_eq_of_mul_eq' {e : R} (h : e * a = e * a * e) {m : ℕ} (hm : 1 ≤ m) :
    (e * a * e) ^ m = e * a ^ m * e := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  -- `(e a)ᵏ⁺¹ = e aᵏ⁺¹` and `e aᵏ⁺¹ = e aᵏ⁺¹ e`
  have h1 : ∀ k : ℕ, (e * a) ^ (k + 1) = e * a ^ (k + 1) := by
    intro k
    induction k with
    | zero => rw [zero_add, pow_one, pow_one]
    | succ k ih =>
      calc (e * a) ^ (k + 1 + 1) = (e * a) * (e * a) ^ (k + 1) := pow_succ' _ _
        _ = e * a * e * a ^ (k + 1) := by rw [ih]; simp only [mul_assoc]
        _ = e * a * a ^ (k + 1) := by rw [← h]
        _ = e * a ^ (k + 1 + 1) := by rw [pow_succ' a (k + 1)]; simp only [mul_assoc]
  have h2 : ∀ k : ℕ, e * a ^ (k + 1) = e * a ^ (k + 1) * e := by
    intro k
    induction k with
    | zero => rw [zero_add, pow_one]; exact h
    | succ k ih =>
      calc e * a ^ (k + 1 + 1) = (e * a) * a ^ (k + 1) := by
            rw [pow_succ' a (k + 1), mul_assoc]
        _ = e * a * e * a ^ (k + 1) := by
            rw [show e * a * a ^ (k + 1) = e * a * e * a ^ (k + 1) from
              congrArg (· * a ^ (k + 1)) h]
        _ = e * a * (e * a ^ (k + 1)) := by simp only [mul_assoc]
        _ = (e * a * e) * a ^ (k + 1) * e := by rw [ih]; simp only [mul_assoc]
        _ = e * a ^ (k + 1 + 1) * e := by rw [← h, pow_succ' a (k + 1)]; simp only [mul_assoc]
  rw [← h, h1]
  exact h2 k

/-- **COMP, upper corner.** If `(1 - p) a p = 0` (`a` leaves the range of `p` invariant), then
`(p a p)ᵐ = p aᵐ p` for `m ≥ 1`. -/
theorem corner_pow_eq_of_triangular (h : (1 - p) * a * p = 0) {m : ℕ} (hm : 1 ≤ m) :
    (p * a * p) ^ m = p * a ^ m * p := by
  refine corner_pow_eq_of_mul_eq ?_ hm
  rw [sub_mul, sub_mul, one_mul, sub_eq_zero] at h
  exact h

/-- **COMP, lower corner.** If `(1 - p) a p = 0` (`a` leaves the range of `p` invariant), then
`((1 - p) a (1 - p))ᵐ = (1 - p) aᵐ (1 - p)` for `m ≥ 1`. -/
theorem corner_pow_eq_of_triangular' (h : (1 - p) * a * p = 0) {m : ℕ} (hm : 1 ≤ m) :
    ((1 - p) * a * (1 - p)) ^ m = (1 - p) * a ^ m * (1 - p) := by
  refine corner_pow_eq_of_mul_eq' ?_ hm
  rw [mul_sub ((1 - p) * a), mul_one, h, sub_zero]

end COMP

section Operators

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **COMP, norm form.** If `P` is an orthogonal projection whose range is invariant under `T`
(`(1 - P) T P = 0`), then the powers of both diagonal compressions are bounded by those of `T`:
`‖(P T P)ᵐ‖ ≤ ‖Tᵐ‖` and `‖((1 - P) T (1 - P))ᵐ‖ ≤ ‖Tᵐ‖` for `m ≥ 1`. -/
theorem norm_corner_pow_le_of_triangular {P T : H →L[ℂ] H} (hP : IsStarProjection P)
    (h : (1 - P) * T * P = 0) {m : ℕ} (hm : 1 ≤ m) :
    ‖(P * T * P) ^ m‖ ≤ ‖T ^ m‖ ∧ ‖((1 - P) * T * (1 - P)) ^ m‖ ≤ ‖T ^ m‖ := by
  have hb : ∀ Q : H →L[ℂ] H, ‖Q‖ ≤ 1 → ‖Q * T ^ m * Q‖ ≤ ‖T ^ m‖ := fun Q hQ =>
    calc ‖Q * T ^ m * Q‖ ≤ ‖Q‖ * ‖T ^ m‖ * ‖Q‖ := norm_mul₃_le
      _ ≤ 1 * ‖T ^ m‖ * 1 := by gcongr
      _ = ‖T ^ m‖ := by rw [one_mul, mul_one]
  exact ⟨by rw [corner_pow_eq_of_triangular h hm]; exact hb P hP.norm_le,
    by rw [corner_pow_eq_of_triangular' h hm]; exact hb (1 - P) hP.one_sub.norm_le⟩

end Operators

end TransitiveOperators
