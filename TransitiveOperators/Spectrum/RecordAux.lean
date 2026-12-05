module

public import TransitiveOperators.Tower.Step

/-!
# General lemmas for the limit argument of §7

Small facts used in `Spectrum/Record*.lean` that do not mention the record itself:

* `isUnit_of_norm_inverse_mul_lt`: a perturbation of a unit `a` of a complete normed ring by
  less than `1 / ‖a⁻¹‖` is a unit (Neumann series);
* `dist_le_of_forall_dist_succ_le`: a geometric bound `c (1/2)^(k+2)` on the increments from
  `m` on gives `dist (u m) (lim u) ≤ c (1/2)^(m+1)`;
* `norm_avg_le`: an average of vectors of norm at most `c` has norm at most `c`;
* `OrdStep.zero_lt_toReal`: every ordinary step forces `0 < p.toReal` (from the structure field
  `norm_rpow` alone);
* `OrdStep.one_le_toReal`: an ordinary step with a nonzero vector forces `1 ≤ p` (the `p`-sum of
  two copies of a vector would otherwise violate the triangle inequality);
* `OrdStep.midVec_sub_smul`: `midVec` is linear;
* `StepTower.algebraMap_sub_iterDiag`: `w - iterDiag W N A = iterDiag (w - W) N (w - A)`.
-/

@[expose] public section

noncomputable section

open Filter Topology Polynomial
open scoped ENNReal NNReal

namespace TransitiveOperators

/-- In a complete normed ring, `b` is a unit when it is closer to a unit `a` than
`1 / ‖a⁻¹‖`: `b = a (1 - a⁻¹ (a - b))` and the second factor is a unit by the Neumann series. -/
theorem isUnit_of_norm_inverse_mul_lt {R : Type*} [NormedRing R] [CompleteSpace R] {a b : R}
    (ha : IsUnit a) (h : ‖Ring.inverse a‖ * ‖b - a‖ < 1) : IsUnit b := by
  have hb : b = a * (1 - Ring.inverse a * (a - b)) := by
    rw [mul_sub, mul_one, ← mul_assoc, Ring.mul_inverse_cancel a ha, one_mul, sub_sub_cancel]
  rw [hb]
  refine ha.mul (isUnit_one_sub_of_norm_lt_one ?_)
  calc ‖Ring.inverse a * (a - b)‖ ≤ ‖Ring.inverse a‖ * ‖a - b‖ := norm_mul_le _ _
    _ = ‖Ring.inverse a‖ * ‖b - a‖ := by rw [norm_sub_rev]
    _ < 1 := h

/-- Increments of size at most `c (1/2)^(k+2)` from step `m` on put `u m` within
`c (1/2)^(m+1)` of the limit. -/
theorem dist_le_of_forall_dist_succ_le {α : Type*} [PseudoMetricSpace α] {u : ℕ → α} {a : α}
    (ha : Tendsto u atTop (𝓝 a)) {m : ℕ} {c : ℝ}
    (h : ∀ k, m ≤ k → dist (u k) (u (k + 1)) ≤ c * (1 / 2) ^ (k + 2)) :
    dist (u m) a ≤ c * (1 / 2) ^ (m + 1) := by
  have hshift : Tendsto (fun k => u (k + m)) atTop (𝓝 a) := (tendsto_add_atTop_iff_nat m).2 ha
  have key := dist_le_of_le_geometric_two_of_tendsto₀ (C := c * (1 / 2) ^ (m + 1))
    (f := fun k => u (k + m)) (fun k => ?_) hshift
  · simpa using key
  · have hk := h (k + m) (Nat.le_add_left m k)
    rw [show k + 1 + m = k + m + 1 by ring]
    refine hk.trans (le_of_eq ?_)
    rw [one_div, inv_pow, inv_pow]
    field_simp
    ring

/-- The average of `k ≥ 1` vectors of norm at most `c` has norm at most `c`. -/
theorem norm_avg_le {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] {k : ℕ} (hk : 0 < k)
    {u : ℕ → X} {c : ℝ} (hu : ∀ j < k, ‖u j‖ ≤ c) :
    ‖(k : ℂ)⁻¹ • ∑ j ∈ Finset.range k, u j‖ ≤ c := by
  have hk' : (0 : ℝ) < k := Nat.cast_pos.2 hk
  rw [norm_smul, norm_inv, Complex.norm_natCast, inv_mul_le_iff₀ hk']
  calc ‖∑ j ∈ Finset.range k, u j‖ ≤ ∑ j ∈ Finset.range k, ‖u j‖ := norm_sum_le _ _
    _ ≤ ∑ _j ∈ Finset.range k, c := Finset.sum_le_sum fun j hj => hu j (Finset.mem_range.1 hj)
    _ = k * c := by simp

namespace OrdStep

/-- The norm identity of an ordinary step forces `0 < p.toReal`: for `p.toReal = 0` it would read
`1 = 1 + 1 + 1` at the zero vector. (Proved here from the structure field `norm_rpow` alone.) -/
theorem zero_lt_toReal {p : ℝ≥0∞} {E M E' : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup M] [NormedSpace ℂ M] [NormedAddCommGroup E'] [NormedSpace ℂ E']
    (S : OrdStep p E M E') : 0 < p.toReal := by
  refine lt_of_le_of_ne ENNReal.toReal_nonneg fun h => ?_
  have := S.norm_rpow 0
  rw [← h, Real.rpow_zero, Real.rpow_zero, Real.rpow_zero, Real.rpow_zero] at this
  norm_num at this

variable {p : ℝ≥0∞} {E M E' : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E] [NormedAddCommGroup M] [NormedSpace ℂ M] [FiniteDimensional ℂ M]
  [NormedAddCommGroup E'] [NormedSpace ℂ E'] [FiniteDimensional ℂ E'] (S : OrdStep p E M E')

include S in
/-- A nonzero vector in an ordinary step forces `1 ≤ p`: `‖(u, 0, u)‖ = 2^{1/p} ‖u‖` and
`‖(u, 0, 0)‖ + ‖(0, 0, u)‖ = 2 ‖u‖`. -/
theorem one_le_toReal {u : E} (hu : u ≠ 0) : 1 ≤ p.toReal := by
  have hp := S.zero_lt_toReal
  have hM : ‖(0 : M)‖ ^ p.toReal = 0 := by rw [norm_zero, Real.zero_rpow hp.ne']
  have hE : ‖(0 : E)‖ ^ p.toReal = 0 := by rw [norm_zero, Real.zero_rpow hp.ne']
  have h1 : ‖S.tri u 0 0‖ = ‖u‖ := by
    have := S.norm_tri_rpow u 0 0
    rw [hM, hE, add_zero, add_zero] at this
    exact (Real.rpow_left_inj (norm_nonneg _) (norm_nonneg _) hp.ne').1 this
  have h2 : ‖S.tri 0 0 u‖ = ‖u‖ := by
    have := S.norm_tri_rpow 0 0 u
    rw [hM, hE, zero_add, zero_add] at this
    exact (Real.rpow_left_inj (norm_nonneg _) (norm_nonneg _) hp.ne').1 this
  have h3 : ‖S.tri u 0 u‖ ^ p.toReal = 2 * ‖u‖ ^ p.toReal := by
    rw [S.norm_tri_rpow, hM]
    ring
  have hsplit : S.tri u 0 u = S.tri u 0 0 + S.tri 0 0 u := by
    rw [← S.tri_add]
    simp
  have h4 : ‖S.tri u 0 u‖ ≤ 2 * ‖u‖ := by
    rw [hsplit]
    calc ‖S.tri u 0 0 + S.tri 0 0 u‖ ≤ ‖S.tri u 0 0‖ + ‖S.tri 0 0 u‖ := norm_add_le _ _
      _ = 2 * ‖u‖ := by rw [h1, h2]; ring
  have h5 : 2 * ‖u‖ ^ p.toReal ≤ 2 ^ p.toReal * ‖u‖ ^ p.toReal := by
    rw [← h3, ← Real.mul_rpow (by norm_num) (norm_nonneg _)]
    exact Real.rpow_le_rpow (norm_nonneg _) h4 hp.le
  have hu' : 0 < ‖u‖ ^ p.toReal := Real.rpow_pos_of_pos (norm_pos_iff.2 hu) _
  have h6 : (2 : ℝ) ^ (1 : ℝ) ≤ 2 ^ p.toReal := by
    rw [Real.rpow_one]
    exact le_of_mul_le_mul_right h5 hu'
  exact (Real.rpow_le_rpow_left_iff (by norm_num)).1 h6

omit [FiniteDimensional ℂ E] [FiniteDimensional ℂ M] [FiniteDimensional ℂ E'] in
/-- The middle vectors form a linear copy of `M`. -/
theorem midVec_sub_smul (c c' : M) (μ : ℂ) :
    S.midVec c - μ • S.midVec c' = S.midVec (c - μ • c') := by
  simp only [midVec, tri, ← map_smul, ← map_sub, Prod.smul_mk, Prod.mk_sub_mk, smul_zero,
    sub_zero]

end OrdStep

namespace StepTower

variable {p : ℝ≥0∞} (𝔖 : StepTower p)

/-- `w - iterDiag W N A = iterDiag (w - W) N (w - A)` from level `N` on. -/
theorem algebraMap_sub_iterDiag (W : ∀ m, 𝔖.M m →L[ℂ] 𝔖.M m) {N : ℕ} (A : 𝔖.E N →L[ℂ] 𝔖.E N)
    (w : ℂ) (m : ℕ) (hm : N ≤ m) :
    algebraMap ℂ (𝔖.E m →L[ℂ] 𝔖.E m) w - 𝔖.iterDiag W N A m =
      𝔖.iterDiag (fun k => algebraMap ℂ (𝔖.M k →L[ℂ] 𝔖.M k) w - W k) N
        (algebraMap ℂ (𝔖.E N →L[ℂ] 𝔖.E N) w - A) m := by
  have key := 𝔖.aeval_iterDiag W A (Polynomial.C w - Polynomial.X) m hm
  simp only [map_sub, aeval_C, aeval_X] at key
  exact key

end StepTower

end TransitiveOperators
