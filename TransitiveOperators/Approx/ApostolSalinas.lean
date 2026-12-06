module

public import TransitiveOperators.Approx.ReducingKernel
public import TransitiveOperators.Basic.Hilbert
public import TransitiveOperators.Closure.Hilden

/-!
# The Apostol–Salinas lemma

This file proves Lemma 2.1 of Apostol–Salinas (leaf E3 of the AFV plan) and two consequences:
an operator with a reducing kernel is close to nilpotent operators, with an explicit bound
(leaf E3''), and a quasinilpotent operator with an approximate reducing kernel is a norm limit of
nilpotent operators (leaf E3').

## The construction

The hypotheses `ASFrame P Q T U V` are identities in the C*-algebra `L(H)`, where `star` is the
adjoint: `P`, `Q` are orthogonal projections with `P Q = 0`, `P T P = T`, `U† U = P`, `Q U = U`,
`V† V = Q`, `Q V = V` and `U† V = 0`. So `U` maps `ran P` isometrically into `ran Q`, `V` maps
`ran Q` isometrically into itself, and the isometries `Vᵏ U` of `ran P` into `ran Q` have
pairwise orthogonal ranges: `(Vⁱ U)† (Vʲ U) = δᵢⱼ P` (`ASFrame.gram`).

Fix `n ≥ 1` and `α, β > 0`, and put `c k = α βᵏ`. The graph maps `m k = Tᵏ P + c k Vᵏ U`
(`asGraph`) have the coordinate maps `π k = (c k)⁻¹ (Vᵏ U)† Q` (`asCoord`) as left inverses:
`π k m j = δⱼₖ P` (`ASFrame.asCoord_mul_asGraph`). Let `M = ∑_{k < n} ran (m k)` (`asSub`) and
`N₀ = ∑_{k < n - 1} m (k + 1) π k` (`asNil`). On `M` the operator `N₀` raises levels,
`N₀ (∑_{k < n} m k xₖ) = ∑_{k < n - 1} m (k + 1) (P xₖ)`, so `N₀ⁿ` vanishes on `M`, hence on
its closure `M̄`, which `N₀` maps into itself. The nilpotent is `N = N₀ P_M̄`, with `P_M̄` the
orthogonal projection onto `M̄`; then `Nⁿ = 0` and `N` is supported on `ran (P + Q)`.

For `z = ∑_{k < n} m k xₖ` with `xₖ ∈ ran P`, the vector
`(T - N₀) z = Tⁿ x_{n-1} - ∑_{k < n - 1} c (k + 1) Vᵏ⁺¹ U xₖ` is the sum of a vector of `ran P`
and of pairwise orthogonal vectors of `ran Q`, while `‖z‖² ≥ ‖Q z‖² = ∑_{k < n} c k ² ‖xₖ‖²`.
As `c (k + 1) = β c k`, this gives `‖(T - N₀) z‖ ≤ (β + ‖Tⁿ‖ / (α βⁿ⁻¹)) ‖z‖` on `M̄`
(`ASFrame.norm_sub_asNil_asSum_le`). A vector `y ⟂ M` is orthogonal to `ran (m 0)`, so
`P y = - α U† y` and `‖T y‖ ≤ α ‖T‖ ‖y‖` (`ASFrame.norm_apply_le_of_mem_orthogonal`).
Splitting `y = P_M̄ y + (1 - P_M̄) y` gives `‖T - N‖ ≤ α ‖T‖ + β + ‖Tⁿ‖ / (α βⁿ⁻¹)`. (The paper
assumes `β > r(T)`; the proof does not use it.)

In a separable Hilbert space the isometries exist as soon as `ran Q` is infinite-dimensional:
for Hilbert bases `(fₘ)_{m ∈ ℕ}` of `ran Q` and `(bᵢ)_{i ∈ I}` of `ran P` and an injection
`ι : I → ℕ`, put `V fₘ = f₂ₘ` and `U bᵢ = f_{2 ι(i) + 1}`.

## Main results

* `ASFrame.exists_nilpotent`: Apostol–Salinas, Lemma 2.1, in operator form (leaf E3);
  `exists_nilpotent_of_isOrtho` restates it with the projections onto orthogonal subspaces.
* `exists_isometries_of_isStarProjection`: the isometries `U` and `V`.
* `exists_nilpotent_block_of_reducingKernel`, `HasReducingKernel.exists_nilpotent` (leaf E3''):
  if `T` is supported on `W` and `T`, `T†` vanish on an infinite-dimensional `K ≤ W`, then some
  `N` supported on `W` has `Nⁿ = 0` and `‖T - N‖ ≤ α ‖T‖ + β + ‖Tⁿ‖ / (α βⁿ⁻¹)`.
* `mem_closure_isNilpotent_of_hasApproxReducingKernel` (leaf E3'): a quasinilpotent operator
  with an approximate reducing kernel lies in the norm closure of the nilpotent operators.

## References

* C. Apostol, N. Salinas, *Nilpotent approximations and quasinilpotent operators*,
  Pacific J. Math. 61 (1975), no. 2, 327–337.
-/

@[expose] public section

noncomputable section

open Filter Topology InnerProductSpace
open scoped InnerProductSpace

namespace TransitiveOperators

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- `⟪A x, B y⟫ = ⟪x, (A† B) y⟫`, with the adjoint written as `star`. -/
theorem inner_apply_apply_eq_inner_star_mul (A B : H →L[ℂ] H) (x y : H) :
    ⟪A x, B y⟫_ℂ = ⟪x, (star A * B) y⟫_ℂ := by
  rw [ContinuousLinearMap.star_eq_adjoint, mul_apply_eq_comp,
    ContinuousLinearMap.adjoint_inner_right]

/-- The hypotheses of the Apostol–Salinas construction, as identities in the C*-algebra `L(H)`
(where `star` is the adjoint): `P` and `Q` are orthogonal projections with orthogonal ranges,
`T` lives on `ran P`, `U` is an isometry from `ran P` into `ran Q` vanishing on `ker P`, `V` is
an isometry from `ran Q` into itself vanishing on `ker Q`, and `ran U ⟂ ran V`. -/
structure ASFrame (P Q T U V : H →L[ℂ] H) : Prop where
  isStarProjection_P : IsStarProjection P
  isStarProjection_Q : IsStarProjection Q
  P_mul_Q : P * Q = 0
  P_mul_T_mul_P : P * T * P = T
  star_U_mul_U : star U * U = P
  Q_mul_U : Q * U = U
  star_V_mul_V : star V * V = Q
  Q_mul_V : Q * V = V
  star_U_mul_V : star U * V = 0

/-- The graph maps `m k = Tᵏ P + c k • Vᵏ U` of the Apostol–Salinas construction: on `ran P`,
`m k x = Tᵏ x + c k • Vᵏ U x`. -/
def asGraph (T P U V : H →L[ℂ] H) (c : ℕ → ℝ) (k : ℕ) : H →L[ℂ] H :=
  T ^ k * P + (c k : ℂ) • (V ^ k * U)

/-- The coordinate maps `π k = (c k)⁻¹ • (Vᵏ U)† Q`, left inverses of the `m k` on `ran P`. -/
def asCoord (Q U V : H →L[ℂ] H) (c : ℕ → ℝ) (k : ℕ) : H →L[ℂ] H :=
  (c k : ℂ)⁻¹ • (star (V ^ k * U) * Q)

/-- `asSum n w = ∑_{j < n} m j (w j)`, the general element of `M = ∑_{j < n} ran (m j)`. -/
def asSum (T P U V : H →L[ℂ] H) (c : ℕ → ℝ) (n : ℕ) (w : ℕ → H) : H :=
  ∑ j ∈ Finset.range n, asGraph T P U V c j (w j)

/-- The subspace `M = ∑_{j < n} ran (m j)` of the Apostol–Salinas construction (not necessarily
closed). -/
def asSub (T P U V : H →L[ℂ] H) (c : ℕ → ℝ) (n : ℕ) : Submodule ℂ H where
  carrier := {z | ∃ w : ℕ → H, z = asSum T P U V c n w}
  add_mem' := by
    rintro _ _ ⟨w, rfl⟩ ⟨w', rfl⟩
    exact ⟨w + w', by simp [asSum, Finset.sum_add_distrib]⟩
  zero_mem' := ⟨0, by simp [asSum]⟩
  smul_mem' := by
    rintro a _ ⟨w, rfl⟩
    exact ⟨a • w, by simp [asSum, Finset.smul_sum]⟩

/-- The nilpotent part `N₀ = ∑_{k < n'} m (k + 1) π k` of the construction: on `M` it shifts the
levels up, `N₀ (∑ m j (w j)) = ∑ m (k + 1) (P (w k))`. -/
def asNil (T P Q U V : H →L[ℂ] H) (c : ℕ → ℝ) (n' : ℕ) : H →L[ℂ] H :=
  ∑ k ∈ Finset.range n', asGraph T P U V c (k + 1) * asCoord Q U V c k

/-- The shift of coefficient sequences: `asShift P w 0 = 0`, `asShift P w (k + 1) = P (w k)`. -/
def asShift (P : H →L[ℂ] H) (w : ℕ → H) : ℕ → H
  | 0 => 0
  | k + 1 => P (w k)

omit [CompleteSpace H] in
theorem asSum_mem_asSub (T P U V : H →L[ℂ] H) (c : ℕ → ℝ) (n : ℕ) (w : ℕ → H) :
    asSum T P U V c n w ∈ asSub T P U V c n :=
  ⟨w, rfl⟩

omit [CompleteSpace H] in
theorem apply_asSum (A T P U V : H →L[ℂ] H) (c : ℕ → ℝ) (n : ℕ) (w : ℕ → H) :
    A (asSum T P U V c n w) = ∑ j ∈ Finset.range n, (A * asGraph T P U V c j) (w j) := by
  simp [asSum, map_sum, mul_apply_eq_comp]

namespace ASFrame

variable {P Q T U V : H →L[ℂ] H} (h : ASFrame P Q T U V)
include h

theorem P_mul_P : P * P = P := h.isStarProjection_P.isIdempotentElem.eq

theorem star_P : star P = P := h.isStarProjection_P.isSelfAdjoint.star_eq

theorem star_Q : star Q = Q := h.isStarProjection_Q.isSelfAdjoint.star_eq

theorem Q_mul_P : Q * P = 0 := by
  have := congrArg star h.P_mul_Q
  rwa [star_mul, h.star_P, h.star_Q, star_zero] at this

theorem P_mul_T : P * T = T := by
  rw [← h.P_mul_T_mul_P, ← mul_assoc, ← mul_assoc, h.P_mul_P]

theorem T_mul_P : T * P = T := by
  rw [← h.P_mul_T_mul_P, mul_assoc, h.P_mul_P]

theorem Q_mul_T : Q * T = 0 := by
  rw [← h.P_mul_T, ← mul_assoc, h.Q_mul_P, zero_mul]

theorem star_V_mul_U : star V * U = 0 := by
  have := congrArg star h.star_U_mul_V
  rwa [star_mul, star_star, star_zero] at this

theorem Q_mul_pow_mul_U (j : ℕ) : Q * (V ^ j * U) = V ^ j * U := by
  cases j with
  | zero => simp [h.Q_mul_U]
  | succ j => rw [pow_succ', mul_assoc, ← mul_assoc Q, h.Q_mul_V]

theorem P_mul_pow_mul_U (j : ℕ) : P * (V ^ j * U) = 0 := by
  rw [← h.Q_mul_pow_mul_U j, ← mul_assoc, h.P_mul_Q, zero_mul]

theorem T_mul_pow_mul_U (j : ℕ) : T * (V ^ j * U) = 0 := by
  rw [← h.T_mul_P, mul_assoc, h.P_mul_pow_mul_U, mul_zero]

theorem Q_mul_pow_T_mul_P (j : ℕ) : Q * (T ^ j * P) = 0 := by
  cases j with
  | zero => simp [h.Q_mul_P]
  | succ j => rw [pow_succ', mul_assoc, ← mul_assoc Q, h.Q_mul_T, zero_mul]

theorem P_mul_pow_T_mul_P (j : ℕ) : P * (T ^ j * P) = T ^ j * P := by
  cases j with
  | zero => simp [h.P_mul_P]
  | succ j => rw [pow_succ', mul_assoc, ← mul_assoc P, h.P_mul_T]

theorem pow_star_V_mul_pow_mul_U (i j : ℕ) : star V ^ i * (V ^ (i + j) * U) = V ^ j * U := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ, show i + 1 + j = (i + j) + 1 by omega, pow_succ', mul_assoc, mul_assoc,
      ← mul_assoc (star V) V, h.star_V_mul_V, h.Q_mul_pow_mul_U, ih]

theorem pow_star_V_mul_U {i : ℕ} (hi : i ≠ 0) : star V ^ i * U = 0 := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi
  rw [pow_succ, mul_assoc, h.star_V_mul_U, mul_zero]

/-- The Gram identity `(Vⁱ U)† (Vʲ U) = δᵢⱼ P`: the isometries `Vⁱ U` of `ran P` into `ran Q`
have pairwise orthogonal ranges. -/
theorem gram (i j : ℕ) : star (V ^ i * U) * (V ^ j * U) = if i = j then P else 0 := by
  rw [star_mul, star_pow, mul_assoc]
  rcases le_or_gt i j with hij | hij
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
    rw [h.pow_star_V_mul_pow_mul_U]
    cases d with
    | zero => simp [h.star_U_mul_U]
    | succ d =>
      rw [ite_eq_right (by omega), pow_succ', mul_assoc, ← mul_assoc (star U), h.star_U_mul_V,
        zero_mul]
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hij
    rw [ite_eq_right (by omega)]
    have h0 := h.pow_star_V_mul_pow_mul_U j 0
    rw [add_zero, pow_zero, one_mul] at h0
    rw [show j + d + 1 = (d + 1) + j by omega, pow_add, mul_assoc, h0,
      h.pow_star_V_mul_U (by omega), mul_zero]

theorem inner_pow_mul_U_apply (i j : ℕ) (x y : H) :
    ⟪(V ^ i * U) x, (V ^ j * U) y⟫_ℂ = if i = j then ⟪x, P y⟫_ℂ else 0 := by
  rw [inner_apply_apply_eq_inner_star_mul, h.gram]
  split_ifs <;> simp

theorem inner_apply_P (x : H) : ⟪x, P x⟫_ℂ = (‖P x‖ : ℂ) ^ 2 := by
  have := inner_apply_apply_eq_inner_star_mul P P x x
  rw [h.star_P, h.P_mul_P] at this
  rw [← this]
  exact inner_self_eq_norm_sq_to_K _

/-- Pythagoras for the pairwise orthogonal vectors `c j • Vʲ U (u j)`. -/
theorem norm_sum_sq (c : ℕ → ℝ) (s : Finset ℕ) (u : ℕ → H) :
    ‖∑ j ∈ s, ((c j : ℂ) • (V ^ j * U)) (u j)‖ ^ 2 = ∑ j ∈ s, c j ^ 2 * ‖P (u j)‖ ^ 2 := by
  set v := ∑ j ∈ s, ((c j : ℂ) • (V ^ j * U)) (u j) with hv
  have key : ⟪v, v⟫_ℂ = ∑ j ∈ s, (c j : ℂ) ^ 2 * (‖P (u j)‖ : ℂ) ^ 2 := by
    rw [hv, sum_inner]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [inner_sum]
    simp only [smul_apply, inner_smul_left, inner_smul_right, h.inner_pow_mul_U_apply, mul_ite,
      mul_zero, Finset.sum_ite_eq, hi, ite_true, h.inner_apply_P, Complex.conj_ofReal]
    ring
  have e : ⟪v, v⟫_ℂ = (‖v‖ : ℂ) ^ 2 := inner_self_eq_norm_sq_to_K v
  rw [e] at key
  exact_mod_cast key

theorem P_mul_asGraph (c : ℕ → ℝ) (k : ℕ) : P * asGraph T P U V c k = T ^ k * P := by
  rw [asGraph, mul_add, mul_smul_comm, h.P_mul_pow_T_mul_P, h.P_mul_pow_mul_U, smul_zero,
    add_zero]

theorem Q_mul_asGraph (c : ℕ → ℝ) (k : ℕ) :
    Q * asGraph T P U V c k = (c k : ℂ) • (V ^ k * U) := by
  rw [asGraph, mul_add, mul_smul_comm, h.Q_mul_pow_T_mul_P, h.Q_mul_pow_mul_U, zero_add]

theorem T_mul_asGraph (c : ℕ → ℝ) (k : ℕ) : T * asGraph T P U V c k = T ^ (k + 1) * P := by
  rw [asGraph, mul_add, mul_smul_comm, h.T_mul_pow_mul_U, smul_zero, add_zero, ← mul_assoc,
    ← pow_succ']

theorem add_mul_asGraph (c : ℕ → ℝ) (k : ℕ) :
    (P + Q) * asGraph T P U V c k = asGraph T P U V c k := by
  rw [add_mul, h.P_mul_asGraph, h.Q_mul_asGraph, asGraph]

/-- The key identity `π k m j = δⱼₖ P`. -/
theorem asCoord_mul_asGraph {c : ℕ → ℝ} (hc : ∀ k, c k ≠ 0) (k j : ℕ) :
    asCoord Q U V c k * asGraph T P U V c j = if j = k then P else 0 := by
  rw [asCoord, smul_mul_assoc, mul_assoc, h.Q_mul_asGraph, mul_smul_comm, h.gram, smul_smul]
  by_cases hjk : j = k
  · subst hjk
    simp [inv_mul_cancel₀ (show (c j : ℂ) ≠ 0 by exact_mod_cast hc j)]
  · simp [hjk, Ne.symm hjk]

theorem P_apply_P (x : H) : P (P x) = P x := by
  rw [← mul_apply_eq_comp, h.P_mul_P]

theorem asCoord_asSum {c : ℕ → ℝ} (hc : ∀ k, c k ≠ 0) {n k : ℕ} (hk : k < n) (w : ℕ → H) :
    asCoord Q U V c k (asSum T P U V c n w) = P (w k) := by
  rw [apply_asSum, Finset.sum_eq_single k]
  · rw [h.asCoord_mul_asGraph hc, ite_eq_left rfl]
  · intro j _ hj
    rw [h.asCoord_mul_asGraph hc, ite_eq_right hj, zero_apply]
  · intro hk'
    exact absurd (Finset.mem_range.mpr hk) hk'

/-- `N₀` shifts the levels of `M` up. -/
theorem asNil_asSum {c : ℕ → ℝ} (hc : ∀ k, c k ≠ 0) (n' : ℕ) (w : ℕ → H) :
    asNil T P Q U V c n' (asSum T P U V c (n' + 1) w) =
      asSum T P U V c (n' + 1) (asShift P w) := by
  have : ∀ k ∈ Finset.range n', (asGraph T P U V c (k + 1) * asCoord Q U V c k)
      (asSum T P U V c (n' + 1) w) = asGraph T P U V c (k + 1) (P (w k)) := by
    intro k hk
    rw [mul_apply_eq_comp, h.asCoord_asSum hc (by simp at hk; omega)]
  rw [asNil, sum_apply, Finset.sum_congr rfl this, asSum, Finset.sum_range_succ']
  simp [asShift]

/-- `N₀ⁿ` vanishes on `M`. -/
theorem asNil_pow_asSum {c : ℕ → ℝ} (hc : ∀ k, c k ≠ 0) (n' : ℕ) (w : ℕ → H) :
    (asNil T P Q U V c n' ^ (n' + 1)) (asSum T P U V c (n' + 1) w) = 0 := by
  have key : ∀ i, ∀ w : ℕ → H, ∃ w' : ℕ → H, (∀ j < i, w' j = 0) ∧
      (asNil T P Q U V c n' ^ i) (asSum T P U V c (n' + 1) w) =
        asSum T P U V c (n' + 1) w' := by
    intro i
    induction i with
    | zero => exact fun w => ⟨w, fun j hj => absurd hj (Nat.not_lt_zero j), by simp⟩
    | succ i ih =>
      intro w
      obtain ⟨w', hw', hw'eq⟩ := ih w
      refine ⟨asShift P w', fun j hj => ?_, ?_⟩
      · cases j with
        | zero => rfl
        | succ j => simp [asShift, hw' j (by omega)]
      · rw [pow_succ', mul_apply_eq_comp, hw'eq, h.asNil_asSum hc]
  obtain ⟨w', hw', heq⟩ := key (n' + 1) w
  rw [heq, asSum]
  exact Finset.sum_eq_zero fun j hj => by rw [hw' j (Finset.mem_range.mp hj), map_zero]

theorem add_apply_asSum (c : ℕ → ℝ) (n : ℕ) (w : ℕ → H) :
    (P + Q) (asSum T P U V c n w) = asSum T P U V c n w := by
  rw [apply_asSum]
  simp only [h.add_mul_asGraph]
  rfl

theorem Q_apply_asSum (c : ℕ → ℝ) (n : ℕ) (u : ℕ → H) :
    Q (asSum T P U V c n u) = ∑ j ∈ Finset.range n, ((c j : ℂ) • (V ^ j * U)) (u j) := by
  rw [apply_asSum]
  simp only [h.Q_mul_asGraph]

/-- The estimate on `M`: if `c (k + 1) ≤ C c k` for `k < n'` and `‖Tⁿ‖ ≤ C c n'` (with
`n = n' + 1`), then `‖(T - N₀) z‖ ≤ C ‖z‖` for `z ∈ M`. Writing `z = ∑ m j (w j)` and
`xⱼ = P (w j)`, one has `(T - N₀) z = Tⁿ x_{n'} - ∑_{k < n'} c (k + 1) Vᵏ⁺¹ U xₖ`, a sum of a
vector of `ran P` and of pairwise orthogonal vectors of `ran Q`, while
`‖z‖² ≥ ‖Q z‖² = ∑_{k ≤ n'} c k ² ‖xₖ‖²`. -/
theorem norm_sub_asNil_asSum_le {c : ℕ → ℝ} (hc : ∀ k, 0 < c k) {n' : ℕ} {C : ℝ}
    (hcC : ∀ k < n', c (k + 1) ≤ C * c k) (hTC : ‖T ^ (n' + 1)‖ ≤ C * c n') (w : ℕ → H) :
    ‖(T - asNil T P Q U V c n') (asSum T P U V c (n' + 1) w)‖ ≤
      C * ‖asSum T P U V c (n' + 1) w‖ := by
  have hc0 : ∀ k, c k ≠ 0 := fun k => (hc k).ne'
  have hC : 0 ≤ C := by
    have h1 : 0 ≤ C * c n' := (norm_nonneg _).trans hTC
    exact nonneg_of_mul_nonneg_left h1 (hc n')
  obtain ⟨z, hz⟩ : ∃ z, z = asSum T P U V c (n' + 1) w := ⟨_, rfl⟩
  obtain ⟨z', hz'⟩ : ∃ z', z' = asSum T P U V c (n' + 1) (asShift P w) := ⟨_, rfl⟩
  rw [← hz]
  have hN : asNil T P Q U V c n' z = z' := by rw [hz, hz', h.asNil_asSum hc0]
  have hTz : T z = ∑ k ∈ Finset.range n', (T ^ (k + 1)) (P (w k)) +
      (T ^ (n' + 1)) (P (w n')) := by
    rw [hz, apply_asSum, Finset.sum_range_succ]
    simp only [h.T_mul_asGraph, mul_apply_eq_comp]
  have hPz' : P z' = ∑ k ∈ Finset.range n', (T ^ (k + 1)) (P (w k)) := by
    rw [hz', apply_asSum, Finset.sum_range_succ']
    simp [h.P_mul_asGraph, mul_apply_eq_comp, asShift, h.P_apply_P]
  have hz'PQ : P z' + Q z' = z' := by
    rw [← add_apply, hz', h.add_apply_asSum]
  have hdiff : (T - asNil T P Q U V c n') z = (T ^ (n' + 1)) (P (w n')) - Q z' := by
    calc (T - asNil T P Q U V c n') z = T z - (P z' + Q z') := by
          rw [sub_apply, hN, hz'PQ]
      _ = _ := by rw [hTz, hPz']; abel
  have horth : ⟪(T ^ (n' + 1)) (P (w n')), Q z'⟫_ℂ = 0 := by
    have ha : (T ^ (n' + 1)) (P (w n')) = P ((T ^ (n' + 1) * P) (w n')) := by
      rw [← mul_apply_eq_comp P, h.P_mul_pow_T_mul_P, mul_apply_eq_comp]
    rw [ha, inner_apply_apply_eq_inner_star_mul, h.star_P, h.P_mul_Q]
    simp
  have hb2 : ‖Q z'‖ ^ 2 = ∑ k ∈ Finset.range n', c (k + 1) ^ 2 * ‖P (w k)‖ ^ 2 := by
    rw [hz', h.Q_apply_asSum, h.norm_sum_sq, Finset.sum_range_succ']
    simp [asShift, h.P_apply_P]
  have hQz2 : ‖Q z‖ ^ 2 = ∑ k ∈ Finset.range n', c k ^ 2 * ‖P (w k)‖ ^ 2 +
      c n' ^ 2 * ‖P (w n')‖ ^ 2 := by
    rw [hz, h.Q_apply_asSum, h.norm_sum_sq, Finset.sum_range_succ]
  have ha_le : ‖(T ^ (n' + 1)) (P (w n'))‖ ≤ C * c n' * ‖P (w n')‖ :=
    ((T ^ (n' + 1)).le_opNorm _).trans (by gcongr)
  have hQz_le : ‖Q z‖ ≤ ‖z‖ := by
    have h1 := IsStarProjection.norm_le Q h.isStarProjection_Q
    calc ‖Q z‖ ≤ ‖Q‖ * ‖z‖ := Q.le_opNorm z
      _ ≤ 1 * ‖z‖ := by gcongr
      _ = ‖z‖ := one_mul _
  have hsq : ‖(T - asNil T P Q U V c n') z‖ ^ 2 ≤ (C * ‖z‖) ^ 2 := by
    rw [hdiff, @norm_sub_sq ℂ, horth, map_zero, mul_zero, sub_zero, hb2]
    calc ‖(T ^ (n' + 1)) (P (w n'))‖ ^ 2 + ∑ k ∈ Finset.range n', c (k + 1) ^ 2 * ‖P (w k)‖ ^ 2
        ≤ (C * c n' * ‖P (w n')‖) ^ 2 +
            ∑ k ∈ Finset.range n', (C * c k) ^ 2 * ‖P (w k)‖ ^ 2 := by
          gcongr with k hk
          · exact (hc _).le
          · exact hcC k (Finset.mem_range.mp hk)
      _ = C ^ 2 * ‖Q z‖ ^ 2 := by
          rw [hQz2, mul_add, Finset.mul_sum]
          have : ∀ k ∈ Finset.range n', (C * c k) ^ 2 * ‖P (w k)‖ ^ 2 =
              C ^ 2 * (c k ^ 2 * ‖P (w k)‖ ^ 2) := fun k _ => by ring
          rw [Finset.sum_congr rfl this]
          ring
      _ ≤ C ^ 2 * ‖z‖ ^ 2 := by gcongr
      _ = (C * ‖z‖) ^ 2 := by ring
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq

/-- The estimate on `Mᗮ`: a vector `y ⟂ M` is in particular orthogonal to `m 0 (H)`, which gives
`P y = - c 0 • U† y`; hence `‖T y‖ = ‖T P y‖ ≤ |c 0| ‖T‖ ‖y‖`. -/
theorem norm_apply_le_of_mem_orthogonal (c : ℕ → ℝ) {n : ℕ} (hn : 0 < n) {y : H}
    (hy : y ∈ (asSub T P U V c n)ᗮ) : ‖T y‖ ≤ |c 0| * ‖T‖ * ‖y‖ := by
  have hmem : ∀ x, asGraph T P U V c 0 x ∈ asSub T P U V c n := by
    intro x
    refine ⟨fun j => if j = 0 then x else 0, ?_⟩
    rw [asSum, Finset.sum_eq_single 0]
    · simp
    · intro j _ hj
      simp [hj]
    · intro h0
      exact absurd (Finset.mem_range.mpr hn) h0
  have hAy : star (asGraph T P U V c 0) y = 0 := by
    have h1 : ⟪asGraph T P U V c 0 (star (asGraph T P U V c 0) y), y⟫_ℂ = 0 :=
      Submodule.inner_right_of_mem_orthogonal (hmem _) hy
    rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint] at h1
    exact inner_self_eq_zero.mp h1
  have hstarA : star (asGraph T P U V c 0) = P + (c 0 : ℂ) • star U := by
    simp [asGraph, star_smul, h.star_P]
  have hPy : P y = -((c 0 : ℂ) • star U y) := by
    rw [hstarA, add_apply, smul_apply] at hAy
    exact eq_neg_of_add_eq_zero_left hAy
  have hU : ‖star U‖ ≤ 1 := by
    rw [norm_star]
    have h2 : ‖U‖ * ‖U‖ ≤ 1 := by
      rw [← CStarRing.norm_star_mul_self, h.star_U_mul_U]
      exact IsStarProjection.norm_le P h.isStarProjection_P
    nlinarith [norm_nonneg U]
  calc ‖T y‖ = ‖T (P y)‖ := by rw [← mul_apply_eq_comp, h.T_mul_P]
    _ = |c 0| * ‖T (star U y)‖ := by
        rw [hPy, map_neg, map_smul, norm_neg, norm_smul, Complex.norm_real, Real.norm_eq_abs]
    _ ≤ |c 0| * (‖T‖ * ‖star U y‖) := by gcongr; exact T.le_opNorm _
    _ ≤ |c 0| * (‖T‖ * (‖star U‖ * ‖y‖)) := by gcongr; exact (star U).le_opNorm _
    _ ≤ |c 0| * (‖T‖ * (1 * ‖y‖)) := by gcongr
    _ = |c 0| * ‖T‖ * ‖y‖ := by ring

/-- **Apostol–Salinas, Lemma 2.1, internal form.** Under the hypotheses `ASFrame P Q T U V`, for
`n ≥ 1` and `α, β > 0` there is an operator `N` with `Nⁿ = 0`, supported on `ran (P + Q)`, with
`‖T - N‖ ≤ α ‖T‖ + β + ‖Tⁿ‖ / (α βⁿ⁻¹)`.

With `c k = α βᵏ`, `N = N₀ P_M̄`, where `P_M̄` is the orthogonal projection onto the closure of
`M = ∑_{k < n} m k (H)`. On `M̄` the operator `N₀` raises levels, so `Nⁿ = 0`, and
`‖(T - N₀) z‖ ≤ (β + ‖Tⁿ‖ / (α βⁿ⁻¹)) ‖z‖`; on `M̄ᗮ` we have `N = 0` and `‖T y‖ ≤ α ‖T‖ ‖y‖`. -/
theorem exists_nilpotent {n : ℕ} (hn : 1 ≤ n) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    ∃ N : H →L[ℂ] H, N ^ n = 0 ∧ (P + Q) * N * (P + Q) = N ∧
      ‖T - N‖ ≤ α * ‖T‖ + β + ‖T ^ n‖ / (α * β ^ (n - 1)) := by
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  set c : ℕ → ℝ := fun k => α * β ^ k with hcdef
  have hc : ∀ k, 0 < c k := fun k => by positivity
  have hc0 : ∀ k, c k ≠ 0 := fun k => (hc k).ne'
  set C : ℝ := β + ‖T ^ (n' + 1)‖ / (α * β ^ n') with hCdef
  have hC : 0 ≤ C := by positivity
  have hcC : ∀ k < n', c (k + 1) ≤ C * c k := fun k _ => by
    have h1 : c (k + 1) = β * c k := by simp only [hcdef, pow_succ]; ring
    rw [h1]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (hc k).le
  have hTC : ‖T ^ (n' + 1)‖ ≤ C * c n' := by
    have h1 : C * c n' = β * (α * β ^ n') + ‖T ^ (n' + 1)‖ := by
      simp only [hCdef, hcdef]
      field_simp
    rw [h1]
    linarith [show 0 ≤ β * (α * β ^ n') by positivity]
  set M := asSub T P U V c (n' + 1) with hMdef
  set N₀ := asNil T P Q U V c n' with hN₀def
  -- properties that pass from `M` to its closure
  have hcl : ∀ p : H → Prop, IsClosed {z | p z} → (∀ w, p (asSum T P U V c (n' + 1) w)) →
      ∀ z ∈ M.topologicalClosure, p z := by
    intro p hp hw z hz
    have hsub : (M : Set H) ⊆ {z | p z} := by
      rintro _ ⟨w, rfl⟩
      exact hw w
    have := closure_minimal hsub hp
    rw [← Submodule.topologicalClosure_coe] at this
    exact this hz
  have hest : ∀ z ∈ M.topologicalClosure, ‖(T - N₀) z‖ ≤ C * ‖z‖ :=
    hcl (fun z => ‖(T - N₀) z‖ ≤ C * ‖z‖) (isClosed_le (by fun_prop) (by fun_prop))
      (h.norm_sub_asNil_asSum_le hc hcC hTC)
  have hinv : ∀ z ∈ M.topologicalClosure, N₀ z ∈ M.topologicalClosure :=
    hcl (fun z => N₀ z ∈ M.topologicalClosure)
      (IsClosed.preimage N₀.continuous M.isClosed_topologicalClosure) fun w => by
        simp only [hN₀def, h.asNil_asSum hc0]
        exact M.le_topologicalClosure (asSum_mem_asSub _ _ _ _ _ _ _)
  have hpow : ∀ z ∈ M.topologicalClosure, (N₀ ^ (n' + 1)) z = 0 :=
    hcl (fun z => (N₀ ^ (n' + 1)) z = 0) (isClosed_eq (by fun_prop) continuous_const)
      (h.asNil_pow_asSum hc0 n')
  have hPQ : ∀ z ∈ M.topologicalClosure, (P + Q) z = z :=
    hcl (fun z => (P + Q) z = z) (isClosed_eq (by fun_prop) continuous_id)
      (h.add_apply_asSum c (n' + 1))
  have hPc_mem : ∀ y, M.topologicalClosure.starProjection y ∈ M.topologicalClosure :=
    fun y => M.topologicalClosure.starProjection_apply_mem y
  have hPc_self : ∀ z ∈ M.topologicalClosure, M.topologicalClosure.starProjection z = z :=
    fun z hz => Submodule.starProjection_eq_self_iff.mpr hz
  refine ⟨N₀ * M.topologicalClosure.starProjection, ?_, ?_, ?_⟩
  · -- nilpotency: `N` agrees with `N₀` on `M̄`, which `N₀` maps into itself
    have hNz : ∀ i, ∀ z ∈ M.topologicalClosure,
        ((N₀ * M.topologicalClosure.starProjection) ^ i) z = (N₀ ^ i) z := by
      intro i
      induction i with
      | zero => intro z _; simp
      | succ i ih =>
        intro z hz
        calc ((N₀ * M.topologicalClosure.starProjection) ^ (i + 1)) z
            = ((N₀ * M.topologicalClosure.starProjection) ^ i)
                (N₀ (M.topologicalClosure.starProjection z)) := by
              rw [pow_succ, mul_apply_eq_comp ((N₀ * M.topologicalClosure.starProjection) ^ i),
                mul_apply_eq_comp N₀]
          _ = ((N₀ * M.topologicalClosure.starProjection) ^ i) (N₀ z) := by
              rw [hPc_self z hz]
          _ = (N₀ ^ i) (N₀ z) := ih _ (hinv z hz)
          _ = (N₀ ^ (i + 1)) z := by rw [pow_succ, mul_apply_eq_comp (N₀ ^ i)]
    ext y
    have hy : (N₀ * M.topologicalClosure.starProjection) y ∈ M.topologicalClosure := by
      rw [mul_apply_eq_comp]
      exact hinv _ (hPc_mem y)
    calc ((N₀ * M.topologicalClosure.starProjection) ^ (n' + 1)) y
        = ((N₀ * M.topologicalClosure.starProjection) ^ n')
            ((N₀ * M.topologicalClosure.starProjection) y) := by
          rw [pow_succ, mul_apply_eq_comp ((N₀ * M.topologicalClosure.starProjection) ^ n')]
      _ = (N₀ ^ n') ((N₀ * M.topologicalClosure.starProjection) y) := hNz n' _ hy
      _ = (N₀ ^ (n' + 1)) (M.topologicalClosure.starProjection y) := by
          rw [pow_succ, mul_apply_eq_comp (N₀ ^ n'), mul_apply_eq_comp N₀]
      _ = 0 := hpow _ (hPc_mem y)
      _ = (0 : H →L[ℂ] H) y := by rw [zero_apply]
  · -- support: `ran N ⊆ ran (P + Q)` and `M̄ ⊆ ran (P + Q)`
    have h1 : (P + Q) * N₀ = N₀ := by
      rw [hN₀def, asNil, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← mul_assoc, h.add_mul_asGraph]
    have h2 : (P + Q) * M.topologicalClosure.starProjection =
        M.topologicalClosure.starProjection := by
      ext y
      rw [mul_apply_eq_comp, hPQ _ (hPc_mem y)]
    have h3 : M.topologicalClosure.starProjection * (P + Q) =
        M.topologicalClosure.starProjection := by
      have := congrArg star h2
      rwa [star_mul, star_add, h.star_P, h.star_Q,
        (isSelfAdjoint_starProjection _).star_eq] at this
    rw [← mul_assoc, h1, mul_assoc, h3]
  · -- the norm estimate, splitting `y = P_M̄ y + (y - P_M̄ y)`
    have hnorm : ‖T - N₀ * M.topologicalClosure.starProjection‖ ≤ α * ‖T‖ + C := by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y => ?_
      have hy₂ : y - M.topologicalClosure.starProjection y ∈ Mᗮ :=
        Submodule.orthogonal_le M.le_topologicalClosure
          (M.topologicalClosure.sub_starProjection_mem_orthogonal y)
      have hsplit : (T - N₀ * M.topologicalClosure.starProjection) y =
          (T - N₀) (M.topologicalClosure.starProjection y) +
            T (y - M.topologicalClosure.starProjection y) := by
        simp only [sub_apply, mul_apply_eq_comp, map_sub]
        abel
      have h1 := hest _ (hPc_mem y)
      have h2 := h.norm_apply_le_of_mem_orthogonal c (Nat.succ_pos n') hy₂
      have hc0' : |c 0| = α := by simp [hcdef, abs_of_pos hα]
      have hn1 : ‖M.topologicalClosure.starProjection y‖ ≤ ‖y‖ :=
        M.topologicalClosure.norm_starProjection_apply_le y
      have hn2 : ‖y - M.topologicalClosure.starProjection y‖ ≤ ‖y‖ := by
        rw [← Submodule.starProjection_orthogonal_val]
        exact (M.topologicalClosure)ᗮ.norm_starProjection_apply_le y
      rw [hc0'] at h2
      calc ‖(T - N₀ * M.topologicalClosure.starProjection) y‖
          = ‖(T - N₀) (M.topologicalClosure.starProjection y) +
              T (y - M.topologicalClosure.starProjection y)‖ := by rw [hsplit]
        _ ≤ ‖(T - N₀) (M.topologicalClosure.starProjection y)‖ +
              ‖T (y - M.topologicalClosure.starProjection y)‖ := norm_add_le _ _
        _ ≤ C * ‖M.topologicalClosure.starProjection y‖ +
              α * ‖T‖ * ‖y - M.topologicalClosure.starProjection y‖ := add_le_add h1 h2
        _ ≤ C * ‖y‖ + α * ‖T‖ * ‖y‖ := by gcongr
        _ = (α * ‖T‖ + C) * ‖y‖ := by ring
    rw [hCdef] at hnorm
    linarith

end ASFrame

/-- **Apostol–Salinas, Lemma 2.1 (leaf E3), subspace form.** Let `S ⟂ K` be subspaces with
orthogonal projections, `T` an operator supported on `S` (`P_S T P_S = T`), `U` an isometry of
`S` into `K` vanishing on `Sᗮ` (`U† U = P_S`, `P_K U = U`) and `V` an isometry of `K` into
itself vanishing on `Kᗮ` (`V† V = P_K`, `P_K V = V`), with `U† V = 0`. Then for `n ≥ 1` and
`α, β > 0` there is `N` with `Nⁿ = 0`, supported on `S ⊔ K` (whose orthogonal projection is
`P_S + P_K`), with `‖T - N‖ ≤ α ‖T‖ + β + ‖Tⁿ‖ / (α βⁿ⁻¹)`. -/
theorem exists_nilpotent_of_isOrtho {S K : Submodule ℂ H} [S.HasOrthogonalProjection]
    [K.HasOrthogonalProjection] (hSK : S ⟂ K) {T U V : H →L[ℂ] H}
    (hT : S.starProjection * T * S.starProjection = T) (hU : star U * U = S.starProjection)
    (hUK : K.starProjection * U = U) (hV : star V * V = K.starProjection)
    (hVK : K.starProjection * V = V) (hUV : star U * V = 0) {n : ℕ} (hn : 1 ≤ n) {α β : ℝ}
    (hα : 0 < α) (hβ : 0 < β) :
    ∃ N : H →L[ℂ] H, N ^ n = 0 ∧
      (S.starProjection + K.starProjection) * N * (S.starProjection + K.starProjection) = N ∧
      ‖T - N‖ ≤ α * ‖T‖ + β + ‖T ^ n‖ / (α * β ^ (n - 1)) :=
  ASFrame.exists_nilpotent ⟨isStarProjection_starProjection, isStarProjection_starProjection,
    hSK.starProjection_comp_starProjection, hT, hU, hUK, hV, hVK, hUV⟩ hn hα hβ

section Isometries

/-- A closed subspace given as the range of an orthogonal projection is complete. -/
theorem completeSpace_of_hasOrthogonalProjection (K : Submodule ℂ H)
    [K.HasOrthogonalProjection] : CompleteSpace K := by
  have := ContinuousLinearMap.IsIdempotentElem.isClosed_range
    (isStarProjection_starProjection (U := K)).isIdempotentElem
  rw [Submodule.range_starProjection] at this
  exact this.completeSpace_coe

variable [TopologicalSpace.SeparableSpace H]

/-- **The isometries of the Apostol–Salinas construction.** Let `P`, `Q` be star projections
with `P Q = 0` and `ran Q` infinite-dimensional, in a separable Hilbert space. Then there are
`U`, `V` with `U† U = P`, `Q U = U`, `V† V = Q`, `Q V = V` and `U† V = 0`.

Take a Hilbert basis `(fₘ)_{m ∈ ℕ}` of `ran Q` and a Hilbert basis `(bᵢ)_{i ∈ I}` of `ran P`,
with `I` countable and an injection `ι : I → ℕ`. Then `V` maps `fₘ` to `f₂ₘ` and `U` maps `bᵢ`
to `f_{2 ι(i) + 1}`, both extended by `0` on the orthogonal complements; the ranges are
orthogonal since the even- and odd-indexed basis vectors are. -/
theorem exists_isometries_of_isStarProjection {P Q : H →L[ℂ] H} (hP : IsStarProjection P)
    (hQ : IsStarProjection Q) (hQinf : ¬ FiniteDimensional ℂ Q.range) :
    ∃ U V : H →L[ℂ] H, star U * U = P ∧ Q * U = U ∧ star V * V = Q ∧ Q * V = V ∧
      star U * V = 0 := by
  obtain ⟨S, _, rfl⟩ := isStarProjection_iff_eq_starProjection.mp hP
  obtain ⟨K, _, rfl⟩ := isStarProjection_iff_eq_starProjection.mp hQ
  rw [Submodule.range_starProjection] at hQinf
  have := completeSpace_of_hasOrthogonalProjection S
  have := completeSpace_of_hasOrthogonalProjection K
  -- a Hilbert basis of `K` indexed by `ℕ`
  obtain ⟨wK, bK, -⟩ := exists_hilbertBasis ℂ K
  have := countable_of_hilbertBasis bK
  have := infinite_of_hilbertBasis hQinf bK
  obtain ⟨_⟩ := nonempty_denumerable wK
  obtain ⟨f, -⟩ : ∃ f : HilbertBasis ℕ ℂ K, f = bK.reindex (Denumerable.eqv wK) := ⟨_, rfl⟩
  -- a Hilbert basis of `S` with countable index set
  obtain ⟨wS, bS, -⟩ := exists_hilbertBasis ℂ S
  have := countable_of_hilbertBasis bS
  obtain ⟨ι, hι⟩ := Countable.exists_injective_nat wS
  -- the isometries `V₀ : K → K` and `U₀ : S → K`
  have hgV : Orthonormal ℂ (fun m : ℕ => f (2 * m)) :=
    f.orthonormal.comp _ fun a b hab => by simpa using hab
  have hgU : Orthonormal ℂ (fun i : wS => f (2 * ι i + 1)) :=
    f.orthonormal.comp _ fun a b hab => hι (by simpa using hab)
  set V₀ : K →ₗᵢ[ℂ] K := hgV.orthogonalFamily.linearIsometry.comp f.repr.toLinearIsometry
    with hV₀def
  set U₀ : S →ₗᵢ[ℂ] K := hgU.orthogonalFamily.linearIsometry.comp bS.repr.toLinearIsometry
    with hU₀def
  have hV₀ : ∀ m, V₀ (f m) = f (2 * m) := by
    intro m
    classical
    simp [hV₀def, HilbertBasis.repr_self, OrthogonalFamily.linearIsometry_apply_single]
  have hU₀ : ∀ i, U₀ (bS i) = f (2 * ι i + 1) := by
    intro i
    classical
    simp [hU₀def, HilbertBasis.repr_self, OrthogonalFamily.linearIsometry_apply_single]
  -- the ranges of `V₀` and `U₀` are orthogonal
  have hdf : Dense (Submodule.span ℂ (Set.range f) : Set K) :=
    Submodule.dense_iff_topologicalClosure_eq_top.mpr f.dense_span
  have hdb : Dense (Submodule.span ℂ (Set.range bS) : Set S) :=
    Submodule.dense_iff_topologicalClosure_eq_top.mpr bS.dense_span
  have h1 : ∀ i (k : K), ⟪f (2 * ι i + 1), V₀ k⟫_ℂ = 0 := by
    intro i
    have : (innerSL ℂ (f (2 * ι i + 1))).comp V₀.toContinuousLinearMap = 0 := by
      refine ContinuousLinearMap.ext_on hdf ?_
      rintro _ ⟨m, rfl⟩
      have hne : 2 * ι i + 1 ≠ 2 * m := by omega
      simp [hV₀, orthonormal_iff_ite.mp f.orthonormal, hne]
    intro k
    simpa using congrArg (fun L => L k) this
  have h2 : ∀ (k : K) (s : S), ⟪V₀ k, U₀ s⟫_ℂ = 0 := by
    intro k
    have : (innerSL ℂ (V₀ k)).comp U₀.toContinuousLinearMap = 0 := by
      refine ContinuousLinearMap.ext_on hdb ?_
      rintro _ ⟨i, rfl⟩
      simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply,
        LinearIsometry.coe_toContinuousLinearMap, hU₀, zero_apply]
      rw [← inner_conj_symm, h1, map_zero]
    intro s
    simpa using congrArg (fun L => L s) this
  -- the operators
  refine ⟨K.subtypeL ∘L U₀.toContinuousLinearMap ∘L S.orthogonalProjectionOnto,
    K.subtypeL ∘L V₀.toContinuousLinearMap ∘L K.orthogonalProjectionOnto, ?_, ?_, ?_, ?_, ?_⟩
  · ext x
    refine ext_inner_right ℂ fun v => ?_
    rw [ContinuousLinearMap.star_eq_adjoint, mul_apply_eq_comp,
      ContinuousLinearMap.adjoint_inner_left]
    simp only [ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply,
      LinearIsometry.coe_toContinuousLinearMap]
    rw [← Submodule.coe_inner, LinearIsometry.inner_map_map, Submodule.coe_inner,
      ← Submodule.starProjection_apply, ← Submodule.starProjection_apply,
      Submodule.inner_starProjection_left_eq_right, ← mul_apply_eq_comp,
      (isStarProjection_starProjection (U := S)).isIdempotentElem.eq]
    exact (S.inner_starProjection_left_eq_right x v).symm
  · ext x
    rw [mul_apply_eq_comp, Submodule.starProjection_eq_self_iff]
    simp
  · ext x
    refine ext_inner_right ℂ fun v => ?_
    rw [ContinuousLinearMap.star_eq_adjoint, mul_apply_eq_comp,
      ContinuousLinearMap.adjoint_inner_left]
    simp only [ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply,
      LinearIsometry.coe_toContinuousLinearMap]
    rw [← Submodule.coe_inner, LinearIsometry.inner_map_map, Submodule.coe_inner,
      ← Submodule.starProjection_apply, ← Submodule.starProjection_apply,
      Submodule.inner_starProjection_left_eq_right, ← mul_apply_eq_comp,
      (isStarProjection_starProjection (U := K)).isIdempotentElem.eq]
    exact (K.inner_starProjection_left_eq_right x v).symm
  · ext x
    rw [mul_apply_eq_comp, Submodule.starProjection_eq_self_iff]
    simp
  · ext x
    refine ext_inner_right ℂ fun v => ?_
    rw [ContinuousLinearMap.star_eq_adjoint, mul_apply_eq_comp,
      ContinuousLinearMap.adjoint_inner_left]
    simp only [ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply,
      LinearIsometry.coe_toContinuousLinearMap]
    rw [← Submodule.coe_inner, h2, zero_apply, inner_zero_left]

end Isometries

section Corollaries

variable [TopologicalSpace.SeparableSpace H]

/-- **Leaf E3'' (block form).** Let `K ≤ W` be subspaces with orthogonal projections, `K`
infinite-dimensional, in a separable Hilbert space, and let `T` be supported on `W`
(`P_W T P_W = T`) with `T` and `T†` vanishing on `K`. Then for `n ≥ 1` and `α, β > 0` there is
`N` supported on `W` with `Nⁿ = 0` and `‖T - N‖ ≤ α ‖T‖ + β + ‖Tⁿ‖ / (α βⁿ⁻¹)`.

This is `ASFrame.exists_nilpotent` with `P = P_W - P_K` (the projection onto `W ⊓ Kᗮ`) and
`Q = P_K`. -/
theorem exists_nilpotent_block_of_reducingKernel {T : H →L[ℂ] H} {W K : Submodule ℂ H}
    [W.HasOrthogonalProjection] [K.HasOrthogonalProjection]
    (hT : W.starProjection * T * W.starProjection = T) (hKW : K ≤ W)
    (hKinf : ¬ FiniteDimensional ℂ K)
    (hK : ∀ x ∈ K, T x = 0 ∧ ContinuousLinearMap.adjoint T x = 0)
    {n : ℕ} (hn : 1 ≤ n) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    ∃ N : H →L[ℂ] H, W.starProjection * N * W.starProjection = N ∧ N ^ n = 0 ∧
      ‖T - N‖ ≤ α * ‖T‖ + β + ‖T ^ n‖ / (α * β ^ (n - 1)) := by
  have hPW : IsStarProjection W.starProjection := isStarProjection_starProjection
  have hPK : IsStarProjection K.starProjection := isStarProjection_starProjection
  have hKW' : K.starProjection * W.starProjection = K.starProjection :=
    Submodule.starProjection_comp_starProjection_of_le hKW
  have hWK : W.starProjection * K.starProjection = K.starProjection := by
    have := congrArg star hKW'
    rwa [star_mul, hPK.isSelfAdjoint.star_eq, hPW.isSelfAdjoint.star_eq] at this
  have hP : IsStarProjection (W.starProjection - K.starProjection) :=
    hPK.sub_of_mul_eq_left hPW hKW'
  have hTK : T * K.starProjection = 0 := by
    ext x
    rw [mul_apply_eq_comp, (hK _ (K.starProjection_apply_mem x)).1, zero_apply]
  have hKT : K.starProjection * T = 0 := by
    have h1 : star T * K.starProjection = 0 := by
      ext x
      rw [mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint,
        (hK _ (K.starProjection_apply_mem x)).2, zero_apply]
    have := congrArg star h1
    rwa [star_mul, star_star, hPK.isSelfAdjoint.star_eq, star_zero] at this
  obtain ⟨U, V, hUU, hQU, hVV, hQV, hUV⟩ :=
    exists_isometries_of_isStarProjection hP hPK (by rwa [Submodule.range_starProjection])
  have hframe : ASFrame (W.starProjection - K.starProjection) K.starProjection T U V :=
    ⟨hP, hPK, by rw [sub_mul, hWK, hPK.isIdempotentElem.eq, sub_self],
      by rw [sub_mul, hKT, sub_zero, mul_sub, hT, mul_assoc, hTK, mul_zero, sub_zero],
      hUU, hQU, hVV, hQV, hUV⟩
  obtain ⟨N, hNn, hNsupp, hNnorm⟩ := hframe.exists_nilpotent hn hα hβ
  rw [sub_add_cancel] at hNsupp
  exact ⟨N, hNsupp, hNn, hNnorm⟩

/-- **Leaf E3'' (plain form).** If `T` has a reducing kernel in a separable Hilbert space, then
for `n ≥ 1` and `α, β > 0` there is `N` with `Nⁿ = 0` and
`‖T - N‖ ≤ α ‖T‖ + β + ‖Tⁿ‖ / (α βⁿ⁻¹)`. -/
theorem HasReducingKernel.exists_nilpotent {T : H →L[ℂ] H} {K : Submodule ℂ H}
    (hK : HasReducingKernel T K) {n : ℕ} (hn : 1 ≤ n) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    ∃ N : H →L[ℂ] H, N ^ n = 0 ∧ ‖T - N‖ ≤ α * ‖T‖ + β + ‖T ^ n‖ / (α * β ^ (n - 1)) := by
  have : CompleteSpace K := hK.1.completeSpace_coe
  obtain ⟨N, -, hNn, hNnorm⟩ := exists_nilpotent_block_of_reducingKernel (W := ⊤) (K := K)
    (by simp [Submodule.starProjection_top']) le_top hK.2.1 hK.2.2 hn hα hβ
  exact ⟨N, hNn, hNnorm⟩

/-- An operator with an infinite-dimensional reducing kernel lies within every distance
strictly larger than its spectral radius of a nilpotent operator. -/
theorem HasReducingKernel.exists_nilpotent_norm_sub_lt_of_gelfandRadius_lt
    {T : H →L[ℂ] H} {K : Submodule ℂ H} (hK : HasReducingKernel T K)
    {ε : ℝ} (hε : gelfandRadius T < ε) :
    ∃ N : H →L[ℂ] H, IsNilpotent N ∧ ‖T - N‖ < ε := by
  obtain ⟨r, hrT, hrε⟩ := exists_between hε
  obtain ⟨β, hrβ, hβε⟩ := exists_between hrε
  have hr : 0 < r := lt_of_le_of_lt (gelfandRadius_nonneg T) hrT
  have hβ : 0 < β := hr.trans hrβ
  let η := (ε - β) / 3
  let α := η / (‖T‖ + 1)
  have hη : 0 < η := div_pos (sub_pos.mpr hβε) (by norm_num)
  have hα : 0 < α := div_pos hη (by positivity)
  obtain ⟨C, hC, hpow⟩ := norm_pow_le_mul_pow_of_gelfandRadius_lt T hrT
  have hsmall : 0 < α * η / (C * r) := by positivity
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one hsmall ((div_lt_one hβ).mpr hrβ)
  have hterm : ‖T ^ (m + 1)‖ / (α * β ^ m) < η := by
    rw [div_lt_iff₀ (by positivity)]
    calc
      ‖T ^ (m + 1)‖ ≤ C * r ^ (m + 1) := hpow _
      _ = (r / β) ^ m * (C * r) * β ^ m := by
        rw [div_pow]
        field_simp
        ring
      _ < (α * η / (C * r)) * (C * r) * β ^ m := by gcongr
      _ = η * (α * β ^ m) := by field_simp
  have hnorm : α * ‖T‖ ≤ η := by
    dsimp only [α]
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    gcongr
    linarith
  obtain ⟨N, hN, hclose⟩ := hK.exists_nilpotent (n := m + 1) (by omega) hα hβ
  rw [Nat.add_sub_cancel] at hclose
  refine ⟨N, ⟨m + 1, hN⟩, hclose.trans_lt ?_⟩
  dsimp [η] at hnorm hterm
  linarith

/-- **Leaf E3'.** A quasinilpotent operator with an approximate reducing kernel on a separable
Hilbert space is a norm limit of nilpotent operators.

Given `ε`, take `β = ε / 4`, `α = ε / (4 (‖T‖ + 1))`, and `n` with `‖Tⁿ‖ / (α βⁿ⁻¹) ≤ β / 2`
(Gelfand's formula). The bound `‖T - S‖ + α ‖S‖ + β + ‖Sⁿ‖ / (α βⁿ⁻¹)` is continuous in `S` and
smaller than `ε` at `S = T`, so it stays below `ε` for the operator `T'` with a reducing kernel
given by leaf E4 close enough to `T`; leaf E3'' applied to `T'` gives the nilpotent. -/
theorem mem_closure_isNilpotent_of_hasApproxReducingKernel {T : H →L[ℂ] H}
    (hspec : spectrum ℂ T = {0}) (hT : HasApproxReducingKernel T) :
    T ∈ closure {N : H →L[ℂ] H | IsNilpotent N} := by
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨β, hβdef⟩ : ∃ β : ℝ, β = ε / 4 := ⟨_, rfl⟩
  obtain ⟨α, hαdef⟩ : ∃ α : ℝ, α = ε / (4 * (‖T‖ + 1)) := ⟨_, rfl⟩
  have hβ : 0 < β := by rw [hβdef]; positivity
  have hα : 0 < α := by rw [hαdef]; positivity
  -- choose `n = m + 1` with `‖Tⁿ‖ / (α βᵐ) ≤ β / 2`
  obtain ⟨C₀, hC₀, hbound⟩ := norm_pow_le_mul_pow_of_gelfandRadius_lt T (r := β / 2)
    (by rw [gelfandRadius_eq_zero_of_spectrum_eq hspec]; positivity)
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (show 0 < α / C₀ by positivity)
    (show (1 / 2 : ℝ) < 1 by norm_num)
  rw [lt_div_iff₀ hC₀] at hm
  have hTn : ‖T ^ (m + 1)‖ / (α * β ^ m) ≤ β / 2 := by
    rw [div_le_iff₀ (by positivity)]
    calc ‖T ^ (m + 1)‖ ≤ C₀ * (β / 2) ^ (m + 1) := hbound (m + 1)
      _ = (C₀ * (1 / 2) ^ m) * (β ^ m * (β / 2)) := by ring
      _ ≤ α * (β ^ m * (β / 2)) := by
          gcongr
          linarith
      _ = β / 2 * (α * β ^ m) := by ring
  -- the bound is continuous in the operator
  set g : (H →L[ℂ] H) → ℝ :=
    fun S => ‖T - S‖ + (α * ‖S‖ + β + ‖S ^ (m + 1)‖ / (α * β ^ m)) with hgdef
  have hg : Continuous g := by fun_prop
  have hgT : g T < ε := by
    simp only [hgdef, sub_self, norm_zero, zero_add]
    have h1 : α * ‖T‖ < ε / 4 := by
      rw [hαdef, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith [norm_nonneg T]
    linarith
  obtain ⟨δ, hδ, hball⟩ :=
    Metric.eventually_nhds_iff.mp (hg.continuousAt.eventually_lt continuousAt_const hgT)
  -- a nearby operator with a reducing kernel, and a nilpotent close to it
  obtain ⟨T', K, hK, hTT', -⟩ := hT.exists_hasReducingKernel (half_pos hδ)
  obtain ⟨N, hNn, hNnorm⟩ := hK.exists_nilpotent (show 1 ≤ m + 1 by omega) hα hβ
  rw [Nat.add_sub_cancel] at hNnorm
  have hgT' : g T' < ε := hball (by rw [dist_eq_norm, norm_sub_rev]; linarith)
  refine ⟨N, ⟨m + 1, hNn⟩, ?_⟩
  calc dist T N = ‖T - N‖ := dist_eq_norm T N
    _ ≤ ‖T - T'‖ + ‖T' - N‖ := norm_sub_le_norm_sub_add_norm_sub T T' N
    _ ≤ g T' := by simp only [hgdef]; linarith
    _ < ε := hgT'

end Corollaries

end TransitiveOperators
