module

public import TransitiveOperators.Approx.Similarity

/-!
# The norm closure of the nilpotent operators

Let `Nil = {N : H →L[ℂ] H | IsNilpotent N}` and let `closure Nil` be its norm closure. This file
proves the elementary closure properties of `closure Nil` used in the theorem of
Apostol–Foiaş–Voiculescu.

* **Conjugation and transport (E1a).** Conjugation by a unit maps nilpotents to nilpotents and is
  a homeomorphism, so `V T V⁻¹ ∈ closure Nil ↔ T ∈ closure Nil`; likewise for conjugation by a
  linear isometric equivalence `e : H ≃ₗᵢ[ℂ] H'` of Hilbert spaces. Consequently every operator
  similar to a norm limit of nilpotents is again one.
* **Triangular extension (E1b).** If `e`, `f` are elements of a ring with `(e + f) a = a`,
  `a (e + f) = a` and `f a e = 0`, and the diagonal blocks `e a e`, `f a f` are nilpotent, then
  `a` is nilpotent: `aᵏ e = e (a e)ᵏ`, `f aᵏ = (f a)ᵏ f`, and
  `a^(i+j+1) = aⁱ e a^(j+1) + aⁱ f a^(j+1) = 0`. On a Hilbert space, two operators supported on
  orthogonal blocks `ran p ⟂ ran q` satisfy `‖A + B‖ ≤ max ‖A‖ ‖B‖` (Pythagoras). Together: let
  `p ≤ q` be orthogonal projections, let `T` be supported on `ran q` and leave `ran p` invariant,
  and let the diagonal blocks `p T p` and `(q - p) T (q - p)` be within `ε` of nilpotents `N₁`,
  `N₂` supported on the respective blocks. Then `N = N₁ + p T (q - p) + N₂` is a nilpotent
  supported on `ran q` with `‖T - N‖ ≤ ε`, since `T - N = (p T p - N₁) + ((q-p) T (q-p) - N₂)`.
  Iterating along a finite flag `0 = E₀ ≤ E₁ ≤ ⋯ ≤ E_m = H` of closed invariant subspaces gives
  the finite triangular extension.

## Main statements

* `units_conj_mem_closure_isNilpotent_iff`, `conjStarAlgEquiv_mem_closure_isNilpotent_iff`,
  `image_conjStarAlgEquiv_closure_isNilpotent`,
  `closure_similarityOrbit_subset_closure_isNilpotent_of_mem`.
* `isNilpotent_of_triangular`: block triangular elements of a ring with nilpotent diagonal blocks
  are nilpotent.
* `norm_add_le_max_of_isStarProjection`: orthogonal block sums.
* `isNilpotent_norm_sub_le_of_two_blocks` (two blocks inside a corner `ran q`),
  `isNilpotent_norm_sub_le_of_invariant` (two blocks `E ⊕ Eᗮ`),
  `isNilpotent_norm_sub_le_of_invariant_of_le` (two blocks `E ⊕ (F ⊖ E)` inside `F`),
  `exists_isNilpotent_norm_sub_le_of_chain`, `exists_isNilpotent_norm_sub_le_of_flag` (E1b).
-/

@[expose] public section

noncomputable section

open Filter Topology
open scoped InnerProductSpace

namespace TransitiveOperators

section Conj

variable {A : Type*} [MonoidWithZero A]

theorem isNilpotent_units_conj_iff (V : Aˣ) {T : A} :
    IsNilpotent ((V : A) * T * (↑V⁻¹ : A)) ↔ IsNilpotent T := by
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    rw [Units.conj_pow] at hn
    have h := congrArg (fun S : A => (↑V⁻¹ : A) * S * (V : A)) hn
    simpa [mul_assoc] using h
  · rintro ⟨n, hn⟩
    exact ⟨n, by rw [Units.conj_pow, hn, mul_zero, zero_mul]⟩

variable [TopologicalSpace A] [ContinuousMul A]

theorem units_conj_mem_closure_isNilpotent {T : A} (V : Aˣ)
    (hT : T ∈ closure {N : A | IsNilpotent N}) :
    (V : A) * T * (↑V⁻¹ : A) ∈ closure {N : A | IsNilpotent N} :=
  map_mem_closure (f := fun B : A => (V : A) * B * (↑V⁻¹ : A))
    ((continuous_const.mul continuous_id).mul continuous_const) hT
    fun _ hN => (isNilpotent_units_conj_iff V).mpr hN

/-- **E1a.** The norm closure of the nilpotents is invariant under similarity. -/
theorem units_conj_mem_closure_isNilpotent_iff (V : Aˣ) {T : A} :
    (V : A) * T * (↑V⁻¹ : A) ∈ closure {N : A | IsNilpotent N} ↔
      T ∈ closure {N : A | IsNilpotent N} := by
  refine ⟨fun h => ?_, units_conj_mem_closure_isNilpotent V⟩
  simpa [mul_assoc] using units_conj_mem_closure_isNilpotent V⁻¹ h

end Conj

section Orbit

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

/-- If `T` is a norm limit of nilpotents, so is every norm limit of operators similar to `T`. -/
theorem closure_similarityOrbit_subset_closure_isNilpotent_of_mem {T : X →L[ℂ] X}
    (hT : T ∈ closure {N : X →L[ℂ] X | IsNilpotent N}) :
    closure (similarityOrbit T) ⊆ closure {N : X →L[ℂ] X | IsNilpotent N} := by
  refine closure_minimal ?_ isClosed_closure
  rintro _ ⟨V, rfl⟩
  exact units_conj_mem_closure_isNilpotent V hT

end Orbit

section Transport

variable {H H' : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [CompleteSpace H']

theorem image_conjStarAlgEquiv_setOf_isNilpotent (e : H ≃ₗᵢ[ℂ] H') :
    e.conjStarAlgEquiv '' {N : H →L[ℂ] H | IsNilpotent N} = {N : H' →L[ℂ] H' | IsNilpotent N} := by
  ext N
  refine ⟨?_, fun hN => ⟨e.symm.conjStarAlgEquiv N, ?_, by simp⟩⟩
  · rintro ⟨N, hN, rfl⟩
    exact (isNilpotent_conjStarAlgEquiv_iff e).mpr hN
  · change IsNilpotent _
    rw [← isNilpotent_conjStarAlgEquiv_iff e]
    simpa using hN

/-- Conjugation by a linear isometric equivalence maps the norm closure of the nilpotents onto
the norm closure of the nilpotents. -/
theorem image_conjStarAlgEquiv_closure_isNilpotent (e : H ≃ₗᵢ[ℂ] H') :
    e.conjStarAlgEquiv '' closure {N : H →L[ℂ] H | IsNilpotent N} =
      closure {N : H' →L[ℂ] H' | IsNilpotent N} := by
  rw [image_conjStarAlgEquiv_closure, image_conjStarAlgEquiv_setOf_isNilpotent]

/-- **E1a, transport.** `e T e⁻¹` is a norm limit of nilpotents exactly when `T` is. -/
theorem conjStarAlgEquiv_mem_closure_isNilpotent_iff (e : H ≃ₗᵢ[ℂ] H') {T : H →L[ℂ] H} :
    e.conjStarAlgEquiv T ∈ closure {N : H' →L[ℂ] H' | IsNilpotent N} ↔
      T ∈ closure {N : H →L[ℂ] H | IsNilpotent N} := by
  rw [← image_conjStarAlgEquiv_closure_isNilpotent e,
    (EquivLike.injective e.conjStarAlgEquiv).mem_set_image]

end Transport

section Triangular

/-- **Block triangular elements with nilpotent diagonal blocks are nilpotent.** In a semiring,
let `a` be supported on the "corner" of `e + f` (`(e + f) a = a = a (e + f)`) and block upper
triangular (`f a e = 0`). If the diagonal blocks `e a e` and `f a f` are nilpotent, then so is
`a`. (No idempotency is needed: `a e = e a e` and `f a = f a f` suffice.) -/
theorem isNilpotent_of_triangular {R : Type*} [Semiring R] {e f a : R}
    (ha : (e + f) * a = a) (ha' : a * (e + f) = a) (hfae : f * a * e = 0)
    (h₁ : IsNilpotent (e * a * e)) (h₂ : IsNilpotent (f * a * f)) : IsNilpotent a := by
  obtain ⟨i, hi⟩ := h₁
  obtain ⟨j, hj⟩ := h₂
  -- `a e = e a e` and `f a = f a f`
  have hae : a * e = e * a * e := by
    calc a * e = (e + f) * a * e := by rw [ha]
      _ = e * a * e + f * a * e := by rw [add_mul, add_mul]
      _ = e * a * e := by rw [hfae, add_zero]
  have hfa : f * a = f * a * f := by
    calc f * a = f * (a * (e + f)) := by rw [ha']
      _ = f * a * e + f * a * f := by rw [mul_add, mul_add, mul_assoc, mul_assoc]
      _ = f * a * f := by rw [hfae, zero_add]
  -- `aᵏ e = e (a e)ᵏ` and `f aᵏ = (f a)ᵏ f`
  have hpow₁ : ∀ k : ℕ, a ^ k * e = e * (a * e) ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      calc a ^ (k + 1) * e = a ^ k * (a * e) := by rw [pow_succ, mul_assoc]
        _ = a ^ k * e * (a * e) := by rw [mul_assoc (a ^ k) e, ← mul_assoc e a e, ← hae]
        _ = e * (a * e) ^ (k + 1) := by rw [ih, mul_assoc, pow_succ]
  have hpow₂ : ∀ k : ℕ, f * a ^ k = (f * a) ^ k * f := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      calc f * a ^ (k + 1) = f * a * a ^ k := by rw [pow_succ', mul_assoc]
        _ = f * a * f * a ^ k := by rw [← hfa]
        _ = (f * a) ^ (k + 1) * f := by
          rw [mul_assoc (f * a) f, ih, pow_succ']
          simp only [mul_assoc]
  have hi' : (a * e) ^ i = 0 := by rw [hae]; exact hi
  have hj' : (f * a) ^ (j + 1) = 0 := by rw [hfa, pow_succ, hj, zero_mul]
  refine ⟨i + (j + 1), ?_⟩
  calc a ^ (i + (j + 1)) = a ^ i * ((e + f) * a ^ (j + 1)) := by
        rw [pow_add, pow_succ' a j, ← mul_assoc (e + f), ha]
    _ = a ^ i * e * a ^ (j + 1) + a ^ i * (f * a ^ (j + 1)) := by
        rw [add_mul, mul_add, mul_assoc]
    _ = 0 := by rw [hpow₁, hpow₂, hi', hj', mul_zero, zero_mul, zero_mul, mul_zero, add_zero]

/-- The case `f = 1 - e` of `isNilpotent_of_triangular`: if `(1 - e) a e = 0` and the diagonal
blocks `e a e`, `(1 - e) a (1 - e)` are nilpotent, then `a` is nilpotent. -/
theorem isNilpotent_of_triangular_one_sub {R : Type*} [Ring R] {e a : R}
    (hfae : (1 - e) * a * e = 0) (h₁ : IsNilpotent (e * a * e))
    (h₂ : IsNilpotent ((1 - e) * a * (1 - e))) : IsNilpotent a :=
  isNilpotent_of_triangular (by rw [add_sub_cancel, one_mul]) (by rw [add_sub_cancel, mul_one])
    hfae h₁ h₂

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A star projection (orthogonal projection) does not increase norms. -/
theorem norm_apply_le_of_isStarProjection {p : H →L[ℂ] H} (hp : IsStarProjection p) (x : H) :
    ‖p x‖ ≤ ‖x‖ := by
  obtain ⟨_, hp'⟩ := isStarProjection_iff_eq_starProjection_range.mp hp
  rw [hp']
  exact Submodule.norm_starProjection_apply_le _ x

/-- The ranges of star projections `p`, `q` with `p q = 0` are orthogonal. -/
theorem inner_apply_apply_eq_zero_of_isStarProjection {p q : H →L[ℂ] H}
    (hp : IsStarProjection p) (hpq : p * q = 0) (x y : H) : ⟪p x, q y⟫_ℂ = 0 := by
  rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
    hp.isSelfAdjoint.star_eq, ← mul_apply_eq_comp, hpq, zero_apply, inner_zero_right]

/-- **Orthogonal blocks.** If `A` is supported on `ran p` and `B` on `ran q`, where `p`, `q` are
star projections with `p q = 0`, then `‖A + B‖ ≤ max ‖A‖ ‖B‖`: for every `x`,
`‖(A + B) x‖² = ‖A p x‖² + ‖B q x‖² ≤ max(‖A‖, ‖B‖)² (‖p x‖² + ‖q x‖²)` and
`‖p x‖² + ‖q x‖² = ‖(p + q) x‖² ≤ ‖x‖²`. -/
theorem norm_add_le_max_of_isStarProjection {p q A B : H →L[ℂ] H} (hp : IsStarProjection p)
    (hq : IsStarProjection q) (hpq : p * q = 0) (hA : A = p * A * p) (hB : B = q * B * q) :
    ‖A + B‖ ≤ max ‖A‖ ‖B‖ := by
  set M := max ‖A‖ ‖B‖
  have hM : 0 ≤ M := le_max_of_le_left (norm_nonneg A)
  have hpp : p * p = p := hp.isIdempotentElem.eq
  have hqq : q * q = q := hq.isIdempotentElem.eq
  have hpA : p * A = A := by rw [hA, ← mul_assoc, ← mul_assoc, hpp]
  have hAp : A * p = A := by rw [hA, mul_assoc, hpp]
  have hqB : q * B = B := by rw [hB, ← mul_assoc, ← mul_assoc, hqq]
  have hBq : B * q = B := by rw [hB, mul_assoc, hqq]
  refine ContinuousLinearMap.opNorm_le_bound _ hM fun x => ?_
  -- Pythagoras for `A x ⟂ B x` and for `p x ⟂ q x`
  have h1 : ‖(A + B) x‖ ^ 2 = ‖A x‖ ^ 2 + ‖B x‖ ^ 2 := by
    have hinner : ⟪A x, B x⟫_ℂ = 0 := by
      rw [← hpA, ← hqB, mul_apply_eq_comp, mul_apply_eq_comp]
      exact inner_apply_apply_eq_zero_of_isStarProjection hp hpq _ _
    rw [add_apply, sq, sq, sq, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ hinner]
  have h2 : ‖p x‖ ^ 2 + ‖q x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    have hinner : ⟪p x, q x⟫_ℂ = 0 := inner_apply_apply_eq_zero_of_isStarProjection hp hpq _ _
    have hpqx : ‖(p + q) x‖ ^ 2 = ‖p x‖ ^ 2 + ‖q x‖ ^ 2 := by
      rw [add_apply, sq, sq, sq, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ hinner]
    rw [← hpqx]
    have := norm_apply_le_of_isStarProjection (hp.add hq hpq) x
    gcongr
  have h3 : ‖A x‖ ≤ M * ‖p x‖ := by
    calc ‖A x‖ = ‖A (p x)‖ := by rw [← mul_apply_eq_comp, hAp]
      _ ≤ ‖A‖ * ‖p x‖ := A.le_opNorm _
      _ ≤ M * ‖p x‖ := by gcongr; exact le_max_left _ _
  have h4 : ‖B x‖ ≤ M * ‖q x‖ := by
    calc ‖B x‖ = ‖B (q x)‖ := by rw [← mul_apply_eq_comp, hBq]
      _ ≤ ‖B‖ * ‖q x‖ := B.le_opNorm _
      _ ≤ M * ‖q x‖ := by gcongr; exact le_max_right _ _
  have h5 : ‖(A + B) x‖ ^ 2 ≤ (M * ‖x‖) ^ 2 := by
    rw [h1, mul_pow]
    calc ‖A x‖ ^ 2 + ‖B x‖ ^ 2 ≤ (M * ‖p x‖) ^ 2 + (M * ‖q x‖) ^ 2 := by gcongr
      _ = M ^ 2 * (‖p x‖ ^ 2 + ‖q x‖ ^ 2) := by ring
      _ ≤ M ^ 2 * ‖x‖ ^ 2 := by gcongr
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp h5

/-- If `p ≤ q` are star projections (`p q = p`), then also `q p = p`. -/
theorem mul_eq_right_of_isStarProjection {R : Type*} [Mul R] [StarMul R] {p q : R}
    (hp : IsStarProjection p) (hq : IsStarProjection q) (hpq : p * q = p) : q * p = p := by
  have := congrArg star hpq
  rwa [star_mul, hp.isSelfAdjoint.star_eq, hq.isSelfAdjoint.star_eq] at this

/-- **Two-block triangular extension inside a corner.** Let `p ≤ q` be star projections
(`p q = p`), let `T` be supported on `ran q` (`T = q T q`) and leave `ran p` invariant
(`(q - p) T p = 0`). Let `N₁ = p N₁ p` and `N₂ = (q - p) N₂ (q - p)` be nilpotents within `ε` of
the diagonal blocks `p T p` and `(q - p) T (q - p)`. Then `N₁ + p T (q - p) + N₂` is nilpotent,
supported on `ran q`, and within `ε` of `T`. -/
theorem isNilpotent_norm_sub_le_of_two_blocks {p q T N₁ N₂ : H →L[ℂ] H} {ε : ℝ}
    (hp : IsStarProjection p) (hq : IsStarProjection q) (hpq : p * q = p)
    (hTq : T = q * T * q) (hTp : (q - p) * T * p = 0)
    (hN₁ : IsNilpotent N₁) (hN₁p : N₁ = p * N₁ * p) (hN₂ : IsNilpotent N₂)
    (hN₂p : N₂ = (q - p) * N₂ * (q - p))
    (h₁ : ‖p * T * p - N₁‖ ≤ ε) (h₂ : ‖(q - p) * T * (q - p) - N₂‖ ≤ ε) :
    IsNilpotent (N₁ + p * T * (q - p) + N₂) ∧
      N₁ + p * T * (q - p) + N₂ = q * (N₁ + p * T * (q - p) + N₂) * q ∧
      ‖T - (N₁ + p * T * (q - p) + N₂)‖ ≤ ε := by
  have hqp : q * p = p := mul_eq_right_of_isStarProjection hp hq hpq
  have hrs : IsStarProjection (q - p) := hp.sub_of_mul_eq_left hq hpq
  set r := q - p with hr
  have hpp : p * p = p := hp.isIdempotentElem.eq
  have hqq : q * q = q := hq.isIdempotentElem.eq
  have hrr : r * r = r := hrs.isIdempotentElem.eq
  have hpr : p * r = 0 := by rw [hr, mul_sub, hpq, hpp, sub_self]
  have hrp : r * p = 0 := by rw [hr, sub_mul, hqp, hpp, sub_self]
  have hrq : r * q = r := by rw [hr, sub_mul, hqq, hpq]
  have hpqr : p + r = q := by rw [hr, add_sub_cancel]
  have hpp' : ∀ X, p * (p * X) = p * X := fun X => by rw [← mul_assoc, hpp]
  have hrr' : ∀ X, r * (r * X) = r * X := fun X => by rw [← mul_assoc, hrr]
  have hpr' : ∀ X, p * (r * X) = 0 := fun X => by rw [← mul_assoc, hpr, zero_mul]
  have hrp' : ∀ X, r * (p * X) = 0 := fun X => by rw [← mul_assoc, hrp, zero_mul]
  have hqp' : ∀ X, q * (p * X) = p * X := fun X => by rw [← mul_assoc, hqp]
  have hqr' : ∀ X, q * (r * X) = r * X := fun X => by
    rw [← mul_assoc, hr, mul_sub, hqq, hqp]
  obtain ⟨A, rfl⟩ : ∃ A, N₁ = p * A * p := ⟨N₁, hN₁p⟩
  obtain ⟨B, rfl⟩ : ∃ B, N₂ = r * B * r := ⟨N₂, hN₂p⟩
  set N := p * A * p + p * T * r + r * B * r with hN
  have hqN : q * N = N := by
    simp only [hN, mul_add, mul_assoc, hqp', hqr']
  have hNq : N * q = N := by
    simp only [hN, add_mul, mul_assoc, hpq, hrq]
  refine ⟨?_, by rw [mul_assoc, hNq, hqN], ?_⟩
  · refine isNilpotent_of_triangular (e := p) (f := r) (by rw [hpqr, hqN]) (by rw [hpqr, hNq])
      ?_ ?_ ?_
    · simp only [hN, mul_add, mul_assoc, hrp', hrp, hrr', mul_zero, zero_add]
    · have : p * N * p = p * A * p := by
        simp only [hN, mul_add, add_mul, mul_assoc, hpp', hpp, hpr', hrp, mul_zero, add_zero]
      rwa [this]
    · have : r * N * r = r * B * r := by
        simp only [hN, mul_add, mul_assoc, hrr', hrr, hrp', zero_add]
      rwa [this]
  · have hdecomp : T = p * T * p + p * T * r + r * T * r :=
      calc T = q * T * q := hTq
        _ = (p + r) * T * (p + r) := by rw [hpqr]
        _ = p * T * p + p * T * r + r * T * p + r * T * r := by noncomm_ring
        _ = p * T * p + p * T * r + r * T * r := by rw [hTp, add_zero]
    have hsplit : T - N = (p * T * p - p * A * p) + (r * T * r - r * B * r) := by
      calc T - N = (p * T * p + p * T * r + r * T * r) - N := by rw [← hdecomp]
        _ = (p * T * p - p * A * p) + (r * T * r - r * B * r) := by rw [hN]; abel
    rw [hsplit]
    refine (norm_add_le_max_of_isStarProjection hp hrs hpr ?_ ?_).trans (max_le h₁ h₂)
    · simp only [mul_sub, sub_mul, mul_assoc, hpp', hpp]
    · simp only [mul_sub, sub_mul, mul_assoc, hrr', hrr]

/-- **E1b, two blocks.** Let `E` be a closed subspace invariant under `T`, with orthogonal
projection `P`. If `N₁ = P N₁ P` and `N₂ = (1 - P) N₂ (1 - P)` are nilpotents within `ε` of the
diagonal blocks `P T P` and `(1 - P) T (1 - P)`, then `N₁ + P T (1 - P) + N₂` is a nilpotent
within `ε` of `T`. -/
theorem isNilpotent_norm_sub_le_of_invariant (E : Submodule ℂ H) [E.HasOrthogonalProjection]
    {T N₁ N₂ : H →L[ℂ] H} {ε : ℝ} (hT : ∀ x ∈ E, T x ∈ E)
    (hN₁ : IsNilpotent N₁) (hN₁E : N₁ = E.starProjection * N₁ * E.starProjection)
    (hN₂ : IsNilpotent N₂)
    (hN₂E : N₂ = (1 - E.starProjection) * N₂ * (1 - E.starProjection))
    (h₁ : ‖E.starProjection * T * E.starProjection - N₁‖ ≤ ε)
    (h₂ : ‖(1 - E.starProjection) * T * (1 - E.starProjection) - N₂‖ ≤ ε) :
    IsNilpotent (N₁ + E.starProjection * T * (1 - E.starProjection) + N₂) ∧
      ‖T - (N₁ + E.starProjection * T * (1 - E.starProjection) + N₂)‖ ≤ ε := by
  obtain ⟨h1, -, h3⟩ := isNilpotent_norm_sub_le_of_two_blocks isStarProjection_starProjection
    (IsStarProjection.one _) (mul_one _) (by rw [one_mul, mul_one])
    ((one_sub_starProjection_mul_mul_starProjection_eq_zero_iff E).mpr hT) hN₁ hN₁E hN₂ hN₂E
    h₁ h₂
  exact ⟨h1, h3⟩

/-- If `T` leaves `ran p` invariant and `q p = p`, then `(q - p) T p = 0`. -/
theorem sub_mul_mul_eq_zero_of_one_sub_mul_mul_eq_zero {R : Type*} [Ring R] {p q T : R}
    (hqp : q * p = p) (hpp : p * p = p) (hT : (1 - p) * T * p = 0) : (q - p) * T * p = 0 := by
  have hTp : T * p = p * T * p := by
    rw [sub_mul, sub_mul, one_mul, sub_eq_zero] at hT
    exact hT
  rw [mul_assoc, hTp, ← mul_assoc, ← mul_assoc, sub_mul, hqp, hpp, sub_self, zero_mul, zero_mul]

/-- **E1b, two blocks inside a larger subspace.** Let `E ≤ F` be closed subspaces with orthogonal
projections `P ≤ Q`, let `T` be supported on `F` (`T = Q T Q`) and leave `E` invariant. If
`N₁ = P N₁ P` and `N₂ = (Q - P) N₂ (Q - P)` are nilpotents within `ε` of `P T P` and
`(Q - P) T (Q - P)`, then `N₁ + P T (Q - P) + N₂` is a nilpotent supported on `F` and within `ε`
of `T`. This is the inductive step of the finite triangular extension. -/
theorem isNilpotent_norm_sub_le_of_invariant_of_le (E F : Submodule ℂ H)
    [E.HasOrthogonalProjection] [F.HasOrthogonalProjection] (hEF : E ≤ F)
    {T N₁ N₂ : H →L[ℂ] H} {ε : ℝ} (hTF : T = F.starProjection * T * F.starProjection)
    (hT : ∀ x ∈ E, T x ∈ E)
    (hN₁ : IsNilpotent N₁) (hN₁E : N₁ = E.starProjection * N₁ * E.starProjection)
    (hN₂ : IsNilpotent N₂)
    (hN₂E : N₂ = (F.starProjection - E.starProjection) * N₂ *
      (F.starProjection - E.starProjection))
    (h₁ : ‖E.starProjection * T * E.starProjection - N₁‖ ≤ ε)
    (h₂ : ‖(F.starProjection - E.starProjection) * T * (F.starProjection - E.starProjection) -
      N₂‖ ≤ ε) :
    IsNilpotent (N₁ + E.starProjection * T * (F.starProjection - E.starProjection) + N₂) ∧
      N₁ + E.starProjection * T * (F.starProjection - E.starProjection) + N₂ =
        F.starProjection *
          (N₁ + E.starProjection * T * (F.starProjection - E.starProjection) + N₂) *
          F.starProjection ∧
      ‖T - (N₁ + E.starProjection * T * (F.starProjection - E.starProjection) + N₂)‖ ≤ ε := by
  have hpq : E.starProjection * F.starProjection = E.starProjection :=
    Submodule.starProjection_comp_starProjection_of_le hEF
  have hqp : F.starProjection * E.starProjection = E.starProjection :=
    mul_eq_right_of_isStarProjection isStarProjection_starProjection
      isStarProjection_starProjection hpq
  exact isNilpotent_norm_sub_le_of_two_blocks isStarProjection_starProjection
    isStarProjection_starProjection hpq hTF
    (sub_mul_mul_eq_zero_of_one_sub_mul_mul_eq_zero hqp E.isIdempotentElem_starProjection.eq
      ((one_sub_starProjection_mul_mul_starProjection_eq_zero_iff E).mpr hT))
    hN₁ hN₁E hN₂ hN₂E h₁ h₂

/-- **E1b, finite triangular extension along a chain of projections.** Let
`0 = P 0 ≤ P 1 ≤ ⋯ ≤ P m = 1` be star projections (`P i P j = P i` for `i ≤ j`) whose ranges are
invariant under `T`. If every diagonal block `Qᵢ T Qᵢ`, `Qᵢ = P (i+1) - P i`, is within `ε` of a
nilpotent supported on the block, then `T` is within `ε` of a nilpotent. -/
theorem exists_isNilpotent_norm_sub_le_of_chain {T : H →L[ℂ] H} {ε : ℝ} (hε : 0 ≤ ε) {m : ℕ}
    (P : ℕ → H →L[ℂ] H) (hP : ∀ i, IsStarProjection (P i))
    (hmono : ∀ i j, i ≤ j → P i * P j = P i) (h0 : P 0 = 0) (hm : P m = 1)
    (hT : ∀ i ≤ m, (1 - P i) * T * P i = 0)
    (hblock : ∀ i < m, ∃ N : H →L[ℂ] H, IsNilpotent N ∧
      N = (P (i + 1) - P i) * N * (P (i + 1) - P i) ∧
      ‖(P (i + 1) - P i) * T * (P (i + 1) - P i) - N‖ ≤ ε) :
    ∃ N : H →L[ℂ] H, IsNilpotent N ∧ ‖T - N‖ ≤ ε := by
  have key : ∀ j ≤ m, ∃ N : H →L[ℂ] H, IsNilpotent N ∧ N = P j * N * P j ∧
      ‖P j * T * P j - N‖ ≤ ε := by
    intro j
    induction j with
    | zero => exact fun _ => ⟨0, IsNilpotent.zero, by simp, by simp [h0, hε]⟩
    | succ j ih =>
      intro hj
      obtain ⟨N₁, hN₁, hN₁p, h₁⟩ := ih (by omega)
      obtain ⟨N₂, hN₂, hN₂p, h₂⟩ := hblock j (by omega)
      have hpq : P j * P (j + 1) = P j := hmono j (j + 1) (by omega)
      have hqp : P (j + 1) * P j = P j := mul_eq_right_of_isStarProjection (hP j) (hP (j + 1)) hpq
      have hpp : P j * P j = P j := (hP j).isIdempotentElem.eq
      have hqq : P (j + 1) * P (j + 1) = P (j + 1) := (hP (j + 1)).isIdempotentElem.eq
      have hqq' : ∀ X, P (j + 1) * (P (j + 1) * X) = P (j + 1) * X := fun X => by
        rw [← mul_assoc, hqq]
      have hpq' : ∀ X, P j * (P (j + 1) * X) = P j * X := fun X => by rw [← mul_assoc, hpq]
      -- the invariance of `ran (P j)` under the compression of `T` to `ran (P (j+1))`
      have hTp : (P (j + 1) - P j) * (P (j + 1) * T * P (j + 1)) * P j = 0 := by
        have h1 : (1 - P j) * T * P j = 0 := hT j (by omega)
        have h2 : (1 - P (j + 1)) * T * P (j + 1) = 0 := hT (j + 1) hj
        calc (P (j + 1) - P j) * (P (j + 1) * T * P (j + 1)) * P j
            = (1 - P j) * T * P j - (1 - P (j + 1)) * T * (P (j + 1) * P j) := by
              simp only [sub_mul, mul_assoc, one_mul, hqq', hpq', hqp]
              abel
          _ = 0 := by rw [h1, ← mul_assoc, h2, zero_mul, sub_zero]
      obtain ⟨hnil, hsupp, hnorm⟩ := isNilpotent_norm_sub_le_of_two_blocks
        (T := P (j + 1) * T * P (j + 1)) (hP j) (hP (j + 1)) hpq
        (by simp only [mul_assoc, hqq, hqq']) hTp hN₁ hN₁p hN₂ hN₂p
        (by simpa only [mul_assoc, hpq', hqp] using h₁)
        (by simpa only [sub_mul, mul_sub, mul_assoc, hqq, hqq', hpq', hqp, hpq] using h₂)
      exact ⟨_, hnil, hsupp, hnorm⟩
  obtain ⟨N, hN, -, hTN⟩ := key m le_rfl
  rw [hm, one_mul, mul_one] at hTN
  exact ⟨N, hN, hTN⟩

/-- **E1b, finite triangular extension.** Let `⊥ = E 0 ≤ E 1 ≤ ⋯ ≤ E m = ⊤` be closed subspaces
invariant under `T`, with block projections
`Qᵢ = (E (i+1)).starProjection - (E i).starProjection`. If every diagonal block `Qᵢ T Qᵢ` is
within `ε` of a nilpotent supported on the block, then `T` is within `ε` of a nilpotent. -/
theorem exists_isNilpotent_norm_sub_le_of_flag {m : ℕ} (E : Fin (m + 1) → Submodule ℂ H)
    [∀ i, (E i).HasOrthogonalProjection] (hE : Monotone E) (h0 : E 0 = ⊥)
    (hm : E (Fin.last m) = ⊤) {T : H →L[ℂ] H} (hT : ∀ i, ∀ x ∈ E i, T x ∈ E i) {ε : ℝ}
    (hε : 0 ≤ ε)
    (hblock : ∀ i : Fin m, ∃ N : H →L[ℂ] H, IsNilpotent N ∧
      N = ((E i.succ).starProjection - (E i.castSucc).starProjection) * N *
        ((E i.succ).starProjection - (E i.castSucc).starProjection) ∧
      ‖((E i.succ).starProjection - (E i.castSucc).starProjection) * T *
        ((E i.succ).starProjection - (E i.castSucc).starProjection) - N‖ ≤ ε) :
    ∃ N : H →L[ℂ] H, IsNilpotent N ∧ ‖T - N‖ ≤ ε := by
  let idx : ℕ → Fin (m + 1) := fun i => ⟨min i m, by omega⟩
  have hidx : ∀ i (hi : i ≤ m), idx i = ⟨i, by omega⟩ := fun i hi => Fin.ext (min_eq_left hi)
  refine exists_isNilpotent_norm_sub_le_of_chain hε (m := m)
    (fun i => (E (idx i)).starProjection)
    (fun _ => isStarProjection_starProjection) (fun i j hij => ?_) ?_ ?_ (fun i hi => ?_)
    (fun i hi => ?_)
  · exact Submodule.starProjection_comp_starProjection_of_le
      (hE (Fin.mk_le_mk.mpr (min_le_min_right m hij)))
  · have hbot : E (idx 0) = ⊥ := by rw [hidx 0 (Nat.zero_le m), Fin.mk_zero, h0]
    ext x
    exact (Submodule.mem_bot ℂ).mp (hbot.le (Submodule.starProjection_apply_mem _ x))
  · have htop : E (idx m) = ⊤ := by rw [hidx m le_rfl]; exact hm
    ext x
    exact Submodule.starProjection_eq_self_iff.mpr (htop.ge Submodule.mem_top)
  · exact (one_sub_starProjection_mul_mul_starProjection_eq_zero_iff _).mpr (hT (idx i))
  · have h1 : idx (i + 1) = (⟨i, hi⟩ : Fin m).succ := by rw [hidx (i + 1) hi]; rfl
    have h2 : idx i = (⟨i, hi⟩ : Fin m).castSucc := by rw [hidx i hi.le]; rfl
    simp only [h1, h2]
    exact hblock ⟨i, hi⟩

end Triangular

end TransitiveOperators
