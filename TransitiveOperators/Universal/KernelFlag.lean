module

public import TransitiveOperators.Universal.JordanModel

/-!
# Nilpotent operators are limits of operators similar to Jordan models (B3)

Let `N` be an operator on a separable Hilbert space with `N ^ m = 0`. We show that `N` is a norm
limit of operators similar to Jordan models with blocks of size at most `m`
(`mem_closure_jordanModels_of_pow_eq_zero`).

**Levels.** Write `H = K₀ ⊕ ⋯ ⊕ K_{m-1}` with `K_j = ker N^{j+1} ⊖ ker N^j`, and let `P j` be the
orthogonal projection onto `K_j`. Then `N` is *strictly block upper triangular*: it maps `K_i`
into `K₀ ⊕ ⋯ ⊕ K_{i-1}` (`LowersBy P 1 N`), and its superdiagonal blocks
`P j * N * P (j + 1) : K_{j+1} → K_j` are injective.

**Algebra of levels.** For a family of pairwise orthogonal projections `P j` summing to `1`
(`IsLevelFamily`), an operator `T` *lowers the level by `r`* if `P l * T * P i = 0` unless
`l + r ≤ i`, and *shifts the level by `d`* if `P l * T * P i = 0` unless `i = l + d`. Both notions
behave additively under products; an operator lowering the level by `1` is nilpotent.

**Normalising the superdiagonal (perturbation).** If the superdiagonal block `B = P j X P (j+1)`
is injective, its polar decomposition `B = U |B|` has an isometry `U` on `K_{j+1}`
(`exists_polar`, built with `LinearMap.extendOfNorm` on the dense range of `|B| + (1 - P (j+1))`).
Replacing `X` by `X + ε² U` changes the block into `U (|B| + ε²)`, and conjugating by the
invertible operator `G = |B| + ε² P (j+1) + (1 - P (j+1))`, which acts only on `K_{j+1}`, turns
it into the isometry `U`; the next block is multiplied by `G` and stays injective. Doing this for
`j = 0, 1, …` and using that the target set is closed and similarity invariant, it suffices to
treat operators whose superdiagonal blocks are all isometries.

**Killing the higher blocks (similarity).** If all superdiagonal blocks of `X` are isometries, let
`J` be the superdiagonal part of `X`. Then `J* J = 1 - P 0`, and with
`Ψ = ∑_{p<m} X^p (1 - J J*) J*^p` one checks `X Ψ = Ψ J`; moreover `Ψ - 1` lowers the level, so
`Ψ` is invertible, and `X = Ψ J Ψ⁻¹`.

**Jordan basis.** An operator `J` that shifts the levels by one with `J* J = 1 - P 0` is a Jordan
model: with `R_k = K_k ∩ ker J*` and Hilbert bases `e_k` of `R_k`, the vectors `J^{k-i} e_k(a)`
form a Hilbert basis of Jordan chains. Orthonormality comes from `J*^p J^p = 1` on `K_k`
(`p ≤ k`) and `R_k ⊥ ran J`; completeness from the telescoping identity
`∑_{p<m} J^p (1 - J J*) J*^p = 1 - J^m J*^m = 1`.

## Main statements

* `IsLevelFamily`, `LowersBy`, `ShiftsBy` and their calculus.
* `mem_similarityOrbit_superdiag`: `X` is similar to its superdiagonal part when all
  superdiagonal blocks are isometries.
* `isJordanModel_of_shiftsBy`: an operator shifting the levels by one with `J* J = 1 - P 0` is a
  Jordan model.
* `exists_polar`: polar decomposition of an operator that is injective on the range of a
  projection.
* `mem_closure_jordanModels_of_pow_eq_zero` (B3).
-/

@[expose] public section

noncomputable section

open scoped InnerProductSpace

namespace TransitiveOperators

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

section LevelCalculus

/-- `T` lowers the level by at least `r`: `P l * T * P i = 0` unless `l + r ≤ i`. -/
def LowersBy (P : ℕ → H →L[ℂ] H) (r : ℤ) (T : H →L[ℂ] H) : Prop :=
  ∀ l i : ℕ, (i : ℤ) < l + r → P l * T * P i = 0

/-- `T` shifts the level by exactly `d`: `P l * T * P i = 0` unless `i = l + d`. -/
def ShiftsBy (P : ℕ → H →L[ℂ] H) (d : ℤ) (T : H →L[ℂ] H) : Prop :=
  ∀ l i : ℕ, (i : ℤ) ≠ l + d → P l * T * P i = 0

variable {P : ℕ → H →L[ℂ] H}

theorem LowersBy.mono {r r' : ℤ} {T : H →L[ℂ] H} (h : LowersBy P r T) (hr : r' ≤ r) :
    LowersBy P r' T :=
  fun l i hi => h l i (by omega)

theorem lowersBy_zero (r : ℤ) : LowersBy P r 0 :=
  fun l i _ => by simp

theorem LowersBy.add {r : ℤ} {S T : H →L[ℂ] H} (hS : LowersBy P r S) (hT : LowersBy P r T) :
    LowersBy P r (S + T) :=
  fun l i hi => by rw [mul_add, add_mul, hS l i hi, hT l i hi, add_zero]

theorem LowersBy.sub {r : ℤ} {S T : H →L[ℂ] H} (hS : LowersBy P r S) (hT : LowersBy P r T) :
    LowersBy P r (S - T) :=
  fun l i hi => by rw [mul_sub, sub_mul, hS l i hi, hT l i hi, sub_zero]

theorem LowersBy.smul {r : ℤ} {T : H →L[ℂ] H} (hT : LowersBy P r T) (c : ℂ) :
    LowersBy P r (c • T) :=
  fun l i hi => by rw [mul_smul_comm, smul_mul_assoc, hT l i hi, smul_zero]

theorem lowersBy_sum {ι : Type*} (s : Finset ι) {r : ℤ} {T : ι → H →L[ℂ] H}
    (h : ∀ a ∈ s, LowersBy P r (T a)) : LowersBy P r (∑ a ∈ s, T a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using lowersBy_zero r
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add
      (ih fun b hb => h b (Finset.mem_insert_of_mem hb))

theorem ShiftsBy.lowersBy {d : ℤ} {T : H →L[ℂ] H} (h : ShiftsBy P d T) : LowersBy P d T :=
  fun l i hi => h l i (by omega)

theorem shiftsBy_zero (d : ℤ) : ShiftsBy P d 0 :=
  fun l i _ => by simp

theorem ShiftsBy.add {d : ℤ} {S T : H →L[ℂ] H} (hS : ShiftsBy P d S) (hT : ShiftsBy P d T) :
    ShiftsBy P d (S + T) :=
  fun l i hi => by rw [mul_add, add_mul, hS l i hi, hT l i hi, add_zero]

theorem ShiftsBy.sub {d : ℤ} {S T : H →L[ℂ] H} (hS : ShiftsBy P d S) (hT : ShiftsBy P d T) :
    ShiftsBy P d (S - T) :=
  fun l i hi => by rw [mul_sub, sub_mul, hS l i hi, hT l i hi, sub_zero]

theorem ShiftsBy.of_eq {d e : ℤ} {T : H →L[ℂ] H} (h : ShiftsBy P d T) (hde : d = e) :
    ShiftsBy P e T :=
  hde ▸ h

theorem shiftsBy_sum {ι : Type*} (s : Finset ι) {d : ℤ} {T : ι → H →L[ℂ] H}
    (h : ∀ a ∈ s, ShiftsBy P d (T a)) : ShiftsBy P d (∑ a ∈ s, T a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using shiftsBy_zero d
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add
      (ih fun b hb => h b (Finset.mem_insert_of_mem hb))

end LevelCalculus

variable [CompleteSpace H]

section Levels

/-- Pairwise orthogonal projections `P 0, …, P (m - 1)` summing to the identity, with `P j = 0`
for `j ≥ m`: the projections onto the levels of an orthogonal decomposition of `H`. -/
structure IsLevelFamily (m : ℕ) (P : ℕ → H →L[ℂ] H) : Prop where
  isStarProjection : ∀ j, IsStarProjection (P j)
  mul_eq_zero : ∀ i j, i ≠ j → P i * P j = 0
  eq_zero : ∀ j, m ≤ j → P j = 0
  sum_eq_one : ∑ j ∈ Finset.range m, P j = 1

variable {m : ℕ} {P : ℕ → H →L[ℂ] H}

namespace IsLevelFamily

variable (hP : IsLevelFamily m P)
include hP

theorem mul_self (j : ℕ) : P j * P j = P j :=
  (hP.isStarProjection j).isIdempotentElem.eq

theorem star_eq (j : ℕ) : star (P j) = P j :=
  (hP.isStarProjection j).isSelfAdjoint.star_eq

theorem mul_eq_ite (i j : ℕ) : P i * P j = if i = j then P i else 0 := by
  split_ifs with h
  · rw [h, hP.mul_self]
  · exact hP.mul_eq_zero i j h

/-- `T = ∑_l P l * T`. -/
theorem sum_mul (T : H →L[ℂ] H) : ∑ l ∈ Finset.range m, P l * T = T := by
  rw [← Finset.sum_mul, hP.sum_eq_one, one_mul]

/-- `T = ∑_i T * P i`. -/
theorem mul_sum (T : H →L[ℂ] H) : ∑ i ∈ Finset.range m, T * P i = T := by
  rw [← Finset.mul_sum, hP.sum_eq_one, mul_one]

/-- An operator is the sum of its blocks. -/
theorem sum_sum_blocks (T : H →L[ℂ] H) :
    ∑ l ∈ Finset.range m, ∑ i ∈ Finset.range m, P l * T * P i = T := by
  simp_rw [← Finset.mul_sum, hP.sum_eq_one, mul_one, hP.sum_mul]

/-- Inserting `1 = ∑_k P k` in the middle of a product of blocks. -/
theorem mul_mul_mul_eq_sum (S T : H →L[ℂ] H) (l i : ℕ) :
    P l * (S * T) * P i = ∑ k ∈ Finset.range m, (P l * S * P k) * (P k * T * P i) := by
  have h : ∀ k, (P l * S * P k) * (P k * T * P i) = P l * S * P k * T * P i := fun k => by
    calc (P l * S * P k) * (P k * T * P i) = P l * S * (P k * P k) * T * P i := by
          simp only [mul_assoc]
      _ = P l * S * P k * T * P i := by rw [hP.mul_self]
  simp_rw [h]
  rw [← Finset.sum_mul, ← Finset.sum_mul, ← Finset.mul_sum, hP.sum_eq_one, mul_one]
  simp only [mul_assoc]

theorem eq_zero_of_forall_blocks {T : H →L[ℂ] H}
    (h : ∀ l i, l < m → i < m → P l * T * P i = 0) : T = 0 := by
  rw [← hP.sum_sum_blocks T]
  refine Finset.sum_eq_zero fun l hl => Finset.sum_eq_zero fun i hi => ?_
  exact h l i (Finset.mem_range.mp hl) (Finset.mem_range.mp hi)

/-- The block `P l * (P a * T * P b) * P i` of a single block. -/
theorem proj_mul_block_mul_proj (T : H →L[ℂ] H) (l a b i : ℕ) :
    P l * (P a * T * P b) * P i = if l = a ∧ b = i then P a * T * P b else 0 := by
  have h : P l * (P a * T * P b) * P i = (P l * P a) * T * (P b * P i) := by
    simp only [mul_assoc]
  rw [h, hP.mul_eq_ite l a, hP.mul_eq_ite b i]
  by_cases h1 : l = a <;> by_cases h2 : b = i
  · subst h1; subst h2; simp
  · simp [h2]
  · simp [h1]
  · simp [h1]

theorem lowersBy_mul {r s : ℤ} {S T : H →L[ℂ] H} (hS : LowersBy P s S) (hT : LowersBy P r T) :
    LowersBy P (s + r) (S * T) := by
  intro l i hi
  rw [hP.mul_mul_mul_eq_sum]
  refine Finset.sum_eq_zero fun k _ => ?_
  by_cases hk : (k : ℤ) < l + s
  · rw [hS l k hk, zero_mul]
  · rw [hT k i (by omega), mul_zero]

theorem shiftsBy_mul {d e : ℤ} {S T : H →L[ℂ] H} (hS : ShiftsBy P d S) (hT : ShiftsBy P e T) :
    ShiftsBy P (d + e) (S * T) := by
  intro l i hi
  rw [hP.mul_mul_mul_eq_sum]
  refine Finset.sum_eq_zero fun k _ => ?_
  by_cases hk : (k : ℤ) = l + d
  · rw [hT k i (by omega), mul_zero]
  · rw [hS l k hk, zero_mul]

theorem shiftsBy_one : ShiftsBy P 0 1 := by
  intro l i hi
  rw [mul_one, hP.mul_eq_zero l i (by omega)]

theorem shiftsBy_proj (j : ℕ) : ShiftsBy P 0 (P j) := by
  intro l i hi
  rw [hP.mul_eq_ite l j]
  split_ifs with h
  · rw [hP.mul_eq_zero l i (by omega)]
  · rw [zero_mul]

theorem lowersBy_pow {r : ℤ} {T : H →L[ℂ] H} (hT : LowersBy P r T) (n : ℕ) :
    LowersBy P (n * r) (T ^ n) := by
  induction n with
  | zero => exact (pow_zero T ▸ hP.shiftsBy_one.lowersBy).mono (by simp)
  | succ n ih =>
    rw [pow_succ']
    exact (hP.lowersBy_mul hT ih).mono (le_of_eq (by push_cast; ring))

theorem shiftsBy_pow {d : ℤ} {T : H →L[ℂ] H} (hT : ShiftsBy P d T) (n : ℕ) :
    ShiftsBy P (n * d) (T ^ n) := by
  induction n with
  | zero => exact (pow_zero T ▸ hP.shiftsBy_one).of_eq (by simp)
  | succ n ih =>
    rw [pow_succ']
    exact (hP.shiftsBy_mul hT ih).of_eq (by push_cast; ring)

theorem star_block (T : H →L[ℂ] H) (l i : ℕ) : star (P l * T * P i) = P i * star T * P l := by
  rw [star_mul, star_mul, hP.star_eq, hP.star_eq, ← mul_assoc]

theorem shiftsBy_star {d : ℤ} {T : H →L[ℂ] H} (hT : ShiftsBy P d T) :
    ShiftsBy P (-d) (star T) := by
  intro l i hi
  rw [← hP.star_block, hT i l (by omega), star_zero]

/-- An operator lowering the level by at least `m` vanishes. -/
theorem eq_zero_of_lowersBy {r : ℤ} {T : H →L[ℂ] H} (hT : LowersBy P r T) (hr : (m : ℤ) ≤ r) :
    T = 0 :=
  hP.eq_zero_of_forall_blocks fun l i _ hi => hT l i (by omega)

/-- An operator lowering the level is nilpotent: `T ^ m = 0`. -/
theorem pow_eq_zero_of_lowersBy {T : H →L[ℂ] H} (hT : LowersBy P 1 T) : T ^ m = 0 :=
  hP.eq_zero_of_lowersBy (hP.lowersBy_pow hT m) (by simp)

/-- An operator lowering the level by `r` kills the levels below `r`. -/
theorem mul_proj_eq_zero_of_lowersBy {r : ℤ} {T : H →L[ℂ] H} (hT : LowersBy P r T) {k : ℕ}
    (hk : (k : ℤ) < r) : T * P k = 0 := by
  rw [← hP.sum_mul (T * P k)]
  refine Finset.sum_eq_zero fun l _ => ?_
  rw [← mul_assoc]
  exact hT l k (by omega)

/-- An operator lowering the level kills the bottom level. -/
theorem mul_proj_zero_of_lowersBy {T : H →L[ℂ] H} (hT : LowersBy P 1 T) : T * P 0 = 0 :=
  hP.mul_proj_eq_zero_of_lowersBy hT (by norm_num)

/-- An operator shifting the level by `d` maps the level `k` into the level `k - d`. -/
theorem proj_mul_mul_proj_of_shiftsBy {d : ℤ} {T : H →L[ℂ] H} (hT : ShiftsBy P d T) {l i : ℕ}
    (hi : (i : ℤ) = l + d) : P l * T * P i = T * P i := by
  conv_rhs => rw [← hP.sum_mul (T * P i)]
  rw [Finset.sum_eq_single l (fun k _ hk => by rw [← mul_assoc]; exact hT k i (by omega))]
  · rw [mul_assoc]
  · intro hl
    rw [hP.eq_zero l (by simpa using hl), zero_mul]

theorem proj_mul_eq_of_shiftsBy {d : ℤ} {T : H →L[ℂ] H} (hT : ShiftsBy P d T) {l i : ℕ}
    (hi : (i : ℤ) = l + d) : P l * T = P l * T * P i := by
  conv_lhs => rw [← hP.mul_sum (P l * T)]
  refine Finset.sum_eq_single i (fun k _ hk => hT l k (by omega)) fun h => ?_
  rw [hP.eq_zero i (by simpa using h), mul_zero]

/-- An operator shifting the level by `0` commutes with the level projections. -/
theorem commute_of_shiftsBy_zero {T : H →L[ℂ] H} (hT : ShiftsBy P 0 T) (k : ℕ) :
    Commute (P k) T := by
  have h1 := hP.proj_mul_eq_of_shiftsBy hT (l := k) (i := k) (by simp)
  have h2 := hP.proj_mul_mul_proj_of_shiftsBy hT (l := k) (i := k) (by simp)
  exact h1.trans h2

end IsLevelFamily

end Levels

section Superdiag

variable {m : ℕ} {P : ℕ → H →L[ℂ] H}

/-- The superdiagonal part `∑_{j<m} P j * X * P (j + 1)` of `X`. -/
def superdiag (m : ℕ) (P : ℕ → H →L[ℂ] H) (X : H →L[ℂ] H) : H →L[ℂ] H :=
  ∑ j ∈ Finset.range m, P j * X * P (j + 1)

/-- The superdiagonal block `P j * X * P (j + 1)` is an isometry on the level `j + 1`. -/
def IsoBlock (P : ℕ → H →L[ℂ] H) (X : H →L[ℂ] H) (j : ℕ) : Prop :=
  star (P j * X * P (j + 1)) * (P j * X * P (j + 1)) = P (j + 1)

/-- The superdiagonal block `P j * X * P (j + 1)` is injective on the level `j + 1`. -/
def InjBlock (P : ℕ → H →L[ℂ] H) (X : H →L[ℂ] H) (j : ℕ) : Prop :=
  ∀ x, (P j * X * P (j + 1)) x = 0 → P (j + 1) x = 0

namespace IsLevelFamily

variable (hP : IsLevelFamily m P)
include hP

theorem proj_mul_superdiag_mul_proj (X : H →L[ℂ] H) (l i : ℕ) :
    P l * superdiag m P X * P i = if i = l + 1 then P l * X * P i else 0 := by
  rw [superdiag, Finset.mul_sum, Finset.sum_mul]
  simp_rw [hP.proj_mul_block_mul_proj]
  by_cases hi : i = l + 1
  · subst hi
    rw [ite_eq_left rfl, Finset.sum_eq_single l]
    · rw [ite_eq_left ⟨rfl, rfl⟩]
    · intro j _ hj
      rw [ite_eq_right]
      omega
    · intro hl
      rw [ite_eq_left ⟨rfl, rfl⟩, hP.eq_zero l (by simpa using hl), zero_mul, zero_mul]
  · rw [ite_eq_right hi]
    exact Finset.sum_eq_zero fun j _ => ite_eq_right (by omega)

theorem shiftsBy_superdiag (X : H →L[ℂ] H) : ShiftsBy P 1 (superdiag m P X) := by
  intro l i hi
  rw [hP.proj_mul_superdiag_mul_proj, ite_eq_right (by omega)]

theorem lowersBy_sub_superdiag {X : H →L[ℂ] H} (hX : LowersBy P 1 X) :
    LowersBy P 2 (X - superdiag m P X) := by
  intro l i hi
  rw [mul_sub, sub_mul, hP.proj_mul_superdiag_mul_proj]
  split_ifs with h
  · exact sub_self _
  · rw [hX l i (by omega), sub_zero]

theorem star_superdiag_mul_superdiag {X : H →L[ℂ] H} (hiso : ∀ j, IsoBlock P X j) :
    star (superdiag m P X) * superdiag m P X = 1 - P 0 := by
  rw [superdiag, star_sum, Finset.sum_mul_sum]
  have h : ∀ j ∈ Finset.range m, ∑ k ∈ Finset.range m,
      star (P j * X * P (j + 1)) * (P k * X * P (k + 1)) = P (j + 1) := by
    intro j hj
    rw [Finset.sum_eq_single j]
    · exact hiso j
    · intro k _ hkj
      rw [hP.star_block]
      calc P (j + 1) * star X * P j * (P k * X * P (k + 1))
          = P (j + 1) * star X * (P j * P k) * X * P (k + 1) := by simp only [mul_assoc]
        _ = 0 := by rw [hP.mul_eq_zero j k (Ne.symm hkj)]; simp
    · exact fun hj' => absurd hj hj'
  rw [Finset.sum_congr rfl h, eq_sub_iff_add_eq, ← Finset.sum_range_succ' (fun j => P j) m,
    Finset.sum_range_succ, hP.sum_eq_one, hP.eq_zero m le_rfl, add_zero]

end IsLevelFamily

end Superdiag

section Intertwiner

variable {m : ℕ} {P : ℕ → H →L[ℂ] H}

/-- The operator `Ψ = ∑_{p<m} X^p (1 - J J*) J*^p`, which intertwines `J` with `X`. -/
def intertwiner (m : ℕ) (X J : H →L[ℂ] H) : H →L[ℂ] H :=
  ∑ p ∈ Finset.range m, X ^ p * (1 - J * star J) * star J ^ p

namespace IsLevelFamily

variable (hP : IsLevelFamily m P)
include hP

theorem shiftsBy_one_sub_mul_star {J : H →L[ℂ] H} (hJ : ShiftsBy P 1 J) :
    ShiftsBy P 0 (1 - J * star J) :=
  hP.shiftsBy_one.sub ((hP.shiftsBy_mul hJ (hP.shiftsBy_star hJ)).of_eq (by norm_num))

theorem one_sub_mul_star_mul {J : H →L[ℂ] H} (hJ : ShiftsBy P 1 J)
    (hJ1 : star J * J = 1 - P 0) : (1 - J * star J) * J = 0 := by
  rw [sub_mul, one_mul, mul_assoc, hJ1, mul_sub, mul_one,
    hP.mul_proj_zero_of_lowersBy hJ.lowersBy, sub_zero, sub_self]

/-- The intertwining relation `X Ψ = Ψ J`. -/
theorem mul_intertwiner {X J : H →L[ℂ] H} (hX : LowersBy P 1 X) (hJ : ShiftsBy P 1 J)
    (hJ1 : star J * J = 1 - P 0) : X * intertwiner m X J = intertwiner m X J * J := by
  have hFJ := hP.one_sub_mul_star_mul hJ hJ1
  have hterm : ∀ p : ℕ, X ^ (p + 1) * (1 - J * star J) * star J ^ p * P 0 = 0 := by
    intro p
    apply hP.mul_proj_zero_of_lowersBy
    exact (hP.lowersBy_mul (hP.lowersBy_mul (hP.lowersBy_pow hX (p + 1))
      (hP.shiftsBy_one_sub_mul_star hJ).lowersBy)
      (hP.shiftsBy_pow (hP.shiftsBy_star hJ) p).lowersBy).mono (by push_cast; omega)
  have key : ∀ p : ℕ, X * (X ^ p * (1 - J * star J) * star J ^ p) =
      X ^ (p + 1) * (1 - J * star J) * star J ^ (p + 1) * J := by
    intro p
    calc X * (X ^ p * (1 - J * star J) * star J ^ p)
        = X ^ (p + 1) * (1 - J * star J) * star J ^ p := by
          rw [pow_succ' X p]; simp only [mul_assoc]
      _ = X ^ (p + 1) * (1 - J * star J) * star J ^ p -
          X ^ (p + 1) * (1 - J * star J) * star J ^ p * P 0 := by rw [hterm p, sub_zero]
      _ = X ^ (p + 1) * (1 - J * star J) * star J ^ p * (star J * J) := by
          rw [hJ1, mul_sub (X ^ (p + 1) * (1 - J * star J) * star J ^ p) 1 (P 0), mul_one]
      _ = X ^ (p + 1) * (1 - J * star J) * star J ^ (p + 1) * J := by
          rw [pow_succ (star J) p]; simp only [mul_assoc]
  rcases m with _ | n
  · simp [intertwiner]
  · have hXm : X ^ (n + 1) = 0 := hP.pow_eq_zero_of_lowersBy hX
    rw [intertwiner, Finset.mul_sum, Finset.sum_mul]
    conv_lhs => rw [Finset.sum_range_succ]
    conv_rhs => rw [Finset.sum_range_succ']
    rw [← mul_assoc X, ← mul_assoc X, ← pow_succ', hXm, pow_zero, pow_zero, one_mul, mul_one,
      hFJ]
    simp only [zero_mul, add_zero]
    exact Finset.sum_congr rfl fun p _ => key p

/-- The telescoping identity `∑_{p<m} J^p (1 - J J*) J*^p = 1`. -/
theorem intertwiner_self {J : H →L[ℂ] H} (hJ : LowersBy P 1 J) : intertwiner m J J = 1 := by
  have h : ∀ p : ℕ, J ^ p * (1 - J * star J) * star J ^ p =
      J ^ p * star J ^ p - J ^ (p + 1) * star J ^ (p + 1) := by
    intro p
    rw [pow_succ J p, pow_succ' (star J) p]
    simp only [mul_sub, sub_mul, mul_one, mul_assoc]
  rw [intertwiner, Finset.sum_congr rfl fun p _ => h p,
    Finset.sum_range_sub' (fun p => J ^ p * star J ^ p) m, hP.pow_eq_zero_of_lowersBy hJ]
  simp

theorem lowersBy_pow_sub_pow {X J : H →L[ℂ] H} (hX : LowersBy P 1 X) (hJ : LowersBy P 1 J)
    (hXJ : LowersBy P 2 (X - J)) (p : ℕ) : LowersBy P (p + 1) (X ^ p - J ^ p) := by
  induction p with
  | zero => simpa using lowersBy_zero (P := P) 1
  | succ p ih =>
    have h : X ^ (p + 1) - J ^ (p + 1) = X * (X ^ p - J ^ p) + (X - J) * J ^ p := by
      rw [pow_succ' X p, pow_succ' J p]; noncomm_ring
    rw [h]
    refine LowersBy.add ((hP.lowersBy_mul hX ih).mono ?_)
      ((hP.lowersBy_mul hXJ (hP.lowersBy_pow hJ p)).mono ?_)
    · push_cast; omega
    · push_cast; omega

theorem lowersBy_intertwiner_sub_one {X J : H →L[ℂ] H} (hX : LowersBy P 1 X)
    (hJ : ShiftsBy P 1 J) (hXJ : LowersBy P 2 (X - J)) :
    LowersBy P 1 (intertwiner m X J - 1) := by
  rw [← hP.intertwiner_self hJ.lowersBy, intertwiner, intertwiner, ← Finset.sum_sub_distrib]
  refine lowersBy_sum _ fun p _ => ?_
  rw [← sub_mul, ← sub_mul]
  exact (hP.lowersBy_mul (hP.lowersBy_mul (hP.lowersBy_pow_sub_pow hX hJ.lowersBy hXJ p)
    (hP.shiftsBy_one_sub_mul_star hJ).lowersBy)
    (hP.shiftsBy_pow (hP.shiftsBy_star hJ) p).lowersBy).mono (by omega)

theorem isUnit_intertwiner {X J : H →L[ℂ] H} (hX : LowersBy P 1 X) (hJ : ShiftsBy P 1 J)
    (hXJ : LowersBy P 2 (X - J)) : IsUnit (intertwiner m X J) := by
  have h : IsNilpotent (intertwiner m X J - 1) :=
    ⟨m, hP.pow_eq_zero_of_lowersBy (hP.lowersBy_intertwiner_sub_one hX hJ hXJ)⟩
  simpa using h.isUnit_one_add

/-- If all superdiagonal blocks of a strictly block upper triangular operator `X` are isometries,
then `X` is similar to its superdiagonal part. -/
theorem mem_similarityOrbit_superdiag {X : H →L[ℂ] H} (hX : LowersBy P 1 X)
    (hiso : ∀ j, IsoBlock P X j) : X ∈ similarityOrbit (superdiag m P X) := by
  have hJ := hP.shiftsBy_superdiag X
  have hJ1 := hP.star_superdiag_mul_superdiag hiso
  obtain ⟨u, hu⟩ := hP.isUnit_intertwiner hX hJ (hP.lowersBy_sub_superdiag hX)
  have hcomm := hP.mul_intertwiner hX hJ hJ1
  rw [← hu] at hcomm
  refine ⟨u, ?_⟩
  calc (u : H →L[ℂ] H) * superdiag m P X * ↑u⁻¹ = X * u * ↑u⁻¹ := by rw [hcomm]
    _ = X := by rw [mul_assoc, Units.mul_inv, mul_one]

end IsLevelFamily

end Intertwiner

section JordanBasisOfLevels

variable {m : ℕ} {P : ℕ → H →L[ℂ] H}

theorem inner_apply_left_eq_inner_star (T : H →L[ℂ] H) (x y : H) :
    ⟪T x, y⟫_ℂ = ⟪x, star T y⟫_ℂ := by
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]

omit [CompleteSpace H] in
/-- A vector orthogonal to all vectors of a Hilbert basis vanishes. -/
theorem eq_zero_of_forall_inner_hilbertBasis {ι : Type*} (b : HilbertBasis ι ℂ H) {x : H}
    (h : ∀ i, ⟪b i, x⟫_ℂ = 0) : x = 0 := by
  have h1 := b.hasSum_repr x
  simp only [b.repr_apply_apply, h, zero_smul] at h1
  exact h1.unique hasSum_zero

/-- The tops of the Jordan chains in the level `k`: the fixed space `K_k ∩ ker J*` of the
projection `P k * (1 - J J*)`. -/
abbrev chainTops (P : ℕ → H →L[ℂ] H) (J : H →L[ℂ] H) (k : ℕ) : Submodule ℂ H :=
  (1 - P k * (1 - J * star J)).ker

namespace IsLevelFamily

variable (hP : IsLevelFamily m P)
include hP

theorem star_mul_one_sub_mul_star {J : H →L[ℂ] H} (hJ : ShiftsBy P 1 J)
    (hJ1 : star J * J = 1 - P 0) : star J * (1 - J * star J) = 0 := by
  have h : P 0 * star J = 0 := by
    rw [← hP.star_eq 0, ← star_mul, hP.mul_proj_zero_of_lowersBy hJ.lowersBy, star_zero]
  rw [mul_sub, mul_one, ← mul_assoc, hJ1, sub_mul, one_mul, sub_sub_cancel, h]

theorem chainProj_mul_self {J : H →L[ℂ] H} (hJ : ShiftsBy P 1 J) (hJ1 : star J * J = 1 - P 0)
    (k : ℕ) : P k * (1 - J * star J) * (P k * (1 - J * star J)) = P k * (1 - J * star J) := by
  have hc := hP.commute_of_shiftsBy_zero (hP.shiftsBy_one_sub_mul_star hJ) k
  have hF : (1 - J * star J) * (1 - J * star J) = 1 - J * star J := by
    calc (1 - J * star J) * (1 - J * star J)
        = (1 - J * star J) - J * (star J * (1 - J * star J)) := by noncomm_ring
      _ = 1 - J * star J := by rw [hP.star_mul_one_sub_mul_star hJ hJ1, mul_zero, sub_zero]
  calc P k * (1 - J * star J) * (P k * (1 - J * star J))
      = P k * ((1 - J * star J) * P k) * (1 - J * star J) := by simp only [mul_assoc]
    _ = P k * (1 - J * star J) := by
      rw [← hc.eq, ← mul_assoc, hP.mul_self, mul_assoc, hF]

theorem star_chainProj {J : H →L[ℂ] H} (hJ : ShiftsBy P 1 J) (k : ℕ) :
    star (P k * (1 - J * star J)) = P k * (1 - J * star J) := by
  rw [star_mul, hP.star_eq, star_sub, star_one, star_mul, star_star,
    (hP.commute_of_shiftsBy_zero (hP.shiftsBy_one_sub_mul_star hJ) k).eq]

theorem apply_of_mem_chainTops {J : H →L[ℂ] H} (hJ : ShiftsBy P 1 J)
    (hJ1 : star J * J = 1 - P 0) {k : ℕ} {e : H} (he : e ∈ chainTops P J k) :
    P k e = e ∧ star J e = 0 := by
  have he' : (P k * (1 - J * star J)) e = e := by
    have : (1 - P k * (1 - J * star J)) e = 0 := he
    rw [sub_apply, one_apply_eq_self, sub_eq_zero] at this
    exact this.symm
  constructor
  · rw [← he', ← mul_apply_eq_comp, ← mul_assoc, hP.mul_self]
  · rw [← he', ← mul_apply_eq_comp,
      (hP.commute_of_shiftsBy_zero (hP.shiftsBy_one_sub_mul_star hJ) k).eq, ← mul_assoc,
      hP.star_mul_one_sub_mul_star hJ hJ1, zero_mul, zero_apply]

/-- `J*^r J^r` is the identity on the levels `≥ r` when `J* J = 1 - P 0`. -/
theorem star_pow_mul_pow_mul_proj {J : H →L[ℂ] H} (hJ : ShiftsBy P 1 J)
    (hJ1 : star J * J = 1 - P 0) {r l : ℕ} (hrl : r ≤ l) :
    star J ^ r * J ^ r * P l = P l := by
  induction r with
  | zero => simp
  | succ r ih =>
    have h1 : J ^ r * P l = P (l - r) * (J ^ r * P l) := by
      rw [← mul_assoc,
        hP.proj_mul_mul_proj_of_shiftsBy (hP.shiftsBy_pow hJ r) (l := l - r) (i := l) (by omega)]
    calc star J ^ (r + 1) * J ^ (r + 1) * P l = star J ^ r * (star J * J) * (J ^ r * P l) := by
          rw [pow_succ (star J), pow_succ' J]; simp only [mul_assoc]
      _ = star J ^ r * ((1 - P 0) * (P (l - r) * (J ^ r * P l))) := by
          rw [hJ1, ← h1, mul_assoc]
      _ = star J ^ r * (P (l - r) * (J ^ r * P l)) := by
          rw [sub_mul, one_mul, ← mul_assoc (P 0), hP.mul_eq_zero 0 (l - r) (by omega), zero_mul,
            sub_zero]
      _ = P l := by rw [← h1, ← mul_assoc]; exact ih (by omega)

theorem pow_apply_mem_level {J : H →L[ℂ] H} (hJ : ShiftsBy P 1 J) {k i : ℕ} (hi : i ≤ k)
    {e : H} (he : P k e = e) : P i ((J ^ (k - i)) e) = (J ^ (k - i)) e := by
  have h := hP.proj_mul_mul_proj_of_shiftsBy (hP.shiftsBy_pow hJ (k - i)) (l := i) (i := k)
    (by omega)
  have h' := congrArg (fun T => T e) h
  simpa only [mul_apply_eq_comp, he] using h'

theorem pow_succ_apply_eq_zero {J : H →L[ℂ] H} (hJ : ShiftsBy P 1 J) {k : ℕ} {e : H}
    (he : P k e = e) : (J ^ (k + 1)) e = 0 := by
  rw [← he, ← mul_apply_eq_comp,
    hP.mul_proj_eq_zero_of_lowersBy (hP.lowersBy_pow hJ.lowersBy (k + 1)) (by push_cast; omega),
    zero_apply]

theorem inner_chain_of_ne {J : H →L[ℂ] H} (hJ : ShiftsBy P 1 J) {k k' i i' : ℕ} (hi : i ≤ k)
    (hi' : i' ≤ k') (hii' : i ≠ i') {e e' : H} (he : P k e = e) (he' : P k' e' = e') :
    ⟪(J ^ (k - i)) e, (J ^ (k' - i')) e'⟫_ℂ = 0 := by
  rw [← hP.pow_apply_mem_level hJ hi he, ← hP.pow_apply_mem_level hJ hi' he',
    inner_apply_left_eq_inner_star, hP.star_eq, ← mul_apply_eq_comp, hP.mul_eq_zero i i' hii',
    zero_apply, inner_zero_right]

theorem inner_chain_self {J : H →L[ℂ] H} (hJ : ShiftsBy P 1 J) (hJ1 : star J * J = 1 - P 0)
    {k i : ℕ} (hi : i ≤ k) (e : H) {e' : H} (he' : P k e' = e') :
    ⟪(J ^ (k - i)) e, (J ^ (k - i)) e'⟫_ℂ = ⟪e, e'⟫_ℂ := by
  rw [inner_apply_left_eq_inner_star, ← mul_apply_eq_comp, star_pow, ← he', ← mul_apply_eq_comp,
    hP.star_pow_mul_pow_mul_proj hJ hJ1 (by omega)]

theorem inner_chain_of_lt {J : H →L[ℂ] H} (hJ : ShiftsBy P 1 J) (hJ1 : star J * J = 1 - P 0)
    {k k' i : ℕ} (hk : k' < k) (hi : i ≤ k') (e : H) {e' : H} (he' : P k' e' = e')
    (hJe' : star J e' = 0) : ⟪(J ^ (k - i)) e, (J ^ (k' - i)) e'⟫_ℂ = 0 := by
  have h1 : J ^ (k - i) = J ^ (k' - i) * (J * J ^ (k - k' - 1)) := by
    rw [← pow_succ', ← pow_add]; congr 1; omega
  rw [h1, mul_apply_eq_comp, inner_apply_left_eq_inner_star, ← mul_apply_eq_comp, star_pow,
    ← he', ← mul_apply_eq_comp, hP.star_pow_mul_pow_mul_proj hJ hJ1 (by omega), he',
    mul_apply_eq_comp, inner_apply_left_eq_inner_star, hJe', inner_zero_right]

/-- An operator `J` shifting the levels by one with `J* J = 1 - P 0` is a Jordan model: the
vectors `J^{k-i} e_k(a)`, for Hilbert bases `e_k` of the spaces `K_k ∩ ker J*` of chain tops,
form a Hilbert basis of Jordan chains. -/
theorem isJordanModel_of_shiftsBy [TopologicalSpace.SeparableSpace H] {J : H →L[ℂ] H}
    (hJ : ShiftsBy P 1 J) (hJ1 : star J * J = 1 - P 0) : IsJordanModel m J := by
  classical
  choose w b hb using fun k : ℕ => exists_hilbertBasis ℂ (chainTops P J k)
  clear hb
  have hcount : ∀ k, Countable (w k) := fun k => countable_of_hilbertBasis (b k)
  have htop : ∀ k (c : w k), P k (b k c : H) = b k c ∧ star J (b k c : H) = 0 := fun k c =>
    hP.apply_of_mem_chainTops hJ hJ1 (b k c).2
  let ι : Fin m → Type := fun k => Shrink.{0} (w k)
  let eq : ∀ k : Fin m, ι k ≃ w k := fun k => (equivShrink.{0} (w k)).symm
  let top : ∀ k : Fin m, ι k → H := fun k a => (b k (eq k a) : H)
  let v : (Σ k : Fin m, Fin ((k : ℕ) + 1) × ι k) → H :=
    fun x => (J ^ ((x.1 : ℕ) - (x.2.1 : ℕ))) (top x.1 x.2.2)
  have hv : Orthonormal ℂ v := by
    rw [orthonormal_iff_ite]
    rintro ⟨k, i, a⟩ ⟨k', i', a'⟩
    have hik : (i : ℕ) ≤ k := Nat.lt_succ_iff.mp i.2
    have hik' : (i' : ℕ) ≤ k' := Nat.lt_succ_iff.mp i'.2
    obtain ⟨hPa, hJa⟩ := htop k (eq k a)
    obtain ⟨hPa', hJa'⟩ := htop k' (eq k' a')
    show ⟪(J ^ ((k : ℕ) - i)) (top k a), (J ^ ((k' : ℕ) - i')) (top k' a')⟫_ℂ = _
    by_cases hii : (i : ℕ) = i'
    · by_cases hkk : k = k'
      · subst hkk
        obtain rfl : i = i' := Fin.ext hii
        rw [hP.inner_chain_self hJ hJ1 hik _ hPa']
        simp only [top]
        rw [← Submodule.coe_inner, orthonormal_iff_ite.mp (b k).orthonormal]
        simp [(eq k).injective.eq_iff]
      · have hkk' : (k : ℕ) ≠ k' := fun h => hkk (Fin.ext h)
        rw [ite_eq_right (fun h => hkk (congrArg Sigma.fst h)), ← hii]
        rcases lt_or_gt_of_ne hkk' with h | h
        · exact inner_eq_zero_symm.mp
            (hP.inner_chain_of_lt hJ hJ1 h (by omega) _ hPa hJa)
        · exact hP.inner_chain_of_lt hJ hJ1 h (by omega) _ hPa' hJa'
    · rw [ite_eq_right (fun h => by cases h; exact hii rfl)]
      exact hP.inner_chain_of_ne hJ hik hik' hii hPa hPa'
  have hsp : (Submodule.span ℂ (Set.range v))ᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro y hy
    have hy' : ∀ x, ⟪v x, y⟫_ℂ = 0 := fun x =>
      (Submodule.mem_orthogonal _ y).mp hy (v x) (Submodule.subset_span ⟨x, rfl⟩)
    have hkey : ∀ k p : ℕ, k < m → p ≤ k →
        (P k * (1 - J * star J)) ((star J ^ p) y) = 0 := by
      intro k p hk hpk
      have hzmem : (P k * (1 - J * star J)) ((star J ^ p) y) ∈ chainTops P J k := by
        show (1 - P k * (1 - J * star J)) ((P k * (1 - J * star J)) ((star J ^ p) y)) = 0
        rw [sub_apply, one_apply_eq_self, ← mul_apply_eq_comp (P k * (1 - J * star J))
          (P k * (1 - J * star J)), hP.chainProj_mul_self hJ hJ1, sub_self]
      have h0 : (⟨_, hzmem⟩ : chainTops P J k) = 0 := by
        apply eq_zero_of_forall_inner_hilbertBasis (b k)
        intro c
        rw [Submodule.coe_inner]
        show ⟪(b k c : H), (P k * (1 - J * star J)) ((star J ^ p) y)⟫_ℂ = 0
        have hc : (P k * (1 - J * star J)) (b k c : H) = b k c := by
          have : (1 - P k * (1 - J * star J)) (b k c : H) = 0 := (b k c).2
          rw [sub_apply, one_apply_eq_self, sub_eq_zero] at this
          exact this.symm
        rw [← hP.star_chainProj hJ k, ← inner_apply_left_eq_inner_star, hc, ← star_pow,
          ← inner_apply_left_eq_inner_star]
        have h := hy' ⟨⟨k, hk⟩, (⟨k - p, Nat.lt_succ_of_le (Nat.sub_le k p)⟩, (eq ⟨k, hk⟩).symm c)⟩
        simp only [v, top, Equiv.apply_symm_apply] at h
        rwa [Nat.sub_sub_self hpk] at h
      exact congrArg Subtype.val h0
    calc y = intertwiner m J J y := by rw [hP.intertwiner_self hJ.lowersBy, one_apply_eq_self]
      _ = ∑ p ∈ Finset.range m, (J ^ p * (1 - J * star J) * star J ^ p) y := by
          rw [intertwiner, sum_apply]
      _ = 0 := by
          refine Finset.sum_eq_zero fun p _ => ?_
          have h1 : J ^ p * (1 - J * star J) * star J ^ p =
              ∑ k ∈ Finset.range m, J ^ p * (P k * (1 - J * star J)) * star J ^ p := by
            rw [← Finset.sum_mul, ← Finset.mul_sum, ← Finset.sum_mul, hP.sum_eq_one, one_mul]
          rw [h1, sum_apply]
          refine Finset.sum_eq_zero fun k hk => ?_
          by_cases hpk : p ≤ k
          · rw [mul_apply_eq_comp, mul_apply_eq_comp, hkey k p (Finset.mem_range.mp hk) hpk,
              map_zero]
          · rw [← mul_assoc (J ^ p), hP.mul_proj_eq_zero_of_lowersBy
              (hP.lowersBy_pow hJ.lowersBy p) (by omega), zero_mul, zero_mul,
              zero_apply]
  refine ⟨⟨ι, fun k => Countable.of_equiv _ (eq k).symm, HilbertBasis.mkOfOrthogonalEqBot hv hsp,
    fun k i a => ?_⟩⟩
  rw [HilbertBasis.coe_mkOfOrthogonalEqBot]
  show J ((J ^ ((k : ℕ) - i)) (top k a)) =
    if i = 0 then 0 else (J ^ ((k : ℕ) - ((i - 1 : Fin ((k : ℕ) + 1)) : ℕ))) (top k a)
  obtain ⟨hPa, -⟩ := htop k (eq k a)
  have hik : (i : ℕ) ≤ k := Nat.lt_succ_iff.mp i.2
  rw [← mul_apply_eq_comp, ← pow_succ']
  split_ifs with hi
  · subst hi
    simpa using hP.pow_succ_apply_eq_zero hJ hPa
  · have hi0 : (i : ℕ) ≠ 0 := fun h => hi (Fin.ext h)
    rw [Fin.coe_sub_one, ite_eq_right hi]
    congr 2
    omega

end IsLevelFamily

end JordanBasisOfLevels

section Polar

omit [CompleteSpace H] in
/-- Two operators that agree on a dense range agree. -/
theorem ext_of_denseRange {e f g : H →L[ℂ] H} (he : DenseRange e)
    (h : ∀ x, f (e x) = g (e x)) : f = g := by
  ext y
  exact he.induction_on y (isClosed_eq f.continuous g.continuous) h

/-- An injective self-adjoint operator has dense range. -/
theorem denseRange_of_isSelfAdjoint {e : H →L[ℂ] H} (he : IsSelfAdjoint e)
    (hinj : ∀ x, e x = 0 → x = 0) : DenseRange e := by
  have h1 : e.rangeᗮ = ⊥ := by
    rw [ContinuousLinearMap.orthogonal_range, ← ContinuousLinearMap.star_eq_adjoint, he.star_eq]
    exact (Submodule.eq_bot_iff _).mpr fun x hx => hinj x hx
  have h2 : Dense (e.range : Set H) := Submodule.dense_iff_topologicalClosure_eq_top.mpr
    (Submodule.topologicalClosure_eq_top_iff.mpr h1)
  rw [LinearMap.coe_range] at h2
  exact h2

theorem abs_mul_eq_of_mul_eq {P B : H →L[ℂ] H} (hBP : B * P = B) : B.abs * P = B.abs := by
  ext x
  rw [mul_apply_eq_comp]
  have : B.abs (x - P x) = 0 := by
    rw [← norm_eq_zero, ContinuousLinearMap.norm_abs_apply, map_sub, ← mul_apply_eq_comp B P,
      hBP, sub_self, norm_zero]
  rwa [map_sub, sub_eq_zero, eq_comm] at this

theorem mul_abs_eq_of_mul_eq {P B : H →L[ℂ] H} (hP : IsSelfAdjoint P) (hBP : B * P = B) :
    P * B.abs = B.abs := by
  have := congrArg star (abs_mul_eq_of_mul_eq hBP)
  rwa [star_mul, hP.star_eq, (ContinuousLinearMap.isSelfAdjoint_abs B).star_eq] at this

/-- Polar decomposition of an operator `B = B P` that is injective on the range of the
projection `P`: `B = U |B|` with `U* U = P`, and the range of `U` lies in every subspace
containing the range of `B`. -/
theorem exists_polar {P B : H →L[ℂ] H} (hP : IsStarProjection P) (hBP : B * P = B)
    (hinj : ∀ x, B x = 0 → P x = 0) :
    ∃ U : H →L[ℂ] H, star U * U = P ∧ U * P = U ∧ U * B.abs = B ∧
      ∀ Q : H →L[ℂ] H, Q * B = B → Q * U = U := by
  have hnA : ∀ x, ‖B.abs x‖ = ‖B x‖ := B.norm_abs_apply
  have hPP : P * P = P := hP.isIdempotentElem.eq
  have hPsa : star P = P := hP.isSelfAdjoint.star_eq
  have hAP := abs_mul_eq_of_mul_eq hBP
  have hPA := mul_abs_eq_of_mul_eq hP.isSelfAdjoint hBP
  have hPe : ∀ x, P ((B.abs + (1 - P)) x) = B.abs x := by
    intro x
    rw [add_apply, sub_apply, one_apply_eq_self, map_add, map_sub, ← mul_apply_eq_comp P B.abs,
      hPA, ← mul_apply_eq_comp P P, hPP, sub_self, add_zero]
  have heP : ∀ x, (B.abs + (1 - P)) (P x) = B.abs x := by
    intro x
    rw [add_apply, sub_apply, one_apply_eq_self, ← mul_apply_eq_comp B.abs P, hAP,
      ← mul_apply_eq_comp P P, hPP, sub_self, add_zero]
  have hnorm_e : ∀ x, ‖(B.abs + (1 - P)) x‖ ^ 2 = ‖B.abs x‖ ^ 2 + ‖(1 - P) x‖ ^ 2 := by
    intro x
    have horth : ⟪B.abs x, (1 - P) x⟫_ℂ = 0 := by
      rw [← hPA, mul_apply_eq_comp, inner_apply_left_eq_inner_star, hPsa,
        ← mul_apply_eq_comp P (1 - P), mul_sub, mul_one, hPP, sub_self, zero_apply,
        inner_zero_right]
    have h := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (B.abs x) ((1 - P) x) horth
    rw [← sq, ← sq, ← sq] at h
    rw [add_apply]
    exact h
  have hBe : ∀ x, ‖B x‖ ≤ 1 * ‖(B.abs + (1 - P)) x‖ := by
    intro x
    rw [one_mul, ← hnA]
    nlinarith [norm_nonneg (B.abs x), norm_nonneg ((B.abs + (1 - P)) x),
      norm_nonneg ((1 - P) x), hnorm_e x]
  have he_inj : ∀ x, (B.abs + (1 - P)) x = 0 → x = 0 := by
    intro x hx
    have h := hnorm_e x
    rw [hx, norm_zero, zero_pow two_ne_zero, eq_comm] at h
    obtain ⟨h1, h2⟩ := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).mp h
    rw [pow_eq_zero_iff two_ne_zero, norm_eq_zero] at h1 h2
    have hBx : B x = 0 := by rw [← norm_eq_zero, ← hnA, h1, norm_zero]
    rw [sub_apply, one_apply_eq_self, hinj x hBx, sub_zero] at h2
    exact h2
  have hesa : IsSelfAdjoint (B.abs + (1 - P)) :=
    (ContinuousLinearMap.isSelfAdjoint_abs B).add ((IsSelfAdjoint.one _).sub hP.isSelfAdjoint)
  have hdense : DenseRange ⇑(B.abs + (1 - P)) := denseRange_of_isSelfAdjoint hesa he_inj
  set U := (B : H →ₗ[ℂ] H).extendOfNorm ((B.abs + (1 - P) : H →L[ℂ] H) : H →ₗ[ℂ] H) with hU
  have hUe : ∀ x, U ((B.abs + (1 - P)) x) = B x := fun x =>
    LinearMap.extendOfNorm_eq (f := (B : H →ₗ[ℂ] H)) hdense ⟨1, hBe⟩ x
  have hUA : ∀ x, U (B.abs x) = B x := fun x => by
    rw [← heP, hUe, ← mul_apply_eq_comp, hBP]
  refine ⟨U, ?_, ?_, ?_, ?_⟩
  · have hnorm : ∀ y, ‖U y‖ = ‖P y‖ := fun y =>
      hdense.induction_on y
        (isClosed_eq (continuous_norm.comp U.continuous) (continuous_norm.comp P.continuous))
        fun x => by rw [hUe, hPe, hnA]
    apply ContinuousLinearMap.coe_injective
    rw [← ext_inner_map]
    intro y
    show ⟪(star U * U) y, y⟫_ℂ = ⟪P y, y⟫_ℂ
    have hPy : ⟪P y, y⟫_ℂ = ⟪P y, P y⟫_ℂ := by
      conv_lhs => rw [← hPP, mul_apply_eq_comp]
      rw [inner_apply_left_eq_inner_star, hPsa]
    rw [hPy, mul_apply_eq_comp, inner_apply_left_eq_inner_star, star_star,
      inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, hnorm]
  · exact ext_of_denseRange hdense fun x => by rw [mul_apply_eq_comp, hPe, hUA, hUe]
  · ext x
    rw [mul_apply_eq_comp, hUA]
  · intro Q hQ
    exact ext_of_denseRange hdense fun x => by
      rw [mul_apply_eq_comp, hUe, ← mul_apply_eq_comp, hQ]

/-- `|B| + c² P + (1 - P)` is invertible for `c ≠ 0` real and `|B| ≥ 0`. -/
theorem isUnit_add_smul_add {P A : H →L[ℂ] H} (hP : IsStarProjection P) (hA : 0 ≤ A) {c : ℝ}
    (hc : c ≠ 0) : IsUnit (A + ((c : ℂ) ^ 2) • P + (1 - P)) := by
  have hPP : P * P = P := hP.isIdempotentElem.eq
  have h1 : P * (1 - P) = 0 := by rw [mul_sub, mul_one, hPP, sub_self]
  have h2 : (1 - P) * P = 0 := by rw [sub_mul, one_mul, hPP, sub_self]
  have h3 : (1 - P) * (1 - P) = 1 - P := by rw [sub_mul, one_mul, h1, sub_zero]
  have hRR : ∀ a b : ℂ, (a • P + (1 - P)) * (b • P + (1 - P)) = (a * b) • P + (1 - P) := by
    intro a b
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_smul, hPP, h1, h2, h3,
      smul_zero, add_zero, zero_add]
    rw [mul_comm b a]
  have hc' : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc
  have hRunit : IsUnit ((c : ℂ) • P + (1 - P)) := by
    refine ⟨⟨(c : ℂ) • P + (1 - P), (c : ℂ)⁻¹ • P + (1 - P), ?_, ?_⟩, rfl⟩
    · rw [hRR, mul_inv_cancel₀ hc', one_smul, add_sub_cancel]
    · rw [hRR, inv_mul_cancel₀ hc', one_smul, add_sub_cancel]
  have hRsa : IsSelfAdjoint ((c : ℂ) • P + (1 - P)) := by
    refine (IsSelfAdjoint.smul ?_ hP.isSelfAdjoint).add ((IsSelfAdjoint.one _).sub hP.isSelfAdjoint)
    exact Complex.conj_ofReal c
  have hpos : IsStrictlyPositive (((c : ℂ) • P + (1 - P)) * 1 * ((c : ℂ) • P + (1 - P))) :=
    IsStrictlyPositive.conjugate_of_isUnit_of_isSelfAdjoint 1 _ hRunit hRsa isStrictlyPositive_one
  rw [mul_one, hRR, ← sq] at hpos
  rw [add_assoc]
  exact (IsStrictlyPositive.nonneg_add hA hpos).isUnit

end Polar

section Normalisation

variable {m : ℕ} {P : ℕ → H →L[ℂ] H}

omit [CompleteSpace H] in
/-- The closure of the union of the similarity orbits of the Jordan models with `m` levels is
invariant under similarity. -/
theorem units_conj_mem_closure_jordanModels {m : ℕ} (V : (H →L[ℂ] H)ˣ) {X : H →L[ℂ] H}
    (hX : X ∈ closure (⋃ (J : H →L[ℂ] H) (_ : IsJordanModel m J), similarityOrbit J)) :
    ↑V * X * (↑V⁻¹ : H →L[ℂ] H) ∈
      closure (⋃ (J : H →L[ℂ] H) (_ : IsJordanModel m J), similarityOrbit J) :=
  map_mem_closure (f := fun B : H →L[ℂ] H => ↑V * B * (↑V⁻¹ : H →L[ℂ] H))
    (continuous_units_conj V) hX fun Y hY => by
    simp only [Set.mem_iUnion] at hY ⊢
    obtain ⟨J, hJ, hYJ⟩ := hY
    exact ⟨J, hJ, by rw [← similarityOrbit_eq_of_mem hYJ]; exact units_conj_mem_similarityOrbit V Y⟩

omit [CompleteSpace H] in
/-- Blocks of an operator conjugated by an invertible operator commuting with the levels. -/
theorem block_units_conj (G : (H →L[ℂ] H)ˣ) (hG : ∀ k, Commute (P k) G) (Z : H →L[ℂ] H)
    (l i : ℕ) : P l * (↑G * Z * ↑G⁻¹) * P i = ↑G * (P l * Z * P i) * ↑G⁻¹ := by
  have hG' : Commute (P i) (↑G⁻¹ : H →L[ℂ] H) := (hG i).units_inv_right
  calc P l * (↑G * Z * ↑G⁻¹) * P i = (P l * ↑G) * Z * (↑G⁻¹ * P i) := by simp only [mul_assoc]
    _ = (↑G * P l) * Z * (P i * ↑G⁻¹) := by rw [(hG l).eq, hG'.eq]
    _ = ↑G * (P l * Z * P i) * ↑G⁻¹ := by simp only [mul_assoc]

namespace IsLevelFamily

variable (hP : IsLevelFamily m P)
include hP

/-- **Normalisation step.** Let `Ω` be closed and similarity invariant. If every operator that
lowers the level, whose superdiagonal blocks below `j + 1` are isometries and whose other
superdiagonal blocks are injective, lies in `Ω`, then the same holds with `j` in place of
`j + 1`. The block `B = P j X P (j+1) = U |B|` is replaced by `B + ε² U = U (|B| + ε²)`, and the
conjugation by `G = |B| + ε² P (j+1) + (1 - P (j+1))` turns it into `U`. -/
theorem mem_of_step {Ω : Set (H →L[ℂ] H)} (hΩ : IsClosed Ω)
    (hΩconj : ∀ (V : (H →L[ℂ] H)ˣ) (Y : H →L[ℂ] H), Y ∈ Ω → ↑V * Y * (↑V⁻¹ : H →L[ℂ] H) ∈ Ω)
    {j : ℕ} (ih : ∀ Y : H →L[ℂ] H, LowersBy P 1 Y → (∀ i < j + 1, IsoBlock P Y i) →
      (∀ i, j + 1 ≤ i → InjBlock P Y i) → Y ∈ Ω)
    {X : H →L[ℂ] H} (hX : LowersBy P 1 X) (hiso : ∀ i < j, IsoBlock P X i)
    (hinj : ∀ i, j ≤ i → InjBlock P X i) : X ∈ Ω := by
  have hBP : P j * X * P (j + 1) * P (j + 1) = P j * X * P (j + 1) := by
    rw [mul_assoc, hP.mul_self]
  obtain ⟨U, hUU, hUP, hUA, hUQ⟩ :=
    exists_polar (hP.isStarProjection (j + 1)) hBP (hinj j le_rfl)
  set B := P j * X * P (j + 1) with hB
  set A := B.abs with hA
  have hPjU : P j * U = U := hUQ (P j) (by rw [hB, ← mul_assoc, ← mul_assoc, hP.mul_self])
  have hU' : P j * U * P (j + 1) = U := by rw [hPjU, hUP]
  have hUblock : ∀ l i, P l * U * P i = if l = j ∧ j + 1 = i then U else 0 := by
    intro l i
    have h := hP.proj_mul_block_mul_proj U l j (j + 1) i
    rwa [hU'] at h
  have hUs : ShiftsBy P 1 U := fun l i hi => by
    rw [hUblock]
    exact ite_eq_right (by omega)
  have hAP : A * P (j + 1) = A := abs_mul_eq_of_mul_eq hBP
  have hPA : P (j + 1) * A = A :=
    mul_abs_eq_of_mul_eq (hP.isStarProjection (j + 1)).isSelfAdjoint hBP
  have hmem : ∀ ε : ℝ, 0 < ε → X + ((ε : ℂ) ^ 2) • U ∈ Ω := by
    intro ε hε
    set c : ℂ := (ε : ℂ) ^ 2 with hc
    obtain ⟨G, hG⟩ := isUnit_add_smul_add (hP.isStarProjection (j + 1))
      (ContinuousLinearMap.nonneg_iff_isPositive.mpr (ContinuousLinearMap.isPositive_abs B))
      hε.ne'
    rw [← hc] at hG
    -- `G` acts as the identity on the levels `k ≠ j + 1`
    have hAk : ∀ k, k ≠ j + 1 → A * P k = 0 ∧ P k * A = 0 := fun k hk =>
      ⟨by rw [← hAP, mul_assoc, hP.mul_eq_zero (j + 1) k (Ne.symm hk), mul_zero],
        by rw [← hPA, ← mul_assoc, hP.mul_eq_zero k (j + 1) hk, zero_mul]⟩
    have hGP : ∀ k, k ≠ j + 1 → (G : H →L[ℂ] H) * P k = P k ∧ P k * (G : H →L[ℂ] H) = P k := by
      intro k hk
      rw [hG]
      refine ⟨?_, ?_⟩
      · rw [add_mul, add_mul, sub_mul, one_mul, (hAk k hk).1, smul_mul_assoc,
          hP.mul_eq_zero (j + 1) k (Ne.symm hk), smul_zero, zero_add, zero_add, sub_zero]
      · rw [mul_add, mul_add, mul_sub, mul_one, (hAk k hk).2, mul_smul_comm,
          hP.mul_eq_zero k (j + 1) hk, smul_zero, zero_add, zero_add, sub_zero]
    have hGPj : (G : H →L[ℂ] H) * P (j + 1) = A + c • P (j + 1) ∧
        P (j + 1) * (G : H →L[ℂ] H) = A + c • P (j + 1) := by
      rw [hG]
      refine ⟨?_, ?_⟩
      · rw [add_mul, add_mul, sub_mul, one_mul, hAP, smul_mul_assoc, hP.mul_self, sub_self,
          add_zero]
      · rw [mul_add, mul_add, mul_sub, mul_one, hPA, mul_smul_comm, hP.mul_self, sub_self,
          add_zero]
    have hGc : ∀ k, Commute (P k) (G : H →L[ℂ] H) := by
      intro k
      by_cases hk : k = j + 1
      · subst hk
        exact hGPj.2.trans hGPj.1.symm
      · exact (hGP k hk).2.trans (hGP k hk).1.symm
    have hGinv : ∀ k, k ≠ j + 1 → P k * (↑G⁻¹ : H →L[ℂ] H) = P k := fun k hk => by
      calc P k * (↑G⁻¹ : H →L[ℂ] H) = ↑G⁻¹ * P k := ((hGc k).units_inv_right).eq
        _ = ↑G⁻¹ * (↑G * P k) := by rw [(hGP k hk).1]
        _ = P k := by rw [← mul_assoc, Units.inv_mul, one_mul]
    set Xε := X + c • U with hXε
    have hXεblock : ∀ l i, P l * Xε * P i =
        P l * X * P i + c • (if l = j ∧ j + 1 = i then U else 0) := by
      intro l i
      rw [hXε, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, hUblock]
    have hblock := block_units_conj G hGc Xε
    have hsame : ∀ l i, l ≠ j + 1 → i ≠ j + 1 →
        P l * (↑G * Xε * ↑G⁻¹) * P i = P l * Xε * P i := by
      intro l i hl hi
      rw [hblock]
      calc (G : H →L[ℂ] H) * (P l * Xε * P i) * ↑G⁻¹
          = (↑G * P l) * Xε * (P i * ↑G⁻¹) := by simp only [mul_assoc]
        _ = P l * Xε * P i := by rw [(hGP l hl).1, hGinv i hi]
    have hunch : ∀ i, i ≠ j → i ≠ j + 1 →
        P i * (↑G * Xε * ↑G⁻¹) * P (i + 1) = P i * X * P (i + 1) := by
      intro i hi hi'
      rw [hsame i (i + 1) hi' (by omega), hXεblock, ite_eq_right (by omega), smul_zero, add_zero]
    -- the conjugated operator satisfies the hypotheses for `j + 1`
    have hY : ↑G * Xε * ↑G⁻¹ ∈ Ω := by
      apply ih
      · intro l i hli
        rw [hblock, hXεblock, ite_eq_right (by omega), smul_zero, add_zero, hX l i hli, mul_zero,
          zero_mul]
      · intro i hi
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
        · unfold IsoBlock
          rw [hunch i (by omega) (by omega)]
          exact hiso i hi
        · have h1 : P i * X * P (i + 1) + c • U = U * (↑G * P (i + 1)) := by
            rw [hGPj.1, mul_add, mul_smul_comm, hUA, hUP]
          have h2 : (G : H →L[ℂ] H) * U = U := by
            rw [← hPjU, ← mul_assoc, (hGP i (by omega)).1]
          have hblk : P i * (↑G * Xε * ↑G⁻¹) * P (i + 1) = U := by
            rw [hblock, hXεblock, ite_eq_left ⟨rfl, rfl⟩, h1, ← (hGc (i + 1)).eq]
            calc (G : H →L[ℂ] H) * (U * (P (i + 1) * ↑G)) * ↑G⁻¹
                = (↑G * U) * P (i + 1) * (↑G * ↑G⁻¹) := by simp only [mul_assoc]
              _ = U := by rw [h2, Units.mul_inv, mul_one, hUP]
          unfold IsoBlock
          rw [hblk, hUU]
      · intro i hi
        rcases Nat.lt_or_ge (j + 1) i with hi' | hi'
        · intro x hx
          rw [hunch i (by omega) (by omega)] at hx
          exact hinj i (by omega) x hx
        · obtain rfl : i = j + 1 := le_antisymm hi' hi
          intro x hx
          have hblk : P (j + 1) * (↑G * Xε * ↑G⁻¹) * P (j + 1 + 1) =
              ↑G * (P (j + 1) * X * P (j + 1 + 1)) := by
            rw [hblock, hXεblock, ite_eq_right (by omega), smul_zero, add_zero, mul_assoc,
              mul_assoc, hGinv (j + 1 + 1) (by omega), ← mul_assoc, ← mul_assoc]
          rw [hblk, mul_apply_eq_comp] at hx
          have hx' : (P (j + 1) * X * P (j + 1 + 1)) x = 0 := by
            have := congrArg (↑G⁻¹ : H →L[ℂ] H) hx
            rwa [← mul_apply_eq_comp, Units.inv_mul, one_apply_eq_self, map_zero] at this
          exact hinj (j + 1) (by omega) x hx'
    have h := hΩconj G⁻¹ _ hY
    have hsimp : (↑G⁻¹ : H →L[ℂ] H) * (↑G * Xε * ↑G⁻¹) * ↑(G⁻¹)⁻¹ = Xε := by
      rw [inv_inv]
      simp only [mul_assoc, Units.inv_mul, mul_one, Units.inv_mul_cancel_left]
    rwa [hsimp] at h
  have hlim : Filter.Tendsto (fun ε : ℝ => X + ((ε : ℂ) ^ 2) • U) (nhdsWithin 0 (Set.Ioi 0))
      (nhds X) := by
    have hcont : Continuous fun ε : ℝ => X + ((ε : ℂ) ^ 2) • U := by fun_prop
    have h0 := hcont.tendsto 0
    simp only [Complex.ofReal_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      zero_smul, add_zero] at h0
    exact tendsto_nhdsWithin_of_tendsto_nhds h0
  exact hΩ.mem_of_tendsto hlim (eventually_nhdsWithin_of_forall hmem)

/-- A strictly block upper triangular operator with injective superdiagonal blocks is a limit of
operators similar to Jordan models. -/
theorem mem_closure_jordanModels_of_injBlock [TopologicalSpace.SeparableSpace H]
    {X : H →L[ℂ] H} (hX : LowersBy P 1 X) (hinj : ∀ i, InjBlock P X i) :
    X ∈ closure (⋃ (J : H →L[ℂ] H) (_ : IsJordanModel m J), similarityOrbit J) := by
  have key : ∀ n j : ℕ, j + n = m → ∀ Y : H →L[ℂ] H, LowersBy P 1 Y →
      (∀ i < j, IsoBlock P Y i) → (∀ i, j ≤ i → InjBlock P Y i) →
      Y ∈ closure (⋃ (J : H →L[ℂ] H) (_ : IsJordanModel m J), similarityOrbit J) := by
    intro n
    induction n with
    | zero =>
      intro j hj Y hY hiso _
      have hiso' : ∀ i, IsoBlock P Y i := by
        intro i
        by_cases hi : i < m
        · exact hiso i (by omega)
        · unfold IsoBlock
          rw [hP.eq_zero i (by omega), hP.eq_zero (i + 1) (by omega)]
          simp
      refine subset_closure (Set.mem_iUnion₂.mpr ⟨superdiag m P Y, ?_,
        hP.mem_similarityOrbit_superdiag hY hiso'⟩)
      exact hP.isJordanModel_of_shiftsBy (hP.shiftsBy_superdiag Y)
        (hP.star_superdiag_mul_superdiag hiso')
    | succ n ih =>
      intro j hj Y hY hiso hinj'
      exact hP.mem_of_step isClosed_closure
        (fun V Y' hY' => units_conj_mem_closure_jordanModels V hY')
        (fun Y' hY' hiso' hinj'' => ih (j + 1) (by omega) Y' hY' hiso' hinj'') hY hiso hinj'
  exact key m 0 (by simp) X hX (fun i hi => absurd hi (Nat.not_lt_zero i)) fun i _ => hinj i

end IsLevelFamily

end Normalisation

section KernelFlag

variable {N : H →L[ℂ] H}

/-- The orthogonal projection onto `ker N^j`. -/
def kerProj (N : H →L[ℂ] H) (j : ℕ) : H →L[ℂ] H := (N ^ j).ker.starProjection

/-- The levels of the kernel flag: the projections onto `ker N^{j+1} ⊖ ker N^j`. -/
def kernelFlag (N : H →L[ℂ] H) (j : ℕ) : H →L[ℂ] H := kerProj N (j + 1) - kerProj N j

omit [CompleteSpace H] in
theorem ker_pow_mono {a b : ℕ} (h : a ≤ b) : (N ^ a).ker ≤ (N ^ b).ker := by
  intro x hx
  have hx' : (N ^ a) x = 0 := hx
  show (N ^ b) x = 0
  rw [show b = (b - a) + a by omega, pow_add, mul_apply_eq_comp, hx', map_zero]

theorem kerProj_apply_mem (j : ℕ) (x : H) : kerProj N j x ∈ (N ^ j).ker :=
  Submodule.starProjection_apply_mem _ x

theorem pow_kerProj_apply (j : ℕ) (x : H) : (N ^ j) (kerProj N j x) = 0 :=
  kerProj_apply_mem j x

theorem kerProj_apply_eq_self {j : ℕ} {x : H} (hx : x ∈ (N ^ j).ker) : kerProj N j x = x :=
  Submodule.starProjection_eq_self_iff.mpr hx

theorem isStarProjection_kerProj (j : ℕ) : IsStarProjection (kerProj N j) :=
  isStarProjection_starProjection

theorem kerProj_mul_kerProj_of_le {a b : ℕ} (h : a ≤ b) : kerProj N a * kerProj N b = kerProj N a :=
  Submodule.starProjection_comp_starProjection_of_le (ker_pow_mono h)

theorem kerProj_mul_kerProj_of_le' {a b : ℕ} (h : a ≤ b) :
    kerProj N b * kerProj N a = kerProj N a := by
  ext x
  rw [mul_apply_eq_comp]
  exact kerProj_apply_eq_self (ker_pow_mono h (kerProj_apply_mem a x))

theorem kerProj_zero : kerProj N 0 = 0 := by
  ext x
  have h := pow_kerProj_apply (N := N) 0 x
  rwa [pow_zero, one_apply_eq_self] at h

theorem kerProj_of_le {m j : ℕ} (hN : N ^ m = 0) (hj : m ≤ j) : kerProj N j = 1 := by
  ext x
  rw [one_apply_eq_self]
  apply kerProj_apply_eq_self
  show (N ^ j) x = 0
  rw [show j = (j - m) + m by omega, pow_add, hN, mul_zero, zero_apply]

/-- The kernel flag of a nilpotent operator is a level family. -/
theorem isLevelFamily_kernelFlag {m : ℕ} (hN : N ^ m = 0) : IsLevelFamily m (kernelFlag N) where
  isStarProjection j := by
    refine ⟨?_, (isStarProjection_kerProj (j + 1)).isSelfAdjoint.sub
      (isStarProjection_kerProj j).isSelfAdjoint⟩
    show (kerProj N (j + 1) - kerProj N j) * (kerProj N (j + 1) - kerProj N j) =
      kerProj N (j + 1) - kerProj N j
    rw [sub_mul, mul_sub, mul_sub, (isStarProjection_kerProj (j + 1)).isIdempotentElem.eq,
      (isStarProjection_kerProj j).isIdempotentElem.eq,
      kerProj_mul_kerProj_of_le (show j ≤ j + 1 by omega),
      kerProj_mul_kerProj_of_le' (show j ≤ j + 1 by omega)]
    abel
  mul_eq_zero i j hij := by
    simp only [kernelFlag, sub_mul, mul_sub]
    rcases lt_or_gt_of_ne hij with h | h
    · rw [kerProj_mul_kerProj_of_le (show i + 1 ≤ j + 1 by omega),
        kerProj_mul_kerProj_of_le (show i + 1 ≤ j by omega),
        kerProj_mul_kerProj_of_le (show i ≤ j + 1 by omega),
        kerProj_mul_kerProj_of_le (show i ≤ j by omega)]
      abel
    · rw [kerProj_mul_kerProj_of_le' (show j + 1 ≤ i + 1 by omega),
        kerProj_mul_kerProj_of_le' (show j ≤ i + 1 by omega),
        kerProj_mul_kerProj_of_le' (show j + 1 ≤ i by omega),
        kerProj_mul_kerProj_of_le' (show j ≤ i by omega)]
      abel
  eq_zero j hj := by
    rw [kernelFlag, kerProj_of_le hN (by omega), kerProj_of_le hN hj, sub_self]
  sum_eq_one := by
    rw [show (∑ j ∈ Finset.range m, kernelFlag N j) =
      ∑ j ∈ Finset.range m, (kerProj N (j + 1) - kerProj N j) from rfl,
      Finset.sum_range_sub, kerProj_of_le hN le_rfl, kerProj_zero, sub_zero]

theorem pow_apply_kernelFlag (i : ℕ) (x : H) : N (kernelFlag N i x) ∈ (N ^ i).ker := by
  have h1 := pow_kerProj_apply (N := N) (i + 1) x
  have h2 : kerProj N i x ∈ (N ^ (i + 1)).ker :=
    ker_pow_mono (show i ≤ i + 1 by omega) (kerProj_apply_mem i x)
  have h2' : (N ^ (i + 1)) (kerProj N i x) = 0 := h2
  show (N ^ i) (N (kernelFlag N i x)) = 0
  rw [← mul_apply_eq_comp, ← pow_succ, kernelFlag, sub_apply, map_sub, h1, h2', sub_zero]

/-- A nilpotent operator lowers the levels of its kernel flag. -/
theorem lowersBy_kernelFlag : LowersBy (kernelFlag N) 1 N := by
  intro l i hi
  ext x
  rw [mul_apply_eq_comp, mul_apply_eq_comp, zero_apply]
  have hy := pow_apply_kernelFlag (N := N) i x
  rw [kernelFlag, sub_apply, kerProj_apply_eq_self (ker_pow_mono (show i ≤ l + 1 by omega) hy),
    kerProj_apply_eq_self (ker_pow_mono (show i ≤ l by omega) hy), sub_self]

/-- The superdiagonal blocks `K_{j+1} → K_j` of a nilpotent operator in its kernel flag are
injective. -/
theorem injBlock_kernelFlag (j : ℕ) : InjBlock (kernelFlag N) N j := by
  intro x hx
  rw [mul_apply_eq_comp, mul_apply_eq_comp] at hx
  set z := kernelFlag N (j + 1) x with hz
  have hNz : N z ∈ (N ^ (j + 1)).ker := pow_apply_kernelFlag (j + 1) x
  have h2 : N z = kerProj N j (N z) := by
    rw [kernelFlag, sub_apply, kerProj_apply_eq_self hNz, sub_eq_zero] at hx
    exact hx
  have hz1 : z ∈ (N ^ (j + 1)).ker := by
    show (N ^ (j + 1)) z = 0
    rw [pow_succ, mul_apply_eq_comp, h2]
    exact pow_kerProj_apply j (N z)
  have hz2 : kerProj N (j + 1) z = 0 := by
    rw [hz, kernelFlag, sub_apply, map_sub,
      ← mul_apply_eq_comp (kerProj N (j + 1)) (kerProj N (j + 1 + 1)),
      ← mul_apply_eq_comp (kerProj N (j + 1)) (kerProj N (j + 1)),
      kerProj_mul_kerProj_of_le (show j + 1 ≤ j + 1 + 1 by omega),
      (isStarProjection_kerProj (j + 1)).isIdempotentElem.eq, sub_self]
  rw [← kerProj_apply_eq_self hz1]
  exact hz2

/-- **B3.** A nilpotent operator `N` with `N ^ m = 0` on a separable Hilbert space is a norm limit
of operators similar to Jordan models with `m` levels (blocks of size at most `m`). -/
theorem mem_closure_jordanModels_of_pow_eq_zero [TopologicalSpace.SeparableSpace H] {m : ℕ}
    {N : H →L[ℂ] H} (hN : N ^ m = 0) :
    N ∈ closure (⋃ (J : H →L[ℂ] H) (_ : IsJordanModel m J), similarityOrbit J) :=
  (isLevelFamily_kernelFlag hN).mem_closure_jordanModels_of_injBlock lowersBy_kernelFlag
    injBlock_kernelFlag

end KernelFlag

end TransitiveOperators
