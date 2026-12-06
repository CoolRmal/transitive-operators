module

public import Mathlib

/-!
# Orthogonal blocks of a chain of subspaces

Bookkeeping for constructions with infinitely many mutually orthogonal finite-dimensional blocks
in a complex Hilbert space `H`, such as the two-block model of `Approx/TwoBlockModel.lean`.

A monotone chain `S 0 ≤ S 1 ≤ ⋯` of subspaces with orthogonal projections splits into the
*blocks* `chainBlock S n = S (n + 1) ⊖ S n`. The blocks are mutually orthogonal, the projection
onto a block is the difference of two consecutive projections of the chain, and if `S 0 = ⊥` the
blocks span the union of the chain, so that they have dense span when the union is dense.

For a family of subspaces `B i` with closed span `M = closure (⨆ i, B i)`:

* a vector orthogonal to every `B i` is orthogonal to `M`, and two vectors with the same inner
  products against every `B i` are equal if `M = H`;
* the orthogonal projection onto `M` is determined by inner products against the `B i`;
* an operator mapping every `B i` into a closed subspace maps `M` into it.

For a summable series of operators `∑ₙ Aₙ`, the evaluation at a vector killed by all terms but
`A_m` is `A_m x`, and a summable series of compact operators is compact.

Finally some facts about almost invariant subspaces: the *error* of a closed subspace `K` for an
operator `T` is `‖(1 - P_K) T P_K‖`; it is controlled by vector estimates on `K`, it bounds
`‖(1 - P_L) T P_K‖` for `K ≤ L ⊆ ...` in the form `‖(1 - P_L) T P_K‖ ≤ ‖(1 - P_L) T P_L‖`, and the
error of `K` for `T†` bounds `‖P_K T P_L‖` for every `L ⊥ K`.

## Main definitions and results

* `chainBlock S n = S (n + 1) ⊓ (S n)ᗮ`.
* `isOrtho_chainBlock`, `starProjection_chainBlock`, `starProjection_sub_starProjection_eq_sum`,
  `iSup_chainBlock_eq`, `topologicalClosure_iSup_chainBlock_eq_top`.
* `mem_orthogonal_topologicalClosure_iSup`, `eq_of_forall_inner_eq`,
  `starProjection_topologicalClosure_iSup_eq`, `mapsTo_topologicalClosure_iSup`.
* `tsum_apply_eq_of_forall_ne`, `isCompactOperator_tsum`.
* `norm_one_sub_mul_mul_starProjection_le_of_le`,
  `norm_starProjection_mul_mul_starProjection_le_of_isOrtho`.
-/

@[expose] public section

noncomputable section

open Filter Topology
open scoped InnerProductSpace

namespace TransitiveOperators

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

section Projections

variable {K L : Submodule ℂ H} [K.HasOrthogonalProjection] [L.HasOrthogonalProjection]

/-- The orthogonal projection onto a smaller subspace factors through the projection onto a larger
one: `P_L (P_K x) = P_K x` for `K ≤ L`. -/
theorem starProjection_starProjection_of_le (h : K ≤ L) (x : H) :
    L.starProjection (K.starProjection x) = K.starProjection x :=
  L.starProjection_eq_self_iff.mpr (h (K.starProjection_apply_mem x))

/-- Projecting onto a larger subspace leaves a smaller remainder: `‖x - P_L x‖ ≤ ‖x - P_K x‖` for
`K ≤ L`. -/
theorem norm_sub_starProjection_le_of_le (h : K ≤ L) (x : H) :
    ‖x - L.starProjection x‖ ≤ ‖x - K.starProjection x‖ := by
  have h2 : x - L.starProjection x = Lᗮ.starProjection (x - K.starProjection x) := by
    rw [Submodule.starProjection_orthogonal_val, map_sub, starProjection_starProjection_of_le h]
    abel
  rw [h2]
  exact Lᗮ.norm_starProjection_apply_le _

/-- Projecting onto a smaller subspace gives a shorter vector: `‖P_K x‖ ≤ ‖P_L x‖` for
`K ≤ L`. -/
theorem norm_starProjection_apply_le_of_le (h : K ≤ L) (x : H) :
    ‖K.starProjection x‖ ≤ ‖L.starProjection x‖ := by
  have h1 : K.starProjection (L.starProjection x) = K.starProjection x := by
    have := congrArg (fun A : H →L[ℂ] H => A x)
      (Submodule.starProjection_comp_starProjection_of_le h)
    simpa using this
  rw [← h1]
  exact K.norm_starProjection_apply_le _

/-- A bound on the error `‖(1 - P_K) T P_K‖` of `K` for `T` gives the vector estimate
`‖T v - P_K (T v)‖ ≤ ε ‖v‖` on `K`. -/
theorem norm_sub_starProjection_apply_le_of_norm_le {T : H →L[ℂ] H} {ε : ℝ}
    (h : ‖(1 - K.starProjection) * T * K.starProjection‖ ≤ ε) {v : H} (hv : v ∈ K) :
    ‖T v - K.starProjection (T v)‖ ≤ ε * ‖v‖ := by
  have hv' : ((1 - K.starProjection) * T * K.starProjection) v = T v - K.starProjection (T v) := by
    simp [K.starProjection_eq_self_iff.mpr hv]
  rw [← hv']
  exact (((1 - K.starProjection) * T * K.starProjection).le_opNorm v).trans
    (mul_le_mul_of_nonneg_right h (norm_nonneg v))

/-- The vector estimate `‖T v - P_K (T v)‖ ≤ ε ‖v‖` on `K` bounds the error
`‖(1 - P_K) T P_K‖` of `K` for `T`. -/
theorem norm_one_sub_mul_mul_starProjection_le_of_forall {T : H →L[ℂ] H} {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ v ∈ K, ‖T v - K.starProjection (T v)‖ ≤ ε * ‖v‖) :
    ‖(1 - K.starProjection) * T * K.starProjection‖ ≤ ε := by
  refine ContinuousLinearMap.opNorm_le_bound _ hε fun x => ?_
  have hx : ((1 - K.starProjection) * T * K.starProjection) x =
      T (K.starProjection x) - K.starProjection (T (K.starProjection x)) := by
    simp
  rw [hx]
  exact (h _ (K.starProjection_apply_mem x)).trans
    (mul_le_mul_of_nonneg_left (K.norm_starProjection_apply_le x) hε)

/-- For `K ≤ L`, `‖(1 - P_L) T P_K‖ ≤ ‖(1 - P_L) T P_L‖`: the error of the larger subspace `L`
controls the part of `T K` outside `L`. -/
theorem norm_one_sub_mul_mul_starProjection_le_of_le (h : K ≤ L) (T : H →L[ℂ] H) :
    ‖(1 - L.starProjection) * T * K.starProjection‖ ≤
      ‖(1 - L.starProjection) * T * L.starProjection‖ := by
  have hLK : L.starProjection * K.starProjection = K.starProjection :=
    ContinuousLinearMap.ext fun x => starProjection_starProjection_of_le h x
  calc ‖(1 - L.starProjection) * T * K.starProjection‖
      = ‖(1 - L.starProjection) * T * L.starProjection * K.starProjection‖ := by
        rw [mul_assoc _ L.starProjection, hLK]
    _ ≤ ‖(1 - L.starProjection) * T * L.starProjection‖ * ‖K.starProjection‖ := norm_mul_le _ _
    _ ≤ ‖(1 - L.starProjection) * T * L.starProjection‖ * 1 := by
        gcongr
        exact K.starProjection_norm_le
    _ = _ := mul_one _

variable [CompleteSpace H]

/-- If `L ⊥ K`, then `‖P_K T P_L‖ ≤ ‖(1 - P_K) T† P_K‖`: the error of `K` for the adjoint `T†`
controls the part of `T L` inside `K`. Indeed `P_K T P_L = P_K T (1 - P_K) P_L` and
`P_K T (1 - P_K) = ((1 - P_K) T† P_K)†`. -/
theorem norm_starProjection_mul_mul_starProjection_le_of_isOrtho (h : K ⟂ L) (T : H →L[ℂ] H) :
    ‖K.starProjection * T * L.starProjection‖ ≤
      ‖(1 - K.starProjection) * ContinuousLinearMap.adjoint T * K.starProjection‖ := by
  have hKL : (1 - K.starProjection) * L.starProjection = L.starProjection := by
    refine ContinuousLinearMap.ext fun x => ?_
    have hx : K.starProjection (L.starProjection x) = 0 :=
      K.starProjection_apply_eq_zero_iff.mpr (h.symm (L.starProjection_apply_mem x))
    simp [hx]
  have hP : star K.starProjection = K.starProjection := (isSelfAdjoint_starProjection K).star_eq
  have hstar : star ((1 - K.starProjection) * ContinuousLinearMap.adjoint T * K.starProjection) =
      K.starProjection * T * (1 - K.starProjection) := by
    rw [star_mul, star_mul, star_sub, star_one, hP, ← ContinuousLinearMap.star_eq_adjoint,
      star_star, mul_assoc]
  calc ‖K.starProjection * T * L.starProjection‖
      = ‖K.starProjection * T * (1 - K.starProjection) * L.starProjection‖ := by
        rw [mul_assoc (K.starProjection * T), hKL]
    _ ≤ ‖K.starProjection * T * (1 - K.starProjection)‖ * ‖L.starProjection‖ := norm_mul_le _ _
    _ ≤ ‖K.starProjection * T * (1 - K.starProjection)‖ * 1 := by
        gcongr
        exact L.starProjection_norm_le
    _ = _ := by rw [mul_one, ← hstar, norm_star]

end Projections

section Chain

variable (S : ℕ → Submodule ℂ H)

/-- The `n`-th block `S (n + 1) ⊖ S n` of a chain `S` of subspaces. -/
def chainBlock (n : ℕ) : Submodule ℂ H :=
  S (n + 1) ⊓ (S n)ᗮ

variable {S}

theorem mem_chainBlock {n : ℕ} {x : H} : x ∈ chainBlock S n ↔ x ∈ S (n + 1) ∧ x ∈ (S n)ᗮ :=
  Iff.rfl

theorem chainBlock_le_succ (n : ℕ) : chainBlock S n ≤ S (n + 1) :=
  inf_le_left

theorem chainBlock_le_orthogonal (n : ℕ) : chainBlock S n ≤ (S n)ᗮ :=
  inf_le_right

/-- A block lies in every later member of the chain. -/
theorem chainBlock_le_of_lt (hS : Monotone S) {n m : ℕ} (h : n < m) : chainBlock S n ≤ S m :=
  (chainBlock_le_succ n).trans (hS h)

/-- A block is orthogonal to every earlier member of the chain. -/
theorem chainBlock_le_orthogonal_of_le (hS : Monotone S) {n m : ℕ} (h : m ≤ n) :
    chainBlock S n ≤ (S m)ᗮ :=
  (chainBlock_le_orthogonal n).trans (Submodule.orthogonal_le (hS h))

theorem isOrtho_chainBlock_of_lt (hS : Monotone S) {n m : ℕ} (h : n < m) :
    chainBlock S n ⟂ chainBlock S m :=
  (Submodule.isOrtho_orthogonal_right (S m)).mono (chainBlock_le_of_lt hS h)
    (chainBlock_le_orthogonal m)

/-- The blocks of a monotone chain are mutually orthogonal. -/
theorem isOrtho_chainBlock (hS : Monotone S) {n m : ℕ} (h : n ≠ m) :
    chainBlock S n ⟂ chainBlock S m := by
  rcases lt_or_gt_of_ne h with h | h
  · exact isOrtho_chainBlock_of_lt hS h
  · exact (isOrtho_chainBlock_of_lt hS h).symm

/-- The projection onto a block kills the vectors of the other blocks. -/
theorem starProjection_chainBlock_apply_eq_zero (hS : Monotone S) {n m : ℕ}
    [(chainBlock S n).HasOrthogonalProjection] (h : n ≠ m) {x : H} (hx : x ∈ chainBlock S m) :
    (chainBlock S n).starProjection x = 0 :=
  ((chainBlock S n).starProjection_apply_eq_zero_iff).mpr ((isOrtho_chainBlock hS h).symm hx)

instance [∀ n, FiniteDimensional ℂ (S n)] (n : ℕ) : FiniteDimensional ℂ (chainBlock S n) :=
  Submodule.finiteDimensional_of_le (chainBlock_le_succ n)

/-- The projection onto a block is the difference of two consecutive projections of the
chain. -/
theorem starProjection_chainBlock_apply {n : ℕ} [(S n).HasOrthogonalProjection]
    [(S (n + 1)).HasOrthogonalProjection] [(chainBlock S n).HasOrthogonalProjection]
    (hS : S n ≤ S (n + 1)) (x : H) :
    (chainBlock S n).starProjection x =
      (S (n + 1)).starProjection x - (S n).starProjection x := by
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
  · rw [mem_chainBlock]
    refine ⟨(S (n + 1)).sub_mem ((S (n + 1)).starProjection_apply_mem x)
      (hS ((S n).starProjection_apply_mem x)), ?_⟩
    rw [Submodule.mem_orthogonal']
    intro y hy
    rw [inner_sub_left, Submodule.inner_starProjection_left_eq_right,
      Submodule.inner_starProjection_left_eq_right,
      (S (n + 1)).starProjection_eq_self_iff.mpr (hS hy), (S n).starProjection_eq_self_iff.mpr hy,
      sub_self]
  · intro w hw
    rw [mem_chainBlock] at hw
    have h1 : ⟪x - (S (n + 1)).starProjection x, w⟫_ℂ = 0 :=
      Submodule.starProjection_inner_eq_zero _ _ hw.1
    have h2 : ⟪(S n).starProjection x, w⟫_ℂ = 0 :=
      Submodule.inner_right_of_mem_orthogonal ((S n).starProjection_apply_mem x) hw.2
    rw [show x - ((S (n + 1)).starProjection x - (S n).starProjection x) =
        (x - (S (n + 1)).starProjection x) + (S n).starProjection x by abel,
      inner_add_left, h1, h2, add_zero]

/-- The projection onto a block is the difference of two consecutive projections of the
chain. -/
theorem starProjection_chainBlock {n : ℕ} [(S n).HasOrthogonalProjection]
    [(S (n + 1)).HasOrthogonalProjection] [(chainBlock S n).HasOrthogonalProjection]
    (hS : S n ≤ S (n + 1)) :
    (chainBlock S n).starProjection = (S (n + 1)).starProjection - (S n).starProjection :=
  ContinuousLinearMap.ext (starProjection_chainBlock_apply hS)

/-- Telescoping: `P_{S m} - P_{S n}` is the sum of the projections onto the blocks
`n, n + 1, …, m - 1`. -/
theorem starProjection_sub_starProjection_eq_sum [∀ n, (S n).HasOrthogonalProjection]
    [∀ n, (chainBlock S n).HasOrthogonalProjection] (hS : Monotone S) {n m : ℕ} (h : n ≤ m)
    (x : H) :
    (S m).starProjection x - (S n).starProjection x =
      ∑ i ∈ Finset.Ico n m, (chainBlock S i).starProjection x := by
  induction m, h using Nat.le_induction with
  | base => simp
  | succ m hnm ih =>
    rw [Finset.sum_Ico_succ_top hnm, ← ih, starProjection_chainBlock_apply (hS (Nat.le_succ m))]
    abel

/-- If the chain starts at `⊥`, each of its members is contained in the span of the blocks. -/
theorem le_iSup_chainBlock [∀ n, (S n).HasOrthogonalProjection] (h0 : S 0 = ⊥) (hS : Monotone S)
    (n : ℕ) : S n ≤ ⨆ i, chainBlock S i := by
  induction n with
  | zero => rw [h0]; exact bot_le
  | succ n ih =>
    calc S (n + 1) = S n ⊔ (S n)ᗮ ⊓ S (n + 1) :=
          (Submodule.sup_orthogonal_inf_of_hasOrthogonalProjection (hS (Nat.le_succ n))).symm
      _ ≤ ⨆ i, chainBlock S i := by
          refine sup_le ih ?_
          rw [inf_comm]
          exact le_iSup (chainBlock S) n

/-- If the chain starts at `⊥`, its blocks span its union. -/
theorem iSup_chainBlock_eq [∀ n, (S n).HasOrthogonalProjection] (h0 : S 0 = ⊥)
    (hS : Monotone S) : ⨆ i, chainBlock S i = ⨆ n, S n :=
  le_antisymm (iSup_le fun i => (chainBlock_le_succ i).trans (le_iSup S (i + 1)))
    (iSup_le (le_iSup_chainBlock h0 hS))

/-- A subspace containing a dense sequence is dense. -/
theorem topologicalClosure_eq_top_of_denseRange {ι : Type*} {M : Submodule ℂ H} {b : ι → H}
    (hb : DenseRange b) (h : ∀ i, b i ∈ M) : M.topologicalClosure = ⊤ :=
  Submodule.dense_iff_topologicalClosure_eq_top.mp (hb.mono (Set.range_subset_iff.mpr h))

/-- If the chain starts at `⊥` and its union contains a dense sequence, then its blocks have
dense span. -/
theorem topologicalClosure_iSup_chainBlock_eq_top [∀ n, (S n).HasOrthogonalProjection]
    (h0 : S 0 = ⊥) (hS : Monotone S) {ι : Type*} {b : ι → H} (hb : DenseRange b)
    (hbS : ∀ i, ∃ n, b i ∈ S n) : (⨆ i, chainBlock S i).topologicalClosure = ⊤ := by
  rw [iSup_chainBlock_eq h0 hS]
  refine topologicalClosure_eq_top_of_denseRange hb fun i => ?_
  obtain ⟨n, hn⟩ := hbS i
  exact le_iSup S n hn

end Chain

section Family

variable {ι : Type*} {B : ι → Submodule ℂ H}

/-- The closed span of a family of subspaces lies in every closed subspace containing each member
of the family. -/
theorem topologicalClosure_iSup_le {M : Submodule ℂ H} (hM : IsClosed (M : Set H))
    (h : ∀ i, B i ≤ M) : (⨆ i, B i).topologicalClosure ≤ M :=
  Submodule.topologicalClosure_minimal _ (iSup_le h) hM

/-- An operator that maps each member of a family of subspaces into a closed subspace `M` maps
the closed span of the family into `M`. -/
theorem mapsTo_topologicalClosure_iSup (T : H →L[ℂ] H) {M : Submodule ℂ H}
    (hM : IsClosed (M : Set H)) (h : ∀ i, ∀ x ∈ B i, T x ∈ M) :
    ∀ x ∈ (⨆ i, B i).topologicalClosure, T x ∈ M := by
  intro x hx
  have hle : (⨆ i, B i).topologicalClosure ≤ M.comap (T : H →ₗ[ℂ] H) :=
    topologicalClosure_iSup_le (hM.preimage T.continuous) fun i y hy => h i y hy
  exact hle hx

/-- A vector orthogonal to each member of a family of subspaces is orthogonal to the closed span
of the family. -/
theorem mem_orthogonal_topologicalClosure_iSup {u : H} (h : ∀ i, ∀ y ∈ B i, ⟪u, y⟫_ℂ = 0) :
    u ∈ ((⨆ i, B i).topologicalClosure)ᗮ := by
  rw [Submodule.orthogonal_closure, ← Submodule.iInf_orthogonal, Submodule.mem_iInf]
  intro i
  rw [Submodule.mem_orthogonal']
  exact h i

/-- If each member of a family of subspaces is orthogonal to a subspace `V`, so is the closed span
of the family. -/
theorem le_orthogonal_topologicalClosure_iSup {V : Submodule ℂ H} (h : ∀ i, B i ⟂ V) :
    V ≤ ((⨆ i, B i).topologicalClosure)ᗮ := fun _ hv =>
  mem_orthogonal_topologicalClosure_iSup fun i _ hy => (h i).symm.inner_eq hv hy

/-- **Two vectors with the same inner products against each member of a family of subspaces with
dense span are equal.** -/
theorem eq_of_forall_inner_eq (hB : (⨆ i, B i).topologicalClosure = ⊤) {u v : H}
    (h : ∀ i, ∀ y ∈ B i, ⟪u, y⟫_ℂ = ⟪v, y⟫_ℂ) : u = v := by
  have h' := mem_orthogonal_topologicalClosure_iSup (B := B) (u := u - v) fun i y hy => by
    rw [inner_sub_left, h i y hy, sub_self]
  rw [hB, Submodule.top_orthogonal_eq_bot, Submodule.mem_bot, sub_eq_zero] at h'
  exact h'

/-- The orthogonal projection onto the closed span of a family of subspaces: if `w` lies in the
closed span and has the same inner products as `z` against each member of the family, then `w`
is the projection of `z`. -/
theorem starProjection_topologicalClosure_iSup_eq
    [((⨆ i, B i).topologicalClosure).HasOrthogonalProjection] {z w : H}
    (hw : w ∈ (⨆ i, B i).topologicalClosure) (h : ∀ i, ∀ y ∈ B i, ⟪z, y⟫_ℂ = ⟪w, y⟫_ℂ) :
    ((⨆ i, B i).topologicalClosure).starProjection z = w :=
  Submodule.eq_starProjection_of_mem_orthogonal hw
    (mem_orthogonal_topologicalClosure_iSup fun i y hy => by
      rw [inner_sub_left, h i y hy, sub_self])

end Family

section Series

/-- Evaluation of a summable series of operators at a vector killed by all terms but one. -/
theorem tsum_apply_eq_of_forall_ne {ι : Type*} {A : ι → H →L[ℂ] H} (hA : Summable A) {x : H}
    (m : ι) (h : ∀ n ≠ m, A n x = 0) : (∑' n, A n) x = A m x := by
  rw [tsum_apply hA, tsum_eq_single m h]

variable [CompleteSpace H]

/-- A summable series of compact operators converges to a compact operator. -/
theorem isCompactOperator_tsum {A : ℕ → H →L[ℂ] H} (hA : Summable A)
    (hc : ∀ n, IsCompactOperator (A n)) : IsCompactOperator (∑' n, A n : H →L[ℂ] H) :=
  isCompactOperator_of_tendsto hA.hasSum.tendsto_sum_nat
    (Eventually.of_forall fun _ =>
      Submodule.sum_mem (compactOperator (RingHom.id ℂ) H H) fun k _ => hc k)

end Series

end TransitiveOperators
