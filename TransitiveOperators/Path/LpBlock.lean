module

public import TransitiveOperators.Tower.Coord

/-!
# Matrices on finite `ℓ^p` spaces: projections, blocks, slices

`lpOp p A` is the square matrix `A` acting on `ℓ^p(ι)`, bundled as an algebra equivalence
(as a map it is `matOp p A` of `Matrix/Lemma2AOp.lean`). This file collects the norm estimates
used by the finite path lemma; all of them hold for every `1 ≤ p ≤ ∞`.

* Entrywise monotonicity of the `ℓ^p` norm, and the norm of a vector supported in the range of
  an embedding (`norm_comp_embedding`).
* Comparison over a partition `π : ι → β` (`norm_le_mul_of_blocks`): the `ℓ^p` norm is computed
  blockwise, so blockwise bounds give global bounds.
* Block-diagonal matrices (`IsBlockDiag`): they form a subalgebra, and their operator norm and
  their lower bounds are the worst ones over single blocks.
* Kronecker products on `ι × κ`: `A ⊗ₖ 1` and `single o o 1 ⊗ₖ B` act along one coordinate, with
  norm at most that of `A`, resp. `B`; block sums `fromBlocks X 0 0 Y`.
-/

@[expose] public section

noncomputable section

open Matrix WithLp Polynomial
open scoped ENNReal Kronecker

namespace TransitiveOperators

section LpOp

variable (p : ℝ≥0∞) [Fact (1 ≤ p)] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A square matrix acting on `ℓ^p(ι)`, as an algebra equivalence. -/
def lpOp : Matrix ι ι ℂ ≃ₐ[ℂ] (FinLp p ι →L[ℂ] FinLp p ι) :=
  (Matrix.toLpLinAlgEquiv p).trans (Module.End.toContinuousLinearMap (FinLp p ι))

/-- The coordinate projection of `ℓ^p(ι)` onto the coordinates in `s`. -/
def coordProj (s : Set ι) : FinLp p ι →L[ℂ] FinLp p ι := lpOp p (diagonal (s.indicator 1))

variable {p}

theorem lpOp_apply (A : Matrix ι ι ℂ) (x : FinLp p ι) : lpOp p A x = toLp p (A *ᵥ ofLp x) :=
  rfl

theorem lpOp_apply_apply (A : Matrix ι ι ℂ) (x : FinLp p ι) (i : ι) :
    lpOp p A x i = ∑ j, A i j * x j :=
  rfl

theorem coordProj_apply_apply (s : Set ι) (x : FinLp p ι) (i : ι) :
    coordProj p s x i = s.indicator (ofLp x) i := by
  rw [coordProj, lpOp_apply]
  simp only [mulVec_diagonal]
  by_cases hi : i ∈ s <;> simp [hi]

theorem coordProj_apply_eq_zero {β : Type*} (π : ι → β) (b : β) (x : FinLp p ι) (i : ι)
    (hi : π i ≠ b) : coordProj p (π ⁻¹' {b}) x i = 0 := by
  rw [coordProj_apply_apply, Set.indicator_of_notMem (by simpa using hi)]

theorem coordProj_apply_of_eq {β : Type*} (π : ι → β) (b : β) (x : FinLp p ι) (i : ι)
    (hi : π i = b) : coordProj p (π ⁻¹' {b}) x i = x i := by
  rw [coordProj_apply_apply, Set.indicator_of_mem (by simpa using hi)]

theorem lpOp_single (A : Matrix ι ι ℂ) (o : ι) :
    lpOp p A (PiLp.single p o 1) = toLp p fun i => A i o := by
  ext i
  rw [lpOp_apply_apply]
  simp

end LpOp

section Norm

variable {p : ℝ≥0∞} [Fact (1 ≤ p)] {ι : Type*} [Fintype ι]

theorem norm_rpow_eq_sum (hp : p ≠ ⊤) (x : FinLp p ι) :
    ‖x‖ ^ p.toReal = ∑ i, ‖x i‖ ^ p.toReal := by
  have hp0 : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hp
  rw [PiLp.norm_eq_sum hp0, one_div, Real.rpow_inv_rpow (by positivity) hp0.ne']

/-- Entrywise monotonicity of the `ℓ^p` norm. -/
theorem norm_le_norm_of_norm_apply_le {x y : FinLp p ι} (h : ∀ i, ‖x i‖ ≤ ‖y i‖) :
    ‖x‖ ≤ ‖y‖ := by
  rcases p.dichotomy with rfl | hp
  · rw [PiLp.norm_eq_ciSup, PiLp.norm_eq_ciSup]
    exact Real.iSup_le (fun i => (h i).trans
      (le_ciSup (f := fun i => ‖y i‖) (Finite.bddAbove_range _) i))
      (Real.iSup_nonneg fun _ => norm_nonneg _)
  · have hp0 : 0 < p.toReal := zero_lt_one.trans_le hp
    rw [PiLp.norm_eq_sum hp0, PiLp.norm_eq_sum hp0]
    gcongr with i
    exact h i

theorem norm_le_of_forall_le_of_top (hp : p = ⊤) {x : FinLp p ι} {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ i, ‖x i‖ ≤ M) : ‖x‖ ≤ M := by
  subst hp
  rw [PiLp.norm_eq_ciSup]
  exact Real.iSup_le h hM

/-- A vector supported in the range of an embedding has the norm of its pullback. -/
theorem norm_comp_embedding {α : Type*} [Fintype α] (f : α ↪ ι) (z : FinLp p ι)
    (hz : ∀ i, i ∉ Set.range f → z i = 0) : ‖(toLp p fun a => z (f a) : FinLp p α)‖ = ‖z‖ := by
  have : LinearIsometry.piLpExtendByZero p ℂ ℂ f (toLp p fun a => z (f a)) = z := by
    ext i
    by_cases hi : i ∈ Set.range f
    · obtain ⟨a, rfl⟩ := hi
      simp [f.injective.extend_apply]
    · rw [LinearIsometry.piLpExtendByZero_apply_eq_zero hi, hz i hi]
  conv_rhs => rw [← this]
  rw [LinearIsometry.norm_map]

/-- Restricting a vector to the coordinates in the range of an embedding does not increase its
norm. -/
theorem norm_comp_embedding_le {α : Type*} [Fintype α] (f : α ↪ ι) (x : FinLp p ι) :
    ‖(toLp p fun a => x (f a) : FinLp p α)‖ ≤ ‖x‖ := by
  rw [← LinearIsometry.norm_map (LinearIsometry.piLpExtendByZero p ℂ ℂ f)]
  refine norm_le_norm_of_norm_apply_le fun i => ?_
  by_cases hi : i ∈ Set.range f
  · obtain ⟨a, rfl⟩ := hi
    simp [f.injective.extend_apply]
  · rw [LinearIsometry.piLpExtendByZero_apply_eq_zero hi]
    simp

/-- A vector with entries of modulus at most `m` has norm at most `m |ι|^{1/p}`. -/
theorem norm_le_mul_card_rpow {x : FinLp p ι} {m : ℝ} (hm : 0 ≤ m) (h : ∀ i, ‖x i‖ ≤ m) :
    ‖x‖ ≤ m * (Fintype.card ι : ℝ) ^ p.toReal⁻¹ := by
  rcases p.dichotomy with rfl | hp
  · simp only [ENNReal.toReal_top, _root_.inv_zero, Real.rpow_zero, mul_one]
    exact norm_le_of_forall_le_of_top rfl hm h
  · have hp0 : 0 < p.toReal := zero_lt_one.trans_le hp
    rw [PiLp.norm_eq_sum hp0, one_div]
    calc (∑ i, ‖x i‖ ^ p.toReal) ^ p.toReal⁻¹ ≤ (∑ _i : ι, m ^ p.toReal) ^ p.toReal⁻¹ := by
          gcongr with i
          exact h i
      _ = m * (Fintype.card ι : ℝ) ^ p.toReal⁻¹ := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
            Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hm,
            mul_inv_cancel₀ hp0.ne', Real.rpow_one, mul_comm]

/-- Hölder's inequality against the constant vector: `Σ |x_i| ≤ |ι|^{1 - 1/p} ‖x‖`. -/
theorem sum_norm_le_card_rpow_mul (x : FinLp p ι) :
    ∑ i, ‖x i‖ ≤ (Fintype.card ι : ℝ) ^ (1 - p.toReal⁻¹) * ‖x‖ := by
  rcases p.dichotomy with rfl | hp
  · simp only [ENNReal.toReal_top, _root_.inv_zero, sub_zero, Real.rpow_one]
    calc ∑ i, ‖x i‖ ≤ ∑ _i : ι, ‖x‖ := Finset.sum_le_sum fun i _ => PiLp.norm_apply_le x i
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  · have hp0 : 0 < p.toReal := zero_lt_one.trans_le hp
    have h := Real.rpow_sum_le_const_mul_sum_rpow Finset.univ (fun i => ‖x i‖) hp
    simp only [abs_norm, Finset.card_univ] at h
    have h' := Real.rpow_le_rpow (by positivity) h (inv_nonneg.2 hp0.le)
    rw [Real.rpow_rpow_inv (by positivity) hp0.ne', Real.mul_rpow (by positivity)
      (by positivity), ← Real.rpow_mul (by positivity)] at h'
    rw [PiLp.norm_eq_sum hp0, one_div]
    convert h' using 3
    rw [sub_mul, mul_inv_cancel₀ hp0.ne', one_mul]

/-- A functional with coefficients of modulus at most `m` has norm at most
`m |ι|^{1 - 1/p}`. -/
theorem norm_dotProduct_le {r : ι → ℂ} {m : ℝ} (hm : 0 ≤ m) (hr : ∀ i, ‖r i‖ ≤ m)
    (x : FinLp p ι) :
    ‖r ⬝ᵥ ofLp x‖ ≤ m * (Fintype.card ι : ℝ) ^ (1 - p.toReal⁻¹) * ‖x‖ := by
  calc ‖r ⬝ᵥ ofLp x‖ = ‖∑ i, r i * x i‖ := rfl
    _ ≤ ∑ i, ‖r i * x i‖ := norm_sum_le _ _
    _ = ∑ i, ‖r i‖ * ‖x i‖ := by simp_rw [norm_mul]
    _ ≤ ∑ i, m * ‖x i‖ := by gcongr with i; exact hr i
    _ = m * ∑ i, ‖x i‖ := by rw [Finset.mul_sum]
    _ ≤ m * ((Fintype.card ι : ℝ) ^ (1 - p.toReal⁻¹) * ‖x‖) := by
        gcongr
        exact sum_norm_le_card_rpow_mul x
    _ = _ := by ring

variable [DecidableEq ι]

theorem norm_coordProj_le (s : Set ι) (x : FinLp p ι) : ‖coordProj p s x‖ ≤ ‖x‖ := by
  refine norm_le_norm_of_norm_apply_le fun i => ?_
  rw [coordProj_apply_apply]
  by_cases hi : i ∈ s <;> simp [hi]

/-- **Comparison over a partition.** If on every block `π⁻¹{b}` the part of `y` is at most `M`
times the part of `x`, then `‖y‖ ≤ M ‖x‖`: the `p`-th power of the norm is the sum of the `p`-th
powers of the blockwise norms (the maximum for `p = ∞`). -/
theorem norm_le_mul_of_blocks {β : Type*} (π : ι → β) {x y : FinLp p ι} {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ b, ‖coordProj p (π ⁻¹' {b}) y‖ ≤ M * ‖coordProj p (π ⁻¹' {b}) x‖) :
    ‖y‖ ≤ M * ‖x‖ := by
  classical
  rcases p.dichotomy with rfl | hp
  · refine norm_le_of_forall_le_of_top rfl (by positivity) fun i => ?_
    calc ‖y i‖ = ‖coordProj ⊤ (π ⁻¹' {π i}) y i‖ := by rw [coordProj_apply_of_eq π _ y i rfl]
      _ ≤ ‖coordProj ⊤ (π ⁻¹' {π i}) y‖ := PiLp.norm_apply_le _ _
      _ ≤ M * ‖coordProj ⊤ (π ⁻¹' {π i}) x‖ := h _
      _ ≤ M * ‖x‖ := by gcongr; exact norm_coordProj_le _ _
  · have hp0 : 0 < p.toReal := zero_lt_one.trans_le hp
    have hpt : p ≠ ⊤ := (ENNReal.toReal_pos_iff_ne_top p).mp hp0
    have key : ∀ z : FinLp p ι, ‖z‖ ^ p.toReal =
        ∑ b ∈ Finset.univ.image π, ‖coordProj p (π ⁻¹' {b}) z‖ ^ p.toReal := by
      intro z
      simp_rw [norm_rpow_eq_sum hpt]
      rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ.image π)
        (g := π) (fun i _ => Finset.mem_image_of_mem π (Finset.mem_univ i))]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : π i = b
      · rw [ite_eq_left hi, coordProj_apply_of_eq π b z i hi]
      · rw [ite_eq_right hi, coordProj_apply_eq_zero π b z i hi, norm_zero, Real.zero_rpow hp0.ne']
    rw [← Real.rpow_le_rpow_iff (norm_nonneg _) (by positivity) hp0,
      Real.mul_rpow hM (norm_nonneg _), key, key, Finset.mul_sum]
    gcongr with b
    rw [← Real.mul_rpow hM (norm_nonneg _)]
    exact Real.rpow_le_rpow (norm_nonneg _) (h b) hp0.le

/-- Lower-bound form of `norm_le_mul_of_blocks`. -/
theorem mul_norm_le_of_blocks {β : Type*} (π : ι → β) {x y : FinLp p ι} {c : ℝ} (hc : 0 < c)
    (h : ∀ b, c * ‖coordProj p (π ⁻¹' {b}) x‖ ≤ ‖coordProj p (π ⁻¹' {b}) y‖) :
    c * ‖x‖ ≤ ‖y‖ := by
  have := norm_le_mul_of_blocks π (x := y) (y := x) (inv_nonneg.2 hc.le) fun b =>
    (le_inv_mul_iff₀ hc).2 (h b)
  exact (le_inv_mul_iff₀ hc).1 this

end Norm

section BlockDiag

variable {ι β : Type*}

/-- `A` is block diagonal for the partition of `ι` into the fibers of `π`. -/
def IsBlockDiag (π : ι → β) (A : Matrix ι ι ℂ) : Prop := ∀ i j, π i ≠ π j → A i j = 0

theorem IsBlockDiag.add {π : ι → β} {A B : Matrix ι ι ℂ} (hA : IsBlockDiag π A)
    (hB : IsBlockDiag π B) : IsBlockDiag π (A + B) := by
  intro i j hij
  rw [Matrix.add_apply, hA i j hij, hB i j hij, add_zero]

theorem IsBlockDiag.sub {π : ι → β} {A B : Matrix ι ι ℂ} (hA : IsBlockDiag π A)
    (hB : IsBlockDiag π B) : IsBlockDiag π (A - B) := by
  intro i j hij
  rw [Matrix.sub_apply, hA i j hij, hB i j hij, sub_zero]

variable [Fintype ι]

theorem IsBlockDiag.mul {π : ι → β} {A B : Matrix ι ι ℂ} (hA : IsBlockDiag π A)
    (hB : IsBlockDiag π B) : IsBlockDiag π (A * B) := by
  intro i j hij
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  by_cases hik : π i = π k
  · rw [hB k j (hik ▸ hij), mul_zero]
  · rw [hA i k hik, zero_mul]

variable [DecidableEq ι]

theorem isBlockDiag_algebraMap (π : ι → β) (c : ℂ) :
    IsBlockDiag π (algebraMap ℂ (Matrix ι ι ℂ) c) := by
  intro i j hij
  rw [algebraMap_eq_diagonal, diagonal_apply_ne]
  rintro rfl
  exact hij rfl

/-- Block-diagonal matrices form a subalgebra. -/
def blockDiagSubalgebra (π : ι → β) : Subalgebra ℂ (Matrix ι ι ℂ) where
  carrier := {A | IsBlockDiag π A}
  mul_mem' := IsBlockDiag.mul
  add_mem' := IsBlockDiag.add
  algebraMap_mem' := isBlockDiag_algebraMap π

theorem IsBlockDiag.aeval {π : ι → β} {A : Matrix ι ι ℂ} (hA : IsBlockDiag π A) (f : ℂ[X]) :
    IsBlockDiag π (aeval A f) := by
  have := (Polynomial.aeval (⟨A, hA⟩ : blockDiagSubalgebra π) f).2
  rwa [Polynomial.aeval_subalgebra_coe] at this

theorem IsBlockDiag.commute_diagonal {π : ι → β} {A : Matrix ι ι ℂ} (hA : IsBlockDiag π A)
    (b : β) : Commute A (diagonal ((π ⁻¹' {b}).indicator 1)) := by
  show A * _ = _ * A
  ext i j
  rw [mul_diagonal, diagonal_mul]
  by_cases hij : π i = π j
  · by_cases hj : π j = b
    · rw [Set.indicator_of_mem (show j ∈ π ⁻¹' {b} from hj),
        Set.indicator_of_mem (show i ∈ π ⁻¹' {b} from hij.trans hj)]
      simp
    · rw [Set.indicator_of_notMem (show j ∉ π ⁻¹' {b} from hj),
        Set.indicator_of_notMem (show i ∉ π ⁻¹' {b} from fun h => hj (hij ▸ h))]
      simp
  · rw [hA i j hij]
    simp

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

theorem IsBlockDiag.commute_coordProj {π : ι → β} {A : Matrix ι ι ℂ} (hA : IsBlockDiag π A)
    (b : β) : Commute (lpOp p A) (coordProj p (π ⁻¹' {b})) :=
  (hA.commute_diagonal b).map (lpOp p)

theorem IsBlockDiag.coordProj_lpOp {π : ι → β} {A : Matrix ι ι ℂ} (hA : IsBlockDiag π A)
    (b : β) (x : FinLp p ι) :
    coordProj p (π ⁻¹' {b}) (lpOp p A x) = lpOp p A (coordProj p (π ⁻¹' {b}) x) := by
  rw [← mul_apply_eq_comp, ← (hA.commute_coordProj b).eq, mul_apply_eq_comp]

/-- A block-diagonal matrix maps vectors supported in a block to vectors supported there. -/
theorem IsBlockDiag.lpOp_apply_eq_zero {π : ι → β} {A : Matrix ι ι ℂ} (hA : IsBlockDiag π A)
    {b : β} {y : FinLp p ι} (hy : ∀ i, π i ≠ b → y i = 0) (i : ι) (hi : π i ≠ b) :
    lpOp p A y i = 0 := by
  rw [lpOp_apply_apply]
  refine Finset.sum_eq_zero fun j _ => ?_
  by_cases hj : π j = b
  · rw [hA i j (by rw [hj]; exact hi), zero_mul]
  · rw [hy j hj, mul_zero]

/-- The operator norm of a block-diagonal matrix is the worst over single blocks. -/
theorem norm_lpOp_le_of_blocks {π : ι → β} {A : Matrix ι ι ℂ} (hA : IsBlockDiag π A) {M : ℝ}
    (hM : 0 ≤ M) (h : ∀ b (y : FinLp p ι), (∀ i, π i ≠ b → y i = 0) → ‖lpOp p A y‖ ≤ M * ‖y‖) :
    ‖lpOp p A‖ ≤ M := by
  refine ContinuousLinearMap.opNorm_le_bound _ hM fun x => norm_le_mul_of_blocks π hM fun b => ?_
  rw [hA.coordProj_lpOp]
  exact h b _ (coordProj_apply_eq_zero π b x)

/-- A lower bound for a block-diagonal matrix on single blocks holds on all vectors. -/
theorem mul_norm_le_lpOp_of_blocks {π : ι → β} {A : Matrix ι ι ℂ} (hA : IsBlockDiag π A)
    {c : ℝ} (hc : 0 < c)
    (h : ∀ b (y : FinLp p ι), (∀ i, π i ≠ b → y i = 0) → c * ‖y‖ ≤ ‖lpOp p A y‖)
    (x : FinLp p ι) : c * ‖x‖ ≤ ‖lpOp p A x‖ := by
  refine mul_norm_le_of_blocks π hc fun b => ?_
  rw [hA.coordProj_lpOp]
  exact h b _ (coordProj_apply_eq_zero π b x)

end BlockDiag

section Prod

variable {p : ℝ≥0∞} {ι κ : Type*}

/-- Row `i` of a vector on `ι × κ`. -/
def rowSlice (z : FinLp p (ι × κ)) (i : ι) : FinLp p κ := toLp p fun t => z (i, t)

/-- Column `t` of a vector on `ι × κ`. -/
def colSlice (z : FinLp p (ι × κ)) (t : κ) : FinLp p ι := toLp p fun i => z (i, t)

@[simp] theorem rowSlice_apply (z : FinLp p (ι × κ)) (i : ι) (t : κ) :
    rowSlice z i t = z (i, t) := rfl

@[simp] theorem colSlice_apply (z : FinLp p (ι × κ)) (t : κ) (i : ι) :
    colSlice z t i = z (i, t) := rfl

/-- The embedding of the row `i`. -/
def rowEmb (i : ι) : κ ↪ ι × κ := ⟨fun t => (i, t), fun _ _ h => (Prod.ext_iff.1 h).2⟩

/-- The embedding of the column `t`. -/
def colEmb (t : κ) : ι ↪ ι × κ := ⟨fun i => (i, t), fun _ _ h => (Prod.ext_iff.1 h).1⟩

@[simp] theorem rowEmb_apply (i : ι) (t : κ) : rowEmb i t = (i, t) := rfl

@[simp] theorem colEmb_apply (t : κ) (i : ι) : colEmb t i = (i, t) := rfl

variable [Fintype ι] [Fintype κ]

theorem kronecker_one_mulVec_apply [DecidableEq κ] (A : Matrix ι ι ℂ) (z : ι × κ → ℂ) (i : ι)
    (t : κ) : (A ⊗ₖ (1 : Matrix κ κ ℂ) *ᵥ z) (i, t) = ∑ j, A i j * z (j, t) := by
  simp only [mulVec, dotProduct, Fintype.sum_prod_type, kronecker_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [Matrix.one_apply]

theorem single_kronecker_mulVec_apply [DecidableEq ι] (o : ι) (B : Matrix κ κ ℂ)
    (z : ι × κ → ℂ) (i : ι) (t : κ) :
    (single o o (1 : ℂ) ⊗ₖ B *ᵥ z) (i, t) = if i = o then ∑ s, B t s * z (o, s) else 0 := by
  simp only [mulVec, dotProduct, Fintype.sum_prod_type, kronecker_apply, single_apply]
  by_cases hi : i = o
  · subst hi
    simp
  · simp [Ne.symm hi, hi]

variable [Fact (1 ≤ p)] [DecidableEq ι] [DecidableEq κ]

theorem norm_coordProj_fst (z : FinLp p (ι × κ)) (i : ι) :
    ‖coordProj p (Prod.fst ⁻¹' {i}) z‖ = ‖rowSlice z i‖ := by
  rw [← norm_comp_embedding (rowEmb i) (coordProj p (Prod.fst ⁻¹' {i}) z)]
  · congr 1
    ext t
    simp only [rowEmb_apply, rowSlice_apply]
    exact coordProj_apply_of_eq Prod.fst i z (i, t) rfl
  · rintro ⟨j, t⟩ h
    refine coordProj_apply_eq_zero Prod.fst i z _ fun hj => h ⟨t, ?_⟩
    rw [rowEmb_apply, ← hj]

theorem norm_coordProj_snd (z : FinLp p (ι × κ)) (t : κ) :
    ‖coordProj p (Prod.snd ⁻¹' {t}) z‖ = ‖colSlice z t‖ := by
  rw [← norm_comp_embedding (colEmb t) (coordProj p (Prod.snd ⁻¹' {t}) z)]
  · congr 1
    ext i
    simp only [colEmb_apply, colSlice_apply]
    exact coordProj_apply_of_eq Prod.snd t z (i, t) rfl
  · rintro ⟨j, s⟩ h
    refine coordProj_apply_eq_zero Prod.snd t z _ fun hs => h ⟨j, ?_⟩
    rw [colEmb_apply, ← hs]

omit [DecidableEq ι] [DecidableEq κ] in
theorem norm_rowSlice_le (z : FinLp p (ι × κ)) (i : ι) : ‖rowSlice z i‖ ≤ ‖z‖ :=
  norm_comp_embedding_le (rowEmb i) z

omit [DecidableEq ι] [DecidableEq κ] in
theorem norm_colSlice_le (z : FinLp p (ι × κ)) (t : κ) : ‖colSlice z t‖ ≤ ‖z‖ :=
  norm_comp_embedding_le (colEmb t) z

/-- Comparison row by row. -/
theorem norm_le_mul_of_rows {z w : FinLp p (ι × κ)} {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ i, ‖rowSlice w i‖ ≤ M * ‖rowSlice z i‖) : ‖w‖ ≤ M * ‖z‖ :=
  norm_le_mul_of_blocks Prod.fst hM fun i => by
    rw [norm_coordProj_fst, norm_coordProj_fst]
    exact h i

/-- Comparison column by column. -/
theorem norm_le_mul_of_cols {z w : FinLp p (ι × κ)} {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ t, ‖colSlice w t‖ ≤ M * ‖colSlice z t‖) : ‖w‖ ≤ M * ‖z‖ :=
  norm_le_mul_of_blocks Prod.snd hM fun t => by
    rw [norm_coordProj_snd, norm_coordProj_snd]
    exact h t

theorem colSlice_lpOp_kronecker_one (A : Matrix ι ι ℂ) (z : FinLp p (ι × κ)) (t : κ) :
    colSlice (lpOp p (A ⊗ₖ (1 : Matrix κ κ ℂ)) z) t = lpOp p A (colSlice z t) := by
  ext i
  rw [colSlice_apply, lpOp_apply, lpOp_apply_apply]
  exact kronecker_one_mulVec_apply A _ i t

theorem rowSlice_lpOp_single_kronecker (o : ι) (B : Matrix κ κ ℂ) (z : FinLp p (ι × κ))
    (i : ι) : rowSlice (lpOp p (single o o (1 : ℂ) ⊗ₖ B) z) i =
      if i = o then lpOp p B (rowSlice z o) else 0 := by
  ext t
  rw [rowSlice_apply, lpOp_apply, PiLp.toLp_apply, single_kronecker_mulVec_apply]
  split_ifs <;> rfl

/-- `A ⊗ 1` acts on each column by `A`. -/
theorem norm_lpOp_kronecker_one_apply_le (A : Matrix ι ι ℂ) (z : FinLp p (ι × κ)) {M : ℝ}
    (hM : 0 ≤ M) (h : ∀ t, ‖lpOp p A (colSlice z t)‖ ≤ M * ‖colSlice z t‖) :
    ‖lpOp p (A ⊗ₖ (1 : Matrix κ κ ℂ)) z‖ ≤ M * ‖z‖ :=
  norm_le_mul_of_cols hM fun t => by
    rw [colSlice_lpOp_kronecker_one]
    exact h t

theorem norm_lpOp_kronecker_one_le (A : Matrix ι ι ℂ) :
    ‖lpOp p (A ⊗ₖ (1 : Matrix κ κ ℂ))‖ ≤ ‖lpOp p A‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun z =>
    norm_lpOp_kronecker_one_apply_le A z (norm_nonneg _) fun _ => (lpOp p A).le_opNorm _

/-- `single o o 1 ⊗ B` acts on the row `o` by `B` and kills the other rows. -/
theorem norm_lpOp_single_kronecker_apply_le (o : ι) (B : Matrix κ κ ℂ) (z : FinLp p (ι × κ))
    {M : ℝ} (hM : 0 ≤ M) (h : ‖lpOp p B (rowSlice z o)‖ ≤ M * ‖rowSlice z o‖) :
    ‖lpOp p (single o o (1 : ℂ) ⊗ₖ B) z‖ ≤ M * ‖z‖ :=
  norm_le_mul_of_rows hM fun i => by
    rw [rowSlice_lpOp_single_kronecker]
    split_ifs with hi
    · subst hi
      exact h
    · rw [norm_zero]
      positivity

theorem norm_lpOp_single_kronecker_le (o : ι) (B : Matrix κ κ ℂ) :
    ‖lpOp p (single o o (1 : ℂ) ⊗ₖ B)‖ ≤ ‖lpOp p B‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun z =>
    norm_lpOp_single_kronecker_apply_le o B z (norm_nonneg _) ((lpOp p B).le_opNorm _)

end Prod

section Sum

variable {p : ℝ≥0∞} {ι κ : Type*}

/-- The left part of a vector on `ι ⊕ κ`. -/
def leftPart (z : FinLp p (ι ⊕ κ)) : FinLp p ι := toLp p fun i => z (Sum.inl i)

/-- The right part of a vector on `ι ⊕ κ`. -/
def rightPart (z : FinLp p (ι ⊕ κ)) : FinLp p κ := toLp p fun j => z (Sum.inr j)

@[simp] theorem leftPart_apply (z : FinLp p (ι ⊕ κ)) (i : ι) : leftPart z i = z (Sum.inl i) :=
  rfl

@[simp] theorem rightPart_apply (z : FinLp p (ι ⊕ κ)) (j : κ) :
    rightPart z j = z (Sum.inr j) :=
  rfl

variable [Fact (1 ≤ p)] [Fintype ι] [Fintype κ]

theorem norm_leftPart (z : FinLp p (ι ⊕ κ)) (hz : ∀ j, z (Sum.inr j) = 0) :
    ‖leftPart z‖ = ‖z‖ :=
  norm_comp_embedding Function.Embedding.inl z fun i hi => by
    rcases i with i | j
    · exact absurd ⟨i, rfl⟩ hi
    · exact hz j

theorem norm_rightPart (z : FinLp p (ι ⊕ κ)) (hz : ∀ i, z (Sum.inl i) = 0) :
    ‖rightPart z‖ = ‖z‖ :=
  norm_comp_embedding Function.Embedding.inr z fun i hi => by
    rcases i with i | j
    · exact hz i
    · exact absurd ⟨j, rfl⟩ hi

variable [DecidableEq ι] [DecidableEq κ]

theorem leftPart_lpOp_fromBlocks (X : Matrix ι ι ℂ) (Y : Matrix κ κ ℂ) (z : FinLp p (ι ⊕ κ)) :
    leftPart (lpOp p (fromBlocks X 0 0 Y) z) = lpOp p X (leftPart z) := by
  ext i
  simp only [leftPart_apply, lpOp_apply, fromBlocks_mulVec, Sum.elim_inl,
    zero_mulVec, add_zero]
  rfl

theorem rightPart_lpOp_fromBlocks (X : Matrix ι ι ℂ) (Y : Matrix κ κ ℂ) (z : FinLp p (ι ⊕ κ)) :
    rightPart (lpOp p (fromBlocks X 0 0 Y) z) = lpOp p Y (rightPart z) := by
  ext j
  simp only [rightPart_apply, lpOp_apply, fromBlocks_mulVec, Sum.elim_inr,
    zero_mulVec, zero_add]
  rfl

theorem norm_coordProj_isLeft_true (z : FinLp p (ι ⊕ κ)) :
    ‖coordProj p (Sum.isLeft ⁻¹' {true}) z‖ = ‖leftPart z‖ := by
  rw [← norm_leftPart _ fun j => coordProj_apply_eq_zero Sum.isLeft true z _ (by simp)]
  congr 1
  ext i
  simp only [leftPart_apply]
  exact coordProj_apply_of_eq Sum.isLeft true z _ rfl

theorem norm_coordProj_isLeft_false (z : FinLp p (ι ⊕ κ)) :
    ‖coordProj p (Sum.isLeft ⁻¹' {false}) z‖ = ‖rightPart z‖ := by
  rw [← norm_rightPart _ fun i => coordProj_apply_eq_zero Sum.isLeft false z _ (by simp)]
  congr 1
  ext j
  simp only [rightPart_apply]
  exact coordProj_apply_of_eq Sum.isLeft false z _ rfl

/-- The norm of a block sum is the larger of the norms of the blocks. -/
theorem norm_lpOp_fromBlocks_le (X : Matrix ι ι ℂ) (Y : Matrix κ κ ℂ) {M : ℝ}
    (hX : ‖lpOp p X‖ ≤ M) (hY : ‖lpOp p Y‖ ≤ M) : ‖lpOp p (fromBlocks X 0 0 Y)‖ ≤ M := by
  have hM : 0 ≤ M := (norm_nonneg _).trans hX
  refine ContinuousLinearMap.opNorm_le_bound _ hM fun z =>
    norm_le_mul_of_blocks Sum.isLeft hM fun b => ?_
  cases b
  · rw [norm_coordProj_isLeft_false, norm_coordProj_isLeft_false, rightPart_lpOp_fromBlocks]
    exact ((lpOp p Y).le_opNorm _).trans (by gcongr)
  · rw [norm_coordProj_isLeft_true, norm_coordProj_isLeft_true, leftPart_lpOp_fromBlocks]
    exact ((lpOp p X).le_opNorm _).trans (by gcongr)

end Sum

end TransitiveOperators
