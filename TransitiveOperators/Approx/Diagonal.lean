module

public import Mathlib

/-!
# Diagonal operators and their approximate unitary equivalence

For a Hilbert basis `b : HilbertBasis ι ℂ H` and a bounded family `d : ι → ℂ` (written
`Memℓp d ∞`, see `memℓp_infty_iff`), `diagonalOp b d` is the operator with
`diagonalOp b d (b i) = d i • b i`. It is `b.repr⁻¹ ∘ M_d ∘ b.repr`, where `M_d` multiplies the
coordinates in `ℓ²(ι)` by `d`. More generally, `lpMapCLM p T` applies a uniformly bounded family
of operators `T k : E k →L[ℂ] F k` coordinatewise on `ℓ^p`: it is the block-diagonal operator
`⨁ₖ T k`, of norm at most `sup ‖T k‖`. No spectral theorem is used.

Two diagonal operators are approximately unitarily equivalent as soon as their diagonals can be
matched up to `ε` with infinite multiplicities: the matching is a bijection of the index sets,
found by the back-and-forth argument (a relation on countable types in which every element has
infinitely many partners contains the graph of a bijection), and the unitary carries one basis to
the other along this bijection.

## Main results

* `diagonalOp_apply_basis`, `eq_diagonalOp_iff`: the eigenvector equations `T (b i) = d i • b i`
  characterize `diagonalOp b d` (`ext_hilbertBasis`: operators agreeing on a Hilbert basis are
  equal).
* `diagonalOp_add`, `diagonalOp_sub`, `diagonalOp_smul`, `diagonalOp_neg`, `diagonalOp_mul`,
  `diagonalOp_pow`, `diagonalOp_const`, `diagonalOp_reindex`, `adjoint_diagonalOp`,
  `isStarNormal_diagonalOp`: the algebra of diagonal operators.
* `norm_diagonalOp_le`, `norm_diagonalOp`: `‖diagonalOp b d‖ = sup ‖d i‖`.
* `conj_diagonalOp`: a unitary `U` with `U (b i) = b' (σ i)` conjugates `diagonalOp b d` to
  `diagonalOp b' (d ∘ σ⁻¹)`; `basisUnitary b b' σ` is the unitary with this property.
* `exists_equiv_forall_rel`: **back and forth**.
* `exists_unitary_norm_conj_diagonalOp_sub_le` (leaf E9 of the plan): for countable index types,
  if every `d i` is `ε`-close to infinitely many `d' j` and every `d' j` is `ε`-close to infinitely
  many `d i`, there are a bijection `σ` with `‖d i - d' (σ i)‖ ≤ ε` and a unitary `U` with
  `U (b i) = b' (σ i)`, so that `‖U (diagonalOp b d) U⁻¹ - diagonalOp b' d'‖ ≤ ε`.
* `exists_unitary_norm_conj_diagonalOp_sub_le_of_closure_eq` and its variants: diagonal operators
  whose diagonals have the same closure `K` of their ranges are approximately unitarily equivalent
  when every point of `K` is a limit of infinitely many terms of each diagonal; this holds when
  every value is taken infinitely often (`infinite_setOf_norm_sub_lt_of_infinite_fiber`), and when
  `K` is connected and the index type is infinite (`infinite_setOf_norm_sub_lt`).
-/

@[expose] public section

noncomputable section

open scoped ENNReal InnerProductSpace lp

namespace TransitiveOperators

/-! ### Coordinatewise operators on `ℓ^p` -/

section LpMap

variable {κ : Type*} {E F G : κ → Type*} [∀ k, NormedAddCommGroup (E k)]
  [∀ k, NormedSpace ℂ (E k)] [∀ k, NormedAddCommGroup (F k)] [∀ k, NormedSpace ℂ (F k)]
  [∀ k, NormedAddCommGroup (G k)] [∀ k, NormedSpace ℂ (G k)] {p : ℝ≥0∞} [Fact (1 ≤ p)]

omit [Fact (1 ≤ p)] in
/-- Coordinatewise application of a uniformly bounded family of operators maps `ℓ^p` into
`ℓ^p`. -/
theorem memℓp_map_of_norm_le {T : ∀ k, E k →L[ℂ] F k} {M : ℝ} (hT : ∀ k, ‖T k‖ ≤ M)
    (f : lp E p) : Memℓp (fun k => T k (f k)) p :=
  ((lp.memℓp f).norm.const_mul M).mono fun k =>
    ((T k).le_opNorm (f k)).trans (mul_le_mul_of_nonneg_right (hT k) (norm_nonneg _))

/-- Coordinatewise application of operators of norm at most `M` multiplies `ℓ^p` norms by at
most `M`. -/
theorem norm_map_le_of_norm_le {T : ∀ k, E k →L[ℂ] F k} {M : ℝ} (hM : 0 ≤ M)
    (hT : ∀ k, ‖T k‖ ≤ M) (f : lp E p) :
    ‖(⟨fun k => T k (f k), memℓp_map_of_norm_le hT f⟩ : lp F p)‖ ≤ M * ‖f‖ := by
  have hp : p ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
  calc _ ≤ ‖(M : ℂ) • f‖ := lp.norm_mono hp fun k => by
          rw [lp.coeFn_smul, Pi.smul_apply, norm_smul, Complex.norm_real, Real.norm_of_nonneg hM]
          exact ((T k).le_opNorm (f k)).trans (mul_le_mul_of_nonneg_right (hT k) (norm_nonneg _))
    _ = M * ‖f‖ := by rw [lp.norm_const_smul hp, Complex.norm_real, Real.norm_of_nonneg hM]

variable (p) in
/-- The operator on `ℓ^p` applying a uniformly bounded family of operators coordinatewise: the
block-diagonal operator `⨁ₖ T k`. -/
def lpMapCLM (T : ∀ k, E k →L[ℂ] F k) (hT : BddAbove (Set.range fun k => ‖T k‖)) :
    lp E p →L[ℂ] lp F p :=
  LinearMap.mkContinuous
    { toFun := fun f => ⟨fun k => T k (f k), memℓp_map_of_norm_le (fun k => le_ciSup hT k) f⟩
      map_add' := fun f g => by
        ext k
        simp only [lp.coeFn_add, Pi.add_apply, map_add]
      map_smul' := fun c f => by
        ext k
        simp only [lp.coeFn_smul, Pi.smul_apply, map_smul, RingHom.id_apply] }
    (⨆ k, ‖T k‖) fun f =>
      norm_map_le_of_norm_le (Real.iSup_nonneg fun k => norm_nonneg _) (fun k => le_ciSup hT k) f

@[simp]
theorem lpMapCLM_apply (T : ∀ k, E k →L[ℂ] F k) (hT : BddAbove (Set.range fun k => ‖T k‖))
    (f : lp E p) (k : κ) : lpMapCLM p T hT f k = T k (f k) :=
  rfl

/-- The norm of a block-diagonal operator is at most a common bound of its blocks. -/
theorem norm_lpMapCLM_le {T : ∀ k, E k →L[ℂ] F k} (hT : BddAbove (Set.range fun k => ‖T k‖))
    {M : ℝ} (hM : 0 ≤ M) (h : ∀ k, ‖T k‖ ≤ M) : ‖lpMapCLM p T hT‖ ≤ M :=
  ContinuousLinearMap.opNorm_le_bound _ hM fun f => norm_map_le_of_norm_le hM h f

theorem lpMapCLM_comp (S : ∀ k, F k →L[ℂ] G k) (T : ∀ k, E k →L[ℂ] F k)
    (hS : BddAbove (Set.range fun k => ‖S k‖)) (hT : BddAbove (Set.range fun k => ‖T k‖))
    (hST : BddAbove (Set.range fun k => ‖(S k).comp (T k)‖)) :
    (lpMapCLM p S hS).comp (lpMapCLM p T hT) = lpMapCLM p (fun k => (S k).comp (T k)) hST := by
  ext f k
  rfl

theorem lpMapCLM_single [DecidableEq κ] (T : ∀ k, E k →L[ℂ] F k)
    (hT : BddAbove (Set.range fun k => ‖T k‖)) (k : κ) (x : E k) :
    lpMapCLM p T hT (lp.single p k x) = lp.single p k (T k x) := by
  ext j
  rw [lpMapCLM_apply, lp.single_apply, lp.single_apply]
  exact Pi.apply_single (fun i => T i) (fun i => map_zero (T i)) k x j

end LpMap

/-! ### Diagonal operators -/

section Diagonal

variable {ι ι' : Type*} {H H' : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup H'] [InnerProductSpace ℂ H']

theorem bddAbove_norm_mul_of_memℓp {d : ι → ℂ} (hd : Memℓp d ∞) :
    BddAbove (Set.range fun i => ‖ContinuousLinearMap.mul ℂ ℂ (d i)‖) := by
  simpa only [ContinuousLinearMap.opNorm_mul_apply] using memℓp_infty_iff.1 hd

theorem memℓp_infty_of_norm_le {d : ι → ℂ} {M : ℝ} (h : ∀ i, ‖d i‖ ≤ M) : Memℓp d ∞ :=
  memℓp_infty_iff.2 ⟨M, by rintro _ ⟨i, rfl⟩; exact h i⟩

/-- A family taking finitely many values is bounded. -/
theorem memℓp_infty_comp_of_finite {κ : Type*} [Finite κ] (ν : κ → ℂ) (f : ι → κ) :
    Memℓp (fun i => ν (f i)) ∞ :=
  memℓp_infty_iff.2 ((Set.finite_range fun k => ‖ν k‖).bddAbove.mono
    (by rintro _ ⟨i, rfl⟩; exact ⟨f i, rfl⟩))

theorem memℓp_infty_comp_equiv_iff {d : ι → ℂ} (σ : ι' ≃ ι) :
    Memℓp (d ∘ σ) ∞ ↔ Memℓp d ∞ := by
  rw [memℓp_infty_iff, memℓp_infty_iff]
  have : (Set.range fun j => ‖(d ∘ σ) j‖) = Set.range fun i => ‖d i‖ :=
    σ.surjective.range_comp fun i => ‖d i‖
  rw [this]

open scoped Classical in
/-- **Diagonal operators.** For a Hilbert basis `b` and a bounded family `d`, the operator with
`diagonalOp b d (b i) = d i • b i` (`diagonalOp_apply_basis`): in the coordinates of `b` it
multiplies the `i`-th coordinate by `d i`. For unbounded `d` it is `0` (a junk value). -/
def diagonalOp (b : HilbertBasis ι ℂ H) (d : ι → ℂ) : H →L[ℂ] H :=
  if hd : Memℓp d ∞ then
    (b.repr.symm : ℓ²(ι, ℂ) →L[ℂ] H) ∘L
      lpMapCLM 2 (fun i => ContinuousLinearMap.mul ℂ ℂ (d i)) (bddAbove_norm_mul_of_memℓp hd) ∘L
        (b.repr : H →L[ℂ] ℓ²(ι, ℂ))
  else 0

/-- In the coordinates of `b`, `diagonalOp b d` multiplies the `i`-th coordinate by `d i`. -/
theorem repr_diagonalOp (b : HilbertBasis ι ℂ H) {d : ι → ℂ} (hd : Memℓp d ∞) (x : H)
    (i : ι) : b.repr (diagonalOp b d x) i = d i * b.repr x i := by
  simp [diagonalOp, hd]

theorem diagonalOp_of_not_memℓp (b : HilbertBasis ι ℂ H) {d : ι → ℂ} (hd : ¬ Memℓp d ∞) :
    diagonalOp b d = 0 := by
  simp [diagonalOp, hd]

/-- Two continuous linear maps that agree on a Hilbert basis are equal. -/
theorem ext_hilbertBasis {E : Type*} [TopologicalSpace E] [AddCommMonoid E] [Module ℂ E]
    [T2Space E] (b : HilbertBasis ι ℂ H) {S T : H →L[ℂ] E} (h : ∀ i, S (b i) = T (b i)) :
    S = T :=
  ContinuousLinearMap.ext_on (Submodule.dense_iff_topologicalClosure_eq_top.2 b.dense_span)
    (by rintro _ ⟨i, rfl⟩; exact h i)

/-- The basis vectors are eigenvectors of a diagonal operator. -/
theorem diagonalOp_apply_basis (b : HilbertBasis ι ℂ H) {d : ι → ℂ} (hd : Memℓp d ∞) (i : ι) :
    diagonalOp b d (b i) = d i • b i := by
  classical
  apply b.repr.injective
  ext j
  rw [repr_diagonalOp b hd, map_smul, b.repr_self, lp.coeFn_smul, Pi.smul_apply,
    lp.single_apply, smul_eq_mul]
  by_cases hj : j = i
  · subst hj
    simp
  · simp [hj]

/-- An operator is the diagonal operator of `d` iff every basis vector `b i` is an eigenvector
with eigenvalue `d i`. -/
theorem eq_diagonalOp_iff (b : HilbertBasis ι ℂ H) {d : ι → ℂ} (hd : Memℓp d ∞)
    {T : H →L[ℂ] H} : T = diagonalOp b d ↔ ∀ i, T (b i) = d i • b i := by
  refine ⟨fun h i => h ▸ diagonalOp_apply_basis b hd i, fun h => ?_⟩
  exact ext_hilbertBasis b fun i => (h i).trans (diagonalOp_apply_basis b hd i).symm

theorem diagonalOp_add (b : HilbertBasis ι ℂ H) {d₁ d₂ : ι → ℂ} (hd₁ : Memℓp d₁ ∞)
    (hd₂ : Memℓp d₂ ∞) : diagonalOp b (d₁ + d₂) = diagonalOp b d₁ + diagonalOp b d₂ := by
  refine ((eq_diagonalOp_iff b (hd₁.add hd₂)).2 fun i => ?_).symm
  rw [_root_.add_apply, diagonalOp_apply_basis b hd₁, diagonalOp_apply_basis b hd₂,
    Pi.add_apply, add_smul]

theorem diagonalOp_sub (b : HilbertBasis ι ℂ H) {d₁ d₂ : ι → ℂ} (hd₁ : Memℓp d₁ ∞)
    (hd₂ : Memℓp d₂ ∞) : diagonalOp b (d₁ - d₂) = diagonalOp b d₁ - diagonalOp b d₂ := by
  refine ((eq_diagonalOp_iff b (hd₁.sub hd₂)).2 fun i => ?_).symm
  rw [_root_.sub_apply, diagonalOp_apply_basis b hd₁, diagonalOp_apply_basis b hd₂,
    Pi.sub_apply, sub_smul]

theorem diagonalOp_smul (b : HilbertBasis ι ℂ H) (c : ℂ) {d : ι → ℂ} (hd : Memℓp d ∞) :
    diagonalOp b (c • d) = c • diagonalOp b d := by
  refine ((eq_diagonalOp_iff b (hd.const_smul c)).2 fun i => ?_).symm
  rw [_root_.smul_apply, diagonalOp_apply_basis b hd, Pi.smul_apply, smul_smul,
    smul_eq_mul]

theorem diagonalOp_neg (b : HilbertBasis ι ℂ H) {d : ι → ℂ} (hd : Memℓp d ∞) :
    diagonalOp b (-d) = -diagonalOp b d := by
  refine ((eq_diagonalOp_iff b hd.neg).2 fun i => ?_).symm
  rw [_root_.neg_apply, diagonalOp_apply_basis b hd, Pi.neg_apply, neg_smul]

/-- Composition of diagonal operators multiplies the diagonals. -/
theorem diagonalOp_mul (b : HilbertBasis ι ℂ H) {d₁ d₂ : ι → ℂ} (hd₁ : Memℓp d₁ ∞)
    (hd₂ : Memℓp d₂ ∞) : diagonalOp b (d₁ * d₂) = diagonalOp b d₁ * diagonalOp b d₂ := by
  refine ((eq_diagonalOp_iff b (hd₁.infty_mul hd₂)).2 fun i => ?_).symm
  rw [mul_apply_eq_comp, diagonalOp_apply_basis b hd₂, map_smul,
    diagonalOp_apply_basis b hd₁, smul_smul, Pi.mul_apply, mul_comm]

/-- The diagonal operator of a constant family is the scalar operator. -/
theorem diagonalOp_const (b : HilbertBasis ι ℂ H) (c : ℂ) :
    diagonalOp b (fun _ => c) = algebraMap ℂ (H →L[ℂ] H) c := by
  have hc : Memℓp (fun _ : ι => c) ∞ := memℓp_infty_of_norm_le fun _ => le_rfl
  refine ((eq_diagonalOp_iff b hc).2 fun i => ?_).symm
  rw [ContinuousLinearMap.algebraMap_apply]

theorem diagonalOp_zero (b : HilbertBasis ι ℂ H) : diagonalOp b 0 = 0 := by
  have := diagonalOp_const b 0
  rwa [map_zero] at this

theorem diagonalOp_one (b : HilbertBasis ι ℂ H) : diagonalOp b 1 = 1 := by
  have := diagonalOp_const b 1
  rwa [map_one] at this

theorem diagonalOp_pow (b : HilbertBasis ι ℂ H) {d : ι → ℂ} (hd : Memℓp d ∞) (n : ℕ) :
    diagonalOp b (d ^ n) = diagonalOp b d ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, diagonalOp_one]
  | succ n ih => rw [pow_succ, diagonalOp_mul b (hd.infty_pow n) hd, ih, pow_succ]

/-- Reindexing the basis reindexes the diagonal. -/
theorem diagonalOp_reindex [CompleteSpace H] (b : HilbertBasis ι ℂ H) (e : ι ≃ ι')
    (d : ι' → ℂ) : diagonalOp (b.reindex e) d = diagonalOp b (d ∘ e) := by
  by_cases hd : Memℓp d ∞
  · refine ((eq_diagonalOp_iff _ hd).2 fun j => ?_).symm
    rw [HilbertBasis.reindex_apply, diagonalOp_apply_basis b ((memℓp_infty_comp_equiv_iff e).2 hd),
      Function.comp_apply, Equiv.apply_symm_apply]
  · rw [diagonalOp_of_not_memℓp _ hd,
      diagonalOp_of_not_memℓp _ (mt (memℓp_infty_comp_equiv_iff e).1 hd)]

/-- **Norm of a diagonal operator.** `‖diagonalOp b d‖ ≤ M` whenever `‖d i‖ ≤ M` for all `i`. -/
theorem norm_diagonalOp_le (b : HilbertBasis ι ℂ H) {d : ι → ℂ} {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ i, ‖d i‖ ≤ M) : ‖diagonalOp b d‖ ≤ M := by
  have hd : Memℓp d ∞ := memℓp_infty_of_norm_le h
  refine ContinuousLinearMap.opNorm_le_bound _ hM fun x => ?_
  rw [← b.repr.norm_map (diagonalOp b d x), ← b.repr.norm_map x]
  calc ‖b.repr (diagonalOp b d x)‖ ≤ ‖(M : ℂ) • b.repr x‖ := lp.norm_mono two_ne_zero fun i => by
        rw [repr_diagonalOp b hd, lp.coeFn_smul, Pi.smul_apply, norm_mul, norm_smul,
          Complex.norm_real, Real.norm_of_nonneg hM]
        exact mul_le_mul_of_nonneg_right (h i) (norm_nonneg _)
    _ = M * ‖b.repr x‖ := by
        rw [lp.norm_const_smul two_ne_zero, Complex.norm_real, Real.norm_of_nonneg hM]

/-- The norm of a diagonal operator is the supremum of the moduli of the diagonal entries. -/
theorem norm_diagonalOp (b : HilbertBasis ι ℂ H) {d : ι → ℂ} (hd : Memℓp d ∞) :
    ‖diagonalOp b d‖ = ⨆ i, ‖d i‖ := by
  refine le_antisymm (norm_diagonalOp_le b (Real.iSup_nonneg fun _ => norm_nonneg _)
    fun i => le_ciSup (memℓp_infty_iff.1 hd) i) (Real.iSup_le (fun i => ?_) (norm_nonneg _))
  calc ‖d i‖ = ‖diagonalOp b d (b i)‖ := by
        rw [diagonalOp_apply_basis b hd, norm_smul, b.orthonormal.norm_eq_one, mul_one]
    _ ≤ ‖diagonalOp b d‖ * ‖b i‖ := (diagonalOp b d).le_opNorm _
    _ = ‖diagonalOp b d‖ := by rw [b.orthonormal.norm_eq_one, mul_one]

/-- **Unitary conjugation.** If a unitary `U` carries the basis `b` to the basis `b'` along a
bijection `σ` of the index types, it conjugates `diagonalOp b d` to `diagonalOp b' (d ∘ σ⁻¹)`. -/
theorem conj_diagonalOp (b : HilbertBasis ι ℂ H) (b' : HilbertBasis ι' ℂ H') (σ : ι ≃ ι')
    (U : H ≃ₗᵢ[ℂ] H') (hU : ∀ i, U (b i) = b' (σ i)) {d : ι → ℂ} (hd : Memℓp d ∞) :
    (U : H →L[ℂ] H') ∘L diagonalOp b d ∘L (U.symm : H' →L[ℂ] H) =
      diagonalOp b' (d ∘ σ.symm) := by
  refine ext_hilbertBasis b' fun j => ?_
  have h1 : U.symm (b' j) = b (σ.symm j) := by
    rw [LinearIsometryEquiv.symm_apply_eq, hU, Equiv.apply_symm_apply]
  rw [diagonalOp_apply_basis b' ((memℓp_infty_comp_equiv_iff σ.symm).2 hd)]
  change U (diagonalOp b d (U.symm (b' j))) = _
  rw [h1, diagonalOp_apply_basis b hd, map_smul, hU, Equiv.apply_symm_apply, Function.comp_apply]

/-- The adjoint of a diagonal operator is the diagonal operator of the conjugate family. -/
theorem adjoint_diagonalOp [CompleteSpace H] (b : HilbertBasis ι ℂ H) {d : ι → ℂ}
    (hd : Memℓp d ∞) : ContinuousLinearMap.adjoint (diagonalOp b d) = diagonalOp b (star d) := by
  symm
  rw [ContinuousLinearMap.eq_adjoint_iff]
  intro x y
  rw [← b.repr.inner_map_map, ← b.repr.inner_map_map x, lp.inner_eq_tsum, lp.inner_eq_tsum]
  congr 1
  ext i
  rw [repr_diagonalOp b hd.star_mem, repr_diagonalOp b hd, RCLike.inner_apply, RCLike.inner_apply,
    Pi.star_apply, map_mul, RCLike.star_def, RCLike.conj_conj]
  ring

/-- Diagonal operators are normal. -/
theorem isStarNormal_diagonalOp [CompleteSpace H] (b : HilbertBasis ι ℂ H) {d : ι → ℂ}
    (hd : Memℓp d ∞) : IsStarNormal (diagonalOp b d) := by
  refine ⟨?_⟩
  rw [ContinuousLinearMap.star_eq_adjoint, adjoint_diagonalOp b hd, Commute, SemiconjBy,
    ← diagonalOp_mul b hd.star_mem hd, ← diagonalOp_mul b hd hd.star_mem, mul_comm]

/-- **The unitary between two Hilbert bases.** The linear isometric equivalence carrying `b i` to
`b' (σ i)`. -/
def basisUnitary [CompleteSpace H'] (b : HilbertBasis ι ℂ H) (b' : HilbertBasis ι' ℂ H')
    (σ : ι ≃ ι') : H ≃ₗᵢ[ℂ] H' :=
  b.repr.trans (b'.reindex σ.symm).repr.symm

theorem basisUnitary_apply [CompleteSpace H'] (b : HilbertBasis ι ℂ H)
    (b' : HilbertBasis ι' ℂ H') (σ : ι ≃ ι') (i : ι) : basisUnitary b b' σ (b i) = b' (σ i) := by
  classical
  rw [basisUnitary, LinearIsometryEquiv.trans_apply, b.repr_self, HilbertBasis.repr_symm_single,
    HilbertBasis.reindex_apply, Equiv.symm_symm]

end Diagonal

/-! ### Back and forth -/

section BackAndForth

variable {α β : Type*}

/-- A finite partial matching inside a relation `R`: a finite set of pairs related by `R` which is
the graph of an injective partial function. -/
def IsPartialMatching (R : α → β → Prop) (f : Finset (α × β)) : Prop :=
  (∀ x ∈ f, R x.1 x.2) ∧ ∀ x ∈ f, ∀ y ∈ f, (x.1 = y.1 ↔ x.2 = y.2)

/-- The finite partial matchings inside `R`, ordered by inclusion. -/
abbrev PartialMatching (R : α → β → Prop) : Type _ :=
  {f : Finset (α × β) // IsPartialMatching R f}

/-- Forth: a partial matching extends to one whose domain contains a given `a`, if `a` is related
to infinitely many elements. -/
theorem exists_partialMatching_left [DecidableEq α] [DecidableEq β] {R : α → β → Prop}
    (h : ∀ a, {b | R a b}.Infinite) (f : PartialMatching R) (a : α) :
    ∃ g : PartialMatching R, (∃ b, (a, b) ∈ g.1) ∧ f ≤ g := by
  by_cases ha : ∃ b, (a, b) ∈ f.1
  · exact ⟨f, ha, le_rfl⟩
  push Not at ha
  obtain ⟨b, hb, hbf⟩ := (h a).exists_notMem_finset (f.1.image Prod.snd)
  have hb' : ∀ x ∈ f.1, x.2 ≠ b := fun x hx hxb => hbf (Finset.mem_image.2 ⟨x, hx, hxb⟩)
  have ha' : ∀ x ∈ f.1, x.1 ≠ a := fun x hx hxa => ha x.2 (by rw [← hxa]; exact hx)
  refine ⟨⟨insert (a, b) f.1, fun x hx => ?_, fun x hx y hy => ?_⟩,
    ⟨b, Finset.mem_insert_self _ _⟩, (Finset.subset_insert _ _ : f.1 ⊆ insert (a, b) f.1)⟩
  · rcases Finset.mem_insert.1 hx with rfl | hx
    · exact hb
    · exact f.2.1 x hx
  · rcases Finset.mem_insert.1 hx with rfl | hx <;> rcases Finset.mem_insert.1 hy with rfl | hy
    · simp
    · exact ⟨fun h => absurd h.symm (ha' y hy), fun h => absurd h.symm (hb' y hy)⟩
    · exact ⟨fun h => absurd h (ha' x hx), fun h => absurd h (hb' x hx)⟩
    · exact f.2.2 x hx y hy

/-- Back: a partial matching extends to one whose range contains a given `b`, if `b` is related
to infinitely many elements. -/
theorem exists_partialMatching_right [DecidableEq α] [DecidableEq β] {R : α → β → Prop}
    (h : ∀ b, {a | R a b}.Infinite) (f : PartialMatching R) (b : β) :
    ∃ g : PartialMatching R, (∃ a, (a, b) ∈ g.1) ∧ f ≤ g := by
  by_cases hb : ∃ a, (a, b) ∈ f.1
  · exact ⟨f, hb, le_rfl⟩
  push Not at hb
  obtain ⟨a, ha, haf⟩ := (h b).exists_notMem_finset (f.1.image Prod.fst)
  have ha' : ∀ x ∈ f.1, x.1 ≠ a := fun x hx hxa => haf (Finset.mem_image.2 ⟨x, hx, hxa⟩)
  have hb' : ∀ x ∈ f.1, x.2 ≠ b := fun x hx hxb => hb x.1 (by rw [← hxb]; exact hx)
  refine ⟨⟨insert (a, b) f.1, fun x hx => ?_, fun x hx y hy => ?_⟩,
    ⟨a, Finset.mem_insert_self _ _⟩, (Finset.subset_insert _ _ : f.1 ⊆ insert (a, b) f.1)⟩
  · rcases Finset.mem_insert.1 hx with rfl | hx
    · exact ha
    · exact f.2.1 x hx
  · rcases Finset.mem_insert.1 hx with rfl | hx <;> rcases Finset.mem_insert.1 hy with rfl | hy
    · simp
    · exact ⟨fun h => absurd h.symm (ha' y hy), fun h => absurd h.symm (hb' y hy)⟩
    · exact ⟨fun h => absurd h (ha' x hx), fun h => absurd h (hb' x hx)⟩
    · exact f.2.2 x hx y hy

/-- **Back and forth.** If every element of the countable type `α` is related by `R` to infinitely
many elements of the countable type `β`, and vice versa, then `R` contains the graph of a
bijection `σ : α ≃ β`. The bijection is the union of an increasing sequence of finite partial
matchings which alternately add elements to the domain and to the range
(`Order.sequenceOfCofinals`). -/
theorem exists_equiv_forall_rel [Countable α] [Countable β] (R : α → β → Prop)
    (h₁ : ∀ a, {b | R a b}.Infinite) (h₂ : ∀ b, {a | R a b}.Infinite) :
    ∃ σ : α ≃ β, ∀ a, R a (σ a) := by
  classical
  let := Encodable.ofCountable α
  let := Encodable.ofCountable β
  let D : α ⊕ β → Order.Cofinal (PartialMatching R) := Sum.elim
    (fun a => ⟨{g | ∃ b, (a, b) ∈ g.1}, fun f => exists_partialMatching_left h₁ f a⟩)
    (fun b => ⟨{g | ∃ a, (a, b) ∈ g.1}, fun f => exists_partialMatching_right h₂ f b⟩)
  let g₀ : PartialMatching R := ⟨∅, by simp [IsPartialMatching]⟩
  let s := Order.sequenceOfCofinals g₀ D
  have hs : Monotone s := Order.sequenceOfCofinals.monotone g₀ D
  -- two pairs occurring along the sequence lie in a common partial matching
  have key : ∀ (m n : ℕ) (x y : α × β), x ∈ (s m).1 → y ∈ (s n).1 →
      R x.1 x.2 ∧ (x.1 = y.1 ↔ x.2 = y.2) := by
    intro m n x y hx hy
    have hx' : x ∈ (s (max m n)).1 := hs (le_max_left m n) hx
    have hy' : y ∈ (s (max m n)).1 := hs (le_max_right m n) hy
    exact ⟨(s (max m n)).2.1 x hx', (s (max m n)).2.2 x hx' y hy'⟩
  have hl : ∀ a, ∃ b, (a, b) ∈ (s (Encodable.encode (Sum.inl a : α ⊕ β) + 1)).1 := fun a =>
    Order.sequenceOfCofinals.encode_mem g₀ D (Sum.inl a)
  have hr : ∀ b, ∃ a, (a, b) ∈ (s (Encodable.encode (Sum.inr b : α ⊕ β) + 1)).1 := fun b =>
    Order.sequenceOfCofinals.encode_mem g₀ D (Sum.inr b)
  choose F hF using hl
  choose G hG using hr
  refine ⟨⟨F, G, fun a => ?_, fun b => ?_⟩, fun a => (key _ _ _ _ (hF a) (hF a)).1⟩
  · exact (key _ _ _ _ (hG (F a)) (hF a)).2.2 rfl
  · exact ((key _ _ _ _ (hG b) (hF (G b))).2.1 rfl).symm

end BackAndForth

/-! ### Approximate unitary equivalence of diagonal operators -/

section Equivalence

variable {ι ι' : Type*} {H H' : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [CompleteSpace H']

/-- **Diagonal operators with matching diagonals are approximately unitarily equivalent.**
Let `b`, `b'` be Hilbert bases with countable index types and `d`, `d'` bounded families. If
every `d i` is `ε`-close to `d' j` for infinitely many `j`, and every `d' j` is `ε`-close to `d i`
for infinitely many `i`, then there are a bijection `σ` with `‖d i - d' (σ i)‖ ≤ ε` (back and
forth) and a unitary `U` with `U (b i) = b' (σ i)`, so that
`‖U (diagonalOp b d) U⁻¹ - diagonalOp b' d'‖ ≤ ε`. -/
theorem exists_unitary_norm_conj_diagonalOp_sub_le [Countable ι] [Countable ι']
    (b : HilbertBasis ι ℂ H) (b' : HilbertBasis ι' ℂ H') {d : ι → ℂ} {d' : ι' → ℂ}
    (hd : Memℓp d ∞) (hd' : Memℓp d' ∞) {ε : ℝ} (hε : 0 ≤ ε)
    (h₁ : ∀ i, {j | ‖d i - d' j‖ ≤ ε}.Infinite) (h₂ : ∀ j, {i | ‖d i - d' j‖ ≤ ε}.Infinite) :
    ∃ (σ : ι ≃ ι') (U : H ≃ₗᵢ[ℂ] H'), (∀ i, ‖d i - d' (σ i)‖ ≤ ε) ∧ (∀ i, U (b i) = b' (σ i)) ∧
      ‖(U : H →L[ℂ] H') ∘L diagonalOp b d ∘L (U.symm : H' →L[ℂ] H) - diagonalOp b' d'‖ ≤ ε := by
  obtain ⟨σ, hσ⟩ := exists_equiv_forall_rel (fun i j => ‖d i - d' j‖ ≤ ε) h₁ h₂
  refine ⟨σ, basisUnitary b b' σ, hσ, basisUnitary_apply b b' σ, ?_⟩
  have hdσ : Memℓp (d ∘ σ.symm) ∞ := (memℓp_infty_comp_equiv_iff σ.symm).2 hd
  rw [conj_diagonalOp b b' σ _ (basisUnitary_apply b b' σ) hd, ← diagonalOp_sub b' hdσ hd']
  refine norm_diagonalOp_le b' hε fun j => ?_
  have := hσ (σ.symm j)
  rwa [Equiv.apply_symm_apply] at this

/-- **Diagonal operators with the same closure of the diagonal, accumulation form.** If the
ranges of `d` and `d'` have the same closure `K`, and every point of `K` is a limit of infinitely
many terms of `d` and of infinitely many terms of `d'`, then `diagonalOp b d` and
`diagonalOp b' d'` are approximately unitarily equivalent. -/
theorem exists_unitary_norm_conj_diagonalOp_sub_le_of_closure_eq [Countable ι] [Countable ι']
    (b : HilbertBasis ι ℂ H) (b' : HilbertBasis ι' ℂ H') {d : ι → ℂ} {d' : ι' → ℂ}
    (hd : Memℓp d ∞) (hd' : Memℓp d' ∞) (hK : closure (Set.range d) = closure (Set.range d'))
    (hacc : ∀ z ∈ closure (Set.range d), ∀ r > 0, {i | ‖d i - z‖ < r}.Infinite)
    (hacc' : ∀ z ∈ closure (Set.range d'), ∀ r > 0, {j | ‖d' j - z‖ < r}.Infinite)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ U : H ≃ₗᵢ[ℂ] H',
      ‖(U : H →L[ℂ] H') ∘L diagonalOp b d ∘L (U.symm : H' →L[ℂ] H) - diagonalOp b' d'‖ ≤ ε := by
  have h₁ : ∀ i, {j | ‖d i - d' j‖ ≤ ε}.Infinite := by
    intro i
    have hz : d i ∈ closure (Set.range d') := hK ▸ subset_closure ⟨i, rfl⟩
    refine (hacc' (d i) hz ε hε).mono fun j hj => ?_
    rw [Set.mem_ofPred_eq] at hj ⊢
    rw [norm_sub_rev]
    exact hj.le
  have h₂ : ∀ j, {i | ‖d i - d' j‖ ≤ ε}.Infinite := by
    intro j
    have hz : d' j ∈ closure (Set.range d) := hK.symm ▸ subset_closure ⟨j, rfl⟩
    refine (hacc (d' j) hz ε hε).mono fun i hi => ?_
    rw [Set.mem_ofPred_eq] at hi ⊢
    exact hi.le
  obtain ⟨-, U, -, -, hU⟩ := exists_unitary_norm_conj_diagonalOp_sub_le b b' hd hd' hε.le h₁ h₂
  exact ⟨U, hU⟩

/-- If every value of `d` is taken infinitely often, then every point of the closure of the range
of `d` is a limit of infinitely many terms. -/
theorem infinite_setOf_norm_sub_lt_of_infinite_fiber {d : ι → ℂ}
    (hmul : ∀ i, {i' | d i' = d i}.Infinite) {z : ℂ} (hz : z ∈ closure (Set.range d)) {r : ℝ}
    (hr : 0 < r) : {i | ‖d i - z‖ < r}.Infinite := by
  obtain ⟨_, ⟨i, rfl⟩, hi⟩ := Metric.mem_closure_iff.1 hz r hr
  refine (hmul i).mono fun i' hi' => ?_
  rw [Set.mem_ofPred_eq] at hi' ⊢
  rwa [hi', ← dist_eq_norm, dist_comm]

/-- If a preconnected set `K` has only finitely many points in some ball around `z ∈ K`, then
`K = {z}`: otherwise `z` would be an isolated point of `K`, hence relatively clopen. -/
theorem subset_singleton_of_finite_inter_ball {K : Set ℂ} (hK : IsPreconnected K) {z : ℂ}
    (hz : z ∈ K) {r : ℝ} (hr : 0 < r) (hfin : (K ∩ Metric.ball z r).Finite) : K ⊆ {z} := by
  set S := (K ∩ Metric.ball z r) \ {z}
  have hSc : IsOpen Sᶜ := hfin.sdiff.isClosed.isOpen_compl
  obtain ⟨r', hr', hball⟩ := Metric.isOpen_iff.1 hSc z fun h => h.2 rfl
  set ρ := min r r' / 2 with hρdef
  have hρ : 0 < ρ := by positivity
  have hρr : ρ < r := by have := min_le_left r r'; linarith
  have hρr' : ρ < r' := by have := min_le_right r r'; linarith
  -- near `z` the only point of `K` is `z`
  have hloc : ∀ w ∈ K, dist w z ≤ ρ → w = z := by
    intro w hw hwz
    by_contra hne
    exact hball (Metric.mem_ball.2 (hwz.trans_lt hρr'))
      ⟨⟨hw, Metric.mem_ball.2 (hwz.trans_lt hρr)⟩, hne⟩
  have hsub : K ⊆ Metric.ball z ρ ∪ (Metric.closedBall z ρ)ᶜ := by
    intro w hw
    by_cases hwz : dist w z ≤ ρ
    · left
      rw [hloc w hw hwz]
      exact Metric.mem_ball_self hρ
    · right
      rw [Set.mem_compl_iff, Metric.mem_closedBall]
      exact hwz
  have hdisj : Disjoint (Metric.ball z ρ) (Metric.closedBall z ρ)ᶜ :=
    Set.disjoint_compl_right_iff_subset.2 Metric.ball_subset_closedBall
  have hKb := hK.subset_left_of_subset_union Metric.isOpen_ball
    Metric.isClosed_closedBall.isOpen_compl hdisj hsub ⟨z, hz, Metric.mem_ball_self hρ⟩
  intro w hw
  exact hloc w hw (Metric.mem_ball.1 (hKb hw)).le

/-- **Accumulation.** Let `d` be a family indexed by an infinite type, with preconnected closure
`K` of its range. Then every point of `K` is a limit of infinitely many terms: for `z ∈ K` and
`r > 0`, infinitely many `i` satisfy `‖d i - z‖ < r`. (If `K = {z}`, all terms equal `z`;
otherwise `K` has no isolated points, so `K ∩ B(z, r)` is infinite, and it lies in the closure of
the set of values `d i` in `B(z, r)`.) -/
theorem infinite_setOf_norm_sub_lt [Infinite ι] {d : ι → ℂ}
    (hK : IsPreconnected (closure (Set.range d))) {z : ℂ} (hz : z ∈ closure (Set.range d))
    {r : ℝ} (hr : 0 < r) : {i | ‖d i - z‖ < r}.Infinite := by
  intro hfin
  have hsub : closure (Set.range d) ∩ Metric.ball z r ⊆ d '' {i | ‖d i - z‖ < r} := by
    intro w hw
    have hw' := Metric.isOpen_ball.inter_closure ⟨hw.2, hw.1⟩
    have heq : Metric.ball z r ∩ Set.range d = d '' {i | ‖d i - z‖ < r} := by
      ext y
      simp only [Set.mem_inter_iff, Metric.mem_ball, dist_eq_norm, Set.mem_range,
        Set.mem_image, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨hy, i, rfl⟩
        exact ⟨i, hy, rfl⟩
      · rintro ⟨i, hi, rfl⟩
        exact ⟨hi, i, rfl⟩
    rwa [heq, (hfin.image d).isClosed.closure_eq] at hw'
  have hKz := subset_singleton_of_finite_inter_ball hK hz hr ((hfin.image d).subset hsub)
  have hall : {i | ‖d i - z‖ < r} = Set.univ := by
    refine Set.eq_univ_of_forall fun i => ?_
    have : d i = z := hKz (subset_closure ⟨i, rfl⟩)
    rw [Set.mem_ofPred_eq, this, sub_self, norm_zero]
    exact hr
  rw [hall] at hfin
  exact Set.infinite_univ hfin

/-- **Diagonal operators with the same closure of the diagonal, infinite multiplicity form.** If
the ranges of `d` and `d'` have the same closure and every value of `d` and of `d'` is taken
infinitely often, then `diagonalOp b d` and `diagonalOp b' d'` are approximately unitarily
equivalent. -/
theorem exists_unitary_norm_conj_diagonalOp_sub_le_of_infinite_fiber [Countable ι] [Countable ι']
    (b : HilbertBasis ι ℂ H) (b' : HilbertBasis ι' ℂ H') {d : ι → ℂ} {d' : ι' → ℂ}
    (hd : Memℓp d ∞) (hd' : Memℓp d' ∞) (hK : closure (Set.range d) = closure (Set.range d'))
    (hmul : ∀ i, {i' | d i' = d i}.Infinite) (hmul' : ∀ j, {j' | d' j' = d' j}.Infinite)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ U : H ≃ₗᵢ[ℂ] H',
      ‖(U : H →L[ℂ] H') ∘L diagonalOp b d ∘L (U.symm : H' →L[ℂ] H) - diagonalOp b' d'‖ ≤ ε :=
  exists_unitary_norm_conj_diagonalOp_sub_le_of_closure_eq b b' hd hd' hK
    (fun _ hz _ hr => infinite_setOf_norm_sub_lt_of_infinite_fiber hmul hz hr)
    (fun _ hz _ hr => infinite_setOf_norm_sub_lt_of_infinite_fiber hmul' hz hr) hε

/-- **Diagonal operators with the same connected closure of the diagonal.** For infinite countable
index types, if the ranges of `d` and `d'` have the same preconnected closure, then
`diagonalOp b d` and `diagonalOp b' d'` are approximately unitarily equivalent. -/
theorem exists_unitary_norm_conj_diagonalOp_sub_le_of_isPreconnected [Countable ι]
    [Countable ι'] [Infinite ι] [Infinite ι'] (b : HilbertBasis ι ℂ H)
    (b' : HilbertBasis ι' ℂ H') {d : ι → ℂ} {d' : ι' → ℂ} (hd : Memℓp d ∞) (hd' : Memℓp d' ∞)
    (hK : closure (Set.range d) = closure (Set.range d'))
    (hKc : IsPreconnected (closure (Set.range d))) {ε : ℝ} (hε : 0 < ε) :
    ∃ U : H ≃ₗᵢ[ℂ] H',
      ‖(U : H →L[ℂ] H') ∘L diagonalOp b d ∘L (U.symm : H' →L[ℂ] H) - diagonalOp b' d'‖ ≤ ε :=
  exists_unitary_norm_conj_diagonalOp_sub_le_of_closure_eq b b' hd hd' hK
    (fun _ hz _ hr => infinite_setOf_norm_sub_lt hKc hz hr)
    (fun _ hz _ hr => infinite_setOf_norm_sub_lt (hK ▸ hKc) hz hr) hε

end Equivalence

end TransitiveOperators
