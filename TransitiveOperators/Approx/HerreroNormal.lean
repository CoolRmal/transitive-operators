module

public import TransitiveOperators.Approx.HerreroMatrix
public import TransitiveOperators.Basic.Hilbert

/-!
# Herrero's theorem for diagonal operators

Let `H` be a separable infinite-dimensional complex Hilbert space. A diagonal operator
`diagonalOp b d` whose diagonal `d` has connected closure `K` of its range, with `0 ∈ K`, is a norm
limit of nilpotent operators (`diagonalOp_mem_closure_isNilpotent`, leaf E6' of the plan). This is
Herrero's theorem on normal operators in the closure of the nilpotents, for diagonal operators;
no spectral theorem is used.

Proof. Fix `η > 0` and a finite `η`-net `F ⊆ K`. Herrero's matrix lemma
(`exists_isNilpotent_norm_sub_diagonalOp_le`) gives a nilpotent matrix `Z` and a diagonal matrix
`diag ν`, with entries in `K` taking every value in `F`, such that `‖Z - diag ν‖ ≤ η`. Along a
Hilbert basis indexed by `Fin s × ℕ`, `H` is an orthogonal sum of copies of `ℂ^s`; the
ampliation `Z^{(∞)} = Z ⊕ Z ⊕ ⋯` is nilpotent and `η`-close to `diag(ν)^{(∞)}`, the diagonal
operator in which every `ν k` is repeated infinitely often. Every point of `K` is a limit of
infinitely many terms `d i` (`infinite_setOf_norm_sub_lt`), so the diagonals of `diagonalOp b d`
and `diag(ν)^{(∞)}` can be matched up to `η` with infinite multiplicities, and by back and forth
(`exists_unitary_norm_conj_diagonalOp_sub_le`) some unitary `U` satisfies
`‖U (diagonalOp b d) U⁻¹ - diag(ν)^{(∞)}‖ ≤ η`. Hence the nilpotent `U⁻¹ Z^{(∞)} U` is
`2η`-close to `diagonalOp b d`.

## Main definitions and results

* `ampCopy c n`: for a Hilbert basis `c` indexed by `κ × ℕ` with `κ` finite, the isometry
  `EuclideanSpace ℂ κ → H`, `v ↦ ∑ i, v i • c (i, n)`; `H` is the Hilbert sum of these copies
  (`isHilbertSum_ampCopy`), which identifies `H` with `ℓ²(ℕ, EuclideanSpace ℂ κ)` (`ampEquiv`).
* `ampliation c X`: the operator acting as `X` on every copy. It is multiplicative
  (`ampliation_mul`, `ampliation_pow`), preserves nilpotency (`isNilpotent_ampliation`), has norm
  `‖X‖` (`norm_ampliation`), and maps `diag ν` to the diagonal operator of `ν ∘ Prod.fst`
  (`ampliation_diagonalOp`).
* `unitary_conj_mem_closure_isNilpotent`: the closure of the nilpotents is unitarily invariant.
* `diagonalOp_mem_closure_isNilpotent`: Herrero's theorem for diagonal operators.
-/

@[expose] public section

noncomputable section

open scoped ENNReal InnerProductSpace

namespace TransitiveOperators

variable {H H' : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [NormedAddCommGroup H']
  [InnerProductSpace ℂ H']

/-! ### Ampliations -/

section Ampliation

variable {κ : Type*} [Fintype κ] (c : HilbertBasis (κ × ℕ) ℂ H)

/-- The `n`-th copy of `EuclideanSpace ℂ κ` in `H`: the isometry `v ↦ ∑ i, v i • c (i, n)`. -/
def ampCopy (n : ℕ) : EuclideanSpace ℂ κ →ₗᵢ[ℂ] H :=
  LinearMap.isometryOfInner
    { toFun := fun v => ∑ i, v i • c (i, n)
      map_add' := fun v w => by
        simp only [PiLp.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun a v => by
        simp only [PiLp.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum, RingHom.id_apply] }
    fun v w => by
      have horth : Orthonormal ℂ fun i : κ => c (i, n) :=
        c.orthonormal.comp _ fun i j h => (Prod.ext_iff.1 h).1
      change ⟪∑ i, v i • c (i, n), ∑ i, w i • c (i, n)⟫_ℂ = ⟪v, w⟫_ℂ
      rw [horth.inner_sum, PiLp.inner_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [RCLike.inner_apply, mul_comm]

theorem ampCopy_apply (n : ℕ) (v : EuclideanSpace ℂ κ) : ampCopy c n v = ∑ i, v i • c (i, n) :=
  rfl

theorem ampCopy_single [DecidableEq κ] (n : ℕ) (i : κ) :
    ampCopy c n (EuclideanSpace.single i 1) = c (i, n) := by
  rw [ampCopy_apply, Finset.sum_eq_single i (fun j _ hj => by simp [hj]) (by simp)]
  simp

/-- The copies of `EuclideanSpace ℂ κ` are pairwise orthogonal. -/
theorem orthogonalFamily_ampCopy :
    OrthogonalFamily ℂ (fun _ : ℕ => EuclideanSpace ℂ κ) (ampCopy c) := by
  intro n m hnm v w
  rw [ampCopy_apply, ampCopy_apply, sum_inner]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [inner_sum]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [inner_smul_left, inner_smul_right,
    c.orthonormal.inner_eq_zero fun h => hnm (Prod.ext_iff.1 h).2, mul_zero, mul_zero]

/-- `H` is the Hilbert sum of the copies of `EuclideanSpace ℂ κ`. -/
theorem isHilbertSum_ampCopy [CompleteSpace H] :
    IsHilbertSum ℂ (fun _ : ℕ => EuclideanSpace ℂ κ) (ampCopy c) := by
  classical
  refine IsHilbertSum.mk (orthogonalFamily_ampCopy c) ?_
  rw [← c.dense_span]
  refine Submodule.topologicalClosure_mono (Submodule.span_le.2 ?_)
  rintro _ ⟨⟨i, n⟩, rfl⟩
  exact Submodule.mem_iSup_of_mem n (LinearMap.mem_range.2 ⟨_, ampCopy_single c n i⟩)

/-- The identification of `H` with `ℓ²(ℕ, EuclideanSpace ℂ κ)` given by the copies. -/
def ampEquiv [CompleteSpace H] : H ≃ₗᵢ[ℂ] lp (fun _ : ℕ => EuclideanSpace ℂ κ) 2 :=
  (isHilbertSum_ampCopy c).linearIsometryEquiv

theorem ampEquiv_symm_single [CompleteSpace H] (n : ℕ) (v : EuclideanSpace ℂ κ) :
    (ampEquiv c).symm (lp.single 2 n v) = ampCopy c n v :=
  (isHilbertSum_ampCopy c).linearIsometryEquiv_symm_apply_single v

theorem ampEquiv_ampCopy [CompleteSpace H] (n : ℕ) (v : EuclideanSpace ℂ κ) :
    ampEquiv c (ampCopy c n v) = lp.single 2 n v := by
  rw [← ampEquiv_symm_single, LinearIsometryEquiv.apply_symm_apply]

theorem bddAbove_range_const_norm {X : Type*} [Norm X] (x : X) :
    BddAbove (Set.range fun _ : ℕ => ‖x‖) :=
  ⟨‖x‖, by rintro _ ⟨_, rfl⟩; exact le_rfl⟩

/-- **The ampliation** `X^{(∞)} = X ⊕ X ⊕ ⋯` of an operator `X` on `EuclideanSpace ℂ κ`, acting on
every copy `ampCopy c n` as `X`. -/
def ampliation [CompleteSpace H] (X : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) : H →L[ℂ] H :=
  ((ampEquiv c).symm : lp (fun _ : ℕ => EuclideanSpace ℂ κ) 2 →L[ℂ] H) ∘L
    lpMapCLM 2 (fun _ => X) (bddAbove_range_const_norm X) ∘L
      (ampEquiv c : H →L[ℂ] lp (fun _ : ℕ => EuclideanSpace ℂ κ) 2)

variable [CompleteSpace H]

theorem ampliation_ampCopy (X : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) (n : ℕ)
    (v : EuclideanSpace ℂ κ) : ampliation c X (ampCopy c n v) = ampCopy c n (X v) := by
  change (ampEquiv c).symm (lpMapCLM 2 (fun _ => X) (bddAbove_range_const_norm X)
    (ampEquiv c (ampCopy c n v))) = _
  rw [ampEquiv_ampCopy, lpMapCLM_single, ampEquiv_symm_single]

omit [CompleteSpace H] in
/-- Operators on `H` agreeing on all copies are equal. -/
theorem ext_ampCopy {E : Type*} [TopologicalSpace E] [AddCommMonoid E] [Module ℂ E] [T2Space E]
    {S T : H →L[ℂ] E} (h : ∀ n v, S (ampCopy c n v) = T (ampCopy c n v)) : S = T := by
  classical
  refine ext_hilbertBasis c fun ⟨i, n⟩ => ?_
  rw [← ampCopy_single c n i]
  exact h n _

theorem ampliation_mul (X Y : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) :
    ampliation c (X * Y) = ampliation c X * ampliation c Y :=
  ext_ampCopy c fun n v => by
    rw [mul_apply_eq_comp, ampliation_ampCopy, ampliation_ampCopy, ampliation_ampCopy,
      mul_apply_eq_comp]

theorem ampliation_one : ampliation c (1 : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) = 1 :=
  ext_ampCopy c fun n v => by rw [ampliation_ampCopy, one_apply_eq_self, one_apply_eq_self]

theorem ampliation_sub (X Y : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) :
    ampliation c (X - Y) = ampliation c X - ampliation c Y :=
  ext_ampCopy c fun n v => by
    rw [_root_.sub_apply, ampliation_ampCopy, ampliation_ampCopy, ampliation_ampCopy,
      _root_.sub_apply, map_sub]

theorem ampliation_pow (X : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) (k : ℕ) :
    ampliation c (X ^ k) = ampliation c X ^ k := by
  induction k with
  | zero => rw [pow_zero, pow_zero, ampliation_one]
  | succ k ih => rw [pow_succ, ampliation_mul, ih, pow_succ]

theorem ampliation_zero : ampliation c (0 : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) = 0 := by
  have := ampliation_sub c 0 0
  rwa [sub_zero, sub_self] at this

/-- If `X ^ k = 0` then `(X^{(∞)}) ^ k = 0`. -/
theorem ampliation_pow_eq_zero {X : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ} {k : ℕ}
    (hk : X ^ k = 0) : ampliation c X ^ k = 0 := by
  rw [← ampliation_pow, hk, ampliation_zero]

/-- The ampliation of a nilpotent is nilpotent. -/
theorem isNilpotent_ampliation {X : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ}
    (hX : IsNilpotent X) : IsNilpotent (ampliation c X) := by
  obtain ⟨k, hk⟩ := hX
  exact ⟨k, ampliation_pow_eq_zero c hk⟩

/-- `‖X^{(∞)}‖ ≤ ‖X‖`: the norm of a block-diagonal operator with equal blocks is at most the norm
of the block. -/
theorem norm_ampliation_le (X : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) :
    ‖ampliation c X‖ ≤ ‖X‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x => ?_
  change ‖(ampEquiv c).symm (lpMapCLM 2 (fun _ => X) (bddAbove_range_const_norm X)
    (ampEquiv c x))‖ ≤ _
  rw [LinearIsometryEquiv.norm_map, ← (ampEquiv c).norm_map x]
  exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right
    (norm_lpMapCLM_le _ (norm_nonneg X) fun _ => le_rfl) (norm_nonneg _))

/-- `‖X^{(∞)}‖ = ‖X‖`: the norm of a block-diagonal operator with equal blocks is the norm of the
block. -/
theorem norm_ampliation (X : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) :
    ‖ampliation c X‖ = ‖X‖ := by
  refine le_antisymm (norm_ampliation_le c X)
    (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v => ?_)
  rw [← (ampCopy c 0).norm_map (X v), ← ampliation_ampCopy, ← (ampCopy c 0).norm_map v]
  exact (ampliation c X).le_opNorm _

/-- The ampliation of a diagonal matrix is the diagonal operator with every eigenvalue repeated
along `ℕ`. -/
theorem ampliation_diagonalOp [DecidableEq κ] (ν : κ → ℂ) :
    ampliation c (diagonalOp (EuclideanSpace.basisFun κ ℂ).toHilbertBasis ν) =
      diagonalOp c fun j => ν j.1 := by
  refine (eq_diagonalOp_iff c (memℓp_infty_comp_of_finite ν Prod.fst)).2 fun ⟨i, n⟩ => ?_
  have h1 := diagonalOp_apply_basis (EuclideanSpace.basisFun κ ℂ).toHilbertBasis (Memℓp.all ν) i
  rw [OrthonormalBasis.coe_toHilbertBasis, EuclideanSpace.basisFun_apply] at h1
  rw [← ampCopy_single c n i, ampliation_ampCopy, h1, map_smul]

end Ampliation

/-! ### Unitary conjugation and the closure of the nilpotents -/

section Conj

/-- Conjugation by a unitary does not increase norms. -/
theorem norm_unitary_conj_le (U : H ≃ₗᵢ[ℂ] H') (A : H →L[ℂ] H) :
    ‖(U : H →L[ℂ] H') ∘L A ∘L (U.symm : H' →L[ℂ] H)‖ ≤ ‖A‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x => ?_
  change ‖U (A (U.symm x))‖ ≤ _
  rw [LinearIsometryEquiv.norm_map, ← U.symm.norm_map x]
  exact A.le_opNorm _

/-- Conjugation by a unitary preserves nilpotency. -/
theorem isNilpotent_unitary_conj (U : H ≃ₗᵢ[ℂ] H') {A : H →L[ℂ] H} (hA : IsNilpotent A) :
    IsNilpotent ((U : H →L[ℂ] H') ∘L A ∘L (U.symm : H' →L[ℂ] H)) :=
  hA.map U.toContinuousLinearEquiv.conjContinuousAlgEquiv

/-- **The closure of the nilpotents is unitarily invariant.** -/
theorem unitary_conj_mem_closure_isNilpotent (U : H ≃ₗᵢ[ℂ] H') {A : H →L[ℂ] H}
    (hA : A ∈ closure {N : H →L[ℂ] H | IsNilpotent N}) :
    (U : H →L[ℂ] H') ∘L A ∘L (U.symm : H' →L[ℂ] H) ∈
      closure {N : H' →L[ℂ] H' | IsNilpotent N} :=
  map_mem_closure (f := fun A => (U : H →L[ℂ] H') ∘L A ∘L (U.symm : H' →L[ℂ] H))
    U.toContinuousLinearEquiv.conjContinuousAlgEquiv.continuous hA
    fun _ hN => isNilpotent_unitary_conj U hN

end Conj

/-! ### Herrero's theorem for diagonal operators -/

/-- **Herrero's theorem for diagonal operators.** Let `H` be a separable infinite-dimensional
Hilbert space, `b` a Hilbert basis of `H` and `d` a bounded family such that the closure `K` of
its range is connected (`IsPreconnected`; with `0 ∈ K` this is `IsConnected`) and contains `0`.
Then the diagonal operator `diagonalOp b d` is a norm limit of nilpotent operators.

Given `η > 0`, take a finite `η`-net `F ⊆ K`, and by Herrero's matrix lemma a nilpotent `Z` with
`‖Z - diag ν‖ ≤ η`, `ν` with entries in `K` taking all values in `F`. Its ampliation `Z^{(∞)}`
(along a Hilbert basis indexed by `Fin s × ℕ`) is nilpotent and `η`-close to the diagonal operator
`diag(ν)^{(∞)}`, which is unitarily `η`-close to `diagonalOp b d` by back and forth: every point of
`K` is a limit of infinitely many terms of `d` (`infinite_setOf_norm_sub_lt`). -/
theorem diagonalOp_mem_closure_isNilpotent [CompleteSpace H] [TopologicalSpace.SeparableSpace H]
    (hH : ¬ FiniteDimensional ℂ H) {ι : Type*} (b : HilbertBasis ι ℂ H) {d : ι → ℂ}
    (hd : Memℓp d ∞) (hK : IsPreconnected (closure (Set.range d)))
    (h0 : (0 : ℂ) ∈ closure (Set.range d)) :
    diagonalOp b d ∈ closure {N : H →L[ℂ] H | IsNilpotent N} := by
  have := countable_of_hilbertBasis b
  have := infinite_of_hilbertBasis hH b
  have hKc : IsCompact (closure (Set.range d)) := by
    obtain ⟨M, hM⟩ := memℓp_infty_iff.1 hd
    refine Metric.isCompact_of_isClosed_isBounded isClosed_closure
      (Bornology.IsBounded.closure ?_)
    rw [isBounded_iff_forall_norm_le]
    exact ⟨M, by rintro _ ⟨i, rfl⟩; exact hM ⟨i, rfl⟩⟩
  rw [Metric.mem_closure_iff]
  intro ε hε
  have hη : 0 < ε / 3 := by positivity
  obtain ⟨T, hTK, hTfin, hcover⟩ := hKc.finite_cover_balls hη
  obtain ⟨s, ν, Z, hZ, hνK, hTν, hZν⟩ :=
    exists_isNilpotent_norm_sub_diagonalOp_le hK h0 hη hTfin hTK
  have hcov : ∀ w ∈ closure (Set.range d), ∃ k, ‖w - ν k‖ < ε / 3 := by
    intro w hw
    obtain ⟨t, ht, hwt⟩ : ∃ t ∈ T, w ∈ Metric.ball t (ε / 3) := by simpa using hcover hw
    obtain ⟨k, rfl⟩ := hTν t ht
    exact ⟨k, by rwa [Metric.mem_ball, dist_eq_norm] at hwt⟩
  have : Nonempty (Fin s) := ⟨(hcov 0 h0).choose⟩
  -- a Hilbert basis indexed by `Fin s × ℕ`
  obtain ⟨_⟩ := nonempty_denumerable ι
  obtain ⟨_⟩ := nonempty_denumerable (Fin s × ℕ)
  set c := b.reindex ((Denumerable.eqv ι).trans (Denumerable.eqv (Fin s × ℕ)).symm)
  -- the matching conditions for back and forth
  have h₁ : ∀ i, {j : Fin s × ℕ | ‖d i - ν j.1‖ ≤ ε / 3}.Infinite := by
    intro i
    obtain ⟨k, hk⟩ := hcov (d i) (subset_closure ⟨i, rfl⟩)
    refine (Set.infinite_range_of_injective (f := fun n : ℕ => (k, n))
      fun n m h => (Prod.ext_iff.1 h).2).mono ?_
    rintro _ ⟨n, rfl⟩
    exact hk.le
  have h₂ : ∀ j : Fin s × ℕ, {i | ‖d i - ν j.1‖ ≤ ε / 3}.Infinite := by
    intro j
    refine (infinite_setOf_norm_sub_lt hK (hνK j.1) hη).mono fun i hi => ?_
    rw [Set.mem_ofPred_eq] at hi ⊢
    exact hi.le
  obtain ⟨-, U, -, -, hU⟩ := exists_unitary_norm_conj_diagonalOp_sub_le b c hd
    (memℓp_infty_comp_of_finite ν Prod.fst) hη.le h₁ h₂
  -- the nilpotent approximant
  refine ⟨(U.symm : H →L[ℂ] H) ∘L ampliation c Z ∘L (U.symm.symm : H →L[ℂ] H),
    isNilpotent_unitary_conj U.symm (isNilpotent_ampliation c hZ), ?_⟩
  have hamp : ‖(diagonalOp c fun j => ν j.1) - ampliation c Z‖ ≤ ε / 3 := by
    rw [norm_sub_rev, ← ampliation_diagonalOp, ← ampliation_sub]
    exact (norm_ampliation_le c _).trans hZν
  have hconj : diagonalOp b d - (U.symm : H →L[ℂ] H) ∘L ampliation c Z ∘L
      (U.symm.symm : H →L[ℂ] H) = (U.symm : H →L[ℂ] H) ∘L ((U : H →L[ℂ] H) ∘L diagonalOp b d ∘L
        (U.symm : H →L[ℂ] H) - ampliation c Z) ∘L (U.symm.symm : H →L[ℂ] H) := by
    ext x
    simp
  rw [dist_eq_norm, hconj]
  calc _ ≤ ‖(U : H →L[ℂ] H) ∘L diagonalOp b d ∘L (U.symm : H →L[ℂ] H) - ampliation c Z‖ :=
        norm_unitary_conj_le U.symm _
    _ ≤ ‖(U : H →L[ℂ] H) ∘L diagonalOp b d ∘L (U.symm : H →L[ℂ] H) -
          diagonalOp c fun j => ν j.1‖ + ‖(diagonalOp c fun j => ν j.1) - ampliation c Z‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ ε / 3 + ε / 3 := add_le_add hU hamp
    _ < ε := by linarith

/-- Herrero's theorem for an operator given by its eigenvector equations `T (b i) = d i • b i` in a
Hilbert basis `b`. -/
theorem mem_closure_isNilpotent_of_apply_basis [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] (hH : ¬ FiniteDimensional ℂ H) {ι : Type*}
    (b : HilbertBasis ι ℂ H) {d : ι → ℂ} (hd : Memℓp d ∞)
    (hK : IsPreconnected (closure (Set.range d))) (h0 : (0 : ℂ) ∈ closure (Set.range d))
    {T : H →L[ℂ] H} (hT : ∀ i, T (b i) = d i • b i) :
    T ∈ closure {N : H →L[ℂ] H | IsNilpotent N} := by
  rw [(eq_diagonalOp_iff b hd).2 hT]
  exact diagonalOp_mem_closure_isNilpotent hH b hd hK h0

end TransitiveOperators
