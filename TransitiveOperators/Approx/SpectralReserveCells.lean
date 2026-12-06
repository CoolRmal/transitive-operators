module

public import TransitiveOperators.Approx.Diagonal
public import TransitiveOperators.Approx.IndexQuasitriangularModel
public import TransitiveOperators.Approx.Splitting

/-!
# Repeated scalar summands at spectral-cell centers

Adjoining a countable scalar summand for every cell center preserves the spectral cover
and gives each center an infinite-dimensional reducing eigenspace.
-/

@[expose] public section

noncomputable section

open Complex ContinuousLinearMap Set
open scoped ComplexConjugate ENNReal InnerProductSpace lp

namespace TransitiveOperators

/-- The reserve Hilbert space has a countable family of basis vectors for each scalar. -/
abbrev SpectralReserveSpace (ι : Type*) := ℓ²(ι × ℕ, ℂ)

/-- The coordinate basis of the reserve Hilbert space. -/
def spectralReserveBasis (ι : Type*) : HilbertBasis (ι × ℕ) ℂ (SpectralReserveSpace ι) :=
  HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℂ _)

/-- Scalar multiplication by the entry indexed by the first coordinate. -/
def spectralReserveDiagonal {ι : Type*} (a : ι → ℂ) :
    SpectralReserveSpace ι →L[ℂ] SpectralReserveSpace ι :=
  diagonalOp (spectralReserveBasis ι) fun j ↦ a j.1

theorem spectralReserveDiagonal_apply_basis {ι : Type*} [Finite ι] (a : ι → ℂ) (j : ι × ℕ) :
    spectralReserveDiagonal a (spectralReserveBasis ι j) =
      a j.1 • spectralReserveBasis ι j :=
  diagonalOp_apply_basis _ (memℓp_infty_comp_of_finite a Prod.fst) j

/-- The spectrum of a repeated finite diagonal is contained in its set of entries. -/
theorem spectrum_spectralReserveDiagonal_subset_range {ι : Type*} [Finite ι] (a : ι → ℂ) :
    spectrum ℂ (spectralReserveDiagonal a) ⊆ range a := by
  intro z hz
  by_contra hn
  let b := spectralReserveBasis ι
  let d (j : ι × ℕ) := z - a j.1
  let e (j : ι × ℕ) := (z - a j.1)⁻¹
  let B := SpectralReserveSpace ι →L[ℂ] SpectralReserveSpace ι
  have hd : Memℓp d ∞ := memℓp_infty_comp_of_finite (fun i ↦ z - a i) Prod.fst
  have he : Memℓp e ∞ := memℓp_infty_comp_of_finite (fun i ↦ (z - a i)⁻¹) Prod.fst
  have hde : d * e = 1 := by
    funext j
    change (z - a j.1) * (z - a j.1)⁻¹ = 1
    exact mul_inv_cancel₀ (sub_ne_zero.mpr fun h ↦ hn ⟨j.1, h.symm⟩)
  have heq : algebraMap ℂ B z - spectralReserveDiagonal a = diagonalOp b d := by
    change algebraMap ℂ B z - diagonalOp b (fun j : ι × ℕ ↦ a j.1) = diagonalOp b d
    rw [← diagonalOp_const b z, ← diagonalOp_sub b (memℓp_infty_of_norm_le fun _ ↦ le_rfl)
      (memℓp_infty_comp_of_finite a Prod.fst)]
    rfl
  apply (spectrum.notMem_iff.mpr ?_) hz
  rw [heq]
  refine ⟨⟨diagonalOp b d, diagonalOp b e, ?_, ?_⟩, rfl⟩
  · rw [← diagonalOp_mul b hd he, hde, diagonalOp_one]
  · rw [← diagonalOp_mul b he hd, mul_comm e d, hde, diagonalOp_one]

section Blocks

variable {H L : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup L] [InnerProductSpace ℂ L]

/-- Coordinate formula for the orthogonal sum of two operators. -/
theorem hilbertUpperTriangularOp_zero_apply (T : H →L[ℂ] H) (R : L →L[ℂ] L)
    (x : WithLp 2 (H × L)) :
    hilbertUpperTriangularOp T 0 R x = WithLp.toLp 2 (T x.fst, R x.snd) := by
  change WithLp.toLp 2 (T x.fst + 0, R x.snd) = _
  rw [add_zero]

/-- Subtracting two block diagonal operators subtracts their respective blocks. -/
theorem hilbertUpperTriangularOp_zero_sub (A B : H →L[ℂ] H) (C D : L →L[ℂ] L) :
    hilbertUpperTriangularOp A 0 C - hilbertUpperTriangularOp B 0 D =
      hilbertUpperTriangularOp (A - B) 0 (C - D) := by
  apply ContinuousLinearMap.ext
  intro x
  simp only [sub_apply, hilbertUpperTriangularOp_zero_apply]
  rfl

/-- A common norm bound for the diagonal blocks bounds the orthogonal sum. -/
theorem norm_hilbertUpperTriangularOp_zero_le (A : H →L[ℂ] H) (B : L →L[ℂ] L) {M : ℝ}
    (hA : ‖A‖ ≤ M) (hB : ‖B‖ ≤ M) :
    ‖hilbertUpperTriangularOp A 0 B‖ ≤ M := by
  have hM := (norm_nonneg A).trans hA
  apply ContinuousLinearMap.opNorm_le_bound _ hM
  intro x
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hM (norm_nonneg _))).mp
  rw [hilbertUpperTriangularOp_zero_apply, WithLp.prod_norm_sq_eq_of_L2, mul_pow,
    WithLp.prod_norm_sq_eq_of_L2]
  change ‖A x.fst‖ ^ 2 + ‖B x.snd‖ ^ 2 ≤ M ^ 2 * (‖x.fst‖ ^ 2 + ‖x.snd‖ ^ 2)
  have hAx := pow_le_pow_left₀ (norm_nonneg _) (A.le_of_opNorm_le hA x.fst) 2
  have hBx := pow_le_pow_left₀ (norm_nonneg _) (B.le_of_opNorm_le hB x.snd) 2
  rw [mul_add, ← mul_pow, ← mul_pow]
  exact add_le_add hAx hBx

variable [CompleteSpace H] [CompleteSpace L]

/-- The adjoint of an orthogonal sum is the sum of the adjoints. -/
theorem adjoint_hilbertUpperTriangularOp_zero (T : H →L[ℂ] H) (R : L →L[ℂ] L) :
    (hilbertUpperTriangularOp T 0 R).adjoint = hilbertUpperTriangularOp T.adjoint 0 R.adjoint := by
  apply ContinuousLinearMap.ext
  intro x
  apply ext_inner_left ℂ
  intro y
  rw [adjoint_inner_right, hilbertUpperTriangularOp_zero_apply,
    hilbertUpperTriangularOp_zero_apply, WithLp.prod_inner_apply, WithLp.prod_inner_apply]
  change ⟪T y.fst, x.fst⟫_ℂ + ⟪R y.snd, x.snd⟫_ℂ =
    ⟪y.fst, T.adjoint x.fst⟫_ℂ + ⟪y.snd, R.adjoint x.snd⟫_ℂ
  rw [← adjoint_inner_right, ← adjoint_inner_right]

/-- An orthogonal sum has no spectral points outside the spectra of its summands. -/
theorem spectrum_hilbertUpperTriangularOp_zero_subset (T : H →L[ℂ] H) (R : L →L[ℂ] L) :
    spectrum ℂ (hilbertUpperTriangularOp T 0 R) ⊆ spectrum ℂ T ∪ spectrum ℂ R := by
  let e := WithLp.prodContinuousLinearEquiv 2 ℂ H L
  have he : e.symm.conjContinuousAlgEquiv (upperTriangularOp T 0 R) =
      hilbertUpperTriangularOp T 0 R := rfl
  rw [← he, AlgEquiv.spectrum_eq]
  exact spectrum_upperTriangularOp_subset T 0 R

section Basis

variable {κ κ' : Type*}

private def hilbertSumBasisVector (b : HilbertBasis κ ℂ H) (c : HilbertBasis κ' ℂ L) :
    κ ⊕ κ' → WithLp 2 (H × L) :=
  Sum.elim (fun i ↦ WithLp.toLp 2 (b i, 0)) (fun j ↦ WithLp.toLp 2 (0, c j))

omit [CompleteSpace H] [CompleteSpace L] in
private theorem orthonormal_hilbertSumBasisVector (b : HilbertBasis κ ℂ H)
    (c : HilbertBasis κ' ℂ L) : Orthonormal ℂ (hilbertSumBasisVector b c) := by
  classical
  rw [orthonormal_iff_ite]
  have hb := orthonormal_iff_ite.mp b.orthonormal
  have hc := orthonormal_iff_ite.mp c.orthonormal
  rintro (i | i) (j | j)
  · simpa only [hilbertSumBasisVector, Sum.elim_inl, WithLp.prod_inner_apply, WithLp.ofLp_toLp,
      inner_zero_left, add_zero, Sum.inl.injEq] using hb i j
  · simp [hilbertSumBasisVector]
  · simp [hilbertSumBasisVector]
  · simpa only [hilbertSumBasisVector, Sum.elim_inr, WithLp.prod_inner_apply, WithLp.ofLp_toLp,
      inner_zero_left, zero_add, Sum.inr.injEq] using hc i j

omit [CompleteSpace H] [CompleteSpace L] in
private theorem hilbertSumBasisVector_orthogonal_eq_bot (b : HilbertBasis κ ℂ H)
    (c : HilbertBasis κ' ℂ L) :
    (Submodule.span ℂ (range (hilbertSumBasisVector b c)))ᗮ = ⊥ := by
  apply le_antisymm ?_ bot_le
  intro x hx
  rw [Submodule.mem_bot]
  apply WithLp.ofLp_injective 2
  apply Prod.ext
  · change x.fst = 0
    apply b.repr.injective
    ext i
    have h := (Submodule.mem_orthogonal _ _).mp hx _ (Submodule.subset_span
      (mem_range_self (Sum.inl i)))
    rw [b.repr_apply_apply, map_zero]
    simpa [hilbertSumBasisVector] using h
  · change x.snd = 0
    apply c.repr.injective
    ext i
    have h := (Submodule.mem_orthogonal _ _).mp hx _ (Submodule.subset_span
      (mem_range_self (Sum.inr i)))
    rw [c.repr_apply_apply, map_zero]
    simpa [hilbertSumBasisVector] using h

/-- The sum-indexed Hilbert basis for an orthogonal sum. -/
@[no_expose] def hilbertSumBasis (b : HilbertBasis κ ℂ H) (c : HilbertBasis κ' ℂ L) :
    HilbertBasis (κ ⊕ κ') ℂ (WithLp 2 (H × L)) :=
  HilbertBasis.mkOfOrthogonalEqBot (orthonormal_hilbertSumBasisVector b c)
    (hilbertSumBasisVector_orthogonal_eq_bot b c)

@[simp]
theorem hilbertSumBasis_apply_inl (b : HilbertBasis κ ℂ H) (c : HilbertBasis κ' ℂ L) (i : κ) :
    hilbertSumBasis b c (.inl i) = WithLp.toLp 2 (b i, 0) := by
  simp only [hilbertSumBasis, HilbertBasis.coe_mkOfOrthogonalEqBot, hilbertSumBasisVector,
    Sum.elim_inl]

@[simp]
theorem hilbertSumBasis_apply_inr (b : HilbertBasis κ ℂ H) (c : HilbertBasis κ' ℂ L) (j : κ') :
    hilbertSumBasis b c (.inr j) = WithLp.toLp 2 (0, c j) := by
  simp only [hilbertSumBasis, HilbertBasis.coe_mkOfOrthogonalEqBot, hilbertSumBasisVector,
    Sum.elim_inr]

/-- An orthogonal sum of diagonal operators is diagonal in the sum basis. -/
theorem hilbertUpperTriangularOp_diagonalOp_zero (b : HilbertBasis κ ℂ H) (c : HilbertBasis κ' ℂ L)
    {d : κ → ℂ} {e : κ' → ℂ} (hd : Memℓp d ∞) (he : Memℓp e ∞) :
    hilbertUpperTriangularOp (diagonalOp b d) 0 (diagonalOp c e) =
      diagonalOp (hilbertSumBasis b c) (Sum.elim d e) := by
  obtain ⟨M, hM⟩ := memℓp_infty_iff.mp hd
  obtain ⟨N, hN⟩ := memℓp_infty_iff.mp he
  have hsum : Memℓp (Sum.elim d e) ∞ :=
    memℓp_infty_of_norm_le (M := max M N) (by
      rintro (i | j)
      · exact (hM (mem_range_self i)).trans (le_max_left _ _)
      · exact (hN (mem_range_self j)).trans (le_max_right _ _))
  apply (eq_diagonalOp_iff (hilbertSumBasis b c) hsum).mpr
  rintro (i | j)
  · simp [hilbertUpperTriangularOp_zero_apply, diagonalOp_apply_basis b hd,
      ← WithLp.toLp_smul]
  · simp [hilbertUpperTriangularOp_zero_apply, diagonalOp_apply_basis c he,
      ← WithLp.toLp_smul]

end Basis

end Blocks

section Reserves

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {ι : Type*} [Finite ι]

/-- Adding the cell-center reserves preserves a spectral cover by those cells. -/
theorem spectrum_hilbertUpperTriangularOp_spectralReserve_subset
    (C : ι → Set ℂ) (a : ι → ℂ) (T : H →L[ℂ] H) (ha : ∀ i, a i ∈ C i)
    (hT : spectrum ℂ T ⊆ ⋃ i, C i) :
    spectrum ℂ (hilbertUpperTriangularOp T 0 (spectralReserveDiagonal a)) ⊆ ⋃ i, C i := by
  intro z hz
  rcases spectrum_hilbertUpperTriangularOp_zero_subset T _ hz with hz | hz
  · exact hT hz
  · obtain ⟨i, rfl⟩ := spectrum_spectralReserveDiagonal_subset_range a hz
    exact mem_iUnion.mpr ⟨i, ha i⟩

/-- Every reserve center is an eigenvalue with an infinite-dimensional reducing eigenspace
in the enlarged operator. -/
theorem exists_hasReducingKernel_hilbertUpperTriangularOp_spectralReserve
    (T : H →L[ℂ] H) (a : ι → ℂ) (i : ι) :
    ∃ K : Submodule ℂ (WithLp 2 (H × SpectralReserveSpace ι)),
      HasReducingKernel (hilbertUpperTriangularOp T 0 (spectralReserveDiagonal a) -
        algebraMap ℂ _ (a i)) K := by
  let E := WithLp 2 (H × SpectralReserveSpace ι)
  let R := spectralReserveDiagonal a
  let U : E →L[ℂ] E := hilbertUpperTriangularOp T 0 R
  let B := U - algebraMap ℂ (E →L[ℂ] E) (a i)
  let K := B.ker ⊓ B.adjoint.ker
  let f (n : ℕ) : E := WithLp.toLp 2 (0, spectralReserveBasis ι (i, n))
  have hb : Orthonormal ℂ (fun n : ℕ ↦ spectralReserveBasis ι (i, n)) :=
    (spectralReserveBasis ι).orthonormal.comp (i, ·) (fun _ _ h ↦ congrArg Prod.snd h)
  have hf : Orthonormal ℂ f := by
    rw [orthonormal_iff_ite] at hb ⊢
    intro m n
    change ⟪(WithLp.toLp 2 ((0 : H), spectralReserveBasis ι (i, m)) : E),
      WithLp.toLp 2 (0, spectralReserveBasis ι (i, n))⟫_ℂ = _
    rw [WithLp.prod_inner_apply, WithLp.ofLp_toLp, WithLp.ofLp_toLp]
    simpa only [inner_zero_left, zero_add] using hb m n
  have hR (n : ℕ) : R (spectralReserveBasis ι (i, n)) = a i • spectralReserveBasis ι (i, n) :=
    spectralReserveDiagonal_apply_basis a (i, n)
  have hRa (n : ℕ) :
      R.adjoint (spectralReserveBasis ι (i, n)) = conj (a i) • spectralReserveBasis ι (i, n) := by
    let d (j : ι × ℕ) := a j.1
    have hd : Memℓp d ∞ := memℓp_infty_comp_of_finite a Prod.fst
    change (diagonalOp (spectralReserveBasis ι) d).adjoint (spectralReserveBasis ι (i, n)) = _
    rw [adjoint_diagonalOp _ hd, diagonalOp_apply_basis _ hd.star_mem]
    rfl
  have hU (n : ℕ) : U (f n) = a i • f n := by
    change hilbertUpperTriangularOp T 0 R (f n) = _
    rw [hilbertUpperTriangularOp_zero_apply]
    change WithLp.toLp 2 (T 0, R (spectralReserveBasis ι (i, n))) = _
    rw [map_zero, hR]
    exact congrArg (WithLp.toLp 2) (show (0, a i • spectralReserveBasis ι (i, n)) =
      a i • (0, spectralReserveBasis ι (i, n)) by simp)
  have hUa (n : ℕ) : U.adjoint (f n) = conj (a i) • f n := by
    change (hilbertUpperTriangularOp T 0 R).adjoint (f n) = _
    rw [adjoint_hilbertUpperTriangularOp_zero, hilbertUpperTriangularOp_zero_apply]
    change WithLp.toLp 2 (T.adjoint 0, R.adjoint (spectralReserveBasis ι (i, n))) = _
    rw [map_zero, hRa]
    exact congrArg (WithLp.toLp 2) (show (0, conj (a i) • spectralReserveBasis ι (i, n)) =
      conj (a i) • (0, spectralReserveBasis ι (i, n)) by simp)
  have hmem (n : ℕ) : f n ∈ K := by
    refine ⟨?_, ?_⟩
    · change B (f n) = 0
      simp only [B, sub_apply, ContinuousLinearMap.algebraMap_apply, hU n, sub_self]
    · change B.adjoint (f n) = 0
      simp only [B, adjoint_sub_algebraMap, sub_apply, ContinuousLinearMap.algebraMap_apply,
        hUa n, sub_self]
  refine ⟨K, ?_, not_finiteDimensional_of_orthonormal hf hmem, fun x hx ↦ hx⟩
  exact B.isClosed_ker.inter B.adjoint.isClosed_ker

end Reserves

end TransitiveOperators
