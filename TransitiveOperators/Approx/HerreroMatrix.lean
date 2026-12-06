module

public import TransitiveOperators.Approx.Diagonal
public import TransitiveOperators.Path.Chain

/-!
# Herrero's matrices: nilpotent matrices near diagonal matrices

**Herrero's matrix lemma** (`exists_isNilpotent_norm_sub_diagonalOp_le`, leaf E6 of the plan):
for a connected `K ⊆ ℂ` with `0 ∈ K`, a finite `F ⊆ K` and `η > 0`, there are a nilpotent
operator `Z` on some `EuclideanSpace ℂ (Fin s)` and a family `ν : Fin s → ℂ` with entries in `K`,
taking every value in `F`, such that `‖Z - diag ν‖ ≤ η` in the operator norm of `ℓ²(Fin s)`.
Here `diag ν` is `diagonalOp` for the standard basis.

The lemma is extracted from the finite path lemma of `Path/`. For every `μ ∈ K` the chains of
`Path/Chain.lean` (`isChainEnd_of_mem`) give, for all `ε, δ > 0`, a nilpotent matrix `A` that is
`δ`-close on `ℓ^p` to a block-diagonal matrix `A'` whose blocks are `lam b + E` with `lam b ∈ K`
and `‖E‖ ≤ ε`, one block being the scalar `μ` (`IsModel` in `Path/Model.lean`). Then `A` is
`(δ + ε)`-close to the diagonal matrix of the block values (`IsModel.norm_lpOp_sub_diagonal_le`).
Block sums over the points of `F` (`IsModel.sum`) with `p = 2` and `ε = δ = η / 2` give the
lemma, since on `EuclideanSpace ℂ ι = ℓ²(ι)` the diagonal matrix is the diagonal operator of the
standard basis (`diagonalOp_basisFun`). Compactness of `K` is not needed.
-/

@[expose] public section

noncomputable section

open Matrix WithLp
open scoped ENNReal

namespace TransitiveOperators

section Diagonal

variable {p : ℝ≥0∞} [Fact (1 ≤ p)] {ι β : Type*} [Fintype ι] [DecidableEq ι]

theorem lpOp_diagonal_apply (ν : ι → ℂ) (x : FinLp p ι) (i : ι) :
    lpOp p (diagonal ν) x i = ν i * x i := by
  rw [lpOp_apply_apply]
  simp [diagonal_apply]

omit [Fintype ι] in
theorem isBlockDiag_diagonal_comp (π : ι → β) (lam : β → ℂ) :
    IsBlockDiag π (diagonal fun i => lam (π i)) :=
  fun _ _ hij => diagonal_apply_ne _ fun h => hij (h ▸ rfl)

/-- A block model is close to the diagonal matrix of its block values: `‖A - diag (lam ∘ π)‖` is at
most the error `δ` of the model plus the width `ε` of its blocks. -/
theorem IsModel.norm_lpOp_sub_diagonal_le {K : Set ℂ} {ε δ : ℝ} {A A' : Matrix ι ι ℂ}
    {π : ι → β} {lam : β → ℂ} (h : IsModel p K ε δ A A' π lam) (hε : 0 ≤ ε) :
    ‖lpOp p (A - diagonal fun i => lam (π i))‖ ≤ δ + ε := by
  have hsplit : A - diagonal (fun i => lam (π i)) =
      (A - A') + (A' - diagonal fun i => lam (π i)) := by abel
  rw [hsplit, map_add]
  refine (norm_add_le _ _).trans (add_le_add h.err ?_)
  refine norm_lpOp_le_of_blocks (h.diag.sub (isBlockDiag_diagonal_comp π lam)) hε
    fun b y hy => ?_
  have hy' : lpOp p (A' - diagonal fun i => lam (π i)) y =
      lpOp p (A' - algebraMap ℂ (Matrix ι ι ℂ) (lam b)) y := by
    rw [map_sub, map_sub, _root_.sub_apply, _root_.sub_apply, AlgEquiv.commutes,
      ContinuousLinearMap.algebraMap_apply]
    congr 1
    ext i
    rw [lpOp_diagonal_apply, PiLp.smul_apply, smul_eq_mul]
    by_cases hi : π i = b
    · rw [hi]
    · rw [hy i hi, mul_zero, mul_zero]
  rw [hy']
  exact h.near b y hy

/-- On `EuclideanSpace`, the diagonal operator for the standard basis is the diagonal matrix. -/
theorem diagonalOp_basisFun (ν : ι → ℂ) :
    diagonalOp (EuclideanSpace.basisFun ι ℂ).toHilbertBasis ν = lpOp 2 (diagonal ν) := by
  refine ((eq_diagonalOp_iff _ (Memℓp.all ν)).2 fun i => ?_).symm
  rw [OrthonormalBasis.coe_toHilbertBasis, EuclideanSpace.basisFun_apply]
  ext j
  rw [lpOp_diagonal_apply, PiLp.smul_apply, smul_eq_mul]
  by_cases hj : j = i
  · subst hj
    simp
  · simp [hj]

end Diagonal

/-- **Herrero's matrix lemma.** Let `K ⊆ ℂ` be connected with `0 ∈ K`, let `η > 0`, and let
`F ⊆ K` be finite. There are a nilpotent `Z` on some `EuclideanSpace ℂ (Fin s)` and a diagonal
`ν : Fin s → ℂ` with entries in `K`, taking every value of `F`, such that `‖Z - diag ν‖ ≤ η`.
Compactness of `K` is not needed. -/
theorem exists_isNilpotent_norm_sub_diagonalOp_le {K : Set ℂ} (hK : IsPreconnected K)
    (h0 : (0 : ℂ) ∈ K) {η : ℝ} (hη : 0 < η) {F : Set ℂ} (hF : F.Finite) (hFK : F ⊆ K) :
    ∃ (s : ℕ) (ν : Fin s → ℂ) (Z : EuclideanSpace ℂ (Fin s) →L[ℂ] EuclideanSpace ℂ (Fin s)),
      IsNilpotent Z ∧ (∀ i, ν i ∈ K) ∧ (∀ μ ∈ F, ∃ i, ν i = μ) ∧
        ‖Z - diagonalOp (EuclideanSpace.basisFun (Fin s) ℂ).toHilbertBasis ν‖ ≤ η := by
  classical
  have hε : (0 : ℝ) < η / 2 := by positivity
  -- a model with a coordinate of value `μ` for every `μ ∈ S`
  have hnet : ∀ S : Finset ℂ, (∀ μ ∈ S, μ ∈ K) → ∃ (ι : Type) (_ : Fintype ι)
      (_ : DecidableEq ι) (A A' : Matrix ι ι ℂ) (β : Type) (π : ι → β) (lam : β → ℂ),
      IsModel 2 K (η / 2) (η / 2) A A' π lam ∧ ∀ μ ∈ S, ∃ o, lam (π o) = μ := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro _
      exact ⟨Fin 0, inferInstance, inferInstance, 0, 0, Unit, fun _ => (), fun _ => 0,
        isModel_zero hε.le hε.le h0 _, by simp⟩
    | insert a S _ ih =>
      intro hS
      obtain ⟨ι, _, _, A, A', β, π, lam, hM, heig⟩ :=
        ih fun μ hμ => hS μ (Finset.mem_insert_of_mem hμ)
      obtain ⟨ι₂, _, _, A₂, A₂', β₂, π₂, lam₂, o, hM₂, -, -, hval⟩ :=
        isChainEnd_of_mem (p := 2) hK h0 hε (hS a (Finset.mem_insert_self a S)) (η / 2) hε
      refine ⟨ι ⊕ ι₂, inferInstance, inferInstance, _, _, β ⊕ β₂, _, _, hM.sum hM₂, ?_⟩
      intro μ hμ
      rcases Finset.mem_insert.1 hμ with rfl | hμ
      · exact ⟨Sum.inr o, hval⟩
      · obtain ⟨o', ho'⟩ := heig μ hμ
        exact ⟨Sum.inl o', ho'⟩
  obtain ⟨ι, _, _, A, A', β, π, lam, hM, heig⟩ :=
    hnet hF.toFinset fun μ hμ => hFK ((Set.Finite.mem_toFinset hF).1 hμ)
  set e := Fintype.equivFin ι
  have hU := hM.reindex e
  refine ⟨Fintype.card ι, fun i => lam (π (e.symm i)), lpOp 2 (Matrix.reindex e e A),
    hU.nil.map (lpOp 2), fun i => hM.mem _, fun μ hμ => ?_, ?_⟩
  · obtain ⟨o, ho⟩ := heig μ ((Set.Finite.mem_toFinset hF).2 hμ)
    exact ⟨e o, by simp [ho]⟩
  · rw [diagonalOp_basisFun, ← map_sub]
    calc _ ≤ η / 2 + η / 2 := hU.norm_lpOp_sub_diagonal_le hε.le
      _ = η := by ring

end TransitiveOperators
