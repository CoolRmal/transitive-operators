module

public import TransitiveOperators.Path.Chain
public import TransitiveOperators.Path.ExpBound

/-!
# Block models, and chains ending at finitely many points in block form

`IsBlockModel p K ε A' π lam` is the model half of `IsModel`: `A'` is block diagonal for the
fibers of `π`, and on the block `π⁻¹{b}` it is `lam b + E` with `lam b ∈ K` and `‖E‖ ≤ ε`. Besides
the norm bound `‖A'‖ ≤ R + ε` (`IsBlockModel.norm_le`), the blocks control the exponential:
`‖e^{cA'}‖ ≤ M e^{|c| ε}` if `|e^{cz}| ≤ M` on `K` (`IsBlockModel.norm_exp_smul_le`), since on the
block of `b` we have `e^{cA'} = e^{c lam b} e^{cE}`.

`exists_blockForm` is the form of the chain construction of §6 used by the finite power lemma of
§10: for distinct points `ν_j` (`j ∈ τ`) of a connected `K ∋ 0` and every `δ > 0` there is a
nilpotent `A` on `ℓ^p(τ ⊕ Fin N)` that is `δ`-close to `diag(ν) ⊕ D`, with `D` a block model in
`K`. It sums chain models (`isChainEnd_of_mem`, `IsModel.sum`) and puts their special coordinates
first; since each of them is a block of its own, the model is exactly `diag(ν) ⊕ D`.
`exists_blockForm_exp` takes `K = {|z| ≤ R, μ Im z ≥ -1}`, on which `|e^{iμz}| ≤ e`.
-/

@[expose] public section

noncomputable section

open Matrix WithLp
open scoped ENNReal

namespace TransitiveOperators

/-- **Block models**: `A'` is block diagonal for the fibers of `π`, and on the block `π⁻¹{b}` it is
`lam b + E` with `lam b ∈ K` and `‖E‖ ≤ ε`. -/
structure IsBlockModel (p : ℝ≥0∞) [Fact (1 ≤ p)] (K : Set ℂ) (ε : ℝ) {ι β : Type*} [Fintype ι]
    [DecidableEq ι] (A' : Matrix ι ι ℂ) (π : ι → β) (lam : β → ℂ) : Prop where
  diag : IsBlockDiag π A'
  mem : ∀ b, lam b ∈ K
  near : ∀ b (y : FinLp p ι), (∀ i, π i ≠ b → y i = 0) →
    ‖lpOp p (A' - algebraMap ℂ (Matrix ι ι ℂ) (lam b)) y‖ ≤ ε * ‖y‖

/-- Operators on a finite `ℓ^p` space form a complete space (stated as an instance because the
general instance search for it is slow). -/
instance completeSpace_finLp_clm (p : ℝ≥0∞) [Fact (1 ≤ p)] (ι : Type*) [Fintype ι] :
    CompleteSpace (FinLp p ι →L[ℂ] FinLp p ι) :=
  FiniteDimensional.completeSpace ℂ _

variable {p : ℝ≥0∞} [Fact (1 ≤ p)] {K : Set ℂ} {ε : ℝ} {ι β : Type*} [Fintype ι] [DecidableEq ι]
  {A' : Matrix ι ι ℂ} {π : ι → β} {lam : β → ℂ}

theorem IsModel.isBlockModel {δ : ℝ} {A : Matrix ι ι ℂ} (h : IsModel p K ε δ A A' π lam) :
    IsBlockModel p K ε A' π lam :=
  ⟨h.diag, h.mem, h.near⟩

namespace IsBlockModel

/-- A block model is a model of the zero matrix, with error `‖A'‖`. -/
theorem isModel_zero (h : IsBlockModel p K ε A' π lam) :
    IsModel p K ε ‖lpOp p ((0 : Matrix ι ι ℂ) - A')‖ 0 A' π lam where
  nil := IsNilpotent.zero
  err := le_rfl
  diag := h.diag
  mem := h.mem
  near := h.near

/-- The model is bounded by `R + ε` if `K` lies in the disc of radius `R`. -/
theorem norm_le (h : IsBlockModel p K ε A' π lam) {R : ℝ} (hR : ∀ z ∈ K, ‖z‖ ≤ R)
    (hRε : 0 ≤ R + ε) : ‖lpOp p A'‖ ≤ R + ε :=
  h.isModel_zero.norm_model_le hR hRε

/-- **The exponential of a block model.** If `|e^{cz}| ≤ M` on `K`, then
`‖e^{cA'}‖ ≤ M e^{|c| ε}`: on the block of `b`, `e^{cA'} = e^{c lam b} e^{c(A' - lam b)}`, and the
powers of `A' - lam b` shrink like `ε^k` there. -/
theorem norm_exp_smul_le (h : IsBlockModel p K ε A' π lam) (hε : 0 ≤ ε) (c : ℂ) {M : ℝ}
    (hM0 : 0 ≤ M) (hM : ∀ z ∈ K, ‖Complex.exp (c * z)‖ ≤ M) :
    ‖NormedSpace.exp (c • lpOp p A')‖ ≤ M * Real.exp (‖c‖ * ε) := by
  have hC : 0 ≤ M * Real.exp (‖c‖ * ε) := by positivity
  refine ContinuousLinearMap.opNorm_le_bound _ hC fun x => norm_le_mul_of_blocks π hC fun b => ?_
  have h1 : Commute (coordProj p (π ⁻¹' {b})) (c • lpOp p A') := by
    show _ * _ = _ * _
    ext1 y
    rw [mul_apply_eq_comp, mul_apply_eq_comp, smul_apply, smul_apply, map_smul,
      h.diag.coordProj_lpOp b]
  have hcomm : Commute (coordProj p (π ⁻¹' {b})) (NormedSpace.exp (c • lpOp p A')) :=
    h1.exp_right
  rw [← mul_apply_eq_comp, hcomm.eq, mul_apply_eq_comp,
    exp_smul_eq_smul_exp_smul_sub c (lam b) (lpOp p A'), smul_apply, norm_smul]
  have hy := coordProj_apply_eq_zero (p := p) π b x
  calc ‖Complex.exp (c * lam b)‖ *
        ‖NormedSpace.exp (c • (lpOp p A' - algebraMap ℂ _ (lam b))) (coordProj p (π ⁻¹' {b}) x)‖
      ≤ M * (Real.exp (‖c‖ * ε) * ‖coordProj p (π ⁻¹' {b}) x‖) := by
        gcongr
        · exact hM _ (h.mem b)
        · exact norm_exp_smul_apply_le _ c _ fun k => h.isModel_zero.norm_pow_apply_le hε b k hy
    _ = M * Real.exp (‖c‖ * ε) * ‖coordProj p (π ⁻¹' {b}) x‖ := by ring

/-- The lower right block of a block model `X ⊕ Y` is a block model. -/
theorem fromBlocks_right {κ : Type*} [Fintype κ] [DecidableEq κ] {X : Matrix κ κ ℂ}
    {Y : Matrix ι ι ℂ} {π : κ ⊕ ι → β} (h : IsBlockModel p K ε (fromBlocks X 0 0 Y) π lam) :
    IsBlockModel p K ε Y (π ∘ Sum.inr) lam where
  diag i j hij := h.diag (Sum.inr i) (Sum.inr j) hij
  mem := h.mem
  near b y hy := by
    let y' : FinLp p (κ ⊕ ι) := toLp p (Sum.elim 0 (ofLp y))
    have hyl : ∀ i, y' (Sum.inl i) = 0 := fun i => rfl
    have hyr : rightPart y' = y := rfl
    have hy' : ∀ i, π i ≠ b → y' i = 0 := by
      rintro (i | i) hi
      · rfl
      · exact hy i hi
    have := h.near b y' hy'
    rwa [fromBlocks_sub_algebraMap, norm_lpOp_fromBlocks_apply_inr _ _ _ hyl, hyr,
      ← norm_rightPart y' hyl, hyr] at this

end IsBlockModel

/-- **Chains ending at finitely many points, in block form.** For distinct points `ν_j`, `j ∈ τ`,
of a connected `K ∋ 0`, and `ε, δ > 0`, there is a nilpotent `A` on `ℓ^p(τ ⊕ Fin N)` that is
`δ`-close to `diag(ν) ⊕ D`, where `D` is a block model in `K` with blocks of width `ε`. -/
theorem exists_blockForm (p : ℝ≥0∞) [Fact (1 ≤ p)] {K : Set ℂ} (hK : IsPreconnected K)
    (h0 : (0 : ℂ) ∈ K) {ε : ℝ} (hε : 0 < ε) {τ : Type*} [Fintype τ] [DecidableEq τ]
    {ν : τ → ℂ} (hν : Function.Injective ν) (hνK : ∀ j, ν j ∈ K) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (N : ℕ) (A : Matrix (τ ⊕ Fin N) (τ ⊕ Fin N) ℂ) (D : Matrix (Fin N) (Fin N) ℂ) (β : Type)
      (π : Fin N → β) (lam : β → ℂ), IsNilpotent A ∧
      ‖lpOp p (A - fromBlocks (diagonal ν) 0 0 D)‖ ≤ δ ∧ IsBlockModel p K ε D π lam := by
  classical
  -- a model with a coordinate of its own, of value `ν j`, for every `j ∈ S`
  have hS : ∀ S : Finset τ, ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι)
      (M M' : Matrix ι ι ℂ) (β : Type) (π : ι → β) (lam : β → ℂ), IsModel p K ε δ M M' π lam ∧
      ∀ j ∈ S, ∃ o, (∀ i, π i = π o → i = o) ∧ M' o o = ν j := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      exact ⟨Fin 0, inferInstance, inferInstance, 0, 0, Unit, fun _ => (), fun _ => 0,
        isModel_zero hε.le hδ.le h0 _, by simp⟩
    | insert a S _ ih =>
      obtain ⟨ι, _, _, M, M', β, π, lam, hM, ho⟩ := ih
      obtain ⟨ι₂, _, _, M₂, M₂', β₂, π₂, lam₂, o, hM₂, halone, hval, -⟩ :=
        isChainEnd_of_mem (p := p) hK h0 hε (hνK a) δ hδ
      refine ⟨ι ⊕ ι₂, inferInstance, inferInstance, _, _, β ⊕ β₂, _, _, hM.sum hM₂, ?_⟩
      intro j hj
      rcases Finset.mem_insert.1 hj with rfl | hj
      · refine ⟨Sum.inr o, ?_, by simpa using hval⟩
        rintro (i | i) hi
        · simp at hi
        · simp only [Sum.map_inr, Sum.inr.injEq] at hi
          rw [halone i hi]
      · obtain ⟨o', halone', hval'⟩ := ho j hj
        refine ⟨Sum.inl o', ?_, by simpa using hval'⟩
        rintro (i | i) hi
        · simp only [Sum.map_inl, Sum.inl.injEq] at hi
          rw [halone' i hi]
        · simp at hi
  obtain ⟨ι, _, _, M, M', β, π, lam, hM, ho⟩ := hS Finset.univ
  choose o halone hval using fun j => ho j (Finset.mem_univ j)
  have hoinj : Function.Injective o := fun j k hjk => hν (by rw [← hval j, ← hval k, hjk])
  -- the special coordinates first
  obtain ⟨N, g, hgl, hgr⟩ : ∃ (N : ℕ) (g : τ ⊕ Fin N ≃ ι), (∀ j, g (Sum.inl j) = o j) ∧
      ∀ k, g (Sum.inr k) ∉ Set.range o :=
    ⟨_, (Equiv.sumCongr (Equiv.ofInjective o hoinj) (Fintype.equivFin _).symm).trans
      (Equiv.sumCompl fun i => i ∈ Set.range o), fun j => rfl,
      fun k => ((Fintype.equivFin _).symm k).2⟩
  have hform : Matrix.reindex g.symm g.symm M' =
      fromBlocks (diagonal ν) 0 0 (M'.submatrix (g ∘ Sum.inr) (g ∘ Sum.inr)) := by
    ext (i | i) (j | j)
    · rw [reindex_apply, Equiv.symm_symm, submatrix_apply, hgl, hgl, fromBlocks_apply₁₁,
        row_eq_of_alone hM.diag (halone i) (hval i)]
      by_cases hij : i = j
      · subst hij
        simp
      · rw [ite_eq_right fun h => hij (hoinj h).symm, diagonal_apply_ne _ hij]
    · rw [reindex_apply, Equiv.symm_symm, submatrix_apply, hgl, fromBlocks_apply₁₂,
        Matrix.zero_apply, row_eq_of_alone hM.diag (halone i) (hval i),
        ite_eq_right fun h => hgr j ⟨i, h.symm⟩]
    · rw [reindex_apply, Equiv.symm_symm, submatrix_apply, hgl, fromBlocks_apply₂₁,
        Matrix.zero_apply, col_eq_of_alone hM.diag (halone j) (hval j),
        ite_eq_right fun h => hgr i ⟨j, h.symm⟩]
    · rfl
  have hR := hM.reindex g.symm
  rw [hform] at hR
  exact ⟨N, _, _, β, (π ∘ g.symm.symm) ∘ Sum.inr, lam, hR.nil, hR.err,
    hR.isBlockModel.fromBlocks_right⟩

/-- **Block form for the exponential.** For `μ > 0`, distinct points `ν_j` with `|ν_j| ≤ R` and
`μ Im ν_j ≥ -1`, and every `δ > 0`, there is a nilpotent `A` on `ℓ^p(τ ⊕ Fin N)`, `δ`-close to
`diag(ν) ⊕ D`, with `‖D‖ ≤ R + 1/(4μ)` and `‖e^{iμD}‖ ≤ e^{5/4}`: the blocks of `D` are
`λ + E` with `|e^{iμλ}| = e^{-μ Im λ} ≤ e` and `‖E‖ ≤ 1/(4μ)`. -/
theorem exists_blockForm_exp (p : ℝ≥0∞) [Fact (1 ≤ p)] {μ : ℝ} (hμ : 0 < μ) {R : ℝ}
    (hR : 0 ≤ R) {τ : Type*} [Fintype τ] [DecidableEq τ] {ν : τ → ℂ}
    (hν : Function.Injective ν) (hνR : ∀ j, ‖ν j‖ ≤ R) (hνim : ∀ j, -1 ≤ μ * (ν j).im) {δ : ℝ}
    (hδ : 0 < δ) :
    ∃ (N : ℕ) (A : Matrix (τ ⊕ Fin N) (τ ⊕ Fin N) ℂ) (D : Matrix (Fin N) (Fin N) ℂ),
      IsNilpotent A ∧ ‖lpOp p (A - fromBlocks (diagonal ν) 0 0 D)‖ ≤ δ ∧
      ‖lpOp p D‖ ≤ R + 1 / (4 * μ) ∧
      ‖NormedSpace.exp (((μ : ℂ) * Complex.I) • lpOp p D)‖ ≤ Real.exp (5 / 4) := by
  have hlin : IsLinearMap ℝ fun z : ℂ => μ * z.im :=
    ⟨fun x y => by simp [mul_add], fun c x => by simp only [Complex.smul_im, smul_eq_mul]; ring⟩
  have hKc : Convex ℝ (Metric.closedBall (0 : ℂ) R ∩ {z | -1 ≤ μ * z.im}) :=
    (convex_closedBall 0 R).inter (convex_halfSpace_ge hlin (-1))
  have hε : 0 < 1 / (4 * μ) := by positivity
  obtain ⟨N, A, D, β, π, lam, hA, herr, hD⟩ := exists_blockForm p hKc.isPreconnected
    ⟨by simpa using hR, by simp⟩ hε hν (fun j => ⟨by simpa using hνR j, hνim j⟩) hδ
  refine ⟨N, A, D, hA, herr, hD.norm_le (fun z hz => by simpa using hz.1) (by positivity), ?_⟩
  have hexp := hD.norm_exp_smul_le hε.le ((μ : ℂ) * Complex.I) (Real.exp_pos 1).le
    fun z hz => by
      rw [Complex.norm_exp]
      refine Real.exp_le_exp.2 ?_
      have h2 : -1 ≤ μ * z.im := hz.2
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.I_re, Complex.ofReal_im,
        Complex.I_im, Complex.mul_im]
      linarith
  calc _ ≤ Real.exp 1 * Real.exp (‖(μ : ℂ) * Complex.I‖ * (1 / (4 * μ))) := hexp
    _ = Real.exp (5 / 4) := by
        rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos hμ, ← Real.exp_add]
        congr 1
        field_simp
        ring

end TransitiveOperators
