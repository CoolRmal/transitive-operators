module

public import TransitiveOperators.Path.LpBlock
public import TransitiveOperators.Path.Cauchy

/-!
# Block models of nilpotents

`IsModel p K ε δ A A' π lam` says that the matrix `A` is nilpotent and `δ`-close, as an operator
on `ℓ^p`, to the block-diagonal matrix `A'` whose block on `π⁻¹{b}` is `lam b + E` with
`lam b ∈ K` and `‖E‖ ≤ ε`. For `U = lpOp p A` and the model `U' = lpOp p A'` this gives:

* `IsModel.norm_le`: `‖U‖ ≤ R + ε + δ` if `K` lies in the disc of radius `R`;
* `IsModel.norm_aeval_model_le`: `‖f(U')‖ ≤ (4/3) s` if `|f| ≤ s` on the `4ε`-neighbourhood of
  `K`, by Cauchy's estimate on every block (`norm_aeval_apply_le_of_pow`);
* `IsModel.resolvent`: `‖(w - U)⁻¹‖ ≤ 2/r` if `dist(w, K) ≥ r ≥ 4ε` and `r > 4δ`;
* `IsModel.norm_lpOp_single_sub_le`: a coordinate vector `e_o` with `U' e_o = μ e_o` is a
  `δ`-approximate eigenvector of `U`.

Models are stable under reindexing (`IsModel.reindex`) and block sums (`IsModel.sum`), and the
zero matrix is a model (`isModel_zero`).
-/

@[expose] public section

noncomputable section

open Matrix WithLp Polynomial
open scoped ENNReal

namespace TransitiveOperators

/-- **Block models.** The matrix `A` is nilpotent and `δ`-close on `ℓ^p` to `A'`, which is block
diagonal for the partition into the fibers of `π`; on the block `π⁻¹{b}` it is `lam b + E` with
`lam b ∈ K` and `‖E‖ ≤ ε`. -/
structure IsModel (p : ℝ≥0∞) [Fact (1 ≤ p)] (K : Set ℂ) (ε δ : ℝ) {ι β : Type*} [Fintype ι]
    [DecidableEq ι] (A A' : Matrix ι ι ℂ) (π : ι → β) (lam : β → ℂ) : Prop where
  nil : IsNilpotent A
  err : ‖lpOp p (A - A')‖ ≤ δ
  diag : IsBlockDiag π A'
  mem : ∀ b, lam b ∈ K
  near : ∀ b (y : FinLp p ι), (∀ i, π i ≠ b → y i = 0) →
    ‖lpOp p (A' - algebraMap ℂ (Matrix ι ι ℂ) (lam b)) y‖ ≤ ε * ‖y‖

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

section Lemmas

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem lpOp_sub_algebraMap (M : Matrix ι ι ℂ) (c : ℂ) :
    lpOp p (M - algebraMap ℂ (Matrix ι ι ℂ) c) = lpOp p M - algebraMap ℂ _ c := by
  rw [map_sub, AlgEquiv.commutes]

theorem lpOp_sub_algebraMap_apply (M : Matrix ι ι ℂ) (c : ℂ) (x : FinLp p ι) :
    lpOp p (M - algebraMap ℂ (Matrix ι ι ℂ) c) x = lpOp p M x - c • x := by
  rw [lpOp_sub_algebraMap, _root_.sub_apply, ContinuousLinearMap.algebraMap_apply]

/-- A matrix whose columns in `s` vanish kills the vectors supported in `s`. -/
theorem lpOp_eq_zero_of_cols (M : Matrix ι ι ℂ) (s : Set ι) (hM : ∀ i, ∀ j ∈ s, M i j = 0)
    (x : FinLp p ι) (hx : ∀ j, j ∉ s → x j = 0) : lpOp p M x = 0 := by
  ext i
  rw [lpOp_apply_apply, PiLp.zero_apply]
  refine Finset.sum_eq_zero fun j _ => ?_
  by_cases hj : j ∈ s
  · rw [hM i j hj, zero_mul]
  · rw [hx j hj, mul_zero]

end Lemmas

/-! ### Reindexing -/

section Reindex

variable {ι ι' : Type*} [Fintype ι] [Fintype ι']

/-- Precomposition with an equivalence is an isometry of `ℓ^p`. -/
theorem norm_toLp_comp_equiv (e : ι' ≃ ι) (z : FinLp p ι) :
    ‖(toLp p (ofLp z ∘ e) : FinLp p ι')‖ = ‖z‖ :=
  norm_comp_embedding e.toEmbedding z fun i hi => absurd ⟨e.symm i, by simp⟩ hi

variable [DecidableEq ι] [DecidableEq ι']

theorem lpOp_reindex_apply (e : ι ≃ ι') (M : Matrix ι ι ℂ) (x : FinLp p ι') (i : ι') :
    lpOp p (reindex e e M) x i = lpOp p M (toLp p (ofLp x ∘ e)) (e.symm i) := by
  rw [lpOp_apply_apply, lpOp_apply_apply, ← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [reindex_apply]

theorem norm_lpOp_reindex_apply (e : ι ≃ ι') (M : Matrix ι ι ℂ) (x : FinLp p ι') :
    ‖lpOp p (reindex e e M) x‖ = ‖lpOp p M (toLp p (ofLp x ∘ e))‖ := by
  have : lpOp p (reindex e e M) x = toLp p (ofLp (lpOp p M (toLp p (ofLp x ∘ e))) ∘ e.symm) := by
    ext i
    exact lpOp_reindex_apply e M x i
  rw [this, norm_toLp_comp_equiv]

theorem norm_lpOp_reindex_le (e : ι ≃ ι') (M : Matrix ι ι ℂ) :
    ‖lpOp p (reindex e e M)‖ ≤ ‖lpOp p M‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x => by
    rw [norm_lpOp_reindex_apply, ← norm_toLp_comp_equiv e x]
    exact (lpOp p M).le_opNorm _

end Reindex

/-! ### Block sums -/

section Sum

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

omit [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] in
theorem fromBlocks_sub_fromBlocks (X X' : Matrix ι ι ℂ) (Y Y' : Matrix κ κ ℂ) :
    fromBlocks X 0 0 Y - fromBlocks X' 0 0 Y' = fromBlocks (X - X') 0 0 (Y - Y') := by
  ext (i | i) (j | j) <;> simp

theorem fromBlocks_sub_algebraMap (X : Matrix ι ι ℂ) (Y : Matrix κ κ ℂ) (c : ℂ) :
    fromBlocks X 0 0 Y - algebraMap ℂ (Matrix (ι ⊕ κ) (ι ⊕ κ) ℂ) c =
      fromBlocks (X - algebraMap ℂ _ c) 0 0 (Y - algebraMap ℂ _ c) := by
  ext (i | i) (j | j) <;> simp [algebraMap_matrix_apply]

theorem norm_lpOp_fromBlocks_apply_inl (X : Matrix ι ι ℂ) (Y : Matrix κ κ ℂ)
    (y : FinLp p (ι ⊕ κ)) (hy : ∀ j, y (Sum.inr j) = 0) :
    ‖lpOp p (fromBlocks X 0 0 Y) y‖ = ‖lpOp p X (leftPart y)‖ := by
  have h1 : rightPart y = 0 := by
    ext j
    simp [hy]
  have hz : ∀ j, lpOp p (fromBlocks X 0 0 Y) y (Sum.inr j) = 0 := by
    intro j
    rw [← rightPart_apply, rightPart_lpOp_fromBlocks, h1, map_zero, PiLp.zero_apply]
  rw [← norm_leftPart _ hz, leftPart_lpOp_fromBlocks]

theorem norm_lpOp_fromBlocks_apply_inr (X : Matrix ι ι ℂ) (Y : Matrix κ κ ℂ)
    (y : FinLp p (ι ⊕ κ)) (hy : ∀ i, y (Sum.inl i) = 0) :
    ‖lpOp p (fromBlocks X 0 0 Y) y‖ = ‖lpOp p Y (rightPart y)‖ := by
  have h1 : leftPart y = 0 := by
    ext i
    simp [hy]
  have hz : ∀ i, lpOp p (fromBlocks X 0 0 Y) y (Sum.inl i) = 0 := by
    intro i
    rw [← leftPart_apply, leftPart_lpOp_fromBlocks, h1, map_zero, PiLp.zero_apply]
  rw [← norm_rightPart _ hz, rightPart_lpOp_fromBlocks]

end Sum

/-! ### Consequences of a model -/

namespace IsModel

variable {K : Set ℂ} {ε δ : ℝ} {ι β : Type*} [Fintype ι] [DecidableEq ι] {A A' : Matrix ι ι ℂ}
  {π : ι → β} {lam : β → ℂ}

theorem mono_err (h : IsModel p K ε δ A A' π lam) {δ' : ℝ} (hδ : δ ≤ δ') :
    IsModel p K ε δ' A A' π lam where
  nil := h.nil
  err := h.err.trans hδ
  diag := h.diag
  mem := h.mem
  near := h.near

/-- On a block the powers of `A' - lam b` shrink like `ε^k`. -/
theorem norm_pow_apply_le (h : IsModel p K ε δ A A' π lam) (hε : 0 ≤ ε) (b : β) (k : ℕ)
    {y : FinLp p ι} (hy : ∀ i, π i ≠ b → y i = 0) :
    ‖((lpOp p A' - algebraMap ℂ (FinLp p ι →L[ℂ] FinLp p ι) (lam b)) ^ k) y‖ ≤ ε ^ k * ‖y‖ := by
  induction k generalizing y with
  | zero => simp
  | succ k ih =>
    have hD := h.diag.sub (isBlockDiag_algebraMap π (lam b))
    have hTy : (lpOp p A' - algebraMap ℂ (FinLp p ι →L[ℂ] FinLp p ι) (lam b)) y =
        lpOp p (A' - algebraMap ℂ (Matrix ι ι ℂ) (lam b)) y := by
      rw [lpOp_sub_algebraMap]
    rw [pow_succ, mul_apply_eq_comp, hTy]
    calc _ ≤ ε ^ k * ‖lpOp p (A' - algebraMap ℂ (Matrix ι ι ℂ) (lam b)) y‖ :=
          ih (hD.lpOp_apply_eq_zero hy)
      _ ≤ ε ^ k * (ε * ‖y‖) := by
          gcongr
          exact h.near b y hy
      _ = ε ^ (k + 1) * ‖y‖ := by ring

/-- The model is bounded by `R + ε` if `K` lies in the disc of radius `R`. -/
theorem norm_model_le (h : IsModel p K ε δ A A' π lam) {R : ℝ} (hR : ∀ z ∈ K, ‖z‖ ≤ R)
    (hRε : 0 ≤ R + ε) : ‖lpOp p A'‖ ≤ R + ε := by
  refine norm_lpOp_le_of_blocks h.diag hRε fun b y hy => ?_
  have hsplit : lpOp p A' y =
      lpOp p (A' - algebraMap ℂ (Matrix ι ι ℂ) (lam b)) y + lam b • y := by
    rw [lpOp_sub_algebraMap_apply, sub_add_cancel]
  rw [hsplit]
  calc _ ≤ ε * ‖y‖ + ‖lam b‖ * ‖y‖ :=
        (norm_add_le _ _).trans (add_le_add (h.near b y hy) (norm_smul _ _).le)
    _ ≤ ε * ‖y‖ + R * ‖y‖ := by
        gcongr
        exact hR _ (h.mem b)
    _ = (R + ε) * ‖y‖ := by ring

/-- **Norm.** `‖U‖ ≤ R + ε + δ` if `K` lies in the disc of radius `R`. -/
theorem norm_le (h : IsModel p K ε δ A A' π lam) {R : ℝ} (hR : ∀ z ∈ K, ‖z‖ ≤ R)
    (hRε : 0 ≤ R + ε) : ‖lpOp p A‖ ≤ R + ε + δ := by
  have hsplit : lpOp p A = lpOp p A' + lpOp p (A - A') := by
    rw [map_sub]
    abel
  rw [hsplit]
  exact (norm_add_le _ _).trans (add_le_add (h.norm_model_le hR hRε) h.err)

/-- **Polynomials of the model.** If `|f| ≤ s` on the `4ε`-neighbourhood of `K`, then
`‖f(U')‖ ≤ (4/3) s`: on every block, Cauchy's estimate on the circle of radius `4ε` about
`lam b ∈ K`. -/
theorem norm_aeval_model_le (h : IsModel p K ε δ A A' π lam) (hε : 0 < ε) (f : ℂ[X]) {s : ℝ}
    (hs : 0 ≤ s) (hf : ∀ z, Metric.infDist z K ≤ 4 * ε → ‖f.eval z‖ ≤ s) :
    ‖aeval (lpOp p A') f‖ ≤ 4 / 3 * s := by
  rw [aeval_algHom_apply]
  refine norm_lpOp_le_of_blocks (h.diag.aeval f) (by positivity) fun b y hy => ?_
  rw [← aeval_algHom_apply (lpOp p) A' f]
  refine norm_aeval_apply_le_of_pow (lpOp p A') (lam b) y f (by positivity : (0 : ℝ) < 4 * ε)
    (fun z hz => hf z ?_) fun k => ?_
  · calc Metric.infDist z K ≤ dist z (lam b) := Metric.infDist_le_dist_of_mem (h.mem b)
      _ = 4 * ε := by rw [dist_eq_norm, hz]
  · rw [show 4 * ε / 4 = ε by ring]
    exact h.norm_pow_apply_le hε.le b k hy

/-- **Resolvents.** If `dist(w, K) ≥ r`, `4ε ≤ r` and `4δ < r`, then `w - U` is invertible with
`‖(w - U)⁻¹‖ ≤ 2/r`: on the blocks of the model `‖(w - U')y‖ ≥ (r - ε)‖y‖ ≥ (3r/4)‖y‖`, and
`‖U - U'‖ ≤ δ < r/4`. -/
theorem resolvent (h : IsModel p K ε δ A A' π lam) {w : ℂ} {r : ℝ} (hε : 4 * ε ≤ r)
    (hδ : 4 * δ < r) (hw : r ≤ Metric.infDist w K) :
    IsUnit (algebraMap ℂ (FinLp p ι →L[ℂ] FinLp p ι) w - lpOp p A) ∧
      ‖Ring.inverse (algebraMap ℂ (FinLp p ι →L[ℂ] FinLp p ι) w - lpOp p A)‖ ≤ 2 / r := by
  have hδ0 : 0 ≤ δ := (norm_nonneg _).trans h.err
  have hr : 0 < r := by linarith
  have hmodel : ∀ x : FinLp p ι,
      3 / 4 * r * ‖x‖ ≤ ‖lpOp p (algebraMap ℂ (Matrix ι ι ℂ) w - A') x‖ := by
    refine mul_norm_le_lpOp_of_blocks ((isBlockDiag_algebraMap π w).sub h.diag) (by positivity)
      fun b y hy => ?_
    have hsplit : lpOp p (algebraMap ℂ (Matrix ι ι ℂ) w - A') y =
        (w - lam b) • y - lpOp p (A' - algebraMap ℂ (Matrix ι ι ℂ) (lam b)) y := by
      rw [lpOp_sub_algebraMap_apply, map_sub, AlgEquiv.commutes, _root_.sub_apply,
        ContinuousLinearMap.algebraMap_apply, sub_smul]
      abel
    have hdist : r ≤ ‖w - lam b‖ := by
      rw [← dist_eq_norm]
      exact hw.trans (Metric.infDist_le_dist_of_mem (h.mem b))
    have hnear := h.near b y hy
    rw [hsplit]
    calc 3 / 4 * r * ‖y‖ ≤ ‖w - lam b‖ * ‖y‖ - ε * ‖y‖ := by
          nlinarith [norm_nonneg y]
      _ ≤ ‖(w - lam b) • y‖ - ‖lpOp p (A' - algebraMap ℂ (Matrix ι ι ℂ) (lam b)) y‖ := by
          rw [norm_smul]
          linarith
      _ ≤ _ := norm_sub_norm_le _ _
  have hlow : ∀ x : FinLp p ι, r / 2 * ‖x‖ ≤ ‖lpOp p (algebraMap ℂ (Matrix ι ι ℂ) w - A) x‖ := by
    intro x
    have hsplit : lpOp p (algebraMap ℂ (Matrix ι ι ℂ) w - A) x =
        lpOp p (algebraMap ℂ (Matrix ι ι ℂ) w - A') x - lpOp p (A - A') x := by
      simp only [map_sub, _root_.sub_apply]
      abel
    have h1 := hmodel x
    have h2 : ‖lpOp p (A - A') x‖ ≤ δ * ‖x‖ :=
      ((lpOp p (A - A')).le_opNorm x).trans (by gcongr; exact h.err)
    have h3 := norm_sub_norm_le (lpOp p (algebraMap ℂ (Matrix ι ι ℂ) w - A') x)
      (lpOp p (A - A') x)
    rw [hsplit]
    nlinarith [norm_nonneg x]
  have hT : algebraMap ℂ (FinLp p ι →L[ℂ] FinLp p ι) w - lpOp p A =
      lpOp p (algebraMap ℂ (Matrix ι ι ℂ) w - A) := by
    rw [map_sub, AlgEquiv.commutes]
  rw [hT]
  have hunit : IsUnit (lpOp p (algebraMap ℂ (Matrix ι ι ℂ) w - A)) := by
    refine IsUnit.map (lpOp p) ?_
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    intro hdet
    obtain ⟨v, hv, hMv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet
    have := hlow (toLp p v)
    rw [lpOp_apply, ofLp_toLp, hMv, toLp_zero, norm_zero] at this
    have hv0 : ‖(toLp p v : FinLp p ι)‖ = 0 :=
      le_antisymm (by nlinarith [norm_nonneg (toLp p v : FinLp p ι)]) (norm_nonneg _)
    exact hv (by simpa using hv0)
  refine ⟨hunit, ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun z => ?_⟩
  have hTT : lpOp p (algebraMap ℂ (Matrix ι ι ℂ) w - A)
      (Ring.inverse (lpOp p (algebraMap ℂ (Matrix ι ι ℂ) w - A)) z) = z := by
    rw [← mul_apply_eq_comp, Ring.mul_inverse_cancel _ hunit, one_apply_eq_self]
  have := hlow (Ring.inverse (lpOp p (algebraMap ℂ (Matrix ι ι ℂ) w - A)) z)
  rw [hTT] at this
  calc ‖Ring.inverse (lpOp p (algebraMap ℂ (Matrix ι ι ℂ) w - A)) z‖
      = 2 / r * (r / 2 * ‖Ring.inverse (lpOp p (algebraMap ℂ (Matrix ι ι ℂ) w - A)) z‖) := by
        field_simp
    _ ≤ 2 / r * ‖z‖ := by gcongr

/-- **Approximate eigenvectors.** A coordinate vector `e_o` with `U' e_o = μ e_o` satisfies
`‖U e_o - μ e_o‖ ≤ δ`. -/
theorem norm_lpOp_single_sub_le (h : IsModel p K ε δ A A' π lam) {o : ι} {μ : ℂ}
    (ho : ∀ i, A' i o = if i = o then μ else 0) :
    ‖lpOp p A (PiLp.single p o 1) - μ • PiLp.single p o 1‖ ≤ δ := by
  have h1 : lpOp p A' (PiLp.single p o 1) = μ • PiLp.single p o 1 := by
    rw [lpOp_single]
    ext i
    simp [ho, PiLp.single_apply]
  have h2 : lpOp p A (PiLp.single p o 1) - μ • PiLp.single p o 1 =
      lpOp p (A - A') (PiLp.single p o 1) := by
    rw [← h1, map_sub, _root_.sub_apply]
  rw [h2]
  refine ((lpOp p (A - A')).le_opNorm _).trans ?_
  rw [PiLp.norm_single, norm_one, mul_one]
  exact h.err

/-- Models can be reindexed. -/
theorem reindex {ι' : Type*} [Fintype ι'] [DecidableEq ι'] (h : IsModel p K ε δ A A' π lam)
    (e : ι ≃ ι') :
    IsModel p K ε δ (Matrix.reindex e e A) (Matrix.reindex e e A') (π ∘ e.symm) lam where
  nil := by
    have := h.nil.map (reindexAlgEquiv ℂ ℂ e)
    rwa [coe_reindexAlgEquiv] at this
  err := by
    have : Matrix.reindex e e A - Matrix.reindex e e A' = Matrix.reindex e e (A - A') := rfl
    rw [this]
    exact (norm_lpOp_reindex_le e _).trans h.err
  diag := fun i j hij => by
    rw [reindex_apply, submatrix_apply]
    exact h.diag _ _ hij
  mem := h.mem
  near := by
    intro b y hy
    have halg : Matrix.reindex e e A' - algebraMap ℂ (Matrix ι' ι' ℂ) (lam b) =
        Matrix.reindex e e (A' - algebraMap ℂ (Matrix ι ι ℂ) (lam b)) := by
      ext i j
      simp [reindex_apply, algebraMap_matrix_apply]
    rw [halg, norm_lpOp_reindex_apply, ← norm_toLp_comp_equiv e y]
    exact h.near b _ fun i hi => hy (e i) (by simpa using hi)

/-- Block sums of models are models. -/
theorem sum {ι₂ β₂ : Type*} [Fintype ι₂] [DecidableEq ι₂] {A₂ A₂' : Matrix ι₂ ι₂ ℂ}
    {π₂ : ι₂ → β₂} {lam₂ : β₂ → ℂ} (h : IsModel p K ε δ A A' π lam)
    (h₂ : IsModel p K ε δ A₂ A₂' π₂ lam₂) :
    IsModel p K ε δ (Matrix.fromBlocks A 0 0 A₂) (Matrix.fromBlocks A' 0 0 A₂')
      (Sum.map π π₂) (Sum.elim lam lam₂) where
  nil := by
    obtain ⟨a, ha⟩ := h.nil
    obtain ⟨b, hb⟩ := h₂.nil
    refine ⟨a + b, ?_⟩
    rw [fromBlocks_diagonal_pow, pow_add, ha, zero_mul, pow_add, hb, mul_zero, fromBlocks_zero]
  err := by
    rw [fromBlocks_sub_fromBlocks]
    exact norm_lpOp_fromBlocks_le _ _ h.err h₂.err
  diag := by
    rintro (i | i) (j | j) hij
    · rw [fromBlocks_apply₁₁]
      exact h.diag i j fun h' => hij (by rw [Sum.map_inl, Sum.map_inl, h'])
    · rfl
    · rfl
    · rw [fromBlocks_apply₂₂]
      exact h₂.diag i j fun h' => hij (by rw [Sum.map_inr, Sum.map_inr, h'])
  mem := by
    rintro (b | b)
    · exact h.mem b
    · exact h₂.mem b
  near := by
    rintro (b | b) y hy
    · have hyr : ∀ j, y (Sum.inr j) = 0 := fun j => hy _ (by simp)
      rw [Sum.elim_inl, fromBlocks_sub_algebraMap, norm_lpOp_fromBlocks_apply_inl _ _ _ hyr,
        ← norm_leftPart y hyr]
      exact h.near b _ fun i hi => hy (Sum.inl i) (by simpa using hi)
    · have hyl : ∀ i, y (Sum.inl i) = 0 := fun i => hy _ (by simp)
      rw [Sum.elim_inr, fromBlocks_sub_algebraMap, norm_lpOp_fromBlocks_apply_inr _ _ _ hyl,
        ← norm_rightPart y hyl]
      exact h₂.near b _ fun i hi => hy (Sum.inr i) (by simpa using hi)

end IsModel

/-- The zero matrix on any index type is a model. -/
theorem isModel_zero {K : Set ℂ} {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 ≤ δ) (h0 : (0 : ℂ) ∈ K)
    (ι : Type*) [Fintype ι] [DecidableEq ι] :
    IsModel p K ε δ (0 : Matrix ι ι ℂ) 0 (fun _ => ()) (fun _ => (0 : ℂ)) where
  nil := IsNilpotent.zero
  err := by simpa using hδ
  diag := fun _ _ h => absurd rfl h
  mem := fun _ => h0
  near := fun _ y _ => by simpa using mul_nonneg hε (norm_nonneg y)

end TransitiveOperators
