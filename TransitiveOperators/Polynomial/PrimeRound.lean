module

public import TransitiveOperators.Polynomial.IdleRecover
public import TransitiveOperators.Polynomial.RefineChain

/-!
# One round of the prime construction (§12)

The proof of `exists_prStep` (`PrimeStep.lean`), from the statement of Lemma `idle`
(`IdleStatement`, proved as `exists_idle` in `PrimeStep.lean`). One round is one ordinary step,
assembled in the order

1. the graded copy `exists_gradedCopy` of the level, at grading order `q`;
2. on the copy, one intermediate step `exists_idle` per piece of the scheduled family
   (`exists_idleSteps`), the closeness of each step chosen after the recovery lists of the
   earlier pieces;
3. the change of grading order `RefineChain.exists_refinement` from `q` to `q'`
   (`exists_enlarge` combines 2 and 3).

The coordinates added in 2 and 3 are extra roots of the step, as in the power steps of §10
(`Hypercyclic/Step.lean`). Since `b = r ∘ f - z` has no constant term, `‖b (A ⊕ 0)‖ = ‖b A‖`,
and `b` is Lipschitz on bounded sets with a constant depending only on the finite recovery list
and the compact family (`exists_lipConst_comp_le`), so the recovery estimates survive the later
perturbations. The `(q'/q)`-th power of the new grading is `diag (G, W, G)` with `W` an isometry
of the roots (`exists_diag_reindex_fromBlocks`).
-/

@[expose] public section

noncomputable section

open Polynomial Matrix
open scoped ENNReal

namespace TransitiveOperators

namespace PrimeRound

/-! ### Uniform Lipschitz bounds for the recovery errors -/

theorem coeffSum_monomial (n : ℕ) (c : ℂ) : coeffSum (monomial n c) = ‖c‖ := by
  by_cases hc : c = 0
  · simp [coeffSum, hc]
  · rw [coeffSum, support_monomial n hc, Finset.sum_singleton, coeff_monomial_same]

theorem coeffSum_add_le (a b : ℂ[X]) : coeffSum (a + b) ≤ coeffSum a + coeffSum b := by
  classical
  have h1 : coeffSum (a + b) ≤ ∑ i ∈ a.support ∪ b.support, ‖(a + b).coeff i‖ :=
    Finset.sum_le_sum_of_subset_of_nonneg support_add fun _ _ _ => norm_nonneg _
  have h2 : coeffSum a = ∑ i ∈ a.support ∪ b.support, ‖a.coeff i‖ :=
    Finset.sum_subset Finset.subset_union_left fun i _ hi => by
      rw [notMem_support_iff.1 hi, norm_zero]
  have h3 : coeffSum b = ∑ i ∈ a.support ∪ b.support, ‖b.coeff i‖ :=
    Finset.sum_subset Finset.subset_union_right fun i _ hi => by
      rw [notMem_support_iff.1 hi, norm_zero]
  rw [h2, h3, ← Finset.sum_add_distrib]
  refine h1.trans (Finset.sum_le_sum fun i _ => ?_)
  rw [coeff_add]
  exact norm_add_le _ _

theorem coeffSum_neg (a : ℂ[X]) : coeffSum (-a) = coeffSum a := by
  simp only [coeffSum, support_neg, coeff_neg, norm_neg]

theorem coeffSum_sub_le (a b : ℂ[X]) : coeffSum (a - b) ≤ coeffSum a + coeffSum b := by
  rw [sub_eq_add_neg, ← coeffSum_neg b]
  exact coeffSum_add_le _ _

theorem coeffSum_sum_le {ι : Type*} (s : Finset ι) (g : ι → ℂ[X]) :
    coeffSum (∑ i ∈ s, g i) ≤ ∑ i ∈ s, coeffSum (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [coeffSum]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (coeffSum_add_le _ _).trans (add_le_add le_rfl ih)

theorem coeffSum_mul_le (a b : ℂ[X]) : coeffSum (a * b) ≤ coeffSum a * coeffSum b := by
  have hab : a * b = ∑ i ∈ a.support, ∑ j ∈ b.support,
      monomial (i + j) (a.coeff i * b.coeff j) := by
    conv_lhs => rw [a.as_sum_support_C_mul_X_pow, b.as_sum_support_C_mul_X_pow]
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [C_mul_X_pow_eq_monomial, C_mul_X_pow_eq_monomial, monomial_mul_monomial]
  rw [hab]
  refine ((coeffSum_sum_le _ _).trans (Finset.sum_le_sum fun i _ => coeffSum_sum_le _ _)).trans
    (le_of_eq ?_)
  simp only [coeffSum_monomial, norm_mul]
  unfold coeffSum
  rw [Finset.sum_mul_sum]

theorem coeffSum_pow_le (a : ℂ[X]) (k : ℕ) : coeffSum (a ^ k) ≤ coeffSum a ^ k := by
  induction k with
  | zero => rw [pow_zero, pow_zero, ← monomial_zero_one, coeffSum_monomial, norm_one]
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact (coeffSum_mul_le _ _).trans (mul_le_mul_of_nonneg_right ih (coeffSum_nonneg a))

theorem coeffSum_comp_le (r f : ℂ[X]) :
    coeffSum (r.comp f) ≤ ∑ k ∈ r.support, ‖r.coeff k‖ * coeffSum f ^ k := by
  rw [comp_eq_sum_left, Polynomial.sum_def]
  refine (coeffSum_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  refine (coeffSum_mul_le _ _).trans ?_
  rw [← monomial_zero_left, coeffSum_monomial]
  exact mul_le_mul_of_nonneg_left (coeffSum_pow_le f k) (norm_nonneg _)

theorem coeffSum_X : coeffSum (X : ℂ[X]) = 1 := by
  rw [← monomial_one_one_eq_X, coeffSum_monomial, norm_one]

/-- A uniform bound for `lipConst (r ∘ f - z) C`, `f` of bounded degree with bounded coefficients
and `r` in a finite list. -/
theorem exists_lipConst_comp_le {Dp : ℕ} {M C : ℝ} (hC : 1 ≤ C) (𝓖 : Set ℂ[X])
    (h𝓖 : ∀ f ∈ 𝓖, f.natDegree ≤ Dp ∧ ∀ i, ‖f.coeff i‖ ≤ M) (𝓡 : Finset ℂ[X]) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ f ∈ 𝓖, ∀ r ∈ 𝓡, lipConst (r.comp f - X) C ≤ L := by
  have hC0 : 0 ≤ C := zero_le_one.trans hC
  have hone : ∀ r : ℂ[X], ∃ L : ℝ, 0 ≤ L ∧ ∀ f ∈ 𝓖, lipConst (r.comp f - X) C ≤ L := by
    intro r
    obtain ⟨n₀, hn₀⟩ : ∃ n₀ : ℕ, n₀ = r.natDegree * Dp + 2 := ⟨_, rfl⟩
    obtain ⟨Bf, hBf⟩ : ∃ Bf : ℝ, Bf = ((Dp + 1 : ℕ) : ℝ) * max M 0 := ⟨_, rfl⟩
    have hBf0 : 0 ≤ Bf := by rw [hBf]; positivity
    refine ⟨n₀ * C ^ n₀ * (∑ k ∈ r.support, ‖r.coeff k‖ * Bf ^ k + 1), by positivity,
      fun f hf => ?_⟩
    obtain ⟨hdeg, hM⟩ := h𝓖 f hf
    have hdeg' : (r.comp f - X).natDegree < n₀ := by
      have h1 := natDegree_comp_le (p := r) (q := f)
      have h2 := natDegree_sub_le (r.comp f) X
      have h3 : (X : ℂ[X]).natDegree ≤ 1 := natDegree_X_le
      have h4 : r.natDegree * f.natDegree ≤ r.natDegree * Dp := Nat.mul_le_mul_left _ hdeg
      omega
    have hf1 : coeffSum f ≤ Bf := by
      calc coeffSum f ≤ ∑ i ∈ Finset.range (Dp + 1), ‖f.coeff i‖ :=
            Finset.sum_le_sum_of_subset_of_nonneg (supp_subset_range (Nat.lt_succ_of_le hdeg))
              fun _ _ _ => norm_nonneg _
        _ ≤ ∑ _i ∈ Finset.range (Dp + 1), max M 0 :=
            Finset.sum_le_sum fun i _ => (hM i).trans (le_max_left _ _)
        _ = Bf := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, hBf]
    have hsum : coeffSum (r.comp f - X) ≤ ∑ k ∈ r.support, ‖r.coeff k‖ * Bf ^ k + 1 := by
      refine (coeffSum_sub_le _ _).trans ?_
      rw [coeffSum_X]
      refine add_le_add ((coeffSum_comp_le r f).trans (Finset.sum_le_sum fun k _ => ?_)) le_rfl
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (coeffSum_nonneg f) hf1 k)
        (norm_nonneg _)
    refine (lipConst_le_of_natDegree_lt _ hC hdeg').trans ?_
    exact mul_le_mul_of_nonneg_left hsum (by positivity)
  choose L hL0 hL using hone
  exact ⟨∑ r ∈ 𝓡, L r, Finset.sum_nonneg fun r _ => hL0 r, fun f hf r hr =>
    (hL r f hf).trans (Finset.single_le_sum (fun r _ => hL0 r) hr)⟩

/-- The members of finitely many star families have bounded degrees and coefficients. -/
theorem exists_coeff_le_of_pieces {q n Dp : ℕ} {piece : Fin n → Set ℂ[X]} {θ h : Fin n → ℝ}
    (hp : ∀ i, StarFamily q Dp (θ i) (h i) (piece i)) :
    ∃ M : ℝ, ∀ i, ∀ f ∈ piece i, f.natDegree ≤ Dp ∧ ∀ j, ‖f.coeff j‖ ≤ M := by
  choose M hM0 hM using fun i => (hp i).exists_coeff_le
  exact ⟨∑ i, M i, fun i f hf => ⟨((hp i).2.2 f hf).2.1, fun j =>
    (hM i f hf j).trans (Finset.single_le_sum (fun i _ => hM0 i) (Finset.mem_univ i))⟩⟩

/-! ### Unitary matrices -/

theorem fromBlocks_mem_unitaryGroup {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    [DecidableEq n] {U : Matrix m m ℂ} {V : Matrix n n ℂ} (hU : U ∈ unitaryGroup m ℂ)
    (hV : V ∈ unitaryGroup n ℂ) : fromBlocks U 0 0 V ∈ unitaryGroup (m ⊕ n) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose] at hU hV ⊢
  rw [fromBlocks_conjTranspose, fromBlocks_multiply]
  simp [hU, hV]

theorem submatrix_mem_unitaryGroup {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    [DecidableEq n] {U : Matrix m m ℂ} (hU : U ∈ unitaryGroup m ℂ) (e : n ≃ m) :
    U.submatrix e e ∈ unitaryGroup n ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose] at hU ⊢
  rw [conjTranspose_submatrix, Matrix.submatrix_mul_equiv, hU, submatrix_one_equiv]

/-- A unitary matrix is an isometry of `ℓ²`. -/
theorem norm_matOp_unitary_apply {κ : Type*} [Fintype κ] [DecidableEq κ] {Z : Matrix κ κ ℂ}
    (hZ : Z ∈ unitaryGroup κ ℂ) (x : FinLp 2 κ) : ‖matOp 2 Z x‖ = ‖x‖ := by
  have h : matOp 2 Z x = Matrix.toEuclideanCLM (𝕜 := ℂ) Z x := rfl
  rw [h]
  exact ContinuousLinearMap.norm_map_of_mem_unitary (Unitary.map_mem _ hZ) x

/-! ### Reassociating the new coordinates -/

/-- The coordinates `Fin D ⊕ Fin (N + n) ≃ (Fin D ⊕ Fin N) ⊕ Fin n`. -/
def assocEquiv (D N n : ℕ) : Fin D ⊕ Fin (N + n) ≃ (Fin D ⊕ Fin N) ⊕ Fin n :=
  (Equiv.sumCongr (Equiv.refl _) finSumFinEquiv.symm).trans (Equiv.sumAssoc _ _ _).symm

theorem submatrix_assocEquiv_fromBlocks {D N n : ℕ} (A : Matrix (Fin D) (Fin D) ℂ)
    (B : Matrix (Fin N) (Fin N) ℂ) (C : Matrix (Fin n) (Fin n) ℂ) :
    (fromBlocks (fromBlocks A 0 0 B) 0 0 C).submatrix (assocEquiv D N n) (assocEquiv D N n) =
      fromBlocks A 0 0 ((fromBlocks B 0 0 C).submatrix finSumFinEquiv.symm
        finSumFinEquiv.symm) := by
  ext (i | k) (j | l)
  · rfl
  · obtain ⟨x, rfl⟩ := finSumFinEquiv.surjective l
    rcases x with x | x <;> simp [assocEquiv]
  · obtain ⟨x, rfl⟩ := finSumFinEquiv.surjective k
    rcases x with x | x <;> simp [assocEquiv]
  · obtain ⟨x, rfl⟩ := finSumFinEquiv.surjective k
    obtain ⟨y, rfl⟩ := finSumFinEquiv.surjective l
    rcases x with x | x <;> rcases y with y | y <;> simp [assocEquiv]

section Norms

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

theorem norm_matOp_submatrix (e : κ ≃ ι) (Y : Matrix ι ι ℂ) :
    ‖matOp 2 (Y.submatrix e e)‖ = ‖matOp 2 Y‖ := by
  have h : Y.submatrix e e = reindex e.symm e.symm Y := by rw [reindex_apply, Equiv.symm_symm]
  rw [h, norm_matOp_reindex]

theorem norm_aeval_matOp_submatrix (e : κ ≃ ι) (Y : Matrix ι ι ℂ) (b : ℂ[X]) :
    ‖aeval (matOp 2 (Y.submatrix e e)) b‖ = ‖aeval (matOp 2 Y) b‖ := by
  have h : Y.submatrix e e = reindex e.symm e.symm Y := by rw [reindex_apply, Equiv.symm_symm]
  rw [aeval_matOp, aeval_matOp, h, aeval_reindex, norm_matOp_reindex]

theorem norm_matOp_fromBlocks_zero (Y : Matrix ι ι ℂ) :
    ‖matOp 2 (fromBlocks Y 0 0 (0 : Matrix κ κ ℂ))‖ = ‖matOp 2 Y‖ := by
  rw [norm_matOp_fromBlocks_diag, matOp_zero, norm_zero]
  exact max_eq_left (norm_nonneg _)

theorem norm_aeval_fromBlocks_zero (Y : Matrix ι ι ℂ) {b : ℂ[X]} (hb : b.coeff 0 = 0) :
    ‖aeval (matOp 2 (fromBlocks Y 0 0 (0 : Matrix κ κ ℂ))) b‖ = ‖aeval (matOp 2 Y) b‖ := by
  rw [aeval_matOp, aeval_fromBlocks_diag, aeval_zero_of_coeff_zero' hb,
    norm_matOp_fromBlocks_zero, aeval_matOp]

/-- One more enlargement `S ≈ s₁ ⊕ 0` of `s₁ ≈ t ⊕ 0`, read on `Fin D ⊕ Fin (N + n)`. -/
theorem norm_matOp_assoc_sub_le {D N n : ℕ} (t : Matrix (Fin D) (Fin D) ℂ)
    (s₁ : Matrix (Fin D ⊕ Fin N) (Fin D ⊕ Fin N) ℂ)
    (S : Matrix ((Fin D ⊕ Fin N) ⊕ Fin n) ((Fin D ⊕ Fin N) ⊕ Fin n) ℂ) :
    ‖matOp 2 (S.submatrix (assocEquiv D N n) (assocEquiv D N n) -
        fromBlocks t 0 0 (0 : Matrix (Fin (N + n)) (Fin (N + n)) ℂ))‖ ≤
      ‖matOp 2 (S - fromBlocks s₁ 0 0 (0 : Matrix (Fin n) (Fin n) ℂ))‖ +
        ‖matOp 2 (s₁ - fromBlocks t 0 0 (0 : Matrix (Fin N) (Fin N) ℂ))‖ := by
  have h0 : fromBlocks t 0 0 (0 : Matrix (Fin (N + n)) (Fin (N + n)) ℂ) =
      (fromBlocks (fromBlocks t 0 0 (0 : Matrix (Fin N) (Fin N) ℂ)) 0 0
        (0 : Matrix (Fin n) (Fin n) ℂ)).submatrix (assocEquiv D N n) (assocEquiv D N n) := by
    rw [submatrix_assocEquiv_fromBlocks, fromBlocks_zero, submatrix_zero]
    rfl
  have hsplit : S.submatrix (assocEquiv D N n) (assocEquiv D N n) -
      fromBlocks t 0 0 (0 : Matrix (Fin (N + n)) (Fin (N + n)) ℂ) =
      (S - fromBlocks s₁ 0 0 (0 : Matrix (Fin n) (Fin n) ℂ)).submatrix (assocEquiv D N n)
        (assocEquiv D N n) +
        (fromBlocks (s₁ - fromBlocks t 0 0 (0 : Matrix (Fin N) (Fin N) ℂ)) 0 0
          (0 : Matrix (Fin n) (Fin n) ℂ)).submatrix (assocEquiv D N n) (assocEquiv D N n) := by
    rw [h0]
    have h1 : fromBlocks (s₁ - fromBlocks t 0 0 (0 : Matrix (Fin N) (Fin N) ℂ)) 0 0
        (0 : Matrix (Fin n) (Fin n) ℂ) = fromBlocks s₁ 0 0 (0 : Matrix (Fin n) (Fin n) ℂ) -
          fromBlocks (fromBlocks t 0 0 (0 : Matrix (Fin N) (Fin N) ℂ)) 0 0 0 := by
      ext (i | i) (j | j) <;> simp
    rw [h1]
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, submatrix_apply]
    abel
  rw [hsplit, matOp_add]
  refine (norm_add_le _ _).trans (le_of_eq ?_)
  rw [norm_matOp_submatrix, norm_matOp_submatrix, norm_matOp_fromBlocks_zero]

/-- The recovery errors survive one more enlargement. -/
theorem norm_aeval_assoc_le {D N n : ℕ} (s₁ : Matrix (Fin D ⊕ Fin N) (Fin D ⊕ Fin N) ℂ)
    (S : Matrix ((Fin D ⊕ Fin N) ⊕ Fin n) ((Fin D ⊕ Fin N) ⊕ Fin n) ℂ) {b : ℂ[X]}
    (hb : b.coeff 0 = 0) {R : ℝ} (hS : ‖matOp 2 S‖ ≤ R) (hs₁ : ‖matOp 2 s₁‖ ≤ R) :
    ‖aeval (matOp 2 (S.submatrix (assocEquiv D N n) (assocEquiv D N n))) b‖ ≤
      ‖aeval (matOp 2 s₁) b‖ +
        lipConst b R * ‖matOp 2 (S - fromBlocks s₁ 0 0 (0 : Matrix (Fin n) (Fin n) ℂ))‖ := by
  rw [norm_aeval_matOp_submatrix]
  have hF : ‖matOp 2 (fromBlocks s₁ 0 0 (0 : Matrix (Fin n) (Fin n) ℂ))‖ ≤ R := by
    rw [norm_matOp_fromBlocks_zero]
    exact hs₁
  have h1 := norm_aeval_sub_aeval_le b hS hF
  rw [← matOp_sub] at h1
  calc _ ≤ ‖aeval (matOp 2 (fromBlocks s₁ 0 0 (0 : Matrix (Fin n) (Fin n) ℂ))) b‖ +
        ‖aeval (matOp 2 S) b -
          aeval (matOp 2 (fromBlocks s₁ 0 0 (0 : Matrix (Fin n) (Fin n) ℂ))) b‖ :=
          norm_le_insert' _ _
    _ ≤ _ := by
        rw [norm_aeval_fromBlocks_zero s₁ hb]
        exact add_le_add le_rfl h1

end Norms

theorem submatrix_pow_equiv {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (e : κ ≃ ι) (Y : Matrix ι ι ℂ) (k : ℕ) : (Y.submatrix e e) ^ k = (Y ^ k).submatrix e e := by
  have h : ∀ Z : Matrix ι ι ℂ, Z.submatrix e e = Matrix.reindexAlgEquiv ℂ ℂ e.symm Z := fun Z => by
    rw [Matrix.coe_reindexAlgEquiv, reindex_apply, Equiv.symm_symm]
  rw [h, h, map_pow]

theorem isNilpotent_submatrix_equiv {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] (e : κ ≃ ι) {Y : Matrix ι ι ℂ} (hY : IsNilpotent Y) :
    IsNilpotent (Y.submatrix e e) := by
  have h := isNilpotent_reindex e.symm hY
  rwa [reindex_apply, Equiv.symm_symm] at h

theorem coeff_zero_comp_sub_X {r f : ℂ[X]} (hr : r.coeff 0 = 0) (hf : f.coeff 0 = 0) :
    (r.comp f - X).coeff 0 = 0 := by
  rw [coeff_sub, coeff_zero_comp hr hf, coeff_X_zero, sub_zero]

/-! ### The idle steps and the refinement of one round -/

/-- The statement of Lemma `idle` (`exists_idle`) at order `q`. -/
def IdleStatement (q : ℕ) : Prop :=
  ∀ (d D : ℕ), 0 < d → ∀ (t G : Matrix (Fin d) (Fin d) ℂ) (e : Fin d → ℂ), IsNilpotent t →
    IsGraded q t G e → ∀ (θ h : ℝ) (𝓕 : Set ℂ[X]), StarFamily q D θ h 𝓕 → ∀ (δ ε : ℝ),
    0 < δ → 0 < ε →
    ∃ (n : ℕ) (S G' : Matrix (Fin d ⊕ Fin n) (Fin d ⊕ Fin n) ℂ) (e' : Fin d ⊕ Fin n → ℂ)
      (Wf : Matrix (Fin n) (Fin n) ℂ) (𝓡 : Finset ℂ[X]),
      IsNilpotent S ∧ IsGraded q S G' e' ∧ Wf ∈ Matrix.unitaryGroup (Fin n) ℂ ∧
      G' = fromBlocks G 0 0 Wf ∧ ‖matOp 2 S - matOp 2 (fromBlocks t 0 0 0)‖ < δ ∧
      (∀ r ∈ 𝓡, r.coeff 0 = 0) ∧
      ∀ f ∈ 𝓕, ∃ r ∈ 𝓡, ‖aeval (matOp 2 S) (r.comp f - X)‖ < ε

/-- **The idle steps of one round**: one intermediate step per piece of the family; the closeness
of each step is chosen after the recovery lists of the earlier pieces. -/
theorem exists_idleSteps {q : ℕ} (hidle : IdleStatement q) {D Dp : ℕ} (hD : 0 < D) :
    ∀ (n : ℕ) (piece : Fin n → Set ℂ[X]) (θ h : Fin n → ℝ),
    (∀ i, StarFamily q Dp (θ i) (h i) (piece i)) →
    ∀ (t Gt : Matrix (Fin D) (Fin D) ℂ) (et : Fin D → ℂ), IsNilpotent t → IsGraded q t Gt et →
    ∀ (η ε : ℝ), 0 < η → 0 < ε →
    ∃ (N : ℕ) (s Gs : Matrix (Fin D ⊕ Fin N) (Fin D ⊕ Fin N) ℂ) (es : Fin D ⊕ Fin N → ℂ)
      (W : Matrix (Fin N) (Fin N) ℂ) (𝓡 : Finset ℂ[X]),
      IsNilpotent s ∧ IsGraded q s Gs es ∧ W ∈ Matrix.unitaryGroup (Fin N) ℂ ∧
      Gs = fromBlocks Gt 0 0 W ∧
      ‖matOp 2 (s - fromBlocks t 0 0 (0 : Matrix (Fin N) (Fin N) ℂ))‖ < η ∧
      (∀ r ∈ 𝓡, r.coeff 0 = 0) ∧
      ∀ i, ∀ f ∈ piece i, ∃ r ∈ 𝓡, ‖aeval (matOp 2 s) (r.comp f - X)‖ < ε := by
  intro n
  induction n with
  | zero =>
    intro piece θ h hp t Gt et ht hg η ε hη hε
    have hempty : StarFamily q Dp 0 1 (∅ : Set ℂ[X]) :=
      ⟨one_pos, by rw [Set.image_empty]; exact isCompact_empty, fun f hf => hf.elim⟩
    obtain ⟨N, S, G', e', Wf, -, hSnil, hSg, hWf, hG', hS, -, -⟩ :=
      hidle D Dp hD t Gt et ht hg 0 1 ∅ hempty η 1 hη one_pos
    refine ⟨N, S, G', e', Wf, ∅, hSnil, hSg, hWf, hG', ?_,
      fun r hr => absurd hr (Finset.notMem_empty r), fun i => i.elim0⟩
    rwa [matOp_sub]
  | succ n ih =>
    intro piece θ h hp t Gt et ht hg η ε hη hε
    -- the first `n` pieces, with half the tolerances
    obtain ⟨N₁, s₁, Gs₁, es₁, W₁, 𝓡₁, hs₁nil, hs₁g, hW₁, hGs₁, hs₁, h𝓡₁0, h𝓡₁⟩ :=
      ih (fun i => piece i.castSucc) (fun i => θ i.castSucc) (fun i => h i.castSucc)
        (fun i => hp i.castSucc) t Gt et ht hg (η / 2) (ε / 2) (half_pos hη) (half_pos hε)
    -- a Lipschitz bound for the recovery errors of all pieces with the list `𝓡₁`
    obtain ⟨M, hM⟩ := exists_coeff_le_of_pieces hp
    obtain ⟨R, hR⟩ : ∃ R : ℝ, R = ‖matOp 2 t‖ + η + 1 := ⟨_, rfl⟩
    have hR1 : 1 ≤ R := by rw [hR]; linarith [norm_nonneg (matOp 2 t)]
    obtain ⟨L, hL0, hL⟩ := exists_lipConst_comp_le hR1 (⋃ i, piece i)
      (fun f hf => by obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hf; exact hM i f hi) 𝓡₁
    -- the last piece, with a closeness small against `L`
    obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = min (η / 2) (ε / 2 / (L + 1)) := ⟨_, rfl⟩
    have hδ0 : 0 < δ := by rw [hδ]; exact lt_min (half_pos hη) (by positivity)
    have hδη : δ ≤ η / 2 := by rw [hδ]; exact min_le_left _ _
    have hδL : L * δ ≤ ε / 2 := by
      have h1 : δ ≤ ε / 2 / (L + 1) := by rw [hδ]; exact min_le_right _ _
      rw [le_div_iff₀ (by linarith)] at h1
      nlinarith
    obtain ⟨n', S, G', e', Wf, 𝓡₂, hSnil, hSg, hWf, hG', hS, h𝓡₂0, h𝓡₂⟩ :=
      hidle (D + N₁) Dp (by omega) (s₁.submatrix finSumFinEquiv.symm finSumFinEquiv.symm)
        (Gs₁.submatrix finSumFinEquiv.symm finSumFinEquiv.symm) (es₁ ∘ finSumFinEquiv.symm)
        (isNilpotent_submatrix_equiv _ hs₁nil) (hs₁g.reindex finSumFinEquiv.symm)
        (θ (Fin.last n)) (h (Fin.last n)) (piece (Fin.last n)) (hp (Fin.last n)) δ ε hδ0 hε
    -- back to the coordinates `(Fin D ⊕ Fin N₁) ⊕ Fin n'`, then `Fin D ⊕ Fin (N₁ + n')`
    obtain ⟨σ₂, hσ₂⟩ : ∃ σ₂ : (Fin D ⊕ Fin N₁) ⊕ Fin n' ≃ Fin (D + N₁) ⊕ Fin n',
        σ₂ = Equiv.sumCongr finSumFinEquiv (Equiv.refl _) := ⟨_, rfl⟩
    have hblock : ∀ (Y : Matrix (Fin D ⊕ Fin N₁) (Fin D ⊕ Fin N₁) ℂ)
        (C : Matrix (Fin n') (Fin n') ℂ),
        (fromBlocks (Y.submatrix finSumFinEquiv.symm finSumFinEquiv.symm) 0 0 C).submatrix σ₂ σ₂ =
          fromBlocks Y 0 0 C := by
      intro Y C
      rw [hσ₂]
      ext (i | i) (j | j) <;> simp
    obtain ⟨S₂, hS₂⟩ : ∃ S₂ : Matrix ((Fin D ⊕ Fin N₁) ⊕ Fin n') ((Fin D ⊕ Fin N₁) ⊕ Fin n') ℂ,
        S₂ = S.submatrix σ₂ σ₂ := ⟨_, rfl⟩
    have hS₂near : ‖matOp 2 (S₂ - fromBlocks s₁ 0 0 (0 : Matrix (Fin n') (Fin n') ℂ))‖ < δ := by
      have h1 : S₂ - fromBlocks s₁ 0 0 (0 : Matrix (Fin n') (Fin n') ℂ) =
          (S - fromBlocks (s₁.submatrix finSumFinEquiv.symm finSumFinEquiv.symm) 0 0 0).submatrix
            σ₂ σ₂ := by
        rw [hS₂, ← hblock s₁ 0]
        ext i j
        simp only [Matrix.sub_apply, submatrix_apply]
      rw [h1, norm_matOp_submatrix, matOp_sub]
      exact hS
    have hτ : ∀ Y : Matrix (Fin (D + N₁) ⊕ Fin n') (Fin (D + N₁) ⊕ Fin n') ℂ,
        Y.submatrix ((assocEquiv D N₁ n').trans σ₂) ((assocEquiv D N₁ n').trans σ₂) =
          (Y.submatrix σ₂ σ₂).submatrix (assocEquiv D N₁ n') (assocEquiv D N₁ n') := fun Y => by
      rw [Matrix.submatrix_submatrix]
      rfl
    -- norms
    have hs₁R : ‖matOp 2 s₁‖ ≤ ‖matOp 2 t‖ + η / 2 := by
      have h1 := norm_le_insert' (matOp 2 s₁)
        (matOp 2 (fromBlocks t 0 0 (0 : Matrix (Fin N₁) (Fin N₁) ℂ)))
      rw [← matOp_sub, norm_matOp_fromBlocks_zero] at h1
      linarith
    have hS₂R : ‖matOp 2 S₂‖ ≤ R := by
      have h1 := norm_le_insert' (matOp 2 S₂)
        (matOp 2 (fromBlocks s₁ 0 0 (0 : Matrix (Fin n') (Fin n') ℂ)))
      rw [← matOp_sub, norm_matOp_fromBlocks_zero] at h1
      rw [hR]
      linarith
    refine ⟨N₁ + n', S.submatrix ((assocEquiv D N₁ n').trans σ₂) ((assocEquiv D N₁ n').trans σ₂),
      G'.submatrix ((assocEquiv D N₁ n').trans σ₂) ((assocEquiv D N₁ n').trans σ₂),
      e' ∘ ((assocEquiv D N₁ n').trans σ₂),
      (fromBlocks W₁ 0 0 Wf).submatrix finSumFinEquiv.symm finSumFinEquiv.symm, 𝓡₁ ∪ 𝓡₂,
      isNilpotent_submatrix_equiv _ hSnil, hSg.reindex _,
      submatrix_mem_unitaryGroup (fromBlocks_mem_unitaryGroup hW₁ hWf) _, ?_, ?_, ?_, ?_⟩
    · rw [hτ, hG', hGs₁, hblock, submatrix_assocEquiv_fromBlocks]
    · rw [hτ, ← hS₂]
      refine (norm_matOp_assoc_sub_le t s₁ S₂).trans_lt ?_
      linarith
    · intro r hr
      rcases Finset.mem_union.1 hr with hr | hr
      · exact h𝓡₁0 r hr
      · exact h𝓡₂0 r hr
    · intro i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · intro f hf
        obtain ⟨r, hr, hrf⟩ := h𝓡₂ f hf
        refine ⟨r, Finset.mem_union_right _ hr, ?_⟩
        rw [norm_aeval_matOp_submatrix]
        exact hrf
      · intro f hf
        obtain ⟨r, hr, hrf⟩ := h𝓡₁ j f hf
        refine ⟨r, Finset.mem_union_left _ hr, ?_⟩
        have hb := coeff_zero_comp_sub_X (h𝓡₁0 r hr) ((hp j.castSucc).2.2 f hf).1
        have hLb : lipConst (r.comp f - X) R ≤ L :=
          hL f (Set.mem_iUnion.2 ⟨j.castSucc, hf⟩) r hr
        rw [hτ, ← hS₂]
        refine (norm_aeval_assoc_le s₁ S₂ hb hS₂R (by rw [hR]; linarith)).trans_lt ?_
        have h1 : lipConst (r.comp f - X) R *
            ‖matOp 2 (S₂ - fromBlocks s₁ 0 0 (0 : Matrix (Fin n') (Fin n') ℂ))‖ ≤ L * δ :=
          mul_le_mul hLb hS₂near.le (norm_nonneg _) hL0
        linarith

/-- **The enlargement of one round**: the idle steps for the pieces of `𝓕`, then the change of
grading order from `q` to `q'`. -/
theorem exists_enlarge {q q' : ℕ} (hq : 0 < q) (hq' : 0 < q') (hqq' : q ∣ q')
    (hidle : IdleStatement q) {D : ℕ} (hD : 0 < D) {t Gt : Matrix (Fin D) (Fin D) ℂ}
    {et : Fin D → ℂ} (ht : IsNilpotent t) (hg : IsGraded q t Gt et) {𝓕 : Set ℂ[X]}
    (h𝓕 : FamilyOK q 𝓕) {η ρ : ℝ} (hη : 0 < η) (hρ : 0 < ρ) :
    ∃ (N : ℕ) (s Gs : Matrix (Fin D ⊕ Fin N) (Fin D ⊕ Fin N) ℂ) (es : Fin D ⊕ Fin N → ℂ)
      (W : Matrix (Fin N) (Fin N) ℂ) (Λ' : ℝ),
      IsNilpotent s ∧ IsGraded q' s Gs es ∧ W ∈ Matrix.unitaryGroup (Fin N) ℂ ∧
      Gs ^ (q' / q) = fromBlocks Gt 0 0 W ∧
      ‖matOp 2 (s - fromBlocks t 0 0 (0 : Matrix (Fin N) (Fin N) ℂ))‖ ≤ η ∧
      ∀ f ∈ 𝓕, ∃ r : ℂ[X], r.coeff 0 = 0 ∧ ‖aeval (matOp 2 s) (r.comp f - X)‖ ≤ ρ ∧
        lipConst (r.comp f - X) (5 + 1) ≤ Λ' := by
  obtain ⟨n, Dp, piece, θ, h, hcov, hp⟩ := h𝓕
  obtain ⟨N₁, s₁, Gs₁, es₁, W₁, 𝓡, hs₁nil, hs₁g, hW₁, hGs₁, hs₁, h𝓡0, h𝓡⟩ :=
    exists_idleSteps hidle hD n piece θ h hp t Gt et ht hg (η / 2) (ρ / 2) (half_pos hη)
      (half_pos hρ)
  obtain ⟨M, hM⟩ := exists_coeff_le_of_pieces hp
  have hmem : ∀ f ∈ ⋃ i, piece i, f.natDegree ≤ Dp ∧ ∀ j, ‖f.coeff j‖ ≤ M := fun f hf => by
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hf
    exact hM i f hi
  obtain ⟨R, hR⟩ : ∃ R : ℝ, R = ‖matOp 2 t‖ + η + 1 := ⟨_, rfl⟩
  have hR1 : 1 ≤ R := by rw [hR]; linarith [norm_nonneg (matOp 2 t)]
  obtain ⟨L, hL0, hL⟩ := exists_lipConst_comp_le hR1 _ hmem 𝓡
  obtain ⟨Λ', -, hΛ'⟩ := exists_lipConst_comp_le (by norm_num : (1 : ℝ) ≤ 5 + 1) _ hmem 𝓡
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = min (η / 2) (ρ / 2 / (L + 1)) := ⟨_, rfl⟩
  have hδ0 : 0 < δ := by rw [hδ]; exact lt_min (half_pos hη) (by positivity)
  have hδη : δ ≤ η / 2 := by rw [hδ]; exact min_le_left _ _
  have hδL : L * δ ≤ ρ / 2 := by
    have h1 : δ ≤ ρ / 2 / (L + 1) := by rw [hδ]; exact min_le_right _ _
    rw [le_div_iff₀ (by linarith)] at h1
    nlinarith
  obtain ⟨n₂, S, G₂, e₂, Wf, hSnil, hSg, hWf, hG₂, hS⟩ :=
    RefineChain.exists_refinement hq hq' hqq' hs₁nil hs₁g hδ0
  rw [← matOp_sub] at hS
  have hs₁R : ‖matOp 2 s₁‖ ≤ ‖matOp 2 t‖ + η / 2 := by
    have h1 := norm_le_insert' (matOp 2 s₁)
      (matOp 2 (fromBlocks t 0 0 (0 : Matrix (Fin N₁) (Fin N₁) ℂ)))
    rw [← matOp_sub, norm_matOp_fromBlocks_zero] at h1
    linarith
  have hSR : ‖matOp 2 S‖ ≤ R := by
    have h1 := norm_le_insert' (matOp 2 S)
      (matOp 2 (fromBlocks s₁ 0 0 (0 : Matrix (Fin n₂) (Fin n₂) ℂ)))
    rw [← matOp_sub, norm_matOp_fromBlocks_zero] at h1
    rw [hR]
    linarith
  refine ⟨N₁ + n₂, S.submatrix (assocEquiv D N₁ n₂) (assocEquiv D N₁ n₂),
    G₂.submatrix (assocEquiv D N₁ n₂) (assocEquiv D N₁ n₂), e₂ ∘ assocEquiv D N₁ n₂,
    (fromBlocks W₁ 0 0 Wf).submatrix finSumFinEquiv.symm finSumFinEquiv.symm, Λ',
    isNilpotent_submatrix_equiv _ hSnil, hSg.reindex _,
    submatrix_mem_unitaryGroup (fromBlocks_mem_unitaryGroup hW₁ hWf) _, ?_, ?_, ?_⟩
  · rw [submatrix_pow_equiv, hG₂, hGs₁, submatrix_assocEquiv_fromBlocks]
  · refine (norm_matOp_assoc_sub_le t s₁ S).trans ?_
    linarith
  · intro f hf
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 (hcov hf)
    obtain ⟨r, hr, hrf⟩ := h𝓡 i f hi
    have hb := coeff_zero_comp_sub_X (h𝓡0 r hr) ((hp i).2.2 f hi).1
    have hmemf : f ∈ ⋃ i, piece i := Set.mem_iUnion.2 ⟨i, hi⟩
    refine ⟨r, h𝓡0 r hr, ?_, hΛ' f hmemf r hr⟩
    refine (norm_aeval_assoc_le s₁ S hb hSR (by rw [hR]; linarith)).trans ?_
    have h1 : lipConst (r.comp f - X) R *
        ‖matOp 2 (S - fromBlocks s₁ 0 0 (0 : Matrix (Fin n₂) (Fin n₂) ℂ))‖ ≤ L * δ :=
      mul_le_mul (hL f hmemf r hr) hS.le (norm_nonneg _) hL0
    linarith

/-! ### The grading of the composite step -/

theorem inl_notMem_range_trans {ι₀ ι κ ι'' : Type*} (σ : ι ⊕ κ ≃ ι'') (ch : ι₀ × Fin 2 ↪ ι)
    (r : Roots ch) : σ (Sum.inl r.1) ∉ Set.range (ch.trans (inlEmb σ)) := by
  rintro ⟨j, hj⟩
  have hj' : σ (Sum.inl (ch j)) = σ (Sum.inl r.1) := hj
  exact r.2 ⟨j, Sum.inl_injective (σ.injective hj')⟩

section Composite

variable {ι₀ ι κ ι'' : Type*} [Fintype ι₀] [DecidableEq ι₀] [Fintype ι] [DecidableEq ι]
  [Fintype κ] [DecidableEq κ] [Fintype ι''] [DecidableEq ι'']

omit [DecidableEq κ] in
/-- A block-diagonal matrix `M ⊕ Z` acts on the old coordinates through `M`. -/
theorem resLp_matOp_reindex_fromBlocks (σ : ι ⊕ κ ≃ ι'') (M : Matrix ι ι ℂ) (Z : Matrix κ κ ℂ)
    (y : FinLp 2 ι'') :
    resLp 2 σ (matOp 2 (reindex σ σ (fromBlocks M 0 0 Z)) y) = matOp 2 M (resLp 2 σ y) := by
  ext i
  rw [resLp_apply, matOp_reindex_apply, Equiv.symm_apply_apply, fromBlocks_mulVec,
    matOp_apply_apply]
  simp [Function.comp_def]
  rfl

omit [DecidableEq ι] in
/-- A block-diagonal matrix `M ⊕ Z` acts on the new coordinates through `Z`. -/
theorem resLp_swap_matOp_reindex_fromBlocks (σ : ι ⊕ κ ≃ ι'') (M : Matrix ι ι ℂ)
    (Z : Matrix κ κ ℂ) (y : FinLp 2 ι'') :
    resLp 2 ((Equiv.sumComm κ ι).trans σ) (matOp 2 (reindex σ σ (fromBlocks M 0 0 Z)) y) =
      matOp 2 Z (resLp 2 ((Equiv.sumComm κ ι).trans σ) y) := by
  ext k
  rw [resLp_apply, Equiv.trans_apply, Equiv.sumComm_apply, Sum.swap_inl, matOp_reindex_apply,
    Equiv.symm_apply_apply, fromBlocks_mulVec, matOp_apply_apply]
  simp [Function.comp_def]
  rfl

omit [DecidableEq ι] [DecidableEq κ] [DecidableEq ι''] in
/-- The squared norm is the sum over the old and the new coordinates. -/
theorem norm_sq_eq_resLp_add (σ : ι ⊕ κ ≃ ι'') (y : FinLp 2 ι'') :
    ‖y‖ ^ 2 = ‖resLp 2 σ y‖ ^ 2 + ‖resLp 2 ((Equiv.sumComm κ ι).trans σ) y‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, ← σ.sum_comp,
    Fintype.sum_sum_type]
  simp only [resLp_apply, Equiv.trans_apply, Equiv.sumComm_apply, Sum.swap_inl]

omit [Fintype κ] [DecidableEq κ] in
/-- The middle vectors of the enlarged step restrict to middle vectors of the old step. -/
theorem resLp_midVec (σ : ι ⊕ κ ≃ ι'') (ch : ι₀ × Fin 2 ↪ ι)
    (c : FinLp 2 (Roots (ch.trans (inlEmb σ)))) :
    resLp 2 σ ((coordStep 2 two_ne_top_ennreal (ch.trans (inlEmb σ))).midVec c) =
      (coordStep 2 two_ne_top_ennreal ch).midVec
        (WithLp.toLp 2 fun r : Roots ch => c ⟨σ (Sum.inl r.1), inl_notMem_range_trans σ ch r⟩) := by
  refine PiLp.ext (forall_coord (ch := ch) (fun i => ?_) (fun i => ?_) (fun r => ?_))
  · have h : σ (Sum.inl (ch (i, 0))) = (ch.trans (inlEmb σ)) (i, 0) := rfl
    rw [resLp_apply, h, OrdStep.midVec, OrdStep.midVec, coordStep_tri_apply_zero,
      coordStep_tri_apply_zero]
  · have h : σ (Sum.inl (ch (i, 1))) = (ch.trans (inlEmb σ)) (i, 1) := rfl
    rw [resLp_apply, h, OrdStep.midVec, OrdStep.midVec, coordStep_tri_apply_one,
      coordStep_tri_apply_one]
  · have h : σ (Sum.inl r.1) =
        (⟨σ (Sum.inl r.1), inl_notMem_range_trans σ ch r⟩ : Roots (ch.trans (inlEmb σ))).1 := rfl
    rw [resLp_apply, h, OrdStep.midVec, OrdStep.midVec, coordStep_tri_apply_root,
      coordStep_tri_apply_root]

/-- **The grading of the composite step.** If `M` acts as `diag (A, W₁, B)` on the old step,
`W₁` isometric, and `Z` is unitary, then `M ⊕ Z` acts as `diag (A, W, B)` on the enlarged step
for an isometry `W` of the roots. -/
theorem exists_diag_reindex_fromBlocks (σ : ι ⊕ κ ≃ ι'') (ch : ι₀ × Fin 2 ↪ ι)
    {M : Matrix ι ι ℂ} {A B : FinLp 2 ι₀ →L[ℂ] FinLp 2 ι₀}
    {W₁ : FinLp 2 (Roots ch) →L[ℂ] FinLp 2 (Roots ch)} (hW₁ : ∀ y, ‖W₁ y‖ = ‖y‖)
    (hM : matOp 2 M = (coordStep 2 two_ne_top_ennreal ch).diag A W₁ B)
    {Z : Matrix κ κ ℂ} (hZ : Z ∈ Matrix.unitaryGroup κ ℂ) :
    ∃ W : FinLp 2 (Roots (ch.trans (inlEmb σ))) →L[ℂ] FinLp 2 (Roots (ch.trans (inlEmb σ))),
      (∀ y, ‖W y‖ = ‖y‖) ∧
      matOp 2 (reindex σ σ (fromBlocks M 0 0 Z)) =
        (coordStep 2 two_ne_top_ennreal (ch.trans (inlEmb σ))).diag A W B := by
  set S := coordStep 2 two_ne_top_ennreal ch with hS
  set S' := coordStep 2 two_ne_top_ennreal (ch.trans (inlEmb σ)) with hS'
  set Xop := matOp 2 (reindex σ σ (fromBlocks M 0 0 Z)) with hXop
  have hmidVec_add : ∀ c c', S'.midVec (c + c') = S'.midVec c + S'.midVec c' := fun c c' => by
    rw [OrdStep.midVec, OrdStep.midVec, OrdStep.midVec, ← OrdStep.tri_add, add_zero]
  have hmidVec_smul : ∀ (a : ℂ) c, S'.midVec (a • c) = a • S'.midVec c := fun a c => by
    rw [OrdStep.midVec, OrdStep.midVec, ← OrdStep.tri_smul, smul_zero]
  let Wl : FinLp 2 (Roots (ch.trans (inlEmb σ))) →ₗ[ℂ] FinLp 2 (Roots (ch.trans (inlEmb σ))) :=
    { toFun := fun c => S'.mid (Xop (S'.midVec c))
      map_add' := fun c c' => by
        ext r
        rw [PiLp.add_apply, coordStep_mid, coordStep_mid, coordStep_mid, hmidVec_add, map_add,
          PiLp.add_apply]
      map_smul' := fun a c => by
        ext r
        rw [PiLp.smul_apply, coordStep_mid, coordStep_mid, hmidVec_smul, map_smul,
          PiLp.smul_apply, RingHom.id_apply] }
  let W := LinearMap.toContinuousLinearMap Wl
  have hWapply : ∀ c, W c = S'.mid (Xop (S'.midVec c)) := fun c => rfl
  -- `Xop` maps middle vectors to middle vectors
  have hXmid : ∀ c, Xop (S'.midVec c) = S'.midVec (W c) := by
    intro c
    have hres : resLp 2 σ (Xop (S'.midVec c)) = S.midVec (W₁ (WithLp.toLp 2
        fun r : Roots ch => c ⟨σ (Sum.inl r.1), inl_notMem_range_trans σ ch r⟩)) := by
      rw [hXop, resLp_matOp_reindex_fromBlocks, resLp_midVec, hM, OrdStep.diag_midVec]
    have hfst : S'.fst (Xop (S'.midVec c)) = 0 := by
      rw [hS', coordStep_trans_fst, ← hS, hres, OrdStep.midVec, OrdStep.fst_tri]
    have hlst : S'.lst (Xop (S'.midVec c)) = 0 := by
      rw [hS', coordStep_trans_lst, ← hS, hres, OrdStep.midVec, OrdStep.lst_tri]
    calc Xop (S'.midVec c) = S'.tri (S'.fst (Xop (S'.midVec c))) (S'.mid (Xop (S'.midVec c)))
          (S'.lst (Xop (S'.midVec c))) := (S'.tri_fst_mid_lst _).symm
      _ = S'.midVec (W c) := by rw [hfst, hlst, hWapply]; rfl
  refine ⟨W, fun c => ?_, ?_⟩
  · -- `W` is an isometry
    have hnorm : ‖Xop (S'.midVec c)‖ ^ 2 = ‖S'.midVec c‖ ^ 2 := by
      rw [norm_sq_eq_resLp_add σ (Xop (S'.midVec c)), norm_sq_eq_resLp_add σ (S'.midVec c), hXop,
        resLp_matOp_reindex_fromBlocks, resLp_swap_matOp_reindex_fromBlocks,
        norm_matOp_unitary_apply hZ, resLp_midVec, hM, OrdStep.diag_midVec,
        OrdStep.norm_midVec, OrdStep.norm_midVec, hW₁]
    have h1 : ‖Xop (S'.midVec c)‖ = ‖S'.midVec c‖ :=
      (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 hnorm
    rw [hXmid, OrdStep.norm_midVec, OrdStep.norm_midVec] at h1
    exact h1
  · -- the action on the enlarged step
    ext1 y
    have hy : y = S'.tri (S'.fst y) 0 (S'.lst y) + S'.midVec (S'.mid y) := by
      rw [OrdStep.midVec, ← OrdStep.tri_add, add_zero, zero_add, add_zero,
        OrdStep.tri_fst_mid_lst]
    have hside : Xop (S'.tri (S'.fst y) 0 (S'.lst y)) = S'.tri (A (S'.fst y)) 0 (B (S'.lst y)) := by
      rw [hS', coordStep_trans_tri_zero, hXop, matOp_reindex_fromBlocks_extLp, ← hS, hM,
        OrdStep.diag_tri, map_zero, ← coordStep_trans_tri_zero]
    rw [OrdStep.diag_apply]
    conv_lhs => rw [hy]
    rw [map_add, hside, hXmid, OrdStep.midVec, ← OrdStep.tri_add, add_zero, zero_add, add_zero]

end Composite

/-! ### One round -/

/-- **One round of the prime construction**, from the statement of Lemma `idle`: the graded copy
of `st.T` at order `q`, then the idle steps for the pieces of `𝓕` and the change of grading order
on the copy (`exists_enlarge`). The new coordinates are extra roots, as in the power steps. -/
theorem exists_prStep_of {q q' m : ℕ} (hq : 0 < q) (hq' : 0 < q') (hqq' : q ∣ q')
    (hidle : IdleStatement q) (st : Stage 2 m) (hd : 0 < st.d)
    {G : Matrix (Fin st.d) (Fin st.d) ℂ} {e : Fin st.d → ℂ} (hg : IsGraded q st.T G e)
    {𝓕 : Set ℂ[X]} (h𝓕 : FamilyOK q 𝓕) (Λ : ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ (o : StepOut 2 two_ne_top_ennreal {0} st) (G' : Matrix (Fin o.nx.d) (Fin o.nx.d) ℂ)
      (e' : Fin o.nx.d → ℂ) (W : FinLp 2 (Roots o.ch) →L[ℂ] FinLp 2 (Roots o.ch)) (Λ' : ℝ),
      IsGraded q' o.nx.T G' e' ∧ o.V = 0 ∧ o.r * Λ ≤ ρ ∧ (∀ y, ‖W y‖ = ‖y‖) ∧
      matOp 2 G' ^ (q' / q) =
        (coordStep 2 two_ne_top_ennreal o.ch).diag (matOp 2 G) W (matOp 2 G) ∧
      ∀ f ∈ 𝓕, ∃ r : ℂ[X], r.coeff 0 = 0 ∧ ‖aeval (matOp 2 o.nx.T) (r.comp f - X)‖ ≤ ρ ∧
        lipConst (r.comp f - X) (5 + 1) ≤ Λ' := by
  have hp : (2 : ℝ≥0∞) ≠ ⊤ := two_ne_top_ennreal
  have hhalf : (0 : ℝ) < (1 / 2) ^ m := by positivity
  have hhalf1 : ((1 : ℝ) / 2) ^ m ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hpow1 : ((1 : ℝ) / 2) ^ (m + 1) = (1 / 2) ^ m / 2 := by rw [pow_succ]; ring
  have hpow2 : ((1 : ℝ) / 2) ^ (m + 2) = (1 / 2) ^ m / 4 := by rw [pow_add]; norm_num; ring
  have h0 : (0 : ℂ) ∈ ({0} : Set ℂ) := Set.mem_singleton 0
  have hK1 : ({0} : Set ℂ) ⊆ Metric.closedBall (-1) 1 := by
    rw [Set.singleton_subset_iff, Metric.mem_closedBall, dist_eq_norm, sub_neg_eq_add, zero_add,
      norm_one]
  have h6 : (0 : ℝ) ≤ 5 + 1 := by norm_num
  /- 1. The resolvent bound, the radius (with `r Λ ≤ ρ`), the requests of the next stage and the
  modified representatives. -/
  obtain ⟨B, r, ρreq', ηreq', Dreq', Areq', hres_t, hB2, hr, hr_le, hrB, hρreq', hρreq_le,
    hηreq', hηreq_le, hDreq_le, hAreq_le, hmod⟩ :=
    exists_stepNumbers 2 isCompact_singleton h0 hK1 st (rcap := ρ / (|Λ| + 1)) (by positivity)
  have hrΛ : r * Λ ≤ ρ := by
    have h1 : r * (|Λ| + 1) ≤ ρ := by rwa [le_div_iff₀ (by positivity)] at hr_le
    calc r * Λ ≤ r * (|Λ| + 1) :=
          mul_le_mul_of_nonneg_left (by linarith [le_abs_self Λ]) hr.le
      _ ≤ ρ := h1
  /- 2. The graded copy (Lemma `graded`) at order `q`, with the lifts of a basis of the actions
  of `st.T` and finitely many witnesses of the new target family. -/
  obtain ⟨Clin, n, fs, hClin, hfs0, hfsne, hbasis⟩ := exists_lift_basis (matOp 2 st.T)
  have hClin0 : 0 < Clin := zero_lt_one.trans_le hClin
  obtain ⟨θ, hθdef⟩ : ∃ x : ℝ, x = (1 / 2) ^ (m + 2) * min st.rmin r := ⟨_, rfl⟩
  obtain ⟨ηl, hηldef⟩ : ∃ x : ℝ, x = (1 / 2) ^ (m + 2) * st.etaFac := ⟨_, rfl⟩
  have hθ : 0 < θ := hθdef ▸ mul_pos (by positivity) (lt_min st.rmin_pos hr)
  have hηl : 0 < ηl := hηldef ▸ mul_pos (by positivity) st.etaFac_pos
  have hθle : θ ≤ (1 / 2) ^ m / 4 := by
    rw [hθdef, ← hpow2]
    exact mul_le_of_le_one_right (by positivity) ((min_le_left _ _).trans st.rmin_le_one)
  obtain ⟨d', ch, S', G₁, e₁, W₁, ⟨i₀, hi₀⟩, hS'nil, hS'g, hW₁, hG₁, hS'inc, hS'lift,
    hS'reach⟩ := exists_gradedCopy 2 hp hq hd st.isNilpotent_T hg (half_pos hθ)
      (div_pos hηl (mul_pos two_pos hClin0))
  have hSold : ‖(coordStep 2 hp ch).diag (matOp 2 st.T) 0 (matOp 2 st.T)‖ ≤
      5 - (1 / 2) ^ m := by
    refine ((coordStep 2 hp ch).norm_diag_le _ _ _).trans
      (max_le st.norm_T_le (max_le ?_ st.norm_T_le))
    rw [norm_zero]
    linarith
  have hS'le : ‖matOp 2 S'‖ ≤ 5 - (1 / 2) ^ m + θ / 2 := by
    have h1 := norm_sub_norm_le (matOp 2 S')
      ((coordStep 2 hp ch).diag (matOp 2 st.T) 0 (matOp 2 st.T))
    linarith
  have hS'6 : ‖matOp 2 S'‖ ≤ 5 + 1 := by linarith
  have hks : ∀ i, ∃ k : ℂ[X], k.coeff 0 = 0 ∧ ‖aeval (matOp 2 S') k -
      (coordStep 2 hp ch).diag (aeval (matOp 2 st.T) (fs i)) 0 0‖ ≤
        ηl / (2 * Clin) * ‖aeval (matOp 2 st.T) (fs i)‖ := by
    intro i
    obtain ⟨k, hk0, hk⟩ := hS'lift (fs i) 0 (hfs0 i) (coeff_zero 0)
    exact ⟨k, hk0, by simpa only [map_zero, norm_zero, add_zero] using hk⟩
  have hks' : ∀ i, ∃ k : ℂ[X], k.coeff 0 = 0 ∧ ‖aeval (matOp 2 S') k -
      (coordStep 2 hp ch).diag 0 0 (aeval (matOp 2 st.T) (fs i))‖ ≤
        ηl / (2 * Clin) * ‖aeval (matOp 2 st.T) (fs i)‖ := by
    intro i
    obtain ⟨k, hk0, hk⟩ := hS'lift 0 (fs i) (coeff_zero 0) (hfs0 i)
    exact ⟨k, hk0, by simpa only [map_zero, norm_zero, zero_add] using hk⟩
  choose ks hks0 hksle using hks
  choose ks' hks'0 hks'le using hks'
  obtain ⟨F, hF0, hF⟩ := (coordStep 2 hp ch).exists_intro_family (matOp 2 S') hS'reach
    (ε := (1 / 2) ^ m / 8) (by positivity)
  /- 3. The margins, before the number of new coordinates is known. -/
  obtain ⟨δlift, hδlift, hδlift_le⟩ := exists_pos_forall_le
    (fun i => ηl / (2 * Clin) * ‖aeval (matOp 2 st.T) (fs i)‖ /
      (lipConst (ks i) (5 + 1) + lipConst (ks' i) (5 + 1) + 1))
    (fun i => by
      have := norm_pos_iff.2 (hfsne i)
      have := lipConst_nonneg (ks i) h6
      have := lipConst_nonneg (ks' i) h6
      positivity)
  obtain ⟨ΛF, hΛFdef⟩ : ∃ x : ℝ, x = ∑ f ∈ F, lipConst f (5 + 1) := ⟨_, rfl⟩
  have hΛF : 0 ≤ ΛF := hΛFdef ▸ Finset.sum_nonneg fun f _ => lipConst_nonneg f h6
  obtain ⟨η, hηdef⟩ : ∃ x : ℝ, x = min (min (θ / 2) δlift) ((1 / 2) ^ m / 8 / (ΛF + 1)) :=
    ⟨_, rfl⟩
  have hη : 0 < η := by
    rw [hηdef]
    exact lt_min (lt_min (half_pos hθ) hδlift) (by positivity)
  have hη1 : η ≤ θ / 2 := by
    rw [hηdef]; exact (min_le_left _ _).trans (min_le_left _ _)
  have hη2 : η ≤ δlift := by
    rw [hηdef]; exact (min_le_left _ _).trans (min_le_right _ _)
  have hη3 : (ΛF + 1) * η ≤ (1 / 2) ^ m / 8 := by
    have h : η ≤ (1 / 2) ^ m / 8 / (ΛF + 1) := by
      rw [hηdef]; exact min_le_right _ _
    rw [le_div_iff₀ (by linarith)] at h
    linarith
  /- 4. The idle steps and the change of grading order on the copy. -/
  obtain ⟨N, s, Gs, es, Wκ, Λ', hsnil, hsg, hWκ, hGs, hs_near, hrec⟩ :=
    exists_enlarge hq hq' hqq' hidle i₀.pos hS'nil hS'g h𝓕 hη hρ
  obtain ⟨σ⟩ : Nonempty (Fin d' ⊕ Fin N ≃ Fin (d' + N)) := ⟨finSumFinEquiv⟩
  have hs_le : ‖matOp 2 s‖ ≤ 5 - (1 / 2) ^ (m + 1) := by
    have h2 := norm_le_insert' (matOp 2 s)
      (matOp 2 (fromBlocks S' 0 0 (0 : Matrix (Fin N) (Fin N) ℂ)))
    rw [← matOp_sub, norm_matOp_fromBlocks_zero] at h2
    rw [hpow1]
    linarith
  have hs6 : ‖matOp 2 s‖ ≤ 5 + 1 := by
    have : (0 : ℝ) < (1 / 2) ^ (m + 1) := by positivity
    linarith
  have hT'le : ‖matOp 2 (reindex σ σ s)‖ ≤ 5 - (1 / 2) ^ (m + 1) := by
    rw [norm_matOp_reindex]
    exact hs_le
  /- 5. The increment, the lifts and the new target family of the enlarged step. -/
  have hinc : ‖matOp 2 (reindex σ σ s) - (coordStep 2 hp (ch.trans (inlEmb σ))).diag
      (matOp 2 st.T) 0 (matOp 2 st.T)‖ ≤ θ := by
    refine (norm_matOp_reindex_sub_diag_le 2 hp ch σ S' s _ _).trans ?_
    linarith
  have hδ : ∀ i, (lipConst (ks i) (5 + 1) + lipConst (ks' i) (5 + 1) + 1) *
      ‖matOp 2 (s - fromBlocks S' 0 0 (0 : Matrix (Fin N) (Fin N) ℂ))‖ ≤
        ηl / (2 * Clin) * ‖aeval (matOp 2 st.T) (fs i)‖ := by
    intro i
    have hpos : 0 < lipConst (ks i) (5 + 1) + lipConst (ks' i) (5 + 1) + 1 := by
      have := lipConst_nonneg (ks i) h6
      have := lipConst_nonneg (ks' i) h6
      positivity
    have h1 := hδlift_le i
    rw [le_div_iff₀ hpos] at h1
    calc _ ≤ (lipConst (ks i) (5 + 1) + lipConst (ks' i) (5 + 1) + 1) * δlift :=
          mul_le_mul_of_nonneg_left (hs_near.trans hη2) hpos.le
      _ = δlift * (lipConst (ks i) (5 + 1) + lipConst (ks' i) (5 + 1) + 1) := mul_comm _ _
      _ ≤ _ := h1
  have hδF : ∀ f ∈ F, lipConst f (5 + 1) *
      ‖matOp 2 (s - fromBlocks S' 0 0 (0 : Matrix (Fin N) (Fin N) ℂ))‖ ≤ (1 / 2) ^ m / 8 := by
    intro f hf
    have h1 : lipConst f (5 + 1) ≤ ΛF := hΛFdef ▸ Finset.single_le_sum
      (f := fun f => lipConst f (5 + 1)) (fun f _ => lipConst_nonneg f h6) hf
    calc _ ≤ ΛF * η := mul_le_mul h1 hs_near (norm_nonneg _) hΛF
      _ ≤ (ΛF + 1) * η := by nlinarith
      _ ≤ _ := hη3
  obtain ⟨Mbd, hMbddef⟩ : ∃ x : ℝ, x = ∑ f ∈ F, ‖aeval (matOp 2 S') f‖ + 1 := ⟨_, rfl⟩
  have hMbd : 0 ≤ Mbd := by
    rw [hMbddef]
    exact add_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _) zero_le_one
  have hintro : ∀ b : FinLp 2 (Fin st.d), ‖b‖ = 1 → ∀ z : FinLp 2 (Fin (d' + N)),
      ∃ f : ℂ[X], f.coeff 0 = 0 ∧ ‖aeval (matOp 2 (reindex σ σ s)) f‖ ≤ Mbd ∧
        ‖aeval (matOp 2 (reindex σ σ s)) f z -
          (coordStep 2 hp (ch.trans (inlEmb σ))).target b z‖ ≤ (1 / 2) ^ m / 4 * ‖z‖ := by
    intro b hb z
    obtain ⟨f, hf0, hfM, hfz⟩ := intro_enlarge 2 hp ch σ S' s hF0 (by positivity) hF
      hs6 hS'6 hδF b hb z
    refine ⟨f, hf0, hfM.trans ?_, hfz.trans_eq ?_⟩
    · rw [hMbddef]
      linarith
    · ring
  -- a new root, also a unit vector of the middle
  have hroot : σ (Sum.inl i₀) ∉ Set.range (ch.trans (inlEmb σ)) := by
    rintro ⟨j, hj⟩
    have hj' : σ (Sum.inl (ch j)) = σ (Sum.inl i₀) := hj
    exact hi₀ ⟨j, Sum.inl_injective (σ.injective hj')⟩
  /- 6. The grading of the next level and the recovery estimates. -/
  obtain ⟨W, hW, hGW⟩ := exists_diag_reindex_fromBlocks σ ch hW₁ hG₁ hWκ
  have hGpow : matOp 2 (reindex σ σ Gs) ^ (q' / q) =
      (coordStep 2 hp (ch.trans (inlEmb σ))).diag (matOp 2 G) W (matOp 2 G) := by
    rw [← matOp_pow, reindex_apply, submatrix_pow_equiv, hGs, ← reindex_apply, hGW]
  have hgrad : IsGraded q' (reindex σ σ s) (reindex σ σ Gs) (es ∘ σ.symm) := by
    rw [reindex_apply, reindex_apply]
    exact hsg.reindex σ.symm
  have hrec' : ∀ f ∈ 𝓕, ∃ r' : ℂ[X], r'.coeff 0 = 0 ∧
      ‖aeval (matOp 2 (reindex σ σ s)) (r'.comp f - X)‖ ≤ ρ ∧
        lipConst (r'.comp f - X) (5 + 1) ≤ Λ' := by
    intro f hf
    obtain ⟨r', hr'0, hr'ρ, hr'Λ⟩ := hrec f hf
    refine ⟨r', hr'0, ?_, hr'Λ⟩
    rw [reindex_apply, norm_aeval_matOp_submatrix]
    exact hr'ρ
  let nx : Stage 2 (m + 1) :=
    { d := d' + N
      T := reindex σ σ s
      isNilpotent_T := isNilpotent_reindex σ hsnil
      norm_T_le := hT'le
      rmin := min st.rmin r
      rmin_pos := lt_min st.rmin_pos hr
      rmin_le_one := (min_le_left _ _).trans st.rmin_le_one
      etaFac := min st.etaFac ((1 / 2) ^ m / (6 * Mbd + 1))
      etaFac_pos := lt_min st.etaFac_pos (div_pos hhalf (by linarith))
      etaFac_le_one := (min_le_left _ _).trans st.etaFac_le_one
      Mmax := max st.Mmax Mbd
      Mmax_nonneg := le_max_of_le_left st.Mmax_nonneg
      ρreq := ρreq'
      ρreq_pos := hρreq'
      ηreq := ηreq'
      ηreq_pos := hηreq'
      Dreq := Dreq'
      Areq := Areq' }
  refine ⟨{
    nx := nx
    ch := ch.trans (inlEmb σ)
    V := 0
    θ := θ
    ηl := ηl
    r := r
    B := B
    Mbd := Mbd
    roots := ⟨_, hroot⟩
    norm_V_le := by rw [norm_zero]; norm_num
    inc := hinc
    θ_le := hθdef.le
    r_pos := hr
    rmin_eq := rfl
    res_t := hres_t
    two_mul_le_B := hB2
    r_mul_B_lt := hrB
    res_V := fun _ _ _ hw => res_zero 2 hw
    eig := eig_zero 2 ⟨_, hroot⟩ m
    ηl_nonneg := hηl.le
    ηl_le := hηldef.le
    etaFac_le := min_le_left _ _
    etaFac_le_Mbd := min_le_right _ _
    lift := lift_enlarge 2 hp ch σ S' s hClin0 hηl.le hbasis hks0 hks'0 hksle hks'le h6 hs6
      hS'6 hδ
    Mbd_nonneg := hMbd
    intro := hintro
    Mmax_le := le_max_left _ _
    Mbd_le_Mmax := le_max_right _ _
    ρreq_le := hρreq_le
    ηreq_le := hηreq_le
    Dreq_le := hDreq_le
    Areq_le := hAreq_le
    poly := fun f hf0 _ _ => poly_zero 2 hρreq'.le hηreq'.le f hf0
    mod := hmod }, reindex σ σ Gs, es ∘ σ.symm, W, Λ', hgrad, rfl, hrΛ, hW, hGpow, hrec'⟩

end PrimeRound

end TransitiveOperators
