module

public import TransitiveOperators.Spectrum.ConstructionStep
public import TransitiveOperators.Polynomial.Twist

/-!
# Cyclic gradings (§12, "Keeping a cyclic grading")

A *grading of order `q`* of a matrix `t` is a matrix `G` with `G ^ q = 1` and `G t = ω t G`,
`ω = e^{2πi/q}`, together with a cyclic vector `e` of `t` fixed by `G`, the order dividing the
dimension (`IsGraded`). This file collects the definition and its elementary properties:

* `IsGraded.mulVec_ne_zero`: a cyclic vector is not killed when the dimension is `≥ 2`;
* `IsGraded.conj`: gradings are carried along changes of coordinates;
* `IsGraded.exists_krylov`: in the Krylov basis `tᵏ e` of a graded nilpotent `t`, `t` is the
  standard shift, `G` is `diag (ωᵏ)` and `e` is the first basis vector;
* `norm_coordStep_diag_apply`: `diag A W A` is an isometry if `A` and `W` are;
* norms in `ℓ^p(ι)`: they only depend on the moduli of the coordinates
  (`finLp_norm_eq_of_forall`), so unimodular diagonal matrices are isometries
  (`norm_matOp_diagonal_apply`); the operator norm is at most the sum of the moduli of the
  entries (`norm_matOp_le_sum`).
-/

@[expose] public section

noncomputable section

open Polynomial Matrix
open scoped ENNReal

namespace TransitiveOperators

theorem two_ne_top_ennreal : (2 : ℝ≥0∞) ≠ ⊤ := ENNReal.ofNat_ne_top

/-- A grading of order dividing `q` of the matrix `t`, with a cyclic vector `e` of grade zero. -/
structure IsGraded (q : ℕ) {ι : Type*} [Fintype ι] [DecidableEq ι] (t G : Matrix ι ι ℂ)
    (e : ι → ℂ) : Prop where
  pow_eq_one : G ^ q = 1
  twist : G * t = rootQ q • (t * G)
  fixed : G *ᵥ e = e
  cyclic : Submodule.span ℂ (Set.range fun k : ℕ => (t ^ k) *ᵥ e) = ⊤
  dvd : q ∣ Fintype.card ι

/-- Powers of a twisting element twist by the powers of the scalar. -/
theorem twist_pow {R : Type*} [Ring R] [Algebra ℂ R] {A B : R} {c : ℂ}
    (h : A * B = c • (B * A)) (n : ℕ) : A ^ n * B = c ^ n • (B * A ^ n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc A ^ (n + 1) * B = A ^ n * (A * B) := by rw [pow_succ, mul_assoc]
      _ = c • ((A ^ n * B) * A) := by rw [h, mul_smul_comm, mul_assoc]
      _ = c ^ (n + 1) • (B * A ^ (n + 1)) := by
        rw [ih, smul_mul_assoc, smul_smul, mul_assoc, ← pow_succ, pow_succ' c]

/-- A twisting element twists the powers of the other factor by the powers of the scalar. -/
theorem twist_pow_right {R : Type*} [Ring R] [Algebra ℂ R] {A B : R} {c : ℂ}
    (h : A * B = c • (B * A)) (n : ℕ) : A * B ^ n = c ^ n • (B ^ n * A) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ B n, ← mul_assoc, ih, smul_mul_assoc, mul_assoc (B ^ n) A B, h, mul_smul_comm,
      smul_smul, ← mul_assoc, ← pow_succ]

theorem pow_mulVec_eq_self {ι : Type*} [Fintype ι] [DecidableEq ι] {G : Matrix ι ι ℂ}
    {e : ι → ℂ} (h : G *ᵥ e = e) (n : ℕ) : (G ^ n) *ᵥ e = e := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, ← Matrix.mulVec_mulVec, h, ih]

/-- A cyclic vector of a matrix in dimension at least two is not killed by it. -/
theorem IsGraded.mulVec_ne_zero {q : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {t G : Matrix ι ι ℂ} {e : ι → ℂ} (h : IsGraded q t G e) (hd : 1 < Fintype.card ι) :
    t *ᵥ e ≠ 0 := by
  intro h0
  -- all the vectors `tᵏ e` lie on the line through `e`
  have hsub : Set.range (fun k : ℕ => (t ^ k) *ᵥ e) ⊆ Submodule.span ℂ {e} := by
    rintro _ ⟨k, rfl⟩
    dsimp only
    rcases k with _ | k
    · rw [pow_zero, Matrix.one_mulVec]
      exact Submodule.subset_span rfl
    · rw [pow_succ, ← Matrix.mulVec_mulVec, h0, Matrix.mulVec_zero]
      exact Submodule.zero_mem _
  have htop : (⊤ : Submodule ℂ (ι → ℂ)) ≤ Submodule.span ℂ {e} := by
    rw [← h.cyclic]
    exact Submodule.span_le.2 hsub
  have h1 := Submodule.finrank_mono htop
  rw [finrank_top, Module.finrank_fintype_fun_eq_card] at h1
  have h2 := finrank_span_le_card (R := ℂ) ({e} : Set (ι → ℂ))
  rw [Set.toFinset_singleton, Finset.card_singleton] at h2
  omega

/-- Gradings are carried along changes of coordinates. -/
theorem IsGraded.conj {q : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] {t G P P' : Matrix ι ι ℂ}
    {e : ι → ℂ} (h : IsGraded q t G e) (hPP' : P * P' = 1) (hP'P : P' * P = 1) :
    IsGraded q (P * t * P') (P * G * P') (P *ᵥ e) where
  pow_eq_one := by rw [conj_pow hP'P hPP', h.pow_eq_one, Matrix.mul_one, hPP']
  twist := by
    have e1 : P * G * P' * (P * t * P') = P * (G * t) * P' := by
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc P' P, hP'P, Matrix.one_mul]
    have e2 : P * t * P' * (P * G * P') = P * (t * G) * P' := by
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc P' P, hP'P, Matrix.one_mul]
    rw [e1, e2, h.twist, Matrix.mul_smul, Matrix.smul_mul]
  fixed := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc, hP'P, Matrix.mul_one,
      ← Matrix.mulVec_mulVec, h.fixed]
  cyclic := by
    have hk : ∀ k : ℕ, (P * t * P') ^ k *ᵥ (P *ᵥ e) = Matrix.mulVecLin P ((t ^ k) *ᵥ e) := by
      intro k
      rw [conj_pow hP'P hPP', Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
        Matrix.mul_assoc, hP'P, Matrix.mul_one]
    have hrange : Set.range (fun k : ℕ => (P * t * P') ^ k *ᵥ (P *ᵥ e)) =
        Matrix.mulVecLin P '' Set.range (fun k : ℕ => (t ^ k) *ᵥ e) := by
      rw [← Set.range_comp]
      exact congrArg Set.range (funext hk)
    rw [hrange, Submodule.span_image, h.cyclic, Submodule.map_top, LinearMap.range_eq_top]
    intro v
    exact ⟨P' *ᵥ v, by rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, hPP', Matrix.one_mulVec]⟩
  dvd := h.dvd

/-- A nilpotent matrix on `Fin d` has vanishing `d`-th power. -/
theorem pow_eq_zero_of_isNilpotent {d : ℕ} {t : Matrix (Fin d) (Fin d) ℂ} (ht : IsNilpotent t) :
    t ^ d = 0 := by
  obtain ⟨P, P', hP'P, hPP', hlow⟩ := exists_conj_strictLower t ht
  have h1 : t = P * (P' * t * P) * P' := by
    simp only [Matrix.mul_assoc]
    rw [hPP', Matrix.mul_one, ← Matrix.mul_assoc, hPP', Matrix.one_mul]
  rw [h1, conj_pow hP'P hPP', hlow.pow_eq_zero, Matrix.mul_zero, Matrix.zero_mul]

/-- **The Krylov basis of a graded nilpotent.** In the basis `tᵏ e`, `k < d`, the matrix `t` is
the standard shift, the grading is `diag (ωᵏ)` and the cyclic vector is the first basis vector. -/
theorem IsGraded.exists_krylov {q d : ℕ} {t G : Matrix (Fin d) (Fin d) ℂ} {e : Fin d → ℂ}
    (ht : IsNilpotent t) (hg : IsGraded q t G e) :
    ∃ B B' : Matrix (Fin d) (Fin d) ℂ, B * B' = 1 ∧ B' * B = 1 ∧
      t = B * shiftMat d * B' ∧ G = B * diagonal (fun k : Fin d => rootQ q ^ (k : ℕ)) * B' ∧
      e = B *ᵥ e0 d := by
  set B : Matrix (Fin d) (Fin d) ℂ := fun i k => ((t ^ (k : ℕ)) *ᵥ e) i with hBdef
  have hcol : ∀ k : Fin d, B *ᵥ Pi.single k 1 = (t ^ (k : ℕ)) *ᵥ e := fun k => by
    ext i
    rw [Matrix.mulVec_single_one]
    rfl
  -- `B` is invertible: its columns span
  have hsurj : Function.Surjective (Matrix.mulVecLin B) := by
    rw [← LinearMap.range_eq_top, eq_top_iff, ← hg.cyclic, Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    dsimp only
    by_cases hk : k < d
    · exact ⟨Pi.single ⟨k, hk⟩ 1, hcol ⟨k, hk⟩⟩
    · rw [show k = d + (k - d) by omega, pow_add, pow_eq_zero_of_isNilpotent ht,
        Matrix.zero_mul, Matrix.zero_mulVec]
      exact Submodule.zero_mem _
  have hunit : IsUnit B := Matrix.mulVec_surjective_iff_isUnit.1 hsurj
  have hdet : IsUnit B.det := (Matrix.isUnit_iff_isUnit_det B).1 hunit
  have hBB' : B * B⁻¹ = 1 := Matrix.mul_nonsing_inv B hdet
  have hB'B : B⁻¹ * B = 1 := Matrix.nonsing_inv_mul B hdet
  -- the shift and the grading in the Krylov basis
  have htB : t * B = B * shiftMat d := by
    ext i k
    have lhs : (t * B) i k = ((t ^ ((k : ℕ) + 1)) *ᵥ e) i := by
      rw [pow_succ', ← Matrix.mulVec_mulVec, Matrix.mul_apply]
      rfl
    rw [lhs, Matrix.mul_apply]
    by_cases hk : (k : ℕ) + 1 < d
    · rw [Finset.sum_eq_single ⟨k + 1, hk⟩]
      · simp [shiftMat, hBdef]
      · intro l _ hl
        simp only [shiftMat]
        rw [ite_eq_right_iff.2 fun h => absurd (Fin.ext h) hl, mul_zero]
      · simp
    · have hk' : (k : ℕ) + 1 = d := by have := k.isLt; omega
      rw [hk', pow_eq_zero_of_isNilpotent ht, Matrix.zero_mulVec, Pi.zero_apply]
      symm
      refine Finset.sum_eq_zero fun l _ => ?_
      simp only [shiftMat]
      rw [ite_eq_right_iff.2 fun h => absurd h (by have := l.isLt; omega), mul_zero]
  have hGB : G * B = B * diagonal (fun k : Fin d => rootQ q ^ (k : ℕ)) := by
    ext i k
    rw [Matrix.mul_diagonal]
    have h1 := twist_pow_right hg.twist (k : ℕ)
    have h2 : (G * t ^ (k : ℕ)) *ᵥ e = rootQ q ^ (k : ℕ) • ((t ^ (k : ℕ)) *ᵥ e) := by
      rw [h1, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, hg.fixed]
    have h3 := congrFun h2 i
    rw [← Matrix.mulVec_mulVec, Pi.smul_apply, smul_eq_mul] at h3
    rw [mul_comm, ← h3, Matrix.mul_apply]
    rfl
  refine ⟨B, B⁻¹, hBB', hB'B, ?_, ?_, ?_⟩
  · rw [← htB, Matrix.mul_assoc, hBB', Matrix.mul_one]
  · rw [← hGB, Matrix.mul_assoc, hBB', Matrix.mul_one]
  · ext i
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · exact i.elim0
    · have h0 : e0 d = Pi.single (⟨0, hd⟩ : Fin d) 1 := by
        ext j
        simp only [e0, Pi.single_apply, Fin.ext_iff]
      rw [h0, hcol, pow_zero, Matrix.one_mulVec]

theorem norm_le_one_of_isometry {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {W : E →L[ℂ] E} (hW : ∀ x, ‖W x‖ = ‖x‖) : ‖W‖ ≤ 1 :=
  W.opNorm_le_bound zero_le_one fun x => by rw [hW, one_mul]

theorem norm_pow_apply_of_isometry {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {W : E →L[ℂ] E} (hW : ∀ x, ‖W x‖ = ‖x‖) (n : ℕ) (x : E) : ‖(W ^ n) x‖ = ‖x‖ := by
  induction n generalizing x with
  | zero => rw [pow_zero, one_apply_eq_self]
  | succ n ih => rw [pow_succ, mul_apply_eq_comp, ih, hW]

/-- The next stage has at least twice as many coordinates. -/
theorem StepOut.two_mul_d_le {p : ℝ≥0∞} [Fact (1 ≤ p)] {hp : p ≠ ⊤} {K : Set ℂ} {m : ℕ}
    {st : Stage p m} (o : StepOut p hp K st) : 2 * st.d ≤ o.nx.d := by
  have h := Fintype.card_le_of_embedding o.ch
  simp only [Fintype.card_prod, Fintype.card_fin] at h
  omega

/-- `diag A W A` is an isometry when `A` and `W` are. -/
theorem norm_coordStep_diag_apply (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤) {ι ι' : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] (ch : ι × Fin 2 ↪ ι')
    {A : FinLp p ι →L[ℂ] FinLp p ι} {W : FinLp p (Roots ch) →L[ℂ] FinLp p (Roots ch)}
    (hA : ∀ x, ‖A x‖ = ‖x‖) (hW : ∀ y, ‖W y‖ = ‖y‖) (z : FinLp p ι') :
    ‖(coordStep p hp ch).diag A W A z‖ = ‖z‖ := by
  have h1 := (coordStep p hp ch).norm_rpow_eq ((coordStep p hp ch).diag A W A z)
  rw [OrdStep.diag_apply, OrdStep.fst_tri, OrdStep.mid_tri, OrdStep.lst_tri, hA, hW, hA,
    ← (coordStep p hp ch).norm_rpow_eq z] at h1
  exact (Real.rpow_left_inj (norm_nonneg _) (norm_nonneg _)
    (coordStep p hp ch).toReal_pos.ne').1 h1

/-- Norms in `ℓ^p(ι)` only depend on the moduli of the coordinates. -/
theorem finLp_norm_eq_of_forall {p : ℝ≥0∞} [Fact (1 ≤ p)] {ι : Type*} [Fintype ι]
    {x y : FinLp p ι} (h : ∀ i, ‖x i‖ = ‖y i‖) : ‖x‖ = ‖y‖ := by
  rcases p.dichotomy with rfl | hp
  · rw [PiLp.norm_eq_ciSup, PiLp.norm_eq_ciSup]
    simp only [h]
  · have hp0 : 0 < p.toReal := lt_of_lt_of_le one_pos hp
    rw [PiLp.norm_eq_sum hp0, PiLp.norm_eq_sum hp0]
    simp only [h]

/-- A unimodular diagonal matrix is an isometry of `ℓ^p`. -/
theorem norm_matOp_diagonal_apply (p : ℝ≥0∞) [Fact (1 ≤ p)] {ι : Type*} [Fintype ι]
    [DecidableEq ι] {v : ι → ℂ} (hv : ∀ i, ‖v i‖ = 1) (x : FinLp p ι) :
    ‖matOp p (diagonal v) x‖ = ‖x‖ :=
  finLp_norm_eq_of_forall fun i => by
    rw [matOp_apply_apply, Matrix.mulVec_diagonal, norm_mul, hv, one_mul]

/-- The operator norm on `ℓ^p` is at most the sum of the moduli of the entries. -/
theorem norm_matOp_le_sum (p : ℝ≥0∞) [Fact (1 ≤ p)] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) : ‖matOp p A‖ ≤ ∑ i, ∑ j, ‖A i j‖ := by
  have hy : ∀ y : FinLp p ι, ‖y‖ ≤ ∑ k, ‖y k‖ := fun y => by
    conv_lhs => rw [← (PiLp.basisFun p ℂ ι).sum_repr y]
    refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun k _ => ?_))
    rw [norm_smul, PiLp.basisFun_apply, PiLp.norm_single, norm_one, mul_one, PiLp.basisFun_repr]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
  refine (hy _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [matOp_apply_apply, Matrix.mulVec, dotProduct, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (PiLp.norm_apply_le x j) (norm_nonneg _)

end TransitiveOperators
