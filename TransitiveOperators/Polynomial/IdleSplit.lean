module

public import TransitiveOperators.Polynomial.IdleChain
public import TransitiveOperators.Hypercyclic.PowerLemma.MatOp

/-!
# Splitting a graded nilpotent into simple eigenvalues (§12, Lemma `idle`)

The paragraph "Split the old matrix into simple eigenvalues" of the proof of Lemma `idle`. Let
`t` be a nilpotent on `ℂ^d` with cyclic vector `e`, graded by `G` (`G t = ω t G`, `G e = e`),
`d = q D₀`. In the Krylov basis `t^l e` the matrix `t` is the standard shift `J` and `G` is
`Ω = diag(ω^l)`. For distinct points `v_i = ω^k μ_j` (`σ i = (k, j)`) the Vandermonde matrix
`V = (v_i^l)` satisfies

* `diag(v) V e_l = V e_{l+1}` for `l + 1 < d`, so `V⁻¹ diag(v) V - J` lives in the last column;
* `G₀ V = V Ω` for the cyclic permutation `G₀ (k, j) = (k + 1, j)` of the points.

Scaling the points by `s`, `V⁻¹ diag(s v) V - J = s Dₛ⁻¹ (V⁻¹ diag(v) V - J) Dₛ` with
`Dₛ = diag(s^l)`, which is `O(s)` because only the last column is involved. Hence (`exists_split`)
`a = W diag(s v) W⁻¹` is arbitrarily close to `t` for `W = K Dₛ⁻¹ V⁻¹`, `K` the Krylov matrix
(`IsGraded.exists_krylov`), and `W G₀ = G W`.
-/

@[expose] public section

noncomputable section

open Polynomial Matrix
open scoped ENNReal

namespace TransitiveOperators

section Vandermonde

variable {q d D₀ : ℕ}

/-- The cyclic permutation of the points `ω^k μ_j` multiplies the powers by `ω^l`. -/
theorem cycBlock_mul_vandermonde (hq : 0 < q) (σ : Fin d ≃ Fin q × Fin D₀) (μ : Fin D₀ → ℂ) :
    (kroneckerMap (· * ·) (cycMat q) (1 : Matrix (Fin D₀) (Fin D₀) ℂ)).submatrix σ σ *
      vandermonde (fun i => rootQ q ^ ((σ i).1 : ℕ) * μ (σ i).2) =
    vandermonde (fun i => rootQ q ^ ((σ i).1 : ℕ) * μ (σ i).2) *
      diagonal fun l : Fin d => rootQ q ^ (l : ℕ) := by
  ext i l
  rw [mul_diagonal, Matrix.mul_apply, ← Equiv.sum_comp σ.symm, Fintype.sum_prod_type,
    Finset.sum_eq_single ⟨((σ i).1 + 1) % q, Nat.mod_lt _ hq⟩]
  · rw [Finset.sum_eq_single (σ i).2]
    · simp only [submatrix_apply, Equiv.apply_symm_apply, kroneckerMap_apply, cycMat,
        one_apply_eq, ↓reduceIte, vandermonde_apply]
      rw [← pow_eq_pow_mod_of_pow_eq_one (rootQ_pow_self hq), pow_succ]
      ring
    · intro j _ hj
      simp only [submatrix_apply, Equiv.apply_symm_apply, kroneckerMap_apply]
      rw [one_apply_ne fun h => hj h.symm]
      ring
    · simp
  · intro k _ hk
    refine Finset.sum_eq_zero fun j _ => ?_
    simp only [submatrix_apply, Equiv.apply_symm_apply, kroneckerMap_apply, cycMat]
    rw [ite_eq_right fun h => hk (Fin.ext h)]
    ring
  · simp

/-- `diag(v) V e_l = V e_{l+1}` for `l + 1 < d`. -/
theorem diagonal_mul_vandermonde_apply {v : Fin d → ℂ} (i l : Fin d) (hl : (l : ℕ) + 1 < d) :
    (diagonal v * vandermonde v) i l = (vandermonde v * shiftMat d) i l := by
  rw [diagonal_mul, mul_shiftMat_apply, dite_eq_left hl, vandermonde_apply, vandermonde_apply,
    pow_succ]
  ring

/-- `V⁻¹ diag(v) V - J` vanishes outside the last column. -/
theorem conj_sub_shift_apply {v : Fin d → ℂ} (hV : IsUnit (vandermonde v).det) (i l : Fin d)
    (hl : (l : ℕ) + 1 < d) :
    ((vandermonde v)⁻¹ * diagonal v * vandermonde v - shiftMat d) i l = 0 := by
  have h : (vandermonde v)⁻¹ * diagonal v * vandermonde v - shiftMat d =
      (vandermonde v)⁻¹ * (diagonal v * vandermonde v - vandermonde v * shiftMat d) := by
    rw [Matrix.mul_sub, ← Matrix.mul_assoc (vandermonde v)⁻¹ (vandermonde v),
      nonsing_inv_mul _ hV, Matrix.one_mul, Matrix.mul_assoc]
  rw [h, Matrix.mul_apply]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [Matrix.sub_apply, diagonal_mul_vandermonde_apply j l hl, sub_self, mul_zero]

end Vandermonde

section Scale

variable {d : ℕ}

/-- `s Dₛ⁻¹ J Dₛ = J` for `Dₛ = diag(s^l)`. -/
theorem scale_conj_shift {s : ℂ} (hs : s ≠ 0) :
    s • (diagonal (fun l : Fin d => (s ^ (l : ℕ))⁻¹) * shiftMat d *
      diagonal fun l : Fin d => s ^ (l : ℕ)) = shiftMat d := by
  ext i l
  rw [Matrix.smul_apply, mul_diagonal, diagonal_mul, smul_eq_mul]
  simp only [shiftMat]
  split_ifs with h
  · rw [h, pow_succ]
    field_simp
  · simp

/-- `s Dₛ⁻¹ X Dₛ = diag(s^{d - i}) X` for `X` supported in the last column. -/
theorem scale_conj_eq {s : ℂ} (X : Matrix (Fin d) (Fin d) ℂ)
    (hX : ∀ i l : Fin d, (l : ℕ) + 1 < d → X i l = 0) :
    s • (diagonal (fun l : Fin d => (s ^ (l : ℕ))⁻¹) * X * diagonal fun l : Fin d => s ^ (l : ℕ)) =
      diagonal (fun i : Fin d => s ^ d * (s ^ (i : ℕ))⁻¹) * X := by
  ext i l
  rw [Matrix.smul_apply, mul_diagonal, diagonal_mul, diagonal_mul, smul_eq_mul]
  by_cases hl : (l : ℕ) + 1 < d
  · rw [hX i l hl]
    ring
  · have hd : s ^ d = s ^ (l : ℕ) * s := by
      rw [← pow_succ]
      congr 1
      have := l.isLt
      omega
    rw [hd]
    ring

theorem norm_scale_diag_le (p : ℝ≥0∞) [Fact (1 ≤ p)] {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1) :
    ‖matOp p (diagonal fun i : Fin d => (s : ℂ) ^ d * ((s : ℂ) ^ (i : ℕ))⁻¹)‖ ≤ s := by
  refine norm_matOp_diagonal_le p hs0.le fun i => ?_
  have hi : (i : ℕ) + 1 ≤ d := i.isLt
  rw [norm_mul, norm_inv, norm_pow, norm_pow, Complex.norm_real, Real.norm_of_nonneg hs0.le,
    ← div_eq_mul_inv, div_le_iff₀ (pow_pos hs0 _)]
  calc s ^ d ≤ s ^ ((i : ℕ) + 1) := pow_le_pow_of_le_one hs0.le hs1 hi
    _ = s * s ^ (i : ℕ) := by rw [pow_succ, mul_comm]

end Scale

/-- **Splitting into simple eigenvalues.** For a graded nilpotent `t` with cyclic vector, distinct
points `ω^k μ_j` (read through `σ : Fin d ≃ Fin q × Fin D₀`) and `η, s₀ > 0`, there are
`s ∈ (0, s₀]` and `W` with inverse `W'` such that `W G₀ = G W` for the cyclic permutation `G₀`
of the points and `‖W diag(s ω^k μ_j) W' - t‖ ≤ η`. -/
theorem exists_split (p : ℝ≥0∞) [Fact (1 ≤ p)] {q d D₀ : ℕ} (hq : 0 < q)
    (σ : Fin d ≃ Fin q × Fin D₀) {t G : Matrix (Fin d) (Fin d) ℂ} {e : Fin d → ℂ}
    (ht : IsNilpotent t) (hg : IsGraded q t G e) {μ : Fin D₀ → ℂ}
    (hμ : Function.Injective fun x : Fin q × Fin D₀ => rootQ q ^ (x.1 : ℕ) * μ x.2)
    {η s₀ : ℝ} (hη : 0 < η) (hs₀ : 0 < s₀) :
    ∃ s : ℝ, 0 < s ∧ s ≤ s₀ ∧ ∃ W W' : Matrix (Fin d) (Fin d) ℂ, W' * W = 1 ∧ W * W' = 1 ∧
      W * (kroneckerMap (· * ·) (cycMat q) (1 : Matrix (Fin D₀) (Fin D₀) ℂ)).submatrix σ σ =
        G * W ∧
      ‖matOp p (W * diagonal (fun i => (s : ℂ) * (rootQ q ^ ((σ i).1 : ℕ) * μ (σ i).2)) * W' -
        t)‖ ≤ η := by
  set G₀ := (kroneckerMap (· * ·) (cycMat q) (1 : Matrix (Fin D₀) (Fin D₀) ℂ)).submatrix σ σ
    with hG₀
  set Ω : Matrix (Fin d) (Fin d) ℂ := diagonal fun l : Fin d => rootQ q ^ (l : ℕ) with hΩ
  -- the Krylov basis
  obtain ⟨K, K', hK₂, hK₁, htK, hGK', -⟩ := hg.exists_krylov ht
  have hGK : G * K = K * Ω := by
    rw [hGK', Matrix.mul_assoc, Matrix.mul_assoc, hK₁, Matrix.mul_one]
  -- the Vandermonde matrix of the points
  set v : Fin d → ℂ := fun i => rootQ q ^ ((σ i).1 : ℕ) * μ (σ i).2 with hv
  set V := vandermonde v with hV
  have hVu : IsUnit V.det := by
    rw [isUnit_iff_ne_zero, hV, det_vandermonde_ne_zero_iff]
    exact hμ.comp σ.injective
  have hV₁ : V⁻¹ * V = 1 := nonsing_inv_mul V hVu
  have hV₂ : V * V⁻¹ = 1 := mul_nonsing_inv V hVu
  have hGV : G₀ * V = V * Ω := cycBlock_mul_vandermonde hq σ μ
  have hV'G : V⁻¹ * G₀ = Ω * V⁻¹ := by
    calc V⁻¹ * G₀ = V⁻¹ * G₀ * V * V⁻¹ := by rw [Matrix.mul_assoc _ V, hV₂, Matrix.mul_one]
      _ = V⁻¹ * (V * Ω) * V⁻¹ := by rw [Matrix.mul_assoc V⁻¹ G₀, hGV]
      _ = Ω * V⁻¹ := by rw [← Matrix.mul_assoc, hV₁, Matrix.one_mul]
  set X := V⁻¹ * diagonal v * V - shiftMat d with hX
  have hXcol : ∀ i l : Fin d, (l : ℕ) + 1 < d → X i l = 0 :=
    fun i l hl => conj_sub_shift_apply hVu i l hl
  -- the scale
  set C := ‖matOp p K‖ * ‖matOp p X‖ * ‖matOp p K'‖ with hC
  have hC0 : 0 ≤ C := by positivity
  set s : ℝ := min s₀ (min 1 (η / (C + 1))) with hs
  have hs0 : 0 < s := lt_min hs₀ (lt_min one_pos (div_pos hη (by positivity)))
  have hs1 : s ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hsη : s ≤ η / (C + 1) := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨s, hs0, min_le_left _ _, ?_⟩
  have hsC : (s : ℂ) ≠ 0 := by exact_mod_cast hs0.ne'
  set Ds : Matrix (Fin d) (Fin d) ℂ := diagonal fun l : Fin d => (s : ℂ) ^ (l : ℕ) with hDs
  set Ds' : Matrix (Fin d) (Fin d) ℂ := diagonal fun l : Fin d => ((s : ℂ) ^ (l : ℕ))⁻¹ with hDs'
  have hDD' : Ds * Ds' = 1 := by
    rw [hDs, hDs', diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext l
    exact mul_inv_cancel₀ (pow_ne_zero _ hsC)
  have hD'D : Ds' * Ds = 1 := by
    rw [hDs, hDs', diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext l
    exact inv_mul_cancel₀ (pow_ne_zero _ hsC)
  refine ⟨K * Ds' * V⁻¹, V * Ds * K', ?_, ?_, ?_, ?_⟩
  · calc V * Ds * K' * (K * Ds' * V⁻¹) = V * (Ds * (K' * K) * Ds') * V⁻¹ := by
          simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hK₁, Matrix.mul_one, hDD', Matrix.mul_one, hV₂]
  · calc K * Ds' * V⁻¹ * (V * Ds * K') = K * (Ds' * (V⁻¹ * V) * Ds) * K' := by
          simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hV₁, Matrix.mul_one, hD'D, Matrix.mul_one, hK₂]
  · have hcomm : Ds' * Ω = Ω * Ds' := by
      rw [hDs', hΩ, diagonal_mul_diagonal, diagonal_mul_diagonal]
      congr 1
      funext l
      ring
    calc K * Ds' * V⁻¹ * G₀ = K * (Ds' * Ω) * V⁻¹ := by
          rw [Matrix.mul_assoc _ V⁻¹, hV'G]
          simp only [Matrix.mul_assoc]
      _ = K * Ω * Ds' * V⁻¹ := by rw [hcomm]; simp only [Matrix.mul_assoc]
      _ = G * (K * Ds' * V⁻¹) := by rw [← hGK]; simp only [Matrix.mul_assoc]
  · have hdiag : diagonal (fun i => (s : ℂ) * (rootQ q ^ ((σ i).1 : ℕ) * μ (σ i).2)) =
        (s : ℂ) • diagonal v := by
      rw [hv, ← diagonal_smul]
      rfl
    have e1 : (s : ℂ) • (Ds' * X * Ds) =
        (s : ℂ) • (Ds' * (V⁻¹ * diagonal v * V) * Ds) - shiftMat d := by
      rw [hX, Matrix.mul_sub, Matrix.sub_mul, smul_sub, hDs', hDs, scale_conj_shift hsC]
    have key : K * Ds' * V⁻¹ * diagonal (fun i => (s : ℂ) * (rootQ q ^ ((σ i).1 : ℕ) *
        μ (σ i).2)) * (V * Ds * K') - t = K * ((s : ℂ) • (Ds' * X * Ds)) * K' := by
      rw [e1, Matrix.mul_sub, Matrix.sub_mul, ← htK, hdiag]
      congr 1
      simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
    rw [key, hDs', hDs, scale_conj_eq X hXcol]
    calc ‖matOp p (K * (diagonal (fun i : Fin d => (s : ℂ) ^ d * ((s : ℂ) ^ (i : ℕ))⁻¹) * X) *
          K')‖
        ≤ ‖matOp p K‖ *
          ‖matOp p (diagonal (fun i : Fin d => (s : ℂ) ^ d * ((s : ℂ) ^ (i : ℕ))⁻¹) * X)‖ *
          ‖matOp p K'‖ := norm_matOp_conj_le p _ _ _
      _ ≤ ‖matOp p K‖ * (s * ‖matOp p X‖) * ‖matOp p K'‖ := by
          gcongr
          exact (norm_matOp_mul_le p _ _).trans
            (mul_le_mul_of_nonneg_right (norm_scale_diag_le p hs0 hs1) (norm_nonneg _))
      _ = s * C := by rw [hC]; ring
      _ ≤ η / (C + 1) * C := mul_le_mul_of_nonneg_right hsη hC0
      _ ≤ η := by
          rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
          nlinarith

end TransitiveOperators
