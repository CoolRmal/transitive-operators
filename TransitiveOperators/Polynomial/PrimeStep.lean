module

public import TransitiveOperators.Polynomial.Grading
public import TransitiveOperators.Polynomial.Star
public import TransitiveOperators.Polynomial.IdleModel
public import TransitiveOperators.Polynomial.IdleSplit
public import TransitiveOperators.Polynomial.IdleRecover
public import TransitiveOperators.Polynomial.PrimeRound

/-!
# The steps of the prime construction (§12, Lemma `idle` and Theorem `prime`)

Section 12 of the manuscript ("A graded intermediate step", "Increasing the grading order",
"Scheduling positive requirements"). The manuscript's rounds consist of intermediate steps
`E ⊕ F ← E` (`S ≈ t ⊕ 0`) and one copying step. The tower of the project only has ordinary
steps (`coordStep`), so one round is one ordinary step. The proof of `exists_prStep`
(`Polynomial/PrimeRound.lean`) composes, in this order,

1. the copying step `exists_gradedCopy` at grading order `q`;
2. on the copy, one intermediate step `exists_idle` per piece of the family scheduled at this
   round, giving the recovery estimates `‖r(f(S)) - S‖ < ε`;
3. the change of grading order `exists_refine` from `q` to `q'` (`q ∣ q'`).

The new coordinates of the intermediate steps become extra roots, as in `exists_powStepOut`.
The description below follows the manuscript's order (intermediate steps, change of order,
copy); the estimates are the same.

The composite is an ordinary step with middle action `0`: the coordinates of `F` in both copies
are roots, and `S_copy ≈ diag (S_int, 0, S_int) ≈ diag (t ⊕ 0, 0, t ⊕ 0) = diag (t, 0, t)`.
The recovery estimates survive the later perturbations because `b = r ∘ f - z` has no constant
term, so `‖b (A ⊕ 0)‖ = ‖b A‖` and `‖b (diag (A, 0, A))‖ = ‖b A‖`, and `b` is Lipschitz on
bounded sets with a constant depending only on the (finite) recovery list and the (compact)
family; the closeness of the later steps is chosen after the list. The lifts of the composite
step are the copy lifts of the canonical representatives (`deg < d`) evaluated at `S_int`, which
are close to `P ⊕ 0` uniformly on the unit ball of the finite-dimensional space of actions
`f(t)`. The grading of the next level satisfies `G' ^ (q'/q) = diag (G, W, G)` with `W` an
isometry on the roots: on the copies `G_int ^ (q'/q) = G ⊕ W_F` (refinement), and the copy
lemma adds a diagonal unimodular middle.

Main results:

* `exists_nilpotent_near_segment`: a nilpotent close to the diagonal
  `diag (λ, c₁ λ, …, c_L λ)`, `cᵢ ∈ [0, 1]` (the model form of Lemma `path`);
* `exists_idle`: Lemma `idle` (`IdleModel.lean`, `IdleChain.lean`, `IdleSplit.lean`,
  `IdleRecover.lean`);
* `exists_refine`: the change of grading order (`RefineChain.lean`);
* `exists_prStep`: the composite step, assembled as `exists_stepOut` (with `K = {0}` and middle
  `0`), choosing in addition `r` with `r · Λ ≤ ρ` (the recovery requirement of the previous
  round).
-/

@[expose] public section

noncomputable section

open Polynomial Matrix
open scoped ENNReal

namespace TransitiveOperators

/-- **Lemma `path` along a segment**, model form: a nilpotent matrix close to the diagonal
matrix with entries `λ` (at the distinguished coordinate `0`) and `cᵢ λ`, `cᵢ ∈ [0, 1]`. -/
theorem exists_nilpotent_near_segment (lam : ℂ) {η : ℝ} (hη : 0 < η) :
    ∃ (L : ℕ) (B : Matrix (Fin (L + 1)) (Fin (L + 1)) ℂ) (c : Fin L → ℝ), IsNilpotent B ∧
      (∀ i, c i ∈ Set.Icc (0 : ℝ) 1) ∧
      ‖matOp 2 B - matOp 2 (diagonal (Fin.cons lam fun i => (c i : ℂ) * lam :
        Fin (L + 1) → ℂ))‖ < η := by
  obtain ⟨N, A, δv, hA, hδv, hAδ⟩ := exists_nilpotent_near_diag 2
    (convex_segment (0 : ℂ) lam).isPreconnected (left_mem_segment ℝ 0 lam) (τ := Unit)
    (ν := fun _ => lam) (fun a b _ => Subsingleton.elim a b) (fun _ => right_mem_segment ℝ 0 lam)
    (half_pos hη)
  choose c hc1 hc2 using fun i => exists_eq_mul_of_mem_segment (hδv i)
  set e := unitSumFinEquiv N
  refine ⟨N, Matrix.reindex e e A, c, hA.map (Matrix.reindexAlgEquiv ℂ ℂ e), hc1, ?_⟩
  have hdiag : Matrix.reindex e e (fromBlocks (diagonal fun _ : Unit => lam) 0 0 (diagonal δv)) =
      diagonal (Fin.cons lam fun i => (c i : ℂ) * lam) := by
    rw [fromBlocks_diagonal, reindex_apply, submatrix_diagonal_equiv]
    congr 1
    funext k
    refine Fin.cases ?_ (fun i => ?_) k
    · rw [Function.comp_apply, unitSumFinEquiv_symm_zero, Fin.cons_zero, Sum.elim_inl]
    · rw [Function.comp_apply, unitSumFinEquiv_symm_succ, Fin.cons_succ, Sum.elim_inr, hc2]
  have hsub : Matrix.reindex e e A - diagonal (Fin.cons lam fun i => (c i : ℂ) * lam) =
      Matrix.reindex e e (A - fromBlocks (diagonal fun _ : Unit => lam) 0 0 (diagonal δv)) := by
    rw [← hdiag]
    ext i j
    simp only [reindex_apply, submatrix_apply, Matrix.sub_apply]
  rw [← matOp_sub, hsub, norm_matOp_reindex]
  linarith

/-- **Lemma `idle`** (a graded intermediate step). For a graded nilpotent `t` of order `q` and a
star family with `q` rays, an enlargement `S ≈ t ⊕ 0` graded by `G ⊕ Wf` (`Wf` unitary) of the
same order, and a finite recovery list for the family at `S`. The two errors are independent. -/
theorem exists_idle {q d D : ℕ} (hq : 0 < q) (hd : 0 < d) {t G : Matrix (Fin d) (Fin d) ℂ}
    {e : Fin d → ℂ} (ht : IsNilpotent t) (hg : IsGraded q t G e) {θ h : ℝ} {𝓕 : Set ℂ[X]}
    (h𝓕 : StarFamily q D θ h 𝓕) {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) :
    ∃ (n : ℕ) (S G' : Matrix (Fin d ⊕ Fin n) (Fin d ⊕ Fin n) ℂ) (e' : Fin d ⊕ Fin n → ℂ)
      (Wf : Matrix (Fin n) (Fin n) ℂ) (𝓡 : Finset ℂ[X]),
      IsNilpotent S ∧ IsGraded q S G' e' ∧ Wf ∈ Matrix.unitaryGroup (Fin n) ℂ ∧
      G' = fromBlocks G 0 0 Wf ∧ ‖matOp 2 S - matOp 2 (fromBlocks t 0 0 0)‖ < δ ∧
      (∀ r ∈ 𝓡, r.coeff 0 = 0) ∧
      ∀ f ∈ 𝓕, ∃ r ∈ 𝓡, ‖aeval (matOp 2 S) (r.comp f - X)‖ < ε := by
  have hh : 0 < h := h𝓕.1
  -- the old coordinates as `q` blocks of `D₀` points `ω^k μ_j`, `μ_j = (j + 1) e^{iθ}`
  obtain ⟨D₀, hdD⟩ : q ∣ d := by simpa using hg.dvd
  have hD₀ : 0 < D₀ := Nat.pos_of_mul_pos_left (show 0 < q * D₀ by rw [← hdD]; exact hd)
  have hD₀R : (0 : ℝ) < D₀ := Nat.cast_pos.2 hD₀
  obtain ⟨σ₀⟩ : Nonempty (Fin d ≃ Fin q × Fin D₀) := ⟨(finCongr hdD).trans finProdFinEquiv.symm⟩
  obtain ⟨u, hu⟩ : ∃ u : ℂ, u = Complex.exp (θ * Complex.I) := ⟨_, rfl⟩
  have hu1 : ‖u‖ = 1 := by rw [hu]; exact Complex.norm_exp_ofReal_mul_I θ
  have hω : ∀ k : ℕ, ‖rootQ q ^ k‖ = 1 := norm_rootQ_pow hq
  obtain ⟨μ, hμ⟩ : ∃ μ : Fin D₀ → ℂ, ∀ j, μ j = (((j : ℕ) + 1 : ℕ) : ℂ) * u :=
    ⟨fun j => (((j : ℕ) + 1 : ℕ) : ℂ) * u, fun j => rfl⟩
  have hnorm : ∀ (k : ℕ) (j : Fin D₀), ‖rootQ q ^ k * μ j‖ = (j : ℕ) + 1 := by
    intro k j
    rw [norm_mul, hω, one_mul, hμ, norm_mul, hu1, mul_one, Complex.norm_natCast, Nat.cast_add,
      Nat.cast_one]
  have hμinj : Function.Injective fun x : Fin q × Fin D₀ => rootQ q ^ (x.1 : ℕ) * μ x.2 := by
    rintro ⟨k, j⟩ ⟨k', j'⟩ hkj
    simp only at hkj
    have hjj : j = j' := by
      have h1 := congrArg norm hkj
      rw [hnorm, hnorm] at h1
      exact Fin.ext (by exact_mod_cast add_right_cancel h1)
    subst hjj
    have hμ0 : μ j ≠ 0 := by
      rw [hμ, hu]
      exact mul_ne_zero (Nat.cast_ne_zero.2 (Nat.succ_ne_zero _)) (Complex.exp_ne_zero _)
    have hkk := mul_right_cancel₀ hμ0 hkj
    rw [rootQ_pow_eq_pow_iff hq, Nat.ModEq, Nat.mod_eq_of_lt k.isLt,
      Nat.mod_eq_of_lt k'.isLt] at hkk
    rw [Fin.ext hkk]
  -- split the old matrix into the simple eigenvalues `s ω^k μ_j`
  have hs₀ : 0 < min 1 (min (h / D₀) (δ / (4 * D₀))) :=
    lt_min one_pos (lt_min (div_pos hh hD₀R) (div_pos hδ (by positivity)))
  obtain ⟨s, hs0, hss₀, W, W', hW₁, hW₂, hWG, hWt⟩ :=
    exists_split 2 hq σ₀ ht hg hμinj (η := δ / 4) (by positivity) hs₀
  have hsh : s * D₀ ≤ h := by
    have h1 := hss₀.trans ((min_le_right _ _).trans (min_le_left _ _))
    rwa [le_div_iff₀ hD₀R] at h1
  have hsδ : s * D₀ ≤ δ / 4 := by
    have h1 := hss₀.trans ((min_le_right _ _).trans (min_le_right _ _))
    rw [le_div_iff₀ (by positivity)] at h1
    linarith
  -- the size of the change of coordinates, the recovery list and the Lipschitz constants
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = max ‖matOp 2 W‖ 1 * max ‖matOp 2 W'‖ 1 := ⟨_, rfl⟩
  have hκ1 : 1 ≤ κ := by
    rw [hκ]
    exact one_le_mul_of_one_le_of_one_le (le_max_right _ _) (le_max_right _ _)
  have hκ0 : 0 < κ := by linarith
  obtain ⟨𝓡, h𝓡0, h𝓡⟩ := exists_recoveryList hq h𝓕 (ε := ε / (4 * κ)) (by positivity)
  obtain ⟨Lf, hLf0, hLf⟩ := h𝓕.exists_lipConst_le (C := h + 1) (by linarith)
  have hR₂ : 0 ≤ Lf * (h + 1) := mul_nonneg hLf0 (by linarith)
  obtain ⟨Lr, hLr⟩ : ∃ Lr : ℝ, Lr = ∑ r ∈ 𝓡, lipConst r (Lf * (h + 1)) := ⟨_, rfl⟩
  have hLr0 : 0 ≤ Lr := by
    rw [hLr]
    exact Finset.sum_nonneg fun r _ => lipConst_nonneg r hR₂
  have hLrr : ∀ r ∈ 𝓡, lipConst r (Lf * (h + 1)) ≤ Lr := fun r hr => by
    rw [hLr]
    exact Finset.single_le_sum (fun r _ => lipConst_nonneg r hR₂) hr
  have hΛ0 : 0 < Lr * Lf + 1 := by nlinarith [mul_nonneg hLr0 hLf0]
  -- the closeness of the new block
  obtain ⟨ηB, hηB⟩ : ∃ ηB : ℝ,
      ηB = min 1 (min (ε / (4 * κ * (Lr * Lf + 1))) (δ / (4 * κ))) := ⟨_, rfl⟩
  have hηB0 : 0 < ηB := by
    rw [hηB]
    exact lt_min one_pos (lt_min (by positivity) (by positivity))
  have hηB1 : ηB ≤ 1 := by rw [hηB]; exact min_le_left _ _
  have hηBε : ηB ≤ ε / (4 * κ * (Lr * Lf + 1)) := by
    rw [hηB]
    exact (min_le_right _ _).trans (min_le_left _ _)
  have hηBδ : ηB ≤ δ / (4 * κ) := by
    rw [hηB]
    exact (min_le_right _ _).trans (min_le_right _ _)
  -- the new eigenvalues lie on the segment `K = [0, s D₀ e^{iθ}]`
  obtain ⟨Z, hZ⟩ : ∃ Z : ℂ, Z = ((s * D₀ : ℝ) : ℂ) * u := ⟨_, rfl⟩
  obtain ⟨K, hK⟩ : ∃ K : Set ℂ, K = (fun c : ℝ => (c : ℂ) * Z) '' Set.Icc 0 1 := ⟨_, rfl⟩
  have hKc : IsPreconnected K := by
    rw [hK]
    exact isPreconnected_Icc.image _
      (Complex.continuous_ofReal.mul continuous_const).continuousOn
  have hK0 : (0 : ℂ) ∈ K := by
    rw [hK]
    exact ⟨0, ⟨le_rfl, zero_le_one⟩, by simp⟩
  have hKmem : ∀ w ∈ K, ∃ c : ℝ, 0 ≤ c ∧ c ≤ 1 ∧ w = ((c * (s * D₀) : ℝ) : ℂ) * u := by
    intro w hw
    rw [hK] at hw
    obtain ⟨c, hc, rfl⟩ := hw
    refine ⟨c, hc.1, hc.2, ?_⟩
    rw [hZ]
    push_cast
    ring
  obtain ⟨lam, hlam⟩ : ∃ lam : Fin D₀ → ℂ, ∀ j, lam j = (s : ℂ) * μ j := ⟨_, fun j => rfl⟩
  have hlaminj : Function.Injective lam := by
    intro j j' hjj
    rw [hlam, hlam] at hjj
    have h1 := mul_left_cancel₀ (by exact_mod_cast hs0.ne' : (s : ℂ) ≠ 0) hjj
    have h2 := @hμinj (⟨0, hq⟩, j) (⟨0, hq⟩, j') (by simpa using h1)
    exact (Prod.ext_iff.1 h2).2
  have hlamK : ∀ j, lam j ∈ K := by
    intro j
    have hj : ((j : ℕ) : ℝ) + 1 ≤ D₀ := by exact_mod_cast j.isLt
    have hD₀C : (D₀ : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hD₀.ne'
    rw [hK]
    refine ⟨(((j : ℕ) : ℝ) + 1) / D₀, ⟨by positivity, (div_le_one hD₀R).2 hj⟩, ?_⟩
    simp only
    rw [hlam, hμ, hZ]
    push_cast
    field_simp
  -- a cyclic nilpotent of size `1 mod q` near `diag(λ) ⊕ diag(δv)`, `δv` on the segment
  obtain ⟨N, P, P', δv, hLq, hP₁, hP₂, hδvK, hPA⟩ :=
    exists_shiftConj_model 2 hq hKc hK0 hlaminj hlamK (half_pos hηB0)
  -- `q` rotated copies joined into one graded cyclic chain
  obtain ⟨E, v, hEv⟩ := exists_gradedChain hq rfl hLq hP₁
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = ηB / (2 * (‖matOp 2 E‖ + 1)) := ⟨_, rfl⟩
  have hc0 : 0 < c := by rw [hc]; positivity
  have hcE : c * ‖matOp 2 E‖ ≤ ηB / 2 := by
    rw [hc, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) two_pos]
    nlinarith [norm_nonneg (matOp 2 E)]
  obtain ⟨hBnil, hBg⟩ := hEv (c : ℂ) (by exact_mod_cast hc0.ne')
  obtain ⟨B, hB⟩ : ∃ B, B = kroneckerMap (· * ·) (diagonal fun k : Fin q => rootQ q ^ (k : ℕ))
      (P * shiftMat (Fintype.card (Fin D₀ ⊕ Fin N)) * P') + (c : ℂ) • E := ⟨_, rfl⟩
  rw [← hB] at hBnil hBg
  -- the diagonal model of `B`: the points `ω^k λ_j` and `ω^k δv_i` of the star
  obtain ⟨z, hz⟩ : ∃ z : Fin q × (Fin D₀ ⊕ Fin N) → ℂ,
      z = fun x => rootQ q ^ (x.1 : ℕ) * Sum.elim lam δv x.2 := ⟨_, rfl⟩
  have hzl : ∀ k j, z (k, Sum.inl j) = rootQ q ^ (k : ℕ) * lam j := fun k j => by rw [hz]; rfl
  have hzr : ∀ k i, z (k, Sum.inr i) = rootQ q ^ (k : ℕ) * δv i := fun k i => by rw [hz]; rfl
  have hzstar : ∀ x, z x ∈ star q θ h := by
    rintro ⟨k, j | i⟩
    · have hj : ((j : ℕ) : ℝ) + 1 ≤ D₀ := by exact_mod_cast j.isLt
      refine ⟨k, k.isLt, s * (((j : ℕ) : ℝ) + 1), ⟨by positivity, ?_⟩, ?_⟩
      · calc s * (((j : ℕ) : ℝ) + 1) ≤ s * D₀ := by gcongr
          _ ≤ h := hsh
      · rw [hzl, hlam, hμ, hu]
        push_cast
        ring
    · obtain ⟨c', hc'0, hc'1, hc'⟩ := hKmem _ (hδvK i)
      refine ⟨k, k.isLt, c' * (s * D₀), ⟨by positivity, ?_⟩, ?_⟩
      · calc c' * (s * D₀) ≤ 1 * (s * D₀) := by gcongr
          _ ≤ h := by linarith
      · rw [hzr, hc', hu]
        ring
  have hzF : ∀ k i, ‖z (k, Sum.inr i)‖ ≤ s * D₀ := by
    intro k i
    obtain ⟨c', hc'0, hc'1, hc'⟩ := hKmem _ (hδvK i)
    have hc's : 0 ≤ c' * (s * D₀) := by positivity
    rw [hzr, norm_mul, hω, one_mul, hc', norm_mul, hu1, mul_one, Complex.norm_real,
      Real.norm_of_nonneg hc's]
    calc c' * (s * D₀) ≤ 1 * (s * D₀) := by gcongr
      _ = s * D₀ := one_mul _
  have hzdiag : diagonal z = kroneckerMap (· * ·) (diagonal fun k : Fin q => rootQ q ^ (k : ℕ))
      (fromBlocks (diagonal lam) 0 0 (diagonal δv)) := by
    rw [fromBlocks_diagonal, diagonal_kronecker_diagonal, hz]
  have hBz : ‖matOp 2 (B - diagonal z)‖ ≤ ηB := by
    have hsplit : B - diagonal z =
        kroneckerMap (· * ·) (diagonal fun k : Fin q => rootQ q ^ (k : ℕ))
          (P * shiftMat (Fintype.card (Fin D₀ ⊕ Fin N)) * P' -
            fromBlocks (diagonal lam) 0 0 (diagonal δv)) + (c : ℂ) • E := by
      rw [hB, hzdiag]
      ext x y
      simp only [Matrix.sub_apply, Matrix.add_apply, kroneckerMap_apply, Matrix.smul_apply,
        smul_eq_mul]
      ring
    have hk := norm_matOp_kron_diagonal_le (fun k : Fin q => (hω k).le)
      (P * shiftMat (Fintype.card (Fin D₀ ⊕ Fin N)) * P' -
        fromBlocks (diagonal lam) 0 0 (diagonal δv))
    rw [hsplit, matOp_add, matOp_smul]
    calc _ ≤ _ + ‖(c : ℂ) • matOp 2 E‖ := norm_add_le _ _
      _ ≤ ηB / 2 + c * ‖matOp 2 E‖ := by
          rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hc0.le]
          exact add_le_add (hk.trans hPA) le_rfl
      _ ≤ ηB := by linarith
  -- back to the old coordinates by `W ⊕ 1`
  obtain ⟨U, hU⟩ : ∃ U : Matrix (Fin d ⊕ Fin (q * N)) (Fin d ⊕ Fin (q * N)) ℂ,
      U = fromBlocks W 0 0 1 := ⟨_, rfl⟩
  obtain ⟨U', hU'⟩ : ∃ U' : Matrix (Fin d ⊕ Fin (q * N)) (Fin d ⊕ Fin (q * N)) ℂ,
      U' = fromBlocks W' 0 0 1 := ⟨_, rfl⟩
  have hU₁ : U' * U = 1 := by
    rw [hU, hU', fromBlocks_multiply]
    simp [hW₁]
  have hU₂ : U * U' = 1 := by
    rw [hU, hU', fromBlocks_multiply]
    simp [hW₂]
  have hBτ : B.submatrix (idleEquiv N σ₀) (idleEquiv N σ₀) =
      Matrix.reindex (idleEquiv N σ₀).symm (idleEquiv N σ₀).symm B := by
    rw [reindex_apply, Equiv.symm_symm]
  refine ⟨q * N, U * B.submatrix (idleEquiv N σ₀) (idleEquiv N σ₀) * U',
    fromBlocks G 0 0 ((kroneckerMap (· * ·) (cycMat q) (1 : Matrix (Fin N) (Fin N) ℂ)).submatrix
      finProdFinEquiv.symm finProdFinEquiv.symm), U *ᵥ (v ∘ idleEquiv N σ₀),
    (kroneckerMap (· * ·) (cycMat q) (1 : Matrix (Fin N) (Fin N) ℂ)).submatrix
      finProdFinEquiv.symm finProdFinEquiv.symm, 𝓡, ?_, ?_,
    kron_cycMat_submatrix_mem_unitaryGroup hq _, rfl, ?_, h𝓡0, ?_⟩
  · refine isNilpotent_conj hU₁ hU₂ ?_
    have h1 := hBnil.map (Matrix.reindexAlgEquiv ℂ ℂ (idleEquiv N σ₀).symm)
    rwa [Matrix.coe_reindexAlgEquiv, ← hBτ] at h1
  · have h1 := (hBg.reindex (idleEquiv N σ₀)).conj hU₂ hU₁
    have hGU : U * (kroneckerMap (· * ·) (cycMat q)
        (1 : Matrix (Fin D₀ ⊕ Fin N) (Fin D₀ ⊕ Fin N) ℂ)).submatrix (idleEquiv N σ₀)
          (idleEquiv N σ₀) * U' =
        fromBlocks G 0 0 ((kroneckerMap (· * ·) (cycMat q)
          (1 : Matrix (Fin N) (Fin N) ℂ)).submatrix finProdFinEquiv.symm finProdFinEquiv.symm) := by
      rw [kron_cycMat_submatrix_idleEquiv, hU, hU', fromBlocks_conj_fromBlocks, hWG,
        Matrix.mul_assoc, hW₂, Matrix.mul_one]
    rwa [hGU] at h1
  · -- `S` is close to `t ⊕ 0`
    rw [← matOp_sub]
    have hΔ : (diagonal z).submatrix (idleEquiv N σ₀) (idleEquiv N σ₀) =
        fromBlocks (diagonal fun i => (s : ℂ) * (rootQ q ^ ((σ₀ i).1 : ℕ) * μ (σ₀ i).2)) 0 0
          (diagonal fun i => z (idleEquiv N σ₀ (Sum.inr i))) := by
      rw [submatrix_diagonal_equiv, fromBlocks_diagonal]
      congr 1
      funext x
      rcases x with i | i
      · simp only [Function.comp_apply, idleEquiv_inl, hzl, hlam, Sum.elim_inl]
        ring
      · rfl
    have hY : ‖matOp 2 (B.submatrix (idleEquiv N σ₀) (idleEquiv N σ₀) -
        fromBlocks (diagonal fun i => (s : ℂ) * (rootQ q ^ ((σ₀ i).1 : ℕ) * μ (σ₀ i).2)) 0 0
          (diagonal fun i => z (idleEquiv N σ₀ (Sum.inr i))))‖ ≤ ηB := by
      have hre : B.submatrix (idleEquiv N σ₀) (idleEquiv N σ₀) -
          (diagonal z).submatrix (idleEquiv N σ₀) (idleEquiv N σ₀) =
          Matrix.reindex (idleEquiv N σ₀).symm (idleEquiv N σ₀).symm (B - diagonal z) := by
        ext i j
        simp only [reindex_apply, Matrix.sub_apply, submatrix_apply, Equiv.symm_symm]
      rw [← hΔ, hre, norm_matOp_reindex]
      exact hBz
    have hF : ‖matOp 2 (diagonal fun i => z (idleEquiv N σ₀ (Sum.inr i)))‖ ≤ δ / 4 :=
      norm_matOp_diagonal_le 2 (by positivity) fun i => by
        rw [idleEquiv_inr]
        exact (hzF _ _).trans hsδ
    have hclose := norm_matOp_conj_sub_le 2 hY hWt hF
    rw [← hκ] at hclose
    rw [hU, hU']
    calc _ ≤ κ * ηB + δ / 4 := hclose
      _ ≤ κ * (δ / (4 * κ)) + δ / 4 := by gcongr
      _ = δ / 2 := by field_simp; ring
      _ < δ := by linarith
  · -- the recovery estimates
    intro f hf
    obtain ⟨r, hr, hrf⟩ := h𝓡 f hf
    refine ⟨r, hr, ?_⟩
    have hrec := norm_aeval_recover_le (h𝓕.2.2 f hf).1 hh.le hηB1
      (fun x => norm_le_of_mem_star (hzstar x)) hBz (by positivity)
      (fun x => (hrf (z x) (hzstar x)).le) (hLf f hf) (hLrr r hr)
    rw [aeval_matOp, aeval_conj hU₁ hU₂, hU, hU']
    calc _ ≤ κ * ‖matOp 2 (aeval (B.submatrix (idleEquiv N σ₀) (idleEquiv N σ₀))
          (r.comp f - X))‖ := by
          rw [hκ]
          exact norm_matOp_conj_fromBlocks_le 2 W W' _
      _ = κ * ‖aeval (matOp 2 B) (r.comp f - X)‖ := by
          rw [hBτ, aeval_reindex, norm_matOp_reindex, aeval_matOp]
      _ ≤ κ * (ε / (4 * κ) + (Lr * Lf + 1) * ηB) := by gcongr
      _ = ε / 4 + κ * (Lr * Lf + 1) * ηB := by field_simp
      _ ≤ ε / 4 + κ * (Lr * Lf + 1) * (ε / (4 * κ * (Lr * Lf + 1))) := by gcongr
      _ = ε / 2 := by field_simp; ring
      _ < ε := by linarith

/-- **Increasing the grading order.** Append the fewest orthonormal coordinates making the
dimension a multiple of `q'`, join them to the cyclic chain by small links, and grade the chain
by `e^{2πik/q'}`; the `(q'/q)`-th power of the new grading is `G ⊕ Wf` with `Wf` unitary. -/
theorem exists_refine {q q' : ℕ} (hq : 0 < q) (hq' : 0 < q') (hqq' : q ∣ q') {ι : Type*}
    [Fintype ι] [DecidableEq ι] {t G : Matrix ι ι ℂ} {e : ι → ℂ} (ht : IsNilpotent t)
    (hg : IsGraded q t G e) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (n : ℕ) (S G' : Matrix (ι ⊕ Fin n) (ι ⊕ Fin n) ℂ) (e' : ι ⊕ Fin n → ℂ)
      (Wf : Matrix (Fin n) (Fin n) ℂ),
      IsNilpotent S ∧ IsGraded q' S G' e' ∧ Wf ∈ Matrix.unitaryGroup (Fin n) ℂ ∧
      G' ^ (q' / q) = fromBlocks G 0 0 Wf ∧ ‖matOp 2 S - matOp 2 (fromBlocks t 0 0 0)‖ < δ :=
  RefineChain.exists_refinement hq hq' hqq' ht hg hδ

/-- **One round of the prime construction** as one ordinary step for `K = {0}`: middle action
`0`, the grading order passes from `q` to `q'`, the radius meets the recovery requirement
`r · Λ ≤ ρ` of the previous round, and every member of the scheduled family `𝓕` is recovered at
the next level with error `ρ`, with one Lipschitz bound `Λ'` for the next round. -/
theorem exists_prStep {q q' m : ℕ} (hq : 0 < q) (hq' : 0 < q') (hqq' : q ∣ q')
    (st : Stage 2 m) (hd : 0 < st.d) {G : Matrix (Fin st.d) (Fin st.d) ℂ} {e : Fin st.d → ℂ}
    (hg : IsGraded q st.T G e) {𝓕 : Set ℂ[X]} (h𝓕 : FamilyOK q 𝓕) (Λ : ℝ) {ρ : ℝ}
    (hρ : 0 < ρ) :
    ∃ (o : StepOut 2 two_ne_top_ennreal {0} st) (G' : Matrix (Fin o.nx.d) (Fin o.nx.d) ℂ)
      (e' : Fin o.nx.d → ℂ) (W : FinLp 2 (Roots o.ch) →L[ℂ] FinLp 2 (Roots o.ch)) (Λ' : ℝ),
      IsGraded q' o.nx.T G' e' ∧ o.V = 0 ∧ o.r * Λ ≤ ρ ∧ (∀ y, ‖W y‖ = ‖y‖) ∧
      matOp 2 G' ^ (q' / q) =
        (coordStep 2 two_ne_top_ennreal o.ch).diag (matOp 2 G) W (matOp 2 G) ∧
      ∀ f ∈ 𝓕, ∃ r : ℂ[X], r.coeff 0 = 0 ∧ ‖aeval (matOp 2 o.nx.T) (r.comp f - X)‖ ≤ ρ ∧
        lipConst (r.comp f - X) (5 + 1) ≤ Λ' :=
  PrimeRound.exists_prStep_of hq hq' hqq'
    (fun _ _ hd _ _ _ ht hg _ _ _ h𝓕 _ _ hδ hε => exists_idle hq hd ht hg h𝓕 hδ hε) st hd hg h𝓕
    Λ hρ

end TransitiveOperators
