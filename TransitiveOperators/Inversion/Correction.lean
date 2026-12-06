module

public import TransitiveOperators.Inversion.CorrectionModel

/-!
# Finite correction of inverse moments (Lemma `cyclic-correction` of §8)

Let `0 < r < s < 1` and let `(a_k)_{k ≥ 0}` be a sequence (the manuscript's `a_{k+1}`) with
`∑ s^(k+1) |a_k| < ∞`. On an arbitrarily large finite `ℓ^p` space (`1 ≤ p ≤ ∞`) there are a
nilpotent `U`, a unit vector `e₀` and a functional `g` with `g e₀ = 0`,
`‖g‖ ≤ ∑ r^(k+1) |a_k|` and `∑_k s^(k+1) |a_k + g((1+U)^{-(k+1)} e₀)| ≤ ε`, where `B = 1 + U`
is close to a model `B₀ = C ⊕ (1 + D)`:

* `C = Δ P Δ⁻¹` is the weighted cycle on `M = m + 1` coordinates (`Cycle.lean`): the weights are
  `r` on the first `N` steps and at most `r^{-N/(M-N)} ≤ 1 + δ/2` elsewhere, `C^{-n} e₀ = Δ_n e_n`,
  so with `g(e_n) = -r^n a_{n-1}` (`1 ≤ n ≤ N`) we get `g(C^{-(k+1)} e₀) = -a_k` for `k < N`,
  `= 0` for `N ≤ k < M`, and `|g(C^{-(k+1)} e₀)| ≤ ‖g‖ r^{-N}` always; the moment sum of the
  model is at most the tail of `a` plus `‖g‖ r^{-N} s^(M+1)/(1 - s)` (`CorrectionModel.lean`);
* `C = W diag(ζ) W⁻¹` with `W = Δ V`, `V` a Vandermonde matrix in the `M`-th roots of unity; the
  block form of the path lemma (`exists_blockForm`, with `K` the circle `|z + 1| = 1` and
  `ν = ζ - 1`) gives a nilpotent `A` that is `δ'`-close to `diag(ζ - 1) ⊕ D`, `D` a block model
  of width `ε'`, and `U = (W ⊕ 1) A (W ⊕ 1)⁻¹`, so `‖B - B₀‖ ≤ ‖W‖ ‖W⁻¹‖ δ'`;
* `1 + D` is bounded above by `1 + ε'` and below by `1 - ε'`, so `B₀ = S Q S⁻¹` with
  `S = Δ ⊕ 1`, `Q = P ⊕ (1 + D)` gives `‖B₀^{-i}‖ ≤ r^{-N} (1 - ε')^{-i}`;
* the inverse moments pass from `B₀` to `B` by `sum_moment_perturb_le`, which is linear in
  `‖B^{-1} - B₀^{-1}‖` with a constant independent of the dimension of `D` (the closeness in
  `exists_inverse_moment_perturb` is chosen after the ring, which here depends on `δ'`);
* `‖B‖ ≤ 1 + δ`, `‖B y‖ ≥ (r - δ) ‖y‖`, and the columns of `W` give approximate eigenvectors
  of `B` for every point of the unit circle (the roots of unity are `2π/M`-dense).

The construction lives on `ℓ^p(Fin M ⊕ Fin N')` and is transported to `ℓ^p(Fin L)` by an
isometry.
-/

@[expose] public section

noncomputable section

open Matrix WithLp
open scoped ENNReal Real

namespace TransitiveOperators

/-- Conjugation by a linear isometry does not increase the operator norm. -/
theorem norm_conjContinuousAlgEquiv_le {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (e : E ≃ₗᵢ[ℂ] F) (T : E →L[ℂ] E) :
    ‖e.toContinuousLinearEquiv.conjContinuousAlgEquiv T‖ ≤ ‖T‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x => by
    rw [ContinuousLinearEquiv.conjContinuousAlgEquiv_apply_apply]
    calc ‖e.toContinuousLinearEquiv (T (e.toContinuousLinearEquiv.symm x))‖
        = ‖T (e.symm x)‖ := LinearIsometryEquiv.norm_map _ _
      _ ≤ ‖T‖ * ‖e.symm x‖ := T.le_opNorm _
      _ = ‖T‖ * ‖x‖ := by rw [LinearIsometryEquiv.norm_map]

set_option maxHeartbeats 1000000 in
/-- **Finite correction of inverse moments**, on `ℓ^p` of some finite type. -/
theorem exists_correction_aux (p : ℝ≥0∞) [Fact (1 ≤ p)] {r s : ℝ} (hr : 0 < r) (hrs : r < s)
    (hs : s < 1) {δ ε κ : ℝ} (hδ : 0 < δ) (hε : 0 < ε) (hκ : 0 < κ) (a : ℕ → ℂ)
    (ha : Summable fun k => s ^ (k + 1) * ‖a k‖) (L₀ : ℕ) :
    ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (U : FinLp p ι →L[ℂ] FinLp p ι)
      (e₀ : FinLp p ι) (g : FinLp p ι →L[ℂ] ℂ),
      L₀ ≤ Fintype.card ι ∧ IsNilpotent U ∧ ‖e₀‖ = 1 ∧ g e₀ = 0 ∧
      ‖g‖ ≤ ∑' k, r ^ (k + 1) * ‖a k‖ ∧
      ‖1 + U‖ ≤ 1 + δ ∧ (∀ y, (r - δ) * ‖y‖ ≤ ‖(1 + U) y‖) ∧
      (∀ ν : ℂ, ‖ν‖ = 1 → ∃ c : FinLp p ι, ‖c‖ = 1 ∧ ‖(1 + U) c - ν • c‖ ≤ κ) ∧
      ∀ n : ℕ, ∑ k ∈ Finset.range n,
        s ^ (k + 1) * ‖a k + g ((Ring.inverse (1 + U) ^ (k + 1)) e₀)‖ ≤ ε := by
  classical
  have hr1 : r < 1 := hrs.trans hs
  have hs0 : 0 < s := hr.trans hrs
  set G : ℝ := ∑' k, r ^ (k + 1) * ‖a k‖ with hGdef
  have hG0 : 0 ≤ G := tsum_nonneg fun k => by positivity
  /- the tail of the moments -/
  obtain ⟨N, hNtail⟩ : ∃ N : ℕ, ∑' j, s ^ (j + N + 1) * ‖a (j + N)‖ ≤ ε / 3 :=
    ((tendsto_sum_nat_add fun k => s ^ (k + 1) * ‖a k‖).eventually
      (ge_mem_nhds (by positivity : (0 : ℝ) < ε / 3))).exists
  set K : ℝ := (r ^ N)⁻¹ with hKdef
  have hK1 : 1 ≤ K := (one_le_inv₀ (pow_pos hr N)).2 (pow_le_one₀ hr.le hr1.le)
  have hK0 : 0 ≤ K := zero_le_one.trans hK1
  /- the size `m + 1` of the cycle -/
  set c₀ : ℝ := Real.log (1 + δ / 2) / (-Real.log r) with hc₀
  have hlogr : Real.log r < 0 := Real.log_neg hr hr1
  have hc₀pos : 0 < c₀ := div_pos (Real.log_pos (by linarith)) (by linarith)
  obtain ⟨k₀, hk₀⟩ : ∃ k₀ : ℕ, ∀ k ≥ k₀, G * K * (s ^ k / (1 - s)) ≤ ε / 3 := by
    have ht : Filter.Tendsto (fun k : ℕ => G * K * (s ^ k / (1 - s))) Filter.atTop
        (nhds 0) := by
      have := ((tendsto_pow_atTop_nhds_zero_of_lt_one hs0.le hs).div_const (1 - s)).const_mul
        (G * K)
      simpa using this
    exact Filter.eventually_atTop.1 (ht.eventually (ge_mem_nhds (by positivity)))
  set m : ℕ := N + L₀ + k₀ + ⌈(N : ℝ) / c₀⌉₊ + ⌈4 * π / κ⌉₊ with hm
  have hNm : N ≤ m := by omega
  have hc : (N : ℝ) / ((m : ℝ) + 1 - N) ≤ c₀ := by
    have h1 : (N : ℝ) / c₀ ≤ ⌈(N : ℝ) / c₀⌉₊ := Nat.le_ceil _
    have h2 : ((N + ⌈(N : ℝ) / c₀⌉₊ : ℕ) : ℝ) ≤ m := by exact_mod_cast (by omega)
    push_cast at h2
    have hpos : (0 : ℝ) < m + 1 - N := by linarith [Nat.cast_nonneg (α := ℝ) ⌈(N : ℝ) / c₀⌉₊]
    rw [div_le_iff₀ hpos]
    have h3 : (N : ℝ) / c₀ ≤ m + 1 - N := by linarith
    calc (N : ℝ) = N / c₀ * c₀ := by field_simp
      _ ≤ (m + 1 - N) * c₀ := by gcongr
      _ = c₀ * (m + 1 - N) := by ring
  have hweight : r ^ (-((N : ℝ) / ((m : ℝ) + 1 - N))) ≤ 1 + δ / 2 := by
    rw [Real.rpow_def_of_pos hr]
    have hlog : Real.log (1 + δ / 2) = c₀ * (-Real.log r) := by
      have : Real.log r ≠ 0 := hlogr.ne
      rw [hc₀]
      field_simp
    calc Real.exp (Real.log r * -((N : ℝ) / ((m : ℝ) + 1 - N)))
        ≤ Real.exp (Real.log (1 + δ / 2)) := by
          gcongr
          rw [hlog]
          nlinarith [mul_le_mul_of_nonneg_right hc (neg_nonneg.2 hlogr.le)]
      _ = 1 + δ / 2 := Real.exp_log (by linarith)
  have hgeom : G * K * (s ^ (m + 2) / (1 - s)) ≤ ε / 3 := hk₀ _ (by omega)
  have hM2π : 2 * π / ((m : ℝ) + 1) ≤ κ / 2 := by
    have h1 : 4 * π / κ ≤ ⌈4 * π / κ⌉₊ := Nat.le_ceil _
    have h2 : (⌈4 * π / κ⌉₊ : ℝ) ≤ m := by exact_mod_cast (by omega)
    rw [div_le_iff₀ hκ] at h1
    rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right h2 hκ.le]
  /- the width `ε'` of the blocks and the constants of the inverse moments -/
  set ε' : ℝ := min (δ / 2) ((1 - s) / 2) with hε'
  have hε'0 : 0 < ε' := lt_min (by positivity) (by linarith)
  have hε'δ : ε' ≤ δ / 2 := min_le_left _ _
  have hε's : ε' ≤ (1 - s) / 2 := min_le_right _ _
  have h1ε' : 0 < 1 - ε' := by linarith
  set ρ : ℝ := (1 - ε')⁻¹ with hρ
  have hρ0 : 0 ≤ ρ := (inv_pos.2 h1ε').le
  have hρs : ρ < s⁻¹ := inv_strictAnti₀ hs0 (by linarith)
  set ρ' : ℝ := (ρ + s⁻¹) / 2 with hρ'
  have hρρ' : ρ < ρ' := by linarith
  have hsρ' : s * ρ' < 1 := by
    have h1 : s * s⁻¹ = 1 := mul_inv_cancel₀ hs0.ne'
    have h2 : s * ρ < s * s⁻¹ := mul_lt_mul_of_pos_left hρs hs0
    rw [hρ']
    linarith
  have hρ'0 : 0 ≤ ρ' := hρ0.trans hρρ'.le
  set Sg : ℝ := ∑' k : ℕ, ((k : ℝ) + 1) * (s * ρ') ^ k with hSg
  have hSg0 : 0 ≤ Sg :=
    tsum_nonneg fun k => mul_nonneg (by positivity) (pow_nonneg (mul_nonneg hs0.le hρ'0) _)
  set Z : ℝ := 2 / r * (K * ρ) with hZ
  have hZ0 : 0 ≤ Z := mul_nonneg (by positivity) (mul_nonneg hK0 hρ0)
  have hKZ : 0 ≤ K * Z := mul_nonneg hK0 hZ0
  set Dm : ℝ := G * K ^ 2 * Z * s * Sg with hDm
  have hDm0 : 0 ≤ Dm :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hG0 (sq_nonneg K)) hZ0) hs0.le) hSg0
  /- the closeness `η` of `B` to the model -/
  set η : ℝ := min (min (δ / 2) (κ / 2))
    (min (r / 2) (min ((ρ' - ρ) / (K * Z + 1)) (ε / (3 * (Dm + 1))))) with hη
  have hηpos : 0 < η := lt_min (lt_min (by positivity) (by positivity))
    (lt_min (by positivity) (lt_min (div_pos (by linarith) (by linarith))
      (div_pos hε (by linarith))))
  have hηδ : η ≤ δ / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have hηκ : η ≤ κ / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hηr : η ≤ r / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hηρ : K * Z * η ≤ ρ' - ρ := by
    have h : η ≤ (ρ' - ρ) / (K * Z + 1) :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    calc K * Z * η ≤ K * Z * ((ρ' - ρ) / (K * Z + 1)) := mul_le_mul_of_nonneg_left h hKZ
      _ ≤ ρ' - ρ := by
          rw [mul_div_assoc']
          exact div_le_of_le_mul₀ (by linarith) (by linarith) (by nlinarith)
  have hηε : Dm * η ≤ ε / 3 := by
    have h : η ≤ ε / (3 * (Dm + 1)) :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    calc Dm * η ≤ Dm * (ε / (3 * (Dm + 1))) := mul_le_mul_of_nonneg_left h hDm0
      _ ≤ ε / 3 := by
          rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith
  /- the eigenvector matrices and the accuracy `δ'` of the block form -/
  set W := cycEigvec m r N with hW
  set Winv := cycEigvecInv m r N with hWinv
  have hWmax : 0 < max ‖lpOp p W‖ 1 := lt_max_of_lt_right one_pos
  have hWimax : 0 < max ‖lpOp p Winv‖ 1 := lt_max_of_lt_right one_pos
  set δ' : ℝ := η / (max ‖lpOp p W‖ 1 * max ‖lpOp p Winv‖ 1) with hδ'
  have hδ'pos : 0 < δ' := div_pos hηpos (mul_pos hWmax hWimax)
  /- the block form -/
  have hKconn : IsPreconnected (Metric.sphere (-1 : ℂ) 1) :=
    isPreconnected_sphere (by rw [Complex.rank_real_complex]; exact Nat.one_lt_ofNat) _ _
  have h0K : (0 : ℂ) ∈ Metric.sphere (-1 : ℂ) 1 := by simp
  set ν : Fin (m + 1) → ℂ := fun j => cycEig m j - 1 with hν
  have hνinj : Function.Injective ν := fun i j h =>
    cycEig_injective m (by simpa [hν] using h)
  have hνK : ∀ j, ν j ∈ Metric.sphere (-1 : ℂ) 1 := fun j => by
    rw [mem_sphere_iff_norm, hν]
    simp [norm_cycEig]
  obtain ⟨N', A, D, β, πD, lam, hA, hAF, hD⟩ :=
    exists_blockForm p hKconn h0K hε'0 hνinj hνK hδ'pos
  /- the matrices on `Fin (m + 1) ⊕ Fin N'` -/
  set Y : Matrix (Fin N') (Fin N') ℂ := 1 + D with hY
  set F := fromBlocks (diagonal ν) 0 0 D with hF
  set Fζ := fromBlocks (diagonal (cycEig m)) 0 0 Y with hFζdef
  set T := fromBlocks W 0 0 (1 : Matrix (Fin N') (Fin N') ℂ) with hT
  set Tinv := fromBlocks Winv 0 0 (1 : Matrix (Fin N') (Fin N') ℂ) with hTinv
  set S := fromBlocks (cycDiag m r N) 0 0 (1 : Matrix (Fin N') (Fin N') ℂ) with hS
  set Sinv := fromBlocks (cycDiagInv m r N) 0 0 (1 : Matrix (Fin N') (Fin N') ℂ) with hSinv
  set Q := fromBlocks (cycShift m) 0 0 Y with hQ
  set X₀ := fromBlocks (cycWShift m r N) 0 0 Y with hX₀
  have hTT : T * Tinv = 1 := fromBlocks_one_inv (cycEigvec_mul_inv hr)
  have hTT' : Tinv * T = 1 := fromBlocks_one_inv (cycEigvecInv_mul hr)
  have hSS : S * Sinv = 1 := fromBlocks_one_inv (cycDiag_mul_cycDiagInv hr)
  have hSS' : Sinv * S = 1 := fromBlocks_one_inv (cycDiagInv_mul_cycDiag hr)
  have hX₀S : X₀ = S * Q * Sinv := by
    rw [hS, hQ, hSinv, fromBlocks_one_mul, fromBlocks_mul_one, ← cycWShift_eq_diag]
  have hX₀T : X₀ = T * Fζ * Tinv := by
    rw [hT, hFζdef, hTinv, fromBlocks_one_mul, fromBlocks_mul_one, hW, hWinv,
      ← cycWShift_eq_eigvec]
  have hFζ : Fζ = 1 + F := by
    have h1 : diagonal (cycEig m) = 1 + diagonal ν := by
      rw [← diagonal_one, diagonal_add]
      congr 1
      ext j
      simp [hν]
    rw [hFζdef, hF, hY, h1, ← fromBlocks_one, fromBlocks_add]
    simp
  /- the operators -/
  set U : FinLp p (Fin (m + 1) ⊕ Fin N') →L[ℂ] FinLp p (Fin (m + 1) ⊕ Fin N') :=
    lpOp p (T * A * Tinv) with hU
  set B₀ : FinLp p (Fin (m + 1) ⊕ Fin N') →L[ℂ] FinLp p (Fin (m + 1) ⊕ Fin N') :=
    lpOp p X₀ with hB₀
  have hUnil : IsNilpotent U := (IsNilpotent.conj hTT hTT' hA).map (lpOp p)
  have hBsub : 1 + U - B₀ = lpOp p (T * (A - F) * Tinv) := by
    rw [hU, hB₀, hX₀T, hFζ, ← map_one (lpOp p), ← map_add, ← map_sub]
    congr 1
    rw [mul_add, add_mul, mul_one, hTT, mul_sub, sub_mul]
    abel
  have hBη : ‖1 + U - B₀‖ ≤ η := by
    rw [hBsub, map_mul, map_mul]
    have hT1 : ‖lpOp p T‖ ≤ max ‖lpOp p W‖ 1 :=
      norm_lpOp_fromBlocks_le _ _ (le_max_left _ _) (norm_lpOp_one_le.trans (le_max_right _ _))
    have hT2 : ‖lpOp p Tinv‖ ≤ max ‖lpOp p Winv‖ 1 :=
      norm_lpOp_fromBlocks_le _ _ (le_max_left _ _) (norm_lpOp_one_le.trans (le_max_right _ _))
    calc ‖lpOp p T * lpOp p (A - F) * lpOp p Tinv‖
        ≤ ‖lpOp p T‖ * ‖lpOp p (A - F)‖ * ‖lpOp p Tinv‖ := norm_mul₃_le
      _ ≤ max ‖lpOp p W‖ 1 * δ' * max ‖lpOp p Winv‖ 1 := by gcongr
      _ = η := by
          rw [hδ']
          field_simp
  /- the model `B₀` -/
  have hY_up : ‖lpOp p Y‖ ≤ 1 + ε' := hD.norm_one_add_le hε'0.le
  have hY_low : ∀ y, (1 - ε') * ‖y‖ ≤ ‖lpOp p Y y‖ := hD.mul_norm_le_one_add (by linarith)
  have hB₀_up : ‖B₀‖ ≤ 1 + δ / 2 :=
    norm_lpOp_fromBlocks_le _ _ ((norm_lpOp_cycWShift_le hNm hr hr1).trans hweight)
      (hY_up.trans (by linarith))
  have hrε' : r ≤ 1 - ε' := by linarith
  have hB₀_low : ∀ y, r * ‖y‖ ≤ ‖B₀ y‖ :=
    mul_norm_le_lpOp_fromBlocks _ _ hr (mul_norm_le_lpOp_cycWShift hNm hr hr1)
      fun v => (mul_le_mul_of_nonneg_right hrε' (norm_nonneg _)).trans (hY_low v)
  have hB₀unit : IsUnit B₀ := isUnit_of_mul_norm_le hr hB₀_low
  have hQ_low : ∀ y, (1 - ε') * ‖y‖ ≤ ‖lpOp p Q y‖ :=
    mul_norm_le_lpOp_fromBlocks _ _ h1ε'
      (fun u => (mul_le_of_le_one_left (norm_nonneg _) (by linarith)).trans
        (norm_le_lpOp_cycShift u)) hY_low
  have hQunit : IsUnit (lpOp p Q) := isUnit_of_mul_norm_le h1ε' hQ_low
  have hQinv : ‖Ring.inverse (lpOp p Q)‖ ≤ ρ := norm_ringInverse_le_of_mul_norm_le h1ε' hQ_low
  have hSop : lpOp p S * lpOp p Sinv = 1 := by rw [← map_mul, hSS, map_one]
  have hSop' : lpOp p Sinv * lpOp p S = 1 := by rw [← map_mul, hSS', map_one]
  have hB₀S : B₀ = lpOp p S * lpOp p Q * lpOp p Sinv := by rw [hB₀, hX₀S, map_mul, map_mul]
  have hS_norm : ‖lpOp p S‖ ≤ K := by
    refine norm_lpOp_fromBlocks_le _ _ ?_ (norm_lpOp_one_le.trans hK1)
    rw [cycDiag]
    exact norm_lpOp_diagonal_le hK0 fun i => by
      rw [Complex.norm_real, Real.norm_of_nonneg (cycWeight_pos hr i).le]
      exact cycWeight_le hNm hr hr1 i
  have hSi_norm : ‖lpOp p Sinv‖ ≤ 1 := by
    refine norm_lpOp_fromBlocks_le _ _ ?_ norm_lpOp_one_le
    rw [cycDiagInv]
    exact norm_lpOp_diagonal_le zero_le_one fun i => by
      rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (cycWeight_pos hr i).le]
      exact inv_le_one_of_one_le₀ (one_le_cycWeight hNm hr hr1 i)
  have hB₀pow : ∀ i : ℕ, ‖Ring.inverse B₀ ^ i‖ ≤ K * ρ ^ i := by
    intro i
    rw [hB₀S, ringInverse_conj hSop hSop' hQunit, conj_pow hSop hSop']
    have h1 : ‖Ring.inverse (lpOp p Q) ^ i‖ ≤ ρ ^ i :=
      (norm_clm_pow_le _ i).trans (pow_le_pow_left₀ (norm_nonneg _) hQinv i)
    calc _ ≤ ‖lpOp p S‖ * ‖Ring.inverse (lpOp p Q) ^ i‖ * ‖lpOp p Sinv‖ := norm_mul₃_le
      _ ≤ K * ρ ^ i * 1 := by gcongr
      _ = K * ρ ^ i := mul_one _
  clear_value U B₀ X₀ Q Sinv S Tinv T Fζ F Y
  /- the perturbation `B = 1 + U` -/
  have hB_up : ‖1 + U‖ ≤ 1 + δ := by
    calc ‖1 + U‖ = ‖B₀ + (1 + U - B₀)‖ := by rw [add_sub_cancel]
      _ ≤ ‖B₀‖ + ‖1 + U - B₀‖ := norm_add_le _ _
      _ ≤ 1 + δ := by linarith
  have hB_low : ∀ y, (r - η) * ‖y‖ ≤ ‖(1 + U) y‖ := by
    intro y
    have h1 := hB₀_low y
    have h2 : ‖(1 + U - B₀) y‖ ≤ η * ‖y‖ :=
      ((1 + U - B₀).le_opNorm y).trans (mul_le_mul_of_nonneg_right hBη (norm_nonneg _))
    have h3 : (1 + U) y = B₀ y + (1 + U - B₀) y := by
      rw [sub_apply]
      abel
    have h5 := norm_sub_le (B₀ y + (1 + U - B₀) y) ((1 + U - B₀) y)
    rw [add_sub_cancel_right] at h5
    rw [h3]
    nlinarith
  have hB_low' : ∀ y, r / 2 * ‖y‖ ≤ ‖(1 + U) y‖ := fun y =>
    (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)).trans (hB_low y)
  have hBunit : IsUnit (1 + U) := isUnit_of_mul_norm_le (by positivity) hB_low'
  have hBinv : ‖Ring.inverse (1 + U)‖ ≤ 2 / r := by
    have := norm_ringInverse_le_of_mul_norm_le (by positivity) hB_low'
    rwa [inv_div] at this
  set E := Ring.inverse (1 + U) - Ring.inverse B₀ with hE
  have hEeq : E = Ring.inverse (1 + U) * (B₀ - (1 + U)) * Ring.inverse B₀ := by
    rw [mul_sub, sub_mul, mul_assoc, Ring.mul_inverse_cancel _ hB₀unit, mul_one,
      Ring.inverse_mul_cancel _ hBunit, one_mul]
  have hEnorm : ‖E‖ ≤ Z * η := by
    rw [hEeq]
    have h1 : ‖B₀ - (1 + U)‖ ≤ η := by rw [norm_sub_rev]; exact hBη
    have h2 : ‖Ring.inverse B₀‖ ≤ K * ρ := by simpa using hB₀pow 1
    calc _ ≤ ‖Ring.inverse (1 + U)‖ * ‖B₀ - (1 + U)‖ * ‖Ring.inverse B₀‖ := norm_mul₃_le
      _ ≤ 2 / r * η * (K * ρ) := by gcongr
      _ = Z * η := by rw [hZ]; ring
  have hEρ : ρ + K * ‖E‖ ≤ ρ' := by
    have := mul_le_mul_of_nonneg_left hEnorm hK0
    nlinarith
  have hpert := sum_moment_perturb_le hK0 hρ0 hs0.le hsρ' hB₀pow hEρ
  have hXE : Ring.inverse B₀ + E = Ring.inverse (1 + U) := by rw [hE]; abel
  rw [hXE] at hpert
  /- the functional and the unit vector -/
  set g := corrFun p m r N (Fin N') a with hgdef
  set e₀ : FinLp p (Fin (m + 1) ⊕ Fin N') := PiLp.single p (Sum.inl 0) 1 with he₀def
  have he₀ : e₀ = cycVec p m r N (Fin N') 0 := (cycVec_zero hNm).symm
  have he₀1 : ‖e₀‖ = 1 := by rw [he₀def, PiLp.norm_single, norm_one]
  have hg : ‖g‖ ≤ G := norm_corrFun_le hr hrs a ha
  refine ⟨Fin (m + 1) ⊕ Fin N', inferInstance, inferInstance, U, e₀, g, ?_, hUnil, he₀1, ?_,
    hg, hB_up, fun y => ?_, fun ν' hν' => ?_, fun n => ?_⟩
  · rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
    omega
  · rw [he₀]
    exact corrFun_cycVec_zero hNm a
  · exact (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)).trans (hB_low y)
  · /- approximate eigenvectors -/
    obtain ⟨j, hj⟩ := exists_cycEig_near m hν'
    set e : FinLp p (Fin (m + 1) ⊕ Fin N') := PiLp.single p (Sum.inl j) 1 with he
    have hFζe : lpOp p Fζ e = cycEig m j • e := by
      rw [he, lpOp_single]
      ext i
      rcases i with i | i
      · by_cases h : i = j <;> simp [hFζdef, diagonal_apply, h]
      · simp [hFζdef]
    set c₀ := lpOp p T e with hc₀
    have hc₀B : B₀ c₀ = cycEig m j • c₀ := by
      rw [hB₀, hc₀, ← mul_apply_eq_comp, ← map_mul, hX₀T, mul_assoc, mul_assoc, hTT', mul_one,
        map_mul, mul_apply_eq_comp, hFζe, map_smul]
    have hc₀ne : c₀ ≠ 0 := by
      intro h
      have h1 : lpOp p Tinv c₀ = e := by
        rw [hc₀, ← mul_apply_eq_comp, ← map_mul, hTT', map_one, one_apply_eq_self]
      rw [h, map_zero] at h1
      have he1 : ‖e‖ = 1 := by rw [he, PiLp.norm_single, norm_one]
      rw [← h1, norm_zero] at he1
      exact zero_ne_one he1
    set cc := ((‖c₀‖⁻¹ : ℝ) : ℂ) • c₀ with hcc
    have hcc1 : ‖cc‖ = 1 := by
      rw [hcc, norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 (norm_nonneg _)),
        inv_mul_cancel₀ (norm_ne_zero_iff.2 hc₀ne)]
    have hBc : B₀ cc = cycEig m j • cc := by rw [hcc, map_smul, hc₀B, smul_comm]
    refine ⟨cc, hcc1, ?_⟩
    have h1 : (1 + U) cc - ν' • cc = (1 + U - B₀) cc + (cycEig m j - ν') • cc := by
      rw [sub_apply, hBc, sub_smul]
      abel
    rw [h1]
    calc _ ≤ ‖(1 + U - B₀) cc‖ + ‖(cycEig m j - ν') • cc‖ := norm_add_le _ _
      _ ≤ η * 1 + ‖cycEig m j - ν'‖ * 1 := by
          gcongr
          · exact ((1 + U - B₀).le_opNorm cc).trans (by rw [hcc1, mul_one, mul_one]; exact hBη)
          · rw [norm_smul, hcc1]
      _ ≤ κ := by linarith
  · /- the moments -/
    have hmodel := sum_moment_model_le hNm hr hr1 hs0.le hs a ha hg n
    have hterm : ∀ k, s ^ (k + 1) * ‖a k + g ((Ring.inverse (1 + U) ^ (k + 1)) e₀)‖ ≤
        s ^ (k + 1) * ‖a k + g (cycVec p m r N (Fin N') (k + 1))‖ +
          G * (s ^ (k + 1) * ‖Ring.inverse (1 + U) ^ (k + 1) - Ring.inverse B₀ ^ (k + 1)‖) := by
      intro k
      have hv : (Ring.inverse B₀ ^ (k + 1)) e₀ = cycVec p m r N (Fin N') (k + 1) := by
        have hB₀' : B₀ = lpOp p (fromBlocks (cycWShift m r N) 0 0 Y) := by rw [hB₀, hX₀]
        rw [he₀, hB₀']
        exact ringInverse_pow_cycVec hr Y (hB₀' ▸ hB₀unit) (k + 1)
      have h1 : a k + g ((Ring.inverse (1 + U) ^ (k + 1)) e₀) =
          (a k + g (cycVec p m r N (Fin N') (k + 1))) +
            g ((Ring.inverse (1 + U) ^ (k + 1) - Ring.inverse B₀ ^ (k + 1)) e₀) := by
        rw [sub_apply, map_sub, hv]
        ring
      have h2 : ‖g ((Ring.inverse (1 + U) ^ (k + 1) - Ring.inverse B₀ ^ (k + 1)) e₀)‖ ≤
          G * ‖Ring.inverse (1 + U) ^ (k + 1) - Ring.inverse B₀ ^ (k + 1)‖ := by
        refine (g.le_opNorm _).trans ?_
        refine (mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _)
          (norm_nonneg _)).trans ?_
        rw [he₀1, mul_one]
        exact mul_le_mul_of_nonneg_right hg (norm_nonneg _)
      rw [h1]
      calc _ ≤ s ^ (k + 1) * (‖a k + g (cycVec p m r N (Fin N') (k + 1))‖ +
            G * ‖Ring.inverse (1 + U) ^ (k + 1) - Ring.inverse B₀ ^ (k + 1)‖) := by
            gcongr
            exact (norm_add_le _ _).trans (by gcongr)
        _ = _ := by ring
    have hpertG : G * (K ^ 2 * ‖E‖ * s * Sg) ≤ Dm * η := by
      calc G * (K ^ 2 * ‖E‖ * s * Sg) = (G * K ^ 2 * s * Sg) * ‖E‖ := by ring
        _ ≤ (G * K ^ 2 * s * Sg) * (Z * η) :=
            mul_le_mul_of_nonneg_left hEnorm
              (mul_nonneg (mul_nonneg (mul_nonneg hG0 (sq_nonneg K)) hs0.le) hSg0)
        _ = Dm * η := by rw [hDm]; ring
    calc _ ≤ ∑ k ∈ Finset.range n,
          (s ^ (k + 1) * ‖a k + g (cycVec p m r N (Fin N') (k + 1))‖ +
            G * (s ^ (k + 1) * ‖Ring.inverse (1 + U) ^ (k + 1) - Ring.inverse B₀ ^ (k + 1)‖)) :=
          Finset.sum_le_sum fun k _ => hterm k
      _ = ∑ k ∈ Finset.range n, s ^ (k + 1) * ‖a k + g (cycVec p m r N (Fin N') (k + 1))‖ +
            G * ∑ k ∈ Finset.range n,
              s ^ (k + 1) * ‖Ring.inverse (1 + U) ^ (k + 1) - Ring.inverse B₀ ^ (k + 1)‖ := by
          rw [Finset.sum_add_distrib, Finset.mul_sum]
      _ ≤ (ε / 3 + ε / 3) + G * (K ^ 2 * ‖E‖ * s * Sg) := by
          gcongr
          · exact hmodel.trans (by linarith)
          · exact hpert n
      _ ≤ ε := by linarith

/-- **Finite correction of inverse moments.** -/
theorem exists_correction (p : ℝ≥0∞) [Fact (1 ≤ p)] {r s : ℝ} (hr : 0 < r) (hrs : r < s)
    (hs : s < 1) {δ ε κ : ℝ} (hδ : 0 < δ) (hε : 0 < ε) (hκ : 0 < κ) (a : ℕ → ℂ)
    (ha : Summable fun k => s ^ (k + 1) * ‖a k‖) (L₀ : ℕ) :
    ∃ (L : ℕ) (U : FinLp p (Fin L) →L[ℂ] FinLp p (Fin L)) (e₀ : FinLp p (Fin L))
      (g : FinLp p (Fin L) →L[ℂ] ℂ),
      L₀ ≤ L ∧ IsNilpotent U ∧ ‖e₀‖ = 1 ∧ g e₀ = 0 ∧ ‖g‖ ≤ ∑' k, r ^ (k + 1) * ‖a k‖ ∧
      ‖1 + U‖ ≤ 1 + δ ∧ (∀ y, (r - δ) * ‖y‖ ≤ ‖(1 + U) y‖) ∧
      (∀ ν : ℂ, ‖ν‖ = 1 → ∃ c : FinLp p (Fin L), ‖c‖ = 1 ∧ ‖(1 + U) c - ν • c‖ ≤ κ) ∧
      ∀ n : ℕ, ∑ k ∈ Finset.range n,
        s ^ (k + 1) * ‖a k + g ((Ring.inverse (1 + U) ^ (k + 1)) e₀)‖ ≤ ε := by
  obtain ⟨ι, _, _, U, e₀, g, hL, hU, he₀, hge₀, hg, hup, hlow, heig, hmom⟩ :=
    exists_correction_aux p hr hrs hs hδ hε hκ a ha L₀
  let e : FinLp p ι ≃ₗᵢ[ℂ] FinLp p (Fin (Fintype.card ι)) :=
    LinearIsometryEquiv.piLpCongrLeft p ℂ ℂ (Fintype.equivFin ι)
  let Φ := e.toContinuousLinearEquiv.conjContinuousAlgEquiv
  have hΦ : ∀ T x, Φ T x = e (T (e.symm x)) := fun T x => rfl
  have h1U : 1 + Φ U = Φ (1 + U) := by rw [map_add, map_one]
  refine ⟨Fintype.card ι, Φ U, e e₀, g.comp (e.symm.toContinuousLinearEquiv : _ →L[ℂ] _), hL,
    hU.map Φ, by rw [LinearIsometryEquiv.norm_map, he₀], ?_, ?_, ?_, fun y => ?_,
    fun ν hν => ?_, fun n => ?_⟩
  · simpa using hge₀
  · refine (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg g) fun y => ?_).trans hg
    refine (g.le_opNorm _).trans ?_
    simp
  · rw [h1U]
    exact (norm_conjContinuousAlgEquiv_le e _).trans hup
  · rw [h1U, hΦ, LinearIsometryEquiv.norm_map]
    have := hlow (e.symm y)
    rwa [LinearIsometryEquiv.norm_map] at this
  · obtain ⟨c, hc, hcν⟩ := heig ν hν
    refine ⟨e c, by rw [LinearIsometryEquiv.norm_map, hc], ?_⟩
    rw [h1U, hΦ, LinearIsometryEquiv.symm_apply_apply, ← map_smul, ← map_sub,
      LinearIsometryEquiv.norm_map]
    exact hcν
  · refine le_of_eq_of_le (Finset.sum_congr rfl fun k _ => ?_) (hmom n)
    rw [h1U, ← map_ringInverse, ← map_pow, hΦ, LinearIsometryEquiv.symm_apply_apply]
    simp

end TransitiveOperators
