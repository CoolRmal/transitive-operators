module

public import Mathlib

/-!
# Polynomials with prescribed jets and small coefficients at `1` (Lemma `inverse-jet` of §8)

In the unipotent variable `z = 1 + w` a forward test polynomial `f(w)` becomes `f(z - 1)`. For
every order `N` and tolerance `ε` there are a radius `1 + θ` and polynomials `q_j` with
`q_j ≡ w^(j+1) mod w^N` such that `‖q_j(U)‖ ≤ ε` for every `U` in a normed algebra with
`‖1 + U‖ ≤ 1 + θ`. With `h_M(z) = (1 + z + ⋯ + z^(M-1))/M` (so `h_M(1) = 1` and
`(z - 1) h_M(z) = (z^M - 1)/M` has coefficient sum `2/M`), take
`P_k(z) = (z - 1)^k (1 - (1 - h_M(z))^N)`: then `P_k - (z-1)^k` is divisible by `(z - 1)^N`, and
`P_k` has coefficient sum at most `2^(N+k)/M` (expand `1 - (1 - h)^N` in powers of `h`, use
`‖h‖ = 1` and `‖(z - 1) h‖ = 2/M` for the coefficient-sum norm, which is submultiplicative).
Then `q_k(w) = P_k(1 + w)` and `‖q_k(U)‖ ≤ ∑_i |[z^i] P_k| ‖1 + U‖^i`.

Also: for a nilpotent `t` with `t^N = 0` on a finite-dimensional space, every polynomial without
constant term acts as `∑_{j<N} a_j t^(j+1)` with `∑ |a_j| ≤ C ‖f(t)‖`, `C` depending only on `t`
(the same argument as in `Spectrum/ModFamily.lean`).
-/

@[expose] public section

noncomputable section

open Polynomial

namespace TransitiveOperators

/-- In a normed ring with `‖1‖ ≤ 1`, the norm of a power is at most the power of the norm. -/
theorem norm_pow_le_of_norm_one_le {A : Type*} [NormedRing A] (h1 : ‖(1 : A)‖ ≤ 1) (a : A)
    (i : ℕ) : ‖a ^ i‖ ≤ ‖a‖ ^ i := by
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · simpa using h1
  · exact norm_pow_le' a hi

/-- The norm of a polynomial in an element of a normed algebra is at most the weighted
coefficient sum. -/
theorem norm_aeval_le_sum_coeff_alg {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]
    (h1 : ‖(1 : A)‖ ≤ 1) (P : ℂ[X]) (a : A) :
    ‖aeval a P‖ ≤ ∑ i ∈ P.support, ‖P.coeff i‖ * ‖a‖ ^ i := by
  have h : aeval a P = ∑ i ∈ P.support, P.coeff i • a ^ i := by
    rw [aeval_def, eval₂_eq_sum, Polynomial.sum_def]
    simp [Algebra.smul_def]
  rw [h]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  refine (norm_smul_le _ _).trans ?_
  exact mul_le_mul_of_nonneg_left (norm_pow_le_of_norm_one_le h1 a i) (norm_nonneg _)

/-- **Lemma `inverse-jet`.** Polynomials with the jets of the monomials `w^(j+1)` at `0` that
are small on every `U` with `‖1 + U‖ ≤ 1 + θ`. -/
theorem exists_jetFamily (N : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ θ : ℝ, 0 < θ ∧ ∃ q : Fin N → ℂ[X], (∀ j, X ^ N ∣ q j - X ^ ((j : ℕ) + 1)) ∧
      (∀ j, (q j).coeff 0 = 0) ∧
      ∀ {A : Type*} [NormedRing A] [NormedAlgebra ℂ A], ‖(1 : A)‖ ≤ 1 → ∀ U : A,
        ‖1 + U‖ ≤ 1 + θ → ∀ j, ‖aeval U (q j)‖ ≤ ε := by
  -- the constant of the final estimate and the degree `M` of the averaging polynomial
  obtain ⟨C, hC⟩ : ∃ C : ℝ, C = 3 ^ N * 4 * (N * 4 ^ N) := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ := exists_nat_ge (C / ε + 1)
  have hM1 : (1 : ℝ) ≤ M := by
    have : 0 ≤ C / ε := div_nonneg (by rw [hC]; positivity) hε.le
    linarith
  have hM0 : (0 : ℝ) < M := by linarith
  have hMC : C / M ≤ ε := by
    rw [div_le_iff₀ hM0]
    have := (div_le_iff₀ hε).1 (show C / ε ≤ M by linarith)
    linarith
  -- `h = (1 + (1 + X) + ⋯ + (1 + X)^(M-1)) / M`, and `q_j = X^j (X h) ∑_{i<N} (1 - h)^i`
  set h : ℂ[X] := (M : ℂ)⁻¹ • ∑ m ∈ Finset.range M, (1 + X) ^ m with hh
  set G : ℂ[X] := ∑ i ∈ Finset.range N, (1 - h) ^ i with hG
  refine ⟨1 / M, by positivity, fun j => X ^ (j : ℕ) * (X * h) * G, ?_, ?_, ?_⟩
  · -- the jet condition
    intro j
    have hX1 : X ∣ 1 - h := by
      rw [X_dvd_iff, coeff_zero_eq_eval_zero]
      have hMc : (M : ℂ) ≠ 0 := by exact_mod_cast hM0.ne'
      simp [hh, eval_finsetSum, hMc]
    have heq : X ^ (j : ℕ) * (X * h) * G - X ^ ((j : ℕ) + 1) =
        -(X ^ ((j : ℕ) + 1) * (1 - h) ^ N) := by
      have := mul_neg_geom_sum (1 - h) N
      rw [sub_sub_cancel] at this
      rw [show X ^ (j : ℕ) * (X * h) * G = X ^ ((j : ℕ) + 1) * (h * G) by ring, hG, this]
      ring
    rw [heq, dvd_neg]
    exact Dvd.dvd.mul_left (pow_dvd_pow_of_dvd hX1 N) _
  · -- no constant term
    intro j
    rw [← X_dvd_iff]
    exact ⟨X ^ (j : ℕ) * h * G, by ring⟩
  · -- the estimate
    intro A _ _ h1 U hU j
    set Y : A := 1 + U with hY
    set H : A := (M : ℂ)⁻¹ • ∑ m ∈ Finset.range M, Y ^ m with hH
    have hθ : (1 : ℝ) / M ≤ 1 := by rw [div_le_one hM0]; exact hM1
    have hval : aeval U (X ^ (j : ℕ) * (X * h) * G) =
        U ^ (j : ℕ) * (U * H) * ∑ i ∈ Finset.range N, (1 - H) ^ i := by
      simp [hh, hG, hH, hY, map_sum]
    rw [hval]
    -- powers of `Y` up to `M` have norm at most `3`
    have hYm : ∀ m ≤ M, ‖Y ^ m‖ ≤ 3 := by
      intro m hm
      calc ‖Y ^ m‖ ≤ ‖Y‖ ^ m := norm_pow_le_of_norm_one_le h1 Y m
        _ ≤ (1 + 1 / M) ^ m := pow_le_pow_left₀ (norm_nonneg _) hU m
        _ ≤ (1 + 1 / M) ^ M := pow_le_pow_right₀ (by simp) hm
        _ ≤ Real.exp (1 / M) ^ M := pow_le_pow_left₀ (by positivity)
            (by linarith [Real.add_one_le_exp (1 / (M : ℝ))]) M
        _ = Real.exp 1 := by rw [← Real.exp_natCast_mul, mul_one_div_cancel hM0.ne']
        _ ≤ 3 := by linarith [Real.exp_one_lt_d9]
    have hMinv : ‖((M : ℂ)⁻¹)‖ = (M : ℝ)⁻¹ := by simp
    have hHn : ‖H‖ ≤ 3 := by
      rw [hH, norm_smul, hMinv]
      calc (M : ℝ)⁻¹ * ‖∑ m ∈ Finset.range M, Y ^ m‖ ≤ (M : ℝ)⁻¹ * ∑ _m ∈ Finset.range M, 3 := by
            gcongr
            exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun m hm =>
              hYm m (Finset.mem_range.1 hm).le)
        _ = 3 := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; field_simp
    have hUH : ‖U * H‖ ≤ 4 / M := by
      have hgeom : U * ∑ m ∈ Finset.range M, Y ^ m = Y ^ M - 1 := by
        have := mul_geom_sum Y M
        rwa [hY, add_sub_cancel_left] at this
      rw [hH, mul_smul_comm, hgeom, norm_smul, hMinv]
      calc (M : ℝ)⁻¹ * ‖Y ^ M - 1‖ ≤ (M : ℝ)⁻¹ * (3 + 1) := by
            gcongr
            exact (norm_sub_le _ _).trans (add_le_add (hYm M le_rfl) h1)
        _ = 4 / M := by ring
    have hU3 : ‖U‖ ≤ 3 := by
      calc ‖U‖ = ‖Y - 1‖ := by rw [hY, add_sub_cancel_left]
        _ ≤ ‖Y‖ + ‖(1 : A)‖ := norm_sub_le _ _
        _ ≤ 3 := by linarith
    have hGn : ‖∑ i ∈ Finset.range N, (1 - H) ^ i‖ ≤ N * 4 ^ N := by
      have h4 : ‖1 - H‖ ≤ 4 := (norm_sub_le _ _).trans (by linarith)
      calc ‖∑ i ∈ Finset.range N, (1 - H) ^ i‖ ≤ ∑ _i ∈ Finset.range N, (4 : ℝ) ^ N := by
            refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => ?_)
            calc ‖(1 - H) ^ i‖ ≤ ‖1 - H‖ ^ i := norm_pow_le_of_norm_one_le h1 _ i
              _ ≤ 4 ^ i := pow_le_pow_left₀ (norm_nonneg _) h4 i
              _ ≤ 4 ^ N := pow_le_pow_right₀ (by norm_num) (Finset.mem_range.1 hi).le
        _ = N * 4 ^ N := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    calc ‖U ^ (j : ℕ) * (U * H) * ∑ i ∈ Finset.range N, (1 - H) ^ i‖
        ≤ ‖U ^ (j : ℕ)‖ * ‖U * H‖ * ‖∑ i ∈ Finset.range N, (1 - H) ^ i‖ := norm_mul₃_le
      _ ≤ 3 ^ N * (4 / M) * (N * 4 ^ N) := by
          gcongr
          calc ‖U ^ (j : ℕ)‖ ≤ ‖U‖ ^ (j : ℕ) := norm_pow_le_of_norm_one_le h1 U j
            _ ≤ 3 ^ (j : ℕ) := pow_le_pow_left₀ (norm_nonneg _) hU3 _
            _ ≤ 3 ^ N := pow_le_pow_right₀ (by norm_num) j.isLt.le
      _ = C / M := by rw [hC]; ring
      _ ≤ ε := hMC

/-- Coefficients of the action of a polynomial on a nilpotent, bounded by its norm. -/
theorem exists_coeff_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] (t : E →L[ℂ] E) {N : ℕ} (hN : t ^ N = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : ℂ[X], f.coeff 0 = 0 → ∃ a : Fin N → ℂ,
      (∑ j, ‖a j‖) ≤ C * ‖aeval t f‖ ∧ ∑ j, a j • t ^ ((j : ℕ) + 1) = aeval t f := by
  -- the combinations `a ↦ ∑ a_j t^(j+1)`; they contain every `f(t)` with `f(0) = 0`
  set Ψ := Fintype.linearCombination ℂ fun j : Fin N => t ^ ((j : ℕ) + 1) with hΨ
  have hmem : ∀ f : ℂ[X], f.coeff 0 = 0 → aeval t f ∈ LinearMap.range Ψ := by
    intro f hf
    rw [hΨ, Fintype.range_linearCombination, aeval_eq_sum_range]
    refine Submodule.sum_mem _ fun n _ => ?_
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [hf, zero_smul]
      exact Submodule.zero_mem _
    refine Submodule.smul_mem _ _ ?_
    rcases le_or_gt n N with hnN | hnN
    · refine Submodule.subset_span ⟨⟨n - 1, by omega⟩, ?_⟩
      change t ^ (n - 1 + 1) = t ^ n
      rw [Nat.sub_add_cancel hn]
    · rw [show n = N + (n - N) by omega, pow_add, hN, zero_mul]
      exact Submodule.zero_mem _
  -- on a complement `W` of the kernel, `Ψ` is injective, hence antilipschitz
  obtain ⟨W, hW⟩ := Submodule.exists_isCompl (LinearMap.ker Ψ)
  have hker : LinearMap.ker (Ψ ∘ₗ W.subtype) = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro c hc
    exact Subtype.ext (Submodule.disjoint_def.1 hW.disjoint _ hc c.2)
  obtain ⟨Kc, -, hKc⟩ := (Ψ ∘ₗ W.subtype).exists_antilipschitzWith hker
  refine ⟨N * Kc, by positivity, fun f hf => ?_⟩
  obtain ⟨a, ha⟩ := hmem f hf
  have hatop : a ∈ LinearMap.ker Ψ ⊔ W := by rw [hW.sup_eq_top]; exact Submodule.mem_top
  obtain ⟨k, hk, c, hc, rfl⟩ := Submodule.mem_sup.1 hatop
  have hΨc : Ψ c = aeval t f := by
    rw [← ha, map_add, LinearMap.mem_ker.1 hk, zero_add]
  refine ⟨c, ?_, by rw [← hΨc, hΨ, Fintype.linearCombination_apply]⟩
  have hle : ‖c‖ ≤ Kc * ‖aeval t f‖ := by
    have := hKc.le_mul_norm (map_zero _) ⟨c, hc⟩
    simpa [hΨc] using this
  calc (∑ j, ‖c j‖) ≤ ∑ _j : Fin N, ‖c‖ := Finset.sum_le_sum fun j _ => norm_le_pi_norm c j
    _ = N * ‖c‖ := by simp
    _ ≤ N * (Kc * ‖aeval t f‖) := by gcongr
    _ = N * Kc * ‖aeval t f‖ := by ring

end TransitiveOperators
