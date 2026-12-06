module

public import Mathlib

/-!
# Powers of perturbed operators and the inverse-moment estimate

The manuscript proves the estimate (inverse-cauchy) of §8,
`∑_k s^k ‖B^{-k} - B₀^{-k}‖ ≤ 2 L² ξ s / (1 - s/τ)`, by Cauchy's coefficient estimate for the
resolvents. The formalization uses an algebraic substitute with the same use:

* `norm_pow_add_le`: if `‖X^i‖ ≤ K ρ^i` for all `i`, then `‖(X + E)^i‖ ≤ K (ρ + K ‖E‖)^i`
  (expand `(X + E)^i - X^i = ∑_{j<i} (X + E)^j E X^{i-1-j}` and induct);
* `norm_pow_add_sub_pow_le`: `‖(X + E)^i - X^i‖ ≤ i K² ‖E‖ (ρ + K ‖E‖)^(i-1)`;
* `exists_inverse_moment_perturb`: for units `u₀` whose inverse powers grow at most like
  `K ρ^i`, and `s ρ < 1`, every `u` close enough to `u₀` is a unit and
  `∑_k s^(k+1) ‖u⁻¹^(k+1) - u₀⁻¹^(k+1)‖` is as small as we like, uniformly in `u₀`
  (the closeness depends only on `K`, `ρ`, `s` and the tolerance);
* unipotent elements `u` (`u - 1` nilpotent) are units with unipotent inverses, and their powers
  grow subexponentially: `‖u^i‖ ≤ K ρ^i` for every `ρ > 1`.
-/

@[expose] public section

noncomputable section

namespace TransitiveOperators

section PowBound

variable {R : Type*} [NormedRing R]

/-- The noncommutative telescoping identity for powers of a sum. -/
theorem pow_add_sub_pow_eq_sum {S : Type*} [Ring S] (X E : S) (n : ℕ) :
    (X + E) ^ n - X ^ n = ∑ j ∈ Finset.range n, (X + E) ^ j * E * X ^ (n - 1 - j) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, pow_zero, mul_one]
    have : ∑ j ∈ Finset.range n, (X + E) ^ j * E * X ^ (n - j) =
        (∑ j ∈ Finset.range n, (X + E) ^ j * E * X ^ (n - 1 - j)) * X := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [Finset.mem_range] at hj
      rw [mul_assoc _ _ X, ← pow_succ, show n - 1 - j + 1 = n - j by omega]
    rw [this, ← ih, pow_succ, pow_succ, mul_add, sub_mul]
    abel

/-- The norm of the telescoping sum, with the power bound for `X`. -/
theorem norm_pow_add_sub_pow_le_sum {X E : R} {K ρ : ℝ}
    (hX : ∀ i : ℕ, ‖X ^ i‖ ≤ K * ρ ^ i) (n : ℕ) :
    ‖(X + E) ^ n - X ^ n‖ ≤
      ∑ j ∈ Finset.range n, ‖(X + E) ^ j‖ * ‖E‖ * (K * ρ ^ (n - 1 - j)) := by
  rw [pow_add_sub_pow_eq_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  refine (norm_mul_le _ _).trans ?_
  exact mul_le_mul (norm_mul_le _ _) (hX _) (norm_nonneg _)
    (mul_nonneg (norm_nonneg _) (norm_nonneg _))

/-- Powers of a perturbation of an element with power bound `K ρ^i`. -/
theorem norm_pow_add_le {X E : R} {K ρ : ℝ} (hK : 0 ≤ K) (hρ : 0 ≤ ρ)
    (hX : ∀ i : ℕ, ‖X ^ i‖ ≤ K * ρ ^ i) (i : ℕ) :
    ‖(X + E) ^ i‖ ≤ K * (ρ + K * ‖E‖) ^ i := by
  induction i using Nat.strong_induction_on with
  | _ n ih =>
  have h1 := norm_pow_add_sub_pow_le_sum (E := E) hX n
  have h2 : ∑ j ∈ Finset.range n, ‖(X + E) ^ j‖ * ‖E‖ * (K * ρ ^ (n - 1 - j)) ≤
      ∑ j ∈ Finset.range n, K * (ρ + K * ‖E‖) ^ j * ‖E‖ * (K * ρ ^ (n - 1 - j)) := by
    refine Finset.sum_le_sum fun j hj => ?_
    have := ih j (Finset.mem_range.1 hj)
    gcongr
  have h3 : ∑ j ∈ Finset.range n, K * (ρ + K * ‖E‖) ^ j * ‖E‖ * (K * ρ ^ (n - 1 - j)) =
      K * ((ρ + K * ‖E‖) ^ n - ρ ^ n) := by
    rw [← geom_sum₂_mul, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  calc ‖(X + E) ^ n‖ = ‖X ^ n + ((X + E) ^ n - X ^ n)‖ := by congr 1; abel
    _ ≤ ‖X ^ n‖ + ‖(X + E) ^ n - X ^ n‖ := norm_add_le _ _
    _ ≤ K * ρ ^ n + K * ((ρ + K * ‖E‖) ^ n - ρ ^ n) := by
        gcongr
        · exact hX n
        · exact h1.trans (h2.trans h3.le)
    _ = K * (ρ + K * ‖E‖) ^ n := by ring

/-- The difference of the powers of a perturbation. -/
theorem norm_pow_add_sub_pow_le {X E : R} {K ρ : ℝ} (hK : 0 ≤ K) (hρ : 0 ≤ ρ)
    (hX : ∀ i : ℕ, ‖X ^ i‖ ≤ K * ρ ^ i) (i : ℕ) :
    ‖(X + E) ^ i - X ^ i‖ ≤ i * K ^ 2 * ‖E‖ * (ρ + K * ‖E‖) ^ (i - 1) := by
  refine (norm_pow_add_sub_pow_le_sum hX i).trans ?_
  have hρa : ρ ≤ ρ + K * ‖E‖ := le_add_of_nonneg_right (by positivity)
  calc _ ≤ ∑ j ∈ Finset.range i, K ^ 2 * ‖E‖ * (ρ + K * ‖E‖) ^ (i - 1) := by
        refine Finset.sum_le_sum fun j hj => ?_
        have hj := Finset.mem_range.1 hj
        have e : (ρ + K * ‖E‖) ^ (i - 1) =
            (ρ + K * ‖E‖) ^ j * (ρ + K * ‖E‖) ^ (i - 1 - j) := by
          rw [← pow_add]; congr 1; omega
        rw [e]
        calc ‖(X + E) ^ j‖ * ‖E‖ * (K * ρ ^ (i - 1 - j)) ≤
              K * (ρ + K * ‖E‖) ^ j * ‖E‖ * (K * (ρ + K * ‖E‖) ^ (i - 1 - j)) := by
              gcongr
              exact norm_pow_add_le hK hρ hX j
          _ = _ := by ring
    _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring

/-- The identity `(1 - r)² ∑_{k<n} (k+1) r^k = 1 - (n+1) r^n + n r^(n+1)`. -/
theorem one_sub_sq_mul_sum_range_succ_mul_pow (r : ℝ) (n : ℕ) :
    (1 - r) ^ 2 * ∑ k ∈ Finset.range n, ((k : ℝ) + 1) * r ^ k =
      1 - (n + 1) * r ^ n + n * r ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    push_cast
    ring

/-- `(1 - r)² ∑_{k<n} (k+1) r^k ≤ 1` for `0 ≤ r ≤ 1`. -/
theorem one_sub_sq_mul_sum_range_succ_mul_pow_le {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1) (n : ℕ) :
    (1 - r) ^ 2 * ∑ k ∈ Finset.range n, ((k : ℝ) + 1) * r ^ k ≤ 1 := by
  rw [one_sub_sq_mul_sum_range_succ_mul_pow]
  have hr : 0 ≤ r ^ n := pow_nonneg h0 n
  have : (n : ℝ) * r ^ (n + 1) ≤ n * r ^ n := by
    rw [pow_succ]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hr h1) (Nat.cast_nonneg n)
  nlinarith

/-- **The inverse-moment estimate.** The closeness `ξ` depends only on `K`, `ρ`, `s`, `ε`. -/
theorem exists_inverse_moment_perturb [CompleteSpace R] {K ρ s ε : ℝ} (hK : 0 ≤ K)
    (hρ : 0 ≤ ρ) (hs : 0 ≤ s) (hsρ : s * ρ < 1) (hε : 0 < ε) :
    ∃ ξ : ℝ, 0 < ξ ∧ ∀ u u₀ : R, IsUnit u₀ → (∀ i : ℕ, ‖Ring.inverse u₀ ^ i‖ ≤ K * ρ ^ i) →
      ‖u - u₀‖ ≤ ξ → IsUnit u ∧ ∀ n : ℕ, ∑ k ∈ Finset.range n,
        s ^ (k + 1) * ‖Ring.inverse u ^ (k + 1) - Ring.inverse u₀ ^ (k + 1)‖ ≤ ε := by
  -- the margin `δ` of `s ρ` below `1`, the bound `L` for `‖u₀⁻¹‖`, the tolerance `η` for
  -- `‖u⁻¹ - u₀⁻¹‖`
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = (1 - s * ρ) / 2 := ⟨_, rfl⟩
  have hδ0 : 0 < δ := by rw [hδ]; linarith
  obtain ⟨L, hL⟩ : ∃ L : ℝ, L = K * ρ := ⟨_, rfl⟩
  have hL0 : 0 ≤ L := hL ▸ mul_nonneg hK hρ
  obtain ⟨η, hη⟩ : ∃ η : ℝ, η = min (δ / (s * K + 1)) (ε * δ ^ 2 / (s * K ^ 2 + 1)) :=
    ⟨_, rfl⟩
  have hsK : 0 ≤ s * K := mul_nonneg hs hK
  have hsK2 : 0 ≤ s * K ^ 2 := mul_nonneg hs (sq_nonneg K)
  have hη0 : 0 < η := hη ▸ lt_min (by positivity) (by positivity)
  refine ⟨min (1 / (2 * (L + 1))) (η / (2 * L ^ 2 + 1)), lt_min (by positivity)
    (by positivity), ?_⟩
  intro u u₀ hu₀ hX hξ
  obtain ⟨ν, hν⟩ : ∃ ν, ν = Ring.inverse u₀ := ⟨_, rfl⟩
  rw [← hν] at hX ⊢
  have hν1 : ‖ν‖ ≤ L := by simpa [hL] using hX 1
  have hξ1 : ‖u - u₀‖ ≤ 1 / (2 * (L + 1)) := hξ.trans (min_le_left _ _)
  have hξ2 : ‖u - u₀‖ ≤ η / (2 * L ^ 2 + 1) := hξ.trans (min_le_right _ _)
  have hLξ : L * ‖u - u₀‖ ≤ 1 / 2 := by
    calc L * ‖u - u₀‖ ≤ L * (1 / (2 * (L + 1))) := by gcongr
      _ ≤ 1 / 2 := by
          rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
          nlinarith
  -- `u = u₀ (1 + u₀⁻¹ (u - u₀))` is a unit
  have ht : ‖-(ν * (u - u₀))‖ < 1 := by
    rw [norm_neg]
    calc ‖ν * (u - u₀)‖ ≤ ‖ν‖ * ‖u - u₀‖ := norm_mul_le _ _
      _ ≤ L * ‖u - u₀‖ := by gcongr
      _ < 1 := by linarith
  have hu : IsUnit u := by
    have h := hu₀.mul (Units.oneSub _ ht).isUnit
    convert h using 1
    rw [Units.val_oneSub, sub_neg_eq_add, mul_add, mul_one, ← mul_assoc, hν,
      Ring.mul_inverse_cancel u₀ hu₀, one_mul]
    abel
  refine ⟨hu, fun n => ?_⟩
  obtain ⟨μ, hμ⟩ : ∃ μ, μ = Ring.inverse u := ⟨_, rfl⟩
  rw [← hμ]
  -- `‖u⁻¹‖ ≤ 2 L` and `‖u⁻¹ - u₀⁻¹‖ ≤ η`
  have hdiff : μ - ν = μ * (u₀ - u) * ν := by
    rw [mul_sub, sub_mul, hμ, Ring.inverse_mul_cancel u hu, one_mul, mul_assoc, hν,
      Ring.mul_inverse_cancel u₀ hu₀, mul_one]
  have hdn : ‖μ - ν‖ ≤ ‖μ‖ * ‖u - u₀‖ * L := by
    rw [hdiff]
    calc ‖μ * (u₀ - u) * ν‖ ≤ ‖μ‖ * ‖u₀ - u‖ * ‖ν‖ := norm_mul₃_le
      _ ≤ _ := by rw [norm_sub_rev]; gcongr
  have hμ2 : ‖μ‖ ≤ 2 * L := by
    have h1 : ‖μ‖ ≤ ‖ν‖ + ‖μ - ν‖ := by
      calc ‖μ‖ = ‖ν + (μ - ν)‖ := by congr 1; abel
        _ ≤ _ := norm_add_le _ _
    have h2 : ‖μ‖ * (L * ‖u - u₀‖) ≤ ‖μ‖ * (1 / 2) :=
      mul_le_mul_of_nonneg_left hLξ (norm_nonneg μ)
    nlinarith
  have he : ‖μ - ν‖ ≤ η := by
    calc ‖μ - ν‖ ≤ 2 * L * ‖u - u₀‖ * L := by
          refine hdn.trans ?_
          gcongr
      _ = 2 * L ^ 2 * ‖u - u₀‖ := by ring
      _ ≤ 2 * L ^ 2 * (η / (2 * L ^ 2 + 1)) := by gcongr
      _ ≤ η := by
          rw [mul_div_assoc', div_le_iff₀ (by positivity)]
          nlinarith
  have he1 : s * K * ‖μ - ν‖ ≤ δ := by
    calc s * K * ‖μ - ν‖ ≤ s * K * (δ / (s * K + 1)) := by
          gcongr
          exact he.trans (hη ▸ min_le_left _ _)
      _ ≤ δ := by
          rw [mul_div_assoc', div_le_iff₀ (by positivity)]
          nlinarith
  have he2 : s * K ^ 2 * ‖μ - ν‖ ≤ ε * δ ^ 2 := by
    calc s * K ^ 2 * ‖μ - ν‖ ≤ s * K ^ 2 * (ε * δ ^ 2 / (s * K ^ 2 + 1)) := by
          gcongr
          exact he.trans (hη ▸ min_le_right _ _)
      _ ≤ ε * δ ^ 2 := by
          rw [mul_div_assoc', div_le_iff₀ (by positivity)]
          nlinarith [mul_pos hε (pow_pos hδ0 2)]
  -- the ratio `r = s (ρ + K ‖u⁻¹ - u₀⁻¹‖)` stays below `1 - δ`
  have hr0 : 0 ≤ s * (ρ + K * ‖μ - ν‖) := by positivity
  have hr1 : s * (ρ + K * ‖μ - ν‖) ≤ 1 - δ := by
    have : s * (ρ + K * ‖μ - ν‖) = s * ρ + s * K * ‖μ - ν‖ := by ring
    rw [this]
    linarith
  have hS0 : 0 ≤ ∑ k ∈ Finset.range n, ((k : ℝ) + 1) * (s * (ρ + K * ‖μ - ν‖)) ^ k :=
    Finset.sum_nonneg fun k _ => by positivity
  have hS : ∑ k ∈ Finset.range n, ((k : ℝ) + 1) * (s * (ρ + K * ‖μ - ν‖)) ^ k ≤
      1 / δ ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    have h := one_sub_sq_mul_sum_range_succ_mul_pow_le hr0 (by linarith) n
    have hsq : δ ^ 2 ≤ (1 - s * (ρ + K * ‖μ - ν‖)) ^ 2 :=
      pow_le_pow_left₀ hδ0.le (by linarith) 2
    nlinarith
  calc ∑ k ∈ Finset.range n, s ^ (k + 1) * ‖μ ^ (k + 1) - ν ^ (k + 1)‖
      ≤ ∑ k ∈ Finset.range n,
          s * K ^ 2 * ‖μ - ν‖ * (((k : ℝ) + 1) * (s * (ρ + K * ‖μ - ν‖)) ^ k) := by
        refine Finset.sum_le_sum fun k _ => ?_
        have h := norm_pow_add_sub_pow_le (E := μ - ν) hK hρ hX (k + 1)
        rw [show ν + (μ - ν) = μ by abel, Nat.add_sub_cancel] at h
        calc s ^ (k + 1) * ‖μ ^ (k + 1) - ν ^ (k + 1)‖ ≤
              s ^ (k + 1) * (↑(k + 1) * K ^ 2 * ‖μ - ν‖ * (ρ + K * ‖μ - ν‖) ^ k) := by
              gcongr
          _ = _ := by rw [mul_pow]; push_cast; ring
    _ = s * K ^ 2 * ‖μ - ν‖ *
          ∑ k ∈ Finset.range n, ((k : ℝ) + 1) * (s * (ρ + K * ‖μ - ν‖)) ^ k := by
        rw [Finset.mul_sum]
    _ ≤ ε * δ ^ 2 * (1 / δ ^ 2) := mul_le_mul he2 hS hS0 (by positivity)
    _ = ε := by field_simp

/-- Unipotent elements are units. -/
theorem isUnit_of_isNilpotent_sub_one {u : R} (hu : IsNilpotent (u - 1)) : IsUnit u := by
  simpa using hu.isUnit_one_add

/-- The inverse of a unipotent element is unipotent. -/
theorem isNilpotent_inverse_sub_one {u : R} (hu : IsNilpotent (u - 1)) :
    IsNilpotent (Ring.inverse u - 1) := by
  have hU := isUnit_of_isNilpotent_sub_one hu
  have h1 := Ring.mul_inverse_cancel u hU
  have h2 := Ring.inverse_mul_cancel u hU
  have hc : Commute (Ring.inverse u) (u - 1) := by
    simp only [Commute, SemiconjBy, sub_mul, mul_sub, h1, h2, one_mul, mul_one]
  have := (hc.isNilpotent_mul_left hu).neg
  convert this using 1
  rw [mul_sub, h2, mul_one]
  abel

/-- A sum over `range k` of a nonnegative sequence vanishing from `n` on is at most its sum over
`range n`. -/
theorem sum_range_le_sum_range_of_eq_zero {f : ℕ → ℝ} {n : ℕ} (hf0 : ∀ m, 0 ≤ f m)
    (hfz : ∀ m, n ≤ m → f m = 0) (k : ℕ) :
    ∑ m ∈ Finset.range k, f m ≤ ∑ m ∈ Finset.range n, f m :=
  calc ∑ m ∈ Finset.range k, f m ≤ ∑ m ∈ Finset.range (max k n), f m :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (le_max_left _ _))
          fun _ _ _ => hf0 _
    _ = _ := (Finset.sum_subset (Finset.range_mono (le_max_right _ _))
          fun m _ hm => hfz m (by simpa using hm)).symm

/-- Powers of a unipotent element grow subexponentially. -/
theorem exists_norm_pow_le_of_isNilpotent_sub_one {u : R} (hu : IsNilpotent (u - 1)) {ρ : ℝ}
    (hρ : 1 < ρ) : ∃ K : ℝ, 0 ≤ K ∧ ∀ i : ℕ, ‖u ^ i‖ ≤ K * ρ ^ i := by
  obtain ⟨n, hn⟩ := hu
  have hρ1 : 0 < ρ - 1 := by linarith
  refine ⟨∑ m ∈ Finset.range n, ‖(u - 1) ^ m‖ / (ρ - 1) ^ m,
    Finset.sum_nonneg fun m _ => div_nonneg (norm_nonneg _) (pow_nonneg hρ1.le _), fun i => ?_⟩
  have hexp : u ^ i = ∑ m ∈ Finset.range (i + 1), i.choose m • (u - 1) ^ m := by
    have := (Commute.one_right (u - 1)).add_pow i
    rw [sub_add_cancel] at this
    rw [this]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [one_pow, mul_one, nsmul_eq_mul, Nat.cast_comm]
  have hchoose : ∀ m, (i.choose m : ℝ) * (ρ - 1) ^ m ≤ ρ ^ i := by
    intro m
    rcases le_or_gt m i with hm | hm
    · have h := add_pow (ρ - 1) 1 i
      rw [sub_add_cancel] at h
      rw [h]
      refine le_trans (le_of_eq ?_) (Finset.single_le_sum
        (f := fun m => (ρ - 1) ^ m * 1 ^ (i - m) * (i.choose m : ℝ))
        (fun j _ => mul_nonneg (mul_nonneg (pow_nonneg hρ1.le _) (by simp)) (Nat.cast_nonneg _))
        (Finset.mem_range.2 (Nat.lt_succ_of_le hm)))
      simp only [one_pow, mul_one]
      ring
    · rw [Nat.choose_eq_zero_of_lt hm, Nat.cast_zero, zero_mul]
      exact pow_nonneg (by linarith) _
  calc ‖u ^ i‖ ≤ ∑ m ∈ Finset.range (i + 1), (i.choose m : ℝ) * ‖(u - 1) ^ m‖ := by
        rw [hexp]
        exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ => norm_nsmul_le)
    _ ≤ ∑ m ∈ Finset.range (i + 1), ρ ^ i * (‖(u - 1) ^ m‖ / (ρ - 1) ^ m) := by
        refine Finset.sum_le_sum fun m _ => ?_
        rw [mul_div_assoc', le_div_iff₀ (pow_pos hρ1 m)]
        calc (i.choose m : ℝ) * ‖(u - 1) ^ m‖ * (ρ - 1) ^ m =
              ((i.choose m : ℝ) * (ρ - 1) ^ m) * ‖(u - 1) ^ m‖ := by ring
          _ ≤ ρ ^ i * ‖(u - 1) ^ m‖ := mul_le_mul_of_nonneg_right (hchoose m) (norm_nonneg _)
    _ = ρ ^ i * ∑ m ∈ Finset.range (i + 1), ‖(u - 1) ^ m‖ / (ρ - 1) ^ m := by
        rw [Finset.mul_sum]
    _ ≤ ρ ^ i * ∑ m ∈ Finset.range n, ‖(u - 1) ^ m‖ / (ρ - 1) ^ m := by
        refine mul_le_mul_of_nonneg_left (sum_range_le_sum_range_of_eq_zero
          (f := fun m => ‖(u - 1) ^ m‖ / (ρ - 1) ^ m)
          (fun m => div_nonneg (norm_nonneg _) (pow_nonneg hρ1.le _))
          (fun m hm => by simp [pow_eq_zero_of_le hm hn]) _) (pow_nonneg (by linarith) _)
    _ = _ := mul_comm _ _

end PowBound

end TransitiveOperators
