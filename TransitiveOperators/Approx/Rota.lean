module

public import TransitiveOperators.Approx.Similarity
public import TransitiveOperators.Closure.Hilden

/-!
# Rota's theorem in one-power form

Let `R` be an operator on a complex Hilbert space `H` with `‖Rᵐ‖ ≤ 1` for some `m ≥ 1`. Rota's
operator `V = (∑_{k<m} (Rᵏ)† Rᵏ)^{1/2}` (`rotaOp R m`, the square root of the continuous
functional calculus) satisfies `‖V x‖² = ∑_{k<m} ‖Rᵏ x‖²`. Hence

* `‖x‖ ≤ ‖V x‖` (the term `k = 0`), so `V` is invertible with `‖V⁻¹‖ ≤ 1`;
* `‖V R x‖² = ∑_{k<m} ‖R^(k+1) x‖² = ‖V x‖² - ‖x‖² + ‖Rᵐ x‖² ≤ ‖V x‖²`, so `‖V R V⁻¹‖ ≤ 1`;
* `‖V x‖² ≤ ∑_{k<m} ‖R‖^(2k) ‖x‖²`.

Applied to `ρ⁻¹ R`: if `‖Rᵐ‖ ≤ ρᵐ`, there is a similarity `V` with `‖V R V⁻¹‖ ≤ ρ`, `‖V⁻¹‖ ≤ 1`
and `‖V‖² ≤ ∑_{k<m} (‖R‖/ρ)^(2k)` (**E5**). The bound on `V` depends only on `m`, `ρ` and `‖R‖`;
this uniformity lets later approximation arguments fix `m` and `ρ` before the size of a
perturbation. Moreover `V` commutes with every operator commuting with `R` and `R†`.

**Corollaries (E5').** If for every `ρ > 0` some power satisfies `‖Rᵐ‖ ≤ ρᵐ` (for instance if
`σ(R) = {0}`, by Gelfand's formula), then `0 ∈ closure S(R)`. Block version: if `P` is an
orthogonal projection commuting with `T` and `P T P` satisfies the same condition, then conjugating
`T = P T P + (1 - P) T (1 - P)` by `P V + (1 - P)` makes the first block small, so
`(1 - P) T (1 - P) ∈ closure S(T)`. Combined with triangular extraction (E2): if a closed
subspace `K` is invariant under `T` and the compression of `T` to `K` is "quasinilpotent" in this
sense, then the compression `(1 - P) T (1 - P)` to `Kᗮ` lies in `closure S(T)`.

## Main statements

* `rotaOp`, `norm_rotaOp_apply_sq`, `isUnit_rotaOp`, `commute_rotaOp`.
* `exists_units_conj_norm_le_of_norm_pow_le` (E5) and its strengthening
  `exists_units_conj_norm_le_of_norm_pow_le'` (commutation with `R` and `R†`).
* `eventually_norm_pow_le_pow_of_gelfandRadius_lt`, `exists_norm_pow_le_pow_of_spectrum_eq_zero`.
* `zero_mem_closure_similarityOrbit_of_forall_exists_norm_pow_le`,
  `zero_mem_closure_similarityOrbit_of_spectrum_eq_zero` (E5').
* `one_sub_mul_mul_one_sub_mem_closure_similarityOrbit` (E5', block version),
  `one_sub_starProjection_mul_mul_mem_closure_similarityOrbit_of_invariant`, and their spectral
  forms `..._of_spectrum_eq_zero` (hypothesis `σ(P T P) = {0}`).
-/

@[expose] public section

noncomputable section

open Filter Topology
open scoped InnerProductSpace

namespace TransitiveOperators

section Gelfand

/-- If the Gelfand radius `lim ‖aᵏ‖^(1/k)` of `a` is less than `ρ`, then `‖aᵐ‖ ≤ ρᵐ` for all
large `m`. -/
theorem eventually_norm_pow_le_pow_of_gelfandRadius_lt {A : Type*} [SeminormedRing A] {a : A}
    {ρ : ℝ} (h : gelfandRadius a < ρ) : ∀ᶠ m in atTop, ‖a ^ m‖ ≤ ρ ^ m := by
  filter_upwards [(tendsto_gelfandRadius a).eventually (gt_mem_nhds h), eventually_ge_atTop 1]
    with k hk hk1
  calc ‖a ^ k‖ = (‖a ^ k‖ ^ (k : ℝ)⁻¹) ^ k :=
        (Real.rpow_inv_natCast_pow (norm_nonneg _) (by omega)).symm
    _ ≤ ρ ^ k := pow_le_pow_left₀ (by positivity) hk.le k

/-- In a complex Banach algebra, an element `a` with `σ(a) = {0}` has `‖aᵐ‖ ≤ ρᵐ` for some
`m ≥ 1`, for every `ρ > 0` (Gelfand's formula). -/
theorem exists_norm_pow_le_pow_of_spectrum_eq_zero {A : Type*} [NormedRing A]
    [NormedAlgebra ℂ A] [CompleteSpace A] {a : A} (ha : spectrum ℂ a = {0}) {ρ : ℝ}
    (hρ : 0 < ρ) : ∃ m ≥ 1, ‖a ^ m‖ ≤ ρ ^ m := by
  have h := eventually_norm_pow_le_pow_of_gelfandRadius_lt (a := a) (ρ := ρ)
    (by rw [gelfandRadius_eq_zero_of_spectrum_eq ha]; exact hρ)
  obtain ⟨m, hm, hm1⟩ := (h.and (eventually_ge_atTop 1)).exists
  exact ⟨m, hm1, hm⟩

/-- `‖Rᵏ x‖ ≤ ‖R‖ᵏ ‖x‖`, also for `k = 0` on the zero space. -/
theorem norm_pow_apply_le_pow_mul {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (R : X →L[ℂ] X) (k : ℕ) (x : X) : ‖(R ^ k) x‖ ≤ ‖R‖ ^ k * ‖x‖ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, pow_succ', mul_assoc]
    exact (R.le_opNorm _).trans (mul_le_mul_of_nonneg_left ih (norm_nonneg R))

end Gelfand

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

section RotaOp

/-- Rota's operator `(∑_{k<m} (Rᵏ)† Rᵏ)^{1/2}`, the square root of the continuous functional
calculus. It satisfies `‖rotaOp R m x‖² = ∑_{k<m} ‖Rᵏ x‖²` (`norm_rotaOp_apply_sq`). -/
def rotaOp (R : H →L[ℂ] H) (m : ℕ) : H →L[ℂ] H :=
  CFC.sqrt (∑ k ∈ Finset.range m, ContinuousLinearMap.adjoint (R ^ k) * R ^ k)

theorem sum_adjoint_pow_mul_pow_nonneg (R : H →L[ℂ] H) (m : ℕ) :
    0 ≤ ∑ k ∈ Finset.range m, ContinuousLinearMap.adjoint (R ^ k) * R ^ k :=
  Finset.sum_nonneg fun k _ => star_mul_self_nonneg (R ^ k)

theorem rotaOp_nonneg (R : H →L[ℂ] H) (m : ℕ) : 0 ≤ rotaOp R m :=
  CFC.sqrt_nonneg _

theorem isSelfAdjoint_rotaOp (R : H →L[ℂ] H) (m : ℕ) : IsSelfAdjoint (rotaOp R m) :=
  (rotaOp_nonneg R m).isSelfAdjoint

theorem rotaOp_mul_self (R : H →L[ℂ] H) (m : ℕ) :
    rotaOp R m * rotaOp R m =
      ∑ k ∈ Finset.range m, ContinuousLinearMap.adjoint (R ^ k) * R ^ k :=
  CFC.sqrt_mul_sqrt_self _ (sum_adjoint_pow_mul_pow_nonneg R m)

/-- The key identity `‖V x‖² = ∑_{k<m} ‖Rᵏ x‖²` for Rota's operator `V = rotaOp R m`. -/
theorem norm_rotaOp_apply_sq (R : H →L[ℂ] H) (m : ℕ) (x : H) :
    ‖rotaOp R m x‖ ^ 2 = ∑ k ∈ Finset.range m, ‖(R ^ k) x‖ ^ 2 := by
  have h : ⟪rotaOp R m x, rotaOp R m x⟫_ℂ =
      ∑ k ∈ Finset.range m, ⟪(R ^ k) x, (R ^ k) x⟫_ℂ := by
    rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint,
      (isSelfAdjoint_rotaOp R m).star_eq, ← mul_apply_eq_comp, rotaOp_mul_self, sum_apply,
      sum_inner]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_apply_eq_comp, ContinuousLinearMap.adjoint_inner_left]
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), h, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← norm_sq_eq_re_inner (𝕜 := ℂ)]

/-- For `m ≥ 1`, Rota's operator is bounded below by `1`. -/
theorem norm_le_norm_rotaOp_apply (R : H →L[ℂ] H) {m : ℕ} (hm : 1 ≤ m) (x : H) :
    ‖x‖ ≤ ‖rotaOp R m x‖ := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  have h := norm_rotaOp_apply_sq R (n + 1) x
  rw [Finset.sum_range_succ', pow_zero, one_apply_eq_self] at h
  have h0 : 0 ≤ ∑ k ∈ Finset.range n, ‖(R ^ (k + 1)) x‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp (by linarith)

/-- For `m ≥ 1`, Rota's operator is invertible: it is the square root of the strictly positive
operator `1 + ∑_{1≤k<m} (Rᵏ)† Rᵏ`. -/
theorem isUnit_rotaOp (R : H →L[ℂ] H) {m : ℕ} (hm : 1 ≤ m) : IsUnit (rotaOp R m) := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  have hpos : IsStrictlyPositive
      (∑ k ∈ Finset.range (n + 1), ContinuousLinearMap.adjoint (R ^ k) * R ^ k) := by
    rw [Finset.sum_range_succ', pow_zero, mul_one, ← ContinuousLinearMap.star_eq_adjoint,
      star_one]
    exact IsStrictlyPositive.nonneg_add
      (Finset.sum_nonneg fun k _ => star_mul_self_nonneg (R ^ (k + 1))) isStrictlyPositive_one
  exact hpos.isUnit_cfcSqrt

/-- Rota's operator commutes with every operator commuting with `R` and `R†`. -/
theorem commute_rotaOp {R X : H →L[ℂ] H} (h₁ : Commute X R)
    (h₂ : Commute X (ContinuousLinearMap.adjoint R)) (m : ℕ) : Commute X (rotaOp R m) := by
  have hS : Commute X (∑ k ∈ Finset.range m, ContinuousLinearMap.adjoint (R ^ k) * R ^ k) := by
    refine Commute.sum_right _ _ _ fun k _ => ?_
    rw [← ContinuousLinearMap.star_eq_adjoint, star_pow, ContinuousLinearMap.star_eq_adjoint]
    exact (h₂.pow_right k).mul_right (h₁.pow_right k)
  exact (hS.symm.cfcₙ_nnreal NNReal.sqrt).symm

/-- If `‖Rᵐ‖ ≤ 1`, then `‖V R x‖ ≤ ‖V x‖` for Rota's operator `V = rotaOp R m`. -/
theorem norm_rotaOp_apply_apply_le {R : H →L[ℂ] H} {m : ℕ} (hR : ‖R ^ m‖ ≤ 1) (x : H) :
    ‖rotaOp R m (R x)‖ ≤ ‖rotaOp R m x‖ := by
  have hshift : ‖rotaOp R m (R x)‖ ^ 2 + ‖x‖ ^ 2 = ‖rotaOp R m x‖ ^ 2 + ‖(R ^ m) x‖ ^ 2 := by
    rw [norm_rotaOp_apply_sq, norm_rotaOp_apply_sq]
    have h := Finset.sum_range_succ' (fun k => ‖(R ^ k) x‖ ^ 2) m
    have hk : ∀ k : ℕ, (R ^ (k + 1)) x = (R ^ k) (R x) := fun k => by
      rw [pow_succ, mul_apply_eq_comp]
    simp only [Finset.sum_range_succ, pow_zero, one_apply_eq_self, hk] at h
    linarith
  have hRm : ‖(R ^ m) x‖ ≤ ‖x‖ :=
    ((R ^ m).le_opNorm x).trans (mul_le_of_le_one_left (norm_nonneg x) hR)
  have hsq : ‖(R ^ m) x‖ ^ 2 ≤ ‖x‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hRm 2
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp (by linarith)

/-- `‖V‖² ≤ ∑_{k<m} ‖R‖^(2k)` for Rota's operator `V = rotaOp R m`. -/
theorem norm_rotaOp_sq_le (R : H →L[ℂ] H) (m : ℕ) :
    ‖rotaOp R m‖ ^ 2 ≤ ∑ k ∈ Finset.range m, ‖R‖ ^ (2 * k) := by
  set C := ∑ k ∈ Finset.range m, ‖R‖ ^ (2 * k)
  have hC : 0 ≤ C := Finset.sum_nonneg fun _ _ => by positivity
  have hbound : ‖rotaOp R m‖ ≤ Real.sqrt C := by
    refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg C) fun x => ?_
    have h : ‖rotaOp R m x‖ ^ 2 ≤ (Real.sqrt C * ‖x‖) ^ 2 := by
      rw [norm_rotaOp_apply_sq, mul_pow, Real.sq_sqrt hC, Finset.sum_mul]
      refine Finset.sum_le_sum fun k _ => ?_
      calc ‖(R ^ k) x‖ ^ 2 ≤ (‖R‖ ^ k * ‖x‖) ^ 2 := by
            gcongr
            exact norm_pow_apply_le_pow_mul R k x
        _ = ‖R‖ ^ (2 * k) * ‖x‖ ^ 2 := by ring
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp h
  calc ‖rotaOp R m‖ ^ 2 ≤ Real.sqrt C ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hbound 2
    _ = C := Real.sq_sqrt hC

end RotaOp

section Rota

/-- Rota's theorem, normalized form: if `‖Rᵐ‖ ≤ 1` with `m ≥ 1`, then Rota's operator `V`
satisfies `‖V R V⁻¹‖ ≤ 1`, `‖V⁻¹‖ ≤ 1`, `‖V‖² ≤ ∑_{k<m} ‖R‖^(2k)`, and commutes with every
operator commuting with `R` and `R†`. -/
theorem exists_units_conj_norm_le_one_of_norm_pow_le_one {R : H →L[ℂ] H} {m : ℕ} (hm : 1 ≤ m)
    (hR : ‖R ^ m‖ ≤ 1) :
    ∃ V : (H →L[ℂ] H)ˣ, ‖(V : H →L[ℂ] H) * R * (↑V⁻¹ : H →L[ℂ] H)‖ ≤ 1 ∧
      ‖(↑V⁻¹ : H →L[ℂ] H)‖ ≤ 1 ∧
      ‖(V : H →L[ℂ] H)‖ ^ 2 ≤ ∑ k ∈ Finset.range m, ‖R‖ ^ (2 * k) ∧
      ∀ X : H →L[ℂ] H, Commute X R → Commute X (ContinuousLinearMap.adjoint R) →
        Commute X (V : H →L[ℂ] H) := by
  set V := (isUnit_rotaOp R hm).unit with hVdef
  have hV : (V : H →L[ℂ] H) = rotaOp R m := rfl
  have hVV : ∀ y, (V : H →L[ℂ] H) ((↑V⁻¹ : H →L[ℂ] H) y) = y := fun y => by
    rw [← mul_apply_eq_comp, Units.mul_inv, one_apply_eq_self]
  refine ⟨V, ?_, ?_, ?_, fun X h₁ h₂ => hV ▸ commute_rotaOp h₁ h₂ m⟩
  · refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y => ?_
    rw [one_mul, mul_apply_eq_comp, mul_apply_eq_comp]
    calc ‖(V : H →L[ℂ] H) (R ((↑V⁻¹ : H →L[ℂ] H) y))‖ ≤
          ‖(V : H →L[ℂ] H) ((↑V⁻¹ : H →L[ℂ] H) y)‖ := by
          rw [hV]
          exact norm_rotaOp_apply_apply_le hR _
      _ = ‖y‖ := by rw [hVV]
  · refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y => ?_
    rw [one_mul]
    calc ‖(↑V⁻¹ : H →L[ℂ] H) y‖ ≤ ‖(V : H →L[ℂ] H) ((↑V⁻¹ : H →L[ℂ] H) y)‖ := by
          rw [hV]
          exact norm_le_norm_rotaOp_apply R hm _
      _ = ‖y‖ := by rw [hVV]
  · rw [hV]
    exact norm_rotaOp_sq_le R m

/-- **E5, Rota's theorem in one-power form**, with commutation: if `1 ≤ m`, `0 < ρ` and
`‖Rᵐ‖ ≤ ρᵐ`, then Rota's operator `V` of `ρ⁻¹ R` satisfies `‖V R V⁻¹‖ ≤ ρ`, `‖V⁻¹‖ ≤ 1`,
`‖V‖² ≤ ∑_{k<m} (‖R‖/ρ)^(2k)`, and `V` commutes with every operator commuting with `R` and
`R†`. -/
theorem exists_units_conj_norm_le_of_norm_pow_le' {R : H →L[ℂ] H} {m : ℕ} {ρ : ℝ} (hm : 1 ≤ m)
    (hρ : 0 < ρ) (hR : ‖R ^ m‖ ≤ ρ ^ m) :
    ∃ V : (H →L[ℂ] H)ˣ, ‖(V : H →L[ℂ] H) * R * (↑V⁻¹ : H →L[ℂ] H)‖ ≤ ρ ∧
      ‖(↑V⁻¹ : H →L[ℂ] H)‖ ≤ 1 ∧
      ‖(V : H →L[ℂ] H)‖ ^ 2 ≤ ∑ k ∈ Finset.range m, (‖R‖ / ρ) ^ (2 * k) ∧
      ∀ X : H →L[ℂ] H, Commute X R → Commute X (ContinuousLinearMap.adjoint R) →
        Commute X (V : H →L[ℂ] H) := by
  set c : ℂ := ((ρ⁻¹ : ℝ) : ℂ) with hc
  have hcn : ‖c‖ = ρ⁻¹ := by
    rw [hc, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  have hR' : ‖(c • R) ^ m‖ ≤ 1 := by
    rw [smul_pow, norm_smul, norm_pow, hcn, inv_pow]
    calc (ρ ^ m)⁻¹ * ‖R ^ m‖ ≤ (ρ ^ m)⁻¹ * ρ ^ m := by gcongr
      _ = 1 := inv_mul_cancel₀ (by positivity)
  obtain ⟨V, h1, h2, h3, h4⟩ := exists_units_conj_norm_le_one_of_norm_pow_le_one hm hR'
  refine ⟨V, ?_, h2, ?_, fun X hX₁ hX₂ => h4 X (hX₁.smul_right c) ?_⟩
  · have : (V : H →L[ℂ] H) * R * (↑V⁻¹ : H →L[ℂ] H) =
        (ρ : ℂ) • ((V : H →L[ℂ] H) * (c • R) * (↑V⁻¹ : H →L[ℂ] H)) := by
      rw [mul_smul_comm, smul_mul_assoc, smul_smul, hc, ← Complex.ofReal_mul,
        mul_inv_cancel₀ hρ.ne', Complex.ofReal_one, one_smul]
    rw [this, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ]
    calc ρ * ‖(V : H →L[ℂ] H) * (c • R) * (↑V⁻¹ : H →L[ℂ] H)‖ ≤ ρ * 1 := by gcongr
      _ = ρ := mul_one ρ
  · convert h3 using 3 with k
    rw [norm_smul, hcn, div_eq_inv_mul]
  · rw [map_smulₛₗ, hc, Complex.conj_ofReal]
    exact hX₂.smul_right _

/-- **E5, Rota's theorem in one-power form.** If `1 ≤ m`, `0 < ρ` and `‖Rᵐ‖ ≤ ρᵐ`, then some
similarity `V` has `‖V R V⁻¹‖ ≤ ρ`, `‖V⁻¹‖ ≤ 1` and `‖V‖² ≤ ∑_{k<m} (‖R‖/ρ)^(2k)`. -/
theorem exists_units_conj_norm_le_of_norm_pow_le {R : H →L[ℂ] H} {m : ℕ} {ρ : ℝ} (hm : 1 ≤ m)
    (hρ : 0 < ρ) (hR : ‖R ^ m‖ ≤ ρ ^ m) :
    ∃ V : (H →L[ℂ] H)ˣ, ‖(V : H →L[ℂ] H) * R * (↑V⁻¹ : H →L[ℂ] H)‖ ≤ ρ ∧
      ‖(↑V⁻¹ : H →L[ℂ] H)‖ ≤ 1 ∧
      ‖(V : H →L[ℂ] H)‖ ^ 2 ≤ ∑ k ∈ Finset.range m, (‖R‖ / ρ) ^ (2 * k) := by
  obtain ⟨V, h1, h2, h3, -⟩ := exists_units_conj_norm_le_of_norm_pow_le' hm hρ hR
  exact ⟨V, h1, h2, h3⟩

end Rota

section Corollaries

/-- **E5'.** If `‖Rᵐ‖ ≤ ρᵐ` for some `m ≥ 1`, for every `ρ > 0`, then `0` is a norm limit of
operators similar to `R`. -/
theorem zero_mem_closure_similarityOrbit_of_forall_exists_norm_pow_le {R : H →L[ℂ] H}
    (h : ∀ ρ > 0, ∃ m ≥ 1, ‖R ^ m‖ ≤ ρ ^ m) : (0 : H →L[ℂ] H) ∈ closure (similarityOrbit R) := by
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨m, hm, hR⟩ := h (ε / 2) (half_pos hε)
  obtain ⟨V, hV, -⟩ := exists_units_conj_norm_le_of_norm_pow_le hm (half_pos hε) hR
  exact ⟨_, ⟨V, rfl⟩, by rw [dist_zero_left]; linarith⟩

/-- **E5'.** A quasinilpotent operator (`σ(R) = {0}`) has `0` in the norm closure of its
similarity orbit. -/
theorem zero_mem_closure_similarityOrbit_of_spectrum_eq_zero {R : H →L[ℂ] H}
    (hR : spectrum ℂ R = {0}) : (0 : H →L[ℂ] H) ∈ closure (similarityOrbit R) :=
  zero_mem_closure_similarityOrbit_of_forall_exists_norm_pow_le fun _ hρ =>
    exists_norm_pow_le_pow_of_spectrum_eq_zero hR hρ

/-- **E5', block version.** Let `P` be a star projection (an orthogonal projection) commuting
with `T`. If the block `P T P` satisfies `‖(P T P)ᵐ‖ ≤ ρᵐ` for some `m ≥ 1`, for every `ρ > 0`,
then the complementary block `(1 - P) T (1 - P)` is a norm limit of operators similar to `T`. -/
theorem one_sub_mul_mul_one_sub_mem_closure_similarityOrbit {P T : H →L[ℂ] H}
    (hP : IsStarProjection P) (hPT : Commute P T)
    (h : ∀ ρ > 0, ∃ m ≥ 1, ‖(P * T * P) ^ m‖ ≤ ρ ^ m) :
    (1 - P) * T * (1 - P) ∈ closure (similarityOrbit T) := by
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨m, hm, hR⟩ := h (ε / 2) (half_pos hε)
  obtain ⟨V, hV, -, -, hcomm⟩ := exists_units_conj_norm_le_of_norm_pow_le' hm (half_pos hε) hR
  have hPP : P * P = P := hP.isIdempotentElem.eq
  have hPP' : ∀ X, P * (P * X) = P * X := fun X => by rw [← mul_assoc, hPP]
  -- `P` commutes with `R = P T P` and with `R† = P T† P`, hence with `V`
  have hPS : ∀ S, Commute P (P * S * P) := fun S => by
    change P * (P * S * P) = P * S * P * P
    simp only [mul_assoc, hPP, hPP']
  have hadj : ContinuousLinearMap.adjoint (P * T * P) = P * ContinuousLinearMap.adjoint T * P := by
    rw [← ContinuousLinearMap.star_eq_adjoint, star_mul, star_mul, hP.isSelfAdjoint.star_eq,
      ContinuousLinearMap.star_eq_adjoint, mul_assoc]
  have hPV : Commute P (V : H →L[ℂ] H) := hcomm P (hPS T) (hadj ▸ hPS _)
  have hPV' : Commute P (↑V⁻¹ : H →L[ℂ] H) := hPV.units_inv_right
  have h1 : P * (1 - P) = 0 := by rw [mul_sub, mul_one, hPP, sub_self]
  have h2 : (1 - P) * P = 0 := by rw [sub_mul, one_mul, hPP, sub_self]
  have h3 : (1 - P) * (1 - P) = 1 - P := by rw [sub_mul, one_mul, h1, sub_zero]
  -- the similarity `W = P V + (1 - P)`, with inverse `P V⁻¹ + (1 - P)`
  have hWW' : ∀ A B : H →L[ℂ] H, Commute P A → A * B = 1 →
      (P * A + (1 - P)) * (P * B + (1 - P)) = 1 := by
    intro A B hA hAB
    calc (P * A + (1 - P)) * (P * B + (1 - P))
        = A * (P * P) * B + A * (P * (1 - P)) + (1 - P) * P * B + (1 - P) * (1 - P) := by
          rw [show P * A = A * P from hA.eq]
          noncomm_ring
      _ = P * (A * B) + (1 - P) := by
          rw [hPP, h1, h2, h3, mul_zero, zero_mul, add_zero, add_zero, ← hA.eq, mul_assoc]
      _ = 1 := by rw [hAB, mul_one, add_sub_cancel]
  let W : (H →L[ℂ] H)ˣ :=
    { val := P * V + (1 - P)
      inv := P * ↑V⁻¹ + (1 - P)
      val_inv := hWW' _ _ hPV (Units.mul_inv V)
      inv_val := hWW' _ _ hPV' (Units.inv_mul V) }
  refine ⟨(W : H →L[ℂ] H) * T * (↑W⁻¹ : H →L[ℂ] H), ⟨W, rfl⟩, ?_⟩
  have hPT1 : P * T * (1 - P) = 0 := by rw [hPT.eq, mul_assoc, h1, mul_zero]
  have h1PT : (1 - P) * T * P = 0 := by rw [mul_assoc, ← hPT.eq, ← mul_assoc, h2, zero_mul]
  have hconj : (W : H →L[ℂ] H) * T * (↑W⁻¹ : H →L[ℂ] H) =
      (V : H →L[ℂ] H) * (P * T * P) * (↑V⁻¹ : H →L[ℂ] H) + (1 - P) * T * (1 - P) := by
    change (P * V + (1 - P)) * T * (P * ↑V⁻¹ + (1 - P)) = _
    calc (P * V + (1 - P)) * T * (P * ↑V⁻¹ + (1 - P))
        = V * (P * T * P) * ↑V⁻¹ + V * (P * T * (1 - P)) + (1 - P) * T * P * ↑V⁻¹ +
            (1 - P) * T * (1 - P) := by
          rw [show P * (V : H →L[ℂ] H) = V * P from hPV.eq]
          noncomm_ring
      _ = V * (P * T * P) * ↑V⁻¹ + (1 - P) * T * (1 - P) := by
          rw [hPT1, h1PT, mul_zero, zero_mul, add_zero, add_zero]
  rw [hconj, dist_eq_norm, sub_add_cancel_right, norm_neg]
  linarith

/-- **E5', block version, spectral form.** If the star projection `P` commutes with `T` and the
block `P T P` is quasinilpotent (`σ(P T P) = {0}`), then `(1 - P) T (1 - P)` is a norm limit of
operators similar to `T`. -/
theorem one_sub_mul_mul_one_sub_mem_closure_similarityOrbit_of_spectrum_eq_zero
    {P T : H →L[ℂ] H} (hP : IsStarProjection P) (hPT : Commute P T)
    (h : spectrum ℂ (P * T * P) = {0}) :
    (1 - P) * T * (1 - P) ∈ closure (similarityOrbit T) :=
  one_sub_mul_mul_one_sub_mem_closure_similarityOrbit hP hPT fun _ hρ =>
    exists_norm_pow_le_pow_of_spectrum_eq_zero h hρ

/-- **E2 + E5'.** Let `K` be a closed subspace invariant under `T`, with orthogonal projection
`P`. If the compression `P T P` satisfies `‖(P T P)ᵐ‖ ≤ ρᵐ` for some `m ≥ 1`, for every `ρ > 0`,
then the compression `(1 - P) T (1 - P)` of `T` to `Kᗮ` is a norm limit of operators similar to
`T`. -/
theorem one_sub_starProjection_mul_mul_mem_closure_similarityOrbit_of_invariant
    (K : Submodule ℂ H) [K.HasOrthogonalProjection] {T : H →L[ℂ] H} (hT : ∀ x ∈ K, T x ∈ K)
    (h : ∀ ρ > 0, ∃ m ≥ 1, ‖(K.starProjection * T * K.starProjection) ^ m‖ ≤ ρ ^ m) :
    (1 - K.starProjection) * T * (1 - K.starProjection) ∈ closure (similarityOrbit T) := by
  set P := K.starProjection with hPdef
  have hP : IsStarProjection P := isStarProjection_starProjection
  have hPP : P * P = P := hP.isIdempotentElem.eq
  have h1 : P * (1 - P) = 0 := by rw [mul_sub, mul_one, hPP, sub_self]
  have h2 : (1 - P) * P = 0 := by rw [sub_mul, one_mul, hPP, sub_self]
  have h3 : (1 - P) * (1 - P) = 1 - P := by rw [sub_mul, one_mul, h1, sub_zero]
  set B := P * T * P + (1 - P) * T * (1 - P) with hB
  have hBT : B ∈ closure (similarityOrbit T) :=
    starProjection_mul_mul_add_mem_closure_similarityOrbit K hT
  have hPB : P * B * P = P * T * P := by
    rw [hB, mul_add, add_mul]
    simp only [mul_assoc, ← mul_assoc P P, hPP, ← mul_assoc P (1 - P), h1, zero_mul, add_zero]
  have h1B : (1 - P) * B * (1 - P) = (1 - P) * T * (1 - P) := by
    rw [hB, mul_add, add_mul]
    simp only [mul_assoc, ← mul_assoc (1 - P) P, h2, zero_mul, ← mul_assoc (1 - P) (1 - P), h3,
      zero_add]
  have hcomm : Commute P B := by
    change P * B = B * P
    rw [hB, mul_add, add_mul]
    simp only [← mul_assoc, hPP, h1, zero_mul]
    simp only [mul_assoc, hPP, h2, mul_zero]
  have hB' := one_sub_mul_mul_one_sub_mem_closure_similarityOrbit hP hcomm (by
    intro ρ hρ
    obtain ⟨m, hm, hle⟩ := h ρ hρ
    exact ⟨m, hm, by rwa [hPB]⟩)
  rw [h1B] at hB'
  exact closure_similarityOrbit_subset hBT hB'

/-- **E2 + E5', spectral form.** If the closed subspace `K` is invariant under `T` and the
compression `P T P` of `T` to `K` is quasinilpotent (`σ(P T P) = {0}`), then the compression
`(1 - P) T (1 - P)` of `T` to `Kᗮ` is a norm limit of operators similar to `T`. -/
theorem one_sub_starProjection_mul_mul_mem_closure_similarityOrbit_of_spectrum_eq_zero
    (K : Submodule ℂ H) [K.HasOrthogonalProjection] {T : H →L[ℂ] H} (hT : ∀ x ∈ K, T x ∈ K)
    (h : spectrum ℂ (K.starProjection * T * K.starProjection) = {0}) :
    (1 - K.starProjection) * T * (1 - K.starProjection) ∈ closure (similarityOrbit T) :=
  one_sub_starProjection_mul_mul_mem_closure_similarityOrbit_of_invariant K hT fun _ hρ =>
    exists_norm_pow_le_pow_of_spectrum_eq_zero h hρ

end Corollaries

end TransitiveOperators
