module

public import TransitiveOperators.Basic.PolyLip

/-!
# Taylor truncations of the exponential; the spectrum of `exp (c Q)` for quasinilpotent `Q`

Section 10 of the manuscript works with `U = exp (i Q)` and its powers `U ^ μ = exp (i μ Q)`. The
tower framework transports only *polynomial* identities between the levels and the limit
(`ExtendsOp.aeval`), so the exponential is replaced by its Taylor truncations
`expPoly c n = ∑_{k ≤ n} c^k X^k / k!`, with the explicit, dimension-free tail bound

  `‖exp (c • a) - expPoly c n (a)‖ ≤ expTail (‖c‖ ‖a‖) n`
  (`norm_exp_smul_sub_aeval_expPoly_le`),

where `expTail x n = e^x - ∑_{k ≤ n} x^k / k!` is the tail of the real exponential series. Since
`‖a^k‖ ≤ ‖a‖^k` is only used for `k ≥ 1`, no `‖1‖ = 1` is needed.

Mathlib's spectral mapping theorem for `exp` is only the inclusion `exp '' σ(a) ⊆ σ(exp a)`
(`exp_mem_spectrum_exp`). For the target we need `σ(exp (c Q)) = {1}` when `σ(Q) = {0}`
(`spectrum_exp_smul_eq_one`). Proof: put `b = c Q`; the algebra is nontrivial since `σ(Q) ≠ ∅`,
and `exp b - 1 = b g(b)` with `g(b) = ∑_n b^n / (n+1)!` commuting with `b`
(`exists_exp_eq_one_add_mul`, the factorization in the proof of `exp_mem_spectrum_exp`). By
Gelfand's formula (`spectrum.spectralRadius_eq_gelfandRadius`) `Q`, hence `b`, has Gelfand radius
`lim ‖b^n‖^{1/n} = 0`, and so has `b g(b)`, since
`‖(b g(b))^n‖^{1/n} ≤ ‖b^n‖^{1/n} ‖g(b)^n‖^{1/n}` (`Commute.gelfandRadius_mul_le`). Hence
`exp b - 1` has spectral radius `0`, its spectrum is `{0}` (nonempty, `spectrum.nonempty`;
`spectrum_eq_zero_of_gelfandRadius_eq_zero`), and `σ(exp b) = 1 + σ(exp b - 1) = {1}`
(`spectrum.singleton_add_eq`).

The constants of the power stages also live here: `Cpow` bounds the power blocks of the finite
power lemma, and `powBound C P` bounds `‖exp (i μ t) - 1‖` at a power stage with schedule
polynomial `P` and `‖t‖ ≤ C`.
-/

@[expose] public section

noncomputable section

open Filter Topology Polynomial

namespace TransitiveOperators

/-- The Taylor polynomial `∑_{k ≤ n} c^k X^k / k!` of `z ↦ exp (c z)`. -/
def expPoly (c : ℂ) (n : ℕ) : ℂ[X] :=
  ∑ k ∈ Finset.range (n + 1), C (c ^ k / (k.factorial : ℂ)) * X ^ k

/-- The tail `e^x - ∑_{k ≤ n} x^k / k!` of the real exponential series. -/
def expTail (x : ℝ) (n : ℕ) : ℝ :=
  Real.exp x - ∑ k ∈ Finset.range (n + 1), x ^ k / (k.factorial : ℝ)

theorem expPoly_coeff_zero (c : ℂ) (n : ℕ) : (expPoly c n).coeff 0 = 1 := by
  simp [expPoly, coeff_X_pow]

/-- `expPoly c n - 1` has no constant term, so it may be transported through the tower with
zero middles. -/
theorem expPoly_sub_one_coeff_zero (c : ℂ) (n : ℕ) : (expPoly c n - 1).coeff 0 = 0 := by
  simp [expPoly_coeff_zero]

theorem expTail_nonneg {x : ℝ} (hx : 0 ≤ x) (n : ℕ) : 0 ≤ expTail x n :=
  sub_nonneg.2 (Real.sum_le_exp_of_nonneg hx (n + 1))

/-- The exponential series of `Real.exp`. -/
theorem hasSum_pow_div_factorial (x : ℝ) :
    HasSum (fun k : ℕ => x ^ k / (k.factorial : ℝ)) (Real.exp x) := by
  rw [Real.exp_eq_exp_ℝ]
  exact NormedSpace.expSeries_div_hasSum_exp x

/-- `expTail x n` is the sum of the tail series `∑_{k > n} x^k / k!`. -/
theorem hasSum_expTail (x : ℝ) (n : ℕ) :
    HasSum (fun i : ℕ => x ^ (i + (n + 1)) / ((i + (n + 1)).factorial : ℝ)) (expTail x n) :=
  (hasSum_nat_add_iff' (n + 1)).2 (hasSum_pow_div_factorial x)

/-- The tail is monotone on `[0, ∞)`: it is `∑_{k > n} x^k / k!`. -/
theorem expTail_mono {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (n : ℕ) :
    expTail x n ≤ expTail y n :=
  hasSum_le (fun i => by gcongr) (hasSum_expTail x n) (hasSum_expTail y n)

/-- The tail tends to `0` with the degree. -/
theorem tendsto_expTail (x : ℝ) : Tendsto (expTail x) atTop (𝓝 0) := by
  have h := (tendsto_const_nhds (x := Real.exp x)).sub
    ((hasSum_pow_div_factorial x).tendsto_sum_nat.comp (tendsto_add_atTop_nat 1))
  rwa [sub_self] at h

theorem exists_expTail_le (x : ℝ) {ξ : ℝ} (hξ : 0 < ξ) : ∃ n, expTail x n ≤ ξ := by
  obtain ⟨n, hn⟩ := ((tendsto_expTail x).eventually (ge_mem_nhds hξ)).exists
  exact ⟨n, hn⟩

/-- **Taylor truncation of the exponential**, with the dimension-free tail bound. -/
theorem norm_exp_smul_sub_aeval_expPoly_le {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]
    [CompleteSpace A] (c : ℂ) (a : A) (n : ℕ) :
    ‖NormedSpace.exp (c • a) - aeval a (expPoly c n)‖ ≤ expTail (‖c‖ * ‖a‖) n := by
  have hF : HasSum (fun k : ℕ => ((k.factorial : ℂ)⁻¹) • (c • a) ^ k)
      (NormedSpace.exp (c • a)) :=
    NormedSpace.exp_series_hasSum_exp' (c • a)
  have hpoly : aeval a (expPoly c n) =
      ∑ k ∈ Finset.range (n + 1), ((k.factorial : ℂ)⁻¹) • (c • a) ^ k := by
    rw [expPoly, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_mul, aeval_C, aeval_X_pow, ← Algebra.smul_def, _root_.smul_pow, smul_smul,
      div_eq_inv_mul]
  rw [hpoly]
  refine ((hasSum_nat_add_iff' (n + 1)).2 hF).norm_le_of_bounded (hasSum_expTail _ n)
    fun i => ?_
  have hk : 0 < i + (n + 1) := by omega
  calc ‖((i + (n + 1)).factorial : ℂ)⁻¹ • (c • a) ^ (i + (n + 1))‖
      = ((i + (n + 1)).factorial : ℝ)⁻¹ * ‖(c • a) ^ (i + (n + 1))‖ := by
        rw [norm_smul, norm_inv, Complex.norm_natCast]
    _ ≤ ((i + (n + 1)).factorial : ℝ)⁻¹ * ‖c • a‖ ^ (i + (n + 1)) := by
        gcongr
        exact norm_pow_le' _ hk
    _ = (‖c‖ * ‖a‖) ^ (i + (n + 1)) / ((i + (n + 1)).factorial : ℝ) := by
        rw [norm_smul, div_eq_inv_mul]

/-- `exp (c a) ^ μ = exp ((μ c) a)`. -/
theorem exp_smul_pow {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A] (c : ℂ)
    (a : A) (μ : ℕ) : NormedSpace.exp (c • a) ^ μ = NormedSpace.exp (((μ : ℂ) * c) • a) := by
  let +nondep : NormedAlgebra ℚ A := NormedAlgebra.restrictScalars ℚ ℂ A
  rw [← NormedSpace.exp_nsmul, mul_smul, Nat.cast_smul_eq_nsmul]

/-- `exp b = 1 + b g` with `g = ∑_n b^n / (n+1)!` commuting with `b`; this is the factorization
in the proof of `exp_mem_spectrum_exp`. -/
theorem exists_exp_eq_one_add_mul {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]
    [CompleteSpace A] (b : A) : ∃ g : A, Commute b g ∧ NormedSpace.exp b = 1 + b * g := by
  let g := ∑' n : ℕ, ((n + 1).factorial⁻¹ : ℂ) • b ^ n
  have hg : Summable fun n : ℕ => ((n + 1).factorial⁻¹ : ℂ) • b ^ n := by
    refine .of_norm_bounded_eventually (Real.summable_pow_div_factorial ‖b‖) ?_
    filter_upwards [Filter.eventually_cofinite_ne 0] with n hn
    rw [norm_smul, mul_comm, norm_inv, Complex.norm_natCast, ← div_eq_mul_inv]
    gcongr
    · exact norm_pow_le' _ (pos_iff_ne_zero.mpr hn)
    · exact n.le_succ
  have h₀ : (∑' n : ℕ, ((n + 1).factorial⁻¹ : ℂ) • b ^ (n + 1)) = b * g := by
    simpa only [mul_smul_comm, pow_succ'] using hg.tsum_mul_left b
  have h₁ : (∑' n : ℕ, ((n + 1).factorial⁻¹ : ℂ) • b ^ (n + 1)) = g * b := by
    simpa only [pow_succ, Algebra.smul_mul_assoc] using hg.tsum_mul_right b
  refine ⟨g, h₀.symm.trans h₁, ?_⟩
  rw [NormedSpace.exp_eq_tsum ℂ]
  convert (NormedSpace.expSeries_summable' (𝕂 := ℂ) b).tsum_eq_zero_add
  · simp only [Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, one_smul]
  · exact h₀.symm

/-- In a nontrivial complex Banach algebra, an element of Gelfand radius `0` has spectrum
`{0}`. -/
theorem spectrum_eq_zero_of_gelfandRadius_eq_zero {A : Type*} [NormedRing A]
    [NormedAlgebra ℂ A] [CompleteSpace A] [Nontrivial A] {a : A} (ha : gelfandRadius a = 0) :
    spectrum ℂ a = {0} := by
  have hr : spectralRadius ℂ a = 0 := by
    rw [spectrum.spectralRadius_eq_gelfandRadius, ha, ENNReal.ofReal_zero]
  refine Set.eq_singleton_iff_nonempty_unique_mem.2 ⟨spectrum.nonempty a, fun z hz => ?_⟩
  by_contra hz0
  exact hz (spectrum.mem_resolventSet_of_spectralRadius_lt (by rw [hr]; exact eNorm_pos.2 hz0))

/-- **`σ(exp (c Q)) = {1}` for quasinilpotent `Q`** (see the module docstring). -/
theorem spectrum_exp_smul_eq_one {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]
    [CompleteSpace A] {q : A} (hq : spectrum ℂ q = {0}) (c : ℂ) :
    spectrum ℂ (NormedSpace.exp (c • q)) = {1} := by
  rcases subsingleton_or_nontrivial A with hA | hA
  · rw [spectrum.of_subsingleton] at hq
    exact absurd hq.symm (Set.singleton_nonempty 0).ne_empty
  obtain ⟨g, hcomm, hexp⟩ := exists_exp_eq_one_add_mul (c • q)
  -- `σ(q) = {0}` gives Gelfand radius `0` (Gelfand's formula)
  have hq0 : gelfandRadius q = 0 := by
    have h := spectrum.spectralRadius_eq_gelfandRadius q
    rw [spectralRadius_eq_of_unital, hq] at h
    simp only [Set.mem_singleton_iff, iSup_iSup_eq_left, eNorm_zero] at h
    exact le_antisymm (ENNReal.ofReal_eq_zero.mp h.symm) (gelfandRadius_nonneg q)
  -- hence `exp (c q) - 1 = (c q) g` has Gelfand radius `0`
  have hr : gelfandRadius (c • q * g) = 0 := by
    refine le_antisymm ?_ (gelfandRadius_nonneg _)
    calc gelfandRadius (c • q * g) ≤ gelfandRadius (c • q) * gelfandRadius g :=
          hcomm.gelfandRadius_mul_le
      _ = 0 := by rw [gelfandRadius_smul, hq0, mul_zero, zero_mul]
  have h1 := spectrum.singleton_add_eq (c • q * g) (1 : ℂ)
  rw [map_one, spectrum_eq_zero_of_gelfandRadius_eq_zero hr, Set.singleton_add_singleton,
    add_zero] at h1
  rw [hexp, ← h1]

/-- The bound of the power blocks `Z` of the finite power lemma (`exists_powerBlock`). The
block model of a segment nilpotent has blocks `λ I + E` with `|e^{i μ λ}| ≤ e` and
`‖E‖ ≤ 1/(4μ)`, so `‖e^{i μ (λ I + E)}‖ ≤ e^{5/4} < 4`; the draft's route through Cauchy's estimate
gives `2 e^2 + 1 < 16`. Any constant above both works; nothing depends on its value except
`powBound`. -/
def Cpow : ℝ := 16

theorem Cpow_pos : 0 < Cpow := by norm_num [Cpow]

/-- The bound for `‖exp (i μ t) - 1‖` at a power stage with schedule polynomial `P` and
`‖t‖ ≤ C`: `exp (i μ t) - 1 ≈ P(t) ⊕ (Z - 1)` with `‖Z‖ ≤ Cpow`, and `1` absorbs the errors.
The draft's bound is `1 + max {‖P_k(t_k)‖, C_p + 1} + 2^{-k}` (manuscript, §10, "To specify the
schedule"); here `‖P(t)‖ ≤ ∑_k |P_k| C^k`. -/
def powBound (C : ℝ) (P : ℂ[X]) : ℝ :=
  max (∑ k ∈ P.support, ‖P.coeff k‖ * C ^ k) (Cpow + 1) + 1

theorem one_le_powBound (C : ℝ) (P : ℂ[X]) : 1 ≤ powBound C P := by
  have h : Cpow + 1 ≤ max (∑ k ∈ P.support, ‖P.coeff k‖ * C ^ k) (Cpow + 1) := le_max_right _ _
  have := Cpow_pos
  rw [powBound]
  linarith

end TransitiveOperators
