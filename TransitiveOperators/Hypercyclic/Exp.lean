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
(`spectrum_exp_smul_eq_one`). Proof plan: put `b = c Q`; then `σ(b) = {0}` (the algebra is
nontrivial since `σ(Q) ≠ ∅`), and `exp b - 1 = b g(b)` with `g(b) = ∑_n b^n / (n+1)!` commuting
with `b` (the factorization in the proof of `exp_mem_spectrum_exp`), so
`‖(exp b - 1)^n‖^{1/n} ≤ ‖b^n‖^{1/n} ‖g(b)‖ → 0` by Gelfand's formula
(`spectrum.pow_nnnorm_pow_one_div_tendsto_nhds_spectralRadius`). Hence `exp b - 1` has spectral
radius `0`, its spectrum is `{0}` (nonempty, `spectrum.nonempty`), and
`σ(exp b) = 1 + σ(exp b - 1) = {1}` (`spectrum.singleton_add_eq`).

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

/-- The tail is monotone on `[0, ∞)`: it is `∑_{k > n} x^k / k!`. -/
theorem expTail_mono {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (n : ℕ) :
    expTail x n ≤ expTail y n := by
  sorry

/-- The tail tends to `0` with the degree. -/
theorem tendsto_expTail (x : ℝ) : Tendsto (expTail x) atTop (𝓝 0) := by
  sorry

theorem exists_expTail_le (x : ℝ) {ξ : ℝ} (hξ : 0 < ξ) : ∃ n, expTail x n ≤ ξ := by
  obtain ⟨n, hn⟩ := ((tendsto_expTail x).eventually (ge_mem_nhds hξ)).exists
  exact ⟨n, hn⟩

/-- **Taylor truncation of the exponential**, with the dimension-free tail bound. -/
theorem norm_exp_smul_sub_aeval_expPoly_le {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]
    [CompleteSpace A] (c : ℂ) (a : A) (n : ℕ) :
    ‖NormedSpace.exp (c • a) - aeval a (expPoly c n)‖ ≤ expTail (‖c‖ * ‖a‖) n := by
  sorry

/-- `exp (c a) ^ μ = exp ((μ c) a)`. -/
theorem exp_smul_pow {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A] (c : ℂ)
    (a : A) (μ : ℕ) : NormedSpace.exp (c • a) ^ μ = NormedSpace.exp (((μ : ℂ) * c) • a) := by
  let +nondep : NormedAlgebra ℚ A := NormedAlgebra.restrictScalars ℚ ℂ A
  rw [← NormedSpace.exp_nsmul, mul_smul, Nat.cast_smul_eq_nsmul]

/-- **`σ(exp (c Q)) = {1}` for quasinilpotent `Q`** (see the module docstring). -/
theorem spectrum_exp_smul_eq_one {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]
    [CompleteSpace A] {q : A} (hq : spectrum ℂ q = {0}) (c : ℂ) :
    spectrum ℂ (NormedSpace.exp (c • q)) = {1} := by
  sorry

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
