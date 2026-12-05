module

public import TransitiveOperators.SeqSpace.Basic

/-!
# The three weight certificates

The weights of the three sequence spaces (indices: step `m` builds level `m + 1`, so the
manuscript's level-`j` weights are those of step `m = j - 1`):

* `ℓ^p`, `1 < p < ∞` (§4, l. 418–425): `α_m = 1/(m+2)`, `ω_m = 1` (`lpAlpha`, `lpOmega`); then
  `ν = (N+1)/(m+1)` (l. 507–510), `κ = 1/2` (l. 524–525), `λ_m ≤ 2/(N+2)`;
* `ℓ^1` (§5, l. 979–990): `1 - α_m = √((m+1)/(m+2))`, `ω_m = 1/√(m+2)` (`l1Alpha`,
  `l1Omega`); then `ν = √((N+1)/(m+1))`, `κ = 1 - 1/√2` (l. 1021–1031), and
  `α_m / ω_m = 1/(√(m+2) + √(m+1)) ≤ 1/√(m+2)` (l. 1004–1007);
* `c₀` (§5, l. 937–962): `p = ∞`, the same `α`, `ω` as for `ℓ^p` (the factors `α^{1/p}` are `1`,
  so `α` only defines the averaging weights `λ = μ/κ`, convex with maximum `≤ 2/(N+2)`).

Each certificate field is a separate lemma (`detect_*`, `target_*`, `read_*`); they are
independent elementary real analysis.

* `detect_lp` (l. 474–494): `(m+2) a_{m+1}^p ≥ (m+1) a_m^p` gives `a_m ≥ c (m+1)^{-1/p}`, while
  `a_m - a_{m+1} ≤ δ_m/(m+2)` and Hölder give `a_k ≤ ∑_{m ≥ k} δ_m/(m+2) = o(k^{-1/p})` along a
  subsequence with `a → 0` (here `1 < p` is used: `∑ (m+2)^{-q} < ∞`).
* `detect_l1` (l. 995–1015): `√(m+2) a_{m+1} ≥ √(m+1) a_m` and
  `∑_{m ≥ k} α_m δ_m ≤ (k+2)^{-1/2} ∑_{m ≥ k} ω_m δ_m = o(k^{-1/2})`.
* `detect_c0` (l. 944–947): `a` is nondecreasing.
-/

@[expose] public section

noncomputable section

open Filter Topology
open scoped ENNReal NNReal

namespace TransitiveOperators

/-- `α_m = 1/(m+2)` (the `ℓ^p` and `c₀` constructions). -/
def lpAlpha (m : ℕ) : ℝ := 1 / ((m : ℝ) + 2)

/-- `ω_m = 1` (the `ℓ^p` and `c₀` constructions). -/
def lpOmega (_ : ℕ) : ℝ := 1

/-- `α_m = 1 - √((m+1)/(m+2))` (the `ℓ^1` construction). -/
def l1Alpha (m : ℕ) : ℝ := 1 - Real.sqrt (((m : ℝ) + 1) / ((m : ℝ) + 2))

/-- `ω_m = 1/√(m+2)` (the `ℓ^1` construction). -/
def l1Omega (m : ℕ) : ℝ := 1 / Real.sqrt ((m : ℝ) + 2)

/-! ### The weights of `ℓ^p` and `c₀` -/

theorem lpAlpha_pos (m : ℕ) : 0 < lpAlpha m := by
  unfold lpAlpha; positivity

theorem lpAlpha_lt_one (m : ℕ) : lpAlpha m < 1 := by
  unfold lpAlpha
  rw [div_lt_one (by positivity)]
  linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]

theorem nuW_lpAlpha {N m : ℕ} (h : N ≤ m) : nuW lpAlpha N m = ((N : ℝ) + 1) / ((m : ℝ) + 1) := by
  sorry

theorem kapW_lpAlpha (N : ℕ) : kapW lpAlpha N = 1 / 2 := by
  sorry

theorem lamW_lpAlpha_le {N m : ℕ} (h : N ≤ m) : lamW lpAlpha N m ≤ 2 / ((N : ℝ) + 2) := by
  sorry

/-- Detection for `ℓ^p`, `1 < p < ∞` (l. 474–494). -/
theorem detect_lp {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p) (hp : p ≠ ⊤) (a δ : ℕ → ℝ)
    (ha : ∀ m, 0 ≤ a m) (hδ : ∀ m, 0 ≤ δ m)
    (h1 : ∀ m, pw p (1 - lpAlpha m) * a m ≤ a (m + 1))
    (h2 : ∀ m, a m - lpAlpha m * δ m ≤ a (m + 1)) (h3 : Memℓp (fun m => lpOmega m * δ m) p)
    (hj : ∃ j, 0 < a j) : ∃ c > 0, ∀ᶠ m in atTop, c ≤ a m := by
  sorry

/-- The averaged target error for `ℓ^p`, `1 < p < ∞` (l. 536–540):
`‖λ‖_p ≤ (2/(N+2))^{1-1/p}`. -/
theorem target_lp {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p) (hp : p ≠ ⊤) :
    Tendsto (fun N => secNorm p (fun m => lamW lpAlpha N m * lpOmega m) N (N + 1)) atTop
      (𝓝 0) := by
  sorry

/-- The cutoff loss for `ℓ^p` and `c₀`: `ν_m ≥ 1/2` on the group, so the sum is at most
`2 sup_{m ≥ N} δ_m`, and `δ → 0`. -/
theorem read_lp (p : ℝ≥0∞) [Fact (1 ≤ p)] (δ : ℕ → ℝ) (hδ : ∀ m, 0 ≤ δ m)
    (h0 : Tendsto (fun m => lpOmega m * δ m) atTop (𝓝 0)) :
    Tendsto (fun N => ∑ m ∈ Finset.Icc N (2 * N),
      lamW lpAlpha N m * pw p (nuW lpAlpha N m)⁻¹ * δ m) atTop (𝓝 0) := by
  sorry

theorem seqWeights_lp (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp1 : 1 < p) (hp : p ≠ ⊤) :
    SeqWeights p lpAlpha lpOmega where
  α_pos := lpAlpha_pos
  α_lt_one := lpAlpha_lt_one
  ω_pos _ := one_pos
  detect a δ ha hδ h1 h2 h3 _ hj := detect_lp hp1 hp a δ ha hδ h1 h2 h3 hj
  kap_lower := ⟨1 / 2, by norm_num, fun N => (kapW_lpAlpha N).ge⟩
  target := target_lp hp1 hp
  read δ hδ _ h0 := read_lp p δ hδ h0

/-- Detection for `c₀` (l. 944–947): for `p = ∞` the first hypothesis says that `a` is
nondecreasing. -/
theorem detect_c0 (a δ : ℕ → ℝ) (h1 : ∀ m, pw ⊤ (1 - lpAlpha m) * a m ≤ a (m + 1))
    (hj : ∃ j, 0 < a j) : ∃ c > 0, ∀ᶠ m in atTop, c ≤ a m := by
  sorry

/-- The averaged target error for `c₀` (l. 958): `max λ ≤ 2/(N+2)`. -/
theorem target_c0 :
    Tendsto (fun N => secNorm ⊤ (fun m => lamW lpAlpha N m * lpOmega m) N (N + 1)) atTop
      (𝓝 0) := by
  sorry

theorem seqWeights_c0 : SeqWeights ⊤ lpAlpha lpOmega where
  α_pos := lpAlpha_pos
  α_lt_one := lpAlpha_lt_one
  ω_pos _ := one_pos
  detect a δ _ _ h1 _ _ _ hj := detect_c0 a δ h1 hj
  kap_lower := ⟨1 / 2, by norm_num, fun N => (kapW_lpAlpha N).ge⟩
  target := target_c0
  read δ hδ _ h0 := read_lp ⊤ δ hδ h0

/-! ### The weights of `ℓ^1` -/

theorem l1Alpha_pos (m : ℕ) : 0 < l1Alpha m := by
  sorry

theorem l1Alpha_lt_one (m : ℕ) : l1Alpha m < 1 := by
  sorry

theorem l1Omega_pos (m : ℕ) : 0 < l1Omega m := by
  unfold l1Omega; positivity

theorem nuW_l1Alpha {N m : ℕ} (h : N ≤ m) :
    nuW l1Alpha N m = Real.sqrt (((N : ℝ) + 1) / ((m : ℝ) + 1)) := by
  sorry

theorem kapW_l1Alpha (N : ℕ) : kapW l1Alpha N = 1 - 1 / Real.sqrt 2 := by
  sorry

/-- `α_m / ω_m = 1/(√(m+2) + √(m+1))` (l. 1004–1007). -/
theorem l1Alpha_le_mul_l1Omega (m : ℕ) :
    l1Alpha m ≤ 1 / Real.sqrt ((m : ℝ) + 2) * l1Omega m := by
  sorry

/-- Detection for `ℓ^1` (l. 995–1015). -/
theorem detect_l1 (a δ : ℕ → ℝ) (ha : ∀ m, 0 ≤ a m) (hδ : ∀ m, 0 ≤ δ m)
    (h1 : ∀ m, pw 1 (1 - l1Alpha m) * a m ≤ a (m + 1))
    (h2 : ∀ m, a m - l1Alpha m * δ m ≤ a (m + 1)) (h3 : Memℓp (fun m => l1Omega m * δ m) 1)
    (hj : ∃ j, 0 < a j) : ∃ c > 0, ∀ᶠ m in atTop, c ≤ a m := by
  sorry

/-- The averaged target error for `ℓ^1`: `∑ λ_m ω_m ≤ max_{m ≥ N} ω_m ≤ 1/√(N+2)`. -/
theorem target_l1 :
    Tendsto (fun N => secNorm 1 (fun m => lamW l1Alpha N m * l1Omega m) N (N + 1)) atTop
      (𝓝 0) := by
  sorry

/-- The cutoff loss for `ℓ^1` (l. 1033–1046): `λ_m ν_m^{-1} = α_m / κ ≤ ω_m / κ`, so the sum is
at most `κ^{-1} ∑_{m ≥ N} ω_m δ_m → 0`. -/
theorem read_l1 (δ : ℕ → ℝ) (hδ : ∀ m, 0 ≤ δ m) (h3 : Memℓp (fun m => l1Omega m * δ m) 1) :
    Tendsto (fun N => ∑ m ∈ Finset.Icc N (2 * N),
      lamW l1Alpha N m * pw 1 (nuW l1Alpha N m)⁻¹ * δ m) atTop (𝓝 0) := by
  sorry

theorem seqWeights_l1 : SeqWeights 1 l1Alpha l1Omega where
  α_pos := l1Alpha_pos
  α_lt_one := l1Alpha_lt_one
  ω_pos := l1Omega_pos
  detect a δ ha hδ h1 h2 h3 _ hj := detect_l1 a δ ha hδ h1 h2 h3 hj
  kap_lower := ⟨1 - 1 / Real.sqrt 2, by
    have h2 : 1 < Real.sqrt 2 := by
      rw [show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]
      exact Real.sqrt_lt_sqrt zero_le_one one_lt_two
    have : 1 / Real.sqrt 2 < 1 := by rw [div_lt_one (by positivity)]; exact h2
    linarith, fun N => (kapW_l1Alpha N).ge⟩
  target := target_l1
  read δ hδ h3 _ := read_l1 δ hδ h3

end TransitiveOperators
