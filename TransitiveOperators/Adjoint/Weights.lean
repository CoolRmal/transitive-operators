module

public import TransitiveOperators.SeqSpace.Weights

/-!
# The weights of the self-dual construction (§9)

Manuscript l. 1922–1945. The construction of §9 is the `c₀` construction of §5 (`p = ∞`,
`α_m = 1/(m+2)`, so `λ = μ/κ` are convex weights with maximum `≤ 2/(N+2)`) with the weights
`ω_m = √(m+1)` on the difference coordinates (`sqrtOmega`; the manuscript's `√m` at its step `m`,
which builds our level `m`). Only two properties of `ω` are used beyond `ω > 0`:

* `ω → ∞` (`tendsto_sqrtOmega`): a vector `x` of the bidual `ℓ^∞` has differences
  `‖d_m‖_Y ≤ ‖x‖ / ω_m → 0` (l. 1931–1936), which makes the cutoffs saturate along bounded
  threads (`SeqRecord.eq_zero_of_thread`);
* `ω_m = o(m)` on the groups (`target_sqrtOmega`): the averaged target error
  `max_{N ≤ m ≤ 2N} λ_m ω_m ≤ 2 √2 / √(N+2) → 0` (l. 1941–1945).

The certificate `seqWeights_sqrtOmega : SeqWeights ⊤ lpAlpha sqrtOmega` makes the existing limit
argument (`SeqRecord.isTransitive`, norm cyclicity on `c₀`) apply to the weighted construction;
detection and the cutoff loss for vectors of `c₀` are those of `c₀` (`detect_c0`, `read_lp`), as
`ω ≥ 1`.
-/

@[expose] public section

noncomputable section

open Filter Topology
open scoped ENNReal NNReal

namespace TransitiveOperators

/-- `ω_m = √(m+1)`: the weights of the difference coordinates in §9 (l. 1922–1927). -/
def sqrtOmega (m : ℕ) : ℝ := Real.sqrt ((m : ℝ) + 1)

theorem sqrtOmega_pos (m : ℕ) : 0 < sqrtOmega m :=
  Real.sqrt_pos.2 (by positivity)

theorem one_le_sqrtOmega (m : ℕ) : 1 ≤ sqrtOmega m :=
  calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
    _ ≤ sqrtOmega m := Real.sqrt_le_sqrt (by linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)])

/-- `ω → ∞` (l. 1945). -/
theorem tendsto_sqrtOmega : Tendsto sqrtOmega atTop atTop := by
  have h : Tendsto (fun m : ℕ => (m : ℝ) + 1) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  exact Real.tendsto_sqrt_atTop.comp h

/-- The averaged target error (l. 1941–1945): `λ_m ω_m ≤ 2 √2 / √(N+2)` on group `N`. -/
theorem target_sqrtOmega :
    Tendsto (fun N => secNorm ⊤ (fun m => lamW lpAlpha N m * sqrtOmega m) N (N + 1)) atTop
      (𝓝 0) := by
  have hb : ∀ N : ℕ, secNorm ⊤ (fun m => lamW lpAlpha N m * sqrtOmega m) N (N + 1) ≤
      2 * Real.sqrt 2 / Real.sqrt ((N : ℝ) + 2) := by
    intro N
    rw [secNorm, PiLp.norm_toLp]
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
    have hi : (i : ℕ) ≤ N := Nat.lt_succ_iff.1 i.isLt
    have hl0 := lamW_nonneg lpAlpha_pos lpAlpha_lt_one N (N + i)
    have hl := lamW_lpAlpha_le (Nat.le_add_right N i)
    have hs0 := (sqrtOmega_pos (N + i)).le
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hl0 hs0)]
    have hsq : sqrtOmega (N + i) ≤ Real.sqrt 2 * Real.sqrt ((N : ℝ) + 2) := by
      rw [sqrtOmega, ← Real.sqrt_mul (by norm_num)]
      apply Real.sqrt_le_sqrt
      have : (i : ℝ) ≤ N := by exact_mod_cast hi
      push_cast
      linarith
    calc lamW lpAlpha N (N + i) * sqrtOmega (N + i)
        ≤ 2 / ((N : ℝ) + 2) * (Real.sqrt 2 * Real.sqrt ((N : ℝ) + 2)) :=
          mul_le_mul hl hsq hs0 (by positivity)
      _ = 2 * Real.sqrt 2 * (Real.sqrt ((N : ℝ) + 2) / ((N : ℝ) + 2)) := by ring
      _ = 2 * Real.sqrt 2 / Real.sqrt ((N : ℝ) + 2) := by
          rw [Real.sqrt_div_self', mul_one_div]
  have hlim : Tendsto (fun N : ℕ => 2 * Real.sqrt 2 / Real.sqrt ((N : ℝ) + 2)) atTop (𝓝 0) := by
    have h : Tendsto (fun N : ℕ => (N : ℝ) + 2) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    exact tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp h)
  exact squeeze_zero (fun N => norm_nonneg _) hb hlim

/-- **The weight certificate of §9**: `p = ∞`, `α_m = 1/(m+2)`, `ω_m = √(m+1)`. -/
theorem seqWeights_sqrtOmega : SeqWeights ⊤ lpAlpha sqrtOmega where
  α_pos := lpAlpha_pos
  α_lt_one := lpAlpha_lt_one
  ω_pos := sqrtOmega_pos
  detect a δ _ _ h1 _ _ _ hj := detect_c0 a δ h1 hj
  kap_lower := ⟨1 / 2, by norm_num, fun N => (kapW_lpAlpha N).ge⟩
  target := target_sqrtOmega
  read δ hδ _ h0 := read_lp ⊤ δ hδ (by
    refine squeeze_zero (fun m => ?_) (fun m => ?_) h0
    · simp only [lpOmega, one_mul]
      exact hδ m
    · simp only [lpOmega, one_mul]
      exact le_mul_of_one_le_left (hδ m) (one_le_sqrtOmega m))

end TransitiveOperators
