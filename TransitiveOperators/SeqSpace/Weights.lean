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

/-! ### Auxiliary facts -/

/-- The sums over the group `N ≤ m ≤ 2N` written with `Fin (N + 1)` (as in `secNorm`). -/
private theorem sum_fin_eq_sum_Icc (g : ℕ → ℝ) (N : ℕ) :
    ∑ i : Fin (N + 1), g (N + i) = ∑ m ∈ Finset.Icc N (2 * N), g m := by
  rw [Fin.sum_univ_eq_sum_range (fun i => g (N + i)), ← Finset.Ico_add_one_right_eq_Icc,
    Finset.sum_Ico_eq_sum_range, show 2 * N + 1 - N = N + 1 by omega]

/-- A finite sum of a nonnegative summable sequence over `[k, n)` is at most its tail from `k`. -/
private theorem sum_Ico_le_tsum {f : ℕ → ℝ} (hf : Summable f) (h0 : ∀ i, 0 ≤ f i) (k n : ℕ) :
    ∑ i ∈ Finset.Ico k n, f i ≤ ∑' i, f (i + k) := by
  rw [Finset.sum_Ico_eq_sum_range]
  simp only [add_comm k]
  exact Summable.sum_le_tsum _ (fun i _ => h0 _) ((summable_nat_add_iff k).2 hf)

private theorem one_lt_toReal {p : ℝ≥0∞} (hp1 : 1 < p) (hp : p ≠ ⊤) : 1 < p.toReal := by
  simpa using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hp).2 hp1

private theorem one_div_toReal_le_one (p : ℝ≥0∞) [Fact (1 ≤ p)] : 1 / p.toReal ≤ 1 := by
  rcases eq_or_ne p ⊤ with rfl | hp
  · simp
  · have h : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp (Fact.out : 1 ≤ p)
    exact (div_le_one (by linarith)).2 h

/-- `2/(N+2) → 0`. -/
private theorem tendsto_two_div_add_two :
    Tendsto (fun N : ℕ => 2 / ((N : ℝ) + 2)) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)

/-! ### The weights of `ℓ^p` and `c₀` -/

theorem lpAlpha_pos (m : ℕ) : 0 < lpAlpha m := by
  unfold lpAlpha; positivity

theorem lpAlpha_lt_one (m : ℕ) : lpAlpha m < 1 := by
  unfold lpAlpha
  rw [div_lt_one (by positivity)]
  linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]

theorem nuW_lpAlpha {N m : ℕ} (h : N ≤ m) : nuW lpAlpha N m = ((N : ℝ) + 1) / ((m : ℝ) + 1) := by
  induction m, h using Nat.le_induction with
  | base => rw [nuW_self, div_self (by positivity)]
  | succ m hm ih =>
    rw [nuW_succ lpAlpha hm, ih, lpAlpha]
    push_cast
    field_simp
    ring

theorem kapW_lpAlpha (N : ℕ) : kapW lpAlpha N = 1 / 2 := by
  rw [kapW_eq, nuW_lpAlpha (by omega)]
  push_cast
  field_simp
  ring

theorem lamW_lpAlpha_le {N m : ℕ} (h : N ≤ m) : lamW lpAlpha N m ≤ 2 / ((N : ℝ) + 2) := by
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hNm : (N : ℝ) ≤ m := Nat.cast_le.2 h
  have e : lamW lpAlpha N m = 2 * ((N : ℝ) + 1) / (((m : ℝ) + 1) * ((m : ℝ) + 2)) := by
    rw [lamW, muW, kapW_lpAlpha, nuW_lpAlpha h, lpAlpha]
    field_simp
  rw [e, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

/-- `r (x+1)^{-(r+1)} ≤ x^{-r} - (x+1)^{-r}` for `r, x > 0` (from `e^y ≥ 1 + y` and
`log t ≥ 1 - 1/t`): the terms `(i+2)^{-(r+1)}` are dominated by a telescoping sequence. -/
private theorem mul_rpow_neg_le_sub {r x : ℝ} (hr : 0 < r) (hx : 0 < x) :
    r * (x + 1) ^ (-(r + 1)) ≤ x ^ (-r) - (x + 1) ^ (-r) := by
  have hx1 : 0 < x + 1 := by linarith
  have key : 1 + r / (x + 1) ≤ ((x + 1) / x) ^ r := by
    have hlog : 1 - x / (x + 1) ≤ Real.log ((x + 1) / x) := by
      have := Real.one_sub_inv_le_log_of_pos (div_pos hx1 hx)
      rwa [inv_div] at this
    rw [Real.rpow_def_of_pos (div_pos hx1 hx)]
    calc 1 + r / (x + 1) = r * (1 - x / (x + 1)) + 1 := by field_simp; ring
      _ ≤ r * Real.log ((x + 1) / x) + 1 := by gcongr
      _ = Real.log ((x + 1) / x) * r + 1 := by ring
      _ ≤ Real.exp (Real.log ((x + 1) / x) * r) := Real.add_one_le_exp _
  have hy0 : 0 < (x + 1) ^ r := Real.rpow_pos_of_pos hx1 _
  have e1 : ((x + 1) / x) ^ r * (x + 1) ^ (-r) = x ^ (-r) := by
    rw [Real.div_rpow hx1.le hx.le, Real.rpow_neg hx1.le, Real.rpow_neg hx.le,
      div_mul_eq_mul_div, mul_inv_cancel₀ hy0.ne', one_div]
  have e2 : (x + 1) ^ (-(r + 1)) = (x + 1) ^ (-r) / (x + 1) := by
    rw [neg_add, Real.rpow_add hx1, Real.rpow_neg_one, div_eq_mul_inv]
  have := mul_le_mul_of_nonneg_right key (Real.rpow_pos_of_pos hx1 (-r)).le
  rw [e2, ← e1]
  calc r * ((x + 1) ^ (-r) / (x + 1)) = (1 + r / (x + 1)) * (x + 1) ^ (-r) - (x + 1) ^ (-r) := by
        ring
    _ ≤ ((x + 1) / x) ^ r * (x + 1) ^ (-r) - (x + 1) ^ (-r) := by linarith

/-- The tails of `∑ (i+2)^{-(r+1)}`: `r ∑_{k ≤ i < n} ((i+2)⁻¹)^{r+1} ≤ (k+1)^{-r}`. -/
private theorem mul_sum_inv_rpow_le {r : ℝ} (hr : 0 < r) {k n : ℕ} (hkn : k ≤ n) :
    r * ∑ i ∈ Finset.Ico k n, (((i : ℝ) + 2)⁻¹) ^ (r + 1) ≤ ((k : ℝ) + 1) ^ (-r) := by
  suffices h : r * ∑ i ∈ Finset.Ico k n, (((i : ℝ) + 2)⁻¹) ^ (r + 1) ≤
      ((k : ℝ) + 1) ^ (-r) - ((n : ℝ) + 1) ^ (-r) by
    have : 0 ≤ ((n : ℝ) + 1) ^ (-r) := by positivity
    linarith
  induction n, hkn using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    rw [Finset.sum_Ico_succ_top hn, mul_add]
    have key := mul_rpow_neg_le_sub hr (show (0 : ℝ) < (n : ℝ) + 1 by positivity)
    have e : (((n : ℝ) + 2)⁻¹) ^ (r + 1) = ((n : ℝ) + 1 + 1) ^ (-(r + 1)) := by
      rw [Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity),
        show (n : ℝ) + 2 = n + 1 + 1 by ring]
    push_cast
    rw [e]
    linarith

set_option linter.unusedVariables false in
/-- Detection for `ℓ^p`, `1 < p < ∞` (l. 474–494). -/
theorem detect_lp {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p) (hp : p ≠ ⊤) (a δ : ℕ → ℝ)
    (ha : ∀ m, 0 ≤ a m) (hδ : ∀ m, 0 ≤ δ m)
    (h1 : ∀ m, pw p (1 - lpAlpha m) * a m ≤ a (m + 1))
    (h2 : ∀ m, a m - lpAlpha m * δ m ≤ a (m + 1)) (h3 : Memℓp (fun m => lpOmega m * δ m) p)
    (hj : ∃ j, 0 < a j) : ∃ c > 0, ∀ᶠ m in atTop, c ≤ a m := by
  obtain ⟨j, hj⟩ := hj
  -- the exponents: `P = p`, `Q = r + 1 = P/(P-1)` (the conjugate exponent), `r/Q = 1/P`
  have hP1 : 1 < p.toReal := one_lt_toReal hp1 hp
  set P := p.toReal with hPdef
  have hP0 : 0 < P := by linarith
  have hP1ne : P - 1 ≠ 0 := (sub_pos.2 hP1).ne'
  set r := 1 / (P - 1) with hrdef
  have hr : 0 < r := one_div_pos.2 (sub_pos.2 hP1)
  have hPQ : P.HolderConjugate (r + 1) := by
    rw [Real.holderConjugate_iff]
    refine ⟨hP1, ?_⟩
    rw [hrdef]
    field_simp
    ring
  have hrQ : r * (1 / (r + 1)) = 1 / P := by
    rw [hrdef]
    field_simp
    ring
  -- (D1): `(m+1)^{1/p} a_m` is nondecreasing, so `a_m ≥ C (m+1)^{-1/p}` from `j` on
  set C := ((j : ℝ) + 1) ^ (1 / P) * a j with hCdef
  have hC : 0 < C := mul_pos (by positivity) hj
  have hlow : ∀ m, j ≤ m → C ≤ ((m : ℝ) + 1) ^ (1 / P) * a m := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => exact le_rfl
    | succ m hm ih =>
      refine ih.trans ?_
      have h := h1 m
      have e : pw p (1 - lpAlpha m) = ((m : ℝ) + 1) ^ (1 / P) / ((m : ℝ) + 2) ^ (1 / P) := by
        rw [pw, lpAlpha, ← Real.div_rpow (by positivity) (by positivity)]
        congr 1
        field_simp
        ring
      rw [e] at h
      have hpos : 0 < ((m : ℝ) + 2) ^ (1 / P) := by positivity
      push_cast
      rw [show (m : ℝ) + 1 + 1 = (m : ℝ) + 2 by ring]
      calc ((m : ℝ) + 1) ^ (1 / P) * a m
          = ((m : ℝ) + 2) ^ (1 / P) *
              (((m : ℝ) + 1) ^ (1 / P) / ((m : ℝ) + 2) ^ (1 / P) * a m) := by
            field_simp
        _ ≤ ((m : ℝ) + 2) ^ (1 / P) * a (m + 1) := by gcongr
  -- (D2) summed: `a_k ≤ a_n + ∑_{k ≤ i < n} δ_i / (i+2)`
  have hdec : ∀ k n, k ≤ n → a k ≤ a n + ∑ i ∈ Finset.Ico k n, δ i * ((i : ℝ) + 2)⁻¹ := by
    intro k n hkn
    induction n, hkn using Nat.le_induction with
    | base => simp
    | succ n hn ih =>
      rw [Finset.sum_Ico_succ_top hn]
      have h := h2 n
      have e : lpAlpha n * δ n = δ n * ((n : ℝ) + 2)⁻¹ := by rw [lpAlpha]; ring
      linarith
  -- the tails `T k = ∑_{i ≥ k} δ_i^p → 0`
  have hsum : Summable fun i => δ i ^ P := by
    refine ((memℓp_gen_iff hP0).1 h3).congr fun i => ?_
    simp [lpOmega, abs_of_nonneg (hδ i), hPdef]
  set T : ℕ → ℝ := fun k => ∑' i, δ (i + k) ^ P with hTdef
  have hT : Tendsto T atTop (𝓝 0) := tendsto_sum_nat_add fun i => δ i ^ P
  have hT0 : ∀ k, 0 ≤ T k := fun k => tsum_nonneg fun i => Real.rpow_nonneg (hδ _) _
  -- Hölder: `∑ δ_i/(i+2) ≤ T_k^{1/p} (∑ (i+2)^{-q})^{1/q} ≤ T_k^{1/p} D (k+1)^{-1/p}`
  set D := (r ^ (1 / (r + 1)))⁻¹ with hD
  have hD0 : 0 < D := by positivity
  have hcomb : ∀ k n : ℕ, k ≤ n →
      ((k : ℝ) + 1) ^ (1 / P) * a k ≤ ((k : ℝ) + 1) ^ (1 / P) * a n + T k ^ (1 / P) * D := by
    intro k n hkn
    have hy : 0 < ((k : ℝ) + 1) ^ (1 / P) := by positivity
    have hS1 : 0 ≤ ∑ i ∈ Finset.Ico k n, δ i ^ P :=
      Finset.sum_nonneg fun i _ => Real.rpow_nonneg (hδ i) _
    have hS2 : 0 ≤ ∑ i ∈ Finset.Ico k n, (((i : ℝ) + 2)⁻¹) ^ (r + 1) :=
      Finset.sum_nonneg fun i _ => by positivity
    have hT2 : ∑ i ∈ Finset.Ico k n, (((i : ℝ) + 2)⁻¹) ^ (r + 1) ≤
        ((k : ℝ) + 1) ^ (-r) / r := by
      rw [le_div_iff₀ hr, mul_comm]
      exact mul_sum_inv_rpow_le hr hkn
    have hsimp : (((k : ℝ) + 1) ^ (-r) / r) ^ (1 / (r + 1)) =
        D * (((k : ℝ) + 1) ^ (1 / P))⁻¹ := by
      rw [Real.div_rpow (by positivity) hr.le, ← Real.rpow_mul (by positivity), neg_mul, hrQ,
        Real.rpow_neg (by positivity), hD]
      ring
    have hH : ∑ i ∈ Finset.Ico k n, δ i * ((i : ℝ) + 2)⁻¹ ≤
        T k ^ (1 / P) * (D * (((k : ℝ) + 1) ^ (1 / P))⁻¹) := by
      calc ∑ i ∈ Finset.Ico k n, δ i * ((i : ℝ) + 2)⁻¹
          ≤ (∑ i ∈ Finset.Ico k n, δ i ^ P) ^ (1 / P) *
              (∑ i ∈ Finset.Ico k n, (((i : ℝ) + 2)⁻¹) ^ (r + 1)) ^ (1 / (r + 1)) :=
            Real.inner_le_Lp_mul_Lq_of_nonneg _ hPQ (fun i _ => hδ i)
              (fun i _ => by positivity)
        _ ≤ T k ^ (1 / P) * (((k : ℝ) + 1) ^ (-r) / r) ^ (1 / (r + 1)) :=
            mul_le_mul (Real.rpow_le_rpow hS1
              (sum_Ico_le_tsum hsum (fun i => Real.rpow_nonneg (hδ i) _) k n) (by positivity))
              (Real.rpow_le_rpow hS2 hT2 (by positivity)) (Real.rpow_nonneg hS2 _)
              (Real.rpow_nonneg (hT0 k) _)
        _ = T k ^ (1 / P) * (D * (((k : ℝ) + 1) ^ (1 / P))⁻¹) := by rw [hsimp]
    have := mul_le_mul_of_nonneg_left ((hdec k n hkn).trans (add_le_add le_rfl hH)) hy.le
    calc ((k : ℝ) + 1) ^ (1 / P) * a k
        ≤ ((k : ℝ) + 1) ^ (1 / P) * (a n + T k ^ (1 / P) * (D * (((k : ℝ) + 1) ^ (1 / P))⁻¹)) :=
          this
      _ = ((k : ℝ) + 1) ^ (1 / P) * a n + T k ^ (1 / P) * D := by
          field_simp
  -- if `a` came close to `0` infinitely often, (D1) and the last bound would contradict
  by_contra hcon
  have hTP : Tendsto (fun k => T k ^ (1 / P) * D) atTop (𝓝 0) := by
    have := ((Real.continuous_rpow_const (by positivity : (0 : ℝ) ≤ 1 / P)).tendsto 0).comp hT
    rw [Real.zero_rpow (by positivity)] at this
    simpa using this.mul_const D
  obtain ⟨k, hk, hkj⟩ :=
    ((hTP.eventually (gt_mem_nhds (half_pos hC))).and (eventually_ge_atTop j)).exists
  have hy : 0 < ((k : ℝ) + 1) ^ (1 / P) := by positivity
  have hfreq : ∃ᶠ m in atTop, ¬ (C / 2 / ((k : ℝ) + 1) ^ (1 / P) ≤ a m) :=
    Filter.not_eventually.1 fun h => hcon ⟨_, by positivity, h⟩
  obtain ⟨n, hkn, hn⟩ := Filter.frequently_atTop.1 hfreq k
  rw [not_le, lt_div_iff₀ hy] at hn
  have hk' : T k ^ (1 / P) * D < C / 2 := hk
  have := hcomb k n hkn
  have := hlow k hkj
  linarith

/-- The averaged target error for `ℓ^p`, `1 < p < ∞` (l. 536–540):
`‖λ‖_p ≤ (2/(N+2))^{1-1/p}`. -/
theorem target_lp {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p) (hp : p ≠ ⊤) :
    Tendsto (fun N => secNorm p (fun m => lamW lpAlpha N m * lpOmega m) N (N + 1)) atTop
      (𝓝 0) := by
  have hP1 : 1 < p.toReal := one_lt_toReal hp1 hp
  set P := p.toReal with hPdef
  have hP0 : 0 < P := by linarith
  have hs : 0 < 1 - 1 / P := by
    rw [sub_pos, div_lt_one hP0]
    exact hP1
  have hb : ∀ N : ℕ, secNorm p (fun m => lamW lpAlpha N m * lpOmega m) N (N + 1) ≤
      (2 / ((N : ℝ) + 2)) ^ (1 - 1 / P) := by
    intro N
    set M := 2 / ((N : ℝ) + 2) with hM
    have hM0 : 0 ≤ M := by positivity
    have hl0 := lamW_nonneg lpAlpha_pos lpAlpha_lt_one N
    -- `λ^p = λ λ^{p-1} ≤ λ M^{p-1}`, and `∑ λ = 1`
    have hterm : ∀ i : Fin (N + 1),
        |lamW lpAlpha N (N + i)| ^ P ≤ lamW lpAlpha N (N + i) * M ^ (P - 1) := by
      intro i
      rw [abs_of_nonneg (hl0 _)]
      have hle : lamW lpAlpha N (N + i) ≤ M := lamW_lpAlpha_le (Nat.le_add_right N i)
      calc lamW lpAlpha N (N + i) ^ P = lamW lpAlpha N (N + i) ^ ((1 : ℝ) + (P - 1)) := by
            rw [show (1 : ℝ) + (P - 1) = P by ring]
        _ = lamW lpAlpha N (N + i) ^ (1 : ℝ) * lamW lpAlpha N (N + i) ^ (P - 1) :=
            Real.rpow_add' (hl0 _) (by linarith)
        _ ≤ lamW lpAlpha N (N + i) * M ^ (P - 1) := by
            rw [Real.rpow_one]
            exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (hl0 _) hle (by linarith))
              (hl0 _)
    have hsum : ∑ i : Fin (N + 1), |lamW lpAlpha N (N + i)| ^ P ≤ M ^ (P - 1) := by
      calc ∑ i : Fin (N + 1), |lamW lpAlpha N (N + i)| ^ P
          ≤ ∑ i : Fin (N + 1), lamW lpAlpha N (N + i) * M ^ (P - 1) :=
            Finset.sum_le_sum fun i _ => hterm i
        _ = M ^ (P - 1) := by
            rw [← Finset.sum_mul, sum_fin_eq_sum_Icc (lamW lpAlpha N) N,
              sum_lamW lpAlpha_pos lpAlpha_lt_one, one_mul]
    rw [secNorm, PiLp.norm_eq_sum hP0]
    simp only [lpOmega, mul_one, Real.norm_eq_abs]
    calc (∑ i : Fin (N + 1), |lamW lpAlpha N (N + i)| ^ P) ^ (1 / P)
        ≤ (M ^ (P - 1)) ^ (1 / P) :=
          Real.rpow_le_rpow (Finset.sum_nonneg fun i _ => by positivity) hsum (by positivity)
      _ = M ^ (1 - 1 / P) := by
          rw [← Real.rpow_mul hM0]
          congr 1
          field_simp
  have hlim : Tendsto (fun N : ℕ => (2 / ((N : ℝ) + 2)) ^ (1 - 1 / P)) atTop (𝓝 0) := by
    have := ((Real.continuous_rpow_const hs.le).tendsto 0).comp tendsto_two_div_add_two
    rwa [Real.zero_rpow hs.ne'] at this
  exact squeeze_zero (fun N => norm_nonneg _) hb hlim

/-- The cutoff loss for `ℓ^p` and `c₀`: `ν_m ≥ 1/2` on the group, so the sum is at most
`2 sup_{m ≥ N} δ_m`, and `δ → 0`. -/
theorem read_lp (p : ℝ≥0∞) [Fact (1 ≤ p)] (δ : ℕ → ℝ) (hδ : ∀ m, 0 ≤ δ m)
    (h0 : Tendsto (fun m => lpOmega m * δ m) atTop (𝓝 0)) :
    Tendsto (fun N => ∑ m ∈ Finset.Icc N (2 * N),
      lamW lpAlpha N m * pw p (nuW lpAlpha N m)⁻¹ * δ m) atTop (𝓝 0) := by
  -- `1 ≤ ν⁻¹ ≤ 2` on the group, hence `ν^{-1/p} ≤ 2`
  have hpw : ∀ N m, m ∈ Finset.Icc N (2 * N) → pw p (nuW lpAlpha N m)⁻¹ ≤ 2 := by
    intro N m hm
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 hm
    have hN : (N : ℝ) ≤ m := by exact_mod_cast h1
    have hm2 : (m : ℝ) ≤ 2 * N := by exact_mod_cast h2
    rw [nuW_lpAlpha h1, inv_div]
    have hge : 1 ≤ ((m : ℝ) + 1) / ((N : ℝ) + 1) := by
      rw [le_div_iff₀ (by positivity)]
      linarith
    calc pw p (((m : ℝ) + 1) / ((N : ℝ) + 1)) ≤ (((m : ℝ) + 1) / ((N : ℝ) + 1)) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hge (one_div_toReal_le_one p)
      _ ≤ 2 := by
          rw [Real.rpow_one, div_le_iff₀ (by positivity)]
          linarith
  have hδ0 : Tendsto δ atTop (𝓝 0) := by simpa [lpOmega] using h0
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨M, hM⟩ := Metric.tendsto_atTop.1 hδ0 (ε / 3) (by positivity)
  refine ⟨M, fun N hN => ?_⟩
  have hl0 := lamW_nonneg lpAlpha_pos lpAlpha_lt_one N
  have hterm : ∀ m ∈ Finset.Icc N (2 * N),
      lamW lpAlpha N m * pw p (nuW lpAlpha N m)⁻¹ * δ m ≤ lamW lpAlpha N m * (2 * (ε / 3)) := by
    intro m hm
    have hδm : δ m ≤ ε / 3 := by
      have := hM m (hN.trans (Finset.mem_Icc.1 hm).1)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (hδ m)] at this
      exact this.le
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul (hpw N m hm) hδm (hδ m) zero_le_two) (hl0 m)
  have hnn : 0 ≤ ∑ m ∈ Finset.Icc N (2 * N), lamW lpAlpha N m * pw p (nuW lpAlpha N m)⁻¹ * δ m :=
    Finset.sum_nonneg fun m _ => mul_nonneg (mul_nonneg (hl0 m)
      (Real.rpow_nonneg (inv_nonneg.2 (nuW_pos lpAlpha_lt_one N m).le) _)) (hδ m)
  have hle := Finset.sum_le_sum hterm
  rw [← Finset.sum_mul, sum_lamW lpAlpha_pos lpAlpha_lt_one, one_mul] at hle
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
  linarith

theorem seqWeights_lp (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp1 : 1 < p) (hp : p ≠ ⊤) :
    SeqWeights p lpAlpha lpOmega where
  α_pos := lpAlpha_pos
  α_lt_one := lpAlpha_lt_one
  ω_pos _ := one_pos
  detect a δ ha hδ h1 h2 h3 _ hj := detect_lp hp1 hp a δ ha hδ h1 h2 h3 hj
  kap_lower := ⟨1 / 2, by norm_num, fun N => (kapW_lpAlpha N).ge⟩
  target := target_lp hp1 hp
  read δ hδ _ h0 := read_lp p δ hδ h0

set_option linter.unusedVariables false in
/-- Detection for `c₀` (l. 944–947): for `p = ∞` the first hypothesis says that `a` is
nondecreasing. -/
theorem detect_c0 (a δ : ℕ → ℝ) (h1 : ∀ m, pw ⊤ (1 - lpAlpha m) * a m ≤ a (m + 1))
    (hj : ∃ j, 0 < a j) : ∃ c > 0, ∀ᶠ m in atTop, c ≤ a m := by
  have hmono : Monotone a := monotone_nat_of_le_succ fun m => by simpa [pw_top] using h1 m
  obtain ⟨j, hj⟩ := hj
  exact ⟨a j, hj, eventually_atTop.2 ⟨j, fun m hm => hmono hm⟩⟩

/-- The averaged target error for `c₀` (l. 958): `max λ ≤ 2/(N+2)`. -/
theorem target_c0 :
    Tendsto (fun N => secNorm ⊤ (fun m => lamW lpAlpha N m * lpOmega m) N (N + 1)) atTop
      (𝓝 0) := by
  have hb : ∀ N : ℕ,
      secNorm ⊤ (fun m => lamW lpAlpha N m * lpOmega m) N (N + 1) ≤ 2 / ((N : ℝ) + 2) := by
    intro N
    rw [secNorm, PiLp.norm_toLp]
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
    rw [Real.norm_eq_abs, lpOmega, mul_one,
      abs_of_nonneg (lamW_nonneg lpAlpha_pos lpAlpha_lt_one N _)]
    exact lamW_lpAlpha_le (Nat.le_add_right N i)
  exact squeeze_zero (fun N => norm_nonneg _) hb tendsto_two_div_add_two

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
  unfold l1Alpha
  rw [sub_pos, Real.sqrt_lt' one_pos, one_pow, div_lt_one (by positivity)]
  linarith

theorem l1Alpha_lt_one (m : ℕ) : l1Alpha m < 1 := by
  unfold l1Alpha
  have : 0 < Real.sqrt (((m : ℝ) + 1) / ((m : ℝ) + 2)) := Real.sqrt_pos.2 (by positivity)
  linarith

theorem l1Omega_pos (m : ℕ) : 0 < l1Omega m := by
  unfold l1Omega; positivity

theorem nuW_l1Alpha {N m : ℕ} (h : N ≤ m) :
    nuW l1Alpha N m = Real.sqrt (((N : ℝ) + 1) / ((m : ℝ) + 1)) := by
  induction m, h using Nat.le_induction with
  | base => rw [nuW_self, div_self (by positivity), Real.sqrt_one]
  | succ m hm ih =>
    rw [nuW_succ l1Alpha hm, ih, l1Alpha, sub_sub_cancel, ← Real.sqrt_mul (by positivity)]
    congr 1
    push_cast
    field_simp
    ring

theorem kapW_l1Alpha (N : ℕ) : kapW l1Alpha N = 1 - 1 / Real.sqrt 2 := by
  rw [kapW_eq, nuW_l1Alpha (by omega)]
  congr 1
  rw [show ((N : ℝ) + 1) / (((2 * N + 1 : ℕ) : ℝ) + 1) = 1 / 2 by push_cast; field_simp; ring,
    Real.sqrt_div' 1 (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_one]

/-- `α_m / ω_m = 1/(√(m+2) + √(m+1))` (l. 1004–1007). -/
theorem l1Alpha_le_mul_l1Omega (m : ℕ) :
    l1Alpha m ≤ 1 / Real.sqrt ((m : ℝ) + 2) * l1Omega m := by
  -- `x ≤ √x` for `x = (m+1)/(m+2) ∈ [0, 1]`, so `α_m ≤ 1 - x = 1/(m+2)`
  have hm2 : 0 < (m : ℝ) + 2 := by positivity
  have hx0 : 0 ≤ ((m : ℝ) + 1) / ((m : ℝ) + 2) := by positivity
  have hx1 : ((m : ℝ) + 1) / ((m : ℝ) + 2) ≤ 1 := by
    rw [div_le_one hm2]
    linarith
  have hsq : ((m : ℝ) + 1) / ((m : ℝ) + 2) ≤ Real.sqrt (((m : ℝ) + 1) / ((m : ℝ) + 2)) := by
    rw [Real.le_sqrt hx0 hx0]
    nlinarith [mul_le_mul_of_nonneg_left hx1 hx0]
  have e : 1 / Real.sqrt ((m : ℝ) + 2) * l1Omega m = 1 - ((m : ℝ) + 1) / ((m : ℝ) + 2) := by
    rw [l1Omega, div_mul_div_comm, one_mul, Real.mul_self_sqrt hm2.le]
    field_simp
    ring
  rw [e, l1Alpha]
  linarith

private theorem pw_one (x : ℝ) : pw 1 x = x := by
  simp [pw]

private theorem summable_of_memℓp_one {f : ℕ → ℝ} (h0 : ∀ m, 0 ≤ f m) (h : Memℓp f 1) :
    Summable f := by
  refine ((memℓp_gen_iff (by norm_num : 0 < (1 : ℝ≥0∞).toReal)).1 h).congr fun i => ?_
  rw [ENNReal.toReal_one, Real.rpow_one, Real.norm_eq_abs, abs_of_nonneg (h0 i)]

set_option linter.unusedVariables false in
/-- Detection for `ℓ^1` (l. 995–1015). -/
theorem detect_l1 (a δ : ℕ → ℝ) (ha : ∀ m, 0 ≤ a m) (hδ : ∀ m, 0 ≤ δ m)
    (h1 : ∀ m, pw 1 (1 - l1Alpha m) * a m ≤ a (m + 1))
    (h2 : ∀ m, a m - l1Alpha m * δ m ≤ a (m + 1)) (h3 : Memℓp (fun m => l1Omega m * δ m) 1)
    (hj : ∃ j, 0 < a j) : ∃ c > 0, ∀ᶠ m in atTop, c ≤ a m := by
  obtain ⟨j, hj⟩ := hj
  have hωδ : ∀ i, 0 ≤ l1Omega i * δ i := fun i => mul_nonneg (l1Omega_pos i).le (hδ i)
  -- (D1): `√(m+1) a_m` is nondecreasing
  set C := Real.sqrt ((j : ℝ) + 1) * a j with hCdef
  have hC : 0 < C := mul_pos (Real.sqrt_pos.2 (by positivity)) hj
  have hlow : ∀ m, j ≤ m → C ≤ Real.sqrt ((m : ℝ) + 1) * a m := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => exact le_rfl
    | succ m hm ih =>
      refine ih.trans ?_
      have h := h1 m
      rw [pw_one, l1Alpha, sub_sub_cancel, Real.sqrt_div' _ (by positivity)] at h
      have hpos : 0 < Real.sqrt ((m : ℝ) + 2) := Real.sqrt_pos.2 (by positivity)
      push_cast
      rw [show (m : ℝ) + 1 + 1 = (m : ℝ) + 2 by ring]
      calc Real.sqrt ((m : ℝ) + 1) * a m
          = Real.sqrt ((m : ℝ) + 2) *
              (Real.sqrt ((m : ℝ) + 1) / Real.sqrt ((m : ℝ) + 2) * a m) := by
            field_simp
        _ ≤ Real.sqrt ((m : ℝ) + 2) * a (m + 1) := by gcongr
  -- the tails `T k = ∑_{i ≥ k} ω_i δ_i → 0`
  have hsum : Summable fun i => l1Omega i * δ i := summable_of_memℓp_one hωδ h3
  set T : ℕ → ℝ := fun k => ∑' i, l1Omega (i + k) * δ (i + k) with hTdef
  have hT : Tendsto T atTop (𝓝 0) := tendsto_sum_nat_add fun i => l1Omega i * δ i
  have hT0 : ∀ k, 0 ≤ T k := fun k => tsum_nonneg fun i => hωδ _
  -- (D2) summed, with `α_i ≤ ω_i / √(i+2) ≤ ω_i / √(k+2)` for `i ≥ k`
  have hdec : ∀ k n, k ≤ n → a k ≤ a n + T k / Real.sqrt ((k : ℝ) + 2) := by
    intro k n hkn
    have hk2 : 0 < Real.sqrt ((k : ℝ) + 2) := Real.sqrt_pos.2 (by positivity)
    have hstep : a k ≤ a n + ∑ i ∈ Finset.Ico k n, l1Alpha i * δ i := by
      induction n, hkn using Nat.le_induction with
      | base => simp
      | succ n hn ih =>
        rw [Finset.sum_Ico_succ_top hn]
        linarith [h2 n]
    have hαle : ∀ i ∈ Finset.Ico k n,
        l1Alpha i * δ i ≤ l1Omega i * δ i / Real.sqrt ((k : ℝ) + 2) := by
      intro i hi
      have hki : (k : ℝ) + 2 ≤ (i : ℝ) + 2 := by
        have := (Finset.mem_Ico.1 hi).1
        have : (k : ℝ) ≤ i := by exact_mod_cast this
        linarith
      calc l1Alpha i * δ i ≤ 1 / Real.sqrt ((i : ℝ) + 2) * l1Omega i * δ i :=
            mul_le_mul_of_nonneg_right (l1Alpha_le_mul_l1Omega i) (hδ i)
        _ = (l1Omega i * δ i) * (1 / Real.sqrt ((i : ℝ) + 2)) := by ring
        _ ≤ (l1Omega i * δ i) * (1 / Real.sqrt ((k : ℝ) + 2)) :=
            mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le hk2 (Real.sqrt_le_sqrt hki))
              (hωδ i)
        _ = l1Omega i * δ i / Real.sqrt ((k : ℝ) + 2) := by ring
    calc a k ≤ a n + ∑ i ∈ Finset.Ico k n, l1Alpha i * δ i := hstep
      _ ≤ a n + ∑ i ∈ Finset.Ico k n, l1Omega i * δ i / Real.sqrt ((k : ℝ) + 2) :=
          add_le_add le_rfl (Finset.sum_le_sum hαle)
      _ = a n + (∑ i ∈ Finset.Ico k n, l1Omega i * δ i) / Real.sqrt ((k : ℝ) + 2) := by
          rw [Finset.sum_div]
      _ ≤ a n + T k / Real.sqrt ((k : ℝ) + 2) :=
          add_le_add le_rfl (div_le_div_of_nonneg_right (sum_Ico_le_tsum hsum hωδ k n) hk2.le)
  -- if `a` came close to `0` infinitely often, (D1) and the last bound would contradict
  by_contra hcon
  obtain ⟨k, hk, hkj⟩ :=
    ((hT.eventually (gt_mem_nhds (half_pos hC))).and (eventually_ge_atTop j)).exists
  have hk1 : 0 < Real.sqrt ((k : ℝ) + 1) := Real.sqrt_pos.2 (by positivity)
  have hk2 : 0 < Real.sqrt ((k : ℝ) + 2) := Real.sqrt_pos.2 (by positivity)
  have hfreq : ∃ᶠ m in atTop, ¬ (C / 2 / Real.sqrt ((k : ℝ) + 1) ≤ a m) :=
    Filter.not_eventually.1 fun h => hcon ⟨_, by positivity, h⟩
  obtain ⟨n, hkn, hn⟩ := Filter.frequently_atTop.1 hfreq k
  rw [not_le, lt_div_iff₀ hk1] at hn
  have hratio : Real.sqrt ((k : ℝ) + 1) * (T k / Real.sqrt ((k : ℝ) + 2)) ≤ T k := by
    rw [mul_div_assoc', div_le_iff₀ hk2]
    calc Real.sqrt ((k : ℝ) + 1) * T k ≤ Real.sqrt ((k : ℝ) + 2) * T k :=
          mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (by linarith)) (hT0 k)
      _ = T k * Real.sqrt ((k : ℝ) + 2) := mul_comm _ _
  have h5 := mul_le_mul_of_nonneg_left (hdec k n hkn) hk1.le
  have h6 := hlow k hkj
  rw [mul_add] at h5
  linarith

/-- The averaged target error for `ℓ^1`: `∑ λ_m ω_m ≤ max_{m ≥ N} ω_m ≤ 1/√(N+2)`. -/
theorem target_l1 :
    Tendsto (fun N => secNorm 1 (fun m => lamW l1Alpha N m * l1Omega m) N (N + 1)) atTop
      (𝓝 0) := by
  have hb : ∀ N : ℕ, secNorm 1 (fun m => lamW l1Alpha N m * l1Omega m) N (N + 1) ≤
      1 / Real.sqrt ((N : ℝ) + 2) := by
    intro N
    have hl0 := lamW_nonneg l1Alpha_pos l1Alpha_lt_one N
    have hN2 : 0 < Real.sqrt ((N : ℝ) + 2) := Real.sqrt_pos.2 (by positivity)
    rw [secNorm, PiLp.norm_eq_of_L1]
    simp only [Real.norm_eq_abs]
    calc ∑ i : Fin (N + 1), |lamW l1Alpha N (N + i) * l1Omega (N + i)|
        ≤ ∑ i : Fin (N + 1), lamW l1Alpha N (N + i) * (1 / Real.sqrt ((N : ℝ) + 2)) := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [abs_of_nonneg (mul_nonneg (hl0 _) (l1Omega_pos _).le)]
          refine mul_le_mul_of_nonneg_left ?_ (hl0 _)
          rw [l1Omega]
          refine one_div_le_one_div_of_le hN2 (Real.sqrt_le_sqrt ?_)
          push_cast
          linarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ (i : ℕ))]
      _ = 1 / Real.sqrt ((N : ℝ) + 2) := by
          rw [← Finset.sum_mul, sum_fin_eq_sum_Icc (lamW l1Alpha N) N,
            sum_lamW l1Alpha_pos l1Alpha_lt_one, one_mul]
  have hlim : Tendsto (fun N : ℕ => 1 / Real.sqrt ((N : ℝ) + 2)) atTop (𝓝 0) := by
    have h : Tendsto (fun N : ℕ => Real.sqrt ((N : ℝ) + 2)) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    exact h.inv_tendsto_atTop.congr fun N => by simp [one_div]
  exact squeeze_zero (fun N => norm_nonneg _) hb hlim

/-- The cutoff loss for `ℓ^1` (l. 1033–1046): `λ_m ν_m^{-1} = α_m / κ ≤ ω_m / κ`, so the sum is
at most `κ^{-1} ∑_{m ≥ N} ω_m δ_m → 0`. -/
theorem read_l1 (δ : ℕ → ℝ) (hδ : ∀ m, 0 ≤ δ m) (h3 : Memℓp (fun m => l1Omega m * δ m) 1) :
    Tendsto (fun N => ∑ m ∈ Finset.Icc N (2 * N),
      lamW l1Alpha N m * pw 1 (nuW l1Alpha N m)⁻¹ * δ m) atTop (𝓝 0) := by
  have hωδ : ∀ i, 0 ≤ l1Omega i * δ i := fun i => mul_nonneg (l1Omega_pos i).le (hδ i)
  have hκ : 0 < 1 - 1 / Real.sqrt 2 := kapW_l1Alpha 0 ▸ kapW_pos l1Alpha_pos l1Alpha_lt_one 0
  have hsum : Summable fun i => l1Omega i * δ i := summable_of_memℓp_one hωδ h3
  set T : ℕ → ℝ := fun k => ∑' i, l1Omega (i + k) * δ (i + k) with hTdef
  have hT : Tendsto T atTop (𝓝 0) := tendsto_sum_nat_add fun i => l1Omega i * δ i
  -- `λ_m ν_m⁻¹ = α_m / κ ≤ ω_m / κ`
  have hterm : ∀ N m, lamW l1Alpha N m * pw 1 (nuW l1Alpha N m)⁻¹ * δ m ≤
      l1Omega m * δ m / (1 - 1 / Real.sqrt 2) := by
    intro N m
    have hν := nuW_pos l1Alpha_lt_one N m
    have hαω : l1Alpha m ≤ l1Omega m := by
      have h1 : 1 / Real.sqrt ((m : ℝ) + 2) ≤ 1 := by
        rw [div_le_one (Real.sqrt_pos.2 (by positivity))]
        rw [show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]
        exact Real.sqrt_le_sqrt (by linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)])
      calc l1Alpha m ≤ 1 / Real.sqrt ((m : ℝ) + 2) * l1Omega m := l1Alpha_le_mul_l1Omega m
        _ ≤ 1 * l1Omega m := mul_le_mul_of_nonneg_right h1 (l1Omega_pos m).le
        _ = l1Omega m := one_mul _
    rw [pw_one, lamW, muW, kapW_l1Alpha]
    have e : nuW l1Alpha N m * l1Alpha m / (1 - 1 / Real.sqrt 2) * (nuW l1Alpha N m)⁻¹ * δ m =
        l1Alpha m * δ m / (1 - 1 / Real.sqrt 2) := by
      field_simp
    rw [e]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hαω (hδ m)) hκ.le
  have hb : ∀ N, ∑ m ∈ Finset.Icc N (2 * N), lamW l1Alpha N m * pw 1 (nuW l1Alpha N m)⁻¹ * δ m ≤
      T N / (1 - 1 / Real.sqrt 2) := by
    intro N
    calc ∑ m ∈ Finset.Icc N (2 * N), lamW l1Alpha N m * pw 1 (nuW l1Alpha N m)⁻¹ * δ m
        ≤ ∑ m ∈ Finset.Icc N (2 * N), l1Omega m * δ m / (1 - 1 / Real.sqrt 2) :=
          Finset.sum_le_sum fun m _ => hterm N m
      _ = (∑ m ∈ Finset.Icc N (2 * N), l1Omega m * δ m) / (1 - 1 / Real.sqrt 2) := by
          rw [Finset.sum_div]
      _ ≤ T N / (1 - 1 / Real.sqrt 2) := by
          refine div_le_div_of_nonneg_right ?_ hκ.le
          rw [← Finset.Ico_add_one_right_eq_Icc]
          exact sum_Ico_le_tsum hsum hωδ N (2 * N + 1)
  have hnn : ∀ N, 0 ≤ ∑ m ∈ Finset.Icc N (2 * N),
      lamW l1Alpha N m * pw 1 (nuW l1Alpha N m)⁻¹ * δ m := fun N =>
    Finset.sum_nonneg fun m _ => mul_nonneg (mul_nonneg
      (lamW_nonneg l1Alpha_pos l1Alpha_lt_one N m)
      (by rw [pw_one]; exact inv_nonneg.2 (nuW_pos l1Alpha_lt_one N m).le)) (hδ m)
  have hlim : Tendsto (fun N => T N / (1 - 1 / Real.sqrt 2)) atTop (𝓝 0) := by
    simpa using hT.div_const (1 - 1 / Real.sqrt 2)
  exact squeeze_zero hnn hb hlim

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
