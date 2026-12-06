module

public import Mathlib

/-!
# Scalars of the sequence-space construction (§4, §5, §7)

The sequence-space constructions of the manuscript (§4 for `ℓ^p`, `1 < p < ∞`, lines 383–897;
§5 for `c₀` and `ℓ^1`, lines 899–1121; §7, lines 1233–1416) are run here as **one machine**
with three parameters: the exponent `p ∈ [1, ∞]` and two weight sequences `α`, `ω`. Step `m`
(from level `m` to level `m + 1`) uses

* `‖(u, c, v)‖_Y = ‖(α_m^{1/p} ‖u‖_Y, (1 - α_m)^{1/p} ‖v‖_Y, ‖c‖)‖_p` (auxiliary norm),
* `‖(u, c, v)‖_X = ‖(‖v‖_X, ω_m ‖u - v‖_Y, ‖c‖)‖_p` (the norm of the level).

This specializes to the three norms of the manuscript (`SeqSpace/Weights.lean`): for `ℓ^p`,
`1 < p < ∞` (l. 418–425) `α_m = 1/(m+2)`, `ω_m = 1`; for `ℓ^1` (l. 979–990)
`1 - α_m = √((m+1)/(m+2))`, `ω_m = 1/√(m+2)`; for `c₀` (l. 937–941) `p = ∞`, `ω_m = 1`, and the
factors `α_m^{1/p}` are `1`, so `α` only enters the averaging weights below.

This file contains the scalar definitions:

* `pcomb p a b c = ‖(a, b, c)‖_p` and `pw p a = a^{1/p}` (`= 1` for `p = ∞`), so that the two
  formulas above are `pcomb p (pw p α_m * ‖u‖_Y) (pw p (1 - α_m) * ‖v‖_Y) ‖c‖` and
  `pcomb p ‖v‖_X (ω_m * ‖u - v‖_Y) ‖c‖`;
* `secNorm p f N K = ‖(f N, …, f (N+K-1))‖_p`;
* the weights of the group of level `N` (steps `m = N, …, 2N`, i.e. the manuscript's levels
  `N < j ≤ 2N+1`): `nuW α N m = ∏_{N ≤ i < m} (1 - α_i)` (the weight of the repeated last slot,
  `ν`), `muW α N m = nuW α N m * α_m` (`μ`), `kapW α N = ∑_{m=N}^{2N} muW α N m` (`κ`) and
  `lamW α N m = muW α N m / kapW α N` (`λ`); the manuscript's choices `λ_j = 2μ_j` (`ℓ^p`,
  l. 525), `λ_j = μ_j/κ` (`ℓ^1`, l. 1031) and `λ_j = 1/(N+1)` (`c₀`, l. 952) are replaced by
  the uniform `λ = μ/κ` (for `c₀` any convex weights with maximum `→ 0` work, l. 960–962);
* the cutoff `cutoff s = max 0 (min 1 (2 s - 1))` (`0` on `[0, 1/2]`, `1` on `[1, ∞)`,
  Lipschitz constant `2`), the manuscript's `φ` (l. 512–513);
* the certificate `SeqWeights p α ω`: the only properties of the weights used by the limit
  argument. Everything else (tower, extension estimates, Lemma 2A, interpolation, recursion,
  limit) is uniform in `(p, α, ω)`.

## Why one machine

The towers, the difference coordinates, the extension estimate, the tail estimate, the
disjointness inequality, the Lipschitz bound, the telescoping estimate, Lemma 2A with ranges,
the interpolation lemma, the recursion of §7 and the spectral part of the limit are literally
the same argument for the three spaces once the two norms are written with `pcomb` and `pw`.
Only three scalar facts differ (detection l. 474–494 / 995–1015 / 944–947, the size of the
averaged target error l. 536–540 / 1033–1046 / 958, the cutoff loss l. 1033–1046), and they
are the fields of `SeqWeights`. Separate machines would triplicate about 90% of the work.
-/

@[expose] public section

noncomputable section

open Filter Topology
open scoped ENNReal NNReal

namespace TransitiveOperators

/-- The `p`-combination `‖(a, b, c)‖_p` of three reals: `(|a|^p + |b|^p + |c|^p)^{1/p}` for
`p < ∞` and `max |a| |b| |c|` for `p = ∞`. -/
def pcomb (p : ℝ≥0∞) (a b c : ℝ) : ℝ :=
  ‖(WithLp.toLp p ![a, b, c] : PiLp p (fun _ : Fin 3 => ℝ))‖

/-- The factor `a^{1/p}`; it is `1` for `p = ∞` (as `(∞).toReal = 0` and `a ^ 0 = 1`). -/
def pw (p : ℝ≥0∞) (a : ℝ) : ℝ := a ^ (1 / p.toReal)

/-- The finite section norm `‖(f N, f (N+1), …, f (N+K-1))‖_p`. -/
def secNorm (p : ℝ≥0∞) (f : ℕ → ℝ) (N K : ℕ) : ℝ :=
  ‖(WithLp.toLp p (fun i : Fin K => f (N + i)) : PiLp p (fun _ : Fin K => ℝ))‖

/-- `ν`: the weight, in the auxiliary norm of level `m ≥ N`, of the part read by the repeated
last slot down to level `N` (manuscript l. 506–510, 1021–1024). -/
def nuW (α : ℕ → ℝ) (N m : ℕ) : ℝ := ∏ i ∈ Finset.Ico N m, (1 - α i)

/-- `μ`: the weight of the coordinates read at step `m` (new level `m + 1`) by group `N`
(l. 521–523, 1024). -/
def muW (α : ℕ → ℝ) (N m : ℕ) : ℝ := nuW α N m * α m

/-- `κ`: the total weight read by group `N` on its active steps `N ≤ m ≤ 2N`. -/
def kapW (α : ℕ → ℝ) (N : ℕ) : ℝ := ∑ m ∈ Finset.Icc N (2 * N), muW α N m

/-- `λ = μ / κ`: the averaging weights of group `N`. -/
def lamW (α : ℕ → ℝ) (N m : ℕ) : ℝ := muW α N m / kapW α N

/-- The cutoff `φ`: `0` on `(-∞, 1/2]`, `1` on `[1, ∞)`, linear in between (Lipschitz `2`). -/
def cutoff (s : ℝ) : ℝ := max 0 (min 1 (2 * s - 1))

/-- **The certificate of the weights.** The properties of `(p, α, ω)` used by the limit
argument (`SeqRecord.isTransitive`). Indices: `a m = ‖x_m‖_Y` is the auxiliary norm of the
truncation at level `m`, and `δ m = ‖u - v‖_Y` is the difference created at step `m`, where
`x_{m+1} = (u, c, v)`; then `(D1) pw p (1 - α m) * a m ≤ a (m+1)` (keep the last slot),
`(D2) a m - α m * δ m ≤ a (m+1)` (power mean), `ω δ ∈ ℓ^p` and `ω δ → 0`
(`SeqTower.memℓp_diff`, `SeqTower.tendsto_diff`).

* `detect`: (D1), (D2), `ω δ ∈ ℓ^p`, `ω δ → 0` and one positive `a j` force
  `liminf a > 0` (manuscript l. 474–494 for `ℓ^p`, l. 995–1015 for `ℓ^1`, l. 944–947 for `c₀`);
* `kap_lower`: the groups read a total weight bounded below, so the Lipschitz constants
  `C_b = 2 κ^{-1/p} ‖b‖_Y + ∑ ε` of a fixed target are uniform (l. 594–605, 1074–1083);
* `target`: the averaged target error `‖(λ_m ω_m)_{N ≤ m ≤ 2N}‖_p → 0`
  (l. 536–540, 1046, 958);
* `read`: the cutoff loss `∑_{m=N}^{2N} λ_m ν_m^{-1/p} δ_m → 0` (l. 1033–1046; for `ℓ^p` and
  `c₀` it follows from `δ → 0`, as `λ` are convex weights and `ν ≥ 1/2` on the group). -/
structure SeqWeights (p : ℝ≥0∞) (α ω : ℕ → ℝ) : Prop where
  α_pos : ∀ m, 0 < α m
  α_lt_one : ∀ m, α m < 1
  ω_pos : ∀ m, 0 < ω m
  detect : ∀ a δ : ℕ → ℝ, (∀ m, 0 ≤ a m) → (∀ m, 0 ≤ δ m) →
    (∀ m, pw p (1 - α m) * a m ≤ a (m + 1)) → (∀ m, a m - α m * δ m ≤ a (m + 1)) →
    Memℓp (fun m => ω m * δ m) p → Tendsto (fun m => ω m * δ m) atTop (𝓝 0) →
    (∃ j, 0 < a j) → ∃ c > 0, ∀ᶠ m in atTop, c ≤ a m
  kap_lower : ∃ κ₀ > 0, ∀ N, κ₀ ≤ kapW α N
  target : Tendsto (fun N => secNorm p (fun m => lamW α N m * ω m) N (N + 1)) atTop (𝓝 0)
  read : ∀ δ : ℕ → ℝ, (∀ m, 0 ≤ δ m) → Memℓp (fun m => ω m * δ m) p →
    Tendsto (fun m => ω m * δ m) atTop (𝓝 0) →
    Tendsto (fun N => ∑ m ∈ Finset.Icc N (2 * N), lamW α N m * pw p (nuW α N m)⁻¹ * δ m)
      atTop (𝓝 0)

/-! ### `pcomb` -/

section pcomb

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-! Auxiliary facts on the norm of `ℓ^p(ι)` for real vectors. -/

private theorem toReal_pos_of_ne_top (hp : p ≠ ⊤) : 0 < p.toReal :=
  ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hp

/-- The norm of `ℓ^p(ι)` on real vectors for `p < ∞`. -/
private theorem norm_toLp_eq_rpow {ι : Type*} [Fintype ι] (hp : p ≠ ⊤) (f : ι → ℝ) :
    ‖(WithLp.toLp p f : PiLp p (fun _ : ι => ℝ))‖ =
      (∑ i, |f i| ^ p.toReal) ^ (1 / p.toReal) := by
  rw [PiLp.norm_eq_sum (toReal_pos_of_ne_top hp)]
  simp only [Real.norm_eq_abs]

private theorem abs_le_norm_toLp {ι : Type*} [Fintype ι] (f : ι → ℝ) (i : ι) :
    |f i| ≤ ‖(WithLp.toLp p f : PiLp p (fun _ : ι => ℝ))‖ := by
  simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (WithLp.toLp p f) i

/-- For `p = ∞` the norm is at most `M` as soon as every entry is. -/
private theorem norm_toLp_top_le {ι : Type*} [Fintype ι] {f : ι → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ i, |f i| ≤ M) : ‖(WithLp.toLp ⊤ f : PiLp ⊤ (fun _ : ι => ℝ))‖ ≤ M := by
  rw [PiLp.norm_toLp]
  exact (pi_norm_le_iff_of_nonneg hM).2 fun i => by simpa [Real.norm_eq_abs] using h i

/-- The norm of `ℓ^p(ι)` is monotone in the moduli of the entries. -/
private theorem norm_toLp_mono {ι : Type*} [Fintype ι] {f g : ι → ℝ} (h : ∀ i, |f i| ≤ |g i|) :
    ‖(WithLp.toLp p f : PiLp p (fun _ : ι => ℝ))‖ ≤
      ‖(WithLp.toLp p g : PiLp p (fun _ : ι => ℝ))‖ := by
  rcases eq_or_ne p ⊤ with rfl | hp
  · exact norm_toLp_top_le (norm_nonneg _) fun i => (h i).trans (abs_le_norm_toLp g i)
  · have hP := toReal_pos_of_ne_top hp
    rw [norm_toLp_eq_rpow hp, norm_toLp_eq_rpow hp]
    exact Real.rpow_le_rpow (by positivity)
      (Finset.sum_le_sum fun i _ => Real.rpow_le_rpow (abs_nonneg _) (h i) hP.le) (by positivity)

/-- `pcomb` for `p < ∞`. -/
private theorem pcomb_eq_rpow (hp : p ≠ ⊤) (a b c : ℝ) :
    pcomb p a b c = (|a| ^ p.toReal + |b| ^ p.toReal + |c| ^ p.toReal) ^ (1 / p.toReal) := by
  rw [pcomb, norm_toLp_eq_rpow hp, Fin.sum_univ_three]
  rfl

private theorem norm_toLp_pi_single (i : Fin 3) (a : ℝ) (v : Fin 3 → ℝ) (hv : v = Pi.single i a) :
    ‖(WithLp.toLp p v : PiLp p (fun _ : Fin 3 => ℝ))‖ = |a| := by
  rw [hv, PiLp.toLp_single, PiLp.norm_single, Real.norm_eq_abs]

/-- `pw p a ^ p = a` for `p < ∞`. -/
private theorem pw_rpow (hp : p ≠ ⊤) {a : ℝ} (ha : 0 ≤ a) : pw p a ^ p.toReal = a := by
  rw [pw, one_div, Real.rpow_inv_rpow ha (toReal_pos_of_ne_top hp).ne']

theorem pcomb_nonneg (a b c : ℝ) : 0 ≤ pcomb p a b c := norm_nonneg _

theorem pcomb_zero : pcomb p 0 0 0 = 0 := by
  simp [pcomb]

/-- `pcomb p a 0 0 = |a|`, and similarly for the other two places. -/
theorem pcomb_left (a : ℝ) : pcomb p a 0 0 = |a| :=
  norm_toLp_pi_single 0 a _ (by ext i; fin_cases i <;> simp)

theorem pcomb_mid (b : ℝ) : pcomb p 0 b 0 = |b| :=
  norm_toLp_pi_single 1 b _ (by ext i; fin_cases i <;> simp)

theorem pcomb_right (c : ℝ) : pcomb p 0 0 c = |c| :=
  norm_toLp_pi_single 2 c _ (by ext i; fin_cases i <;> simp)

theorem abs_le_pcomb_left (a b c : ℝ) : |a| ≤ pcomb p a b c :=
  abs_le_norm_toLp ![a, b, c] 0

theorem abs_le_pcomb_mid (a b c : ℝ) : |b| ≤ pcomb p a b c :=
  abs_le_norm_toLp ![a, b, c] 1

theorem abs_le_pcomb_right (a b c : ℝ) : |c| ≤ pcomb p a b c :=
  abs_le_norm_toLp ![a, b, c] 2

/-- `pcomb ∞ a b c = max |a| (max |b| |c|)`. -/
private theorem pcomb_top (a b c : ℝ) : pcomb ⊤ a b c = max |a| (max |b| |c|) := by
  refine le_antisymm (norm_toLp_top_le (by positivity) fun i => ?_)
    (max_le (abs_le_pcomb_left a b c) (max_le (abs_le_pcomb_mid a b c)
      (abs_le_pcomb_right a b c)))
  fin_cases i <;> simp

/-- Monotonicity in the moduli of the three entries. -/
theorem pcomb_le_pcomb {a b c a' b' c' : ℝ} (ha : |a| ≤ |a'|) (hb : |b| ≤ |b'|)
    (hc : |c| ≤ |c'|) : pcomb p a b c ≤ pcomb p a' b' c' :=
  norm_toLp_mono fun i => by fin_cases i <;> simpa

/-- Minkowski's inequality. -/
theorem pcomb_add_le (a b c a' b' c' : ℝ) :
    pcomb p (a + a') (b + b') (c + c') ≤ pcomb p a b c + pcomb p a' b' c' := by
  have h : ![a + a', b + b', c + c'] = ![a, b, c] + ![a', b', c'] := by
    ext i; fin_cases i <;> rfl
  rw [pcomb, h, WithLp.toLp_add]
  exact norm_add_le _ _

theorem pcomb_smul {r : ℝ} (hr : 0 ≤ r) (a b c : ℝ) :
    pcomb p (r * a) (r * b) (r * c) = r * pcomb p a b c := by
  have h : ![r * a, r * b, r * c] = r • ![a, b, c] := by
    ext i; fin_cases i <;> simp
  rw [pcomb, pcomb, h, WithLp.toLp_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg hr]

/-- The norm identity behind `J v = (v, 0, v)` being isometric for the auxiliary norm. -/
theorem pcomb_pw_self {a s : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hs : 0 ≤ s) :
    pcomb p (pw p a * s) (pw p (1 - a) * s) 0 = s := by
  rcases eq_or_ne p ⊤ with rfl | hp
  · simp [pw, pcomb_top, abs_of_nonneg hs, hs]
  · have hP := toReal_pos_of_ne_top hp
    have h1a : 0 ≤ 1 - a := sub_nonneg.2 ha1
    have hpa : 0 ≤ pw p a := Real.rpow_nonneg ha0 _
    have hpa' : 0 ≤ pw p (1 - a) := Real.rpow_nonneg h1a _
    rw [pcomb_eq_rpow hp, abs_zero, Real.zero_rpow hP.ne', add_zero,
      abs_of_nonneg (mul_nonneg hpa hs), abs_of_nonneg (mul_nonneg hpa' hs),
      Real.mul_rpow hpa hs, Real.mul_rpow hpa' hs,
      pw_rpow hp ha0, pw_rpow hp h1a, ← add_mul, add_sub_cancel, one_mul,
      ← Real.rpow_mul hs, mul_one_div_cancel hP.ne', Real.rpow_one]

/-- The power mean inequality behind (D2) (manuscript l. 482–485, 1001): the convex combination
`a s + (1 - a) s'` is at most `‖(a^{1/p} s, (1-a)^{1/p} s', c)‖_p`. -/
theorem add_le_pcomb_pw {a s s' : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hs : 0 ≤ s) (hs' : 0 ≤ s')
    (c : ℝ) : a * s + (1 - a) * s' ≤ pcomb p (pw p a * s) (pw p (1 - a) * s') c := by
  have h1a : 0 ≤ 1 - a := sub_nonneg.2 ha1
  rcases eq_or_ne p ⊤ with rfl | hp
  · simp only [pw, ENNReal.toReal_top, div_zero, Real.rpow_zero, one_mul, pcomb_top,
      abs_of_nonneg hs, abs_of_nonneg hs']
    calc a * s + (1 - a) * s' ≤ a * max s s' + (1 - a) * max s s' := by
          gcongr
          · exact le_max_left _ _
          · exact le_max_right _ _
      _ = max s s' := by ring
      _ ≤ max s (max s' |c|) := max_le_max le_rfl (le_max_left _ _)
  · have hP := toReal_pos_of_ne_top hp
    have hP1 : 1 ≤ p.toReal := by
      simpa using ENNReal.toReal_mono hp (Fact.out : 1 ≤ p)
    have hconv := (convexOn_rpow hP1).2 (Set.mem_Ici.2 hs) (Set.mem_Ici.2 hs') ha0 h1a
      (by ring)
    simp only [smul_eq_mul] at hconv
    have hx : 0 ≤ a * s + (1 - a) * s' := by positivity
    calc a * s + (1 - a) * s' = ((a * s + (1 - a) * s') ^ p.toReal) ^ (1 / p.toReal) := by
          rw [← Real.rpow_mul hx, mul_one_div_cancel hP.ne', Real.rpow_one]
      _ ≤ (a * s ^ p.toReal + (1 - a) * s' ^ p.toReal) ^ (1 / p.toReal) :=
          Real.rpow_le_rpow (Real.rpow_nonneg hx _) hconv (by positivity)
      _ ≤ (a * s ^ p.toReal + (1 - a) * s' ^ p.toReal + |c| ^ p.toReal) ^ (1 / p.toReal) := by
          refine Real.rpow_le_rpow (by positivity) ?_ (by positivity)
          exact le_add_of_nonneg_right (by positivity)
      _ = pcomb p (pw p a * s) (pw p (1 - a) * s') c := by
          have hpa : 0 ≤ pw p a := Real.rpow_nonneg ha0 _
          have hpa' : 0 ≤ pw p (1 - a) := Real.rpow_nonneg h1a _
          rw [pcomb_eq_rpow hp, abs_of_nonneg (mul_nonneg hpa hs),
            abs_of_nonneg (mul_nonneg hpa' hs'), Real.mul_rpow hpa hs, Real.mul_rpow hpa' hs',
            pw_rpow hp ha0, pw_rpow hp h1a]

private theorem secNorm_nonneg (f : ℕ → ℝ) (N K : ℕ) : 0 ≤ secNorm p f N K := norm_nonneg _

/-- The finite section norms grow by one `p`-combination step. -/
theorem secNorm_succ (f : ℕ → ℝ) (N K : ℕ) :
    secNorm p f N (K + 1) = pcomb p (secNorm p f N K) (f (N + K)) 0 := by
  rcases eq_or_ne p ⊤ with rfl | hp
  · rw [pcomb_top, abs_zero, abs_of_nonneg (secNorm_nonneg f N K)]
    refine le_antisymm (norm_toLp_top_le (by positivity) fun i => ?_)
      (max_le (norm_toLp_top_le (secNorm_nonneg f N (K + 1)) fun i => ?_)
        (max_le ?_ (secNorm_nonneg f N (K + 1))))
    · refine Fin.lastCases ?_ (fun j => ?_) i
      · simp
      · exact le_max_of_le_left (abs_le_norm_toLp (p := ⊤) (fun i : Fin K => f (N + i)) j)
    · exact abs_le_norm_toLp (p := ⊤) (fun i : Fin (K + 1) => f (N + i)) i.castSucc
    · exact abs_le_norm_toLp (p := ⊤) (fun i : Fin (K + 1) => f (N + i)) (Fin.last K)
  · have hP := toReal_pos_of_ne_top hp
    rw [pcomb_eq_rpow hp, abs_zero, Real.zero_rpow hP.ne', add_zero,
      abs_of_nonneg (secNorm_nonneg f N K), secNorm, secNorm, norm_toLp_eq_rpow hp,
      norm_toLp_eq_rpow hp, Fin.sum_univ_castSucc, ← Real.rpow_mul (by positivity),
      one_div_mul_cancel hP.ne', Real.rpow_one]
    simp

theorem secNorm_mono {f g : ℕ → ℝ} (h : ∀ m, |f m| ≤ |g m|) (N K : ℕ) :
    secNorm p f N K ≤ secNorm p g N K :=
  norm_toLp_mono fun i => h (N + i)

/-- Tails of sequences in `ℓ^p` tending to `0` have small section norms (for `p < ∞` from
`Memℓp`, for `p = ∞` from the convergence to `0`). -/
theorem exists_secNorm_le {f : ℕ → ℝ} (hf : Memℓp f p) (hf0 : Tendsto f atTop (𝓝 0)) {ε : ℝ}
    (hε : 0 < ε) : ∃ N₀, ∀ N, N₀ ≤ N → ∀ K, secNorm p f N K ≤ ε := by
  rcases eq_or_ne p ⊤ with rfl | hp
  · obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.1 hf0 ε hε
    refine ⟨N₀, fun N hN K => norm_toLp_top_le hε.le fun i => ?_⟩
    have := hN₀ (N + i) (by omega)
    rw [Real.dist_eq, sub_zero] at this
    exact this.le
  · have hP := toReal_pos_of_ne_top hp
    have hs : Summable fun m => |f m| ^ p.toReal := by
      simpa [Real.norm_eq_abs] using (memℓp_gen_iff hP).1 hf
    have ht := tendsto_sum_nat_add fun m => |f m| ^ p.toReal
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.1
      (ht.eventually (gt_mem_nhds (Real.rpow_pos_of_pos hε p.toReal)))
    refine ⟨N₀, fun N hN K => ?_⟩
    have hsum : ∑ i : Fin K, |f (N + i)| ^ p.toReal ≤ ε ^ p.toReal := by
      calc ∑ i : Fin K, |f (N + i)| ^ p.toReal
          = ∑ k ∈ Finset.range K, |f (k + N)| ^ p.toReal := by
            rw [Fin.sum_univ_eq_sum_range (fun k => |f (N + k)| ^ p.toReal)]
            simp only [add_comm N]
        _ ≤ ∑' k, |f (k + N)| ^ p.toReal :=
            Summable.sum_le_tsum _ (fun _ _ => by positivity) ((summable_nat_add_iff N).2 hs)
        _ ≤ ε ^ p.toReal := (hN₀ N hN).le
    rw [secNorm, norm_toLp_eq_rpow hp]
    calc (∑ i : Fin K, |f (N + ↑i)| ^ p.toReal) ^ (1 / p.toReal)
        ≤ (ε ^ p.toReal) ^ (1 / p.toReal) :=
          Real.rpow_le_rpow (by positivity) hsum (by positivity)
      _ = ε := by rw [← Real.rpow_mul hε.le, mul_one_div_cancel hP.ne', Real.rpow_one]

end pcomb

/-! ### `pw` -/

theorem pw_top (a : ℝ) : pw ⊤ a = 1 := by
  simp [pw]

theorem pw_nonneg (p : ℝ≥0∞) {a : ℝ} (ha : 0 ≤ a) : 0 ≤ pw p a :=
  Real.rpow_nonneg ha _

theorem pw_pos (p : ℝ≥0∞) {a : ℝ} (ha : 0 < a) : 0 < pw p a :=
  Real.rpow_pos_of_pos ha _

theorem pw_le_one (p : ℝ≥0∞) {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) : pw p a ≤ 1 :=
  Real.rpow_le_one ha0 ha1 (by positivity)

theorem pw_mul (p : ℝ≥0∞) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : pw p (a * b) = pw p a * pw p b :=
  Real.mul_rpow ha hb

/-! ### The group weights -/

section weights

variable {α : ℕ → ℝ}

theorem nuW_self (α : ℕ → ℝ) (N : ℕ) : nuW α N N = 1 := by
  simp [nuW]

theorem nuW_succ (α : ℕ → ℝ) {N m : ℕ} (h : N ≤ m) :
    nuW α N (m + 1) = nuW α N m * (1 - α m) := by
  rw [nuW, nuW, Finset.prod_Ico_succ_top h]

theorem nuW_pos (hα : ∀ m, α m < 1) (N m : ℕ) : 0 < nuW α N m :=
  Finset.prod_pos fun i _ => sub_pos.2 (hα i)

theorem nuW_le_one (hα0 : ∀ m, 0 ≤ α m) (hα1 : ∀ m, α m ≤ 1) (N m : ℕ) : nuW α N m ≤ 1 :=
  Finset.prod_le_one₀ (fun i _ => sub_nonneg.2 (hα1 i)) fun i _ => by linarith [hα0 i]

/-- `μ_m = ν_m - ν_{m+1}`. -/
theorem muW_eq_sub (α : ℕ → ℝ) {N m : ℕ} (h : N ≤ m) :
    muW α N m = nuW α N m - nuW α N (m + 1) := by
  rw [muW, nuW_succ α h]
  ring

/-- `κ_N = 1 - ν_{2N+1}` (telescoping). -/
theorem kapW_eq (α : ℕ → ℝ) (N : ℕ) : kapW α N = 1 - nuW α N (2 * N + 1) := by
  rw [kapW, ← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range,
    show 2 * N + 1 - N = N + 1 by omega,
    Finset.sum_congr rfl fun k _ => muW_eq_sub α (Nat.le_add_right N k)]
  have h := Finset.sum_range_sub' (fun k => nuW α N (N + k)) (N + 1)
  simp only [add_zero, nuW_self] at h
  rw [show 2 * N + 1 = N + (N + 1) by ring, ← h]
  rfl

theorem kapW_pos (hα0 : ∀ m, 0 < α m) (hα1 : ∀ m, α m < 1) (N : ℕ) : 0 < kapW α N :=
  Finset.sum_pos (fun m _ => mul_pos (nuW_pos hα1 N m) (hα0 m))
    ⟨N, Finset.mem_Icc.2 ⟨le_rfl, by omega⟩⟩

theorem lamW_nonneg (hα0 : ∀ m, 0 < α m) (hα1 : ∀ m, α m < 1) (N m : ℕ) : 0 ≤ lamW α N m :=
  div_nonneg (mul_nonneg (nuW_pos hα1 N m).le (hα0 m).le) (kapW_pos hα0 hα1 N).le

/-- The averaging weights of a group are convex weights. -/
theorem sum_lamW (hα0 : ∀ m, 0 < α m) (hα1 : ∀ m, α m < 1) (N : ℕ) :
    ∑ m ∈ Finset.Icc N (2 * N), lamW α N m = 1 := by
  simp only [lamW]
  rw [← Finset.sum_div, ← kapW, div_self (kapW_pos hα0 hα1 N).ne']

end weights

/-! ### The cutoff -/

theorem cutoff_nonneg (s : ℝ) : 0 ≤ cutoff s := le_max_left _ _

theorem cutoff_le_one (s : ℝ) : cutoff s ≤ 1 := max_le zero_le_one (min_le_left _ _)

theorem cutoff_eq_one {s : ℝ} (hs : 1 ≤ s) : cutoff s = 1 := by
  rw [cutoff, min_eq_left (by linarith), max_eq_right zero_le_one]

theorem cutoff_eq_zero {s : ℝ} (hs : s ≤ 1 / 2) : cutoff s = 0 := by
  rw [cutoff, max_eq_left (min_le_of_right_le (by linarith))]

theorem lipschitzWith_cutoff : LipschitzWith 2 cutoff := by
  have h : LipschitzWith 2 fun s : ℝ => 2 * s - 1 := LipschitzWith.of_dist_le_mul fun x y => by
    rw [Real.dist_eq, Real.dist_eq, NNReal.coe_ofNat, show 2 * x - 1 - (2 * y - 1) = 2 * (x - y)
      by ring, abs_mul, abs_two]
  exact (h.const_min 1).const_max 0

theorem abs_cutoff_sub_le (s s' : ℝ) : |cutoff s - cutoff s'| ≤ 2 * |s - s'| := by
  have := lipschitzWith_cutoff.dist_le_mul s s'
  simpa [Real.dist_eq] using this

end TransitiveOperators
