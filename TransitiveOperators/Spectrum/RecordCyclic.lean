module

public import TransitiveOperators.Spectrum.RecordTest
public import TransitiveOperators.Spectrum.RecordLimit
public import TransitiveOperators.Basic.Transitive

/-!
# Cyclicity of the limit operator of a record

Let `R m` be reference operators of a record `𝔯` and `T = lim R m` (`RecordLimit.lean`). For
a unit vector `b` of level `n` let `F̂` be a `2`-Lipschitz extension of the iterated targets
`iterDmap (n + 1) (target b)`.

* *Step 1* (`exists_near_cyclicSubspace`): `F̂ x` lies within `ε n ‖x‖` of the cyclic subspace
  `W_x(T)`, for every `x`. Approximate `x` by a vector `y = ι m z` of a level `m > n`, take the
  polynomial `f` of the test at `z` and replace it by `g` (field `mod`). Then `g(R m)` extends
  `iterDiag (g ∘ V) m (g (t m))`, so `‖g(R m)‖ ≤ max (3 Mbd n) 1` and
  `g(R m) y = ι m (f(t m) z)`, while `‖g(T) - g(R m)‖ ≤ lipConst g (bound + 1) ‖T - R m‖ ≤ γ m`.
  Hence `‖g(T) x - F̂ x‖ ≤ ε n ‖x‖ + (ε n + 3 Mbd n + 4) ‖x - y‖`, and `g(T) x ∈ W_x(T)`.
* *Step 2* (`targetExt_apply`, `sum_targetExt_apply`): at finite levels
  `F̂_{n,b} (ι n z) = ‖z‖ (ι n b + ι (n + 1) (sgn b))`, and along a fixed vector `a = ι n (b n)`
  the sign vectors add up to `ι (N + K) (sgnSum N (b N) K)`, of norm `ψ_K(0)^{1/p}`
  (`norm_sgnSum`). So the Cesàro means `K⁻¹ Σ_{j<K} F̂_{N+j}(x)` are within `3 ‖x - y‖` of
  `‖x‖ a` for large `K`, while each of them is within `ε N ‖x‖` of `W_x(T)`.
* *Conclusion* (`ι_mem_cyclicSubspace`, `isTransitive`): `‖x‖ a ∈ W_x(T)` for `x ≠ 0` and
  every finite-level unit vector `a`; the levels are dense, so `W_x(T) = X` and `T` is
  transitive.
-/

@[expose] public section

noncomputable section

open Filter Topology Polynomial
open scoped ENNReal NNReal

namespace TransitiveOperators

namespace SpecRecord

open TowerEmbedding

variable {p : ℝ≥0∞} {K : Set ℂ} (𝔯 : SpecRecord p K)
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

/-- The average of `k ≥ 1` vectors of norm at most `c` has norm at most `c`. -/
theorem norm_avg_le {k : ℕ} (hk : 0 < k) {u : ℕ → X} {c : ℝ} (hu : ∀ j < k, ‖u j‖ ≤ c) :
    ‖(k : ℂ)⁻¹ • ∑ j ∈ Finset.range k, u j‖ ≤ c := by
  have hk' : (0 : ℝ) < k := Nat.cast_pos.2 hk
  rw [norm_smul, norm_inv, Complex.norm_natCast, inv_mul_le_iff₀ hk']
  calc ‖∑ j ∈ Finset.range k, u j‖ ≤ ∑ j ∈ Finset.range k, ‖u j‖ := norm_sum_le _ _
    _ ≤ ∑ _j ∈ Finset.range k, c := Finset.sum_le_sum fun j hj => hu j (Finset.mem_range.1 hj)
    _ = k * c := by simp

/-- Extensions of the iterated targets of a unit vector exist. -/
theorem exists_targetExt [CompleteSpace X] (𝔈 : TowerEmbedding 𝔯.J X) (n : ℕ) {b : 𝔯.E n}
    (hb : ‖b‖ = 1) :
    ∃ F : X → X, LipschitzWith 2 F ∧
      𝔈.Extends (n + 1) (𝔯.iterDmap (n + 1) ((𝔯.step n).target b)) F := by
  have hL : LipschitzWith 2 ((𝔯.step n).target b) := by
    have h := (𝔯.step n).lipschitzWith_target b
    have hb' : ‖b‖₊ = 1 := by
      ext
      simpa using hb
    rwa [hb', mul_one] at h
  exact 𝔈.exists_lipschitzWith_extends (𝔯.isCompat_iterDmap ((𝔯.step n).posHom_target b))
    fun m hm => 𝔯.lipschitzWith_iterDmap hL m hm

variable {𝔈 : TowerEmbedding 𝔯.J X}

/-- At its first level, an extension of the iterated targets of `b` maps `ι n z` to
`‖z‖ (ι n b + ι (n + 1) (sgn b))`. -/
theorem targetExt_apply {n : ℕ} {b : 𝔯.E n} {F : X → X}
    (hF : 𝔈.Extends (n + 1) (𝔯.iterDmap (n + 1) ((𝔯.step n).target b)) F) (z : 𝔯.E n) :
    F (𝔈.ι n z) = (‖z‖ : ℂ) • (𝔈.ι n b + 𝔈.ι (n + 1) ((𝔯.step n).sgn b)) := by
  rw [← 𝔈.ι_J n z, hF (n + 1) le_rfl, 𝔯.iterDmap_self,
    show 𝔯.J n z = (𝔯.step n).J z from rfl, OrdStep.target_J, map_smul, map_add,
    show (𝔯.step n).J b = 𝔯.J n b from rfl, 𝔈.ι_J]

/-- The sign vectors along a fixed vector `a = ι n (b n)` add up to `sgnSum`. -/
theorem sum_ι_sgn {N : ℕ} {a : X} {b : ∀ n, 𝔯.E n} (hb : ∀ n, N ≤ n → 𝔈.ι n (b n) = a)
    (k : ℕ) :
    ∑ j ∈ Finset.range k, 𝔈.ι (N + j + 1) ((𝔯.step (N + j)).sgn (b (N + j))) =
      𝔈.ι (N + k) (𝔯.sgnSum N (b N) k) := by
  induction k with
  | zero => exact (map_zero (𝔈.ι (N + 0))).symm
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    have hJ : Jpow 𝔯.J N k (b N) = b (N + k) := by
      apply (𝔈.ι (N + k)).injective
      rw [𝔈.ι_Jpow, hb N le_rfl, hb (N + k) (Nat.le_add_right N k)]
    show _ = 𝔈.ι (N + k + 1) (𝔯.J (N + k) (𝔯.sgnSum N (b N) k) +
      (𝔯.step (N + k)).sgn (Jpow 𝔯.J N k (b N)))
    rw [map_add, 𝔈.ι_J, hJ]

/-- `‖sgnSum N b k‖ = ψ_k(0)^{1/p}` for a unit vector `b`. -/
theorem norm_sgnSum {N : ℕ} {b : 𝔯.E N} (hb : ‖b‖ = 1) (k : ℕ) :
    ‖𝔯.sgnSum N b k‖ = cesaroPsi p.toReal k 0 ^ (1 / p.toReal) := by
  have hp := (𝔯.step 0).zero_lt_toReal
  have h := 𝔯.norm_smul_Jpow_add_sgnSum N b k 0
  simp only [Complex.ofReal_zero, zero_smul, zero_add, hb, Real.one_rpow, one_mul] at h
  rw [← h, ← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hp.ne', Real.rpow_one]

/-- The sums of the extensions of the target families along `a` at a vector of level `N`. -/
theorem sum_targetExt_apply {N : ℕ} {a : X} {b : ∀ n, 𝔯.E n}
    (hb : ∀ n, N ≤ n → 𝔈.ι n (b n) = a) {F : ℕ → X → X}
    (hF : ∀ n, N ≤ n →
      𝔈.Extends (n + 1) (𝔯.iterDmap (n + 1) ((𝔯.step n).target (b n))) (F n))
    (z : 𝔯.E N) (k : ℕ) :
    ∑ j ∈ Finset.range k, F (N + j) (𝔈.ι N z) =
      (‖z‖ : ℂ) • ((k : ℂ) • a + 𝔈.ι (N + k) (𝔯.sgnSum N (b N) k)) := by
  have hterm : ∀ j, F (N + j) (𝔈.ι N z) =
      (‖z‖ : ℂ) • (a + 𝔈.ι (N + j + 1) ((𝔯.step (N + j)).sgn (b (N + j)))) := by
    intro j
    rw [← 𝔈.ι_Jpow N j z, 𝔯.targetExt_apply (hF (N + j) (Nat.le_add_right N j)),
      LinearIsometry.norm_map, hb (N + j) (Nat.le_add_right N j)]
  simp only [hterm, ← Finset.smul_sum, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_range]
  rw [𝔯.sum_ι_sgn hb k, ← Nat.cast_smul_eq_nsmul ℂ]

variable {R : ℕ → X →L[ℂ] X} (hR : ∀ m, 𝔈.ExtendsOp m (𝔯.iterDiag 𝔯.V m (𝔯.t m)) (R m))
  {T : X →L[ℂ] X} (hT : Tendsto R atTop (𝓝 T))
include hR hT

/-- **Step 1.** An extension `F̂` of the iterated targets of a unit vector of level `n` moves
every `x` to within `ε n ‖x‖` of the cyclic subspace `W_x(T)`. -/
theorem exists_near_cyclicSubspace {n : ℕ} {b : 𝔯.E n} (hb : ‖b‖ = 1) {F : X → X}
    (hFL : LipschitzWith 2 F)
    (hF : 𝔈.Extends (n + 1) (𝔯.iterDmap (n + 1) ((𝔯.step n).target b)) F) (x : X) {δ : ℝ}
    (hδ : 0 < δ) : ∃ w ∈ cyclicSubspace T x, ‖F x - w‖ < 𝔯.ε n * ‖x‖ + δ := by
  have hMb := 𝔯.Mbd_nonneg hb
  have hε := 𝔯.ε_pos n
  have hLpos : 0 < 𝔯.ε n + 3 * 𝔯.Mbd n + 4 := by linarith
  obtain ⟨y₀, hy₀, hxy₀⟩ := 𝔈.dense.exists_dist_lt x (div_pos hδ hLpos)
  obtain ⟨m₀, z₀, rfl⟩ := Set.mem_iUnion.1 hy₀
  obtain ⟨m, hm_def⟩ : ∃ m, m = m₀ + n + 1 := ⟨_, rfl⟩
  obtain ⟨z, hz⟩ := 𝔈.range_ι_mono (show m₀ ≤ m by omega) ⟨z₀, rfl⟩
  have hnm : n < m := by omega
  obtain ⟨f, hf0, hfn, hfz⟩ := 𝔯.exists_aeval_approx n m hnm b hb z
  obtain ⟨g, -, hgf, hgV, hglip⟩ := 𝔯.mod m f hf0 ⟨n, hnm, hfn⟩
  -- `g(R m)` extends `iterDiag (g ∘ V) m (g (t m))`
  have hgR : 𝔈.ExtendsOp m (𝔯.iterDiag (fun k => aeval (𝔯.V k) g) m (aeval (𝔯.t m) g))
      (aeval (R m) g) :=
    ExtendsOp.congr 𝔈 (ExtendsOp.aeval 𝔈 (hR m) g)
      fun k hk => (𝔯.aeval_iterDiag 𝔯.V (𝔯.t m) g k hk).symm
  have hgRnorm : ‖aeval (R m) g‖ ≤ max (3 * 𝔯.Mbd n) 1 :=
    ExtendsOp.norm_le 𝔈 hgR fun k hk => 𝔯.norm_iterDiag_le _ _
      (by rw [hgf]; exact hfn.trans (le_max_left _ _))
      (fun k hk => (hgV k hk).trans (le_max_right _ _)) k hk
  have hgRy : aeval (R m) g (𝔈.ι m z) = 𝔈.ι m (aeval (𝔯.t m) f z) := by
    rw [hgR m le_rfl z, 𝔯.iterDiag_self, hgf]
  have hFy : F (𝔈.ι m z) = 𝔈.ι m (𝔯.iterDmap (n + 1) ((𝔯.step n).target b) m z) :=
    hF m (by omega) z
  -- `g(T)` is close to `g(R m)`
  have hTR := 𝔯.norm_sub_R_le_mul hR hT m
  have hTR1 := 𝔯.norm_sub_R_le hR hT m
  have h12 : (1 / 2 : ℝ) ^ (m + 1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hRnorm : ‖R m‖ ≤ 𝔯.bound + 1 := by linarith [𝔯.norm_R_le hR m]
  have hTnorm : ‖T‖ ≤ 𝔯.bound + 1 := by
    have := norm_le_insert' T (R m)
    linarith [𝔯.norm_R_le hR m]
  have hlip0 : 0 ≤ lipConst g (𝔯.bound + 1) := lipConst_nonneg g (by linarith [𝔯.bound_nonneg])
  have hgTR : ‖aeval T g - aeval (R m) g‖ ≤ 𝔯.γ m := by
    refine (norm_aeval_sub_aeval_le g hTnorm hRnorm).trans (le_trans ?_ hglip)
    refine mul_le_mul_of_nonneg_left (hTR.trans ?_) hlip0
    have := 𝔯.r_pos m
    nlinarith
  have hγε : 𝔯.γ m ≤ 𝔯.ε n / 2 := 𝔯.γ_le m n hnm
  have hγ1 : 𝔯.γ m ≤ 1 := 𝔯.γ_le_one m
  have hgTnorm : ‖aeval T g‖ ≤ 3 * 𝔯.Mbd n + 2 := by
    have := norm_le_insert' (aeval T g) (aeval (R m) g)
    have : max (3 * 𝔯.Mbd n) 1 ≤ 3 * 𝔯.Mbd n + 1 := max_le (by linarith) (by linarith)
    linarith
  -- the estimate
  obtain ⟨y, hy_def⟩ : ∃ y, y = 𝔈.ι m z := ⟨_, rfl⟩
  have hxy : ‖x - y‖ < δ / (𝔯.ε n + 3 * 𝔯.Mbd n + 4) := by
    rw [hy_def, hz, ← dist_eq_norm]
    exact hxy₀
  have e1 : ‖F x - F y‖ ≤ 2 * ‖x - y‖ := by
    have := hFL.dist_le_mul x y
    rw [dist_eq_norm, dist_eq_norm] at this
    simpa using this
  have e2 : ‖F y - aeval (R m) g y‖ ≤ 𝔯.ε n / 2 * ‖y‖ := by
    rw [hy_def, hFy, hgRy, ← map_sub, LinearIsometry.norm_map, norm_sub_rev,
      LinearIsometry.norm_map]
    exact hfz
  have e3 : ‖aeval (R m) g y - aeval T g y‖ ≤ 𝔯.ε n / 2 * ‖y‖ := by
    rw [← sub_apply]
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    gcongr
    rw [norm_sub_rev]
    exact hgTR.trans hγε
  have e4 : ‖aeval T g y - aeval T g x‖ ≤ (3 * 𝔯.Mbd n + 2) * ‖x - y‖ := by
    rw [← map_sub]
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    rw [norm_sub_rev y x]
    gcongr
  have hy_le : ‖y‖ ≤ ‖x‖ + ‖x - y‖ := by
    have := norm_le_insert' y x
    rw [norm_sub_rev] at this
    exact this
  refine ⟨aeval T g x, aeval_mem_cyclicSubspace T x g, ?_⟩
  have hsplit : F x - aeval T g x = (F x - F y) + (F y - aeval (R m) g y) +
      (aeval (R m) g y - aeval T g y) + (aeval T g y - aeval T g x) := by abel
  have hfin : (𝔯.ε n + 3 * 𝔯.Mbd n + 4) * ‖x - y‖ < δ := by
    rwa [lt_div_iff₀ hLpos, mul_comm] at hxy
  calc ‖F x - aeval T g x‖
      ≤ ‖F x - F y‖ + ‖F y - aeval (R m) g y‖ + ‖aeval (R m) g y - aeval T g y‖ +
          ‖aeval T g y - aeval T g x‖ := by
        rw [hsplit]
        exact norm_add₄_le
    _ ≤ 2 * ‖x - y‖ + 𝔯.ε n / 2 * ‖y‖ + 𝔯.ε n / 2 * ‖y‖ + (3 * 𝔯.Mbd n + 2) * ‖x - y‖ := by
        gcongr
    _ ≤ 𝔯.ε n * ‖x‖ + (𝔯.ε n + 3 * 𝔯.Mbd n + 4) * ‖x - y‖ := by nlinarith
    _ < 𝔯.ε n * ‖x‖ + δ := by linarith

/-- **Conclusion.** For `x ≠ 0`, every unit vector of a level lies in `W_x(T)`: `‖x‖ a` is the
limit of Cesàro means of the vectors `F̂_n(x)`, each within `ε n ‖x‖` of `W_x(T)`. -/
theorem ι_mem_cyclicSubspace [CompleteSpace X] {x : X} (hx : x ≠ 0) {ℓ : ℕ} {b₀ : 𝔯.E ℓ}
    (hb₀ : ‖b₀‖ = 1) : 𝔈.ι ℓ b₀ ∈ cyclicSubspace T x := by
  obtain ⟨a, ha_def⟩ : ∃ a, a = 𝔈.ι ℓ b₀ := ⟨_, rfl⟩
  rw [← ha_def]
  have ha : ‖a‖ = 1 := by rw [ha_def, LinearIsometry.norm_map, hb₀]
  -- the vectors `b n` representing `a` at the levels `n ≥ ℓ`
  have hbex : ∀ n, ∃ c : 𝔯.E n, ℓ ≤ n → 𝔈.ι n c = a := by
    intro n
    by_cases h : ℓ ≤ n
    · obtain ⟨c, hc⟩ := 𝔈.range_ι_mono h ⟨b₀, ha_def.symm⟩
      exact ⟨c, fun _ => hc⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose b hb using hbex
  have hbn : ∀ n, ℓ ≤ n → ‖b n‖ = 1 := fun n hn => by
    rw [← LinearIsometry.norm_map (𝔈.ι n), hb n hn, ha]
  -- the extensions `F n` of the iterated targets of `b n`
  have hFex : ∀ n, ∃ F : X → X, ℓ ≤ n → LipschitzWith 2 F ∧
      𝔈.Extends (n + 1) (𝔯.iterDmap (n + 1) ((𝔯.step n).target (b n))) F := by
    intro n
    by_cases h : ℓ ≤ n
    · obtain ⟨F, hF⟩ := 𝔯.exists_targetExt 𝔈 n (hbn n h)
      exact ⟨F, fun _ => hF⟩
    · exact ⟨id, fun h' => absurd h' h⟩
  choose F hF using hFex
  have hp1 : 1 ≤ p.toReal := (𝔯.step ℓ).one_le_toReal (u := b₀) (by rintro rfl; simp at hb₀)
  have hxpos : 0 < ‖x‖ := norm_pos_iff.2 hx
  have hxa : (‖x‖ : ℂ) • a ∈ cyclicSubspace T x := by
    rw [← SetLike.mem_coe, ← (isClosed_cyclicSubspace T x).closure_eq, Metric.mem_closure_iff]
    intro e he
    -- a vector `ι L z₀` of a level close to `x`
    obtain ⟨y₀, hy₀, hxy₀⟩ := 𝔈.dense.exists_dist_lt x (show 0 < e / 12 by positivity)
    obtain ⟨L, z₀, rfl⟩ := Set.mem_iUnion.1 hy₀
    -- a level `N ≥ ℓ, L` with `ε N ‖x‖ < e / 4`
    have hεev : ∀ᶠ n in atTop, 𝔯.ε n * ‖x‖ < e / 4 := by
      have h := 𝔯.ε_tendsto.mul_const ‖x‖
      rw [zero_mul] at h
      exact h.eventually_lt_const (by positivity)
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 hεev
    obtain ⟨N, hN⟩ : ∃ N, N = max (max ℓ L) N₀ := ⟨_, rfl⟩
    have hℓN : ℓ ≤ N := by omega
    have hεN : 𝔯.ε N * ‖x‖ < e / 4 := hN₀ N (by omega)
    obtain ⟨z, hz⟩ := 𝔈.range_ι_mono (show L ≤ N by omega) ⟨z₀, rfl⟩
    have f5 : ‖x - 𝔈.ι N z‖ < e / 12 := by
      rw [hz, ← dist_eq_norm]
      exact hxy₀
    -- a length `k ≥ 1` with `‖z‖ ψ_k(0)^{1/p} / k < e / 4`
    have hψev : ∀ᶠ k : ℕ in atTop,
        ‖z‖ * (cesaroPsi p.toReal k 0 ^ (1 / p.toReal) / k) < e / 4 := by
      have h := (tendsto_cesaroPsi_rpow_div hp1).const_mul ‖z‖
      rw [mul_zero] at h
      exact h.eventually_lt_const (by positivity)
    obtain ⟨k₀, hk₀⟩ := eventually_atTop.1 hψev
    obtain ⟨k, hk⟩ : ∃ k, k = max k₀ 1 := ⟨_, rfl⟩
    have hk1 : 0 < k := by omega
    have hkψ := hk₀ k (by omega)
    -- points of `W_x(T)` close to the `F (N + j) x`
    have hwex : ∀ j, ∃ w ∈ cyclicSubspace T x,
        ‖F (N + j) x - w‖ < 𝔯.ε (N + j) * ‖x‖ + e / 4 := fun j =>
      𝔯.exists_near_cyclicSubspace hR hT (hbn (N + j) (by omega)) (hF (N + j) (by omega)).1
        (hF (N + j) (by omega)).2 x (by positivity)
    choose w hwW hw using hwex
    refine ⟨(k : ℂ)⁻¹ • ∑ j ∈ Finset.range k, w j,
      (cyclicSubspace T x).smul_mem _ ((cyclicSubspace T x).sum_mem fun j _ => hwW j), ?_⟩
    -- the four error terms
    have f1 : ‖(‖x‖ : ℂ) • a - (‖z‖ : ℂ) • a‖ ≤ ‖x - 𝔈.ι N z‖ := by
      rw [← sub_smul, norm_smul, ha, mul_one, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_eq_abs, ← LinearIsometry.norm_map (𝔈.ι N) z]
      exact abs_norm_sub_norm_le x (𝔈.ι N z)
    have hsum := 𝔯.sum_targetExt_apply (N := N) (a := a) (b := b)
      (fun n hn => hb n (hℓN.trans hn)) (F := F) (fun n hn => (hF n (hℓN.trans hn)).2) z k
    have hs : ‖𝔈.ι (N + k) (𝔯.sgnSum N (b N) k)‖ =
        cesaroPsi p.toReal k 0 ^ (1 / p.toReal) := by
      rw [LinearIsometry.norm_map, 𝔯.norm_sgnSum (hbn N hℓN)]
    have hkC : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hk1.ne'
    have f2 : ‖(‖z‖ : ℂ) • a - (k : ℂ)⁻¹ • ∑ j ∈ Finset.range k, F (N + j) (𝔈.ι N z)‖ =
        ‖z‖ * (cesaroPsi p.toReal k 0 ^ (1 / p.toReal) / k) := by
      rw [hsum]
      have hc : (k : ℂ)⁻¹ * ‖z‖ * k = ‖z‖ := by field_simp
      have heq : (‖z‖ : ℂ) • a - (k : ℂ)⁻¹ • ((‖z‖ : ℂ) • ((k : ℂ) • a +
          𝔈.ι (N + k) (𝔯.sgnSum N (b N) k))) =
          -(((k : ℂ)⁻¹ * ‖z‖) • 𝔈.ι (N + k) (𝔯.sgnSum N (b N) k)) := by
        have h1 : (k : ℂ)⁻¹ • ((‖z‖ : ℂ) • ((k : ℂ) • a + 𝔈.ι (N + k) (𝔯.sgnSum N (b N) k))) =
            ((k : ℂ)⁻¹ * ‖z‖ * k) • a +
              ((k : ℂ)⁻¹ * ‖z‖) • 𝔈.ι (N + k) (𝔯.sgnSum N (b N) k) := by
          module
        rw [h1, hc]
        abel
      rw [heq, norm_neg, norm_smul, hs, norm_mul, norm_inv, Complex.norm_natCast,
        Complex.norm_real, norm_norm]
      ring
    have f3 : ‖(k : ℂ)⁻¹ • ∑ j ∈ Finset.range k, F (N + j) (𝔈.ι N z) -
        (k : ℂ)⁻¹ • ∑ j ∈ Finset.range k, F (N + j) x‖ ≤ 2 * ‖x - 𝔈.ι N z‖ := by
      rw [← smul_sub, ← Finset.sum_sub_distrib]
      refine norm_avg_le hk1 fun j _ => ?_
      have h := (hF (N + j) (by omega)).1.dist_le_mul (𝔈.ι N z) x
      rw [dist_eq_norm, dist_eq_norm, norm_sub_rev (𝔈.ι N z) x] at h
      simpa using h
    have f4 : ‖(k : ℂ)⁻¹ • ∑ j ∈ Finset.range k, F (N + j) x -
        (k : ℂ)⁻¹ • ∑ j ∈ Finset.range k, w j‖ ≤ 𝔯.ε N * ‖x‖ + e / 4 := by
      rw [← smul_sub, ← Finset.sum_sub_distrib]
      refine norm_avg_le hk1 fun j _ => ?_
      have h1 := (hw j).le
      have h2 : 𝔯.ε (N + j) ≤ 𝔯.ε N := 𝔯.ε_anti (Nat.le_add_right N j)
      nlinarith [norm_nonneg x]
    rw [dist_eq_norm]
    have hsplit : (‖x‖ : ℂ) • a - (k : ℂ)⁻¹ • ∑ j ∈ Finset.range k, w j =
        ((‖x‖ : ℂ) • a - (‖z‖ : ℂ) • a) +
          ((‖z‖ : ℂ) • a - (k : ℂ)⁻¹ • ∑ j ∈ Finset.range k, F (N + j) (𝔈.ι N z)) +
          ((k : ℂ)⁻¹ • ∑ j ∈ Finset.range k, F (N + j) (𝔈.ι N z) -
            (k : ℂ)⁻¹ • ∑ j ∈ Finset.range k, F (N + j) x) +
          ((k : ℂ)⁻¹ • ∑ j ∈ Finset.range k, F (N + j) x -
            (k : ℂ)⁻¹ • ∑ j ∈ Finset.range k, w j) := by abel
    rw [hsplit]
    refine norm_add₄_le.trans_lt ?_
    rw [f2]
    linarith
  have hxC : (‖x‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hxpos.ne'
  have h := (cyclicSubspace T x).smul_mem ((‖x‖ : ℂ)⁻¹) hxa
  rwa [smul_smul, inv_mul_cancel₀ hxC, one_smul] at h

/-- **The limit operator is transitive.** -/
theorem isTransitive [CompleteSpace X] : IsTransitive T := by
  rw [isTransitive_iff_forall_cyclicSubspace_eq_top]
  intro x hx
  have hsub : (⋃ m, Set.range (𝔈.ι m)) ⊆ (cyclicSubspace T x : Set X) := by
    intro y hy
    obtain ⟨ℓ, z, rfl⟩ := Set.mem_iUnion.1 hy
    by_cases hz : z = 0
    · rw [hz, map_zero]
      exact (cyclicSubspace T x).zero_mem
    · have hzn : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hz)
      have hb₀ : ‖((‖z‖ : ℂ)⁻¹) • z‖ = 1 := by
        rw [norm_smul, norm_inv, Complex.norm_real, norm_norm,
          inv_mul_cancel₀ (norm_ne_zero_iff.2 hz)]
      have hmem := 𝔯.ι_mem_cyclicSubspace hR hT hx hb₀
      have heq : 𝔈.ι ℓ z = (‖z‖ : ℂ) • 𝔈.ι ℓ (((‖z‖ : ℂ)⁻¹) • z) := by
        rw [map_smul, smul_smul, mul_inv_cancel₀ hzn, one_smul]
      rw [SetLike.mem_coe, heq]
      exact (cyclicSubspace T x).smul_mem _ hmem
  have hcl := closure_minimal hsub (isClosed_cyclicSubspace T x)
  rw [𝔈.dense.closure_eq] at hcl
  exact eq_top_iff.2 fun y _ => hcl (Set.mem_univ y)

end SpecRecord

end TransitiveOperators
