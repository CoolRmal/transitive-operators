module

public import TransitiveOperators.SeqSpace.Embedding
public import TransitiveOperators.Adjoint.Duality
public import TransitiveOperators.Adjoint.Thread

/-!
# Initial-segment coordinates of the `c₀` tower and bounded threads (§9)

Manuscript l. 1920–1940 (with l. 939–941 for the embedding). The `c₀` construction (`p = ∞`)
delivers initial-segment coordinates `c : InitCoords ⊤ J`: isometries
`e m : E m ≃ₗᵢ ℓ^∞(Fin (d m))` under which `J m` is extension by zero.

* `InitCoords.towerEmbeddingC0`: the dense embedding into `c₀`, level `m` onto the sequences
  supported on `{0, …, d m - 1}`, with its coordinate formula (`towerEmbeddingC0_apply`). It is
  the embedding of `InitCoords.nonempty_towerEmbedding_c0`, which hides it behind `Nonempty`
  and whose helpers are private; it is rebuilt here (`finVecC0`).
* `InitCoords.coord_succ_eq_coord_lst`: the first `d m` coordinates of a vector of level `m + 1`
  are the coordinates of its last slot. Only the norm is needed: for `p = ∞` a vector `y` with
  `lst y = 0` satisfies `‖J v + y‖ ≤ max ‖v‖ ‖y‖` (`SeqTower.norm_J_add_le_of_lst_eq_zero`),
  which in `ℓ^∞`-coordinates forbids `y` any mass on the first `d m` coordinates
  (`coord_eq_zero_of_lst_eq_zero`). Iterated: the first `d N` coordinates on level `N + K` are
  those of `down N K` (`coord_eq_coord_down`).
* `InitCoords.coordThread x`: the truncations of a sequence `x` (for bounded `x`, a vector of the
  bidual `ℓ^∞ = c₀^{**}`), a thread (`isThread_coordThread`, l. 1931–1936) bounded by `sup |x|`
  whose embedding is the truncation of `x` to the first `d m` coordinates
  (`towerEmbeddingC0_coordThread`).
* `InitCoords.norm_pairC0_le_tail`: the small-tail property of `⟨f, ·⟩`, `f ∈ ℓ^1`, required by
  `SeqRecord.eq_zero_of_thread`: vectors invisible to `down N` live on the coordinates `≥ d N`,
  where `⟨f, ·⟩` has norm `∑_{i ≥ d N} |f_i| → 0`.
-/

@[expose] public section

noncomputable section

open Filter Topology
open scoped ENNReal NNReal

namespace TransitiveOperators

/-! ### Finite `ℓ^∞` vectors in `c₀` -/

/-- The coordinates of `zeroExt p x` (as the private `zeroExt_apply` of `SeqSpace/Embedding`). -/
theorem zeroExt_coord (p : ℝ≥0∞) {a b : ℕ} (x : FinLp p (Fin a)) (j : Fin b) :
    zeroExt p (b := b) x j = if hj : (j : ℕ) < a then x ⟨j, hj⟩ else 0 := by
  change (if h : (j : ℕ) < a then LinearMap.proj ⟨j, h⟩ else
    (0 : (Fin a → ℂ) →ₗ[ℂ] ℂ)) (WithLp.ofLp x) = _
  split_ifs <;> rfl

/-- `pcomb ⊤ a b c ≤ max |a| (max |b| |c|)` (the `max`-norm on three entries). -/
theorem pcomb_top_le_max (a b c : ℝ) : pcomb ⊤ a b c ≤ max |a| (max |b| |c|) := by
  rw [pcomb, PiLp.norm_toLp]
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
  fin_cases i <;> simp [Real.norm_eq_abs]

/-- `ℓ^∞(Fin n) → c₀`: a vector followed by zeros (as the private `toC0` of
`SeqSpace/Embedding`). -/
def finVecC0 (n : ℕ) : FinLp ⊤ (Fin n) →ₗᵢ[ℂ] C0 where
  toFun y := finC0 n fun k => if h : k < n then y ⟨k, h⟩ else 0
  map_add' y y' := ZeroAtInftyContinuousMap.ext fun k => by
    simp only [add_apply, finC0_apply]
    split_ifs <;> simp
  map_smul' r y := ZeroAtInftyContinuousMap.ext fun k => by
    simp only [smul_apply, finC0_apply, RingHom.id_apply]
    split_ifs <;> simp
  norm_map' y := by
    have happ : ∀ k, (finC0 n fun k => if h : k < n then y ⟨k, h⟩ else 0) k =
        if h : k < n then y ⟨k, h⟩ else 0 := fun k => by
      rw [finC0_apply]
      split_ifs <;> rfl
    change ‖finC0 n fun k => if h : k < n then y ⟨k, h⟩ else 0‖ = ‖y‖
    refine le_antisymm ?_ ?_
    · rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
      refine (BoundedContinuousFunction.norm_le (norm_nonneg _)).2 fun k => ?_
      rw [ZeroAtInftyContinuousMap.toBCF_apply, happ]
      split_ifs with h
      · exact PiLp.norm_apply_le y _
      · simp
    · rw [← PiLp.norm_ofLp]
      refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => ?_
      have h := norm_apply_le_norm_c0 (finC0 n fun k => if h : k < n then y ⟨k, h⟩ else 0) i
      rwa [happ, dite_eq_left i.2] at h

theorem finVecC0_apply (n : ℕ) (y : FinLp ⊤ (Fin n)) (k : ℕ) :
    finVecC0 n y k = if h : k < n then y ⟨k, h⟩ else 0 := by
  change (finC0 n fun k => if h : k < n then y ⟨k, h⟩ else 0) k = _
  rw [finC0_apply]
  split_ifs <;> rfl

/-! ### The embedding into `c₀` with explicit coordinates -/

namespace InitCoords

section embedding

variable {E : ℕ → Type*} [∀ m, NormedAddCommGroup (E m)] [∀ m, NormedSpace ℂ (E m)]
  {J : ∀ m, E m →ₗᵢ[ℂ] E (m + 1)} {p : ℝ≥0∞} [Fact (1 ≤ p)]

theorem d_mono (c : InitCoords p J) : Monotone c.d :=
  monotone_nat_of_le_succ c.d_le

/-- **The embedding of a tower in initial-segment coordinates into `c₀`** (l. 939–941; the
embedding of `nonempty_towerEmbedding_c0`): level `m` goes isometrically onto the sequences
supported on `{0, …, d m - 1}`, and the union of the levels is dense. -/
def towerEmbeddingC0 (c : InitCoords ⊤ J) : TowerEmbedding J C0 where
  ι m := (finVecC0 (c.d m)).comp (c.e m).toLinearIsometry
  ι_J m x := ZeroAtInftyContinuousMap.ext fun k => by
    show finVecC0 (c.d (m + 1)) (c.e (m + 1) (J m x)) k = finVecC0 (c.d m) (c.e m x) k
    rw [finVecC0_apply, finVecC0_apply, c.e_J]
    by_cases hk : k < c.d m
    · rw [dite_eq_left (hk.trans_le (c.d_le m)), dite_eq_left hk, zeroExt_coord, dite_eq_left hk]
    · rw [dite_eq_right hk]
      split_ifs with h
      · rw [zeroExt_coord, dite_eq_right hk]
      · rfl
  dense := Metric.dense_iff.2 fun f ε hε => by
    have hf : Tendsto (fun k => f k) atTop (𝓝 0) := by
      have h := ZeroAtInftyContinuousMap.zero_at_infty' f
      rwa [Filter.cocompact_eq_cofinite, Nat.cofinite_eq_atTop] at h
    obtain ⟨n, hn⟩ := Metric.tendsto_atTop.1 hf (ε / 2) (half_pos hε)
    obtain ⟨m, hm⟩ := (c.d_tendsto.eventually_ge_atTop n).exists
    refine ⟨finC0 (c.d m) fun k => f k, ?_, Set.mem_iUnion.2
      ⟨m, (c.e m).symm (WithLp.toLp ⊤ fun k : Fin (c.d m) => f k), ?_⟩⟩
    · rw [Metric.mem_ball, dist_eq_norm, ← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
      refine lt_of_le_of_lt ((BoundedContinuousFunction.norm_le (half_pos hε).le).2 fun k => ?_)
        (half_lt_self hε)
      rw [ZeroAtInftyContinuousMap.toBCF_apply, sub_apply, finC0_apply]
      split_ifs with hk
      · simp [(half_pos hε).le]
      · have h := hn k (hm.trans (not_lt.1 hk))
        rw [dist_zero_right] at h
        rw [zero_sub, norm_neg]
        exact h.le
    · ext k
      show finVecC0 (c.d m) (c.e m ((c.e m).symm _)) k = _
      rw [LinearIsometryEquiv.apply_symm_apply, finVecC0_apply, finC0_apply]
      split_ifs <;> rfl

/-- The coordinates of the embedding into `c₀`. -/
theorem towerEmbeddingC0_apply (c : InitCoords ⊤ J) (m : ℕ) (z : E m) (k : ℕ) :
    c.towerEmbeddingC0.ι m z k = if h : k < c.d m then c.e m z ⟨k, h⟩ else 0 :=
  finVecC0_apply _ _ _

end embedding

end InitCoords

/-! ### The coordinates of the last slot (`p = ∞`) -/

namespace SeqTower

variable {α ω : ℕ → ℝ} (𝔗 : SeqTower ⊤ α ω)

/-- For `p = ∞`, a vector with zero last slot is `max`-orthogonal to the embedded previous level:
`‖J v + y‖ ≤ max ‖v‖ ‖y‖` when `lst y = 0`. In difference coordinates `J v + y` has head `v`, and
the same difference and middle as `y`. -/
theorem norm_J_add_le_of_lst_eq_zero (m : ℕ) (v : 𝔗.E m) {y : 𝔗.E (m + 1)}
    (hy : (𝔗.step m).lst y = 0) : ‖𝔗.J m v + y‖ ≤ max ‖v‖ ‖y‖ := by
  have hy' : y = (𝔗.step m).tri ((𝔗.step m).fst y) ((𝔗.step m).mid y) 0 := by
    conv_lhs => rw [← (𝔗.step m).tri_fst_mid_lst y]
    rw [hy]
  rw [hy', J_apply, ← SeqStep.tri_add, SeqStep.norm_tri, SeqStep.norm_tri, add_zero, zero_add,
    add_sub_cancel_left, sub_zero, norm_zero]
  refine (pcomb_top_le_max _ _ _).trans ?_
  rw [abs_norm]
  exact max_le_max le_rfl ((max_le (abs_le_pcomb_mid _ _ _) (abs_le_pcomb_right _ _ _)))

end SeqTower

namespace InitCoords

variable {α ω : ℕ → ℝ} {𝔗 : SeqTower ⊤ α ω} (c : InitCoords ⊤ 𝔗.J)

/-- For `p = ∞`, a vector of level `m + 1` with zero last slot has zero coordinates on the
initial segment of level `m`: otherwise adding `J v` with `v` a large multiple of that coordinate
would increase the norm beyond `max ‖v‖ ‖y‖`. -/
theorem coord_eq_zero_of_lst_eq_zero (m : ℕ) {y : 𝔗.E (m + 1)} (hy : (𝔗.step m).lst y = 0)
    (k : ℕ) (hk : k < c.d m) : c.e (m + 1) y ⟨k, hk.trans_le (c.d_le m)⟩ = 0 := by
  set a := c.e (m + 1) y ⟨k, hk.trans_le (c.d_le m)⟩ with ha
  by_contra ha0
  have hapos : 0 < ‖a‖ := norm_pos_iff.2 ha0
  set s : ℝ := ‖y‖ / ‖a‖ with hs
  have hs0 : 0 ≤ s := div_nonneg (norm_nonneg _) (norm_nonneg _)
  set u : FinLp ⊤ (Fin (c.d m)) := WithLp.toLp ⊤ (Pi.single ⟨k, hk⟩ ((s : ℂ) * a)) with hu
  have hun : ‖u‖ ≤ ‖y‖ := by
    rw [hu, PiLp.norm_toLp]
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun j => ?_
    rcases eq_or_ne j ⟨k, hk⟩ with rfl | hj
    · rw [Pi.single_eq_same, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs0, hs,
        div_mul_cancel₀ _ hapos.ne']
    · rw [Pi.single_eq_of_ne hj, norm_zero]
      exact norm_nonneg _
  have hv : ‖(c.e m).symm u‖ ≤ ‖y‖ := by
    rw [LinearIsometryEquiv.norm_map]
    exact hun
  have hcoord : c.e (m + 1) (𝔗.J m ((c.e m).symm u) + y) ⟨k, hk.trans_le (c.d_le m)⟩ =
      ((s + 1 : ℝ) : ℂ) * a := by
    rw [map_add, c.e_J, LinearIsometryEquiv.apply_symm_apply, PiLp.add_apply, zeroExt_coord,
      dite_eq_left hk, hu, PiLp.toLp_apply, Pi.single_eq_same, ← ha]
    push_cast
    ring
  have h1 : ‖((s + 1 : ℝ) : ℂ) * a‖ = ‖y‖ + ‖a‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity), add_mul, hs,
      div_mul_cancel₀ _ hapos.ne', one_mul]
  have h2 : ‖((s + 1 : ℝ) : ℂ) * a‖ ≤ ‖y‖ := by
    rw [← hcoord]
    calc _ ≤ ‖c.e (m + 1) (𝔗.J m ((c.e m).symm u) + y)‖ := PiLp.norm_apply_le _ _
      _ = ‖𝔗.J m ((c.e m).symm u) + y‖ := LinearIsometryEquiv.norm_map _ _
      _ ≤ max ‖(c.e m).symm u‖ ‖y‖ := 𝔗.norm_J_add_le_of_lst_eq_zero m _ hy
      _ = ‖y‖ := max_eq_right hv
  linarith

/-- **The coordinates of the last slot** (`p = ∞`): the first `d m` coordinates of a vector of
level `m + 1` are the coordinates of its last slot. -/
theorem coord_succ_eq_coord_lst (m : ℕ) (z : 𝔗.E (m + 1)) (k : ℕ) (hk : k < c.d m) :
    c.e (m + 1) z ⟨k, hk.trans_le (c.d_le m)⟩ = c.e m ((𝔗.step m).lst z) ⟨k, hk⟩ := by
  have hy : (𝔗.step m).lst (z - 𝔗.J m ((𝔗.step m).lst z)) = 0 := by
    rw [SeqStep.lst_sub, SeqTower.lst_J, sub_self]
  have h := c.coord_eq_zero_of_lst_eq_zero m hy k hk
  rwa [map_sub, c.e_J, PiLp.sub_apply, zeroExt_coord, dite_eq_left hk, sub_eq_zero] at h

/-- The first `d N` coordinates of a vector of level `N + K` are those of `down N K`. -/
theorem coord_eq_coord_down (N K : ℕ) (z : 𝔗.E (N + K)) (k : ℕ) (hk : k < c.d N) :
    c.e (N + K) z ⟨k, hk.trans_le (c.d_mono (Nat.le_add_right N K))⟩ =
      c.e N (𝔗.down N K z) ⟨k, hk⟩ := by
  induction K with
  | zero => rfl
  | succ K ih =>
    have hk' : k < c.d (N + K) := hk.trans_le (c.d_mono (Nat.le_add_right N K))
    exact (c.coord_succ_eq_coord_lst (N + K) z k hk').trans (ih ((𝔗.step (N + K)).lst z))

/-- Vectors invisible to `down N` vanish on the first `d N` coordinates of `c₀`. -/
theorem coord_towerEmbeddingC0_eq_zero_of_down {N K : ℕ} {z : 𝔗.E (N + K)}
    (hz : 𝔗.down N K z = 0) {k : ℕ} (hk : k < c.d N) : c.towerEmbeddingC0.ι (N + K) z k = 0 := by
  rw [towerEmbeddingC0_apply, dite_eq_left (hk.trans_le (c.d_mono (Nat.le_add_right N K))),
    c.coord_eq_coord_down N K z k hk, hz, map_zero]
  rfl

/-! ### The truncations of a sequence -/

/-- The truncations of a sequence `x`: the vector of level `m` with coordinates
`x 0, …, x (d m - 1)` (l. 1931–1936). -/
def coordThread (x : ℕ → ℂ) (m : ℕ) : 𝔗.E m :=
  (c.e m).symm (WithLp.toLp ⊤ fun i : Fin (c.d m) => x i)

theorem coord_coordThread (x : ℕ → ℂ) (m : ℕ) (i : Fin (c.d m)) :
    c.e m (c.coordThread x m) i = x i := by
  rw [coordThread, LinearIsometryEquiv.apply_symm_apply, PiLp.toLp_apply]

/-- The truncations of a sequence form a thread. -/
theorem isThread_coordThread (x : ℕ → ℂ) : 𝔗.IsThread (c.coordThread x) := fun m => by
  apply (c.e m).injective
  ext ⟨k, hk⟩
  rw [← c.coord_succ_eq_coord_lst m _ k hk, coord_coordThread, coord_coordThread]

theorem norm_coordThread_le {x : ℕ → ℂ} {C : ℝ} (hx : ∀ i, ‖x i‖ ≤ C) (m : ℕ) :
    ‖c.coordThread x m‖ ≤ C := by
  rw [coordThread, LinearIsometryEquiv.norm_map, PiLp.norm_toLp]
  exact (pi_norm_le_iff_of_nonneg ((norm_nonneg _).trans (hx 0))).2 fun i => hx i

theorem exists_coordThread_ne_zero {x : ℕ → ℂ} (hx : ∃ i, x i ≠ 0) :
    ∃ j, c.coordThread x j ≠ 0 := by
  obtain ⟨i, hi⟩ := hx
  obtain ⟨j, hj⟩ := (c.d_tendsto.eventually_gt_atTop i).exists
  refine ⟨j, fun h => hi ?_⟩
  have h' := c.coord_coordThread x j ⟨i, hj⟩
  rw [h, map_zero] at h'
  exact h'.symm

/-- The embedded truncations of `x` are the truncations of `x` in `c₀`. -/
theorem towerEmbeddingC0_coordThread (x : ℕ → ℂ) (m : ℕ) :
    c.towerEmbeddingC0.ι m (c.coordThread x m) = finC0 (c.d m) x := by
  ext k
  rw [towerEmbeddingC0_apply, finC0_apply]
  split_ifs with h
  · exact c.coord_coordThread x m ⟨k, h⟩
  · rfl

end InitCoords

/-! ### Small tails of the functionals of `ℓ^1` -/

/-- `⟨f, ·⟩` on sequences supported on `[n, ∞)` has norm at most the tail `∑_{i ≥ n} |f_i|`. -/
theorem norm_pairC0_le_of_coord_eq_zero (f : SeqLp 1) {y : C0} {n : ℕ}
    (hy : ∀ k, k < n → y k = 0) : ‖pairC0 f y‖ ≤ (∑' i, ‖f (i + n)‖) * ‖y‖ := by
  have hyb : ∀ k, ‖y k‖ ≤ ‖y‖ := norm_apply_le_norm_c0 y
  have hs := summable_seqLp_one_mul f hyb
  have hsn : Summable fun i => ‖f (i + n)‖ :=
    (summable_nat_add_iff n).2 (summable_norm_seqLp_one f)
  have hb : ∀ i, ‖f (i + n) * y (i + n)‖ ≤ ‖f (i + n)‖ * ‖y‖ := fun i => by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hyb _) (norm_nonneg _)
  have hsb : Summable fun i => ‖f (i + n) * y (i + n)‖ :=
    Summable.of_nonneg_of_le (fun i => norm_nonneg _) hb (hsn.mul_right _)
  rw [pairC0_apply, ← hs.sum_add_tsum_nat_add n,
    Finset.sum_eq_zero fun k hk => by rw [hy k (Finset.mem_range.1 hk), mul_zero], zero_add,
    ← tsum_mul_right]
  exact (norm_tsum_le_tsum_norm hsb).trans (Summable.tsum_le_tsum hb hsb (hsn.mul_right _))

/-- `⟨f, ·⟩` on the truncation of `x` to `[0, n)`. -/
theorem pairC0_finC0 (f : SeqLp 1) (n : ℕ) (x : ℕ → ℂ) :
    pairC0 f (finC0 n x) = ∑ i ∈ Finset.range n, f i * x i := by
  rw [pairC0_apply, tsum_eq_sum (s := Finset.range n) fun i hi => ?_]
  · refine Finset.sum_congr rfl fun i hi => ?_
    rw [finC0_apply, ite_eq_left (Finset.mem_range.1 hi)]
  · rw [finC0_apply, ite_eq_right fun h => hi (Finset.mem_range.2 h), mul_zero]

namespace InitCoords

variable {α ω : ℕ → ℝ} {𝔗 : SeqTower ⊤ α ω} (c : InitCoords ⊤ 𝔗.J)

/-- **Small tails** (l. 1984–1990): `⟨f, ·⟩` sees the vectors invisible to `down N` with the
factor `∑_{i ≥ d N} |f_i|`, the tail of `f`. -/
theorem norm_pairC0_le_tail (f : SeqLp 1) (N K : ℕ) (z : 𝔗.E (N + K))
    (hz : 𝔗.down N K z = 0) :
    ‖pairC0 f (c.towerEmbeddingC0.ι (N + K) z)‖ ≤ (∑' i, ‖f (i + c.d N)‖) * ‖z‖ := by
  have h := norm_pairC0_le_of_coord_eq_zero f
    (fun k hk => c.coord_towerEmbeddingC0_eq_zero_of_down hz hk)
  rwa [LinearIsometry.norm_map] at h

theorem tendsto_tail (f : SeqLp 1) :
    Tendsto (fun N => ∑' i, ‖f (i + c.d N)‖) atTop (𝓝 0) :=
  (tendsto_sum_nat_add fun i => ‖f i‖).comp c.d_tendsto

end InitCoords

end TransitiveOperators
