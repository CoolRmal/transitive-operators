module

public import TransitiveOperators.SeqSpace.RecordCyclic

/-!
# Weak-star cyclicity along bounded threads (§9)

Manuscript l. 1931–1940 (truncations of bidual vectors) and l. 1975–1993 (weak-star
cyclicity). Fix a record `𝔯 : SeqRecord ⊤ α ω K` (the `c₀` endpoint, `p = ∞`), a dense embedding
`𝔈` of its tower into a Banach space `X`, the reference operators `R m` and their limit `T`.

A vector `x` of the bidual of `X` (for `X = c₀` in initial-segment coordinates: a bounded
sequence) is represented by its truncations, a *thread* `θ m ∈ E m` with `lst (θ (m+1)) = θ m`
and `‖θ m‖ ≤ C` (`SeqTower.IsThread`). The truncations need not converge in `X`. For `p = ∞`
the auxiliary norms `‖θ m‖_Y` are nondecreasing (`IsThread.monotone_ny`), and the differences
satisfy `ω_m ‖d_m‖_Y ≤ C` (`IsThread.ω_mul_threadDiff_le`), so `‖d_m‖_Y → 0` when `ω → ∞`.

The functional side: `φ : X →L[ℂ] ℂ` with *small tails*, `‖φ (ι z)‖ ≤ τ N ‖z‖` for vectors `z` of
the levels `N + K` invisible to the repeated last slot down to level `N` (`down N K z = 0`), with
`τ N → 0`. For `X = c₀` and `φ = ⟨f, ·⟩`, `f ∈ ℓ^1`, these `z` live on the coordinates after
level `N` and `τ N` is the tail of `f` (the manuscript's `‖f_{>N}‖₁`).

* *Telescoping along a thread* (`norm_φ_ι_b_le_thread`, l. 1984–1990): the identity of
  `SeqRecord.norm_ι_F_sub_le` (sum of (ispseq-rec) over the steps of group `N`) holds verbatim
  along a thread; the copied differences `ι blockSum tv` are no longer small in norm (only
  `≤ C_b C`), but they are invisible to `down N`, so `φ` sees them with the factor `τ N`.
* *Orbit estimate along a thread* (`tendsto_φ_ι_F_thread`, l. 1965–1974, 1979–1983): with the
  polynomial `g` of `mod`, `g(R_M) ι θ_m = ι F(θ_M) + ι w`, `down_M w = 0`, `‖w‖ ≤ 2 max (M_b, 1) C`
  (`SeqTower.down_iterDiag`, `SeqTower.norm_iterDiag_sub_trunc_le`), so
  `|φ(ι F(θ_M))| ≤ ‖φ‖ γ_M C + 2 max (M_b, 1) C τ_M + |φ(g(T) ι θ_m)|`, and the last term tends
  to `0` as `m → ∞` when `φ` annihilates the orbit of the bidual vector.
* *Weak-star totality* (`eq_zero_of_thread`, l. 1975–1993): if `φ` annihilates the polynomial
  orbit of a nonzero bounded thread in the limit, then `φ` vanishes on the targets `ι b_N`, which
  are dense, so `φ = 0`.

The group data, the cutoff analysis and the target errors are those of `SeqSpace/RecordCyclic`;
private helpers of that file are re-proved here under new names.
-/

@[expose] public section

noncomputable section

open Filter Topology Polynomial
open scoped ENNReal NNReal

namespace TransitiveOperators

/-! ### Auxiliary facts -/

section aux

private theorem abs_le_norm_toLp_top {ι : Type*} [Fintype ι] (f : ι → ℝ) (i : ι) :
    |f i| ≤ ‖(WithLp.toLp ⊤ f : PiLp ⊤ (fun _ : ι => ℝ))‖ := by
  simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (WithLp.toLp ⊤ f) i

private theorem norm_toLp_top_le_of {ι : Type*} [Fintype ι] {f : ι → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ i, |f i| ≤ M) : ‖(WithLp.toLp ⊤ f : PiLp ⊤ (fun _ : ι => ℝ))‖ ≤ M := by
  rw [PiLp.norm_toLp]
  exact (pi_norm_le_iff_of_nonneg hM).2 fun i => by simpa [Real.norm_eq_abs] using h i

/-- The steps of group `N` reindexed from `0`. -/
private theorem sum_Icc_eq_sum_range_add (g : ℕ → ℝ) (N : ℕ) :
    ∑ m ∈ Finset.Icc N (2 * N), g m = ∑ i ∈ Finset.range (N + 1), g (N + i) := by
  rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range,
    show 2 * N + 1 - N = N + 1 by omega]

/-- Convex averages over the groups of a sequence tending to `0` tend to `0`. -/
theorem tendsto_sum_lamW_mul {α : ℕ → ℝ} (hα0 : ∀ m, 0 < α m) (hα1 : ∀ m, α m < 1)
    {δ : ℕ → ℝ} (hδ0 : ∀ m, 0 ≤ δ m) (hδ : Tendsto δ atTop (𝓝 0)) :
    Tendsto (fun N => ∑ m ∈ Finset.Icc N (2 * N), lamW α N m * δ m) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro e he
  obtain ⟨M, hM⟩ := Metric.tendsto_atTop.1 hδ (e / 2) (half_pos he)
  refine ⟨M, fun N hN => ?_⟩
  have hl0 := lamW_nonneg hα0 hα1 N
  have hterm : ∀ m ∈ Finset.Icc N (2 * N), lamW α N m * δ m ≤ lamW α N m * (e / 2) := by
    intro m hm
    have h := hM m (hN.trans (Finset.mem_Icc.1 hm).1)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hδ0 m)] at h
    exact mul_le_mul_of_nonneg_left h.le (hl0 m)
  have hnn : 0 ≤ ∑ m ∈ Finset.Icc N (2 * N), lamW α N m * δ m :=
    Finset.sum_nonneg fun m _ => mul_nonneg (hl0 m) (hδ0 m)
  have hle := Finset.sum_le_sum hterm
  rw [← Finset.sum_mul, sum_lamW hα0 hα1, one_mul] at hle
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
  linarith

end aux

/-! ### Facts on sequence towers -/

namespace SeqTower

section general

variable {p : ℝ≥0∞} [Fact (1 ≤ p)] {α ω : ℕ → ℝ} (𝔗 : SeqTower p α ω)

/-- On level `m + K`, `trunc m` is `J^K ∘ down m K`. -/
theorem trunc_add_eq_Jpow_down (m K : ℕ) (z : 𝔗.E (m + K)) :
    𝔗.trunc m (m + K) z = Jpow 𝔗.J m K (𝔗.down m K z) := by
  induction K with
  | zero =>
    change 𝔗.trunc m m z = z
    rw [𝔗.trunc_of_le le_rfl]
    rfl
  | succ K ih =>
    change 𝔗.trunc m (m + K + 1) z =
      𝔗.J (m + K) (Jpow 𝔗.J m K (𝔗.down m K ((𝔗.step (m + K)).lst z)))
    rw [trunc_succ _ (Nat.le_add_right m K), ih]

theorem down_trunc_add (m K : ℕ) (z : 𝔗.E (m + K)) :
    𝔗.down m K (𝔗.trunc m (m + K) z) = 𝔗.down m K z := by
  rw [trunc_add_eq_Jpow_down, down_Jpow]

/-- The repeated last slot intertwines a block family with its first operator. -/
theorem down_iterDiag (W : ∀ m, 𝔗.M m →L[ℂ] 𝔗.M m) (N : ℕ) (A : 𝔗.E N →L[ℂ] 𝔗.E N) (K : ℕ)
    (z : 𝔗.E (N + K)) : 𝔗.down N K (𝔗.iterDiag W N A (N + K) z) = A (𝔗.down N K z) := by
  induction K with
  | zero =>
    change 𝔗.iterDiag W N A N z = A z
    rw [iterDiag_self]
  | succ K ih =>
    change 𝔗.down N K ((𝔗.step (N + K)).lst (𝔗.iterDiag W N A (N + K + 1) z)) =
      A (𝔗.down N K ((𝔗.step (N + K)).lst z))
    rw [iterDiag_succ _ _ _ (Nat.le_add_right N K), SeqStep.diag_apply, SeqStep.lst_tri, ih]

/-- Differences placed by `blockSum` are invisible to the repeated last slot. -/
theorem down_blockSum (N : ℕ) (y : ∀ i, 𝔗.E (N + i)) (K : ℕ) :
    𝔗.down N K (𝔗.blockSum N y K) = 0 := by
  induction K with
  | zero =>
    show 𝔗.down N 0 0 = 0
    exact map_zero _
  | succ K ih =>
    change 𝔗.down N K ((𝔗.step (N + K)).lst
      (𝔗.J (N + K) (𝔗.blockSum N y K) + (𝔗.step (N + K)).tri (y K) 0 0)) = 0
    rw [J_apply, ← SeqStep.tri_add, SeqStep.lst_tri, add_zero, ih]

/-- `DF (u, c, v) = J F v + (F u - F v, 0, 0)`. -/
theorem dmap_eq_J_add {m : ℕ} (G : 𝔗.E m → 𝔗.E m) (z : 𝔗.E (m + 1)) :
    (𝔗.step m).dmap G z = 𝔗.J m (G ((𝔗.step m).lst z)) +
      (𝔗.step m).tri (G ((𝔗.step m).fst z) - G ((𝔗.step m).lst z)) 0 0 := by
  rw [SeqStep.dmap, J_apply, ← SeqStep.tri_add, add_sub_cancel, add_zero, add_zero]

/-- `(0, 0, v) = J v - (v, 0, 0)`. -/
theorem tri_zero_zero_eq {m : ℕ} (v : 𝔗.E m) :
    (𝔗.step m).tri 0 0 v = 𝔗.J m v - (𝔗.step m).tri v 0 0 := by
  rw [J_apply, ← SeqStep.tri_sub]
  simp only [sub_self, sub_zero]

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] {𝔈 : TowerEmbedding 𝔗.J X}

/-- `blockSum`, placed in `X`, is the sum of its terms. -/
theorem ι_blockSum_eq_sum (N : ℕ) (y : ∀ i, 𝔗.E (N + i)) (K : ℕ) :
    𝔈.ι (N + K) (𝔗.blockSum N y K) =
      ∑ i ∈ Finset.range K, 𝔈.ι (N + i + 1) ((𝔗.step (N + i)).tri (y i) 0 0) := by
  induction K with
  | zero =>
    rw [Finset.sum_range_zero]
    exact map_zero _
  | succ K ih =>
    rw [Finset.sum_range_succ, ← ih]
    show 𝔈.ι (N + K + 1) (𝔗.J (N + K) (𝔗.blockSum N y K) + (𝔗.step (N + K)).tri (y K) 0 0) = _
    rw [map_add, 𝔈.ι_J]

/-- Terms vanishing from `n` on do not change `blockSum` in `X`. -/
theorem ι_blockSum_eq_of_vanish (N : ℕ) (y : ∀ i, 𝔗.E (N + i)) {n : ℕ}
    (hy : ∀ i, n ≤ i → y i = 0) {K : ℕ} (hK : n ≤ K) :
    𝔈.ι (N + K) (𝔗.blockSum N y K) = 𝔈.ι (N + n) (𝔗.blockSum N y n) := by
  rw [ι_blockSum_eq_sum, ι_blockSum_eq_sum]
  symm
  refine Finset.sum_subset (Finset.range_mono hK) fun i _ hin => ?_
  rw [hy i (by simpa using hin), SeqStep.tri_zero, map_zero]

end general

/-! ### Threads (`p = ∞`) -/

variable {α ω : ℕ → ℝ} (𝔗 : SeqTower ⊤ α ω)

/-- A *thread*: vectors `θ m` of the levels with `lst (θ (m + 1)) = θ m`; the truncations of a
vector of the bidual (l. 1931–1936: `x_m = (x_{m-1} + d_m, c_m, x_{m-1})`). -/
def IsThread (θ : ∀ m, 𝔗.E m) : Prop :=
  ∀ m, (𝔗.step m).lst (θ (m + 1)) = θ m

/-- The difference created by a thread at step `m`: `‖u - v‖_Y` for `θ (m+1) = (u, c, v)`. -/
def threadDiff (θ : ∀ m, 𝔗.E m) (m : ℕ) : ℝ :=
  𝔗.ny m ((𝔗.step m).fst (θ (m + 1)) - θ m)

theorem threadDiff_nonneg (θ : ∀ m, 𝔗.E m) (m : ℕ) : 0 ≤ 𝔗.threadDiff θ m :=
  𝔗.ny_nonneg _ _

variable {𝔗}

namespace IsThread

variable {θ : ∀ m, 𝔗.E m} (hθ : 𝔗.IsThread θ)
include hθ

/-- The repeated last slot of a thread is the earlier vector. -/
theorem down_eq (N K : ℕ) : 𝔗.down N K (θ (N + K)) = θ N := by
  induction K with
  | zero => rfl
  | succ K ih =>
    show 𝔗.down N K ((𝔗.step (N + K)).lst (θ (N + K + 1))) = θ N
    rw [hθ, ih]

/-- Along a thread, `trunc m` of a later vector is the earlier vector. -/
theorem trunc_eq (m K : ℕ) : 𝔗.trunc m (m + K) (θ (m + K)) = Jpow 𝔗.J m K (θ m) := by
  rw [𝔗.trunc_add_eq_Jpow_down, hθ.down_eq]

theorem smul (c : ℂ) : 𝔗.IsThread fun m => c • θ m := fun m => by
  show (𝔗.step m).lstL (c • θ (m + 1)) = c • θ m
  rw [map_smul, SeqStep.lstL_apply, hθ]

/-- For `p = ∞` the auxiliary norms along a thread are nondecreasing (l. 1937–1940). -/
theorem ny_le_succ (m : ℕ) : 𝔗.ny m (θ m) ≤ 𝔗.ny (m + 1) (θ (m + 1)) := by
  have h := 𝔗.pw_mul_ny_lst_le m (θ (m + 1))
  rwa [pw_top, one_mul, hθ] at h

theorem monotone_ny : Monotone fun m => 𝔗.ny m (θ m) :=
  monotone_nat_of_le_succ hθ.ny_le_succ

/-- The weighted differences of a thread are bounded by its norms (l. 1934). -/
theorem ω_mul_threadDiff_le (m : ℕ) : ω m * 𝔗.threadDiff θ m ≤ ‖θ (m + 1)‖ := by
  have h := 𝔗.ω_mul_ny_sub_le m (θ (m + 1))
  rw [hθ] at h
  exact h

end IsThread

end SeqTower

/-! ### The limit argument along threads -/

namespace SeqRecord

open TowerEmbedding

variable {α ω : ℕ → ℝ} {K : Set ℂ} (𝔯 : SeqRecord ⊤ α ω K)

/-- For `p = ∞`, `C_b = 2 ‖b‖_Y + ∑ ε`. -/
theorem lipC_top (N K : ℕ) :
    𝔯.lipC N K = 2 * 𝔯.tower.ny N (𝔯.b N) + ∑ i ∈ Finset.range K, 𝔯.ε (N + i + 1) := by
  rw [lipC, pw_top, mul_one]

theorem lipC_nonneg_top (N K : ℕ) : 0 ≤ 𝔯.lipC N K := by
  rw [lipC_top]
  exact add_nonneg (mul_nonneg zero_le_two (𝔯.tower.ny_nonneg _ _))
    (Finset.sum_nonneg fun i _ => 𝔯.ε_nonneg _)

theorem lipC_mono_top (N : ℕ) {i K : ℕ} (h : i ≤ K) : 𝔯.lipC N i ≤ 𝔯.lipC N K := by
  rw [lipC_top, lipC_top]
  exact add_le_add le_rfl
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h) fun _ _ _ => 𝔯.ε_nonneg _)

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] {𝔈 : TowerEmbedding 𝔯.J X}

/-! #### The telescoping identity along a thread -/

/-- The cutoff value of group `N` at step `i` along a thread. -/
private def thPhi (θ : ∀ m, 𝔯.tower.E m) (N i : ℕ) : ℝ :=
  cutoff (𝔯.tower.ny N (𝔯.tower.down N i ((𝔯.tower.step (N + i)).fst (θ (N + i + 1)))))

/-- The coefficient of the target in the new term of group `N` at step `i`. -/
private def thCf (θ : ∀ m, 𝔯.tower.E m) (N i : ℕ) : ℂ :=
  if i ≤ N then ((lamW α N (N + i) * 𝔯.thPhi θ N i : ℝ) : ℂ) else 0

/-- The difference of the group map at the two endpoints of step `N + i`. -/
private def thTv (θ : ∀ m, 𝔯.tower.E m) (N i : ℕ) : 𝔯.tower.E (N + i) :=
  𝔯.F N i ((𝔯.tower.step (N + i)).fst (θ (N + i + 1))) - 𝔯.F N i (θ (N + i))

/-- The correction of the target at step `N + i`. -/
private def thTw (θ : ∀ m, 𝔯.tower.E m) (N i : ℕ) : 𝔯.tower.E (N + i) :=
  𝔯.thCf θ N i • Jpow 𝔯.tower.J N i (𝔯.b N)

/-- The error of (ispseq-rec) at step `N + i`. -/
private def thErr (θ : ∀ m, 𝔯.tower.E m) (N i : ℕ) : 𝔯.tower.E (N + i + 1) :=
  𝔯.F N (i + 1) (θ (N + i + 1)) -
    (𝔯.tower.step (N + i)).dmap (𝔯.F N i) (θ (N + i + 1)) -
    𝔯.tower.grpH 𝔯.b N i (θ (N + i + 1))

private theorem ι_F_thread_eq {θ : ∀ m, 𝔯.tower.E m} (hθ : 𝔯.tower.IsThread θ) (N K : ℕ) :
    𝔈.ι (N + K) (𝔯.F N K (θ (N + K))) =
      ∑ i ∈ Finset.range K, 𝔈.ι (N + i + 1) (𝔯.thErr θ N i) +
        𝔈.ι (N + K) (𝔯.tower.blockSum N (𝔯.thTv θ N) K) +
        (∑ i ∈ Finset.range K, 𝔯.thCf θ N i) • 𝔈.ι N (𝔯.b N) -
        𝔈.ι (N + K) (𝔯.tower.blockSum N (𝔯.thTw θ N) K) := by
  induction K with
  | zero =>
    rw [𝔯.F_zero, map_zero, Finset.sum_range_zero, Finset.sum_range_zero, zero_smul]
    show (0 : X) = 0 + 𝔈.ι (N + 0) 0 + 0 - 𝔈.ι (N + 0) 0
    simp
  | succ K ih =>
    have hz : (𝔯.tower.step (N + K)).lst (θ (N + K + 1)) = θ (N + K) := hθ _
    have hF : 𝔯.F N (K + 1) (θ (N + K + 1)) =
        (𝔯.tower.step (N + K)).dmap (𝔯.F N K) (θ (N + K + 1)) +
          𝔯.tower.grpH 𝔯.b N K (θ (N + K + 1)) + 𝔯.thErr θ N K := by
      simp only [thErr]
      abel
    have hD : 𝔈.ι (N + K + 1) ((𝔯.tower.step (N + K)).dmap (𝔯.F N K) (θ (N + K + 1))) =
        𝔈.ι (N + K) (𝔯.F N K (θ (N + K))) +
          𝔈.ι (N + K + 1) ((𝔯.tower.step (N + K)).tri (𝔯.thTv θ N K) 0 0) := by
      rw [𝔯.tower.dmap_eq_J_add, map_add, 𝔈.ι_J, hz]
      rfl
    have hG : 𝔈.ι (N + K + 1) (𝔯.tower.grpH 𝔯.b N K (θ (N + K + 1))) =
        𝔯.thCf θ N K • 𝔈.ι N (𝔯.b N) -
          𝔈.ι (N + K + 1) ((𝔯.tower.step (N + K)).tri (𝔯.thTw θ N K) 0 0) := by
      by_cases hK : K ≤ N
      · set c : ℂ := ((lamW α N (N + K) * 𝔯.thPhi θ N K : ℝ) : ℂ) with hc
        have hcf : 𝔯.thCf θ N K = c := by rw [thCf, ite_eq_left hK]
        have hs : (𝔯.tower.step (N + K)).tri (c • Jpow 𝔯.tower.J N K (𝔯.b N)) 0 0 =
            c • (𝔯.tower.step (N + K)).tri (Jpow 𝔯.tower.J N K (𝔯.b N)) 0 0 := by
          rw [← SeqStep.tri_smul, smul_zero, smul_zero]
        rw [hcf, thTw, hcf, hs, SeqTower.grpH, ite_eq_left hK]
        change 𝔈.ι (N + K + 1) (c • (𝔯.tower.step (N + K)).tri 0 0
          (Jpow 𝔯.tower.J N K (𝔯.b N))) = _
        rw [𝔯.tower.tri_zero_zero_eq, smul_sub, map_sub, map_smul, map_smul, 𝔈.ι_J, 𝔈.ι_Jpow]
      · have hcf : 𝔯.thCf θ N K = 0 := by rw [thCf, ite_eq_right hK]
        rw [SeqTower.grpH, ite_eq_right hK, thTw, hcf, zero_smul, zero_smul, SeqStep.tri_zero,
          map_zero, sub_zero]
    have hB : ∀ y : ∀ i, 𝔯.tower.E (N + i),
        𝔈.ι (N + (K + 1)) (𝔯.tower.blockSum N y (K + 1)) =
          𝔈.ι (N + K) (𝔯.tower.blockSum N y K) +
            𝔈.ι (N + K + 1) ((𝔯.tower.step (N + K)).tri (y K) 0 0) := fun y => by
      show 𝔈.ι (N + K + 1) (𝔯.tower.J (N + K) (𝔯.tower.blockSum N y K) +
        (𝔯.tower.step (N + K)).tri (y K) 0 0) = _
      rw [map_add, 𝔈.ι_J]
    show 𝔈.ι (N + K + 1) (𝔯.F N (K + 1) (θ (N + K + 1))) = _
    rw [hF, map_add, map_add, hD, hG, hB, hB, Finset.sum_range_succ, Finset.sum_range_succ, ih,
      add_smul]
    abel

/-- The cutoff loss at step `N + i` along a thread: `|φ(‖V u‖_Y) - 1| ≤ 2 ‖d_{N+i}‖_Y` once
`‖θ N‖_Y ≥ 1` (for `p = ∞` the weight `ν^{-1/p}` is `1`). -/
private theorem abs_thPhi_sub_one_le {θ : ∀ m, 𝔯.tower.E m} (hθ : 𝔯.tower.IsThread θ) (N : ℕ)
    (hφ : 1 ≤ 𝔯.tower.ny N (θ N)) (i : ℕ) :
    |𝔯.thPhi θ N i - 1| ≤ 2 * 𝔯.tower.threadDiff θ (N + i) := by
  have h1 : cutoff (𝔯.tower.ny N (θ N)) = 1 := cutoff_eq_one hφ
  rw [thPhi, ← h1]
  refine (abs_cutoff_sub_le _ _).trans (mul_le_mul_of_nonneg_left ?_ zero_le_two)
  refine (𝔯.tower.abs_ny_sub_ny_le N _ _).trans ?_
  have hd := 𝔯.tower.pw_nuW_mul_ny_down_le N i
    ((𝔯.tower.step (N + i)).fst (θ (N + i + 1)) - θ (N + i))
  rw [pw_top, one_mul, map_sub, hθ.down_eq] at hd
  exact hd

/-- **The telescoping estimate along a thread** (l. 1984–1990). -/
theorem norm_φ_ι_b_le_thread {θ : ∀ m, 𝔯.tower.E m} (hθ : 𝔯.tower.IsThread θ) {C : ℝ}
    (hC : ∀ m, ‖θ m‖ ≤ C) (φ : X →L[ℂ] ℂ) {τ : ℕ → ℝ} (hτ0 : ∀ N, 0 ≤ τ N)
    (hφτ : ∀ N K (z : 𝔯.tower.E (N + K)), 𝔯.tower.down N K z = 0 →
      ‖φ (𝔈.ι (N + K) z)‖ ≤ τ N * ‖z‖)
    (N : ℕ) (hρ : ∀ i, C ≤ 𝔯.ρ (N + i + 1)) (hφ1 : 1 ≤ 𝔯.tower.ny N (θ N)) (K : ℕ)
    (hK : N + 1 ≤ K) :
    ‖φ (𝔈.ι N (𝔯.b N))‖ ≤ ‖φ (𝔈.ι (N + K) (𝔯.F N K (θ (N + K))))‖ +
      ‖φ‖ * ∑ i ∈ Finset.range K, 𝔯.ε (N + i + 1) + τ N * (𝔯.lipC N K * C) +
      ‖φ‖ * (2 * ‖𝔯.b N‖ * ∑ m ∈ Finset.Icc N (2 * N), lamW α N m * 𝔯.tower.threadDiff θ m) +
      ‖φ‖ * (𝔯.tower.ny N (𝔯.b N) * secNorm ⊤ (fun m => lamW α N m * ω m) N (N + 1)) := by
  have hα0 := 𝔯.tower.α_pos
  have hα1 := 𝔯.tower.α_lt_one
  have hω := 𝔯.tower.ω_pos
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  have hlam : ∀ i, 0 ≤ lamW α N (N + i) := fun i => lamW_nonneg hα0 hα1 N (N + i)
  set A := ∑ i ∈ Finset.range K, 𝔈.ι (N + i + 1) (𝔯.thErr θ N i) with hA
  set B := 𝔈.ι (N + K) (𝔯.tower.blockSum N (𝔯.thTv θ N) K) with hB
  set S := ∑ i ∈ Finset.range K, 𝔯.thCf θ N i with hS
  set D := 𝔈.ι (N + K) (𝔯.tower.blockSum N (𝔯.thTw θ N) K) with hD
  have hsplit : 𝔈.ι (N + K) (𝔯.F N K (θ (N + K))) - 𝔈.ι N (𝔯.b N) =
      A + B + (S - 1) • 𝔈.ι N (𝔯.b N) - D := by
    rw [𝔯.ι_F_thread_eq hθ N K, sub_smul, one_smul]
    abel
  -- the errors of (ispseq-rec)
  have e1 : ‖A‖ ≤ ∑ i ∈ Finset.range K, 𝔯.ε (N + i + 1) := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [LinearIsometry.norm_map]
    exact 𝔯.approx N i _ ((hC _).trans (hρ i))
  -- the copied differences: invisible to `down N`, of norm `≤ C_b C`
  have e2 : ‖φ B‖ ≤ τ N * (𝔯.lipC N K * C) := by
    rw [hB]
    refine (hφτ N K _ (𝔯.tower.down_blockSum N _ K)).trans
      (mul_le_mul_of_nonneg_left ?_ (hτ0 N))
    rw [𝔯.tower.norm_blockSum]
    refine norm_toLp_top_le_of (mul_nonneg (𝔯.lipC_nonneg_top N K) hC0) fun i => ?_
    have hny := 𝔯.tower.ny_nonneg (N + i) (𝔯.thTv θ N i)
    rw [abs_of_nonneg (mul_nonneg (hω _).le hny)]
    have h1 : 𝔯.tower.ny (N + i) (𝔯.thTv θ N i) ≤
        𝔯.lipC N i * 𝔯.tower.threadDiff θ (N + i) := 𝔯.ny_F_sub_le N i _ _
    have h2 : 𝔯.lipC N i ≤ 𝔯.lipC N K := 𝔯.lipC_mono_top N i.isLt.le
    have h3 : ω (N + i) * 𝔯.tower.threadDiff θ (N + i) ≤ C :=
      (hθ.ω_mul_threadDiff_le (N + i)).trans (hC _)
    have hd := 𝔯.tower.threadDiff_nonneg θ (N + i)
    calc ω (N + i) * 𝔯.tower.ny (N + i) (𝔯.thTv θ N i)
        ≤ ω (N + i) * (𝔯.lipC N K * 𝔯.tower.threadDiff θ (N + i)) :=
          mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_right h2 hd)) (hω _).le
      _ = 𝔯.lipC N K * (ω (N + i) * 𝔯.tower.threadDiff θ (N + i)) := by ring
      _ ≤ 𝔯.lipC N K * C := mul_le_mul_of_nonneg_left h3 (𝔯.lipC_nonneg_top N K)
  -- the cutoff loss
  have e3 : ‖(S - 1) • 𝔈.ι N (𝔯.b N)‖ ≤
      2 * ‖𝔯.b N‖ * ∑ m ∈ Finset.Icc N (2 * N), lamW α N m * 𝔯.tower.threadDiff θ m := by
    have hS' : S = ((∑ i ∈ Finset.range (N + 1), lamW α N (N + i) * 𝔯.thPhi θ N i : ℝ) : ℂ) := by
      rw [hS, ← Finset.sum_subset (Finset.range_mono hK) fun i _ hi => ?_]
      · rw [Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [thCf, ite_eq_left (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))]
      · rw [thCf, ite_eq_right]
        simpa using hi
    have hsum1 : ∑ i ∈ Finset.range (N + 1), lamW α N (N + i) = 1 := by
      rw [← sum_Icc_eq_sum_range_add (fun m => lamW α N m)]
      exact sum_lamW hα0 hα1 N
    have heq : ∑ i ∈ Finset.range (N + 1), lamW α N (N + i) * 𝔯.thPhi θ N i - 1 =
        ∑ i ∈ Finset.range (N + 1), lamW α N (N + i) * (𝔯.thPhi θ N i - 1) := by
      simp only [mul_sub, mul_one, Finset.sum_sub_distrib, hsum1]
    have habs : |∑ i ∈ Finset.range (N + 1), lamW α N (N + i) * 𝔯.thPhi θ N i - 1| ≤
        ∑ i ∈ Finset.range (N + 1),
          lamW α N (N + i) * (2 * 𝔯.tower.threadDiff θ (N + i)) := by
      rw [heq]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      rw [abs_mul, abs_of_nonneg (hlam i)]
      exact mul_le_mul_of_nonneg_left (𝔯.abs_thPhi_sub_one_le hθ N hφ1 i) (hlam i)
    rw [hS', ← Complex.ofReal_one, ← Complex.ofReal_sub, norm_smul, Complex.norm_real,
      Real.norm_eq_abs, LinearIsometry.norm_map,
      sum_Icc_eq_sum_range_add (fun m => lamW α N m * 𝔯.tower.threadDiff θ m)]
    calc _ ≤ (∑ i ∈ Finset.range (N + 1),
          lamW α N (N + i) * (2 * 𝔯.tower.threadDiff θ (N + i))) * ‖𝔯.b N‖ :=
            mul_le_mul_of_nonneg_right habs (norm_nonneg _)
      _ = _ := by
        rw [Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ => by ring
  -- the target corrections, in disjoint difference coordinates
  have hw0 : ∀ i, N + 1 ≤ i → 𝔯.thTw θ N i = 0 := fun i hi => by
    rw [thTw, thCf, ite_eq_right (by omega), zero_smul]
  have e4 : ‖D‖ ≤ 𝔯.tower.ny N (𝔯.b N) * secNorm ⊤ (fun m => lamW α N m * ω m) N (N + 1) := by
    have hb := 𝔯.tower.ny_nonneg N (𝔯.b N)
    have hsec : 0 ≤ secNorm ⊤ (fun m => lamW α N m * ω m) N (N + 1) := by
      unfold secNorm
      exact norm_nonneg _
    rw [hD, 𝔯.tower.ι_blockSum_eq_of_vanish N _ hw0 hK, LinearIsometry.norm_map,
      𝔯.tower.norm_blockSum]
    refine norm_toLp_top_le_of (mul_nonneg hb hsec) fun i => ?_
    have hi : (i : ℕ) ≤ N := Nat.lt_succ_iff.1 i.isLt
    have hφ0 : 0 ≤ 𝔯.thPhi θ N i := cutoff_nonneg _
    have hφ1' : 𝔯.thPhi θ N i ≤ 1 := cutoff_le_one _
    have htw : 𝔯.tower.ny (N + i) (𝔯.thTw θ N i) =
        lamW α N (N + i) * 𝔯.thPhi θ N i * 𝔯.tower.ny N (𝔯.b N) := by
      rw [thTw, 𝔯.tower.ny_smul, 𝔯.tower.ny_Jpow, thCf, ite_eq_left hi, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hlam i) hφ0)]
    have hentry : |lamW α N (N + i) * ω (N + i)| ≤
        secNorm ⊤ (fun m => lamW α N m * ω m) N (N + 1) :=
      abs_le_norm_toLp_top (fun i : Fin (N + 1) => lamW α N (N + i) * ω (N + i)) i
    rw [abs_of_nonneg (mul_nonneg (hlam i) (hω _).le)] at hentry
    rw [htw, abs_of_nonneg (mul_nonneg (hω _).le (mul_nonneg (mul_nonneg (hlam i) hφ0) hb))]
    have hle : lamW α N (N + i) * 𝔯.thPhi θ N i * 𝔯.tower.ny N (𝔯.b N) ≤
        lamW α N (N + i) * 1 * 𝔯.tower.ny N (𝔯.b N) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hφ1' (hlam i)) hb
    calc ω (N + i) * (lamW α N (N + i) * 𝔯.thPhi θ N i * 𝔯.tower.ny N (𝔯.b N))
        ≤ ω (N + i) * (lamW α N (N + i) * 1 * 𝔯.tower.ny N (𝔯.b N)) :=
          mul_le_mul_of_nonneg_left hle (hω _).le
      _ = 𝔯.tower.ny N (𝔯.b N) * (lamW α N (N + i) * ω (N + i)) := by ring
      _ ≤ 𝔯.tower.ny N (𝔯.b N) * secNorm ⊤ (fun m => lamW α N m * ω m) N (N + 1) :=
          mul_le_mul_of_nonneg_left hentry hb
  -- assemble: `φ (ι b) = φ (ι F) - φ A - φ B - φ ((S - 1) • ι b) + φ D`
  have hφsplit : φ (𝔈.ι N (𝔯.b N)) = φ (𝔈.ι (N + K) (𝔯.F N K (θ (N + K)))) - φ A - φ B -
      φ ((S - 1) • 𝔈.ι N (𝔯.b N)) + φ D := by
    have h := congrArg φ hsplit
    simp only [map_add, map_sub] at h
    linear_combination -h
  have key : ∀ (x a b c d : ℂ), ‖x - a - b - c + d‖ ≤ ‖x‖ + ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ :=
    fun x a b c d => by
      have h1 := norm_add_le (x - a - b - c) d
      have h2 := norm_sub_le (x - a - b) c
      have h3 := norm_sub_le (x - a) b
      have h4 := norm_sub_le x a
      linarith
  have n1 : ‖φ A‖ ≤ ‖φ‖ * ∑ i ∈ Finset.range K, 𝔯.ε (N + i + 1) :=
    (φ.le_opNorm A).trans (mul_le_mul_of_nonneg_left e1 (norm_nonneg _))
  have n3 : ‖φ ((S - 1) • 𝔈.ι N (𝔯.b N))‖ ≤ ‖φ‖ *
      (2 * ‖𝔯.b N‖ * ∑ m ∈ Finset.Icc N (2 * N), lamW α N m * 𝔯.tower.threadDiff θ m) :=
    (φ.le_opNorm _).trans (mul_le_mul_of_nonneg_left e3 (norm_nonneg _))
  have n4 : ‖φ D‖ ≤
      ‖φ‖ * (𝔯.tower.ny N (𝔯.b N) * secNorm ⊤ (fun m => lamW α N m * ω m) N (N + 1)) :=
    (φ.le_opNorm D).trans (mul_le_mul_of_nonneg_left e4 (norm_nonneg _))
  rw [hφsplit]
  refine (key _ _ _ _ _).trans ?_
  linarith

/-! #### The orbit estimate and weak-star totality -/

variable {R : ℕ → X →L[ℂ] X}
  (hR : ∀ m, 𝔈.ExtendsOp m (𝔯.tower.iterDiag 𝔯.V m (𝔯.t m)) (R m))
  {T : X →L[ℂ] X} (hT : Tendsto R atTop (𝓝 T))

include hR hT in
/-- **The orbit estimate along a thread** (l. 1965–1974, 1979–1983): if `φ` annihilates the
polynomial orbit of the bidual vector in the limit, then `φ (ι F N K (θ (N + K))) → 0` for every
group `N`. -/
theorem tendsto_φ_ι_F_thread {θ : ∀ m, 𝔯.tower.E m} (hθ : 𝔯.tower.IsThread θ) {C : ℝ}
    (hC : ∀ m, ‖θ m‖ ≤ C) (φ : X →L[ℂ] ℂ) {τ : ℕ → ℝ} (hτ0 : ∀ N, 0 ≤ τ N)
    (hτ : Tendsto τ atTop (𝓝 0))
    (hφτ : ∀ N K (z : 𝔯.tower.E (N + K)), 𝔯.tower.down N K z = 0 →
      ‖φ (𝔈.ι (N + K) z)‖ ≤ τ N * ‖z‖)
    (horb : ∀ g : ℂ[X], Tendsto (fun m => φ (aeval T g (𝔈.ι m (θ m)))) atTop (𝓝 0))
    (N : ℕ) : Tendsto (fun K => φ (𝔈.ι (N + K) (𝔯.F N K (θ (N + K))))) atTop (𝓝 0) := by
  obtain ⟨Mb, hMb⟩ := 𝔯.mod N
  set C' := max Mb 1 with hC'_def
  have hC'0 : 0 ≤ C' := le_max_of_le_right zero_le_one
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  have hb0 := 𝔯.bound_nonneg
  have key : ∀ (a b c : ℂ) (B1 B2 : ℝ), ‖b‖ ≤ B1 → ‖c‖ ≤ B2 → ‖a - b - c‖ ≤ ‖a‖ + (B1 + B2) :=
    fun a b c B1 B2 h1 h2 => by
      have h3 := norm_sub_le (a - b) c
      have h4 := norm_sub_le a b
      linarith
  -- on the test ball: `|φ (ι F)| ≤ ‖φ‖ γ C + τ max (Mb, 1) 2C`
  have hbound : ∀ K, C ≤ 𝔯.ρ (N + K) →
      ‖φ (𝔈.ι (N + K) (𝔯.F N K (θ (N + K))))‖ ≤
        ‖φ‖ * (𝔯.γ (N + K) * C) + τ (N + K) * (C' * (C + C)) := by
    intro K hK
    obtain ⟨g, -, hgz, hgY, hgV, hglip⟩ := hMb K (θ (N + K)) ((hC _).trans hK)
    have hgR : 𝔈.ExtendsOp (N + K)
        (𝔯.tower.iterDiag (fun k => aeval (𝔯.V k) g) (N + K) (aeval (𝔯.t (N + K)) g))
        (aeval (R (N + K)) g) :=
      ExtendsOp.congr 𝔈 (ExtendsOp.aeval 𝔈 (hR (N + K)) g)
        fun k hk => (𝔯.tower.aeval_iterDiag 𝔯.V (𝔯.t (N + K)) g k hk).symm
    have hTR : ‖aeval T g - aeval (R (N + K)) g‖ ≤ 𝔯.γ (N + K) := by
      have hRn : ‖R (N + K)‖ ≤ 𝔯.bound + 1 := by linarith [𝔯.norm_R_le hR (N + K)]
      have hTn : ‖T‖ ≤ 𝔯.bound + 1 := by linarith [𝔯.norm_T_le hR hT]
      have hlip0 := lipConst_nonneg g (show 0 ≤ 𝔯.bound + 1 by linarith)
      refine (norm_aeval_sub_aeval_le g hTn hRn).trans (le_trans ?_ hglip)
      refine mul_le_mul_of_nonneg_left ((𝔯.norm_sub_R_le_mul hR hT (N + K)).trans ?_) hlip0
      have := 𝔯.r_pos (N + K)
      have h12 : (1 / 2 : ℝ) ^ (N + K + 1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      nlinarith
    have hAy : ∀ y, 𝔯.tower.ny (N + K) (aeval (𝔯.t (N + K)) g y) ≤
        C' * 𝔯.tower.ny (N + K) y := fun y =>
      (hgY y).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (𝔯.tower.ny_nonneg _ _))
    have hW : ∀ k, N + K ≤ k → ‖aeval (𝔯.V k) g‖ ≤ C' := fun k hk =>
      (hgV k hk).trans (le_max_right _ _)
    -- at every later level `N + K + j`
    have hj : ∀ j, ‖φ (𝔈.ι (N + K) (𝔯.F N K (θ (N + K))))‖ ≤
        ‖φ (aeval T g (𝔈.ι (N + K + j) (θ (N + K + j))))‖ +
          (‖φ‖ * (𝔯.γ (N + K) * C) + τ (N + K) * (C' * (C + C))) := by
      intro j
      have hc := (𝔯.tower.isCompat_iterDiag (fun k => aeval (𝔯.V k) g) (N + K)
        (aeval (𝔯.t (N + K)) g)).apply_Jpow le_rfl j (θ (N + K))
      -- `θ (N+K+j) = J^j θ (N+K) + w`, and `g(R)` maps `J^j θ (N+K)` to `ι F`
      have hsplit : aeval (R (N + K)) g (𝔈.ι (N + K + j) (θ (N + K + j))) =
          𝔈.ι (N + K) (𝔯.F N K (θ (N + K))) +
            𝔈.ι (N + K + j) (𝔯.tower.iterDiag (fun k => aeval (𝔯.V k) g) (N + K)
              (aeval (𝔯.t (N + K)) g) (N + K + j)
              (θ (N + K + j) - 𝔯.tower.trunc (N + K) (N + K + j) (θ (N + K + j)))) := by
        rw [hgR (N + K + j) (Nat.le_add_right _ _), map_sub, map_sub, hθ.trunc_eq, hc,
          𝔯.tower.iterDiag_self, hgz, 𝔈.ι_Jpow]
        abel
      -- the remainder `w` is invisible to `down (N + K)` and of norm `≤ max (Mb, 1) 2C`
      have hdown : 𝔯.tower.down (N + K) j
          (𝔯.tower.iterDiag (fun k => aeval (𝔯.V k) g) (N + K) (aeval (𝔯.t (N + K)) g)
            (N + K + j)
            (θ (N + K + j) - 𝔯.tower.trunc (N + K) (N + K + j) (θ (N + K + j)))) = 0 := by
        rw [𝔯.tower.down_iterDiag, map_sub, 𝔯.tower.down_trunc_add, sub_self, map_zero]
      have hnorm : ‖𝔯.tower.iterDiag (fun k => aeval (𝔯.V k) g) (N + K)
          (aeval (𝔯.t (N + K)) g) (N + K + j)
          (θ (N + K + j) - 𝔯.tower.trunc (N + K) (N + K + j) (θ (N + K + j)))‖ ≤
            C' * (C + C) := by
        refine (𝔯.tower.norm_iterDiag_sub_trunc_le _ _ hC'0 hAy hW _
          (Nat.le_add_right _ _) _).trans
          (mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add (hC _) ?_)) hC'0)
        exact (𝔯.tower.norm_trunc_le _ _ _).trans (hC _)
      have e1 := (hφτ (N + K) j _ hdown).trans (mul_le_mul_of_nonneg_left hnorm (hτ0 (N + K)))
      have e2 : ‖φ ((aeval T g - aeval (R (N + K)) g) (𝔈.ι (N + K + j) (θ (N + K + j))))‖ ≤
          ‖φ‖ * (𝔯.γ (N + K) * C) := by
        refine (φ.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
        refine ((aeval T g - aeval (R (N + K)) g).le_opNorm _).trans ?_
        rw [LinearIsometry.norm_map]
        exact mul_le_mul hTR (hC _) (norm_nonneg _) ((norm_nonneg _).trans hTR)
      have hid : φ (𝔈.ι (N + K) (𝔯.F N K (θ (N + K)))) =
          φ (aeval T g (𝔈.ι (N + K + j) (θ (N + K + j)))) -
            φ ((aeval T g - aeval (R (N + K)) g) (𝔈.ι (N + K + j) (θ (N + K + j)))) -
            φ (𝔈.ι (N + K + j) (𝔯.tower.iterDiag (fun k => aeval (𝔯.V k) g) (N + K)
              (aeval (𝔯.t (N + K)) g) (N + K + j)
              (θ (N + K + j) - 𝔯.tower.trunc (N + K) (N + K + j) (θ (N + K + j))))) := by
        rw [sub_apply, hsplit, map_sub, map_add]
        ring
      rw [hid]
      exact key _ _ _ _ _ e2 e1
    -- let `j → ∞`
    have hj' : Tendsto (fun j => N + K + j) atTop atTop :=
      tendsto_atTop_atTop.2 fun b => ⟨b, fun a ha => by omega⟩
    have hlimj := (((horb g).comp hj').norm).add_const
      (‖φ‖ * (𝔯.γ (N + K) * C) + τ (N + K) * (C' * (C + C)))
    rw [norm_zero, zero_add] at hlimj
    exact ge_of_tendsto' hlimj hj
  have hNK : Tendsto (fun K => N + K) atTop atTop :=
    tendsto_atTop_atTop.2 fun b => ⟨b, fun a ha => by omega⟩
  have hlim : Tendsto (fun K => ‖φ‖ * (𝔯.γ (N + K) * C) + τ (N + K) * (C' * (C + C))) atTop
      (𝓝 0) := by
    have h1 := ((𝔯.γ_tendsto.comp hNK).mul_const C).const_mul ‖φ‖
    have h2 := (hτ.comp hNK).mul_const (C' * (C + C))
    simpa using h1.add h2
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [(𝔯.ρ_tendsto.comp hNK).eventually_ge_atTop C] with K hK
  exact hbound K hK

include hR hT in
/-- The telescoping estimate in the limit `K → ∞` along the group (l. 1989–1990). -/
theorem norm_φ_ι_b_le_of_thread {θ : ∀ m, 𝔯.tower.E m} (hθ : 𝔯.tower.IsThread θ) {C : ℝ}
    (hC : ∀ m, ‖θ m‖ ≤ C) (φ : X →L[ℂ] ℂ) {τ : ℕ → ℝ} (hτ0 : ∀ N, 0 ≤ τ N)
    (hτ : Tendsto τ atTop (𝓝 0))
    (hφτ : ∀ N K (z : 𝔯.tower.E (N + K)), 𝔯.tower.down N K z = 0 →
      ‖φ (𝔈.ι (N + K) z)‖ ≤ τ N * ‖z‖)
    (horb : ∀ g : ℂ[X], Tendsto (fun m => φ (aeval T g (𝔈.ι m (θ m)))) atTop (𝓝 0))
    (N : ℕ) (hρ : ∀ i, C ≤ 𝔯.ρ (N + i + 1)) (hφ1 : 1 ≤ 𝔯.tower.ny N (θ N)) :
    ‖φ (𝔈.ι N (𝔯.b N))‖ ≤ ‖φ‖ * ∑' i, 𝔯.ε (N + i + 1) +
      τ N * ((2 * 𝔯.tower.ny N (𝔯.b N) + ∑' i, 𝔯.ε (N + i + 1)) * C) +
      ‖φ‖ * (2 * ‖𝔯.b N‖ * ∑ m ∈ Finset.Icc N (2 * N), lamW α N m * 𝔯.tower.threadDiff θ m) +
      ‖φ‖ * (𝔯.tower.ny N (𝔯.b N) * secNorm ⊤ (fun m => lamW α N m * ω m) N (N + 1)) := by
  set U := ‖φ‖ * ∑' i, 𝔯.ε (N + i + 1) +
      τ N * ((2 * 𝔯.tower.ny N (𝔯.b N) + ∑' i, 𝔯.ε (N + i + 1)) * C) +
      ‖φ‖ * (2 * ‖𝔯.b N‖ * ∑ m ∈ Finset.Icc N (2 * N), lamW α N m * 𝔯.tower.threadDiff θ m) +
      ‖φ‖ * (𝔯.tower.ny N (𝔯.b N) * secNorm ⊤ (fun m => lamW α N m * ω m) N (N + 1)) with hU
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  have hsumm : Summable fun i => 𝔯.ε (N + i + 1) :=
    ((summable_nat_add_iff (N + 1)).2 𝔯.ε_summable).congr fun i => by
      rw [show i + (N + 1) = N + i + 1 by omega]
  have htail : ∀ K, ∑ i ∈ Finset.range K, 𝔯.ε (N + i + 1) ≤ ∑' i, 𝔯.ε (N + i + 1) :=
    fun K => hsumm.sum_le_tsum _ fun i _ => 𝔯.ε_nonneg _
  have hbd : ∀ K, N + 1 ≤ K →
      ‖φ (𝔈.ι N (𝔯.b N))‖ ≤ ‖φ (𝔈.ι (N + K) (𝔯.F N K (θ (N + K))))‖ + U := by
    intro K hK
    refine (𝔯.norm_φ_ι_b_le_thread hθ hC φ hτ0 hφτ N hρ hφ1 K hK).trans ?_
    have hL : 𝔯.lipC N K ≤ 2 * 𝔯.tower.ny N (𝔯.b N) + ∑' i, 𝔯.ε (N + i + 1) := by
      rw [lipC_top]
      linarith [htail K]
    have h1 := mul_le_mul_of_nonneg_left (htail K) (norm_nonneg φ)
    have h2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hL hC0) (hτ0 N)
    rw [hU]
    linarith
  have hlim := ((𝔯.tendsto_φ_ι_F_thread hR hT hθ hC φ hτ0 hτ hφτ horb N).norm).add_const U
  rw [norm_zero, zero_add] at hlim
  exact ge_of_tendsto hlim (eventually_atTop.2 ⟨N + 1, hbd⟩)

include hR hT in
/-- **Weak-star totality along threads, normalized** (l. 1975–1993): a functional with small
tails annihilating, in the limit, the polynomial orbit of a bounded thread whose auxiliary
norms are eventually `≥ 1` vanishes. -/
theorem eq_zero_of_thread_of_one_le (hw : SeqWeights ⊤ α ω) (hω : Tendsto ω atTop atTop)
    {θ : ∀ m, 𝔯.tower.E m} (hθ : 𝔯.tower.IsThread θ) {C : ℝ} (hC : ∀ m, ‖θ m‖ ≤ C) {j : ℕ}
    (hφ1 : ∀ m, j ≤ m → 1 ≤ 𝔯.tower.ny m (θ m)) (φ : X →L[ℂ] ℂ) {τ : ℕ → ℝ}
    (hτ0 : ∀ N, 0 ≤ τ N) (hτ : Tendsto τ atTop (𝓝 0))
    (hφτ : ∀ N K (z : 𝔯.tower.E (N + K)), 𝔯.tower.down N K z = 0 →
      ‖φ (𝔈.ι (N + K) z)‖ ≤ τ N * ‖z‖)
    (horb : ∀ g : ℂ[X], Tendsto (fun m => φ (aeval T g (𝔈.ι m (θ m)))) atTop (𝓝 0)) :
    φ = 0 := by
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  -- the differences of the thread tend to `0` (`ω → ∞`, l. 1934–1936)
  have hδ : Tendsto (𝔯.tower.threadDiff θ) atTop (𝓝 0) := by
    have h1 : Tendsto (fun m => C / ω m) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hω
    refine squeeze_zero (𝔯.tower.threadDiff_nonneg θ) (fun m => ?_) h1
    rw [le_div_iff₀ (𝔯.tower.ω_pos m), mul_comm]
    exact (hθ.ω_mul_threadDiff_le m).trans (hC _)
  have hread := tendsto_sum_lamW_mul 𝔯.tower.α_pos 𝔯.tower.α_lt_one
    (𝔯.tower.threadDiff_nonneg θ) hδ
  -- the targets
  choose D hD hrec using 𝔯.recur
  have hsub : ∀ n, ∀ s ∈ D n, φ (𝔈.ι n s) = 0 := by
    intro n s hs
    have htailEq : ∀ N, ∑' i, 𝔯.ε (N + i + 1) = ∑' i, 𝔯.ε (i + (N + 1)) := fun N =>
      tsum_congr fun i => by rw [show N + i + 1 = i + (N + 1) by omega]
    have h1 : Tendsto (fun N => ∑' i, 𝔯.ε (N + i + 1)) atTop (𝓝 0) :=
      ((tendsto_sum_nat_add 𝔯.ε).comp (tendsto_add_atTop_nat 1)).congr fun N =>
        (htailEq N).symm
    set Cs := 2 * 𝔯.tower.ny n s + ∑' i, 𝔯.ε i with hCs
    have hU : Tendsto (fun N => ‖φ‖ * ∑' i, 𝔯.ε (N + i + 1) + τ N * (Cs * C) +
        ‖φ‖ * (2 * ‖s‖ * ∑ m ∈ Finset.Icc N (2 * N), lamW α N m * 𝔯.tower.threadDiff θ m) +
        ‖φ‖ * (𝔯.tower.ny n s * secNorm ⊤ (fun m => lamW α N m * ω m) N (N + 1))) atTop
        (𝓝 0) := by
      have := (((h1.const_mul ‖φ‖).add (hτ.mul_const (Cs * C))).add
        ((hread.const_mul (2 * ‖s‖)).const_mul ‖φ‖)).add
        ((hw.target.const_mul (𝔯.tower.ny n s)).const_mul ‖φ‖)
      simpa using this
    refine norm_eq_zero.1 (le_antisymm (le_of_forall_pos_lt_add fun e he => ?_) (norm_nonneg _))
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.1 (hU.eventually_lt_const he)
    obtain ⟨M, hM⟩ := eventually_atTop.1 (𝔯.ρ_tendsto.eventually_ge_atTop C)
    -- a late group with target `s`
    obtain ⟨K', hK', hbK⟩ := hrec n s hs (max (max N₁ M) j)
    set N := n + K' with hN
    have hNge : max (max N₁ M) j ≤ N := hK'.trans (Nat.le_add_left K' n)
    have hι : 𝔈.ι N (𝔯.b N) = 𝔈.ι n s := by rw [hbK, 𝔈.ι_Jpow]
    have hnorm : ‖𝔯.b N‖ = ‖s‖ := by rw [hbK, LinearIsometry.norm_map]
    have hny : 𝔯.tower.ny N (𝔯.b N) = 𝔯.tower.ny n s := by rw [hbK, 𝔯.tower.ny_Jpow]
    have htot : ∑' i, 𝔯.ε (N + i + 1) ≤ ∑' i, 𝔯.ε i := by
      rw [htailEq, ← 𝔯.ε_summable.sum_add_tsum_nat_add (N + 1)]
      exact le_add_of_nonneg_left (Finset.sum_nonneg fun i _ => 𝔯.ε_nonneg i)
    have hbound := 𝔯.norm_φ_ι_b_le_of_thread hR hT hθ hC φ hτ0 hτ hφτ horb N
      (fun i => hM _ (by omega)) (hφ1 N (by omega))
    rw [hι, hnorm, hny] at hbound
    have hUN := hN₁ N (by omega)
    beta_reduce at hUN
    have h2 : τ N * ((2 * 𝔯.tower.ny n s + ∑' i, 𝔯.ε (N + i + 1)) * C) ≤ τ N * (Cs * C) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith) hC0) (hτ0 N)
    linarith
  -- the targets are dense, so `φ = 0`
  have hdense : Dense (⋃ n, 𝔈.ι n '' D n) := by
    refine dense_closure.1 (𝔈.dense.mono (Set.iUnion_subset fun n => ?_))
    rintro _ ⟨s, rfl⟩
    have hs : s ∈ closure (D n) := by rw [(hD n).closure_eq]; trivial
    exact closure_mono (Set.subset_iUnion (fun n => 𝔈.ι n '' D n) n)
      (image_closure_subset_closure_image (𝔈.ι n).continuous ⟨s, hs, rfl⟩)
  have hcl : closure (⋃ n, 𝔈.ι n '' D n) ⊆ {y | φ y = 0} :=
    closure_minimal (Set.iUnion_subset fun n => Set.image_subset_iff.2 fun s hs => hsub n s hs)
      (isClosed_eq φ.continuous continuous_const)
  rw [hdense.closure_eq] at hcl
  ext y
  simpa using hcl (Set.mem_univ y)

include hR hT in
/-- **Weak-star totality of the orbits of bounded threads** (l. 1975–1993): if a functional
`φ` with small tails annihilates, in the limit, the polynomial orbit of a bounded nonzero thread
(a nonzero vector of the bidual), then `φ = 0`. The thread is first rescaled so that its
auxiliary norms are eventually `≥ 1` (they are nondecreasing, l. 1937–1940). -/
theorem eq_zero_of_thread (hw : SeqWeights ⊤ α ω) (hω : Tendsto ω atTop atTop)
    {θ : ∀ m, 𝔯.tower.E m} (hθ : 𝔯.tower.IsThread θ) {C : ℝ} (hC : ∀ m, ‖θ m‖ ≤ C)
    (hθ0 : ∃ j, θ j ≠ 0) (φ : X →L[ℂ] ℂ) {τ : ℕ → ℝ} (hτ0 : ∀ N, 0 ≤ τ N)
    (hτ : Tendsto τ atTop (𝓝 0))
    (hφτ : ∀ N K (z : 𝔯.tower.E (N + K)), 𝔯.tower.down N K z = 0 →
      ‖φ (𝔈.ι (N + K) z)‖ ≤ τ N * ‖z‖)
    (horb : ∀ g : ℂ[X], Tendsto (fun m => φ (aeval T g (𝔈.ι m (θ m)))) atTop (𝓝 0)) :
    φ = 0 := by
  obtain ⟨j, hj⟩ := hθ0
  set a := 𝔯.tower.ny j (θ j) with ha_def
  have ha : 0 < a :=
    lt_of_le_of_ne (𝔯.tower.ny_nonneg _ _) (Ne.symm (mt (𝔯.tower.ny_eq_zero_iff j _).1 hj))
  have hai : 0 < a⁻¹ := inv_pos.2 ha
  refine 𝔯.eq_zero_of_thread_of_one_le hR hT hw hω (hθ.smul ((a⁻¹ : ℝ) : ℂ)) (C := a⁻¹ * C)
    (fun m => ?_) (j := j) (fun m hm => ?_) φ hτ0 hτ hφτ (fun g => ?_)
  · show ‖((a⁻¹ : ℝ) : ℂ) • θ m‖ ≤ a⁻¹ * C
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hai]
    exact mul_le_mul_of_nonneg_left (hC m) hai.le
  · show 1 ≤ 𝔯.tower.ny m (((a⁻¹ : ℝ) : ℂ) • θ m)
    rw [𝔯.tower.ny_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hai, ← div_eq_inv_mul,
      one_le_div ha]
    exact hθ.monotone_ny hm
  · have h := (horb g).const_mul ((a⁻¹ : ℝ) : ℂ)
    rw [mul_zero] at h
    refine h.congr fun m => ?_
    show _ = φ (aeval T g (𝔈.ι m (((a⁻¹ : ℝ) : ℂ) • θ m)))
    simp only [map_smul, smul_eq_mul]

end SeqRecord

end TransitiveOperators
