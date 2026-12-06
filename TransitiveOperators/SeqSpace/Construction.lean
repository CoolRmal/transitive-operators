module

public import TransitiveOperators.SeqSpace.ConstructionStep
public import TransitiveOperators.SeqSpace.Record
public import TransitiveOperators.SeqSpace.Embedding

/-!
# The recursion of §7 on sequence towers

For weights `0 < α m < 1`, `ω m > 0` and a compact connected `K` with
`0 ∈ K ⊆ closedBall (-1) 1` the recursion produces a `SeqRecord p α ω K` whose tower is in
initial-segment coordinates (`InitCoords`), hence embeds densely into `ℓ^p` (`p < ∞`) or `c₀`
(`p = ∞`). With `SeqRecord.exists_isTransitive_spectrum_eq` and a weight certificate this gives
transitive operators with spectrum `K` (`SeqSpace/Spectra.lean`).

## The recursion

`Nat.rec` on stages (`SeqStage`), each step a choice of `exists_seqStepOut`, exactly as in
`Spectrum/Construction.lean`. Level `m` of the tower is `ℓ^p(Fin (stages m).d)`, the middle of
level `m + 1` is `ℓ^p(Fin (outs m).k)`, the auxiliary norm is `‖(stages m).G ·‖`, and step `m`
is `(outs m).S`. Since `stages (m + 1) = (outs m).nx` holds by `rfl`, no casts appear.

The record is indexed by `(N, K)` with level `N + K`, the stages by the level with groups in
`Fin (m + 1)`: `F N K z = (stages (N + K)).P N z z`, `b N = (stages N).tgt N`. The conversion
rests on the identities `dense_eq`, `tgt_eq`, `rd_eq` (by induction on `K`, from
`dense_succ`, `tgt_succ`, `rd_succ`), which identify the new terms of the steps with
`SeqTower.grpH` (`stepH_eq`). The numbers: `bound = 5`, `ρ m = m + 1`, `ε n = (1/2)^n`,
`γ m = (1/2)^m / 2`; `θ`, `r`, `B` from the steps.
-/

@[expose] public section

noncomputable section

open Filter Topology Polynomial
open scoped ENNReal NNReal

namespace TransitiveOperators

/-- The hypotheses of the sequence-space construction. -/
structure SeqHyp (α ω : ℕ → ℝ) (K : Set ℂ) : Prop where
  α_pos : ∀ m, 0 < α m
  α_lt_one : ∀ m, α m < 1
  ω_pos : ∀ m, 0 < ω m
  isCompact : IsCompact K
  isConnected : IsConnected K
  zero_mem : (0 : ℂ) ∈ K
  subset : K ⊆ Metric.closedBall (-1) 1

namespace SeqHyp

variable (p : ℝ≥0∞) [Fact (1 ≤ p)] {α ω : ℕ → ℝ} {K : Set ℂ} (hK : SeqHyp α ω K)

/-- The step chosen at a stage (`exists_seqStepOut`). -/
def nextOut {m : ℕ} (st : SeqStage p m) : SeqStepOut p α ω K st :=
  Classical.choice (exists_seqStepOut p α ω hK.α_pos hK.α_lt_one hK.ω_pos hK.isCompact
    hK.isConnected hK.zero_mem hK.subset st)

/-- The stages of the recursion. -/
def stages (m : ℕ) : SeqStage p m :=
  Nat.rec (motive := fun m => SeqStage p m) (SeqStage.zero p) (fun _ st => (hK.nextOut p st).nx)
    m

/-- The steps of the recursion. -/
def outs (m : ℕ) : SeqStepOut p α ω K (hK.stages p m) :=
  hK.nextOut p (hK.stages p m)

theorem stages_succ (m : ℕ) : hK.stages p (m + 1) = (hK.outs p m).nx := rfl

/-- The tower of the recursion. -/
def tower : SeqTower p α ω where
  E m := FinLp p (Fin (hK.stages p m).d)
  M m := FinLp p (Fin (hK.outs p m).k)
  ny m z := ‖(hK.stages p m).G z‖
  ny_zero_eq _ := rfl
  α_pos := hK.α_pos
  α_lt_one := hK.α_lt_one
  ω_pos := hK.ω_pos
  step m := (hK.outs p m).S

/-- The target of group `N`. -/
def b (N : ℕ) : (hK.tower p).E N := (hK.stages p N).tgt (Fin.last N)

/-- The maps of group `N` on level `N + K`. -/
def F (N K : ℕ) (z : (hK.tower p).E (N + K)) : (hK.tower p).E (N + K) :=
  (hK.stages p (N + K)).P ⟨N, by omega⟩ z z

theorem F_zero (N : ℕ) (z : (hK.tower p).E (N + 0)) : hK.F p N 0 z = 0 := by
  show (hK.stages p N).P (Fin.last N) z z = 0
  rw [(hK.stages p N).P_last]
  rfl

/-! ### Initial-segment coordinates -/

theorem le_d (m : ℕ) : m + 1 ≤ (hK.stages p m).d := by
  induction m with
  | zero => exact (SeqStage.zero p).one_le_d
  | succ m ih => exact (Nat.succ_le_succ ih).trans (hK.outs p m).d_lt

/-- The tower is in initial-segment coordinates (the levels are `ℓ^p(Fin d)` themselves). -/
def initCoords : InitCoords p (hK.tower p).J where
  d m := (hK.stages p m).d
  d_le m := (hK.outs p m).d_lt.le
  d_tendsto := tendsto_atTop_mono (hK.le_d p) (tendsto_add_atTop_nat 1)
  e _ := LinearIsometryEquiv.refl ℂ _
  e_J m x := (hK.outs p m).S_J x

/-! ### What the steps request of each other (as in `Spectrum/Construction.lean`) -/

theorem rmin_le_r {i k : ℕ} (h : i < k) : (hK.stages p k).rmin ≤ (hK.outs p i).r := by
  induction k, h using Nat.le_induction with
  | base =>
    rw [stages_succ, (hK.outs p i).rmin_eq]
    exact min_le_right _ _
  | succ k _ ih =>
    rw [stages_succ, (hK.outs p k).rmin_eq]
    exact (min_le_left _ _).trans ih

theorem req_mono {m k : ℕ} (h : m ≤ k) :
    (hK.stages p (k + 1)).ρreq ≤ (hK.stages p (m + 1)).ρreq ∧
      (hK.stages p (k + 1)).ηreq ≤ (hK.stages p (m + 1)).ηreq ∧
      (hK.stages p (m + 1)).Dreq ≤ (hK.stages p (k + 1)).Dreq ∧
      (hK.stages p (m + 1)).Areq ≤ (hK.stages p (k + 1)).Areq := by
  induction k, h using Nat.le_induction with
  | base => exact ⟨le_rfl, le_rfl, le_rfl, le_rfl⟩
  | succ k _ ih =>
    obtain ⟨h1, h2, h3, h4⟩ := ih
    exact ⟨(hK.outs p (k + 1)).ρreq_le.trans h1, (hK.outs p (k + 1)).ηreq_le.trans h2,
      h3.trans (hK.outs p (k + 1)).Dreq_le, h4.trans (hK.outs p (k + 1)).Areq_le⟩

/-- `θ (m + 1)` is chosen at step `m`. -/
def θ : ℕ → ℝ
  | 0 => 0
  | m + 1 => (hK.outs p m).θ

theorem θ_le_one (m : ℕ) : hK.θ p (m + 1) ≤ (1 / 2) ^ (m + 2) :=
  (hK.outs p m).θ_le.trans (mul_le_of_le_one_right (by positivity)
    ((min_le_left _ _).trans (hK.stages p m).rmin_le_one))

theorem θ_le (m i : ℕ) (hi : i ≤ m) : hK.θ p (m + 1) ≤ (1 / 2) ^ (m + 2) * (hK.outs p i).r := by
  refine (hK.outs p m).θ_le.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rcases hi.lt_or_eq with hi | rfl
  · exact (min_le_left _ _).trans (hK.rmin_le_r p hi)
  · exact min_le_right _ _

/-! ### From levels to groups -/

theorem dense_eq (n K i : ℕ) :
    (hK.stages p (n + K)).dense ⟨n, by omega⟩ i =
      Jpow (hK.tower p).J n K ((hK.stages p n).dense (Fin.last n) i) := by
  induction K with
  | zero => rfl
  | succ K ih =>
    change (hK.outs p (n + K)).nx.dense (Fin.castSucc ⟨n, by omega⟩) i = _
    rw [(hK.outs p (n + K)).dense_succ, ih]
    rfl

theorem tgt_eq (N K : ℕ) :
    (hK.stages p (N + K)).tgt ⟨N, by omega⟩ = Jpow (hK.tower p).J N K (hK.b p N) := by
  induction K with
  | zero => rfl
  | succ K ih =>
    change (hK.outs p (N + K)).nx.tgt (Fin.castSucc ⟨N, by omega⟩) = _
    rw [(hK.outs p (N + K)).tgt_succ, ih]
    rfl

theorem rd_eq (N K : ℕ) (z : FinLp p (Fin (hK.stages p (N + K)).d)) :
    (hK.stages p (N + K)).rd ⟨N, by omega⟩ z = (hK.tower p).ny N ((hK.tower p).down N K z) := by
  induction K with
  | zero =>
    change (hK.stages p N).rd (Fin.last N) z = _
    rw [(hK.stages p N).rd_last]
    rfl
  | succ K ih => exact ((hK.outs p (N + K)).rd_succ ⟨N, by omega⟩ z).trans (ih _)

/-- The new terms of the steps are the new terms of the groups. -/
theorem stepH_eq (N K : ℕ) (z : (hK.tower p).E (N + K + 1)) :
    stepH α (hK.stages p (N + K)) (hK.outs p (N + K)).S ⟨N, by omega⟩ z =
      (hK.tower p).grpH (hK.b p) N K z := by
  unfold stepH SeqTower.grpH
  rw [hK.tgt_eq p N K, hK.rd_eq p N K]
  by_cases hKN : K ≤ N
  · rw [ite_eq_left (show N + K ≤ 2 * N by omega), ite_eq_left hKN]
    rfl
  · rw [ite_eq_right (show ¬ N + K ≤ 2 * N by omega), ite_eq_right hKN]
    rfl

/-! ### The fields of the record -/

/-- Every point of the dense sequence of a level is a target infinitely often. -/
theorem recur (n : ℕ) : ∃ D : Set ((hK.tower p).E n), Dense D ∧
    ∀ y ∈ D, ∀ N₀, ∃ K, N₀ ≤ K ∧ hK.b p (n + K) = Jpow (hK.tower p).J n K y := by
  refine ⟨Set.range ((hK.stages p n).dense (Fin.last n)), (hK.stages p n).dense_last, ?_⟩
  rintro _ ⟨i, rfl⟩ N₀
  obtain ⟨N, hs, hN⟩ :=
    ((frequently_seqSched_eq n i).and_eventually (eventually_ge_atTop (n + N₀))).exists
  obtain ⟨K, rfl⟩ : ∃ K, N = n + K := ⟨N - n, by omega⟩
  refine ⟨K, by omega, ?_⟩
  have h1 : (⟨(seqSched (n + K)).1, Nat.lt_succ_of_le (seqSched_fst_le _)⟩ : Fin (n + K + 1)) =
      ⟨n, by omega⟩ := Fin.ext (by simp [hs])
  have h2 : (seqSched (n + K)).2 = i := by simp [hs]
  change (hK.stages p (n + K)).tgt (Fin.last (n + K)) = _
  rw [(hK.stages p (n + K)).tgt_last, h1, h2, hK.dense_eq p n K i]

/-- (ispseq-rec) for the groups. -/
theorem approx (N K : ℕ) (z : (hK.tower p).E (N + K + 1))
    (hz : ‖z‖ ≤ ((N + K + 1 : ℕ) : ℝ) + 1) :
    ‖hK.F p N (K + 1) z - ((hK.tower p).step (N + K)).dmap (hK.F p N K) z -
      (hK.tower p).grpH (hK.b p) N K z‖ ≤ (1 / 2) ^ (N + K + 1) := by
  rw [← hK.stepH_eq p N K z]
  exact (hK.outs p (N + K)).approx ⟨N, by omega⟩ z (hz.trans (by push_cast; linarith))

/-- (ispseq-diff) for the groups. -/
theorem diff : (hK.tower p).DiffIneq (hK.b p) (fun n => (1 / 2) ^ n) (hK.F p) := by
  intro N K z z'
  rw [← hK.stepH_eq p N K z, ← hK.stepH_eq p N K z']
  exact (hK.outs p (N + K)).diff ⟨N, by omega⟩ z z'

/-- The auxiliary bound of group `N` on level `N + K`. -/
def pbd (N K : ℕ) : ℝ := (hK.stages p (N + K)).Pbd ⟨N, by omega⟩

/-- After the active steps the auxiliary bounds of a group grow by a summable amount. -/
theorem pbd_le (N j : ℕ) : hK.pbd p N (N + 1 + j) ≤ hK.pbd p N (N + 1) + (1 - (1 / 2) ^ j) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h1 : hK.pbd p N (N + 1 + j + 1) ≤
        hK.pbd p N (N + 1 + j) + (1 / 2) ^ (N + (N + 1 + j) + 1) :=
      (hK.outs p (N + (N + 1 + j))).Pbd_le ⟨N, by omega⟩ (show 2 * N < N + (N + 1 + j) by omega)
    have h2 : ((1 : ℝ) / 2) ^ (N + (N + 1 + j) + 1) ≤ (1 / 2) ^ (j + 1) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    have h3 : ((1 : ℝ) / 2) ^ (j + 1) = (1 / 2) ^ j / 2 := by ring
    rw [show N + 1 + (j + 1) = N + 1 + j + 1 by omega, pow_succ]
    linarith

/-- A uniform bound for the auxiliary bounds of a group. -/
theorem pbd_le_sum (N K : ℕ) :
    hK.pbd p N K ≤ ∑ j ∈ Finset.range (N + 2), |hK.pbd p N j| + 1 := by
  have hlow : ∀ K, K ≤ N + 1 → hK.pbd p N K ≤ ∑ j ∈ Finset.range (N + 2), |hK.pbd p N j| :=
    fun K hKN => (le_abs_self _).trans (Finset.single_le_sum (f := fun j => |hK.pbd p N j|)
      (fun j _ => abs_nonneg _) (Finset.mem_range.2 (by omega)))
  rcases le_or_gt K (N + 1) with hKN | hKN
  · linarith [hlow K hKN]
  · obtain ⟨j, rfl⟩ : ∃ j, K = N + 1 + j := ⟨K - (N + 1), by omega⟩
    have := hK.pbd_le p N j
    have := hlow (N + 1) le_rfl
    have : (0 : ℝ) ≤ (1 / 2) ^ j := by positivity
    linarith

/-- (ispseq-M) with the modified representatives of Lemma 7A. `Mb` is
`1 + ∑_{K ≤ N + 1} |Pbd|` of group `N` (`Pbd_le` after the active steps, with
`∑ (1/2)^(m+1) ≤ 1`); `g = ∑ a i • q i` from the step's `mod` at level `N + K`, with
`aeval t g = P N z` (value and auxiliary bound via `P_ny`), the bound on later middles from
`poly` of the later steps and `req_mono` (as `SpecHyp.mod`). -/
theorem mod (N : ℕ) : ∃ Mb : ℝ, ∀ K (z : (hK.tower p).E (N + K)),
    ‖z‖ ≤ ((N + K : ℕ) : ℝ) + 1 →
    ∃ g : ℂ[X], g.coeff 0 = 0 ∧ aeval (hK.stages p (N + K)).T g z = hK.F p N K z ∧
      (∀ y, (hK.tower p).ny (N + K) (aeval (hK.stages p (N + K)).T g y) ≤
        Mb * (hK.tower p).ny (N + K) y) ∧
      (∀ k, N + K ≤ k → ‖aeval (hK.outs p k).V g‖ ≤ 1) ∧
      lipConst g (5 + 1) * (hK.outs p (N + K)).r ≤ (1 / 2) ^ (N + K) / 2 := by
  refine ⟨∑ j ∈ Finset.range (N + 2), |hK.pbd p N j| + 1, fun K z hz => ?_⟩
  obtain ⟨n, a, q, δ, haeval, hlip, hsum, hq⟩ := (hK.outs p (N + K)).mod ⟨N, by omega⟩ z hz
  refine ⟨∑ i, a i • q i, ?_, ?_, fun y => ?_, fun k hk => ?_, hlip⟩
  · simp [(hq _).1]
  · rw [haeval]
    rfl
  · rw [haeval]
    exact ((hK.stages p (N + K)).P_ny ⟨N, by omega⟩ z y).trans
      (mul_le_mul_of_nonneg_right (hK.pbd_le_sum p N K) (norm_nonneg _))
  obtain ⟨hρ, hη, hD, hA⟩ := hK.req_mono p hk
  have hqk : ∀ i, ‖aeval (hK.outs p k).V (q i)‖ ≤
      2 * δ + (hK.stages p (N + K + 1)).ηreq := by
    intro i
    obtain ⟨hq0, hqD, hqA, hqK⟩ := hq i
    refine ((hK.outs p k).poly (q i) hq0 (lt_of_lt_of_le hqD hD) (hqA.trans hA) δ
      fun z hz => hqK z (hz.trans hρ)).trans ?_
    change 2 * δ + (hK.stages p (k + 1)).ηreq ≤ _
    linarith
  rw [map_sum]
  calc ‖∑ i, aeval (hK.outs p k).V (a i • q i)‖
      ≤ ∑ i, ‖aeval (hK.outs p k).V (a i • q i)‖ := norm_sum_le _ _
    _ ≤ ∑ i, ‖a i‖ * (2 * δ + (hK.stages p (N + K + 1)).ηreq) := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [map_smul, norm_smul]
        exact mul_le_mul_of_nonneg_left (hqk i) (norm_nonneg _)
    _ = (∑ i, ‖a i‖) * (2 * δ + (hK.stages p (N + K + 1)).ηreq) := by rw [Finset.sum_mul]
    _ ≤ 1 := hsum

/-- The record of the recursion. -/
def seqRecord : SeqRecord p α ω K where
  tower := hK.tower p
  t m := (hK.stages p m).T
  V m := (hK.outs p m).V
  bound := 5
  norm_t_le m := (hK.stages p m).norm_T_le.trans (sub_le_self _ (by positivity))
  ny_t_le m z := ((hK.stages p m).ny_T_le z).trans
    (mul_le_mul_of_nonneg_right (sub_le_self _ (by positivity)) (norm_nonneg _))
  norm_V_le m := (hK.outs p m).norm_V_le
  θ := hK.θ p
  r m := (hK.outs p m).r
  r_pos m := (hK.outs p m).r_pos
  inc m := (hK.outs p m).inc
  inc_ny m := (hK.outs p m).inc_ny
  θ_le_one := hK.θ_le_one p
  θ_le := hK.θ_le p
  B m := (hK.outs p m).B
  res_t m := (hK.outs p m).res_t
  res_V m k hmk w hw := by
    obtain ⟨hu, hinv⟩ := (hK.outs p k).res_V m hmk w hw
    exact ⟨hu, hinv.trans (hK.outs p m).two_mul_le_B⟩
  r_mul_B_lt m := (hK.outs p m).r_mul_B_lt
  eig m := (hK.outs p m).eig
  ρ m := (m : ℝ) + 1
  ρ_tendsto := tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
  ε n := (1 / 2) ^ n
  ε_nonneg n := by positivity
  ε_summable := summable_geometric_of_lt_one (by norm_num) (by norm_num)
  γ m := (1 / 2) ^ m / 2
  γ_tendsto := by
    have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
      (by norm_num)).div_const 2
    rwa [zero_div] at h
  b := hK.b p
  recur := hK.recur p
  F := hK.F p
  F_zero := hK.F_zero p
  approx N K z hz := hK.approx p N K z hz
  diff := hK.diff p
  mod N := hK.mod p N

end SeqHyp

/-- **The recursion of §7 on sequence towers.** -/
theorem exists_seqRecord (p : ℝ≥0∞) [Fact (1 ≤ p)] (α ω : ℕ → ℝ) (hα0 : ∀ m, 0 < α m)
    (hα1 : ∀ m, α m < 1) (hω : ∀ m, 0 < ω m) {K : Set ℂ} (hK : IsCompact K)
    (hKc : IsConnected K) (h0 : 0 ∈ K) (hK1 : K ⊆ Metric.closedBall (-1) 1) :
    ∃ 𝔯 : SeqRecord p α ω K, Nonempty (InitCoords p 𝔯.J) := by
  have hK' : SeqHyp α ω K := ⟨hα0, hα1, hω, hK, hKc, h0, hK1⟩
  exact ⟨hK'.seqRecord p, ⟨hK'.initCoords p⟩⟩

/-- The recursion for `ℓ^p`, `1 ≤ p < ∞`. -/
theorem exists_seqRecord_seqLp (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤) (α ω : ℕ → ℝ)
    (hα0 : ∀ m, 0 < α m) (hα1 : ∀ m, α m < 1) (hω : ∀ m, 0 < ω m) {K : Set ℂ}
    (hK : IsCompact K) (hKc : IsConnected K) (h0 : 0 ∈ K) (hK1 : K ⊆ Metric.closedBall (-1) 1) :
    ∃ 𝔯 : SeqRecord p α ω K, Nonempty (TowerEmbedding 𝔯.J (SeqLp p)) := by
  obtain ⟨𝔯, ⟨c⟩⟩ := exists_seqRecord p α ω hα0 hα1 hω hK hKc h0 hK1
  exact ⟨𝔯, c.nonempty_towerEmbedding_seqLp hp⟩

/-- The recursion for `c₀`. -/
theorem exists_seqRecord_c0 (α ω : ℕ → ℝ) (hα0 : ∀ m, 0 < α m) (hα1 : ∀ m, α m < 1)
    (hω : ∀ m, 0 < ω m) {K : Set ℂ} (hK : IsCompact K) (hKc : IsConnected K) (h0 : 0 ∈ K)
    (hK1 : K ⊆ Metric.closedBall (-1) 1) :
    ∃ 𝔯 : SeqRecord ⊤ α ω K, Nonempty (TowerEmbedding 𝔯.J C0) := by
  obtain ⟨𝔯, ⟨c⟩⟩ := exists_seqRecord ⊤ α ω hα0 hα1 hω hK hKc h0 hK1
  exact ⟨𝔯, c.nonempty_towerEmbedding_c0⟩

end TransitiveOperators
