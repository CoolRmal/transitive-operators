module

public import TransitiveOperators.SeqSpace.Construction
public import TransitiveOperators.SeqSpace.Spectra
public import TransitiveOperators.Inversion.SeqStep
public import TransitiveOperators.Inversion.Witness

/-!
# The recursion of §8 on sequence-space towers

The recursion of `SeqSpace/Construction.lean` with the stages and steps of §8
(`InvSeqStage`, `exists_invSeqStepOut`): it gives a record `SeqRecord p α ω circK`
(`invSeqRecord`; all fields as in §7 except `mod`, which comes from the jet families and the
request `θreq` met by all later middles) and witnesses `InvData` over the same tower
(`invSeqData`). With the limit argument of the sequence-space records and
`InvData.exists_certificate` this gives on `ℓ^p` (`1 ≤ p < ∞`) and on `c₀` a transitive `T₀`
with `σ(T₀) = circK` and `x`, `Φ` with `Φ x = 1` and `Φ((1 + T₀)^{-(k+1)} x) = 0` for all `k`.
-/

@[expose] public section

noncomputable section

open Filter Topology Polynomial
open scoped ENNReal NNReal

namespace TransitiveOperators

/-- The hypotheses on the weights of the sequence-space construction. -/
structure InvSeqHyp (α ω : ℕ → ℝ) : Prop where
  α_pos : ∀ m, 0 < α m
  α_lt_one : ∀ m, α m < 1
  ω_pos : ∀ m, 0 < ω m

namespace InvSeqHyp

variable (p : ℝ≥0∞) [Fact (1 ≤ p)] {α ω : ℕ → ℝ} (hK : InvSeqHyp α ω)

/-- The step chosen at a stage (`exists_invSeqStepOut`). -/
def nextOut {m : ℕ} (st : InvSeqStage p m) : InvSeqStepOut p α ω st :=
  Classical.choice (exists_invSeqStepOut p α ω hK.α_pos hK.α_lt_one hK.ω_pos st)

/-- The stages of the recursion. -/
def stages (m : ℕ) : InvSeqStage p m :=
  Nat.rec (motive := fun m => InvSeqStage p m) (InvSeqStage.zero p)
    (fun _ st => (hK.nextOut p st).nx)
    m

/-- The steps of the recursion. -/
def outs (m : ℕ) : InvSeqStepOut p α ω (hK.stages p m) :=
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
  | zero => exact (InvSeqStage.zero p).one_le_d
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

theorem θreq_mono {m k : ℕ} (h : m ≤ k) :
    (hK.stages p (k + 1)).θreq ≤ (hK.stages p (m + 1)).θreq := by
  induction k, h using Nat.le_induction with
  | base => exact le_rfl
  | succ k _ ih => exact (hK.outs p (k + 1)).θreq_le.trans ih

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
    stepH α (hK.stages p (N + K)).toSeqStage (hK.outs p (N + K)).S ⟨N, by omega⟩ z =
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

/-- (ispseq-M) with the modified representatives from the jet families. `Mb` is
`1 + ∑_{K ≤ N + 1} |Pbd|` of group `N`; `g = ∑ a i • q i` from the step's `mod` at level `N + K`,
the bound on later middles from `poly` of the later steps and `θreq_mono`. -/
theorem mod (N : ℕ) : ∃ Mb : ℝ, ∀ K (z : (hK.tower p).E (N + K)),
    ‖z‖ ≤ ((N + K : ℕ) : ℝ) + 1 →
    ∃ g : ℂ[X], g.coeff 0 = 0 ∧ aeval (hK.stages p (N + K)).T g z = hK.F p N K z ∧
      (∀ y, (hK.tower p).ny (N + K) (aeval (hK.stages p (N + K)).T g y) ≤
        Mb * (hK.tower p).ny (N + K) y) ∧
      (∀ k, N + K ≤ k → ‖aeval (hK.outs p k).V g‖ ≤ 1) ∧
      lipConst g (5 + 1) * (hK.outs p (N + K)).r ≤ (1 / 2) ^ (N + K) / 2 := by
  refine ⟨∑ j ∈ Finset.range (N + 2), |hK.pbd p N j| + 1, fun K z hz => ?_⟩
  obtain ⟨n, a, q, ε, haeval, hlip, hsum, hq⟩ := (hK.outs p (N + K)).mod ⟨N, by omega⟩ z hz
  refine ⟨∑ i, a i • q i, ?_, ?_, fun y => ?_, fun k hk => ?_, hlip⟩
  · simp [(hq _).1]
  · rw [haeval]
    rfl
  · rw [haeval]
    exact ((hK.stages p (N + K)).P_ny ⟨N, by omega⟩ z y).trans
      (mul_le_mul_of_nonneg_right (hK.pbd_le_sum p N K) (norm_nonneg _))
  have hqk : ∀ i, ‖aeval (hK.outs p k).V (q i)‖ ≤ ε := fun i =>
    (hK.outs p k).poly (q i) (hq i).1 ε ((hq i).2.mono (hK.θreq_mono p hk))
  rw [map_sum]
  calc ‖∑ i, aeval (hK.outs p k).V (a i • q i)‖
      ≤ ∑ i, ‖aeval (hK.outs p k).V (a i • q i)‖ := norm_sum_le _ _
    _ ≤ ∑ i, ‖a i‖ * ε := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [map_smul, norm_smul]
        exact mul_le_mul_of_nonneg_left (hqk i) (norm_nonneg _)
    _ = (∑ i, ‖a i‖) * ε := by rw [Finset.sum_mul]
    _ ≤ 1 := hsum

/-- The record of the recursion of §8. -/
def invSeqRecord : SeqRecord p α ω circK where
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

/-- The witnesses of the recursion of §8 on sequence-space towers. -/
def invSeqData : InvData (hK.invSeqRecord p).J (hK.invSeqRecord p).t where
  x m := (hK.stages p m).x
  f m := (hK.stages p m).f
  f_x m := (hK.stages p m).f_x
  f_J m y := (hK.outs p m).f_J y
  norm_f_le m := (hK.stages p m).norm_f_le.trans (by
    have : (0 : ℝ) ≤ (1 / 2) ^ m := by positivity
    linarith)
  norm_x_sub_le m := (hK.outs p m).x_sub
  isUnit m := isUnit_of_isNilpotent_sub_one (by
    rw [add_sub_cancel_left]
    exact (hK.stages p m).isNilpotent_T)
  mom m k := norm_mom_le_of_sum _ _ _ (hK.stages p m).mom k

/-- The limit of the recursion of §8 in a space into which the tower embeds. -/
theorem exists_inverseCertificate (hw : SeqWeights p α ω) {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] [CompleteSpace X] (𝔈 : TowerEmbedding (hK.invSeqRecord p).J X) :
    ∃ T₀ : X →L[ℂ] X, IsTransitive T₀ ∧ spectrum ℂ T₀ = circK ∧
      ∃ (x : X) (Φ : X →L[ℂ] ℂ), Φ x = 1 ∧
        ∀ k : ℕ, Φ ((Ring.inverse (1 + T₀) ^ (k + 1)) x) = 0 := by
  let 𝔯 := hK.invSeqRecord p
  obtain ⟨R, hR⟩ := 𝔯.exists_ref 𝔈
  obtain ⟨T₀, hT⟩ := 𝔯.exists_tendsto_R hR
  have hσ : spectrum ℂ T₀ = circK :=
    (𝔯.spectrum_subset hR hT isCompact_circK ⟨0, zero_mem_circK⟩).antisymm
      (𝔯.subset_spectrum hR hT)
  have hu : IsUnit (1 + T₀) := by
    have hn : (-1 : ℂ) ∉ spectrum ℂ T₀ := by
      rw [hσ, mem_circK_iff]; norm_num
    have := spectrum.notMem_iff.1 hn
    rw [map_neg, map_one, ← neg_add'] at this
    simpa using this.neg
  have hRι : ∀ m y, R m (𝔈.ι m y) = 𝔈.ι m (𝔯.t m y) := by
    intro m y
    have h := hR m m le_rfl y
    rwa [SeqTower.iterDiag_self] at h
  obtain ⟨x, Φ, hx, hmom⟩ := (hK.invSeqData p).exists_certificate 𝔈 hRι hT hu
  exact ⟨T₀, 𝔯.isTransitive hR hT hw, hσ, x, Φ, hx, hmom⟩

end InvSeqHyp

/-- **The construction of §8 on `ℓ^p`**, `1 ≤ p < ∞` (in the nilpotent variable). -/
theorem exists_inverseCertificate_seqLp (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤) :
    ∃ T₀ : SeqLp p →L[ℂ] SeqLp p, IsTransitive T₀ ∧ spectrum ℂ T₀ = circK ∧
      ∃ (x : SeqLp p) (Φ : SeqLp p →L[ℂ] ℂ), Φ x = 1 ∧
        ∀ k : ℕ, Φ ((Ring.inverse (1 + T₀) ^ (k + 1)) x) = 0 := by
  rcases eq_or_ne p 1 with rfl | hp1
  · have hw := seqWeights_l1
    have hK : InvSeqHyp l1Alpha l1Omega := ⟨hw.α_pos, hw.α_lt_one, hw.ω_pos⟩
    obtain ⟨𝔈⟩ := (hK.initCoords 1).nonempty_towerEmbedding_seqLp hp
    exact hK.exists_inverseCertificate 1 hw 𝔈
  · have hw := seqWeights_lp p (lt_of_le_of_ne Fact.out hp1.symm) hp
    have hK : InvSeqHyp lpAlpha lpOmega := ⟨hw.α_pos, hw.α_lt_one, hw.ω_pos⟩
    obtain ⟨𝔈⟩ := (hK.initCoords p).nonempty_towerEmbedding_seqLp hp
    exact hK.exists_inverseCertificate p hw 𝔈

/-- **The construction of §8 on `c₀`** (in the nilpotent variable). -/
theorem exists_inverseCertificate_c0 :
    ∃ T₀ : C0 →L[ℂ] C0, IsTransitive T₀ ∧ spectrum ℂ T₀ = circK ∧
      ∃ (x : C0) (Φ : C0 →L[ℂ] ℂ), Φ x = 1 ∧
        ∀ k : ℕ, Φ ((Ring.inverse (1 + T₀) ^ (k + 1)) x) = 0 := by
  have hw := seqWeights_c0
  have hK : InvSeqHyp lpAlpha lpOmega := ⟨hw.α_pos, hw.α_lt_one, hw.ω_pos⟩
  obtain ⟨𝔈⟩ := (hK.initCoords ⊤).nonempty_towerEmbedding_c0
  exact hK.exists_inverseCertificate ⊤ hw 𝔈

end TransitiveOperators
