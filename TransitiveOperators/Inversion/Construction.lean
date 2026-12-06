module

public import TransitiveOperators.Spectrum.Construction
public import TransitiveOperators.Inversion.Step
public import TransitiveOperators.Inversion.Witness

/-!
# The recursion of §8 on `L^p` towers

The recursion is `Nat.rec` on the stages `InvStage p m`, each step a choice of
`exists_invStepOut`, exactly as the recursion of §7 (`Spectrum/Construction.lean`). It gives

* a record `SpecRecord p circK` (`invRecord`): all fields as in §7, except `mod`, which comes
  from the jet families of step `m` and the bounds `‖1 + U_k‖ ≤ 1 + θreq` of all later middles;
* witnesses `InvData` over the same tower (`invData`): the vectors and functionals of the
  stages; the moment bound `|f_m(A_m^{-(k+1)} x_m)| ≤ 2^(k+1) b_m` is one term of the moment
  sum of the stage, with `ρ_m ≥ 1/2`.

With the record limit of §7 and `InvData.exists_certificate` this gives on `L^p[0,1]` a
transitive `T₀` with `σ(T₀) = circK` and `x`, `Φ` with `Φ x = 1` and
`Φ((1 + T₀)^{-(k+1)} x) = 0` for all `k` (`exists_inverseCertificate_funLp`).
-/

@[expose] public section

noncomputable section

open Filter Topology Polynomial
open scoped ENNReal

namespace TransitiveOperators

namespace InvRec

variable (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤)

/-- The step chosen at a stage (`exists_invStepOut`). -/
def nextOut {m : ℕ} (st : InvStage p m) : InvStepOut p hp st :=
  Classical.choice (exists_invStepOut p hp st)

/-- The stages of the recursion. -/
def stages (m : ℕ) : InvStage p m :=
  Nat.rec (motive := fun m => InvStage p m) (InvStage.zero p) (fun _ st => (nextOut p hp st).nx) m

/-- The steps of the recursion. -/
def outs (m : ℕ) : InvStepOut p hp (stages p hp m) :=
  nextOut p hp (stages p hp m)

theorem stages_succ (m : ℕ) : stages p hp (m + 1) = (outs p hp m).nx := rfl

/-- The coordinates of the recursion as a binary splitting tree. -/
def tree : BinTree where
  ι m := Fin (stages p hp m).d
  ch m := (outs p hp m).ch
  nonempty := ⟨(⟨0, Nat.one_pos⟩ : Fin 1)⟩
  roots m := (outs p hp m).roots

theorem Mbd_le_Mmax {n k : ℕ} (h : n < k) : (outs p hp n).Mbd ≤ (stages p hp k).Mmax := by
  induction k, h using Nat.le_induction with
  | base => exact (outs p hp n).Mbd_le_Mmax
  | succ k _ ih => exact ih.trans (outs p hp k).Mmax_le

theorem rmin_le_r {i k : ℕ} (h : i < k) : (stages p hp k).rmin ≤ (outs p hp i).r := by
  induction k, h using Nat.le_induction with
  | base =>
    rw [stages_succ, (outs p hp i).rmin_eq]
    exact min_le_right _ _
  | succ k _ ih =>
    rw [stages_succ, (outs p hp k).rmin_eq]
    exact (min_le_left _ _).trans ih

theorem etaFac_le {n k : ℕ} (h : n < k) :
    (stages p hp k).etaFac ≤ (1 / 2) ^ n / (6 * (outs p hp n).Mbd + 1) := by
  induction k, h using Nat.le_induction with
  | base => exact (outs p hp n).etaFac_le_Mbd
  | succ k _ ih => exact (outs p hp k).etaFac_le.trans ih

theorem θreq_mono {m k : ℕ} (h : m ≤ k) :
    (stages p hp (k + 1)).θreq ≤ (stages p hp (m + 1)).θreq := by
  induction k, h using Nat.le_induction with
  | base => exact le_rfl
  | succ k _ ih => exact (outs p hp (k + 1)).θreq_le.trans ih

/-- `θ (m + 1)` is chosen at step `m`. -/
def θ : ℕ → ℝ
  | 0 => 0
  | m + 1 => (outs p hp m).θ

/-- `η (m + 1)` is chosen at step `m`. -/
def η : ℕ → ℝ
  | 0 => 0
  | m + 1 => (outs p hp m).ηl

theorem θ_le_one (m : ℕ) : θ p hp (m + 1) ≤ (1 / 2) ^ (m + 2) :=
  (outs p hp m).θ_le.trans (mul_le_of_le_one_right (by positivity)
    ((min_le_left _ _).trans (stages p hp m).rmin_le_one))

theorem θ_le (m i : ℕ) (hi : i ≤ m) :
    θ p hp (m + 1) ≤ (1 / 2) ^ (m + 2) * (outs p hp i).r := by
  refine (outs p hp m).θ_le.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rcases hi.lt_or_eq with hi | rfl
  · exact (min_le_left _ _).trans (rmin_le_r p hp hi)
  · exact min_le_right _ _

theorem η_nonneg (m : ℕ) : 0 ≤ η p hp m := by
  cases m with
  | zero => exact le_rfl
  | succ m => exact (outs p hp m).ηl_nonneg

theorem η_le_one (m : ℕ) : η p hp (m + 1) ≤ (1 / 2) ^ (m + 2) :=
  (outs p hp m).ηl_le.trans
    (mul_le_of_le_one_right (by positivity) (stages p hp m).etaFac_le_one)

theorem η_le (m n : ℕ) (hn : n < m) :
    6 * (outs p hp n).Mbd * η p hp (m + 1) ≤ (1 / 2) ^ n * (1 / 2) ^ (m + 2) := by
  have hM := (outs p hp n).Mbd_nonneg
  have hx : η p hp (m + 1) ≤
      (1 / 2) ^ (m + 2) * ((1 / 2) ^ n / (6 * (outs p hp n).Mbd + 1)) :=
    (outs p hp m).ηl_le.trans
      (mul_le_mul_of_nonneg_left (etaFac_le p hp hn) (by positivity))
  have hpos : (0 : ℝ) < 6 * (outs p hp n).Mbd + 1 := by linarith
  calc 6 * (outs p hp n).Mbd * η p hp (m + 1)
      ≤ 6 * (outs p hp n).Mbd *
          ((1 / 2) ^ (m + 2) * ((1 / 2) ^ n / (6 * (outs p hp n).Mbd + 1))) :=
        mul_le_mul_of_nonneg_left hx (by linarith)
    _ = (1 / 2) ^ n * (1 / 2) ^ (m + 2) *
          (6 * (outs p hp n).Mbd / (6 * (outs p hp n).Mbd + 1)) := by
        field_simp
    _ ≤ (1 / 2) ^ n * (1 / 2) ^ (m + 2) * 1 :=
        mul_le_mul_of_nonneg_left ((div_le_one hpos).2 (by linarith)) (by positivity)
    _ = (1 / 2) ^ n * (1 / 2) ^ (m + 2) := mul_one _

/-- The jet lemma in the record: the modified representatives chosen at step `m` are small on
all later middles, because every later middle meets the request `θreq` of step `m`. -/
theorem mod (m : ℕ) (f : ℂ[X]) (hf0 : f.coeff 0 = 0) (n : ℕ) (hnm : n < m)
    (hfn : ‖aeval (matOp p (stages p hp m).T) f‖ ≤ 3 * (outs p hp n).Mbd) :
    ∃ g : ℂ[X], g.coeff 0 = 0 ∧
      aeval (matOp p (stages p hp m).T) g = aeval (matOp p (stages p hp m).T) f ∧
      (∀ k, m ≤ k → ‖aeval (outs p hp k).V g‖ ≤ 1) ∧
      lipConst g (5 + 1) * (outs p hp m).r ≤ (1 / 2) ^ m / 2 := by
  have hfM : ‖aeval (matOp p (stages p hp m).T) f‖ ≤ 3 * (stages p hp m).Mmax :=
    hfn.trans (by linarith [Mbd_le_Mmax p hp hnm])
  obtain ⟨N, a, q, ε, haeval, hlip, hsum, hq⟩ := (outs p hp m).mod f hf0 hfM
  refine ⟨∑ i, a i • q i, ?_, haeval, fun k hk => ?_, hlip⟩
  · simp [(hq _).1]
  have hqk : ∀ i, ‖aeval (outs p hp k).V (q i)‖ ≤ ε := fun i =>
    (outs p hp k).poly (q i) (hq i).1 ε ((hq i).2.mono (θreq_mono p hp hk))
  rw [map_sum]
  calc ‖∑ i, aeval (outs p hp k).V (a i • q i)‖
      ≤ ∑ i, ‖aeval (outs p hp k).V (a i • q i)‖ := norm_sum_le _ _
    _ ≤ ∑ i, ‖a i‖ * ε := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [map_smul, norm_smul]
        exact mul_le_mul_of_nonneg_left (hqk i) (norm_nonneg _)
    _ = (∑ i, ‖a i‖) * ε := by rw [Finset.sum_mul]
    _ ≤ 1 := hsum

/-- The record of the recursion of §8. -/
def invRecord : SpecRecord p circK where
  toStepTower := (tree p hp).stepTower p hp
  t m := matOp p (stages p hp m).T
  V m := (outs p hp m).V
  bound := 5
  norm_t_le m := (stages p hp m).norm_T_le.trans (sub_le_self _ (by positivity))
  norm_V_le m := (outs p hp m).norm_V_le
  θ := θ p hp
  r m := (outs p hp m).r
  r_pos m := (outs p hp m).r_pos
  inc m := (outs p hp m).inc
  θ_le_one := θ_le_one p hp
  θ_le := θ_le p hp
  B m := (outs p hp m).B
  res_t m := (outs p hp m).res_t
  res_V m k hmk w hw := by
    obtain ⟨hu, hinv⟩ := (outs p hp k).res_V m hmk w hw
    exact ⟨hu, hinv.trans (outs p hp m).two_mul_le_B⟩
  r_mul_B_lt m := (outs p hp m).r_mul_B_lt
  eig m := (outs p hp m).eig
  ε n := (1 / 2) ^ n
  ε_pos n := by positivity
  ε_anti := fun a b hab => pow_le_pow_of_le_one (by norm_num) (by norm_num) hab
  ε_tendsto := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  Mbd n := (outs p hp n).Mbd
  η := η p hp
  η_nonneg := η_nonneg p hp
  η_le_one := η_le_one p hp
  η_le := η_le p hp
  lift m := (outs p hp m).lift
  intro n := (outs p hp n).intro
  γ m := (1 / 2) ^ m / 2
  γ_le_one m := by
    have : ((1 : ℝ) / 2) ^ m ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    linarith
  γ_le m n hn := by
    have : ((1 : ℝ) / 2) ^ m ≤ (1 / 2) ^ n :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hn.le
    linarith
  mod m f hf0 := fun ⟨n, hnm, hfn⟩ => mod p hp m f hf0 n hnm hfn

/-- One term of the moment sum of a stage. -/
theorem norm_mom_le {m : ℕ} (st : InvStage p m) (k : ℕ) :
    ‖st.f ((Ring.inverse (1 + matOp p st.T) ^ (k + 1)) st.x)‖ ≤
      2 ^ (k + 1) * 4 * (1 / 4) ^ m := by
  set y := ‖st.f ((Ring.inverse (1 + matOp p st.T) ^ (k + 1)) st.x)‖
  have hy : 0 ≤ y := norm_nonneg _
  have h1 : invRad m ^ (k + 1) * y ≤ invBud m := by
    refine le_trans ?_ (st.mom (k + 1))
    exact Finset.single_le_sum (f := fun j => invRad m ^ (j + 1) *
      ‖st.f ((Ring.inverse (1 + matOp p st.T) ^ (j + 1)) st.x)‖)
      (fun j _ => mul_nonneg (pow_nonneg (invRad_pos m).le _) (norm_nonneg _))
      (Finset.self_mem_range_succ k)
  have h2 : (1 / 2 : ℝ) ^ (k + 1) ≤ invRad m ^ (k + 1) :=
    pow_le_pow_left₀ (by norm_num) (by linarith [three_quarters_le_invRad m]) _
  have h3 : (1 / 2 : ℝ) ^ (k + 1) * y ≤ invBud m :=
    (mul_le_mul_of_nonneg_right h2 hy).trans h1
  have h4 : (2 : ℝ) ^ (k + 1) * (1 / 2) ^ (k + 1) = 1 := by
    rw [← mul_pow]; norm_num
  unfold invBud at h3
  calc y = 2 ^ (k + 1) * ((1 / 2) ^ (k + 1) * y) := by rw [← mul_assoc, h4, one_mul]
    _ ≤ 2 ^ (k + 1) * (4 * (1 / 4) ^ m) := mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = _ := by ring

/-- The witnesses of the recursion of §8. -/
def invData : InvData (invRecord p hp).J (invRecord p hp).t where
  x m := (stages p hp m).x
  f m := (stages p hp m).f
  f_x m := (stages p hp m).f_x
  f_J m y := (outs p hp m).f_J y
  norm_f_le m := (stages p hp m).norm_f_le.trans (by
    have : (0 : ℝ) ≤ (1 / 2) ^ m := by positivity
    linarith)
  norm_x_sub_le m := (outs p hp m).x_sub
  isUnit m := isUnit_of_isNilpotent_sub_one (by
    rw [add_sub_cancel_left]
    exact (isNilpotent_matOp_iff p _).2 (stages p hp m).isNilpotent_T)
  mom m k := norm_mom_le p (stages p hp m) k

end InvRec

/-- **The construction of §8 on `L^p[0,1]`** (in the nilpotent variable). -/
theorem exists_inverseCertificate_funLp (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤) :
    ∃ T₀ : FunLp p →L[ℂ] FunLp p, IsTransitive T₀ ∧ spectrum ℂ T₀ = circK ∧
      ∃ (x : FunLp p) (Φ : FunLp p →L[ℂ] ℂ), Φ x = 1 ∧
        ∀ k : ℕ, Φ ((Ring.inverse (1 + T₀) ^ (k + 1)) x) = 0 := by
  let 𝔯 := InvRec.invRecord p hp
  obtain ⟨𝔈⟩ : Nonempty (TowerEmbedding 𝔯.J (FunLp p)) :=
    (InvRec.tree p hp).exists_towerEmbedding p hp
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
    rwa [StepTower.iterDiag_self] at h
  obtain ⟨x, Φ, hx, hmom⟩ := (InvRec.invData p hp).exists_certificate 𝔈 hRι hT hu
  exact ⟨T₀, 𝔯.isTransitive hR hT, hσ, x, Φ, hx, hmom⟩

end TransitiveOperators
