module

public import TransitiveOperators.Hypercyclic.Record
public import TransitiveOperators.Hypercyclic.Step

/-!
# The power recursion on `L^p` towers

The recursion of `Spectrum/Construction.lean` at `K = {0}` with the power stages of §10 merged
into the steps (`exists_powStepOut`). It produces a `PowRecord p` on the coordinates of a binary
splitting tree, so that the tower embeds densely into `L^p[0,1]` (`BinTree.exists_towerEmbedding`)
and `PowRecord.hasHypercyclicExponential` applies.

The state is a `PowStage` (a `Stage` and the radius requested by the previous power stage); the
recursion is `Nat.rec` on states, each step a choice of `exists_powStepOut`. The fields of the
`SpecRecord` part follow exactly as in `SpecHyp.specRecord` (the proofs below are those of
`Spectrum/Construction.lean`, for the `StepOut` part of the power steps); the power fields are
those of the steps, and `lip_le` holds because the radius `r (m + 1)` chosen at step `m + 1`
meets the request `rreq'` of step `m` (`PowStepOut.r_le_rreq`).

If `Spectrum/Construction.lean` is made generic in the step function (the recursion and the
record assembly only use the fields of `StepOut`), the first half of this file reduces to an
instance of it.
-/

@[expose] public section

noncomputable section

open Filter Topology Polynomial
open scoped ENNReal

namespace TransitiveOperators

namespace PowRec

variable (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤)

/-- The step chosen at a state (`exists_powStepOut`). -/
def nextOut {m : ℕ} (st : PowStage p m) : PowStepOut p hp st :=
  Classical.choice (exists_powStepOut p hp st)

/-- The states of the recursion. -/
def stages (m : ℕ) : PowStage p m :=
  Nat.rec (motive := fun m => PowStage p m) (PowStage.zero p) (fun _ st => (nextOut p hp st).next)
    m

/-- The steps of the recursion. -/
def outs (m : ℕ) : PowStepOut p hp (stages p hp m) :=
  nextOut p hp (stages p hp m)

theorem stages_succ (m : ℕ) : stages p hp (m + 1) = (outs p hp m).next := rfl

theorem toStage_stages_succ (m : ℕ) : (stages p hp (m + 1)).toStage = (outs p hp m).nx := rfl

/-- The coordinates of the recursion as a binary splitting tree. -/
def tree : BinTree where
  ι m := Fin (stages p hp m).d
  ch m := (outs p hp m).ch
  nonempty := ⟨(⟨0, Nat.one_pos⟩ : Fin 1)⟩
  roots m := (outs p hp m).roots

/-! ### What the steps request of each other (as in `Spectrum/Construction.lean`) -/

theorem Mbd_le_Mmax {n k : ℕ} (h : n < k) : (outs p hp n).Mbd ≤ (stages p hp k).Mmax := by
  induction k, h using Nat.le_induction with
  | base => exact (outs p hp n).Mbd_le_Mmax
  | succ k _ ih => exact ih.trans (outs p hp k).Mmax_le

theorem rmin_le_r {i k : ℕ} (h : i < k) : (stages p hp k).rmin ≤ (outs p hp i).r := by
  induction k, h using Nat.le_induction with
  | base =>
    change (outs p hp i).nx.rmin ≤ _
    rw [(outs p hp i).rmin_eq]
    exact min_le_right _ _
  | succ k _ ih =>
    change (outs p hp k).nx.rmin ≤ _
    rw [(outs p hp k).rmin_eq]
    exact (min_le_left _ _).trans ih

theorem etaFac_le {n k : ℕ} (h : n < k) :
    (stages p hp k).etaFac ≤ (1 / 2) ^ n / (6 * (outs p hp n).Mbd + 1) := by
  induction k, h using Nat.le_induction with
  | base => exact (outs p hp n).etaFac_le_Mbd
  | succ k _ ih => exact (outs p hp k).etaFac_le.trans ih

theorem req_mono {m k : ℕ} (h : m ≤ k) :
    (stages p hp (k + 1)).ρreq ≤ (stages p hp (m + 1)).ρreq ∧
      (stages p hp (k + 1)).ηreq ≤ (stages p hp (m + 1)).ηreq ∧
      (stages p hp (m + 1)).Dreq ≤ (stages p hp (k + 1)).Dreq ∧
      (stages p hp (m + 1)).Areq ≤ (stages p hp (k + 1)).Areq := by
  induction k, h using Nat.le_induction with
  | base => exact ⟨le_rfl, le_rfl, le_rfl, le_rfl⟩
  | succ k _ ih =>
    obtain ⟨h1, h2, h3, h4⟩ := ih
    exact ⟨(outs p hp (k + 1)).ρreq_le.trans h1, (outs p hp (k + 1)).ηreq_le.trans h2,
      h3.trans (outs p hp (k + 1)).Dreq_le, h4.trans (outs p hp (k + 1)).Areq_le⟩

/-! ### The numbers of the record -/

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

theorem θ_le (m i : ℕ) (hi : i ≤ m) : θ p hp (m + 1) ≤ (1 / 2) ^ (m + 2) * (outs p hp i).r := by
  refine (outs p hp m).θ_le.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rcases hi.lt_or_eq with hi | rfl
  · exact (min_le_left _ _).trans (rmin_le_r p hp hi)
  · exact min_le_right _ _

theorem η_nonneg (m : ℕ) : 0 ≤ η p hp m := by
  cases m with
  | zero => exact le_rfl
  | succ m => exact (outs p hp m).ηl_nonneg

theorem η_le_one (m : ℕ) : η p hp (m + 1) ≤ (1 / 2) ^ (m + 2) :=
  (outs p hp m).ηl_le.trans (mul_le_of_le_one_right (by positivity) (stages p hp m).etaFac_le_one)

theorem η_le (m n : ℕ) (hn : n < m) :
    6 * (outs p hp n).Mbd * η p hp (m + 1) ≤ (1 / 2) ^ n * (1 / 2) ^ (m + 2) := by
  have hM := (outs p hp n).Mbd_nonneg
  have hx : η p hp (m + 1) ≤ (1 / 2) ^ (m + 2) * ((1 / 2) ^ n / (6 * (outs p hp n).Mbd + 1)) :=
    (outs p hp m).ηl_le.trans (mul_le_mul_of_nonneg_left (etaFac_le p hp hn) (by positivity))
  have hpos : (0 : ℝ) < 6 * (outs p hp n).Mbd + 1 := by linarith
  calc 6 * (outs p hp n).Mbd * η p hp (m + 1)
      ≤ 6 * (outs p hp n).Mbd * ((1 / 2) ^ (m + 2) * ((1 / 2) ^ n / (6 * (outs p hp n).Mbd + 1))) :=
        mul_le_mul_of_nonneg_left hx (by linarith)
    _ = (1 / 2) ^ n * (1 / 2) ^ (m + 2) *
          (6 * (outs p hp n).Mbd / (6 * (outs p hp n).Mbd + 1)) := by
        field_simp
    _ ≤ (1 / 2) ^ n * (1 / 2) ^ (m + 2) * 1 :=
        mul_le_mul_of_nonneg_left ((div_le_one hpos).2 (by linarith)) (by positivity)
    _ = (1 / 2) ^ n * (1 / 2) ^ (m + 2) := mul_one _

/-- Lemma 7A in the record (as in `SpecHyp.mod`). -/
theorem mod (m : ℕ) (f : ℂ[X]) (hf0 : f.coeff 0 = 0) (n : ℕ) (hnm : n < m)
    (hfn : ‖aeval (matOp p (stages p hp m).T) f‖ ≤ 3 * (outs p hp n).Mbd) :
    ∃ g : ℂ[X], g.coeff 0 = 0 ∧
      aeval (matOp p (stages p hp m).T) g = aeval (matOp p (stages p hp m).T) f ∧
      (∀ k, m ≤ k → ‖aeval (outs p hp k).V g‖ ≤ 1) ∧
      lipConst g (5 + 1) * (outs p hp m).r ≤ (1 / 2) ^ m / 2 := by
  have hfM : ‖aeval (matOp p (stages p hp m).T) f‖ ≤ 3 * (stages p hp m).Mmax :=
    hfn.trans (by linarith [Mbd_le_Mmax p hp hnm])
  obtain ⟨N, a, q, δ, haeval, hlip, hsum, hq⟩ := (outs p hp m).mod f hf0 hfM
  refine ⟨∑ i, a i • q i, ?_, haeval, fun k hk => ?_, hlip⟩
  · simp [(hq _).1]
  obtain ⟨hρ, hη, hD, hA⟩ := req_mono p hp hk
  have hqk : ∀ i, ‖aeval (outs p hp k).V (q i)‖ ≤ 2 * δ + (stages p hp (m + 1)).ηreq := by
    intro i
    obtain ⟨hq0, hqD, hqA, hqK⟩ := hq i
    refine ((outs p hp k).poly (q i) hq0 (lt_of_lt_of_le hqD hD) (hqA.trans hA) δ
      fun z hz => hqK z (hz.trans hρ)).trans ?_
    change 2 * δ + (stages p hp (k + 1)).ηreq ≤ _
    linarith
  rw [map_sum]
  calc ‖∑ i, aeval (outs p hp k).V (a i • q i)‖
      ≤ ∑ i, ‖aeval (outs p hp k).V (a i • q i)‖ := norm_sum_le _ _
    _ ≤ ∑ i, ‖a i‖ * (2 * δ + (stages p hp (m + 1)).ηreq) := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [map_smul, norm_smul]
        exact mul_le_mul_of_nonneg_left (hqk i) (norm_nonneg _)
    _ = (∑ i, ‖a i‖) * (2 * δ + (stages p hp (m + 1)).ηreq) := by rw [Finset.sum_mul]
    _ ≤ 1 := hsum

/-- The record of the power recursion. -/
def powRecord : PowRecord p where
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
  V_eq_zero m := (outs p hp m).V_eq_zero
  μ m := (outs p hp m).μ
  deg m := (outs p hp m).deg
  ξ m := (outs p hp m).ξ
  ξ_le m := (outs p hp m).ξ_le
  tail_le m := (outs p hp m).tail_le
  lip_le m := (mul_le_mul_of_nonneg_left (outs p hp (m + 1)).r_le_rreq
    (lipConst_nonneg _ (by norm_num))).trans (outs p hp m).lip_le
  est m := (outs p hp m).est
  bnd m := (outs p hp m).bnd

end PowRec

/-- **The power recursion.** There is a power record on a tower that embeds densely into
`L^p[0,1]`. -/
theorem exists_powRecord_funLp (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤) :
    ∃ 𝔯 : PowRecord p, Nonempty (TowerEmbedding 𝔯.J (FunLp p)) :=
  ⟨PowRec.powRecord p hp, (PowRec.tree p hp).exists_towerEmbedding p hp⟩

end TransitiveOperators
