module

public import TransitiveOperators.Spectrum.Construction

/-!
# The recursion of §7 with decorated stages

Sections 3, 7 and 12 of the manuscript. The graded constructions of §12 run the recursion of §7
with `K = {0}` and zero middle actions, but every stage carries extra data (a grading, and in the
prime case the bookkeeping of the recovery requirements), and every step has to respect it. This
file separates the assembly of `Spectrum/Construction.lean` from the particular choice of the
steps.

A `DecRun` consists of

* a type `D m st` of *decorations* of the stages `st : Stage p m`;
* an initial stage `st₀` (with at least one coordinate) and a decoration of it;
* a choice `next` of a step `StepOut p hp K st` at every decorated stage, together with a
  decoration of the next stage.

The decorated stages are defined by `Nat.rec` exactly as in `Construction.lean`, and so are the
binary splitting tree and the record: the proofs below are those of `Construction.lean` with the
stages and steps of the run in place of those of `SpecHyp`. In particular nothing about the
record depends on the decorations; the graded constructions (`SquareConstruction.lean`,
`PrimeConstruction.lean`) choose `next` from their own step lemmas and read the extra structure
of the record (gradings, recovery estimates) off the decorations and the chosen steps.
-/

@[expose] public section

noncomputable section

open Filter Topology Polynomial
open scoped ENNReal

namespace TransitiveOperators

/-- A run of the recursion of §7 whose stages carry decorations `D m st`. -/
structure DecRun (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤) (K : Set ℂ) where
  /-- the decorations of the stages -/
  D : ∀ m, Stage p m → Type
  /-- the initial stage -/
  st₀ : Stage p 0
  d_pos : 0 < st₀.d
  /-- the decoration of the initial stage -/
  d₀ : D 0 st₀
  /-- the step chosen at a decorated stage, with the decoration of the next stage -/
  next : ∀ m (st : Stage p m), D m st → (o : StepOut p hp K st) × D (m + 1) o.nx

namespace DecRun

variable {p : ℝ≥0∞} [Fact (1 ≤ p)] {hp : p ≠ ⊤} {K : Set ℂ} (R : DecRun p hp K)

/-- The decorated stages of the run. -/
def stage (m : ℕ) : (st : Stage p m) × R.D m st :=
  Nat.rec (motive := fun m => (st : Stage p m) × R.D m st) ⟨R.st₀, R.d₀⟩
    (fun m s => ⟨(R.next m s.1 s.2).1.nx, (R.next m s.1 s.2).2⟩) m

/-- The stages of the run. -/
def stages (m : ℕ) : Stage p m := (R.stage m).1

/-- The decorations of the stages. -/
def decs (m : ℕ) : R.D m (R.stages m) := (R.stage m).2

/-- The steps of the run. -/
def outs (m : ℕ) : StepOut p hp K (R.stages m) := (R.next m (R.stages m) (R.decs m)).1

theorem stages_zero : R.stages 0 = R.st₀ := rfl

theorem stages_succ (m : ℕ) : R.stages (m + 1) = (R.outs m).nx := rfl

/-- The coordinates of the run as a binary splitting tree. -/
def tree : BinTree where
  ι m := Fin (R.stages m).d
  ch m := (R.outs m).ch
  nonempty := ⟨⟨0, R.d_pos⟩⟩
  roots m := (R.outs m).roots

/-! ### What the steps request of each other (as in `Construction.lean`) -/

theorem Mbd_le_Mmax {n k : ℕ} (h : n < k) : (R.outs n).Mbd ≤ (R.stages k).Mmax := by
  induction k, h using Nat.le_induction with
  | base => exact (R.outs n).Mbd_le_Mmax
  | succ k _ ih => exact ih.trans (R.outs k).Mmax_le

theorem rmin_le_r {i k : ℕ} (h : i < k) : (R.stages k).rmin ≤ (R.outs i).r := by
  induction k, h using Nat.le_induction with
  | base =>
    rw [stages_succ, (R.outs i).rmin_eq]
    exact min_le_right _ _
  | succ k _ ih =>
    rw [stages_succ, (R.outs k).rmin_eq]
    exact (min_le_left _ _).trans ih

theorem etaFac_le {n k : ℕ} (h : n < k) :
    (R.stages k).etaFac ≤ (1 / 2) ^ n / (6 * (R.outs n).Mbd + 1) := by
  induction k, h using Nat.le_induction with
  | base => exact (R.outs n).etaFac_le_Mbd
  | succ k _ ih => exact (R.outs k).etaFac_le.trans ih

theorem req_mono {m k : ℕ} (h : m ≤ k) :
    (R.stages (k + 1)).ρreq ≤ (R.stages (m + 1)).ρreq ∧
      (R.stages (k + 1)).ηreq ≤ (R.stages (m + 1)).ηreq ∧
      (R.stages (m + 1)).Dreq ≤ (R.stages (k + 1)).Dreq ∧
      (R.stages (m + 1)).Areq ≤ (R.stages (k + 1)).Areq := by
  induction k, h using Nat.le_induction with
  | base => exact ⟨le_rfl, le_rfl, le_rfl, le_rfl⟩
  | succ k _ ih =>
    obtain ⟨h1, h2, h3, h4⟩ := ih
    exact ⟨(R.outs (k + 1)).ρreq_le.trans h1, (R.outs (k + 1)).ηreq_le.trans h2,
      h3.trans (R.outs (k + 1)).Dreq_le, h4.trans (R.outs (k + 1)).Areq_le⟩

/-! ### The numbers of the record -/

/-- `θ (m + 1)` is chosen at step `m`. -/
def θ : ℕ → ℝ
  | 0 => 0
  | m + 1 => (R.outs m).θ

/-- `η (m + 1)` is chosen at step `m`. -/
def η : ℕ → ℝ
  | 0 => 0
  | m + 1 => (R.outs m).ηl

theorem θ_le_one (m : ℕ) : R.θ (m + 1) ≤ (1 / 2) ^ (m + 2) :=
  (R.outs m).θ_le.trans (mul_le_of_le_one_right (by positivity)
    ((min_le_left _ _).trans (R.stages m).rmin_le_one))

theorem θ_le (m i : ℕ) (hi : i ≤ m) : R.θ (m + 1) ≤ (1 / 2) ^ (m + 2) * (R.outs i).r := by
  refine (R.outs m).θ_le.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rcases hi.lt_or_eq with hi | rfl
  · exact (min_le_left _ _).trans (R.rmin_le_r hi)
  · exact min_le_right _ _

theorem η_nonneg (m : ℕ) : 0 ≤ R.η m := by
  cases m with
  | zero => exact le_rfl
  | succ m => exact (R.outs m).ηl_nonneg

theorem η_le_one (m : ℕ) : R.η (m + 1) ≤ (1 / 2) ^ (m + 2) :=
  (R.outs m).ηl_le.trans (mul_le_of_le_one_right (by positivity) (R.stages m).etaFac_le_one)

theorem η_le (m n : ℕ) (hn : n < m) :
    6 * (R.outs n).Mbd * R.η (m + 1) ≤ (1 / 2) ^ n * (1 / 2) ^ (m + 2) := by
  have hM := (R.outs n).Mbd_nonneg
  have hx : R.η (m + 1) ≤ (1 / 2) ^ (m + 2) * ((1 / 2) ^ n / (6 * (R.outs n).Mbd + 1)) :=
    (R.outs m).ηl_le.trans (mul_le_mul_of_nonneg_left (R.etaFac_le hn) (by positivity))
  have hpos : (0 : ℝ) < 6 * (R.outs n).Mbd + 1 := by linarith
  calc 6 * (R.outs n).Mbd * R.η (m + 1)
      ≤ 6 * (R.outs n).Mbd * ((1 / 2) ^ (m + 2) * ((1 / 2) ^ n / (6 * (R.outs n).Mbd + 1))) :=
        mul_le_mul_of_nonneg_left hx (by linarith)
    _ = (1 / 2) ^ n * (1 / 2) ^ (m + 2) * (6 * (R.outs n).Mbd / (6 * (R.outs n).Mbd + 1)) := by
        field_simp
    _ ≤ (1 / 2) ^ n * (1 / 2) ^ (m + 2) * 1 :=
        mul_le_mul_of_nonneg_left ((div_le_one hpos).2 (by linarith)) (by positivity)
    _ = (1 / 2) ^ n * (1 / 2) ^ (m + 2) := mul_one _

/-- Lemma 7A in the record (as in `Construction.lean`). -/
theorem mod (m : ℕ) (f : ℂ[X]) (hf0 : f.coeff 0 = 0) (n : ℕ) (hnm : n < m)
    (hfn : ‖aeval (matOp p (R.stages m).T) f‖ ≤ 3 * (R.outs n).Mbd) :
    ∃ g : ℂ[X], g.coeff 0 = 0 ∧
      aeval (matOp p (R.stages m).T) g = aeval (matOp p (R.stages m).T) f ∧
      (∀ k, m ≤ k → ‖aeval (R.outs k).V g‖ ≤ 1) ∧
      lipConst g (5 + 1) * (R.outs m).r ≤ (1 / 2) ^ m / 2 := by
  have hfM : ‖aeval (matOp p (R.stages m).T) f‖ ≤ 3 * (R.stages m).Mmax :=
    hfn.trans (by linarith [R.Mbd_le_Mmax hnm])
  obtain ⟨N, a, q, δ, haeval, hlip, hsum, hq⟩ := (R.outs m).mod f hf0 hfM
  refine ⟨∑ i, a i • q i, ?_, haeval, fun k hk => ?_, hlip⟩
  · simp [(hq _).1]
  obtain ⟨hρ, hη, hD, hA⟩ := R.req_mono hk
  have hqk : ∀ i, ‖aeval (R.outs k).V (q i)‖ ≤ 2 * δ + (R.stages (m + 1)).ηreq := by
    intro i
    obtain ⟨hq0, hqD, hqA, hqK⟩ := hq i
    refine ((R.outs k).poly (q i) hq0 (lt_of_lt_of_le hqD hD) (hqA.trans hA) δ
      fun z hz => hqK z (hz.trans hρ)).trans ?_
    change 2 * δ + (R.stages (k + 1)).ηreq ≤ _
    linarith
  rw [map_sum]
  calc ‖∑ i, aeval (R.outs k).V (a i • q i)‖
      ≤ ∑ i, ‖aeval (R.outs k).V (a i • q i)‖ := norm_sum_le _ _
    _ ≤ ∑ i, ‖a i‖ * (2 * δ + (R.stages (m + 1)).ηreq) := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [map_smul, norm_smul]
        exact mul_le_mul_of_nonneg_left (hqk i) (norm_nonneg _)
    _ = (∑ i, ‖a i‖) * (2 * δ + (R.stages (m + 1)).ηreq) := by rw [Finset.sum_mul]
    _ ≤ 1 := hsum

/-- The record of the run. -/
def specRecord : SpecRecord p K where
  toStepTower := R.tree.stepTower p hp
  t m := matOp p (R.stages m).T
  V m := (R.outs m).V
  bound := 5
  norm_t_le m := (R.stages m).norm_T_le.trans (sub_le_self _ (by positivity))
  norm_V_le m := (R.outs m).norm_V_le
  θ := R.θ
  r m := (R.outs m).r
  r_pos m := (R.outs m).r_pos
  inc m := (R.outs m).inc
  θ_le_one := R.θ_le_one
  θ_le := R.θ_le
  B m := (R.outs m).B
  res_t m := (R.outs m).res_t
  res_V m k hmk w hw := by
    obtain ⟨hu, hinv⟩ := (R.outs k).res_V m hmk w hw
    exact ⟨hu, hinv.trans (R.outs m).two_mul_le_B⟩
  r_mul_B_lt m := (R.outs m).r_mul_B_lt
  eig m := (R.outs m).eig
  ε n := (1 / 2) ^ n
  ε_pos n := by positivity
  ε_anti := fun a b hab => pow_le_pow_of_le_one (by norm_num) (by norm_num) hab
  ε_tendsto := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  Mbd n := (R.outs n).Mbd
  η := R.η
  η_nonneg := R.η_nonneg
  η_le_one := R.η_le_one
  η_le := R.η_le
  lift m := (R.outs m).lift
  intro n := (R.outs n).intro
  γ m := (1 / 2) ^ m / 2
  γ_le_one m := by
    have : ((1 : ℝ) / 2) ^ m ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    linarith
  γ_le m n hn := by
    have : ((1 : ℝ) / 2) ^ m ≤ (1 / 2) ^ n :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hn.le
    linarith
  mod m f hf0 := fun ⟨n, hnm, hfn⟩ => R.mod m f hf0 n hnm hfn

theorem specRecord_t (m : ℕ) : R.specRecord.t m = matOp p (R.stages m).T := rfl

theorem specRecord_V (m : ℕ) : R.specRecord.V m = (R.outs m).V := rfl

theorem specRecord_r (m : ℕ) : R.specRecord.r m = (R.outs m).r := rfl

theorem specRecord_bound : R.specRecord.bound = 5 := rfl

/-- The tower of the run embeds densely into `L^p[0,1]`. -/
theorem exists_towerEmbedding : Nonempty (TowerEmbedding R.specRecord.J (FunLp p)) :=
  R.tree.exists_towerEmbedding p hp

end DecRun

end TransitiveOperators
