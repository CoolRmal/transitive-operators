module

public import TransitiveOperators.Spectrum.Record
public import TransitiveOperators.Spectrum.ConstructionStep

/-!
# The recursion of §7 on `L^p` towers

For a compact connected `K` with `0 ∈ K ⊆ closedBall (-1) 1` the recursion produces a
`SpecRecord p K` on the coordinates of a binary splitting tree, so that the tower embeds densely
into `L^p[0,1]` (`BinTree.exists_towerEmbedding`). With
`SpecRecord.exists_isTransitive_spectrum_eq` this gives transitive operators on `L^p[0,1]` with
spectrum `K`.

## The recursion

Level `m` is `ℓ^p` on `d m` coordinates with a nilpotent matrix `T m` (`t m = matOp p (T m)`);
level `0` is one coordinate with `T 0 = 0`. Fixed in advance: `ε n = (1/2)^n`, `γ m = ε m / 2`,
the bound `5` for all `‖t m‖` and `‖V m‖` (`‖z‖ ≤ 2` on `K`), and the invariant
`‖t m‖ ≤ 5 - (1/2)^m`. Step `m` (`exists_stepOut`, from level `m` to level `m + 1`) chooses, in
order:

1. *The resolvent bound and the modified representatives of `t m`*:
   `B m = max (∑_{j<n} 5^j (m+1)^{j+1}) (2 (m+1))` where `t m ^ n = 0`
   (`isUnit_sub_of_pow_eq_zero`, and `‖w‖ ≥ 1/(m+1)` on the zones as `0 ∈ K`);
   `exists_modFamily_uniform` gives the constant `C` of `t m`, then, with
   `A = C · 3 · max_{n<m} Mbd n` and `δ = 1 / (4 (A + 1))`, the polynomials `q i` and a radius
   `ρ'`; finally `r m = min (γ m / (A Λ + 1)) (1 / (2 B m))` with `Λ = ∑_i lipConst (q i) 6`.
2. *The middle block*: `exists_pathNilpotent` with `κ = 1/(m+1)`, `ρ` below `1/(m+1)` and all
   radii `ρ'` requested so far, `η` below `1/(8(m+1))` and all requests `1 / (2 (A + 1))` so
   far, degree and coefficient bounds covering all families `q` requested so far, and size
   `L ≥ 2 d m + 1`. The middle action `V m` (`midStep`) is `U` on lists `1` and `3` of
   `Fin 4 × Fin L` and `0` on the middle coordinates of lists `0` and `2`.
3. *The coupling*: `lemma2A_op` with `t = T m`, `V₁ = V₂ = U`,
   `θ (m+1) = (1/2)^(m+2) · min 1 (min_{i ≤ m} r i)` and
   `η (m+1) = (1/2)^(m+2) · min 1 (min_{n < m} ε n / (6 Mbd n + 1))`, giving `T (m+1)` on
   `Fin 4 × Fin L` (reindexed to `Fin (4 L)`); the children of coordinate `i` are its places in
   the first slot (list `0`) and in the last slot (list `2`) (`slotCh`).
4. *The new target family*: `OrdStep.exists_intro_bound` with `ε m / 4` gives `Mbd m`.

All requests of a step concern later steps only through finitely many numbers (minima of the
radii, of `r` and of `ε n / (6 Mbd n + 1)`, maxima of the `Mbd n`, and the requests on later
middle blocks), so the state of the recursion is a `Stage`: level `m` together with these
numbers. The recursion is `Nat.rec` on stages, each step a choice of `exists_stepOut`. The fields
of the record then follow: `inc`, `lift` from `lemma2A_op`; `intro` from step 4; `res_t` from
step 1; `res_V`, `eig` and the bound on `V` from the path lemma; `mod` from step 1 and the
polynomial bound of every later path lemma.

The black box `exists_modFamily` is not used: its constant is chosen after `δ`, while step 1
needs `δ` small against it (see `Spectrum/ModFamily.lean`).

## Organization

* `Spectrum/ModFamily.lean`: modified representatives, `C` chosen before `δ` (from Lemma 7A);
* `Spectrum/Middle.lean`: the middle action, the slot coordinates `slotCh`, and the identities
  between `coordStep` and the block matrices of Lemma 2A;
* `Spectrum/ConstructionStep.lean`: the stages and one step (`exists_stepOut`);
* this file: the recursion and the record.
-/

@[expose] public section

noncomputable section

open Filter Topology Polynomial
open scoped ENNReal

namespace TransitiveOperators

/-- The hypotheses on `K` of the construction of §7. -/
structure SpecHyp (K : Set ℂ) : Prop where
  isCompact : IsCompact K
  isConnected : IsConnected K
  zero_mem : (0 : ℂ) ∈ K
  subset : K ⊆ Metric.closedBall (-1) 1

namespace SpecHyp

variable (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤) {K : Set ℂ} (hK : SpecHyp K)

/-- The step chosen at a stage (`exists_stepOut`). -/
def nextOut {m : ℕ} (st : Stage p m) : StepOut p hp K st :=
  Classical.choice (exists_stepOut p hp hK.isCompact hK.isConnected hK.zero_mem hK.subset st)

/-- The stages of the recursion: `Stage.zero p`, then the next stage of every step. -/
def stages (m : ℕ) : Stage p m :=
  Nat.rec (motive := fun m => Stage p m) (Stage.zero p) (fun _ st => (hK.nextOut p hp st).nx) m

/-- The steps of the recursion. -/
def outs (m : ℕ) : StepOut p hp K (hK.stages p hp m) :=
  hK.nextOut p hp (hK.stages p hp m)

theorem stages_succ (m : ℕ) : hK.stages p hp (m + 1) = (hK.outs p hp m).nx := rfl

/-- The coordinates of the recursion as a binary splitting tree. -/
def tree : BinTree where
  ι m := Fin (hK.stages p hp m).d
  ch m := (hK.outs p hp m).ch
  nonempty := ⟨(⟨0, Nat.one_pos⟩ : Fin 1)⟩
  roots m := (hK.outs p hp m).roots

/-! ### What the steps request of each other -/

theorem Mbd_le_Mmax {n k : ℕ} (h : n < k) :
    (hK.outs p hp n).Mbd ≤ (hK.stages p hp k).Mmax := by
  induction k, h using Nat.le_induction with
  | base => exact (hK.outs p hp n).Mbd_le_Mmax
  | succ k _ ih => exact ih.trans (hK.outs p hp k).Mmax_le

theorem rmin_le_r {i k : ℕ} (h : i < k) : (hK.stages p hp k).rmin ≤ (hK.outs p hp i).r := by
  induction k, h using Nat.le_induction with
  | base =>
    rw [stages_succ, (hK.outs p hp i).rmin_eq]
    exact min_le_right _ _
  | succ k _ ih =>
    rw [stages_succ, (hK.outs p hp k).rmin_eq]
    exact (min_le_left _ _).trans ih

theorem etaFac_le {n k : ℕ} (h : n < k) :
    (hK.stages p hp k).etaFac ≤ (1 / 2) ^ n / (6 * (hK.outs p hp n).Mbd + 1) := by
  induction k, h using Nat.le_induction with
  | base => exact (hK.outs p hp n).etaFac_le_Mbd
  | succ k _ ih => exact (hK.outs p hp k).etaFac_le.trans ih

theorem req_mono {m k : ℕ} (h : m ≤ k) :
    (hK.stages p hp (k + 1)).ρreq ≤ (hK.stages p hp (m + 1)).ρreq ∧
      (hK.stages p hp (k + 1)).ηreq ≤ (hK.stages p hp (m + 1)).ηreq ∧
      (hK.stages p hp (m + 1)).Dreq ≤ (hK.stages p hp (k + 1)).Dreq ∧
      (hK.stages p hp (m + 1)).Areq ≤ (hK.stages p hp (k + 1)).Areq := by
  induction k, h using Nat.le_induction with
  | base => exact ⟨le_rfl, le_rfl, le_rfl, le_rfl⟩
  | succ k _ ih =>
    obtain ⟨h1, h2, h3, h4⟩ := ih
    exact ⟨(hK.outs p hp (k + 1)).ρreq_le.trans h1, (hK.outs p hp (k + 1)).ηreq_le.trans h2,
      h3.trans (hK.outs p hp (k + 1)).Dreq_le, h4.trans (hK.outs p hp (k + 1)).Areq_le⟩

/-! ### The numbers of the record -/

/-- `θ (m + 1)` is chosen at step `m`. -/
def θ : ℕ → ℝ
  | 0 => 0
  | m + 1 => (hK.outs p hp m).θ

/-- `η (m + 1)` is chosen at step `m`. -/
def η : ℕ → ℝ
  | 0 => 0
  | m + 1 => (hK.outs p hp m).ηl

theorem θ_le_one (m : ℕ) : hK.θ p hp (m + 1) ≤ (1 / 2) ^ (m + 2) :=
  (hK.outs p hp m).θ_le.trans (mul_le_of_le_one_right (by positivity)
    ((min_le_left _ _).trans (hK.stages p hp m).rmin_le_one))

theorem θ_le (m i : ℕ) (hi : i ≤ m) :
    hK.θ p hp (m + 1) ≤ (1 / 2) ^ (m + 2) * (hK.outs p hp i).r := by
  refine (hK.outs p hp m).θ_le.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rcases hi.lt_or_eq with hi | rfl
  · exact (min_le_left _ _).trans (hK.rmin_le_r p hp hi)
  · exact min_le_right _ _

theorem η_nonneg (m : ℕ) : 0 ≤ hK.η p hp m := by
  cases m with
  | zero => exact le_rfl
  | succ m => exact (hK.outs p hp m).ηl_nonneg

theorem η_le_one (m : ℕ) : hK.η p hp (m + 1) ≤ (1 / 2) ^ (m + 2) :=
  (hK.outs p hp m).ηl_le.trans
    (mul_le_of_le_one_right (by positivity) (hK.stages p hp m).etaFac_le_one)

theorem η_le (m n : ℕ) (hn : n < m) :
    6 * (hK.outs p hp n).Mbd * hK.η p hp (m + 1) ≤ (1 / 2) ^ n * (1 / 2) ^ (m + 2) := by
  have hM := (hK.outs p hp n).Mbd_nonneg
  have hx : hK.η p hp (m + 1) ≤
      (1 / 2) ^ (m + 2) * ((1 / 2) ^ n / (6 * (hK.outs p hp n).Mbd + 1)) :=
    (hK.outs p hp m).ηl_le.trans
      (mul_le_mul_of_nonneg_left (hK.etaFac_le p hp hn) (by positivity))
  have hpos : (0 : ℝ) < 6 * (hK.outs p hp n).Mbd + 1 := by linarith
  calc 6 * (hK.outs p hp n).Mbd * hK.η p hp (m + 1)
      ≤ 6 * (hK.outs p hp n).Mbd *
          ((1 / 2) ^ (m + 2) * ((1 / 2) ^ n / (6 * (hK.outs p hp n).Mbd + 1))) :=
        mul_le_mul_of_nonneg_left hx (by linarith)
    _ = (1 / 2) ^ n * (1 / 2) ^ (m + 2) *
          (6 * (hK.outs p hp n).Mbd / (6 * (hK.outs p hp n).Mbd + 1)) := by
        field_simp
    _ ≤ (1 / 2) ^ n * (1 / 2) ^ (m + 2) * 1 :=
        mul_le_mul_of_nonneg_left ((div_le_one hpos).2 (by linarith)) (by positivity)
    _ = (1 / 2) ^ n * (1 / 2) ^ (m + 2) := mul_one _

/-- Lemma 7A in the record: the modified representatives chosen at step `m` stay bounded on all
later middles, because every later path lemma meets the requests of step `m`. -/
theorem mod (m : ℕ) (f : ℂ[X]) (hf0 : f.coeff 0 = 0) (n : ℕ) (hnm : n < m)
    (hfn : ‖aeval (matOp p (hK.stages p hp m).T) f‖ ≤ 3 * (hK.outs p hp n).Mbd) :
    ∃ g : ℂ[X], g.coeff 0 = 0 ∧
      aeval (matOp p (hK.stages p hp m).T) g = aeval (matOp p (hK.stages p hp m).T) f ∧
      (∀ k, m ≤ k → ‖aeval (hK.outs p hp k).V g‖ ≤ 1) ∧
      lipConst g (5 + 1) * (hK.outs p hp m).r ≤ (1 / 2) ^ m / 2 := by
  have hfM : ‖aeval (matOp p (hK.stages p hp m).T) f‖ ≤ 3 * (hK.stages p hp m).Mmax :=
    hfn.trans (by linarith [hK.Mbd_le_Mmax p hp hnm])
  obtain ⟨N, a, q, δ, haeval, hlip, hsum, hq⟩ := (hK.outs p hp m).mod f hf0 hfM
  refine ⟨∑ i, a i • q i, ?_, haeval, fun k hk => ?_, hlip⟩
  · simp [(hq _).1]
  obtain ⟨hρ, hη, hD, hA⟩ := hK.req_mono p hp hk
  have hqk : ∀ i, ‖aeval (hK.outs p hp k).V (q i)‖ ≤
      2 * δ + (hK.stages p hp (m + 1)).ηreq := by
    intro i
    obtain ⟨hq0, hqD, hqA, hqK⟩ := hq i
    refine ((hK.outs p hp k).poly (q i) hq0 (lt_of_lt_of_le hqD hD) (hqA.trans hA) δ
      fun z hz => hqK z (hz.trans hρ)).trans ?_
    change 2 * δ + (hK.stages p hp (k + 1)).ηreq ≤ _
    linarith
  rw [map_sum]
  calc ‖∑ i, aeval (hK.outs p hp k).V (a i • q i)‖
      ≤ ∑ i, ‖aeval (hK.outs p hp k).V (a i • q i)‖ := norm_sum_le _ _
    _ ≤ ∑ i, ‖a i‖ * (2 * δ + (hK.stages p hp (m + 1)).ηreq) := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [map_smul, norm_smul]
        exact mul_le_mul_of_nonneg_left (hqk i) (norm_nonneg _)
    _ = (∑ i, ‖a i‖) * (2 * δ + (hK.stages p hp (m + 1)).ηreq) := by rw [Finset.sum_mul]
    _ ≤ 1 := hsum

/-- The record of the recursion. -/
def specRecord : SpecRecord p K where
  toStepTower := (hK.tree p hp).stepTower p hp
  t m := matOp p (hK.stages p hp m).T
  V m := (hK.outs p hp m).V
  bound := 5
  norm_t_le m := (hK.stages p hp m).norm_T_le.trans (sub_le_self _ (by positivity))
  norm_V_le m := (hK.outs p hp m).norm_V_le
  θ := hK.θ p hp
  r m := (hK.outs p hp m).r
  r_pos m := (hK.outs p hp m).r_pos
  inc m := (hK.outs p hp m).inc
  θ_le_one := hK.θ_le_one p hp
  θ_le := hK.θ_le p hp
  B m := (hK.outs p hp m).B
  res_t m := (hK.outs p hp m).res_t
  res_V m k hmk w hw := by
    obtain ⟨hu, hinv⟩ := (hK.outs p hp k).res_V m hmk w hw
    exact ⟨hu, hinv.trans (hK.outs p hp m).two_mul_le_B⟩
  r_mul_B_lt m := (hK.outs p hp m).r_mul_B_lt
  eig m := (hK.outs p hp m).eig
  ε n := (1 / 2) ^ n
  ε_pos n := by positivity
  ε_anti := fun a b hab => pow_le_pow_of_le_one (by norm_num) (by norm_num) hab
  ε_tendsto := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  Mbd n := (hK.outs p hp n).Mbd
  η := hK.η p hp
  η_nonneg := hK.η_nonneg p hp
  η_le_one := hK.η_le_one p hp
  η_le := hK.η_le p hp
  lift m := (hK.outs p hp m).lift
  intro n := (hK.outs p hp n).intro
  γ m := (1 / 2) ^ m / 2
  γ_le_one m := by
    have : ((1 : ℝ) / 2) ^ m ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    linarith
  γ_le m n hn := by
    have : ((1 : ℝ) / 2) ^ m ≤ (1 / 2) ^ n :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hn.le
    linarith
  mod m f hf0 := fun ⟨n, hnm, hfn⟩ => hK.mod p hp m f hf0 n hnm hfn

end SpecHyp

/-- **The recursion of §7.** For compact connected `K` with `0 ∈ K ⊆ closedBall (-1) 1` there is
a record on a tower that embeds densely into `L^p[0,1]`. -/
theorem exists_specRecord_funLp (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤) {K : Set ℂ}
    (hK : IsCompact K) (hKc : IsConnected K) (h0 : 0 ∈ K)
    (hK1 : K ⊆ Metric.closedBall (-1) 1) :
    ∃ 𝔯 : SpecRecord p K, Nonempty (TowerEmbedding 𝔯.J (FunLp p)) := by
  have hK' : SpecHyp K := ⟨hK, hKc, h0, hK1⟩
  exact ⟨hK'.specRecord p hp, (hK'.tree p hp).exists_towerEmbedding p hp⟩

end TransitiveOperators
