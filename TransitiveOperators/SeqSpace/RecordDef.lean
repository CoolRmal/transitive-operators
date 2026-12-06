module

public import TransitiveOperators.SeqSpace.Tower
public import TransitiveOperators.Spectrum.RecordDef

/-!
# The record of the sequence-space construction

The data delivered by the recursion of §7 on sequence spaces (`SeqSpace/Construction.lean`)
and used by the limit argument (`SeqRecord.exists_isTransitive_spectrum_eq`). It combines

* the spectral data of §7 (as in `SpecRecord`, l. 1286–1416), with every operator bound on a
  level stated in *both* norms (the manuscript's `‖·‖_max`, l. 1271): the cyclic nilpotents
  `t m`, the middle actions `V m`, the increments `θ`, the radii `r`, the resolvent bounds `B`
  and the approximate eigenvectors;
* the group data of §4/§5 (l. 497–560, 543–565, 716–790): one *group* per level `N`, active on
  the steps `N, …, 2N` (the manuscript uses only `N = 2^r - 1`, l. 496; one group per level
  costs nothing and simplifies the schedule), with target `b N ∈ E N`, maps
  `F N K : E (N + K) → E (N + K)` (`F N 0 = 0`) and the properties (ispseq-rec) (`approx`),
  (ispseq-diff) and (ispseq-M)/(ispseq-ball) in the form needed by the orbit estimate
  (`mod`, with the modified representatives of Lemma 7A, l. 1349–1365, 1402–1409).

Group `N` is indexed relative to its first level: `F N K` lives on level `N + K`, the new term
of step `K` is `grpH b N K : E (N + K + 1) → E (N + K + 1)`, so that no casts between levels
are needed. The new term is `λ φ(‖V u‖_Y) w` (l. 527–531): `λ = lamW α N (N + K)`,
`φ = cutoff`, `V u = down N K u` the repeated last slot of the first slot `u` of the input, and
`w = (0, 0, J^K b)` the target in the last slot, on the active steps `K ≤ N`, and `0` after.

The record is X-independent; the space appears in the limit theorem through a
`TowerEmbedding`.
-/

@[expose] public section

noncomputable section

open Filter Topology Polynomial
open scoped ENNReal NNReal

namespace TransitiveOperators

namespace SeqTower

variable {p : ℝ≥0∞} [Fact (1 ≤ p)] {α ω : ℕ → ℝ} (𝔗 : SeqTower p α ω)

/-- The new term of group `N` at step `K` (manuscript (ispseq-H), l. 527–531). -/
def grpH (b : ∀ N, 𝔗.E N) (N K : ℕ) (z : 𝔗.E (N + K + 1)) : 𝔗.E (N + K + 1) :=
  if K ≤ N then
    ((lamW α N (N + K) * cutoff (𝔗.ny N (𝔗.down N K ((𝔗.step (N + K)).fst z))) : ℝ) : ℂ) •
      (𝔗.step (N + K)).tri 0 0 (Jpow 𝔗.J N K (b N))
  else 0

/-- The difference inequality (ispseq-diff) (manuscript l. 557–562) for a family of group
maps: `‖ΔF_{K+1}‖_Y ≤ ‖Δ(DF_K)‖_Y + ‖ΔH_K‖_Y + ε ‖Δz‖_Y` for all pairs of inputs. -/
def DiffIneq (b : ∀ N, 𝔗.E N) (ε : ℕ → ℝ) (F : ∀ N K, 𝔗.E (N + K) → 𝔗.E (N + K)) : Prop :=
  ∀ N K (z z' : 𝔗.E (N + K + 1)),
    𝔗.ny (N + K + 1) (F N (K + 1) z - F N (K + 1) z') ≤
      𝔗.ny (N + K + 1)
          ((𝔗.step (N + K)).dmap (F N K) z - (𝔗.step (N + K)).dmap (F N K) z') +
        𝔗.ny (N + K + 1) (𝔗.grpH b N K z - 𝔗.grpH b N K z') +
        ε (N + K + 1) * 𝔗.ny (N + K + 1) (z - z')

end SeqTower

/-- The data delivered by the construction of §7 on sequence-space towers. Indices: step `m`
goes from level `m` to level `m + 1`; `V m` acts on the middle of level `m + 1`. -/
structure SeqRecord (p : ℝ≥0∞) [Fact (1 ≤ p)] (α ω : ℕ → ℝ) (K : Set ℂ) where
  /-- the tower -/
  tower : SeqTower p α ω
  /-- the cyclic nilpotents of the levels -/
  t : ∀ m, tower.E m →L[ℂ] tower.E m
  /-- the middle actions -/
  V : ∀ m, tower.M m →L[ℂ] tower.M m
  /-- a bound for all `t m` (in both norms) and `V m` -/
  bound : ℝ
  norm_t_le : ∀ m, ‖t m‖ ≤ bound
  ny_t_le : ∀ m z, tower.ny m (t m z) ≤ bound * tower.ny m z
  norm_V_le : ∀ m, ‖V m‖ ≤ bound
  /-- the increments -/
  θ : ℕ → ℝ
  /-- the radii requested by the stages -/
  r : ℕ → ℝ
  r_pos : ∀ m, 0 < r m
  inc : ∀ m, ‖t (m + 1) - (tower.step m).diag (t m) (V m) (t m)‖ ≤ θ (m + 1)
  inc_ny : ∀ m z, tower.ny (m + 1) ((t (m + 1) - (tower.step m).diag (t m) (V m) (t m)) z) ≤
    θ (m + 1) * tower.ny (m + 1) z
  θ_le_one : ∀ m, θ (m + 1) ≤ (1 / 2) ^ (m + 2)
  θ_le : ∀ m i, i ≤ m → θ (m + 1) ≤ (1 / 2) ^ (m + 2) * r i
  /-- resolvent bounds on the zones, in both norms -/
  B : ℕ → ℝ
  res_t : ∀ m, ∀ w ∈ resolventZone K m,
    IsUnit (algebraMap ℂ (tower.E m →L[ℂ] tower.E m) w - t m) ∧
      ‖Ring.inverse (algebraMap ℂ (tower.E m →L[ℂ] tower.E m) w - t m)‖ ≤ B m ∧
      ∀ z, tower.ny m (Ring.inverse (algebraMap ℂ (tower.E m →L[ℂ] tower.E m) w - t m) z) ≤
        B m * tower.ny m z
  res_V : ∀ m k, m ≤ k → ∀ w ∈ resolventZone K m,
    IsUnit (algebraMap ℂ (tower.M k →L[ℂ] tower.M k) w - V k) ∧
      ‖Ring.inverse (algebraMap ℂ (tower.M k →L[ℂ] tower.M k) w - V k)‖ ≤ B m
  r_mul_B_lt : ∀ m, r m * B m < 1
  /-- approximate eigenvectors in the middles -/
  eig : ∀ m, ∀ μ ∈ K, ∃ c : tower.M m, ‖c‖ = 1 ∧ ‖V m c - μ • c‖ ≤ 2 / ((m : ℝ) + 1)
  /-- the test radii (l. 548–549, 1120) -/
  ρ : ℕ → ℝ
  ρ_tendsto : Tendsto ρ atTop atTop
  /-- the tolerances of the recursion (summable, l. 546) -/
  ε : ℕ → ℝ
  ε_nonneg : ∀ n, 0 ≤ ε n
  ε_summable : Summable ε
  /-- the error allowed for the passage from `R m` to `T` (l. 1386–1388) -/
  γ : ℕ → ℝ
  γ_tendsto : Tendsto γ atTop (𝓝 0)
  /-- the target of group `N` -/
  b : ∀ N, tower.E N
  /-- every point of a dense subset of every level recurs as a target infinitely often
  (l. 496–501, 1285–1289) -/
  recur : ∀ n, ∃ D : Set (tower.E n), Dense D ∧
    ∀ y ∈ D, ∀ N₀, ∃ K, N₀ ≤ K ∧ b (n + K) = Jpow tower.J n K y
  /-- the maps of group `N` on level `N + K` -/
  F : ∀ N K, tower.E (N + K) → tower.E (N + K)
  F_zero : ∀ N z, F N 0 z = 0
  /-- (ispseq-rec), l. 551–556 -/
  approx : ∀ N K (z : tower.E (N + K + 1)), ‖z‖ ≤ ρ (N + K + 1) →
    ‖F N (K + 1) z - (tower.step (N + K)).dmap (F N K) z - tower.grpH b N K z‖ ≤ ε (N + K + 1)
  /-- (ispseq-diff), l. 557–562 -/
  diff : tower.DiffIneq b ε F
  /-- (ispseq-M) with the modified representatives of Lemma 7A (l. 727–731, 1349–1365,
  1402–1409): on the test ball, `F N K` is a polynomial in `t (N + K)` applied to the input,
  bounded in the auxiliary norm uniformly in `K`, bounded by `1` on all later middles, and
  moving little under perturbations of size `r (N + K)`. -/
  mod : ∀ N, ∃ Mb : ℝ, ∀ K (z : tower.E (N + K)), ‖z‖ ≤ ρ (N + K) →
    ∃ g : ℂ[X], g.coeff 0 = 0 ∧ aeval (t (N + K)) g z = F N K z ∧
      (∀ y, tower.ny (N + K) (aeval (t (N + K)) g y) ≤ Mb * tower.ny (N + K) y) ∧
      (∀ k, N + K ≤ k → ‖aeval (V k) g‖ ≤ 1) ∧
      lipConst g (bound + 1) * r (N + K) ≤ γ (N + K)

namespace SeqRecord

variable {p : ℝ≥0∞} [Fact (1 ≤ p)] {α ω : ℕ → ℝ} {K : Set ℂ} (𝔯 : SeqRecord p α ω K)

/-- The embeddings of the tower. -/
abbrev J (m : ℕ) : 𝔯.tower.E m →ₗᵢ[ℂ] 𝔯.tower.E (m + 1) := 𝔯.tower.J m

end SeqRecord

end TransitiveOperators
