module

public import TransitiveOperators.SeqSpace.RecordLimit
public import TransitiveOperators.SeqSpace.Lipschitz
public import TransitiveOperators.SeqSpace.Truncation
public import TransitiveOperators.Basic.Transitive

/-!
# Cyclicity of the limit operator on sequence towers

Manuscript l. 619–660 (`ℓ^p`), l. 955–962 (`c₀`), l. 1016–1058 and 1084–1092 (`ℓ^1`),
l. 760–790 and 1402–1409 (the orbit estimate). Fix a record `𝔯`, a weight certificate, a dense
embedding `𝔈` into a Banach space `X`, the truncations `π`, the reference operators `R m` and
their limit `T`.

* *Orbit estimate* (`tendsto_infDist_F`, (ispseq-orbit), l. 619–622, 1402–1409): for a fixed
  group `N` and `x ∈ X`, `dist(F N K (π x), W_x(T)) → 0` as `K → ∞`. For `N + K` with
  `ρ (N + K) ≥ ‖x‖`, `mod` gives `g` with `g(t) (π x) = F (π x)`; then
  `dist ≤ ‖g(T) x - ι F(π x)‖ ≤ ‖g(T) - g(R)‖ ‖x‖ + ‖g(R) (x - ι π x)‖ ≤ γ ‖x‖ + max (Mb, 1)
  ‖x - ι π x‖`, by `norm_aeval_sub_aeval_le` with `‖T‖, ‖R‖ ≤ bound + 1`, `‖T - R‖ ≤ r`, the
  tail estimate (`Truncation.norm_sub_π_le`, with `aeval_iterDiag`) and `g(R) ι = ι g(t)`.
* *Telescoping* (`norm_ι_F_sub_le`, l. 623–655, 1046–1058, 955–961): if `‖x‖ ≤ ρ` on the group
  and `‖π N x‖_Y ≥ 1` (all cutoffs saturate at the old head), then for `K ≥ N + 1`
  `‖ι F N K (π x) - ι b N‖ ≤ ∑ ε + C_b ‖(ω δ)‖_p + 2 ‖b‖ ∑ λ ν^{-1/p} δ + ‖b‖_Y ‖(λ ω)‖_p`,
  with `C_b = lipC N K` (`SeqTower.ny_F_sub_le`): sum `approx` over the steps, write
  `DF (u, c, v) = J F v + (F u - F v, 0, 0)` and `w = J (J^K b) - (J^K b, 0, 0)`, and use the
  disjointness of difference coordinates (`SeqTower.norm_blockSum`) and
  `|φ(‖V u‖_Y) - φ(‖π N x‖_Y)| ≤ 2 ν^{-1/p} δ` (`SeqTower.pw_nuW_mul_ny_down_le`).
* *Transitivity* (`isTransitive`, l. 656–660, 1088–1092): for `x ≠ 0`, rescale so that
  `‖π N x‖_Y ≥ 1` eventually (`Truncation.exists_le_ny_π`); for a target `y = ι n s`,
  `s ∈ D n` (`recur`), along the groups `N = n + K'` with `b N = J^{K'} s` the telescoping
  bound tends to `0` (`SeqWeights.read`, `SeqWeights.target`, `exists_secNorm_le`,
  `SeqWeights.kap_lower`, summability of `ε`), so `y ∈ W_x(T)`; such `y` are dense.
-/

@[expose] public section

noncomputable section

open Filter Topology Polynomial
open scoped ENNReal NNReal

namespace TransitiveOperators

namespace SeqRecord

open TowerEmbedding

variable {p : ℝ≥0∞} [Fact (1 ≤ p)] {α ω : ℕ → ℝ} {K : Set ℂ} (𝔯 : SeqRecord p α ω K)

/-- The Lipschitz constant `C_b` of group `N` through level `N + K`. -/
def lipC (N K : ℕ) : ℝ :=
  2 * pw p (kapW α N)⁻¹ * 𝔯.tower.ny N (𝔯.b N) + ∑ i ∈ Finset.range K, 𝔯.ε (N + i + 1)

/-- The group maps are Lipschitz in the auxiliary norm with constant `lipC`. -/
theorem ny_F_sub_le (N K : ℕ) (z z' : 𝔯.tower.E (N + K)) :
    𝔯.tower.ny (N + K) (𝔯.F N K z - 𝔯.F N K z') ≤ 𝔯.lipC N K * 𝔯.tower.ny (N + K) (z - z') :=
  𝔯.tower.ny_F_sub_le 𝔯.ε_nonneg 𝔯.F_zero 𝔯.diff N K z z'

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
  {𝔈 : TowerEmbedding 𝔯.J X} (π : 𝔯.tower.Truncation 𝔈)

/-- **The telescoping estimate** (l. 623–655, 1046–1058, 955–961). -/
theorem norm_ι_F_sub_le (N : ℕ) (x : X) (hρ : ∀ K, ‖x‖ ≤ 𝔯.ρ (N + K + 1))
    (hφ : 1 ≤ 𝔯.tower.ny N (π.π N x)) (K : ℕ) (hK : N + 1 ≤ K) :
    ‖𝔈.ι (N + K) (𝔯.F N K (π.π (N + K) x)) - 𝔈.ι N (𝔯.b N)‖ ≤
      ∑ i ∈ Finset.range K, 𝔯.ε (N + i + 1) +
        𝔯.lipC N K * secNorm p (fun m => ω m * π.diffSeq x m) N K +
        2 * ‖𝔯.b N‖ *
          ∑ m ∈ Finset.Icc N (2 * N), lamW α N m * pw p (nuW α N m)⁻¹ * π.diffSeq x m +
        𝔯.tower.ny N (𝔯.b N) * secNorm p (fun m => lamW α N m * ω m) N (N + 1) := by
  sorry

variable {R : ℕ → X →L[ℂ] X} (hR : ∀ m, 𝔈.ExtendsOp m (𝔯.tower.iterDiag 𝔯.V m (𝔯.t m)) (R m))
  {T : X →L[ℂ] X} (hT : Tendsto R atTop (𝓝 T))

include hR hT in
/-- **The orbit estimate** ((ispseq-orbit), l. 619–622, 760–790, 1402–1409). -/
theorem tendsto_infDist_F (N : ℕ) (x : X) :
    Tendsto (fun K => Metric.infDist (𝔈.ι (N + K) (𝔯.F N K (π.π (N + K) x)))
      (cyclicSubspace T x : Set X)) atTop (𝓝 0) := by
  sorry

include hR hT in
/-- **Transitivity** of the limit operator (l. 656–660, 955–962, 1084–1092, 1409–1411). -/
theorem isTransitive (hw : SeqWeights p α ω) : IsTransitive T := by
  sorry

end SeqRecord

end TransitiveOperators
