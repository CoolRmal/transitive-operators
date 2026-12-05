module

public import TransitiveOperators.SeqSpace.RecordDef

/-!
# The uniform Lipschitz bound of the group maps

Manuscript l. 563–605 (`ℓ^p`), l. 951–954 (`c₀`), l. 1059–1083 (`ℓ^1`). For one group `N`
with target `b`, maps `F N K` with `F N 0 = 0` satisfying the difference inequality
(`DiffIneq`, (ispseq-diff)) have auxiliary Lipschitz constants

  `Lip_Y(F N K) ≤ C_b = 2 κ_N^{-1/p} ‖b‖_Y + ∑_{i<K} ε_{N+i+1}` (`ny_F_sub_le`),

uniformly in the starting level of a fixed target once `κ` is bounded below. The proof has
three independent parts.

* *Propagated readings* (`rho`, l. 584–589). `ρ_{j,K}` is the reading seminorm of step `N + j`
  (`h ↦ ‖V u‖_Y`, `u` the first slot) propagated to level `N + K` by the auxiliary norm
  recursion `ρ_{j,K+1}(u, c, v) = ‖(α^{1/p} ρ_{j,K}(u), (1-α)^{1/p} ρ_{j,K}(v), 0)‖_p`.
* *Disjointness* (`disjoint_le`, (ispseq-disjoint), l. 590–598):
  `‖(μ_j^{1/p} ρ_{j,K}(h))_{j<K}, ν^{1/p} ‖down h‖_Y)‖_p ≤ ‖h‖_Y`, by induction on `K` with
  `ν_{K-1} α = μ_K`, `ν_{K-1} (1 - α) = ν_K` (equality at `K = 0`).
* *Iteration* (`ny_F_sub_le_rho`, l. 600–611): the difference inequality, the identity
  `‖Δ(DF)‖_Y = ‖(α^{1/p} ‖ΔF(u)‖_Y, (1-α)^{1/p} ‖ΔF(v)‖_Y, 0)‖_p`, Minkowski for `pcomb` and
  `‖ΔH_K‖_Y ≤ 2 λ ‖b‖_Y ρ_{K,K+1}` (`ny_grpH_sub_le`) give
  `‖ΔF_K‖_Y ≤ 2 ‖b‖_Y ∑_{j} λ_j ρ_{j,K}(h) + (∑ ε) ‖h‖_Y`.
* *Hölder* (`sum_lamW_mul_rho_le`, l. 612–618): with `λ = μ/κ` and `∑_{group} μ = κ`,
  `∑_j λ_j ρ_j ≤ κ^{-1} (∑ μ_j)^{1/q} (∑ μ_j ρ_j^p)^{1/p} ≤ κ^{-1/p} ‖h‖_Y` (for `p = ∞`:
  `∑ λ_j ρ_j ≤ max ρ_j`).
-/

@[expose] public section

noncomputable section

open Filter Topology
open scoped ENNReal NNReal

namespace TransitiveOperators

namespace SeqTower

variable {p : ℝ≥0∞} [Fact (1 ≤ p)] {α ω : ℕ → ℝ} (𝔗 : SeqTower p α ω)

/-- The reading seminorm of step `N + j` propagated to level `N + K` (`0` for `K ≤ j`). -/
def rho (N j : ℕ) : ∀ K, 𝔗.E (N + K) → ℝ
  | 0 => fun _ => 0
  | K + 1 => fun h =>
    if K = j then 𝔗.ny N (𝔗.down N K ((𝔗.step (N + K)).fst h))
    else if j < K then
      pcomb p (pw p (α (N + K)) * rho N j K ((𝔗.step (N + K)).fst h))
        (pw p (1 - α (N + K)) * rho N j K ((𝔗.step (N + K)).lst h)) 0
    else 0

theorem rho_nonneg (N j K : ℕ) (h : 𝔗.E (N + K)) : 0 ≤ 𝔗.rho N j K h := by
  sorry

/-- **Disjointness** ((ispseq-disjoint), l. 590–598). -/
theorem disjoint_le (N K : ℕ) (h : 𝔗.E (N + K)) :
    ‖(WithLp.toLp p (Fin.snoc (α := fun _ => ℝ)
        (fun j : Fin K => pw p (muW α N (N + j)) * 𝔗.rho N j K h)
        (pw p (nuW α N (N + K)) * 𝔗.ny N (𝔗.down N K h))) :
      PiLp p (fun _ : Fin (K + 1) => ℝ))‖ ≤ 𝔗.ny (N + K) h := by
  sorry

/-- **Hölder** (l. 612–618): the averaged readings are bounded by `κ^{-1/p} ‖h‖_Y`. -/
theorem sum_lamW_mul_rho_le (N K : ℕ) (h : 𝔗.E (N + K)) :
    ∑ j ∈ Finset.range (min K (N + 1)), lamW α N (N + j) * 𝔗.rho N j K h ≤
      pw p (kapW α N)⁻¹ * 𝔗.ny (N + K) h := by
  sorry

/-- The target in the last slot has auxiliary norm at most `‖b‖_Y`. -/
theorem ny_tri_zero_zero_Jpow_le (N K : ℕ) (b : 𝔗.E N) :
    𝔗.ny (N + K + 1) ((𝔗.step (N + K)).tri 0 0 (Jpow 𝔗.J N K b)) ≤ 𝔗.ny N b := by
  sorry

/-- The new terms are Lipschitz in the reading of their step (l. 609–610). -/
theorem ny_grpH_sub_le (b : ∀ N, 𝔗.E N) (N K : ℕ) (z z' : 𝔗.E (N + K + 1)) :
    𝔗.ny (N + K + 1) (𝔗.grpH b N K z - 𝔗.grpH b N K z') ≤
      if K ≤ N then 2 * lamW α N (N + K) * 𝔗.ny N (b N) * 𝔗.rho N K (K + 1) (z - z') else 0 := by
  sorry

/-- **Iteration** of the difference inequality (l. 600–611). -/
theorem ny_F_sub_le_rho {b : ∀ N, 𝔗.E N} {ε : ℕ → ℝ} (hε : ∀ n, 0 ≤ ε n)
    {F : ∀ N K, 𝔗.E (N + K) → 𝔗.E (N + K)} (hF0 : ∀ N z, F N 0 z = 0)
    (hdiff : 𝔗.DiffIneq b ε F) (N K : ℕ) (z z' : 𝔗.E (N + K)) :
    𝔗.ny (N + K) (F N K z - F N K z') ≤
      2 * 𝔗.ny N (b N) *
          ∑ j ∈ Finset.range (min K (N + 1)), lamW α N (N + j) * 𝔗.rho N j K (z - z') +
        (∑ i ∈ Finset.range K, ε (N + i + 1)) * 𝔗.ny (N + K) (z - z') := by
  sorry

/-- **The uniform Lipschitz bound** ((ispseq-Lip), l. 563–566, 1074–1083):
`Lip_Y(F N K) ≤ 2 κ_N^{-1/p} ‖b N‖_Y + ∑_{i<K} ε_{N+i+1}`. -/
theorem ny_F_sub_le {b : ∀ N, 𝔗.E N} {ε : ℕ → ℝ} (hε : ∀ n, 0 ≤ ε n)
    {F : ∀ N K, 𝔗.E (N + K) → 𝔗.E (N + K)} (hF0 : ∀ N z, F N 0 z = 0)
    (hdiff : 𝔗.DiffIneq b ε F) (N K : ℕ) (z z' : 𝔗.E (N + K)) :
    𝔗.ny (N + K) (F N K z - F N K z') ≤
      (2 * pw p (kapW α N)⁻¹ * 𝔗.ny N (b N) + ∑ i ∈ Finset.range K, ε (N + i + 1)) *
        𝔗.ny (N + K) (z - z') := by
  sorry

end SeqTower

end TransitiveOperators
