module

public import TransitiveOperators.Matrix.Lemma2AOp

/-!
# Lemma 2A with linear lifts and range information

The sequence-space step (manuscript l. 1272–1284, and l. 663–673 for §4) needs more from
Lemma 2A than `lemma2A_op` states:

* **linear lifts.** The old multipliers form a Lipschitz field `z ↦ P z` with values in
  `{f(t) : f(0) = 0}`; it is lifted by `Q_S(z) = ψ(z) Λ_S(P(u), P(v))` (l. 735–746), which is
  Lipschitz only if `Λ_S` is *linear* in the pair of actions. Here `Λ` is a linear map from
  pairs of matrices to polynomials; on pairs `(f(t), g(t))` it lifts to `aeval S (Λ (·, ·))`
  with the error of `lemma2A_op`. (The proof of `lemma2A_op` already lifts a basis of the pairs
  and extends linearly; it only has to be repackaged.)
* **ranges** (l. 1275–1279, the sequence version of (ispseq-range), l. 668–671). For `L ≥ 3d`:
  a vector with nonzero first slot is not in `ran S^{4d}`, and the last slot lies in
  `ran S^{8d}`. In the interleaved order `listEquiv` the cyclic nilpotent of the proof of
  `lemma2A` is `ShiftLike`, so `ran S₀^k` is spanned by the coordinates `≥ k`; the first slot
  occupies the interleaved positions `4 i + 3 < 4 d` (`i < d`), the last slot the positions
  `4 i + 2 ≥ 4 (L - d) + 2 ≥ 8 d` (`L - d ≤ i < L`); the block conjugations of the proof
  preserve these position sets.

With `k = 4d - 1` these are exactly the support and value conditions of the interpolation
lemma (`exists_interpolation`, `8d ≥ 2k + 1`). Reachability (the last conclusion of
`lemma2A`) follows from the two range statements and cyclicity.
-/

@[expose] public section

noncomputable section

open Polynomial Matrix
open scoped ENNReal Topology

namespace TransitiveOperators

/-- **Lemma 2A, sequence version** (manuscript l. 663–673, 1272–1284): cyclic nilpotents `S`
arbitrarily close to `slotBlocks h t V₁ V₂`, with a *linear* lift `Λ` of the pairs of
polynomial actions of `t` on the two slots, and the range conditions for `L ≥ 3 d`. -/
theorem lemma2A_range (p : ℝ≥0∞) [Fact (1 ≤ p)] {d L : ℕ} (h : 2 * d ≤ L) (hL : 3 * d ≤ L)
    (t : Matrix (Fin d) (Fin d) ℂ) (ht : IsNilpotent t) (V₁ V₂ : Matrix (Fin L) (Fin L) ℂ)
    (hV₁ : IsNilpotent V₁) (hV₂ : IsNilpotent V₂) {θ η : ℝ} (hθ : 0 < θ) (hη : 0 < η) :
    ∃ S : Matrix (Fin 4 × Fin L) (Fin 4 × Fin L) ℂ, IsCyclicNilpotent S ∧
      ‖matOp p S - matOp p (slotBlocks h t V₁ V₂)‖ ≤ θ ∧
      (∃ Λ : Matrix (Fin d) (Fin d) ℂ × Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] ℂ[X],
        ∀ f g : ℂ[X], f.coeff 0 = 0 → g.coeff 0 = 0 →
          (Λ (aeval t f, aeval t g)).coeff 0 = 0 ∧
          ‖matOp p (aeval S (Λ (aeval t f, aeval t g))) -
              matOp p (slotTarget h (aeval t f) (aeval t g))‖ ≤
            η * (‖matOp p (aeval t f)‖ + ‖matOp p (aeval t g)‖)) ∧
      (∀ z : Fin 4 × Fin L → ℂ, (∃ j, z (slotFirst h j) ≠ 0) →
        z ∉ LinearMap.range (Matrix.mulVecLin (S ^ (4 * d)))) ∧
      ∀ w : Fin d → ℂ,
        placeVec (slotLast h) w ∈ LinearMap.range (Matrix.mulVecLin (S ^ (8 * d))) := by
  -- Lemma 2A with ranges for the pairs of `exists_pairs_linearLift`, with operator-norm balls
  obtain ⟨pairs, δ, hδ0, hpairs, hlin⟩ := exists_pairs_linearLift p h t hη
  let N := matOp p ⁻¹' Metric.ball (matOp p (slotBlocks h t V₁ V₂)) θ
  have hN : N ∈ 𝓝 (slotBlocks h t V₁ V₂) :=
    (continuous_matOp p).continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds _ hθ)
  let G : ℂ[X] × ℂ[X] → Set (Matrix (Fin 4 × Fin L) (Fin 4 × Fin L) ℂ) := fun pq =>
    matOp p ⁻¹' Metric.ball (matOp p (slotTarget h (aeval t pq.1) (aeval t pq.2))) δ
  have hG : ∀ pq ∈ pairs, G pq ∈ 𝓝 (slotTarget h (aeval t pq.1) (aeval t pq.2)) := fun _ _ =>
    (continuous_matOp p).continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds _ hδ0)
  obtain ⟨S, hSN, hScyc, hSlift, -, hfirst, hlast⟩ :=
    lemma2A_ranges h t ht V₁ V₂ hV₁ hV₂ pairs hpairs N hN G hG
  refine ⟨S, hScyc, ?_, hlin S fun pq hpq => ?_, hfirst, fun w => ?_⟩
  · have hS := Metric.mem_ball.mp hSN
    rw [dist_eq_norm] at hS
    exact hS.le
  · obtain ⟨F, hF0, hF⟩ := hSlift pq hpq
    exact ⟨F, hF0, by simpa [G, dist_eq_norm] using hF⟩
  · -- `8 d ≤ 4 (L - d)` since `3 d ≤ L`, so the range of `S ^ (4 (L - d))` is the smaller one
    obtain ⟨u, hu⟩ := LinearMap.mem_range.1 (hlast w)
    refine LinearMap.mem_range.2 ⟨(S ^ (4 * (L - d) - 8 * d)) *ᵥ u, ?_⟩
    rw [Matrix.mulVecLin_apply] at hu ⊢
    rw [Matrix.mulVec_mulVec, ← pow_add, Nat.add_sub_cancel' (by omega), hu]

end TransitiveOperators
