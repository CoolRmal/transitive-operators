module

public import TransitiveOperators.Approx.StabilizedSpectralCells

/-!
# The final grid reduction for the finite-block approximation
-/

@[expose] public section

noncomputable section

namespace TransitiveOperators

open ContinuousLinearMap Set
open scoped ENNReal InnerProductSpace Topology

universe u

/-- The simultaneous affine-line avoidance statement used to obtain finite spectral cells. -/
def AffineLineStabilization : Prop :=
  ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] (A : H →L[ℂ] H)
    (F : ℕ → Submodule ℂ H) [∀ k, FiniteDimensional ℂ (F k)],
    Pairwise (fun k l ↦ F k ⟂ F l) → (⨆ k, F k).topologicalClosure = ⊤ →
      (∀ k x, x ∈ F k → A x ∈ F k) → (∀ k x, x ∈ F k → A.adjoint x ∈ F k) →
      ∀ {U : Set ℂ}, IsOpen U → Bornology.IsBounded U → spectrum ℂ A ⊆ U →
      ∀ (lines : List (ℂ × ℂ)), (∀ p ∈ lines, ‖p.2‖ = 1) →
      ∀ {ε : ℝ}, 0 < ε →
        ∃ (G : Type u) (_ : NormedAddCommGroup G) (_ : InnerProductSpace ℂ G)
          (_ : CompleteSpace G) (ι : Type u) (_ : Countable ι) (b : HilbertBasis ι ℂ G)
          (d : ι → ℂ) (B : WithLp 2 (H × G) →L[ℂ] WithLp 2 (H × G)),
          (∀ i, d i ∈ U) ∧ ‖B - hilbertUpperTriangularOp A 0 (diagonalOp b d)‖ < ε ∧
          spectrum ℂ B ⊆ U ∧ ∀ p ∈ lines, ∀ t : ℝ, p.1 + p.2 * (t : ℂ) ∉ spectrum ℂ B

set_option maxHeartbeats 600000 in
/-- Clearing all the lines in a finite grid allows the enlarged operator to be split into
small spectral cells. Matching the extra diagonal summands with the reserve then gives
the required nilpotent approximation in the original space. -/
theorem stabilizedFiniteBlockNilpotentApproximation_of_affineLineStabilization
    (hStabilize : AffineLineStabilization.{u}) : StabilizedFiniteBlockNilpotentApproximation.{u} := by
  intro W _ _ _ _ E _ A F _ horth htotal hA hAadj b d K hd hmul hK hKconn hK0 hKd r ρ hr hρ hσ
  let ε := (ρ - 2 * r) / 8
  have hε : 0 < ε := by dsimp [ε]; linarith
  let η := r + ε
  have hη : 0 < η := add_pos hr hε
  let U := Metric.thickening η K
  have hU : IsOpen U := Metric.isOpen_thickening
  have hUb : Bornology.IsBounded U := hK.isBounded.thickening
  have hσU : spectrum ℂ A ⊆ U := hσ.trans (Metric.thickening_mono (by dsimp [η]; linarith) K)
  let g : Riesz.Grid := ⟨ε / 2, 0⟩
  have hg : 0 < g.δ := half_pos hε
  obtain ⟨n, _, hn⟩ := g.exists_bounding_grid_box hg hUb
  let t : List ℤ := (Finset.Icc (-n) n).toList
  let vx (i : ℤ) : ℂ × ℂ := ((g.x i : ℂ), Complex.I)
  let vy (i : ℤ) : ℂ × ℂ := ((g.y i : ℂ) * Complex.I, 1)
  let lines := t.map vx ++ t.map vy
  have hlines : ∀ p ∈ lines, ‖p.2‖ = 1 := by
    intro p hp
    rcases List.mem_append.mp hp with hp | hp
    · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hp
      simp [vx]
    · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hp
      simp [vy]
  obtain ⟨G, _, _, _, ι, _, c, f, B, hf, hB, hBσ, hmiss⟩ :=
    hStabilize Eᗮ A F horth htotal hA hAadj hU hUb hσU lines hlines hε
  let : TopologicalSpace.SeparableSpace G := separableSpace_of_countable_hilbertBasis c
  have hx (i : ℤ) (hi : i ∈ Finset.Icc (-n) n) (z : ℂ) (hz : z ∈ spectrum ℂ B) :
      z.re ≠ g.x i := by
    intro he
    apply hmiss (vx i) (List.mem_append_left _ (List.mem_map_of_mem (Finset.mem_toList.mpr hi))) z.im
    have hz' : (vx i).1 + (vx i).2 * (z.im : ℂ) = z := by
      apply Complex.ext <;> simp [vx, Complex.mul_re, Complex.mul_im, he]
    rwa [hz']
  have hy (i : ℤ) (hi : i ∈ Finset.Icc (-n) n) (z : ℂ) (hz : z ∈ spectrum ℂ B) :
      z.im ≠ g.y i := by
    intro he
    apply hmiss (vy i) (List.mem_append_right _ (List.mem_map_of_mem (Finset.mem_toList.mpr hi))) z.re
    have hz' : (vy i).1 + (vy i).2 * (z.re : ℂ) = z := by
      apply Complex.ext <;> simp [vy, Complex.mul_re, Complex.mul_im, he]
    rwa [hz']
  have hgε : 2 * g.δ < 2 * ε := by change 2 * (ε / 2) < 2 * ε; linarith
  obtain ⟨N, hN, hTN⟩ := exists_nilpotent_close_of_stabilized_grid E A b c hK hKconn hK0
    hd hKd hmul hη hε hf B hB.le hBσ g hg hgε (fun z hz ↦ hn z (hBσ hz)) hx hy
  refine ⟨N, hN, hTN.trans ?_⟩
  dsimp [η, ε]
  linarith

end TransitiveOperators
