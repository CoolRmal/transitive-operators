module

public import TransitiveOperators.Approx.FiniteBlockLineCut
public import TransitiveOperators.Approx.SpectralFeedbackIteration

/-!
# A finite collection of affine spectral cuts

The step preserving closed guards can be iterated over any finite sequence of affine
lines. The final guard keeps the spectrum in the prescribed open region and off all
of the lines.
-/

@[expose] public section

noncomputable section

open Set

namespace TransitiveOperators

universe u

/-- A real line in the complex plane with a specified origin and direction. -/
def affineRealLine (o v : ℂ) : Set ℂ := range fun t : ℝ ↦ o + v * (t : ℂ)

theorem isClosed_affineRealLine (o v : ℂ) (hv : ‖v‖ = 1) : IsClosed (affineRealLine o v) := by
  have hi : Isometry (fun t : ℝ ↦ o + v * (t : ℂ)) := by
    apply Isometry.of_dist_eq
    intro s t
    rw [dist_eq_norm, Real.dist_eq,
      show o + v * (s : ℂ) - (o + v * (t : ℂ)) = v * ((s : ℂ) - (t : ℂ)) by ring,
      norm_mul, hv, one_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  exact hi.isClosedEmbedding.isClosed_range

/-- The forbidden region after the first several lines have been cleared. -/
def affineCutGuard (U : Set ℂ) (o v : ℕ → ℂ) : ℕ → Set ℂ
  | 0 => Uᶜ
  | n + 1 => affineCutGuard U o v n ∪ affineRealLine (o n) (v n)

theorem compl_subset_affineCutGuard (U : Set ℂ) (o v : ℕ → ℂ) (n : ℕ) :
    Uᶜ ⊆ affineCutGuard U o v n := by
  induction n with
  | zero => exact Subset.rfl
  | succ n ih => exact ih.trans subset_union_left

theorem affineRealLine_subset_affineCutGuard (U : Set ℂ) (o v : ℕ → ℂ) {k n : ℕ}
    (hk : k < n) : affineRealLine (o k) (v k) ⊆ affineCutGuard U o v n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rcases (Nat.le_of_lt_succ hk).lt_or_eq with h | rfl
    · exact (ih h).trans subset_union_left
    · exact subset_union_right

theorem isClosed_affineCutGuard {U : Set ℂ} (hU : IsOpen U) {o v : ℕ → ℂ}
    (hv : ∀ k, ‖v k‖ = 1) (n : ℕ) : IsClosed (affineCutGuard U o v n) := by
  induction n with
  | zero => exact hU.isClosed_compl
  | succ n ih => exact ih.union (isClosed_affineRealLine _ _ (hv n))

/-- A spectral guard containing the complement of the label set can be enlarged by
one affine real line while the labels still belong to the original open set. -/
theorem spectralFeedbackStep_affineRealLine {U P : Set ℂ} (hU : IsOpen U)
    (hUb : Bornology.IsBounded U) (hP : IsClosed P) (hUP : Uᶜ ⊆ P)
    (o v : ℂ) (hv : ‖v‖ = 1) :
    SpectralFeedbackStep.{u} U P (P ∪ affineRealLine o v) := by
  intro H _ _ _ _ _ A hF hAP ε hε
  obtain ⟨F, hFd, hFo, hFt, hFA, _⟩ := hF
  let : ∀ k, FiniteDimensional ℂ (F k) := hFd
  have hAU : spectrum ℂ A ⊆ U := fun z hz ↦ not_not.mp fun h ↦ disjoint_left.mp hAP hz (hUP h)
  obtain ⟨n, d, B, G, hd, hB, _, hBσ, hG, hGo, hGt, hGB, hGB'⟩ :=
    exists_cut_line_preserving_closed_guard A F hFo hFt hFA o v hv hU hUb hP hAU hAP hε
  exact ⟨n, d, B, hd, hB, ⟨G, hG, hGo, hGt, hGB, hGB'⟩, hBσ⟩

/-- Any finite sequence of affine lines can be cut out of the spectrum after adjoining
scalar blocks with labels in the same bounded open region. -/
theorem exists_normalized_affine_line_cuts {H : Type u}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H]
    (A : H →L[ℂ] H) (hA : HasReducingFiniteBlocks A)
    {U : Set ℂ} (hU : IsOpen U) (hUb : Bornology.IsBounded U) (hAU : spectrum ℂ A ⊆ U)
    (o v : ℕ → ℂ) (hv : ∀ k, ‖v k‖ = 1) (n : ℕ) (ε : ℝ) (hε : 0 < ε) :
    Nonempty (NormalizedSpectralFeedback A U (affineCutGuard U o v n) ε) := by
  refine exists_normalized_finite_feedback A (affineCutGuard U o v) n (fun k _ ↦ ?_)
    hA (disjoint_compl_right_iff_subset.mpr hAU) ε hε
  exact spectralFeedbackStep_affineRealLine hU hUb (isClosed_affineCutGuard hU hv k)
    (compl_subset_affineCutGuard U o v k) (o k) (v k) (hv k)

end TransitiveOperators
