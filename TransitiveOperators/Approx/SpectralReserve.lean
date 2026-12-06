module

public import TransitiveOperators.Approx.Diagonal

/-!
# Absorbing scalar summands near a diagonal spectrum

A diagonal with infinite repetitions can absorb a second countable diagonal whose
entries are close to its spectrum. The original diagonal occurs in the enlarged operator.
-/

@[expose] public section

noncomputable section

open ContinuousLinearMap Set Topology
open scoped ENNReal

namespace TransitiveOperators

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F] {ι : Type*} [Countable ι]

/-- Adding countably many nearby diagonal entries changes a repeated diagonal by at most
the matching tolerance after a unitary change of coordinates. -/
theorem exists_unitary_norm_conj_diagonalOp_sub_le_of_nearby_extension
    (b : HilbertBasis ℕ ℂ E) (b' : HilbertBasis (ℕ ⊕ ι) ℂ F)
    {d : ℕ → ℂ} {c : ι → ℂ} {K : Set ℂ} (hK : IsCompact K)
    (hd : Memℓp d ∞) (hKd : closure (Set.range d) = K)
    (hmul : ∀ i, {j | d j = d i}.Infinite) {η : ℝ} (hη : 0 < η)
    (hc : ∀ i, ∃ z ∈ K, ‖c i - z‖ < η) :
    ∃ U : E ≃ₗᵢ[ℂ] F,
      ‖U.conjStarAlgEquiv (diagonalOp b d) - diagonalOp b' (Sum.elim d c)‖ ≤ η := by
  let e : ℕ ⊕ ι → ℂ := Sum.elim d c
  obtain ⟨L, hL⟩ := isBounded_iff_forall_norm_le.mp hK.isBounded
  have hdK (n : ℕ) : d n ∈ K := hKd ▸ subset_closure (Set.mem_range_self n)
  have he : Memℓp e ∞ := memℓp_infty_of_norm_le (M := L + η) (by
    rintro (n | i)
    · exact (hL (d n) (hdK n)).trans (le_add_of_nonneg_right hη.le)
    · obtain ⟨z, hz, hzc⟩ := hc i
      change ‖c i‖ ≤ L + η
      calc
        ‖c i‖ ≤ ‖c i - z‖ + ‖z‖ := norm_le_norm_sub_add _ _
        _ ≤ L + η := by linarith [hL z hz])
  have hnear₁ (n : ℕ) : {j | ‖d n - e j‖ ≤ η}.Infinite := by
    refine ((hmul n).image Sum.inl_injective.injOn).mono ?_
    rintro j ⟨k, hk, rfl⟩
    change ‖d n - d k‖ ≤ η
    rw [show d k = d n from hk, sub_self, norm_zero]
    exact hη.le
  have hnear₂ (j : ℕ ⊕ ι) : {i | ‖d i - e j‖ ≤ η}.Infinite := by
    cases j with
    | inl n =>
      refine (hmul n).mono fun i hi ↦ ?_
      change ‖d i - d n‖ ≤ η
      rw [show d i = d n from hi, sub_self, norm_zero]
      exact hη.le
    | inr i =>
      obtain ⟨z, hz, hzi⟩ := hc i
      have hz' : z ∈ closure (Set.range d) := hKd.symm ▸ hz
      have hr : 0 < η - ‖c i - z‖ := sub_pos.mpr hzi
      refine (infinite_setOf_norm_sub_lt_of_infinite_fiber hmul hz' hr).mono fun n hn ↦ ?_
      change ‖d n - z‖ < η - ‖c i - z‖ at hn
      change ‖d n - c i‖ ≤ η
      calc
        ‖d n - c i‖ ≤ ‖d n - z‖ + ‖z - c i‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ ≤ η := by rw [norm_sub_rev z (c i)]; linarith
  obtain ⟨_, U, _, _, hU⟩ := exists_unitary_norm_conj_diagonalOp_sub_le b b' hd he hη.le
    hnear₁ hnear₂
  exact ⟨U, hU⟩

end TransitiveOperators
