module

public import TransitiveOperators.Approx.FredholmStableRange
public import TransitiveOperators.Approx.FredholmExceptional

/-! # Reducing an exceptional Fredholm nullity to its generic value -/

@[expose] public section

noncomputable section

open Filter Set Topology ContinuousLinearMap

namespace TransitiveOperators

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in
/-- The stable-range part of the kernel supplies the nonvanishing pivot for removing an
exceptional kernel direction at a single spectral parameter. -/
theorem exists_small_reduce_exceptional_nullity {A : H →L[ℂ] H} (hF : A.IsFredholm)
    (hm : 0 < Module.finrank ℂ (A.ker ⊓ stableRange A : Submodule ℂ H))
    (hex : Module.finrank ℂ (A.ker ⊓ stableRange A : Submodule ℂ H) < Module.finrank ℂ A.ker)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ K : H →L[ℂ] H, K.toLinearMap.HasFiniteRange ∧ ‖K‖ < ε ∧
      Module.finrank ℂ (A + K).ker < Module.finrank ℂ A.ker ∧
      ∀ z : ℂ, z ≠ 0 →
        Nonempty ((A + K - algebraMap ℂ (H →L[ℂ] H) z : H →L[ℂ] H).ker ≃ₗ[ℂ]
          (A - algebraMap ℂ (H →L[ℂ] H) z).ker) := by
  classical
  let : FiniteDimensional ℂ A.ker := hF.finite_ker
  have hsome : ∃ k : ℕ, ¬ A.ker ≤ (A ^ k : H →L[ℂ] H).range := by
    by_contra! h
    have hle : A.ker ≤ stableRange A := fun x hx => mem_stableRange_iff.mpr fun n => h n hx
    have he : (A.ker ⊓ stableRange A : Submodule ℂ H) = A.ker := inf_eq_left.mpr hle
    exact (lt_irrefl _) (by rwa [he] at hex)
  let k := Nat.find hsome
  have hk : ¬ A.ker ≤ (A ^ k : H →L[ℂ] H).range := Nat.find_spec hsome
  have hk0 : k ≠ 0 := by
    intro h
    apply hk
    rw [h, pow_zero]
    change A.ker ≤ (LinearMap.id : H →ₗ[ℂ] H).range
    rw [LinearMap.range_id]
    exact le_top
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hk0
  have hker : ∀ l ≤ n, A.ker ≤ (A ^ l : H →L[ℂ] H).range := fun l hl =>
    not_not.mp (Nat.find_min hsome (show l < k by omega))
  have hx : ∃ x ∈ A.ker, x ∉ (A ^ (n + 1) : H →L[ℂ] H).range := by
    rw [hn] at hk
    exact Set.not_subset.mp hk
  obtain ⟨v, hv⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hm
  refine exists_small_rankOne_reduce_exceptional_kernel hker hx
    ⟨v, v.2.1, fun h => hv (Subtype.ext h), (stableRange_le_range_pow A (n + 1)) v.2.2⟩ hε

end TransitiveOperators
