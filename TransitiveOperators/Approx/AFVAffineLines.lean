module

public import TransitiveOperators.Approx.AFVFiniteGrid
public import TransitiveOperators.Approx.FiniteAffineSpectralCuts

/-!
# Finite spectral cuts for the Apostol–Foiaş–Voiculescu approximation
-/

@[expose] public section

noncomputable section

namespace TransitiveOperators

open Set
open scoped ENNReal InnerProductSpace

universe u

set_option maxHeartbeats 600000 in
/-- A finite family of lines can be removed from the spectrum on a single stabilization
by nearby scalar blocks, while confining the spectrum to the given open set. -/
theorem affineLineStabilization : AffineLineStabilization.{u} := by
  classical
  intro H _ _ _ _ A F _ horth htotal hA hAadj U hU hUb hσU lines hlines ε hε
  let p (k : ℕ) := lines[k]?.getD (0, 1)
  let o (k : ℕ) := (p k).1
  let v (k : ℕ) := (p k).2
  have hp (k : ℕ) (hk : k < lines.length) : p k = lines[k] := by
    simp [p, List.getElem?_eq_getElem hk]
  have hv (k : ℕ) : ‖v k‖ = 1 := by
    by_cases hk : k < lines.length
    · simpa [v, hp k hk] using hlines lines[k] (List.getElem_mem hk)
    · simp [v, p, List.getElem?_eq_none (not_lt.mp hk)]
  obtain ⟨R⟩ := exists_normalized_affine_line_cuts A ⟨F, inferInstance, horth, htotal, hA, hAadj⟩
    hU hUb hσU o v hv lines.length ε hε
  refine ⟨R.reserve, inferInstance, inferInstance, inferInstance, R.index, inferInstance,
    R.basis, R.labels, R.op, R.labels_mem, R.norm_sub_lt, ?_, ?_⟩
  · intro z hz
    by_contra hn
    exact disjoint_left.mp R.disjoint_spectrum hz (compl_subset_affineCutGuard U o v _ hn)
  · intro q hq t hz
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hq
    refine disjoint_left.mp R.disjoint_spectrum hz
      (affineRealLine_subset_affineCutGuard U o v hk ?_)
    exact ⟨t, by simp [o, v, hp k hk]⟩

/-- The stabilized finite-block approximation used in the Hilbert-space closure theorem. -/
theorem stabilizedFiniteBlockNilpotentApproximation : StabilizedFiniteBlockNilpotentApproximation.{u} :=
  stabilizedFiniteBlockNilpotentApproximation_of_affineLineStabilization affineLineStabilization

end TransitiveOperators
