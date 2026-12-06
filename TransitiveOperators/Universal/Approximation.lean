module

public import TransitiveOperators.Universal.JordanOrbit
public import TransitiveOperators.Universal.KernelFlag
public import TransitiveOperators.Universal.PackingApprox

/-!
# Similarity-orbit approximation of nilpotent operators

A quasinilpotent operator with no compact positive power approximates every
infinite-multiplicity Jordan model. These models approximate all bounded-size
Jordan sums, which in turn approximate arbitrary nilpotents up to similarity.
-/

@[expose] public section

namespace TransitiveOperators

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [TopologicalSpace.SeparableSpace H]

/-- The norm-closed similarity orbit of a quasinilpotent with no compact positive
power contains every nilpotent on a separable infinite-dimensional Hilbert space. -/
theorem isNilpotent_mem_closure_similarityOrbit_of_spectrum_eq_zero
    (hH : ¬ FiniteDimensional ℂ H) {Q : H →L[ℂ] H} (hQ : spectrum ℂ Q = {0})
    (hQc : ∀ j : ℕ, 1 ≤ j → ¬ IsCompactOperator (Q ^ j))
    {N : H →L[ℂ] H} (hN : IsNilpotent N) :
    N ∈ closure (similarityOrbit Q) := by
  have hpowc (j : ℕ) : ¬ IsCompactOperator (Q ^ j) := by
    cases j with
    | zero =>
      intro h
      have h1 := h.comp_clm Q
      change IsCompactOperator ((Q ^ 0) * Q : H →L[ℂ] H) at h1
      exact hQc 1 le_rfl (by simpa using h1)
    | succ j => exact hQc (j + 1) (by omega)
  obtain ⟨m, hm⟩ := hN
  apply closure_minimal ?_ isClosed_closure (mem_closure_jordanModels_of_pow_eq_zero hm)
  intro B hB
  obtain ⟨J, hJ⟩ := Set.mem_iUnion.mp hB
  obtain ⟨⟨c⟩, hBJ⟩ := Set.mem_iUnion.mp hJ
  obtain ⟨M, hM, hJM⟩ := c.exists_mem_closure_similarityOrbit_jordanModel hH
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hM.ne'
  exact similarityOrbit_subset_closure_similarityOrbit
    (mem_closure_similarityOrbit_trans (jordanModel_mem_closure_similarityOrbit hH hQ n (hpowc n))
      hJM) hBJ

end TransitiveOperators
