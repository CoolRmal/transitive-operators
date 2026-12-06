module

public import TransitiveOperators.Basic.Hilbert

/-!
# Extending an orthonormal family

An orthonormal family in a separable Hilbert space can be extended to a Hilbert basis indexed by
the disjoint union of its original indices and `ℕ` if its orthogonal complement is
infinite-dimensional.
-/

@[expose] public section

noncomputable section

namespace TransitiveOperators

open scoped InnerProductSpace

/-- Extend an orthonormal family by adjoining a countable Hilbert basis of its
infinite-dimensional orthogonal complement. -/
theorem exists_hilbertBasis_sum_of_orthonormal {H ι : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [TopologicalSpace.SeparableSpace H]
    {v : ι → H} (hv : Orthonormal ℂ v)
    (hInf : ¬ FiniteDimensional ℂ (Submodule.span ℂ (Set.range v))ᗮ) :
    ∃ b : HilbertBasis (ι ⊕ ℕ) ℂ H, ∀ i, b (Sum.inl i) = v i := by
  let V := Submodule.span ℂ (Set.range v)
  let W := Vᗮ
  have : CompleteSpace W := V.isClosed_orthogonal.completeSpace_coe
  obtain ⟨κ, c, -⟩ := exists_hilbertBasis ℂ W
  have := countable_of_hilbertBasis c
  have := infinite_of_hilbertBasis hInf c
  obtain ⟨_⟩ := nonempty_denumerable κ
  let d := c.reindex (Denumerable.eqv κ)
  let e : ι ⊕ ℕ → H := Sum.elim v (fun j => (d j : H))
  have he : Orthonormal ℂ e := by
    constructor
    · rintro (i | j)
      · exact hv.1 i
      · exact d.orthonormal.1 j
    · rintro (i | i) (j | j) hij
      · exact hv.2 (fun h => hij (congrArg Sum.inl h))
      · exact Submodule.inner_right_of_mem_orthogonal
          (Submodule.subset_span (Set.mem_range_self i)) (d j).property
      · exact Submodule.inner_left_of_mem_orthogonal
          (Submodule.subset_span (Set.mem_range_self j)) (d i).property
      · exact d.orthonormal.2 (fun h => hij (congrArg Sum.inr h))
  have hV : V ≤ Submodule.span ℂ (Set.range e) := Submodule.span_mono (by
    rintro _ ⟨i, rfl⟩
    exact ⟨Sum.inl i, rfl⟩)
  have hbot : (Submodule.span ℂ (Set.range e))ᗮ = ⊥ := by
    refine (Submodule.eq_bot_iff _).mpr fun x hx => ?_
    let z : W := ⟨x, Submodule.orthogonal_le hV hx⟩
    have hcoord : ∀ j, d.repr z j = 0 := by
      intro j
      rw [d.repr_apply_apply]
      change ⟪(d j : H), x⟫_ℂ = 0
      exact Submodule.inner_right_of_mem_orthogonal
        (Submodule.subset_span (Set.mem_range_self (Sum.inr j))) hx
    have hz : z = 0 := by
      apply d.repr.injective
      ext j
      simpa using hcoord j
    exact congrArg Subtype.val hz
  exact ⟨HilbertBasis.mkOfOrthogonalEqBot he hbot, fun i => by simp [e]⟩

end TransitiveOperators
