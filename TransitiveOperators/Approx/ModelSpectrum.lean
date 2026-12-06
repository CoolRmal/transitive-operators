module

public import TransitiveOperators.Approx.TriangularSpectrum
public import TransitiveOperators.Approx.TwoBlockModel

/-!
# The spectrum of the two-block approximation model

The spectrum of the perturbed operator is the union of the two diagonal spectra.
The proof uses the finite-dimensional blocks in the second corner, which are
invariant under the adjoint.
-/

@[expose] public section

noncomputable section

namespace TransitiveOperators.TwoBlockModel

open scoped InnerProductSpace InnerProduct

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {T : H →L[ℂ] H} {lam nu : ℕ → ℂ} {ε : ℕ → ℝ} (M : TwoBlockModel T lam nu ε)

/-- Neither diagonal spectrum of the two-block model can extend beyond the spectrum of
its perturbed operator. -/
theorem spectrum_eq_union :
    spectrum ℂ M.T' = spectrum ℂ (compressTo M.H₁ M.T') ∪
      spectrum ℂ (compressTo M.H₁ᗮ M.T') := by
  let _ : CompleteSpace M.H₁ := M.isClosed_H₁.completeSpace_coe
  refine spectrum_eq_union_compressTo (fun _ hx ↦ M.apply_mem_H₁ hx) fun z hz ↦ ?_
  let F (k : ℕ) : Submodule ℂ M.H₁ᗮ := (M.γ k).comap M.H₁ᗮ.subtype
  let _ (k : ℕ) : FiniteDimensional ℂ (F k) := by
    apply FiniteDimensional.of_injective (M.H₁ᗮ.subtype.restrict (p := F k) (q := M.γ k)
      fun _ hx ↦ hx)
    intro x y hxy
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun w : M.γ k ↦ (w : H)) hxy
  refine injective_of_surjective_of_adjoint_mapsTo_finiteDimensional hz F ?_ ?_
  · rw [← Submodule.orthogonal_eq_bot_iff, Submodule.eq_bot_iff]
    intro x hx
    have hxOrth' : (x : H) ∈ (⨆ k, M.γ k).topologicalClosureᗮ := by
      rw [Submodule.orthogonal_closure, ← Submodule.iInf_orthogonal, Submodule.mem_iInf]
      rw [Submodule.orthogonal_closure, ← Submodule.iInf_orthogonal, Submodule.mem_iInf] at hx
      intro k
      rw [Submodule.mem_orthogonal']
      intro y hy
      exact Submodule.inner_left_of_mem_orthogonal (K := F k)
        (show (⟨y, M.γ_le_orthogonal_H₁ k hy⟩ : M.H₁ᗮ) ∈ F k from hy) (hx k)
    have hγ : (⨆ k, M.γ k).topologicalClosureᗮ = M.H₁ᗮᗮ :=
      congrArg Submodule.orthogonal M.orthogonal_H₁_eq.symm
    exact Subtype.ext (Submodule.disjoint_def.mp M.H₁ᗮ.orthogonal_disjoint
      (x : H) x.property (hγ ▸ hxOrth'))
  · intro k x hx
    rw [adjoint_compressTo]
    change ((M.H₁ᗮ.orthogonalProjectionOnto
      (((M.T' - algebraMap ℂ (H →L[ℂ] H) z)†) x) : M.H₁ᗮ) : H) ∈ M.γ k
    rw [Submodule.coe_orthogonalProjectionOnto_apply, M.adjoint_apply_of_mem_γ z (show (x : H) ∈ M.γ k from hx)]
    rw [M.H₁ᗮ.starProjection_eq_self_iff.mpr
      (M.γ_le_orthogonal_H₁ k ((M.γ k).starProjection_apply_mem _))]
    exact (M.γ k).starProjection_apply_mem _

end TransitiveOperators.TwoBlockModel
