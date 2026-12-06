module

public import TransitiveOperators.Basic.Transitive

/-!
# Transfer of the §8 statement along isomorphisms

`HasNontransitiveInverse` is invariant under continuous linear equivalences: conjugate `T` and
`S` by the equivalence. Spectra, transitivity, finite dimension and finite codimension of the
backward orbit space, and the resolvents all transfer. This gives the Hilbert-space case from
`L²[0,1]` (`Basic/Hilbert.lean`).
-/

@[expose] public section

noncomputable section

namespace TransitiveOperators

/-- The closure of the image of a submodule under a continuous linear equivalence. -/
theorem topologicalClosure_map_equiv {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] (e : X ≃L[ℂ] Y) (N : Submodule ℂ X) :
    (N.map (e : X →ₗ[ℂ] Y)).topologicalClosure =
      N.topologicalClosure.map (e : X →ₗ[ℂ] Y) := by
  apply SetLike.coe_injective
  rw [Submodule.topologicalClosure_coe, Submodule.map_coe, Submodule.map_coe,
    Submodule.topologicalClosure_coe]
  exact (e.toHomeomorph.image_closure _).symm

/-- `HasNontransitiveInverse` transfers along a continuous linear equivalence. -/
theorem HasNontransitiveInverse.of_equiv {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] (e : X ≃L[ℂ] Y) (h : HasNontransitiveInverse X) :
    HasNontransitiveInverse Y := by
  obtain ⟨T, S, hTS, hST, hσ, hT, hS, ⟨x, hx0, hfin, hcofin⟩, hres⟩ := h
  set φ := e.conjContinuousAlgEquiv with hφ
  have hspan : Submodule.span ℂ (Set.range fun k : ℕ => (φ S ^ (k + 1)) (e x)) =
      (Submodule.span ℂ (Set.range fun k : ℕ => (S ^ (k + 1)) x)).map (e : X →ₗ[ℂ] Y) := by
    rw [Submodule.map_span, ← Set.range_comp]
    congr 2
    ext k
    simp [φ, ← map_pow]
  refine ⟨φ T, φ S, by rw [← map_mul, hTS, map_one], by rw [← map_mul, hST, map_one], ?_, ?_,
    ?_, ⟨e x, by simpa using hx0, ?_, ?_⟩, ?_⟩
  · rw [← hσ]
    exact spectrum_conj e T
  · exact hT.conj e
  · exact fun h => hS ((isTransitive_conj_iff e S).mp h)
  · rw [hspan, topologicalClosure_map_equiv]
    intro hY
    exact hfin (LinearEquiv.finiteDimensional ((e : X ≃ₗ[ℂ] Y).submoduleMap _).symm)
  · rw [hspan, topologicalClosure_map_equiv]
    intro hY
    exact hcofin (LinearEquiv.finiteDimensional
      (Submodule.Quotient.equiv _ _ (e : X ≃ₗ[ℂ] Y) rfl).symm)
  · intro z hz R hR1 hR2
    have hφz : φ T - algebraMap ℂ (Y →L[ℂ] Y) z = φ (T - algebraMap ℂ (X →L[ℂ] X) z) := by
      rw [map_sub, AlgHomClass.commutes]
    have hR : R = φ (φ.symm R) := (φ.apply_symm_apply R).symm
    rw [hφz, hR, ← map_mul, ← map_one φ] at hR1 hR2
    rw [hR, ← hres z hz (φ.symm R) (φ.injective hR1) (φ.injective hR2)]
    exact isTransitive_conj_iff e _

end TransitiveOperators
