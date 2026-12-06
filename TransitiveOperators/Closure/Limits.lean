module

public import TransitiveOperators.Closure.Calkin
public import TransitiveOperators.Closure.SemiFredholm

/-!
# Spectral conditions that pass to norm limits

Let `S` be a set of operators on a complex Banach space `X`. The following conditions pass from
the operators of `S` to the norm limits of `S`:

* preconnectedness of the spectrum and of the essential spectrum, since a disconnection survives
  small perturbations (Riesz idempotents in `L(X)` and in the Calkin algebra);
* membership of a given point in the essential spectrum, since the units of the Calkin algebra
  form an open set;
* index zero at a semi-Fredholm point `z` of `A`, when `A - z` is a norm limit of injective
  operators with dense range: unequal defect numbers would survive small perturbations
  (`Closure/SemiFredholm.lean`).

They are used for norm limits of transitive operators (Proposition C1, in `Closure/Main.lean`) and
of nilpotent operators (the necessity half of the theorem of Apostol–Foiaş–Voiculescu, in
`Closure/Classical.lean`). For the latter, a nilpotent operator `N` has spectrum `{0}`, so `N - w`
is invertible for `w ≠ 0`.
-/

@[expose] public section

noncomputable section

namespace TransitiveOperators

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]

/-- A nilpotent operator on a nonzero Banach space has spectrum `{0}`. -/
theorem spectrum_eq_zero_of_isNilpotent [Nontrivial X] {N : X →L[ℂ] X} (hN : IsNilpotent N) :
    spectrum ℂ N = {0} := by
  have hsub : spectrum ℂ N ⊆ {0} := by
    intro w hw
    by_contra hw0
    apply spectrum.mem_iff.mp hw
    have hu : IsUnit (algebraMap ℂ (X →L[ℂ] X) w) :=
      (isUnit_iff_ne_zero.mpr hw0).map (algebraMap ℂ (X →L[ℂ] X))
    have h := hN.neg.isUnit_add_left_of_commute hu
      (Algebra.commute_algebraMap_left w (-N)).symm
    simpa [sub_eq_add_neg] using h
  exact (Set.Nonempty.subset_singleton_iff (spectrum.nonempty N)).mp hsub

/-- Off the spectrum, `T - z` is bijective. -/
theorem bijective_sub_of_notMem_spectrum {T : X →L[ℂ] X} {z : ℂ} (hz : z ∉ spectrum ℂ T) :
    Function.Bijective (T - algebraMap ℂ (X →L[ℂ] X) z) :=
  ContinuousLinearMap.isUnit_iff_bijective.mp (IsUnit.sub_iff.mp (spectrum.notMem_iff.mp hz))

/-- A norm limit of operators with preconnected spectrum has preconnected spectrum. -/
theorem isPreconnected_spectrum_of_mem_closure {S : Set (X →L[ℂ] X)}
    (hS : ∀ T ∈ S, IsPreconnected (spectrum ℂ T)) {A : X →L[ℂ] X} (hA : A ∈ closure S) :
    IsPreconnected (spectrum ℂ A) := by
  by_contra h
  obtain ⟨T, hT, hT'⟩ := ((mem_closure_iff_frequently.mp hA).and_eventually
    (eventually_not_isPreconnected_spectrum h)).exists
  exact hT' (hS T hT)

/-- A norm limit of operators with preconnected essential spectrum has preconnected essential
spectrum. -/
theorem isPreconnected_essentialSpectrum_of_mem_closure {S : Set (X →L[ℂ] X)}
    (hS : ∀ T ∈ S, IsPreconnected (essentialSpectrum T)) {A : X →L[ℂ] X} (hA : A ∈ closure S) :
    IsPreconnected (essentialSpectrum A) := by
  by_contra h
  obtain ⟨T, hT, hT'⟩ := ((mem_closure_iff_frequently.mp hA).and_eventually
    (eventually_not_isPreconnected_essentialSpectrum h)).exists
  exact hT' (hS T hT)

/-- The operators whose essential spectrum contains a given point form a closed set: the units
of the Calkin algebra form an open set. -/
theorem isClosed_setOf_mem_essentialSpectrum (z : ℂ) :
    IsClosed {A : X →L[ℂ] X | z ∈ essentialSpectrum A} := by
  have h : {A : X →L[ℂ] X | z ∈ essentialSpectrum A} =
      ((fun A => algebraMap ℂ (CalkinAlgebra X) z - calkinMk A) ⁻¹' {a | IsUnit a})ᶜ := by
    ext A
    simp [essentialSpectrum_eq_spectrum_calkinMk, spectrum.mem_iff]
  rw [h]
  exact ((Units.isOpen (R := CalkinAlgebra X)).preimage
    (continuous_const.sub continuous_calkinMk)).isClosed_compl

/-- A semi-Fredholm operator which is a norm limit of injective operators with dense range has
index zero: if the defect numbers differed, every operator near `L` would have a closed range
different from `X` or a nonzero kernel. -/
theorem rank_ker_eq_rank_coker_of_mem_closure {L : X →L[ℂ] X} (hcl : IsClosed (L.range : Set X))
    (hfin : FiniteDimensional ℂ (LinearMap.ker (L : X →ₗ[ℂ] X)) ∨
      FiniteDimensional ℂ (X ⧸ L.range))
    (hL : L ∈ closure {R : X →L[ℂ] X | Function.Injective R ∧ DenseRange R}) :
    Module.rank ℂ (LinearMap.ker (L : X →ₗ[ℂ] X)) = Module.rank ℂ (X ⧸ L.range) := by
  have hfreq := mem_closure_iff_frequently.mp hL
  rcases lt_trichotomy (Module.rank ℂ (LinearMap.ker (L : X →ₗ[ℂ] X)))
      (Module.rank ℂ (X ⧸ L.range)) with hlt | heq | hgt
  · have hker : FiniteDimensional ℂ (LinearMap.ker (L : X →ₗ[ℂ] X)) := by
      rcases hfin with h | h
      · exact h
      · exact Module.rank_lt_aleph0_iff.mp (hlt.trans (Module.rank_lt_aleph0_iff.mpr h))
    obtain ⟨R, ⟨-, hRd⟩, hRcl, hRne⟩ :=
      (hfreq.and_eventually (eventually_isClosed_range_ne_top hcl hker hlt)).exists
    refine absurd ?_ hRne
    rw [← hRcl.submodule_topologicalClosure_eq]
    refine Submodule.dense_iff_topologicalClosure_eq_top.mp ?_
    rw [LinearMap.coe_range]
    exact hRd
  · exact heq
  · have hcoker : FiniteDimensional ℂ (X ⧸ L.range) := by
      rcases hfin with h | h
      · exact Module.rank_lt_aleph0_iff.mp (hgt.trans (Module.rank_lt_aleph0_iff.mpr h))
      · exact h
    obtain ⟨R, ⟨hRi, -⟩, hRker⟩ :=
      (hfreq.and_eventually (eventually_ker_ne_bot hcl hcoker hgt)).exists
    exact absurd (LinearMap.ker_eq_bot.mpr hRi) hRker

/-- If `A - z` is a norm limit of injective operators with dense range for every `z`, then `A`
has index zero at every semi-Fredholm point. -/
theorem indexZeroAtSemiFredholmPoints_of_forall_mem_closure {A : X →L[ℂ] X}
    (hA : ∀ z : ℂ, A - algebraMap ℂ (X →L[ℂ] X) z ∈
      closure {R : X →L[ℂ] X | Function.Injective R ∧ DenseRange R}) :
    IndexZeroAtSemiFredholmPoints A := fun z hcl hfin =>
  rank_ker_eq_rank_coker_of_mem_closure hcl hfin (hA z)

end TransitiveOperators
