module

public import TransitiveOperators.Approx.FiniteSpectrumApprox
public import TransitiveOperators.Approx.ReducingKernel

/-!
# Reducing eigenspaces under spectral decomposition

Reducing eigenspaces pass to orthogonal compressions containing them. If the scalar lies
outside the spectrum of a complementary restriction, the eigenspace lies in the chosen
spectral summand.
-/

@[expose] public section

noncomputable section

open ContinuousLinearMap Set
open scoped InnerProductSpace

namespace TransitiveOperators

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A complete subspace containing a reducing kernel inherits that kernel in its compression. -/
theorem HasReducingKernel.compressTo_of_le {T : H →L[ℂ] H} {K E : Submodule ℂ H}
    [CompleteSpace E] (hK : HasReducingKernel T K) (hKE : K ≤ E) :
    HasReducingKernel (compressTo E T) (K.comap E.subtype) := by
  refine ⟨hK.1.preimage continuous_subtypeVal, ?_, ?_⟩
  · intro hfin
    let : FiniteDimensional ℂ (K.comap E.subtype) := hfin
    let f : K →ₗ[ℂ] ↥(K.comap E.subtype) :=
      (Submodule.inclusion hKE).codRestrict _ fun x ↦ x.2
    refine hK.2.1 (FiniteDimensional.of_injective f fun x y hxy ↦ ?_)
    exact Subtype.ext (congrArg (fun z : K.comap E.subtype ↦ ((z : E) : H)) hxy)
  · intro x hx
    obtain ⟨hTx, hTax⟩ := hK.2.2 (x : H) hx
    simp only [adjoint_compressTo, compressTo_apply, hTx, hTax, map_zero, and_self]

omit [CompleteSpace H] in
private theorem bijective_restrict_sub_scalar_of_notMem_spectrum {T : H →L[ℂ] H}
    {E : Submodule ℂ H} (hE : MapsTo T E E) {μ : ℂ}
    (hμ : μ ∉ spectrum ℂ (T.restrict hE)) :
    Function.Bijective
      ((T - algebraMap ℂ (H →L[ℂ] H) μ).restrict (mapsTo_sub_scalar_of_mapsTo hE μ)) := by
  rw [restrict_sub_scalar hE μ]
  obtain ⟨V, hV⟩ := IsUnit.sub_iff.mp (spectrum.notMem_iff.mp hμ)
  rw [← hV]
  exact (ContinuousLinearEquiv.ofUnit V).bijective

/-- An eigenvector for the scalar lies in the range of a commuting idempotent when the
restriction to the complementary kernel omits the scalar from its spectrum. -/
theorem HasReducingKernel.le_range_of_notMem_spectrum_restrict_ker {T P : H →L[ℂ] H}
    {K : Submodule ℂ H} {μ : ℂ}
    (hK : HasReducingKernel (T - algebraMap ℂ (H →L[ℂ] H) μ) K)
    (hP : IsIdempotentElem P) (hPT : Commute P T) (hker : MapsTo T P.ker P.ker)
    (hμ : μ ∉ spectrum ℂ (T.restrict hker)) : K ≤ P.range := by
  let A := T - algebraMap ℂ (H →L[ℂ] H) μ
  have hc : Commute (1 - P) A :=
    (Commute.one_left A).sub_left (hPT.sub_right (Algebra.commute_algebraMap_left μ P).symm)
  have hinj := (bijective_restrict_sub_scalar_of_notMem_spectrum hker hμ).injective
  intro x hx
  have hxker : (1 - P) x ∈ P.ker := by
    change P (x - P x) = 0
    rw [map_sub, show P (P x) = P x from congrArg (fun C : H →L[ℂ] H ↦ C x) hP.eq,
      sub_self]
  have hAx : A x = 0 := (hK.2.2 x hx).1
  have hA : A ((1 - P) x) = 0 := by
    have he := congrArg (fun C : H →L[ℂ] H ↦ C x) hc.eq.symm
    simpa only [mul_apply_eq_comp, hAx, map_zero] using he
  let y : P.ker := ⟨(1 - P) x, hxker⟩
  have hy : A.restrict (mapsTo_sub_scalar_of_mapsTo hker μ) y = 0 := Subtype.ext hA
  have hy0 : y = 0 := hinj (hy.trans (map_zero _).symm)
  have hsub : x - P x = 0 := congrArg Subtype.val hy0
  exact ⟨x, (sub_eq_zero.mp hsub).symm⟩

/-- A reducing eigenspace is orthogonal to an invariant subspace whose restriction has the
scalar in its resolvent set. -/
theorem HasReducingKernel.le_orthogonal_of_notMem_spectrum_restrict {T : H →L[ℂ] H}
    {K E : Submodule ℂ H} {μ : ℂ}
    (hK : HasReducingKernel (T - algebraMap ℂ (H →L[ℂ] H) μ) K)
    (hE : MapsTo T E E) (hμ : μ ∉ spectrum ℂ (T.restrict hE)) : K ≤ Eᗮ := by
  let A := T - algebraMap ℂ (H →L[ℂ] H) μ
  have hsurj := (bijective_restrict_sub_scalar_of_notMem_spectrum hE hμ).surjective
  intro x hx
  refine (E.mem_orthogonal x).mpr fun y hy ↦ ?_
  obtain ⟨u, hu⟩ := hsurj (⟨y, hy⟩ : E)
  have he : A (u : H) = y := congrArg Subtype.val hu
  have hax : A.adjoint x = 0 := (hK.2.2 x hx).2
  rw [← he, ← ContinuousLinearMap.adjoint_inner_right, hax, inner_zero_right]

end TransitiveOperators
