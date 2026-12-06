module

public import TransitiveOperators.Approx.FredholmSection

/-! # Analytic adjoint kernel sections for index-zero Fredholm pencils -/

@[expose] public section

noncomputable section

open Filter Set Topology ContinuousLinearMap
open scoped InnerProductSpace

namespace TransitiveOperators

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The adjoint of an index-zero Fredholm operator is Fredholm of index zero, with the
same kernel dimension. -/
theorem fredholm_adjoint_and_finrank_ker_eq_of_index_zero {A : H →L[ℂ] H}
    (hF : A.IsFredholm) (hi : A.index = 0) :
    A.adjoint.IsFredholm ∧ A.adjoint.index = 0 ∧
      Module.finrank ℂ A.adjoint.ker = Module.finrank ℂ A.ker := by
  let B := A.adjoint
  have hstar : B.adjoint = A := adjoint_adjoint A
  have hBcl : IsClosed (B.range : Set H) := isClosed_range_of_isClosed_range_adjoint
    (hstar.symm ▸ hF.isClosed_range)
  let : CompleteSpace A.range := hF.isClosed_range.completeSpace_coe
  let : CompleteSpace B.range := hBcl.completeSpace_coe
  let : FiniteDimensional ℂ A.ker := hF.finite_ker
  let : FiniteDimensional ℂ (H ⧸ A.range) := hF.finite_coker
  let eA := Submodule.quotientEquivOfIsCompl A.range A.rangeᗮ A.range.isCompl_orthogonal
  let eB := Submodule.quotientEquivOfIsCompl B.range B.rangeᗮ B.range.isCompl_orthogonal
  have hBA : B.rangeᗮ = A.ker := by rw [orthogonal_range, hstar]
  let : FiniteDimensional ℂ B.ker := A.orthogonal_range ▸ eA.finiteDimensional
  let : FiniteDimensional ℂ B.rangeᗮ := hBA.symm ▸ (inferInstance : FiniteDimensional ℂ A.ker)
  let : FiniteDimensional ℂ (H ⧸ B.range) := eB.symm.finiteDimensional
  have heA : Module.finrank ℂ (H ⧸ A.range) = Module.finrank ℂ B.ker :=
    A.orthogonal_range ▸ eA.finrank_eq
  have heB : Module.finrank ℂ (H ⧸ B.range) = Module.finrank ℂ A.ker :=
    hBA ▸ eB.finrank_eq
  have hAF : Module.finrank ℂ A.ker = Module.finrank ℂ (H ⧸ A.range) := by
    rw [LinearMap.index_eq_finrank_sub] at hi
    omega
  have hBF : Module.finrank ℂ B.ker = Module.finrank ℂ A.ker := heA.symm.trans hAF.symm
  refine ⟨isFredholm_of_closedRange_finiteDefect B hBcl, ?_, hBF⟩
  change B.index = 0
  rw [LinearMap.index_eq_finrank_sub, hBF, heB, sub_self]

private theorem adjoint_sub_scalar (T : H →L[ℂ] H) (z : ℂ) :
    (T - algebraMap ℂ (H →L[ℂ] H) z).adjoint =
      T.adjoint - algebraMap ℂ (H →L[ℂ] H) (star z) := by
  simp_rw [← ContinuousLinearMap.star_eq_adjoint, Algebra.algebraMap_eq_smul_one]
  rw [star_sub, star_smul, star_one]

/-- The index-zero condition at semi-Fredholm points is preserved by the adjoint. -/
theorem IndexZeroAtSemiFredholmPoints.adjoint {T : H →L[ℂ] H}
    (hT : IndexZeroAtSemiFredholmPoints T) : IndexZeroAtSemiFredholmPoints T.adjoint := by
  intro z hclosed hfinite
  let A := T - algebraMap ℂ (H →L[ℂ] H) (star z)
  let B := T.adjoint - algebraMap ℂ (H →L[ℂ] H) z
  have hAB : A.adjoint = B := by
    dsimp only [A, B]
    rw [adjoint_sub_scalar, star_star]
  have hBA : B.adjoint = A := by rw [← hAB, adjoint_adjoint]
  have hB : IsClosed (B.range : Set H) := hclosed
  have hA : IsClosed (A.range : Set H) := isClosed_range_of_isClosed_range_adjoint (hAB ▸ hB)
  let : CompleteSpace A.range := hA.completeSpace_coe
  let : CompleteSpace B.range := hB.completeSpace_coe
  let eA : (H ⧸ A.range) ≃ₗ[ℂ] B.ker := by
    rw [← hAB, ← orthogonal_range]
    exact Submodule.quotientEquivOfIsCompl A.range A.rangeᗮ A.range.isCompl_orthogonal
  let eB : (H ⧸ B.range) ≃ₗ[ℂ] A.ker := by
    rw [← hBA, ← orthogonal_range]
    exact Submodule.quotientEquivOfIsCompl B.range B.rangeᗮ B.range.isCompl_orthogonal
  have hfin : FiniteDimensional ℂ A.ker ∨ FiniteDimensional ℂ (H ⧸ A.range) := by
    rcases hfinite with hb | hb
    · let : FiniteDimensional ℂ B.ker := hb
      exact Or.inr eA.symm.finiteDimensional
    · let : FiniteDimensional ℂ (H ⧸ B.range) := hb
      exact Or.inl eB.finiteDimensional
  change Module.rank ℂ B.ker = Module.rank ℂ (H ⧸ B.range)
  exact eA.rank_eq.symm.trans ((hT (star z) hA hfin).symm.trans eB.rank_eq.symm)

private theorem tendsto_star_nhdsNE (z : ℂ) :
    Tendsto (star : ℂ → ℂ) (𝓝[≠] z) (𝓝[≠] star z) := by
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨Complex.continuous_conj.continuousAt.tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
  filter_upwards [self_mem_nhdsWithin (s := {z}ᶜ)] with w hw
  exact fun h => hw (star_injective h)

/-- The adjoint pencil has a nowhere-zero analytic kernel section on the conjugate
compact parameters if the original pencil has positive generic nullity. -/
theorem exists_nonvanishing_analytic_adjoint_fredholm_section_of_generic_nullity
    {T : H →L[ℂ] H} {S K : Set ℂ} (hS : IsOpen S) (hSpre : IsPreconnected S) (hSn : S.Nonempty)
    (hF : ∀ z ∈ S, (T - algebraMap ℂ (H →L[ℂ] H) z).IsFredholm)
    (hidx : ∀ z ∈ S, (T - algebraMap ℂ (H →L[ℂ] H) z).index = 0)
    (hK : IsCompact K) (hKS : K ⊆ S) {m : ℕ} (hm : 0 < m)
    (hdim : ∀ z ∈ S, ∀ᶠ w in 𝓝[≠] z,
      Module.finrank ℂ (T - algebraMap ℂ (H →L[ℂ] H) w).ker = m) :
    ∃ g : ℂ → H, AnalyticOnNhd ℂ g (star '' K) ∧
      (∀ z ∈ star '' K, g z ≠ 0) ∧
      (∀ z ∈ star '' K, (T.adjoint - algebraMap ℂ (H →L[ℂ] H) z) (g z) = 0) ∧
      ∃ L : H →L[ℂ] ℂ, ∀ z ∈ star '' K, analyticOrderAt (fun w => L (g w)) z ≠ ⊤ := by
  let S' := (star : ℂ → ℂ) '' S
  have hS'e : S' = (star : ℂ → ℂ) ⁻¹' S := by
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      simpa only [mem_preimage, star_star] using hw
    · intro hz
      exact ⟨star z, hz, star_star z⟩
  have hS'o : IsOpen S' := hS'e ▸ hS.preimage Complex.continuous_conj
  have hS'p : IsPreconnected S' := hSpre.image _ Complex.continuous_conj.continuousOn
  have hS'n : S'.Nonempty := hSn.image _
  have hTransport (z : ℂ) (hz : z ∈ S') :
      let A := T - algebraMap ℂ (H →L[ℂ] H) (star z)
      let B := T.adjoint - algebraMap ℂ (H →L[ℂ] H) z
      B.IsFredholm ∧ B.index = 0 ∧ Module.finrank ℂ B.ker = Module.finrank ℂ A.ker := by
    have hs : star z ∈ S := by
      rw [hS'e] at hz
      exact hz
    let A := T - algebraMap ℂ (H →L[ℂ] H) (star z)
    let B := T.adjoint - algebraMap ℂ (H →L[ℂ] H) z
    change B.IsFredholm ∧ B.index = 0 ∧ Module.finrank ℂ B.ker = Module.finrank ℂ A.ker
    have hAB : A.adjoint = B := by
      dsimp [A, B]
      rw [adjoint_sub_scalar, show star ((starRingEnd ℂ) z) = z from star_star z]
    obtain ⟨hF', hidx', hdim'⟩ :=
      fredholm_adjoint_and_finrank_ker_eq_of_index_zero (hF _ hs) (hidx _ hs)
    change A.adjoint.IsFredholm at hF'
    change A.adjoint.index = 0 at hidx'
    change Module.finrank ℂ A.adjoint.ker = Module.finrank ℂ A.ker at hdim'
    rw [hAB] at hF' hidx' hdim'
    exact ⟨hF', hidx', hdim'⟩
  refine exists_nonvanishing_analytic_fredholm_section_of_generic_nullity
    hS'o hS'p hS'n (fun z hz => (hTransport z hz).1) (fun z hz => (hTransport z hz).2.1)
    (hK.image Complex.continuous_conj) (image_mono hKS) hm ?_
  intro z hz
  have hs : star z ∈ S := by
    rw [hS'e] at hz
    exact hz
  have hmem : ∀ᶠ w in 𝓝[≠] z, w ∈ S' := nhdsWithin_le_nhds (hS'o.mem_nhds hz)
  filter_upwards [hmem, (tendsto_star_nhdsNE z).eventually (hdim (star z) hs)] with w hw hdw
  exact (hTransport w hw).2.2.trans hdw

end TransitiveOperators
