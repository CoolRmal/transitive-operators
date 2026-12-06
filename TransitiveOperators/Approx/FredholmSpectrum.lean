module

public import TransitiveOperators.Approx.FredholmCorrection
public import TransitiveOperators.Approx.FredholmPencil

/-! # Spectrum on components of the index-zero Fredholm set -/

@[expose] public section

noncomputable section

open Filter Set Topology

namespace TransitiveOperators

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The spectrum in a connected part of the index-zero Fredholm set is discrete if that
part contains any resolvent point. -/
theorem eventually_notMem_spectrum_of_connected_indexZero {T : H →L[ℂ] H}
    (hind : IndexZeroAtSemiFredholmPoints T) {S : Set ℂ} (hS : IsPreconnected S)
    (hSₑ : S ⊆ (essentialSpectrum T)ᶜ) (hpoint : (S ∩ (spectrum ℂ T)ᶜ).Nonempty)
    {z : ℂ} (hz : z ∈ S) :
    ∀ᶠ w in 𝓝[≠] z, w ∉ spectrum ℂ T := by
  let A := fun w : ℂ => T - algebraMap ℂ (H →L[ℂ] H) w
  have hA (w : ℂ) : IsUnit (A w) ↔ w ∉ spectrum ℂ T := by
    dsimp only [A]
    rw [IsUnit.sub_iff, spectrum.notMem_iff]
  simp_rw [← hA]
  refine eventually_isUnit_of_pencil_of_exists_isUnit hS ?_ ?_ ?_ hz
  · intro w _
    let L := (Algebra.linearMap ℂ (H →L[ℂ] H)).toContinuousLinearMap
    exact analyticAt_const.sub (L.analyticAt w)
  · intro w hw
    obtain ⟨K, hK, -, hρ⟩ :=
      exists_finiteRank_notMem_spectrum_add_of_notMem_essentialSpectrum (hSₑ hw) hind
        zero_lt_one
    refine ⟨K, hK, ?_⟩
    have hu := IsUnit.sub_iff.mp (spectrum.notMem_iff.mp hρ)
    convert hu using 1
    dsimp [A]
    abel
  · obtain ⟨p, hp, hpρ⟩ := hpoint
    exact ⟨p, hp, (hA p).mpr hpρ⟩

/-- A connected part of the index-zero Fredholm set that contains a resolvent point
is disjoint from the spectrum of an operator with connected spectrum and nonempty
essential spectrum. -/
theorem disjoint_spectrum_of_connected_indexZero {T : H →L[ℂ] H}
    (hind : IndexZeroAtSemiFredholmPoints T) (hσ : IsPreconnected (spectrum ℂ T))
    (hₑ : (essentialSpectrum T).Nonempty)
    {S : Set ℂ} (hS : IsPreconnected S)
    (hSₑ : S ⊆ (essentialSpectrum T)ᶜ) (hpoint : (S ∩ (spectrum ℂ T)ᶜ).Nonempty) :
    Disjoint S (spectrum ℂ T) := by
  refine Set.disjoint_left.mpr fun z hz hzσ => ?_
  have hziso := eventually_notMem_spectrum_of_connected_indexZero hind hS hSₑ hpoint hz
  obtain ⟨e, he⟩ := hₑ
  have heσ := essentialSpectrum_subset_spectrum T he
  have hez : e ≠ z := fun h => hSₑ hz (h ▸ he)
  obtain ⟨V, hV, hVo, hzV⟩ := eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hziso)
  obtain ⟨w, hwσ, hwV, hwz⟩ := hσ V {z}ᶜ hVo isOpen_compl_singleton
    (fun w _ => by
      by_cases h : w = z
      · exact Or.inl (h ▸ hzV)
      · exact Or.inr h)
    ⟨z, hzσ, hzV⟩ ⟨e, heσ, hez⟩
  exact hV w hwV hwz hwσ

end TransitiveOperators
