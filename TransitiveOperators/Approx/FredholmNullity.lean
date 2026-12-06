module

public import TransitiveOperators.Approx.FredholmStableRange

/-! # Generic nullity on a connected Fredholm parameter set -/

@[expose] public section

noncomputable section

open Filter Set Topology

namespace TransitiveOperators

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- On a preconnected Fredholm parameter set the stable-range nullity is constant.
The actual nullity is at least this constant, and equals it except at isolated parameters. -/
theorem exists_generic_nullity_of_isPreconnected (T : H →L[ℂ] H)
    {S : Set ℂ} (hS : IsPreconnected S)
    (hF : ∀ z ∈ S, (T - algebraMap ℂ (H →L[ℂ] H) z).IsFredholm) :
    ∃ m : ℕ, ∀ z ∈ S,
      m = Module.finrank ℂ ((T - algebraMap ℂ (H →L[ℂ] H) z).ker ⊓
        stableRange (T - algebraMap ℂ (H →L[ℂ] H) z) : Submodule ℂ H) ∧
      m ≤ Module.finrank ℂ (T - algebraMap ℂ (H →L[ℂ] H) z).ker ∧
      (∀ᶠ w in 𝓝[≠] z, Module.finrank ℂ (T - algebraMap ℂ (H →L[ℂ] H) w).ker = m) := by
  let A := fun z : ℂ => T - algebraMap ℂ (H →L[ℂ] H) z
  let e := fun z => Module.finrank ℂ (A z).ker
  let g := fun z => Module.finrank ℂ ((A z).ker ⊓ stableRange (A z) : Submodule ℂ H)
  have hg (z : ℂ) (hz : z ∈ S) : ∀ᶠ w in 𝓝[≠] z, e w = g z := by
    have h : Tendsto (fun w : ℂ => w - z) (𝓝[≠] z) (𝓝[≠] 0) := by
      apply tendsto_nhdsWithin_iff.mpr
      refine ⟨?_, ?_⟩
      · have hcont : Continuous (fun w : ℂ => w - z) := continuous_id.sub continuous_const
        have hf : 𝓝[≠] z ≤ 𝓝 z := nhdsWithin_le_nhds
        simpa only [sub_self] using (hcont.continuousAt (x := z)).tendsto.mono_left hf
      · filter_upwards [(show {z}ᶜ ∈ 𝓝[≠] z from self_mem_nhdsWithin)] with w hw
        simpa only [mem_compl_iff, mem_singleton_iff, sub_eq_zero] using hw
    have ht := h.eventually (eventually_finrank_ker_sub_scalar_eq_stableRange (A z) (hF z hz))
    filter_upwards [ht] with w hw
    have he : A z - algebraMap ℂ (H →L[ℂ] H) (w - z) = A w := by
      dsimp [A]
      rw [map_sub]
      abel
    rwa [he] at hw
  have hgc : ContinuousOn g S := by
    intro z hz
    obtain ⟨U, hU, hUo, hzU⟩ :=
      eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp (hg z hz))
    have hEq : g =ᶠ[𝓝[S] z] fun _ => g z := by
      filter_upwards [mem_nhdsWithin_of_mem_nhds (hUo.mem_nhds hzU), self_mem_nhdsWithin]
        with w hw hwS
      by_cases hwz : w = z
      · simp [hwz]
      · have hUw : ∀ᶠ v in 𝓝 w, v ∈ U ∩ {z}ᶜ :=
          (hUo.inter isOpen_compl_singleton).mem_nhds ⟨hw, hwz⟩
        have h1 : ∀ᶠ v in 𝓝[≠] w, e v = g z :=
          (hUw.filter_mono nhdsWithin_le_nhds).mono fun v hv => hU v hv.1 hv.2
        obtain ⟨v, hv, hv'⟩ := (h1.and (hg w hwS)).exists
        exact hv'.symm.trans hv
    exact continuousWithinAt_const.congr_of_eventuallyEq hEq rfl
  by_cases hSn : S.Nonempty
  · obtain ⟨p, hp⟩ := hSn
    have hconst (z : ℂ) (hz : z ∈ S) : g z = g p :=
      (hS.image g hgc).subsingleton ⟨z, hz, rfl⟩ ⟨p, hp, rfl⟩
    refine ⟨g p, fun z hz => ⟨(hconst z hz).symm, ?_, ?_⟩⟩
    · let : FiniteDimensional ℂ (A z).ker := (hF z hz).finite_ker
      rw [← hconst z hz]
      exact Submodule.finrank_mono inf_le_left
    · exact (hg z hz).mono fun w hw => hw.trans (hconst z hz)
  · exact ⟨0, fun z hz => (hSn ⟨z, hz⟩).elim⟩

omit [CompleteSpace H] in
/-- The points of nongeneric nullity in any compact subset of the parameter set are finite. -/
theorem finite_exceptional_nullity_on_compact (T : H →L[ℂ] H) {S K : Set ℂ}
    (hK : IsCompact K) (hKS : K ⊆ S) {m : ℕ}
    (h : ∀ z ∈ S, ∀ᶠ w in 𝓝[≠] z,
      Module.finrank ℂ (T - algebraMap ℂ (H →L[ℂ] H) w).ker = m) :
    (K ∩ {z | Module.finrank ℂ (T - algebraMap ℂ (H →L[ℂ] H) z).ker ≠ m}).Finite := by
  by_contra! hi
  obtain ⟨z, hz, hzacc⟩ := hi.exists_accPt_of_subset_isCompact hK inter_subset_left
  exact (accPt_iff_frequently_nhdsNE.mp hzacc) ((h z (hKS hz)).mono fun _ hw hc => hc.2 hw)

end TransitiveOperators
