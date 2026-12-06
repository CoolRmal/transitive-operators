module

public import TransitiveOperators.Approx.FredholmFiniteRegularize
public import TransitiveOperators.Approx.FredholmPeel
public import TransitiveOperators.Approx.FredholmSimultaneousReduction
public import TransitiveOperators.Approx.SpectralNeighborhood

/-! # Moving the spectrum into a neighborhood of the essential spectrum -/

@[expose] public section

noncomputable section

open Filter Set Topology ContinuousLinearMap

namespace TransitiveOperators

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The generic nullity is positive on a component contained in the spectrum of an
index-zero operator. -/
theorem generic_nullity_pos_of_isOpen_subset_spectrum {T : H →L[ℂ] H}
    {S : Set ℂ} (hSo : IsOpen S) (hSn : S.Nonempty) (hSσ : S ⊆ spectrum ℂ T)
    (hF : ∀ z ∈ S, (T - algebraMap ℂ (H →L[ℂ] H) z).IsFredholm)
    (hi : ∀ z ∈ S, (T - algebraMap ℂ (H →L[ℂ] H) z).toLinearMap.index = 0)
    {m : ℕ} (hm : ∀ z ∈ S, ∀ᶠ w in 𝓝[≠] z,
      Module.finrank ℂ (T - algebraMap ℂ (H →L[ℂ] H) w).ker = m) : 0 < m := by
  obtain ⟨z, hz⟩ := hSn
  have hSnear : S ∈ 𝓝[≠] z := nhdsWithin_le_nhds (hSo.mem_nhds hz)
  obtain ⟨w, hw, hwS⟩ := ((hm z hz).and hSnear).exists
  by_contra! h0
  have hu := isUnit_of_isFredholm_of_index_zero_of_nullity_zero (hF w hwS) (hi w hwS)
    (hw.trans (Nat.eq_zero_of_le_zero h0))
  exact spectrum.notMem_iff.mpr (IsUnit.sub_iff.mp hu) (hSσ hwS)

/-- A small finite-rank perturbation moves the spectrum into any prescribed open neighborhood
of the essential spectrum under the connectedness and index conditions. -/
theorem exists_small_finiteRank_spectrum_subset
    {T : H →L[ℂ] H} (hσ : IsPreconnected (spectrum ℂ T)) (hₑ : IsConnected (essentialSpectrum T))
    (hind : IndexZeroAtSemiFredholmPoints T) {V : Set ℂ} (hV : IsOpen V)
    (hₑV : essentialSpectrum T ⊆ V)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ K : H →L[ℂ] H, K.toLinearMap.HasFiniteRange ∧ ‖K‖ < ε ∧ spectrum ℂ (T + K) ⊆ V := by
  classical
  obtain ⟨ι, _, p, F, hp, hdisj, hcover, hFc⟩ :=
    exists_finite_spectral_components_runge_neighborhoods hind hσ hₑ hV hₑV
  let S := fun i => connectedComponentIn (essentialSpectrum T)ᶜ (p i)
  let a := algebraMap ℂ (H →L[ℂ] H)
  have hS (i : ι) : IsPreconnected (S i) := isPreconnected_connectedComponentIn
  have hSo (i : ι) : IsOpen (S i) := (isCompact_essentialSpectrum T).isClosed.isOpen_compl.connectedComponentIn
  have hFS (i : ι) : F i ⊆ S i := (hFc i).2.2.1
  have hFn (i : ι) : (F i).Nonempty := ⟨p i, (hp i).2.2⟩
  have hF (i : ι) (z : ℂ) (hz : z ∈ S i) : (T - a z).IsFredholm :=
    isFredholm_sub_of_notMem_essentialSpectrum (connectedComponentIn_subset _ _ hz)
  have hi (i : ι) (z : ℂ) (hz : z ∈ S i) : (T - a z).toLinearMap.index = 0 := by
    let : FiniteDimensional ℂ (T - a z).ker := (hF i z hz).finite_ker
    let : FiniteDimensional ℂ (H ⧸ (T - a z).range) := (hF i z hz).finite_coker
    have he := hind z (hF i z hz).isClosed_range (.inl inferInstance)
    have hn : Module.finrank ℂ (T - a z).ker = Module.finrank ℂ (H ⧸ (T - a z).range) := by
      rw [← Nat.cast_inj (R := Cardinal), Module.finrank_eq_rank, Module.finrank_eq_rank]
      exact he
    rw [LinearMap.index_eq_finrank_sub, hn, sub_self]
  obtain ⟨m, hgen⟩ := Classical.axiomOfChoice fun i : ι =>
    exists_generic_nullity_of_isPreconnected T (hS i) (hF i)
  have hgen' (i : ι) (z : ℂ) (hz : z ∈ S i) : ∀ᶠ w in 𝓝[≠] z,
      Module.finrank ℂ (T - a w).ker = m i := (hgen i z hz).2.2
  have hm (i : ι) : 0 < m i := by
    have hSσ : S i ⊆ spectrum ℂ T :=
      connectedComponentIn_essentialSpectrum_compl_subset_spectrum hind hσ hₑ.nonempty
        (hp i).1 (hp i).2.1
    exact generic_nullity_pos_of_isOpen_subset_spectrum (hSo i)
      ((hFn i).mono (hFS i)) hSσ (hF i) (hi i) (hgen' i)
  let W := V ∪ ⋃ i, interior (F i)
  have hW : IsOpen W := hV.union (isOpen_iUnion fun _ => isOpen_interior)
  have hTW : spectrum ℂ T ⊆ W := by
    intro z hz
    by_cases hzV : z ∈ V
    · exact Or.inl hzV
    · obtain ⟨i, hzF⟩ := mem_iUnion.mp (hcover ⟨hz, hzV⟩)
      exact Or.inr (mem_iUnion.mpr ⟨i, (hFc i).2.1 ⟨⟨hz, hzV⟩, hFS i hzF⟩⟩)
  have hnear := (upperHemicontinuous_spectrum ℂ (H →L[ℂ] H)).forall_isOpen T W hW hTW
  obtain ⟨δ, hδ, hguard⟩ := Metric.eventually_nhds_iff.mp hnear
  let η := min ε δ / 2
  have hη : 0 < η := half_pos (lt_min hε hδ)
  obtain ⟨L, hLr, hLε, hL, -, hLgen⟩ := exists_small_finiteRank_regularize_nullity_on_compacts
    T hS hdisj hFS (fun i => (hFc i).1) hF m hgen' Finset.univ (fun i _ => hm i) hη
  have hc (z : ℂ) : T + L - a z = (T - a z) + L := by abel
  have hLF (i : ι) (z : ℂ) (hz : z ∈ S i) : (T + L - a z).IsFredholm := by
    rw [hc]
    exact (hF i z hz).add_hasFiniteRange hLr
  have hLi (i : ι) (z : ℂ) (hz : z ∈ S i) : (T + L - a z).toLinearMap.index = 0 := by
    rw [hc, fredholm_index_add_hasFiniteRange (hF i z hz) hLr]
    exact hi i z hz
  have hconn (I : Finset ι) : IsConnected (⋃ i ∈ I, F i)ᶜ := by
    have hu : (⋃ i ∈ I, F i) = ⋃ i : I, F i := by
      ext z
      simp only [mem_iUnion]
      constructor
      · rintro ⟨i, hi, hz⟩
        exact ⟨⟨i, hi⟩, hz⟩
      · rintro ⟨i, hz⟩
        exact ⟨i, i.property, hz⟩
    rw [hu]
    exact isConnected_compl_iUnion_of_subset_complementary_components
      (isCompact_essentialSpectrum T).isClosed hₑ (a := fun i : I => p i)
      (fun i j hij => hdisj (fun he => hij (Subtype.ext he)))
      (fun i => (hFc i).1.isClosed) (fun i => hFS i) fun i => (hFc i).2.2.2
  obtain ⟨K, hKr, hKε, hK⟩ := exists_small_finiteRank_avoid_spectrum_of_simultaneous_reduction
    (T + L) hS hSo hFS (fun i => (hFc i).1) hFn hLF hLi m
    (fun i => hL i (Finset.mem_univ i)) hLgen
    (fun B k _ hε' hBF hBi hBg hBr =>
      exists_rankOne_drop_on_finite_fredholm_components B hS hSo
        (fun i => (hFn i).mono (hFS i)) hFS (fun i => (hFc i).1) (fun i => (hFc i).2.2.2)
        (fun i j hij => (hdisj hij).mono (hFS i) (hFS j)) hconn hBF hBi k hBg hBr hε') hη
  have hηδ : η + η ≤ δ := by dsimp [η]; linarith [min_le_right ε δ]
  have hηε : η + η ≤ ε := by dsimp [η]; linarith [min_le_left ε δ]
  have hn : ‖L + K‖ < η + η := (norm_add_le _ _).trans_lt (add_lt_add hLε hKε)
  refine ⟨L + K, hLr.add hKr, hn.trans_le hηε, fun z hz => ?_⟩
  have hdist : dist (T + (L + K)) T < δ := by
    rw [dist_eq_norm, add_sub_cancel_left]
    exact hn.trans_le hηδ
  rcases hguard hdist hz with hv | hv
  · exact hv
  · obtain ⟨i, hiF⟩ := mem_iUnion.mp hv
    exact False.elim (hK i z (interior_subset hiF) (by simpa only [add_assoc] using hz))

end TransitiveOperators
