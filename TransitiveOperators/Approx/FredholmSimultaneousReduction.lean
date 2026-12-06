module

public import TransitiveOperators.Approx.FredholmNullityReduction

/-! # Simultaneous rank-one reduction in finitely many Fredholm components -/

@[expose] public section

noncomputable section

open Filter Set Topology ContinuousLinearMap

namespace TransitiveOperators

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Being invertible at every parameter of a compact set is open in operator norm. -/
theorem eventually_notMem_spectrum_on_isCompact {T : H →L[ℂ] H} {F : Set ℂ}
    (hF : IsCompact F) (hT : ∀ z ∈ F, z ∉ spectrum ℂ T) :
    ∀ᶠ B in 𝓝 T, ∀ z ∈ F, z ∉ spectrum ℂ B := by
  apply hF.eventually_forall_of_forall_eventually
  intro z hz
  let f : (H →L[ℂ] H) × ℂ → H →L[ℂ] H := fun p => p.1 - algebraMap ℂ (H →L[ℂ] H) p.2
  have hf : Continuous f := continuous_fst.sub (continuous_algebraMap ℂ _ |>.comp continuous_snd)
  have he : ∀ᶠ p in 𝓝 (T, z), IsUnit (f p) :=
    ((Units.isOpen.preimage hf).mem_nhds (IsUnit.sub_iff.mp (spectrum.notMem_iff.mp (hT z hz))))
  exact he.mono fun p hp => spectrum.notMem_iff.mpr (IsUnit.sub_iff.mp hp)

/-- Iterating a uniform rank-one correction over the active components removes all the
spectrum from a finite family of compact sets. -/
theorem exists_small_finiteRank_avoid_spectrum_of_simultaneous_reduction
    {ι : Type*} [Fintype ι] (T : H →L[ℂ] H) {S F : ι → Set ℂ}
    (hS : ∀ i, IsPreconnected (S i)) (hSo : ∀ i, IsOpen (S i))
    (hFS : ∀ i, F i ⊆ S i) (hFc : ∀ i, IsCompact (F i)) (hFn : ∀ i, (F i).Nonempty)
    (hF : ∀ i, ∀ z ∈ S i, (T - algebraMap ℂ (H →L[ℂ] H) z).IsFredholm)
    (hind : ∀ i, ∀ z ∈ S i, (T - algebraMap ℂ (H →L[ℂ] H) z).toLinearMap.index = 0)
    (m : ι → ℕ)
    (hreg : ∀ i, ∀ z ∈ F i, Module.finrank ℂ (T - algebraMap ℂ (H →L[ℂ] H) z).ker = m i)
    (hgen : ∀ i, ∀ z ∈ S i, ∀ᶠ w in 𝓝[≠] z,
      Module.finrank ℂ (T - algebraMap ℂ (H →L[ℂ] H) w).ker = m i)
    (hstep : let a := algebraMap ℂ (H →L[ℂ] H)
      ∀ (B : H →L[ℂ] H) (k : ι → ℕ) (δ : ℝ), 0 < δ →
        (∀ i, ∀ z ∈ S i, (B - a z).IsFredholm) →
        (∀ i, ∀ z ∈ S i, (B - a z).toLinearMap.index = 0) →
        (∀ i, ∀ z ∈ S i, ∀ᶠ w in 𝓝[≠] z, Module.finrank ℂ (B - a w).ker = k i) →
        (∀ i, ∀ z ∈ F i, Module.finrank ℂ (B - a z).ker = k i) →
        ∃ (u v : H) (t : ℂ), ‖t • InnerProductSpace.rankOne ℂ u v‖ < δ ∧
          ∀ i, 0 < k i → ∀ z ∈ F i,
            Module.finrank ℂ (B + t • InnerProductSpace.rankOne ℂ u v - a z).ker = k i - 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ K : H →L[ℂ] H, K.toLinearMap.HasFiniteRange ∧ ‖K‖ < ε ∧
      ∀ i, ∀ z ∈ F i, z ∉ spectrum ℂ (T + K) := by
  classical
  let a := algebraMap ℂ (H →L[ℂ] H)
  let ν (B : H →L[ℂ] H) (z : ℂ) := Module.finrank ℂ (B - a z).ker
  change (∀ i, ∀ z ∈ F i, ν T z = m i) at hreg
  change (∀ i, ∀ z ∈ S i, ∀ᶠ w in 𝓝[≠] z, ν T w = m i) at hgen
  generalize hd : (∑ i, m i) = n
  induction n using Nat.strong_induction_on generalizing T m ε with
  | ind n ih =>
    have hinactive (i : ι) (hi : m i = 0) (z : ℂ) (hz : z ∈ F i) : z ∉ spectrum ℂ T := by
      rw [spectrum.notMem_iff, ← IsUnit.sub_iff]
      exact isUnit_of_isFredholm_of_index_zero_of_nullity_zero (hF i z (hFS i hz))
        (hind i z (hFS i hz)) ((hreg i z hz).trans hi)
    by_cases hzero : ∀ i, m i = 0
    · exact ⟨0, by simp, by simpa using hε, by simpa using fun i => hinactive i (hzero i)⟩
    obtain ⟨j, hj⟩ := not_forall.mp hzero
    have hnear : ∀ᶠ B in 𝓝 T, ∀ i, m i = 0 → ∀ z ∈ F i, z ∉ spectrum ℂ B := by
      rw [Filter.eventually_all]
      intro i
      by_cases hi : m i = 0
      · exact (eventually_notMem_spectrum_on_isCompact (hFc i) (hinactive i hi)).mono
          fun _ h _ => h
      · exact Filter.Eventually.of_forall fun _ hn => (hi hn).elim
    obtain ⟨δ, hδ, hnearδ⟩ := Metric.eventually_nhds_iff.mp hnear
    obtain ⟨u, v, t, hRε, hR⟩ := hstep T m (min (ε / 2) δ) (lt_min (half_pos hε) hδ)
      hF hind hgen hreg
    let R := t • InnerProductSpace.rankOne ℂ u v
    have hRr : R.toLinearMap.HasFiniteRange := by
      have hp : R.range ≤ ℂ ∙ u := by
        rintro _ ⟨y, rfl⟩
        exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))
      let : FiniteDimensional ℂ R.range := Submodule.finiteDimensional_of_le hp
      exact Submodule.FG.of_finite
    have hdist : dist (T + R) T < δ := by
      rw [dist_eq_norm, add_sub_cancel_left]
      exact hRε.trans_le (min_le_right _ _)
    have hc (z : ℂ) : T + R - a z = (T - a z) + R := by abel
    have hF' (i : ι) (z : ℂ) (hz : z ∈ S i) : (T + R - a z).IsFredholm := by
      rw [hc]
      exact (hF i z hz).add_hasFiniteRange hRr
    have hind' (i : ι) (z : ℂ) (hz : z ∈ S i) : (T + R - a z).toLinearMap.index = 0 := by
      rw [hc, fredholm_index_add_hasFiniteRange (hF i z hz) hRr]
      exact hind i z hz
    let m' (i : ι) := m i - 1
    have hreg' (i : ι) (z : ℂ) (hz : z ∈ F i) : ν (T + R) z = m' i := by
      by_cases hi : m i = 0
      · have hu : IsUnit (T + R - a z) := IsUnit.sub_iff.mp
          (spectrum.notMem_iff.mp (hnearδ hdist i hi z hz))
        have hk : (T + R - a z).ker = ⊥ :=
          LinearMap.ker_eq_bot.mpr (ContinuousLinearMap.isUnit_iff_bijective.mp hu).1
        change Module.finrank ℂ (T + R - a z).ker = m i - 1
        rw [hk, hi]
        simp
      · exact hR i (Nat.pos_of_ne_zero hi) z hz
    have hgen' (i : ι) (z : ℂ) (hz : z ∈ S i) : ∀ᶠ w in 𝓝[≠] z, ν (T + R) w = m' i := by
      obtain ⟨k, hk⟩ := exists_generic_nullity_of_isPreconnected (T + R) (hS i) (hF' i)
      obtain ⟨p, hp⟩ := hFn i
      have hk_le : k ≤ m' i := (hk p (hFS i hp)).2.1.trans (hreg' i p hp).le
      have hm_le : m' i ≤ k := by
        have hSnear : S i ∈ 𝓝[≠] z := nhdsWithin_le_nhds ((hSo i).mem_nhds hz)
        obtain ⟨w, ⟨hw, hw'⟩, hwS⟩ := (((hgen i z hz).and (hk z hz).2.2).and hSnear).exists
        have hb : (T - a w + R).IsFredholm := (hF i w hwS).add_hasFiniteRange hRr
        have hle := finrank_ker_le_finrank_ker_add_smul_rankOne_add_one (hF i w hwS) hb
        change ν (T + R) w = k at hw'
        rw [← hc] at hle
        change ν T w ≤ ν (T + R) w + 1 at hle
        rw [hw, hw'] at hle
        exact Nat.sub_le_of_le_add hle
      simpa only [le_antisymm hk_le hm_le] using (hk z hz).2.2
    have hnlt : (∑ i, m' i) < n := by
      rw [← hd]
      exact Finset.sum_lt_sum (fun i _ => Nat.sub_le (m i) 1)
        ⟨j, Finset.mem_univ _, Nat.sub_lt (Nat.pos_of_ne_zero hj) zero_lt_one⟩
    obtain ⟨K, hKr, hKε, hK⟩ :=
      ih (∑ i, m' i) hnlt (T + R) hF' hind' m' (half_pos hε) hreg' hgen' rfl
    refine ⟨R + K, hRr.add hKr, (norm_add_le _ _).trans_lt ?_, ?_⟩
    · have hr : ‖R‖ < ε / 2 := hRε.trans_le (min_le_left _ _)
      linarith
    · simpa only [add_assoc] using hK

end TransitiveOperators
