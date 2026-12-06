module

public import TransitiveOperators.Approx.FredholmRegularize
public import TransitiveOperators.Approx.FredholmNullity

/-! # Removing finitely many exceptional Fredholm nullities -/

@[expose] public section

noncomputable section

open Filter Set Topology ContinuousLinearMap

namespace TransitiveOperators

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A small finite-rank perturbation makes the nullity generic on a prescribed finite set. -/
theorem exists_small_finiteRank_regularize_nullity (T : H →L[ℂ] H) {S : Set ℂ}
    (hS : IsPreconnected S) (hF : ∀ z ∈ S, (T - algebraMap ℂ (H →L[ℂ] H) z).IsFredholm)
    {m : ℕ} (hm : 0 < m)
    (hgen : ∀ z ∈ S, ∀ᶠ w in 𝓝[≠] z,
      Module.finrank ℂ (T - algebraMap ℂ (H →L[ℂ] H) w).ker = m)
    (s : Finset ℂ) (hs : (s : Set ℂ) ⊆ S) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : H →L[ℂ] H, K.toLinearMap.HasFiniteRange ∧ ‖K‖ < ε ∧
      (∀ z ∈ s, Module.finrank ℂ (T + K - algebraMap ℂ (H →L[ℂ] H) z).ker = m) ∧
      ∀ z : ℂ, z ∉ s →
        Module.finrank ℂ (T + K - algebraMap ℂ (H →L[ℂ] H) z).ker =
          Module.finrank ℂ (T - algebraMap ℂ (H →L[ℂ] H) z).ker := by
  classical
  let a := algebraMap ℂ (H →L[ℂ] H)
  let ν (B : H →L[ℂ] H) (z : ℂ) := Module.finrank ℂ (B - a z).ker
  let d (B : H →L[ℂ] H) := ∑ z ∈ s, (ν B z - m)
  change ∃ K : H →L[ℂ] H, K.toLinearMap.HasFiniteRange ∧ ‖K‖ < ε ∧
    (∀ z ∈ s, ν (T + K) z = m) ∧ ∀ z : ℂ, z ∉ s → ν (T + K) z = ν T z
  change (∀ z ∈ S, ∀ᶠ w in 𝓝[≠] z, ν T w = m) at hgen
  generalize hd : d T = n
  induction n using Nat.strong_induction_on generalizing T ε with
  | ind n ih =>
    obtain ⟨k, hk⟩ := exists_generic_nullity_of_isPreconnected T hS hF
    have hkm (z : ℂ) (hz : z ∈ S) : k = m := by
      obtain ⟨w, hwk, hwm⟩ := ((hk z hz).2.2.and (hgen z hz)).exists
      exact hwk.symm.trans hwm
    by_cases h : ∀ z ∈ s, ν T z = m
    · refine ⟨0, ?_, by simpa using hε, by simpa using h, by simp⟩
      simp
    push Not at h
    obtain ⟨z, hz, hne⟩ := h
    have hzS : z ∈ S := hs hz
    have hmle : m ≤ ν T z := by simpa only [hkm z hzS] using (hk z hzS).2.1
    have hm_lt := lt_of_le_of_ne hmle hne.symm
    have hstable : Module.finrank ℂ ((T - a z).ker ⊓ stableRange (T - a z) :
        Submodule ℂ H) = m := (hk z hzS).1.symm.trans (hkm z hzS)
    obtain ⟨L, hLr, hLε, hLlt, hL⟩ := exists_small_reduce_exceptional_nullity (hF z hzS)
      (by rwa [hstable]) (by rwa [hstable]) (half_pos hε)
    have hcomm (w : ℂ) : T + L - a w = (T - a w) + L := by abel
    have hLt : ν (T + L) z < ν T z := by
      show Module.finrank ℂ (T + L - a z).ker < Module.finrank ℂ (T - a z).ker
      rw [hcomm]
      exact hLlt
    have hEq (w : ℂ) (hw : w ≠ z) : ν (T + L) w = ν T w := by
      obtain ⟨e⟩ := hL (w - z) (sub_ne_zero.mpr hw)
      have hleft : T - a z + L - a (w - z) = T + L - a w := by rw [map_sub]; abel
      have hright : T - a z - a (w - z) = T - a w := by rw [map_sub]; abel
      have he := e.finrank_eq
      change Module.finrank ℂ (T - a z + L - a (w - z)).ker =
        Module.finrank ℂ (T - a z - a (w - z)).ker at he
      rwa [hleft, hright] at he
    have hnlt : d (T + L) < n := by
      rw [← hd]
      refine Finset.sum_lt_sum (fun w _ => ?_) ⟨z, hz, ?_⟩
      · by_cases hw : w = z
        · subst w
          exact Nat.sub_le_sub_right hLt.le m
        · rw [hEq w hw]
      · omega
    have hF' (w : ℂ) (hw : w ∈ S) : (T + L - a w).IsFredholm :=
      hcomm w ▸ (hF w hw).add_hasFiniteRange hLr
    have hgen' (w : ℂ) (hw : w ∈ S) : ∀ᶠ v in 𝓝[≠] w, ν (T + L) v = m := by
      have hne' : ∀ᶠ v in 𝓝[≠] w, v ≠ z := by
        by_cases hwz : w = z
        · subst w
          exact self_mem_nhdsWithin
        · exact nhdsWithin_le_nhds ((isOpen_compl_singleton : IsOpen ({z}ᶜ : Set ℂ)).mem_nhds hwz)
      filter_upwards [hgen w hw, hne'] with v hv hvz
      rwa [hEq v hvz]
    obtain ⟨K, hKr, hKε, hK, hKout⟩ :=
      ih (d (T + L)) hnlt (T + L) hF' (half_pos hε) hgen' rfl
    refine ⟨L + K, hLr.add hKr, (norm_add_le _ _).trans_lt (by linarith), ?_, ?_⟩
    · simpa only [add_assoc] using hK
    · intro w hw
      rw [← add_assoc, hKout w hw]
      exact hEq w (by rintro rfl; exact hw hz)

/-- Simultaneous regularization on compact sets in distinct Fredholm components. -/
theorem exists_small_finiteRank_regularize_nullity_on_compacts {ι : Type*}
    (T : H →L[ℂ] H) {S F : ι → Set ℂ} (hS : ∀ i, IsPreconnected (S i))
    (hdisj : Pairwise fun i j => Disjoint (S i) (S j))
    (hFS : ∀ i, F i ⊆ S i) (hFc : ∀ i, IsCompact (F i))
    (hF : ∀ i, ∀ z ∈ S i, (T - algebraMap ℂ (H →L[ℂ] H) z).IsFredholm)
    (m : ι → ℕ)
    (hgen : ∀ i, ∀ z ∈ S i, ∀ᶠ w in 𝓝[≠] z,
      Module.finrank ℂ (T - algebraMap ℂ (H →L[ℂ] H) w).ker = m i)
    (s : Finset ι) (hm : ∀ i ∈ s, 0 < m i) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : H →L[ℂ] H, K.toLinearMap.HasFiniteRange ∧ ‖K‖ < ε ∧
      (∀ i ∈ s, ∀ z ∈ F i, Module.finrank ℂ (T + K - algebraMap ℂ (H →L[ℂ] H) z).ker = m i) ∧
      (∀ z ∉ ⋃ i ∈ s, F i, Module.finrank ℂ (T + K - algebraMap ℂ (H →L[ℂ] H) z).ker =
        Module.finrank ℂ (T - algebraMap ℂ (H →L[ℂ] H) z).ker) ∧
      ∀ i, ∀ z ∈ S i, ∀ᶠ w in 𝓝[≠] z,
        Module.finrank ℂ (T + K - algebraMap ℂ (H →L[ℂ] H) w).ker = m i := by
  classical
  let a := algebraMap ℂ (H →L[ℂ] H)
  let ν (B : H →L[ℂ] H) (z : ℂ) := Module.finrank ℂ (B - a z).ker
  change (∀ i, ∀ z ∈ S i, ∀ᶠ w in 𝓝[≠] z, ν T w = m i) at hgen
  change ∃ K : H →L[ℂ] H, K.toLinearMap.HasFiniteRange ∧ ‖K‖ < ε ∧
    (∀ i ∈ s, ∀ z ∈ F i, ν (T + K) z = m i) ∧
    (∀ z ∉ ⋃ i ∈ s, F i, ν (T + K) z = ν T z) ∧
    ∀ i, ∀ z ∈ S i, ∀ᶠ w in 𝓝[≠] z, ν (T + K) w = m i
  induction s using Finset.induction_on generalizing T ε with
  | empty => exact ⟨0, by simp, by simpa using hε, by simp, by simp, by simpa using hgen⟩
  | insert i s hi ih =>
    have hE := finite_exceptional_nullity_on_compact T (hFc i) (hFS i) (hgen i)
    let e := hE.toFinset
    have he (z : ℂ) : z ∈ e ↔ z ∈ F i ∧ ν T z ≠ m i := hE.mem_toFinset
    obtain ⟨L, hLr, hLε, hL, hLout⟩ := exists_small_finiteRank_regularize_nullity T (hS i)
      (hF i) (hm i (Finset.mem_insert_self _ _)) (hgen i) e
      (fun z hz => hFS i ((he z).mp hz).1) (half_pos hε)
    have hc (z : ℂ) : T + L - a z = (T - a z) + L := by abel
    have hF' (j : ι) (z : ℂ) (hz : z ∈ S j) : (T + L - a z).IsFredholm := by
      rw [hc]
      exact (hF j z hz).add_hasFiniteRange hLr
    have hgen' (j : ι) (z : ℂ) (hz : z ∈ S j) : ∀ᶠ w in 𝓝[≠] z, ν (T + L) w = m j := by
      have hnear : ∀ᶠ w in 𝓝[≠] z, w ∉ e := by
        apply (eventually_nhdsWithin_iff.mpr ?_)
        have hEcl : IsClosed (↑(e.erase z) : Set ℂ) := (e.erase z).finite_toSet.isClosed
        have hzE : z ∈ (↑(e.erase z) : Set ℂ)ᶜ := by simp
        filter_upwards [hEcl.isOpen_compl.mem_nhds hzE] with w hw hz'
        exact fun hwe => hw (Finset.mem_erase.mpr ⟨hz', hwe⟩)
      filter_upwards [hnear, hgen j z hz] with w hwE hw
      exact (hLout w hwE).trans hw
    obtain ⟨K, hKr, hKε, hK, hKout, hKgen⟩ := ih (T + L) hF'
      (fun j hj => hm j (Finset.mem_insert_of_mem hj)) (half_pos hε) hgen'
    refine ⟨L + K, hLr.add hKr, (norm_add_le _ _).trans_lt (by linarith), ?_, ?_, ?_⟩
    · intro j hj z hz
      rw [← add_assoc]
      rcases Finset.mem_insert.mp hj with rfl | hj
      · have hout : z ∉ ⋃ k ∈ s, F k := by
          simp only [mem_iUnion, not_exists]
          exact fun k hk hzk => (Set.disjoint_left.mp (hdisj (ne_of_mem_of_not_mem hk hi)))
            (hFS k hzk) (hFS j hz)
        rw [hKout z hout]
        by_cases hze : z ∈ e
        · exact hL z hze
        · exact (hLout z hze).trans (by
            by_contra hn
            exact hze ((he z).mpr ⟨hz, hn⟩))
      · exact hK j hj z hz
    · intro z hz
      have hzs : z ∉ ⋃ k ∈ s, F k := by
        simpa only [mem_iUnion, not_exists] using
          fun k hk (hzk : z ∈ F k) => hz (mem_iUnion.mpr ⟨k, mem_iUnion.mpr
            ⟨Finset.mem_insert_of_mem hk, hzk⟩⟩)
      have hzE : z ∉ e := fun hze => hz (mem_iUnion.mpr ⟨i, mem_iUnion.mpr
        ⟨Finset.mem_insert_self _ _, ((he z).mp hze).1⟩⟩)
      rw [← add_assoc, hKout z hzs]
      exact hLout z hzE
    · simpa only [add_assoc] using hKgen

end TransitiveOperators
