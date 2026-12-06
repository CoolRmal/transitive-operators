module

public import TransitiveOperators.Approx.FredholmSpectrum
public import TransitiveOperators.Approx.FredholmMeromorphic
public import TransitiveOperators.Approx.FredholmCancel

/-! # Eigenvectors from a correction of full kernel rank -/

@[expose] public section

noncomputable section

open Filter Set Topology ContinuousLinearMap
open scoped InnerProductSpace

namespace TransitiveOperators

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- At each regular point of the corrected pencil, its inverse on the correction range lands in
the original kernel, with the correction itself as left inverse. -/
theorem exists_fredholm_section_of_constant_nullity {T : H →L[ℂ] H}
    (hind : IndexZeroAtSemiFredholmPoints T) {S : Set ℂ} (hS : IsPreconnected S)
    (hSₑ : S ⊆ (essentialSpectrum T)ᶜ) (hSn : S.Nonempty)
    {m : ℕ} (hm : 0 < m)
    (hdim : ∀ z ∈ S, Module.finrank ℂ (T - algebraMap ℂ (H →L[ℂ] H) z).ker = m)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ K : H →L[ℂ] H, FiniteDimensional ℂ K.range ∧ ‖K‖ < ε ∧
      ∃ y : K.range, y ≠ 0 ∧
        (∀ z ∈ S, ∀ᶠ w in 𝓝[≠] z, IsUnit (T + K - algebraMap ℂ (H →L[ℂ] H) w)) ∧
        ∀ z ∈ S, IsUnit (T + K - algebraMap ℂ (H →L[ℂ] H) z) →
          let v := Ring.inverse (T + K - algebraMap ℂ (H →L[ℂ] H) z) (y : H)
          v ∈ (T - algebraMap ℂ (H →L[ℂ] H) z).ker ∧ K v = (y : H) := by
  let A := fun z : ℂ => T - algebraMap ℂ (H →L[ℂ] H) z
  have hf (z) (hz : z ∈ S) : (A z).IsFredholm :=
    isFredholm_sub_of_notMem_essentialSpectrum (hSₑ hz)
  have hdef (z) (hz : z ∈ S) : Module.finrank ℂ (A z).ker =
      Module.finrank ℂ (H ⧸ (A z).range) := by
    let : FiniteDimensional ℂ (A z).ker := (hf z hz).finite_ker
    let : FiniteDimensional ℂ (H ⧸ (A z).range) := (hf z hz).finite_coker
    have hk := hind z (hf z hz).isClosed_range (.inl (hf z hz).finite_ker)
    rwa [← Nat.cast_inj (R := Cardinal), Module.finrank_eq_rank, Module.finrank_eq_rank]
  obtain ⟨p, hp⟩ := hSn
  obtain ⟨K, hK, hKdim, hKn, hpK⟩ :=
    exists_finiteRank_add_isUnit_of_finrank_ker_eq_coker_with_rank (A p) (hf p hp).isClosed_range
      (hf p hp).finite_ker (hf p hp).finite_coker (hdef p hp) hε
  let B := fun z => A z + K
  have hBeq (z : ℂ) : B z = T + K - algebraMap ℂ (H →L[ℂ] H) z := by
    dsimp [B, A]
    abel
  let : FiniteDimensional ℂ K.range := hK
  have hdimK : Module.finrank ℂ K.range = m := hKdim.trans (hdim p hp)
  have hpos : 0 < Module.finrank ℂ K.range := hdimK ▸ hm
  obtain ⟨y, hy⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hpos
  refine ⟨K, hK, hKn, y, hy, ?_, ?_⟩
  · intro z hz
    simp_rw [← hBeq]
    refine eventually_isUnit_of_pencil_of_exists_isUnit hS ?_ ?_ ⟨p, hp, hpK⟩ hz
    · intro w _
      let L := (Algebra.linearMap ℂ (H →L[ℂ] H)).toContinuousLinearMap
      exact (analyticAt_const.sub (L.analyticAt w)).add analyticAt_const
    · intro w hw
      have hKr : K.toLinearMap.HasFiniteRange := Submodule.FG.of_finite
      have hBw := (hf w hw).add_hasFiniteRange hKr
      have hidx := fredholm_index_add_hasFiniteRange (hf w hw) hKr
      change (B w).index = (A w).index at hidx
      have hBdef : Module.finrank ℂ (B w).ker = Module.finrank ℂ (H ⧸ (B w).range) := by
        rw [LinearMap.index_eq_finrank_sub, LinearMap.index_eq_finrank_sub, hdef w hw] at hidx
        omega
      obtain ⟨K', hK', -, hKw⟩ := exists_finiteRank_add_isUnit_of_finrank_ker_eq_coker
        (B w) hBw.isClosed_range hBw.finite_ker hBw.finite_coker hBdef zero_lt_one
      exact ⟨K', hK', hKw⟩
  · intro z hz hu
    simp_rw [← hBeq] at hu ⊢
    let U : K.range →L[ℂ] H := K.range.subtypeL
    let V : H →L[ℂ] K.range := K.codRestrict K.range fun x => ⟨x, rfl⟩
    have hUV : U.comp V = K := rfl
    have hsub : B z - U.comp V = A z := by rw [hUV]; exact add_sub_cancel_right _ _
    have h := inverse_comp_apply_mem_ker_of_finrank_eq hu U V
      (by rw [hsub, hdim z hz, hdimK]) y
    rw [hsub] at h
    exact ⟨h.1, congrArg Subtype.val h.2⟩

/-- A positive generic Fredholm nullity yields a nowhere-zero analytic kernel vector
near any compact set in the parameter domain. Isolated exceptional nullities are allowed. -/
theorem exists_nonvanishing_analytic_fredholm_section_of_generic_nullity
    {T : H →L[ℂ] H} {S K : Set ℂ} (hS : IsOpen S) (hSpre : IsPreconnected S) (hSn : S.Nonempty)
    (hF : ∀ z ∈ S, (T - algebraMap ℂ (H →L[ℂ] H) z).IsFredholm)
    (hidx : ∀ z ∈ S, (T - algebraMap ℂ (H →L[ℂ] H) z).index = 0)
    (hK : IsCompact K) (hKS : K ⊆ S) {m : ℕ} (hm : 0 < m)
    (hdim : ∀ z ∈ S, ∀ᶠ w in 𝓝[≠] z,
      Module.finrank ℂ (T - algebraMap ℂ (H →L[ℂ] H) w).ker = m) :
    ∃ g : ℂ → H, AnalyticOnNhd ℂ g K ∧ (∀ z ∈ K, g z ≠ 0) ∧
      (∀ z ∈ K, (T - algebraMap ℂ (H →L[ℂ] H) z) (g z) = 0) ∧
      ∃ L : H →L[ℂ] ℂ, ∀ z ∈ K, analyticOrderAt (fun w => L (g w)) z ≠ ⊤ := by
  let A := fun z : ℂ => T - algebraMap ℂ (H →L[ℂ] H) z
  have hA : AnalyticOnNhd ℂ A S := by
    intro w _
    let L := (Algebra.linearMap ℂ (H →L[ℂ] H)).toContinuousLinearMap
    exact analyticAt_const.sub (L.analyticAt w)
  have hdef (z) (hz : z ∈ S) : Module.finrank ℂ (A z).ker =
      Module.finrank ℂ (H ⧸ (A z).range) := by
    have h := hidx z hz
    rw [LinearMap.index_eq_finrank_sub] at h
    exact_mod_cast sub_eq_zero.mp h
  obtain ⟨z, hz⟩ := hSn
  have hzS : ∀ᶠ w in 𝓝[≠] z, w ∈ S :=
    nhdsWithin_le_nhds (hS.mem_nhds hz)
  obtain ⟨p, hp, hpdim⟩ := (hzS.and (hdim z hz)).exists
  obtain ⟨J, hJ, hJdim, _, hpJ⟩ :=
    exists_finiteRank_add_isUnit_of_finrank_ker_eq_coker_with_rank (A p) (hF p hp).isClosed_range
      (hF p hp).finite_ker (hF p hp).finite_coker (hdef p hp) zero_lt_one
  let B := fun w => A w + J
  have hB : AnalyticOnNhd ℂ B S := fun w hw => (hA w hw).add analyticAt_const
  let : FiniteDimensional ℂ J.range := hJ
  have hdimJ : Module.finrank ℂ J.range = m := hJdim.trans hpdim
  have hpos : 0 < Module.finrank ℂ J.range := hdimJ ▸ hm
  obtain ⟨y, hy⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hpos
  have hcorrect (w) (hw : w ∈ S) :
      ∃ J' : H →L[ℂ] H, FiniteDimensional ℂ J'.range ∧ IsUnit (B w + J') := by
    have hJr : J.toLinearMap.HasFiniteRange := Submodule.FG.of_finite
    have hBw := (hF w hw).add_hasFiniteRange hJr
    have hi := fredholm_index_add_hasFiniteRange (hF w hw) hJr
    change (B w).index = (A w).index at hi
    have hBdef : Module.finrank ℂ (B w).ker = Module.finrank ℂ (H ⧸ (B w).range) := by
      rw [LinearMap.index_eq_finrank_sub, LinearMap.index_eq_finrank_sub, hdef w hw] at hi
      omega
    obtain ⟨J', hJ', -, hJw⟩ := exists_finiteRank_add_isUnit_of_finrank_ker_eq_coker
      (B w) hBw.isClosed_range hBw.finite_ker hBw.finite_coker hBdef zero_lt_one
    exact ⟨J', hJ', hJw⟩
  let f := fun w => Ring.inverse (B w) (y : H)
  have hf' := meromorphicOn_inverse_of_pencil_of_exists_isUnit hSpre hB hcorrect ⟨p, hp, hpJ⟩
  have hf : MeromorphicOn f S := fun w hw =>
    meromorphicAt_apply_continuousLinearMap (hf' w hw) (ContinuousLinearMap.apply ℂ H (y : H))
  have he : ∀ᶠ w in codiscreteWithin S, A w (f w) = 0 ∧ J (f w) = (y : H) := by
    refine eventually_codiscreteWithin_iff_forall_eventually_nhdsNE.mpr fun w hw => ?_
    have hu := eventually_isUnit_of_pencil_of_exists_isUnit hSpre hB hcorrect ⟨p, hp, hpJ⟩ hw
    filter_upwards [hu, hdim w hw] with v hv hvr _
    let U : J.range →L[ℂ] H := J.range.subtypeL
    let V : H →L[ℂ] J.range := J.codRestrict J.range fun x => ⟨x, rfl⟩
    have hsub : B v - U.comp V = A v := add_sub_cancel_right _ _
    have h := inverse_comp_apply_mem_ker_of_finrank_eq hv U V
      (by rw [hsub, hvr, hdimJ]) y
    rw [hsub] at h
    exact ⟨h.1, congrArg Subtype.val h.2⟩
  have hyH : (y : H) ≠ 0 := fun h => hy (Subtype.ext h)
  have hne : ∀ᶠ w in codiscreteWithin S, f w ≠ 0 := he.mono fun w hw hz =>
    hyH (hw.2.symm.trans (hz ▸ map_zero J))
  let L : H →L[ℂ] ℂ := (innerSL ℂ (y : H)).comp J
  have hL : ∀ᶠ w in codiscreteWithin S, L (f w) ≠ 0 := he.mono fun w hw => by
    change ⟪(y : H), J (f w)⟫_ℂ ≠ 0
    rw [hw.2, ne_eq, inner_self_eq_zero]
    exact hyH
  obtain ⟨g, hg, hgne, hgker, hgp⟩ :=
    exists_nonvanishing_analyticOnNhd_kernel_of_meromorphicOn_pairings hS hK hKS
      (fun w hw => (hA w hw).continuousAt) hf hne (he.mono fun _ hw => hw.1)
  exact ⟨g, hg, hgne, hgker, L, hgp L hL⟩

end TransitiveOperators
