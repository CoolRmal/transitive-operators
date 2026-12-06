module

public import TransitiveOperators.Approx.FredholmNullity
public import TransitiveOperators.Approx.FredholmCorrection

/-! # Iterating uniform nullity reduction on a compact set -/

@[expose] public section

noncomputable section

open Filter Set Topology ContinuousLinearMap
open scoped InnerProductSpace

namespace TransitiveOperators

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- An index-zero Fredholm operator of zero nullity is invertible. -/
theorem isUnit_of_isFredholm_of_index_zero_of_nullity_zero {A : H →L[ℂ] H}
    (hF : A.IsFredholm) (hi : A.toLinearMap.index = 0) (hk : Module.finrank ℂ A.ker = 0) :
    IsUnit A := by
  let : FiniteDimensional ℂ A.ker := hF.finite_ker
  let : FiniteDimensional ℂ (H ⧸ A.range) := hF.finite_coker
  rw [LinearMap.index_eq_finrank_sub] at hi
  have hr : Module.finrank ℂ (H ⧸ A.range) = 0 := by
    exact_mod_cast (sub_eq_zero.mp hi).symm.trans (congrArg (Nat.cast : ℕ → ℤ) hk)
  apply ContinuousLinearMap.isUnit_iff_bijective.mpr
  constructor
  · exact LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp hk)
  · apply LinearMap.range_eq_top.mp
    let : Subsingleton (H ⧸ A.range) := Module.finrank_zero_iff.mp hr
    exact Submodule.Quotient.subsingleton_iff.mp inferInstance

omit [CompleteSpace H] in
/-- A rank-one update can lower the nullity by at most one. -/
theorem finrank_ker_le_finrank_ker_add_smul_rankOne_add_one
    {A : H →L[ℂ] H} (hA : A.IsFredholm) {u v : H} {t : ℂ}
    (hB : (A + t • InnerProductSpace.rankOne ℂ u v).IsFredholm) :
    Module.finrank ℂ A.ker ≤
      Module.finrank ℂ (A + t • InnerProductSpace.rankOne ℂ u v).ker + 1 := by
  let : FiniteDimensional ℂ A.ker := hA.finite_ker
  let : FiniteDimensional ℂ (A + t • InnerProductSpace.rankOne ℂ u v).ker := hB.finite_ker
  let L := (innerSL ℂ v).toLinearMap.domRestrict A.ker
  have hD : Submodule.map A.ker.subtype L.ker = A.ker ⊓ (innerSL ℂ v).ker := by
    rw [show L.ker = Submodule.comap A.ker.subtype (innerSL ℂ v).ker from rfl,
      Submodule.map_comap_subtype]
  have hK : Module.finrank ℂ L.ker ≤
      Module.finrank ℂ (A + t • InnerProductSpace.rankOne ℂ u v).ker := by
    rw [← Submodule.finrank_map_subtype_eq A.ker L.ker, hD]
    apply Submodule.finrank_mono
    intro x hx
    obtain ⟨hxA, hxv⟩ := Submodule.mem_inf.mp hx
    change ⟪v, x⟫_ℂ = 0 at hxv
    simpa [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, InnerProductSpace.rankOne_apply, hxv]
      using hxA
  have hL : Module.finrank ℂ L.range ≤ 1 := by
    simpa using Submodule.finrank_le L.range
  have hr := L.finrank_range_add_finrank_ker
  omega

/-- If a single rank-one update removes one kernel dimension uniformly on `F`, iteration
removes the entire kernel on `F` while preserving the zero Fredholm index on `S`. -/
theorem exists_small_finiteRank_invertible_on_of_uniform_reduction
    (T : H →L[ℂ] H) {S F : Set ℂ} (hS : IsPreconnected S) (hSo : IsOpen S)
    (hFS : F ⊆ S) (hFn : F.Nonempty)
    (hF : ∀ z ∈ S, (T - algebraMap ℂ (H →L[ℂ] H) z).IsFredholm)
    (hind : ∀ z ∈ S, (T - algebraMap ℂ (H →L[ℂ] H) z).toLinearMap.index = 0)
    {m : ℕ}
    (hreg : ∀ z ∈ F, Module.finrank ℂ (T - algebraMap ℂ (H →L[ℂ] H) z).ker = m)
    (hgen : ∀ z ∈ S, ∀ᶠ w in 𝓝[≠] z,
      Module.finrank ℂ (T - algebraMap ℂ (H →L[ℂ] H) w).ker = m)
    (hstep : let a := algebraMap ℂ (H →L[ℂ] H)
      ∀ (B : H →L[ℂ] H) (k : ℕ) (δ : ℝ), 0 < k → 0 < δ →
        (∀ z ∈ S, (B - a z).IsFredholm) →
        (∀ z ∈ S, (B - a z).toLinearMap.index = 0) →
        (∀ z ∈ S, ∀ᶠ w in 𝓝[≠] z, Module.finrank ℂ (B - a w).ker = k) →
        (∀ z ∈ F, Module.finrank ℂ (B - a z).ker = k) →
        ∃ (u v : H) (t : ℂ), ‖t • InnerProductSpace.rankOne ℂ u v‖ < δ ∧
          ∀ z ∈ F, Module.finrank ℂ
            (B + t • InnerProductSpace.rankOne ℂ u v - a z).ker = k - 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ K : H →L[ℂ] H, K.toLinearMap.HasFiniteRange ∧ ‖K‖ < ε ∧
      ∀ z ∈ F, z ∉ spectrum ℂ (T + K) := by
  let a := algebraMap ℂ (H →L[ℂ] H)
  let ν (B : H →L[ℂ] H) (z : ℂ) := Module.finrank ℂ (B - a z).ker
  change (∀ z ∈ F, ν T z = m) at hreg
  change (∀ z ∈ S, ∀ᶠ w in 𝓝[≠] z, ν T w = m) at hgen
  induction m generalizing T ε with
  | zero =>
    refine ⟨0, by simp, by simpa using hε, fun z hz => ?_⟩
    rw [add_zero, spectrum.notMem_iff, ← IsUnit.sub_iff]
    exact isUnit_of_isFredholm_of_index_zero_of_nullity_zero (hF z (hFS hz))
      (hind z (hFS hz)) (hreg z hz)
  | succ m ih =>
    obtain ⟨u, v, t, hRε, hR⟩ :=
      hstep T (m + 1) (ε / 2) (Nat.succ_pos _) (half_pos hε) hF hind hgen hreg
    let R := t • InnerProductSpace.rankOne ℂ u v
    have hRr : R.toLinearMap.HasFiniteRange := by
      have hp : R.range ≤ ℂ ∙ u := by
        rintro _ ⟨y, rfl⟩
        exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))
      let : FiniteDimensional ℂ R.range := Submodule.finiteDimensional_of_le hp
      exact Submodule.FG.of_finite
    have hc (z : ℂ) : T + R - a z = (T - a z) + R := by abel
    have hF' (z : ℂ) (hz : z ∈ S) : (T + R - a z).IsFredholm := by
      rw [hc]
      exact (hF z hz).add_hasFiniteRange hRr
    have hi' (z : ℂ) (hz : z ∈ S) : (T + R - a z).toLinearMap.index = 0 := by
      rw [hc, fredholm_index_add_hasFiniteRange (hF z hz) hRr]
      exact hind z hz
    have hreg' (z : ℂ) (hz : z ∈ F) : ν (T + R) z = m := by
      simpa only [R, ν, Nat.add_sub_cancel] using hR z hz
    obtain ⟨k, hk⟩ := exists_generic_nullity_of_isPreconnected (T + R) hS hF'
    have hk_le : k ≤ m := by
      obtain ⟨z, hz⟩ := hFn
      exact (hk z (hFS hz)).2.1.trans (hreg' z hz).le
    have hm_le : m ≤ k := by
      obtain ⟨z, hz⟩ := hFn
      have he : ∀ᶠ w in 𝓝[≠] z, w ∈ S → m + 1 ≤ k + 1 := by
        filter_upwards [hgen z (hFS hz), (hk z (hFS hz)).2.2] with w hw hw' hwS
        have hb : (T - a w + R).IsFredholm := (hF w hwS).add_hasFiniteRange hRr
        have hle := finrank_ker_le_finrank_ker_add_smul_rankOne_add_one (hF w hwS) hb
        change ν T w = _ at hw
        change ν (T + R) w = _ at hw'
        rw [← hc] at hle
        exact hw ▸ hw' ▸ hle
      have hSnear : S ∈ 𝓝[≠] z :=
        nhdsWithin_le_nhds (hSo.mem_nhds (hFS hz))
      obtain ⟨w, hw, hwS⟩ := (he.and hSnear).exists
      exact Nat.le_of_succ_le_succ (hw hwS)
    have hgen' (z : ℂ) (hz : z ∈ S) : ∀ᶠ w in 𝓝[≠] z, ν (T + R) w = m := by
      simpa only [le_antisymm hk_le hm_le] using (hk z hz).2.2
    obtain ⟨K, hKr, hKε, hK⟩ := ih (T + R) hF' hi' (half_pos hε) hreg' hgen'
    exact ⟨R + K, hRr.add hKr, (norm_add_le _ _).trans_lt (by change ‖R‖ < _ at hRε; linarith),
      by simpa only [add_assoc] using hK⟩

end TransitiveOperators
