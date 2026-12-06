module

public import Mathlib.Analysis.Meromorphic.NormalForm
public import Mathlib.Analysis.Complex.Basic

/-!
# Removing meromorphic zeros and poles near a compact set

A meromorphic vector-valued function can be multiplied by an explicit rational
scalar function and analytically continued at finitely many points, to give a
nowhere-zero analytic function near a compact subset of its domain.
-/

@[expose] public section

noncomputable section

open Filter Set
open scoped Topology BigOperators

namespace TransitiveOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

private theorem meromorphicAt_order_factor (s : ℂ) (m : ℤ) (z : ℂ) :
    MeromorphicAt (fun w : ℂ ↦ (w - s) ^ m) z :=
  ((MeromorphicAt.id z).sub (.const s z)).zpow m

private theorem meromorphicOrderAt_order_factor (s : ℂ) (m : ℤ) (z : ℂ) :
    meromorphicOrderAt (fun w : ℂ ↦ (w - s) ^ m) z = if z = s then (m : WithTop ℤ) else 0 := by
  split_ifs with hz
  · subst hz
    exact meromorphicOrderAt_zpow_id_sub_const
  · have h : AnalyticAt ℂ (fun w : ℂ ↦ (w - s) ^ m) z :=
      (analyticAt_id.sub analyticAt_const).zpow (sub_ne_zero.mpr hz)
    rw [h.meromorphicOrderAt_eq, ENat.map_natCast_eq_zero, h.analyticOrderAt_eq_zero]
    exact zpow_ne_zero _ (sub_ne_zero.mpr hz)

/-- Finite rational rescaling followed by removable continuation produces a
nonvanishing analytic representative near a compact set. -/
theorem exists_nonvanishing_analyticOnNhd_of_meromorphicOn
    {f : ℂ → E} {G K : Set ℂ} (hK : IsCompact K) (hKG : K ⊆ G)
    (hf : MeromorphicOn f G) (hfinite : ∀ z ∈ G, meromorphicOrderAt f z ≠ ⊤) :
    ∃ c : ℂ → ℂ, (∀ᶠ z in codiscreteWithin G, c z ≠ 0) ∧
      ∃ g : ℂ → E, AnalyticOnNhd ℂ g K ∧ (∀ z ∈ K, g z ≠ 0) ∧
        g =ᶠ[codiscreteWithin G] fun z ↦ c z • f z := by
  classical
  have hgood₁ := hf.codiscreteWithin_setOfPred_meromorphicOrderAt_eq_zero_or_top
  have hgood : {z | meromorphicOrderAt f z = 0} ∈ codiscreteWithin G := by
    filter_upwards [hgood₁, self_mem_codiscreteWithin G] with z hz hzG
    exact hz.2.resolve_right (hfinite z hzG)
  have hF := hK.finite_sdiff_of_mem_codiscreteWithin
    ((codiscreteWithin_mono hKG) hgood)
  let F := hF.toFinset
  let m (s : ℂ) : ℤ := -(meromorphicOrderAt f s).untopD 0
  let c (z : ℂ) : ℂ := ∏ s ∈ F, (z - s) ^ m s
  have hcM : MeromorphicOn c G := by
    intro z _
    exact MeromorphicAt.fun_prod (fun s _ ↦ meromorphicAt_order_factor s (m s) z)
  have hc : ∀ᶠ z in codiscreteWithin G, c z ≠ 0 := by
    have h := compl_finite_mem_codiscreteWithin (s := G) F.finite_toSet
    filter_upwards [h] with z hz
    apply Finset.prod_ne_zero_iff.mpr
    intro s hs
    apply zpow_ne_zero _
    intro he
    apply hz
    rw [sub_eq_zero.mp he]
    exact hs
  have hoc (z : ℂ) :
      meromorphicOrderAt c z = ∑ s ∈ F, if z = s then (m s : WithTop ℤ) else 0 := by
    rw [meromorphicOrderAt_fun_prod
      (fun s _ ↦ meromorphicAt_order_factor s (m s) z)]
    exact Finset.sum_congr rfl (fun s _ ↦ meromorphicOrderAt_order_factor s (m s) z)
  let f' (z : ℂ) := c z • f z
  have hf' : MeromorphicOn f' G := hcM.smul hf
  let g := toMeromorphicNFOn f' G
  have hgNF : MeromorphicNFOn g G := meromorphicNFOn_toMeromorphicNFOn _ _
  have hgz (z : ℂ) (hz : z ∈ K) : meromorphicOrderAt g z = 0 := by
    have hzG := hKG hz
    have horder : meromorphicOrderAt f z = ((meromorphicOrderAt f z).untopD 0 : ℤ) := by
      lift meromorphicOrderAt f z to ℤ using hfinite z hzG with d hd
      simp
    rw [meromorphicOrderAt_toMeromorphicNFOn hf' hzG]
    change meromorphicOrderAt (c • f) z = 0
    rw [meromorphicOrderAt_smul (hcM z hzG) (hf z hzG), hoc, Finset.sum_ite_eq]
    by_cases hzF : z ∈ F
    · rw [ite_eq_left hzF]
      have hneg : m z + (meromorphicOrderAt f z).untopD 0 = 0 := neg_add_cancel _
      rw [horder, ← WithTop.coe_add, hneg, WithTop.coe_zero]
    · have hz0 : meromorphicOrderAt f z = 0 := by
        by_contra hn
        apply hzF
        change z ∈ hF.toFinset
        simpa only [Set.Finite.mem_toFinset, Set.mem_sdiff, mem_ofPred_eq] using And.intro hz hn
      simp [hzF, hz0]
  refine ⟨c, hc, g, fun z hz ↦ ?_, fun z hz ↦ ?_, (toMeromorphicNFOn_eqOn_codiscrete hf').symm⟩
  · exact (hgNF (hKG hz)).meromorphicOrderAt_nonneg_iff_analyticAt.mp (le_of_eq (hgz z hz).symm)
  · exact (hgNF (hKG hz)).meromorphicOrderAt_eq_zero_iff.mp (hgz z hz)

/-- A meromorphic kernel vector that is nonzero outside a discrete set has an
analytic, nowhere-zero representative on any compact subset. -/
theorem exists_nonvanishing_analyticOnNhd_kernel_of_meromorphicOn_pairings
    {f : ℂ → E} {A : ℂ → E →L[ℂ] E} {G K : Set ℂ} (hG : IsOpen G)
    (hK : IsCompact K) (hKG : K ⊆ G) (hA : ∀ z ∈ G, ContinuousAt A z)
    (hf : MeromorphicOn f G) (hne : ∀ᶠ z in codiscreteWithin G, f z ≠ 0)
    (hker : ∀ᶠ z in codiscreteWithin G, A z (f z) = 0) :
    ∃ g : ℂ → E, AnalyticOnNhd ℂ g K ∧ (∀ z ∈ K, g z ≠ 0) ∧
      (∀ z ∈ K, A z (g z) = 0) ∧ ∀ L : E →L[ℂ] ℂ,
        (∀ᶠ z in codiscreteWithin G, L (f z) ≠ 0) →
        ∀ z ∈ K, analyticOrderAt (fun w ↦ L (g w)) z ≠ ⊤ := by
  have hpunct {p : ℂ → Prop} (hp : ∀ᶠ z in codiscreteWithin G, p z)
      {z : ℂ} (hz : z ∈ G) : ∀ᶠ w in 𝓝[≠] z, p w := by
    have hp' := eventually_codiscreteWithin_iff_forall_eventually_nhdsNE.mp hp z hz
    have hmem : ∀ᶠ w in 𝓝 z, w ∈ G := hG.mem_nhds hz
    filter_upwards [hp', hmem.filter_mono nhdsWithin_le_nhds]
      with w hw hwG using hw hwG
  have hfinite (z : ℂ) (hz : z ∈ G) : meromorphicOrderAt f z ≠ ⊤ := by
    intro ht
    have hn := meromorphicOrderAt_eq_top_iff.mp ht
    have hfalse : ∀ᶠ w in 𝓝[≠] z, False := by
      filter_upwards [hpunct hne hz, hn] with w hw h0 using hw h0
    exact hfalse.exists.choose_spec
  obtain ⟨c, hcne, g, hg, hgne, hform⟩ :=
    exists_nonvanishing_analyticOnNhd_of_meromorphicOn hK hKG hf hfinite
  refine ⟨g, hg, hgne, ?_, ?_⟩
  · intro z hz
    have hzG := hKG hz
    have hc : ContinuousAt (fun w ↦ A w (g w)) z := (hA z hzG).clm_apply (hg z hz).continuousAt
    have heq : (fun w ↦ A w (g w)) =ᶠ[𝓝[≠] z] 0 := by
      filter_upwards [hpunct hform hzG, hpunct hker hzG] with w hw hzero
      change A w (g w) = 0
      rw [hw, map_smul, hzero, smul_zero]
    exact (hc.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE continuousAt_const).mp heq |>.eq_of_nhds
  · intro L hneL z hz htop
    have hzG := hKG hz
    have hzero : ∀ᶠ w in 𝓝[≠] z, L (g w) = 0 :=
      (analyticOrderAt_eq_top.mp htop).filter_mono nhdsWithin_le_nhds
    have hfalse : ∀ᶠ w in 𝓝[≠] z, False := by
      filter_upwards [hzero, hpunct hneL hzG, hpunct hform hzG, hpunct hcne hzG]
        with w hw hn hwform hnz
      change L (g w) = 0 at hw
      rw [hwform, map_smul, smul_eq_mul, mul_eq_zero] at hw
      exact hw.elim hnz hn
    exact hfalse.exists.choose_spec

/-- Analytically extend a nonzero meromorphic kernel vector up to a scalar. -/
theorem exists_nonvanishing_analyticOnNhd_kernel_of_meromorphicOn
    {f : ℂ → E} {A : ℂ → E →L[ℂ] E} {G K : Set ℂ} (hG : IsOpen G)
    (hK : IsCompact K) (hKG : K ⊆ G) (hA : ∀ z ∈ G, ContinuousAt A z)
    (hf : MeromorphicOn f G) (hne : ∀ᶠ z in codiscreteWithin G, f z ≠ 0)
    (hker : ∀ᶠ z in codiscreteWithin G, A z (f z) = 0) :
    ∃ g : ℂ → E, AnalyticOnNhd ℂ g K ∧ (∀ z ∈ K, g z ≠ 0) ∧
      ∀ z ∈ K, A z (g z) = 0 := by
  obtain ⟨g, hg, hgne, hgker, -⟩ :=
    exists_nonvanishing_analyticOnNhd_kernel_of_meromorphicOn_pairings hG hK hKG hA hf hne hker
  exact ⟨g, hg, hgne, hgker⟩

end TransitiveOperators
