module

public import TransitiveOperators.Riesz.Grid

/-!
# Integrals over the boundary of a union of grid squares

`bdry Q f` is linear in `f` among functions continuous on the boundary edges of `Q`, commutes
with continuous linear maps, and only depends on the values of `f` on the boundary edges.

We also prove the two facts about parametric integrals that the Riesz projection needs:
the Cauchy-type integral `z ↦ bdry Q (fun μ ↦ (μ - z)⁻¹ • φ μ)` is complex differentiable off
the boundary, and `b ↦ bdry Q (resolvent b)` is continuous at `a` when the boundary misses the
spectrum of `a`.
-/

@[expose] public section

noncomputable section

open Complex Set MeasureTheory intervalIntegral Metric Filter Topology
open scoped Interval

namespace TransitiveOperators.Riesz

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F]
  [NormedSpace ℂ F]

/-! ### Parametric integrals along a path -/

/-- A Cauchy-type integral `z ↦ ∫ (γ t - z)⁻¹ • h t` is complex differentiable at points off the
path. -/
theorem differentiableAt_integral_inv_sub_smul [CompleteSpace E] {γ : ℝ → ℂ} (hγ : Continuous γ)
    {h : ℝ → E} {α β : ℝ} (hh : ContinuousOn h [[α, β]]) {c : ℂ}
    (hc : ∀ t ∈ [[α, β]], γ t ≠ c) :
    DifferentiableAt ℂ (fun z => ∫ t in α..β, (γ t - z)⁻¹ • h t) c := by
  obtain ⟨r, hr, hrγ⟩ : ∃ r > 0, ∀ t ∈ [[α, β]], r ≤ ‖γ t - c‖ := by
    obtain ⟨t₀, ht₀, hmin⟩ := isCompact_uIcc.exists_isMinOn nonempty_uIcc
      (hγ.sub continuous_const).norm.continuousOn
    exact ⟨‖γ t₀ - c‖, norm_pos_iff.2 (sub_ne_zero.2 (hc t₀ ht₀)), fun t ht => hmin ht⟩
  obtain ⟨M, hM⟩ := isCompact_uIcc.exists_bound_of_continuousOn hh
  have hdist : ∀ z ∈ ball c (r / 2), ∀ t ∈ [[α, β]], r / 2 ≤ ‖γ t - z‖ := by
    intro z hz t ht
    have h1 := hrγ t ht
    have h2 : ‖z - c‖ < r / 2 := by rwa [mem_ball, dist_eq_norm] at hz
    have h3 := norm_sub_norm_le (γ t - c) (z - c)
    rw [sub_sub_sub_cancel_right] at h3
    linarith
  have hne : ∀ z ∈ ball c (r / 2), ∀ t ∈ [[α, β]], γ t - z ≠ 0 := fun z hz t ht h0 => by
    have := hdist z hz t ht
    rw [h0, norm_zero] at this
    linarith
  have hcont : ∀ z ∈ ball c (r / 2), ContinuousOn (fun t => (γ t - z)⁻¹ • h t) [[α, β]] :=
    fun z hz => ((hγ.continuousOn.sub continuousOn_const).inv₀ (hne z hz)).smul hh
  have hcont' : ∀ z ∈ ball c (r / 2),
      ContinuousOn (fun t => ((γ t - z) ^ 2)⁻¹ • h t) [[α, β]] :=
    fun z hz => (((hγ.continuousOn.sub continuousOn_const).pow 2).inv₀
      fun t ht => pow_ne_zero 2 (hne z hz t ht)).smul hh
  have hc_mem : c ∈ ball c (r / 2) := mem_ball_self (half_pos hr)
  have key := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (𝕜 := ℂ)
    (μ := volume) (F := fun z t => (γ t - z)⁻¹ • h t)
    (F' := fun z t => ((γ t - z) ^ 2)⁻¹ • h t) (x₀ := c) (a := α) (b := β)
    (bound := fun _ => ((r / 2) ^ 2)⁻¹ * M) (ball_mem_nhds c (half_pos hr))
    (Filter.eventually_of_mem (ball_mem_nhds c (half_pos hr)) fun z hz =>
      ((hcont z hz).mono uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc)
    ((hcont c hc_mem).intervalIntegrable)
    (((hcont' c hc_mem).mono uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc)
    (Filter.Eventually.of_forall fun t ht z hz => by
      have ht' := uIoc_subset_uIcc ht
      rw [norm_smul, norm_inv, norm_pow]
      have h1 : (r / 2) ^ 2 ≤ ‖γ t - z‖ ^ 2 :=
        pow_le_pow_left₀ (half_pos hr).le (hdist z hz t ht') 2
      have h2 : (‖γ t - z‖ ^ 2)⁻¹ ≤ ((r / 2) ^ 2)⁻¹ :=
        inv_anti₀ (pow_pos (half_pos hr) 2) h1
      exact mul_le_mul h2 (hM t ht') (norm_nonneg _) (inv_nonneg.2 (sq_nonneg _)))
    intervalIntegrable_const
    (Filter.Eventually.of_forall fun t ht z hz => by
      have ht' := uIoc_subset_uIcc ht
      have hd : HasDerivAt (fun y => γ t - y) (-1) z := by
        simpa using (hasDerivAt_id z).const_sub (γ t)
      have := (hd.fun_inv (hne z hz t ht')).smul_const (h t)
      rwa [neg_neg, one_div] at this)
  exact key.2.differentiableAt

section resolvent

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]

theorem continuousAt_resolvent {a : A} {z : ℂ} (hz : z ∉ spectrum ℂ a) :
    ContinuousAt (resolvent a) z :=
  (spectrum.hasDerivAt_resolvent_const_left (spectrum.notMem_iff.1 hz)).continuousAt

theorem continuousOn_resolvent {a : A} {s : Set ℂ} (hs : ∀ z ∈ s, z ∉ spectrum ℂ a) :
    ContinuousOn (resolvent a) s :=
  fun z hz => (continuousAt_resolvent (hs z hz)).continuousWithinAt

theorem differentiableAt_resolvent {a : A} {z : ℂ} (hz : z ∉ spectrum ℂ a) :
    DifferentiableAt ℂ (resolvent a) z :=
  (spectrum.hasDerivAt_resolvent_const_left (spectrum.notMem_iff.1 hz)).differentiableAt

/-- The resolvent is jointly continuous in the element and the spectral parameter. -/
theorem continuousAt_resolvent_prod {a : A} {z : ℂ} (hz : z ∉ spectrum ℂ a) :
    ContinuousAt (fun p : A × ℂ => resolvent p.1 p.2) (a, z) := by
  have hu := spectrum.notMem_iff.1 hz
  have h1 := NormedRing.inverse_continuousAt hu.unit
  rw [hu.unit_spec] at h1
  have h2 : ContinuousAt (fun p : A × ℂ => algebraMap ℂ A p.2 - p.1) (a, z) :=
    (((continuous_algebraMap ℂ A).comp continuous_snd).sub continuous_fst).continuousAt
  exact ContinuousAt.comp (g := Ring.inverse) h1 h2

/-- The resolvent set is jointly open in the element and the spectral parameter. -/
theorem eventually_notMem_spectrum {a : A} {z : ℂ} (hz : z ∉ spectrum ℂ a) :
    ∀ᶠ p : A × ℂ in 𝓝 (a, z), p.2 ∉ spectrum ℂ p.1 := by
  have h2 : ContinuousAt (fun p : A × ℂ => algebraMap ℂ A p.2 - p.1) (a, z) :=
    (((continuous_algebraMap ℂ A).comp continuous_snd).sub continuous_fst).continuousAt
  filter_upwards [h2.eventually_mem (Units.isOpen.mem_nhds (spectrum.notMem_iff.1 hz))] with p hp
  exact spectrum.notMem_iff.2 hp

/-- Integrals of resolvents along a path in the resolvent set of `a` depend continuously on the
element at `a`. -/
theorem continuousAt_integral_resolvent {γ : ℝ → ℂ} (hγ : Continuous γ) {α β : ℝ} {a : A}
    (ha : ∀ t ∈ [[α, β]], γ t ∉ spectrum ℂ a) :
    ContinuousAt (fun b : A => ∫ t in α..β, resolvent b (γ t)) a := by
  have hcon : ∀ b : A, (∀ t ∈ [[α, β]], γ t ∉ spectrum ℂ b) →
      ContinuousOn (fun t => resolvent b (γ t)) [[α, β]] := fun b hb t ht =>
    ((continuousAt_resolvent (hb t ht)).comp hγ.continuousAt).continuousWithinAt
  obtain ⟨M, hM⟩ := isCompact_uIcc.exists_bound_of_continuousOn (hcon a ha)
  have hγ' : ∀ t, ContinuousAt (fun p : A × ℝ => (p.1, γ p.2)) (a, t) := fun t =>
    (continuous_fst.prodMk (hγ.comp continuous_snd)).continuousAt
  have hev : ∀ᶠ b in 𝓝 a, ∀ t ∈ [[α, β]], γ t ∉ spectrum ℂ b ∧ ‖resolvent b (γ t)‖ < M + 1 := by
    refine isCompact_uIcc.eventually_forall_of_forall_eventually fun t ht => ?_
    have hc := ContinuousAt.comp (f := fun p : A × ℝ => (p.1, γ p.2))
      (continuousAt_resolvent_prod (ha t ht)) (hγ' t)
    have hlt : ‖resolvent a (γ t)‖ < M + 1 := by
      have := hM t ht
      linarith
    filter_upwards [Filter.Tendsto.eventually (hγ' t) (eventually_notMem_spectrum (ha t ht)),
      hc.norm.eventually_lt continuousAt_const hlt] with p hp1 hp2
    exact ⟨hp1, hp2⟩
  apply intervalIntegral.continuousAt_of_dominated_interval (bound := fun _ => M + 1)
  · filter_upwards [hev] with b hb
    exact ((hcon b fun t ht => (hb t ht).1).mono uIoc_subset_uIcc).aestronglyMeasurable
      measurableSet_uIoc
  · filter_upwards [hev] with b hb
    exact Filter.Eventually.of_forall fun t ht => (hb t (uIoc_subset_uIcc ht)).2.le
  · exact intervalIntegrable_const
  · refine Filter.Eventually.of_forall fun t ht => ?_
    exact ContinuousAt.comp (f := fun b : A => (b, γ t))
      (continuousAt_resolvent_prod (ha t (uIoc_subset_uIcc ht)))
      (continuous_id.prodMk continuous_const).continuousAt

end resolvent

/-! ### Linearity of boundary integrals -/

namespace Grid

variable (g : Grid)

theorem mapsTo_hEdge (q : ℤ × ℤ) :
    MapsTo (fun t : ℝ => (t : ℂ) + g.y q.2 * I) [[g.x q.1, g.x (q.1 + 1)]] (g.hEdge q) :=
  fun t ht => mem_reProdIm.2 ⟨by simpa using ht, by simp⟩

theorem mapsTo_vEdge (q : ℤ × ℤ) :
    MapsTo (fun t : ℝ => (g.x q.1 : ℂ) + t * I) [[g.y q.2, g.y (q.2 + 1)]] (g.vEdge q) :=
  fun t ht => mem_reProdIm.2 ⟨by simp, by simpa using ht⟩

omit [NormedSpace ℂ E] in
theorem continuousOn_hEdge {f : ℂ → E} {q : ℤ × ℤ} (hf : ContinuousOn f (g.hEdge q)) :
    ContinuousOn (fun t : ℝ => f (t + g.y q.2 * I)) [[g.x q.1, g.x (q.1 + 1)]] :=
  hf.comp (Continuous.continuousOn (by fun_prop)) (g.mapsTo_hEdge q)

omit [NormedSpace ℂ E] in
theorem continuousOn_vEdge {f : ℂ → E} {q : ℤ × ℤ} (hf : ContinuousOn f (g.vEdge q)) :
    ContinuousOn (fun t : ℝ => f (g.x q.1 + t * I)) [[g.y q.2, g.y (q.2 + 1)]] :=
  hf.comp (Continuous.continuousOn (by fun_prop)) (g.mapsTo_vEdge q)

variable {g}

theorem bdry_add {Q : Finset (ℤ × ℤ)} {f₁ f₂ : ℂ → E} (h₁ : ContinuousOn f₁ (g.bdrySet Q))
    (h₂ : ContinuousOn f₂ (g.bdrySet Q)) :
    g.bdry Q (fun z => f₁ z + f₂ z) = g.bdry Q f₁ + g.bdry Q f₂ := by
  rw [bdry, bdry, bdry, ← edgeSum_add]
  refine edgeSum_congr (fun q hq => ?_) (fun q hq => ?_)
  · have hs := g.hEdge_subset_bdrySet_of_isHBdry hq
    exact integral_add (g.continuousOn_hEdge (h₁.mono hs)).intervalIntegrable
      (g.continuousOn_hEdge (h₂.mono hs)).intervalIntegrable
  · have hs := g.vEdge_subset_bdrySet_of_isVBdry hq
    exact integral_add (g.continuousOn_vEdge (h₁.mono hs)).intervalIntegrable
      (g.continuousOn_vEdge (h₂.mono hs)).intervalIntegrable

theorem bdry_sub {Q : Finset (ℤ × ℤ)} {f₁ f₂ : ℂ → E} (h₁ : ContinuousOn f₁ (g.bdrySet Q))
    (h₂ : ContinuousOn f₂ (g.bdrySet Q)) :
    g.bdry Q (fun z => f₁ z - f₂ z) = g.bdry Q f₁ - g.bdry Q f₂ := by
  rw [bdry, bdry, bdry, ← edgeSum_sub]
  refine edgeSum_congr (fun q hq => ?_) (fun q hq => ?_)
  · have hs := g.hEdge_subset_bdrySet_of_isHBdry hq
    exact integral_sub (g.continuousOn_hEdge (h₁.mono hs)).intervalIntegrable
      (g.continuousOn_hEdge (h₂.mono hs)).intervalIntegrable
  · have hs := g.vEdge_subset_bdrySet_of_isVBdry hq
    exact integral_sub (g.continuousOn_vEdge (h₁.mono hs)).intervalIntegrable
      (g.continuousOn_vEdge (h₂.mono hs)).intervalIntegrable

theorem bdry_clm [CompleteSpace E] [CompleteSpace F] (L : E →L[ℂ] F) {Q : Finset (ℤ × ℤ)} {f : ℂ → E}
    (hf : ContinuousOn f (g.bdrySet Q)) : g.bdry Q (fun z => L (f z)) = L (g.bdry Q f) := by
  have hmap := edgeSum_map (L : E →ₗ[ℂ] F) Q (g.hInt f) (g.vInt f)
  simp only [ContinuousLinearMap.coe_coe] at hmap
  rw [bdry, bdry, ← hmap]
  refine edgeSum_congr (fun q hq => ?_) (fun q hq => ?_)
  · exact L.intervalIntegral_comp_comm
      (g.continuousOn_hEdge (hf.mono (g.hEdge_subset_bdrySet_of_isHBdry hq))).intervalIntegrable
  · exact L.intervalIntegral_comp_comm
      (g.continuousOn_vEdge (hf.mono (g.vEdge_subset_bdrySet_of_isVBdry hq))).intervalIntegrable

theorem bdry_congr {Q : Finset (ℤ × ℤ)} {f₁ f₂ : ℂ → E} (h : EqOn f₁ f₂ (g.bdrySet Q)) :
    g.bdry Q f₁ = g.bdry Q f₂ := by
  refine edgeSum_congr (fun q hq => ?_) (fun q hq => ?_)
  · exact integral_congr fun t ht =>
      h (g.hEdge_subset_bdrySet_of_isHBdry hq (g.mapsTo_hEdge q ht))
  · exact integral_congr fun t ht =>
      h (g.vEdge_subset_bdrySet_of_isVBdry hq (g.mapsTo_vEdge q ht))

theorem bdry_smul_const [CompleteSpace E] (Q : Finset (ℤ × ℤ)) (f : ℂ → ℂ) (v : E) :
    g.bdry Q (fun z => f z • v) = g.bdry Q f • v := by
  rw [bdry, bdry, ← edgeSum_smul_const]
  exact edgeSum_congr (fun q _ => integral_smul_const _ _) (fun q _ => integral_smul_const _ _)

theorem bdry_const_smul (Q : Finset (ℤ × ℤ)) (c : ℂ) (f : ℂ → E) :
    g.bdry Q (fun z => c • f z) = c • g.bdry Q f := by
  have hmap := edgeSum_map (c • LinearMap.id : E →ₗ[ℂ] E) Q (g.hInt f) (g.vInt f)
  simp only [LinearMap.smul_apply, LinearMap.id_coe, id_eq] at hmap
  rw [bdry, bdry, ← hmap]
  exact edgeSum_congr (fun q _ => integral_smul _ _) (fun q _ => integral_smul _ _)

section mul

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]

theorem bdry_mul_left (b : A) {Q : Finset (ℤ × ℤ)} {f : ℂ → A}
    (hf : ContinuousOn f (g.bdrySet Q)) : g.bdry Q (fun z => b * f z) = b * g.bdry Q f := by
  simpa using g.bdry_clm (ContinuousLinearMap.mul ℂ A b) hf

theorem bdry_mul_right (b : A) {Q : Finset (ℤ × ℤ)} {f : ℂ → A}
    (hf : ContinuousOn f (g.bdrySet Q)) : g.bdry Q (fun z => f z * b) = g.bdry Q f * b := by
  simpa using g.bdry_clm ((ContinuousLinearMap.mul ℂ A).flip b) hf

/-- An element commuting with the values of `f` on the boundary commutes with its integral. -/
theorem commute_bdry {b : A} {Q : Finset (ℤ × ℤ)} {f : ℂ → A}
    (hf : ContinuousOn f (g.bdrySet Q)) (hc : ∀ z ∈ g.bdrySet Q, Commute b (f z)) :
    Commute b (g.bdry Q f) := by
  change b * g.bdry Q f = g.bdry Q f * b
  rw [← g.bdry_mul_left b hf, ← g.bdry_mul_right b hf]
  exact g.bdry_congr fun z hz => (hc z hz).eq

end mul

/-- The Cauchy integral over the boundary of `Q` is complex differentiable off the boundary. -/
theorem differentiableAt_bdry_inv_sub_smul [CompleteSpace E] {Q : Finset (ℤ × ℤ)} {φ : ℂ → E}
    (hφ : ContinuousOn φ (g.bdrySet Q)) {c : ℂ} (hc : c ∉ g.bdrySet Q) :
    DifferentiableAt ℂ (fun z => g.bdry Q (fun μ => (μ - z)⁻¹ • φ μ)) c := by
  refine differentiableAt_edgeSum (fun q hq => ?_) (fun q hq => ?_)
  · have hs := g.hEdge_subset_bdrySet_of_isHBdry hq
    exact differentiableAt_integral_inv_sub_smul (γ := fun t : ℝ => (t : ℂ) + g.y q.2 * I)
      (by fun_prop) (g.continuousOn_hEdge (hφ.mono hs))
      fun t ht h0 => hc (h0 ▸ hs (g.mapsTo_hEdge q ht))
  · have hs := g.vEdge_subset_bdrySet_of_isVBdry hq
    exact differentiableAt_integral_inv_sub_smul (γ := fun t : ℝ => (g.x q.1 : ℂ) + t * I)
      (by fun_prop) (g.continuousOn_vEdge (hφ.mono hs))
      fun t ht h0 => hc (h0 ▸ hs (g.mapsTo_vEdge q ht))

/-- The integral of the resolvent over the boundary of `Q` depends continuously on the element,
as long as the boundary misses the spectrum. -/
theorem continuousAt_bdry_resolvent {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]
    [CompleteSpace A] {Q : Finset (ℤ × ℤ)} {a : A} (ha : ∀ z ∈ g.bdrySet Q, z ∉ spectrum ℂ a) :
    ContinuousAt (fun b : A => g.bdry Q (resolvent b)) a := by
  refine continuousAt_edgeSum (fun q hq => ?_) (fun q hq => ?_)
  · have hs := g.hEdge_subset_bdrySet_of_isHBdry hq
    exact continuousAt_integral_resolvent (γ := fun t : ℝ => (t : ℂ) + g.y q.2 * I)
      (by fun_prop) fun t ht => ha _ (hs (g.mapsTo_hEdge q ht))
  · have hs := g.vEdge_subset_bdrySet_of_isVBdry hq
    exact continuousAt_integral_resolvent (γ := fun t : ℝ => (g.x q.1 : ℂ) + t * I)
      (by fun_prop) fun t ht => ha _ (hs (g.mapsTo_vEdge q ht))

end Grid

end TransitiveOperators.Riesz
