module

public import TransitiveOperators.Analysis.Lavrentiev

/-!
# Polynomial approximation of inverse branches on stars (§12)

The analytic input of `exists_comp_near_id` (`Polynomial/Star.lean`): if a polynomial `f` with
`f(0) = 0` is injective on a star `K`, then `r(f(z))` approximates `z` uniformly on `K` for some
polynomial `r` with `r(0) = 0`.

The image `K' = f(K)` is compact, `f` restricted to `K` is a homeomorphism onto `K'` with inverse
`g`, and `K'` has measure zero (a differentiable image of a null set). For `ζ ∉ K'` the function
`z ↦ f(z) - ζ` has a continuous logarithm on the star-shaped set `K`, so `w ↦ w - ζ` has one on
`K'` (compose with `g`). Lavrentiev's theorem for null sets (`Lavrentiev.polyClosure_eq_top`)
gives polynomials `p` close to `g` on `K'`, and `r = p - p(0)` works because `g(0) = 0`.

The results are stated for any compact null set which is star-shaped with respect to `0`
(`exists_comp_near_id_of_starShaped`) and for the stars of `Polynomial/Star.lean`, written out
with an arbitrary ratio `ω` (`exists_comp_near_id_of_rays`).
-/

@[expose] public section

noncomputable section

open Complex Set Metric MeasureTheory Polynomial

namespace TransitiveOperators

/-- **Inverse branches on star-shaped null sets.** If `f(0) = 0` and `f` is injective on a compact
null set `K` which is star-shaped with respect to `0`, then for every `ε > 0` some polynomial `r`
with `r(0) = 0` satisfies `‖r(f(z)) - z‖ < ε` on `K`. -/
theorem exists_comp_near_id_of_starShaped {K : Set ℂ} (hK : IsCompact K) (h0 : 0 ∈ K)
    (hstar : ∀ z ∈ K, ∀ t : ℝ, 0 ≤ t → t ≤ 1 → (t : ℂ) * z ∈ K) (hvol : volume K = 0)
    {f : ℂ[X]} (hf0 : f.coeff 0 = 0) (hinj : Set.InjOn (fun z => f.eval z) K) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ r : ℂ[X], r.coeff 0 = 0 ∧ ∀ z ∈ K, ‖(r.comp f).eval z - z‖ < ε := by
  set K' := (fun z => f.eval z) '' K with hK'def
  have hK' : IsCompact K' := hK.image f.continuous
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have : CompactSpace K' := isCompact_iff_compactSpace.mp hK'
  -- `K'` is null
  have hvol' : volume K' = 0 :=
    addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
      ((f.differentiable.restrictScalars ℝ).differentiableOn) hvol
  -- the inverse `g` of `f` is continuous on `K'`
  let e : K ≃ K' := Equiv.Set.imageOfInjOn _ K hinj
  have hec : Continuous e := (f.continuous.comp continuous_subtypeVal).subtype_mk _
  let hm : K ≃ₜ K' := hec.homeoOfEquivCompactToT2
  set g := Function.invFunOn (fun z => f.eval z) K with hgdef
  have hgK : ∀ z ∈ K, g (f.eval z) = z := fun z hz => hinj.leftInvOn_invFunOn hz
  have hg : ∀ w : K', g w = hm.symm w := by
    intro w
    have h1 : ((hm.symm w : K) : ℂ) ∈ K := (hm.symm w).2
    have h2 : f.eval ((hm.symm w : K) : ℂ) = w := congrArg Subtype.val (hm.apply_symm_apply w)
    rw [← h2]
    exact hgK _ h1
  have hgc : ContinuousOn g K' := by
    rw [continuousOn_iff_continuous_domRestrict]
    have : K'.domRestrict g = fun w => ((hm.symm w : K) : ℂ) := funext hg
    rw [this]
    exact continuous_subtypeVal.comp hm.symm.continuous
  have hgmaps : MapsTo g K' K := fun w hw => by
    rw [hg ⟨w, hw⟩]
    exact (hm.symm ⟨w, hw⟩).2
  -- logarithms of `w - ζ` on `K'`, transported from `K` by `g`
  have hlog : ∀ ζ ∉ K', ∃ L : ℂ → ℂ, ContinuousOn L K' ∧ ∀ w ∈ K', exp (L w) = w - ζ := by
    intro ζ hζ
    obtain ⟨ψ, hψ, hψexp⟩ := Lavrentiev.exists_log_of_starShaped hK (c := 0)
      (fun z hz t ht0 ht1 => by simpa using hstar z hz t ht0 ht1)
      (φ := fun z => f.eval z - ζ) ((f.continuous.sub continuous_const).continuousOn)
      (fun z hz h => hζ ⟨z, hz, sub_eq_zero.1 h⟩)
    refine ⟨fun w => ψ (g w), hψ.comp hgc hgmaps, fun w hw => ?_⟩
    obtain ⟨z, hz, rfl⟩ := hw
    simp only [hgK z hz]
    exact hψexp z hz
  -- approximate `g` on `K'` by a polynomial `p`
  have htop := Lavrentiev.polyClosure_eq_top hvol' hlog
  let g₀ : C(K', ℂ) := ⟨fun w => g w, continuousOn_iff_continuous_domRestrict.1 hgc⟩
  have hg₀ : g₀ ∈ closure (polynomialFunctions K' : Set C(K', ℂ)) := by
    rw [← Subalgebra.topologicalClosure_coe]
    show g₀ ∈ Lavrentiev.polyClosure K'
    rw [htop]
    exact Algebra.mem_top
  obtain ⟨q, hq, hdist⟩ := Metric.mem_closure_iff.1 hg₀ (ε / 2) (half_pos hε)
  obtain ⟨p, -, rfl⟩ := Subalgebra.mem_map.1 hq
  have hp : ∀ w ∈ K', ‖p.eval w - g w‖ < ε / 2 := by
    intro w hw
    have := (ContinuousMap.dist_apply_le_dist ⟨w, hw⟩).trans_lt hdist
    have hgw : g₀ ⟨w, hw⟩ = g w := rfl
    rw [dist_comm, dist_eq_norm, hgw] at this
    simpa using this
  -- `r = p - p(0)` works since `g(0) = 0`
  have hf00 : f.eval 0 = 0 := by rw [← coeff_zero_eq_eval_zero, hf0]
  have hg0 : g 0 = 0 := by simpa [hf00] using hgK 0 h0
  refine ⟨p - C (p.eval 0), by simp [coeff_zero_eq_eval_zero], fun z hz => ?_⟩
  have h1 := hp (f.eval z) ⟨z, hz, rfl⟩
  have h2 := hp 0 ⟨0, h0, hf00⟩
  rw [hgK z hz] at h1
  rw [hg0, sub_zero] at h2
  rw [eval_comp, eval_sub, eval_C]
  calc ‖p.eval (f.eval z) - p.eval 0 - z‖ = ‖(p.eval (f.eval z) - z) - p.eval 0‖ := by
        congr 1
        ring
    _ ≤ ‖p.eval (f.eval z) - z‖ + ‖p.eval 0‖ := norm_sub_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add h1 h2
    _ = ε := add_halves ε

/-- **Inverse branches on stars**: `exists_comp_near_id` of `Polynomial/Star.lean`, with the
star `⋃_{k < q} ω^k e^{iθ} [0, h]` written out for an arbitrary `ω`. -/
theorem exists_comp_near_id_of_rays {q : ℕ} (hq : 0 < q) {θ h : ℝ} (hh : 0 < h) {ω : ℂ}
    {f : ℂ[X]} (hf0 : f.coeff 0 = 0)
    (hinj : Set.InjOn (fun z => f.eval z)
      {z | ∃ k < q, ∃ s ∈ Set.Icc (0 : ℝ) h, z = (s : ℂ) * Complex.exp (θ * Complex.I) * ω ^ k})
    {ε : ℝ} (hε : 0 < ε) :
    ∃ r : ℂ[X], r.coeff 0 = 0 ∧ ∀ z ∈ {z | ∃ k < q, ∃ s ∈ Set.Icc (0 : ℝ) h,
      z = (s : ℂ) * Complex.exp (θ * Complex.I) * ω ^ k}, ‖(r.comp f).eval z - z‖ < ε := by
  set S := {z | ∃ k < q, ∃ s ∈ Set.Icc (0 : ℝ) h,
    z = (s : ℂ) * Complex.exp (θ * Complex.I) * ω ^ k} with hSdef
  have hSU : S = ⋃ k ∈ {k | k < q},
      (fun s : ℝ => (s : ℂ) * Complex.exp (θ * Complex.I) * ω ^ k) '' Icc 0 h := by
    ext z
    simp only [hSdef, mem_ofPred_eq, mem_iUnion, mem_image, exists_prop]
    constructor
    · rintro ⟨k, hk, s, hs, rfl⟩
      exact ⟨k, hk, s, hs, rfl⟩
    · rintro ⟨k, hk, s, hs, rfl⟩
      exact ⟨k, hk, s, hs, rfl⟩
  have hSc : IsCompact S := by
    rw [hSU]
    exact (Set.finite_lt_nat q).isCompact_biUnion fun k _ =>
      isCompact_Icc.image (by fun_prop)
  have h0 : (0 : ℂ) ∈ S := ⟨0, hq, 0, ⟨le_rfl, hh.le⟩, by simp⟩
  have hstar : ∀ z ∈ S, ∀ t : ℝ, 0 ≤ t → t ≤ 1 → (t : ℂ) * z ∈ S := by
    rintro z ⟨k, hk, s, hs, rfl⟩ t ht0 ht1
    exact ⟨k, hk, t * s, ⟨mul_nonneg ht0 hs.1, (mul_le_of_le_one_left hs.1 ht1).trans hs.2⟩,
      by push_cast; ring⟩
  -- `S` lies in finitely many real lines
  have hnull : volume S = 0 := by
    have hsub : S ⊆ ⋃ k ∈ {k | k < q},
        (Submodule.span ℝ {Complex.exp (θ * Complex.I) * ω ^ k} : Set ℂ) := by
      rintro z ⟨k, hk, s, hs, rfl⟩
      refine mem_biUnion hk ?_
      rw [SetLike.mem_coe, Submodule.mem_span_singleton]
      exact ⟨s, by rw [Complex.real_smul, mul_assoc]⟩
    refine measure_mono_null hsub ((measure_biUnion_null_iff (Set.finite_lt_nat q).countable).2
      fun k _ => Measure.addHaar_submodule volume _ fun htop => ?_)
    have h1 := finrank_span_le_card (R := ℝ)
      ({Complex.exp (θ * Complex.I) * ω ^ k} : Set ℂ)
    rw [htop, finrank_top, Complex.finrank_real_complex] at h1
    simp at h1
  exact exists_comp_near_id_of_starShaped hSc h0 hstar hnull hf0 hinj hε

end TransitiveOperators
