module

public import TransitiveOperators.Approx.FredholmCancel
public import TransitiveOperators.Approx.FredholmInterpolation
public import TransitiveOperators.Approx.SpectralRunge
public import Mathlib.LinearAlgebra.Eigenspace.Minpoly
public import Mathlib.Analysis.Normed.Module.HahnBanach

/-!
# A single functional on a compact analytic family of eigenvectors

The second functional can be chosen to avoid the finitely many zeros of the first.
Taylor interpolation and polynomial approximation then combine both into one
fixed functional on the Hilbert space.
-/

@[expose] public section

noncomputable section

open Filter Set
open scoped Topology BigOperators

namespace TransitiveOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

private theorem exists_functional_ne_zero_on_finset {ι : Type*} (F : Finset ι) (x : ι → E)
    (hx : ∀ i ∈ F, x i ≠ 0) : ∃ L : E →L[ℂ] ℂ, ∀ i ∈ F, L (x i) ≠ 0 := by
  classical
  induction F using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert a F ha ih =>
    obtain ⟨L, hL⟩ := ih fun i hi ↦ hx i (Finset.mem_insert_of_mem hi)
    obtain ⟨J, -, hJ⟩ := exists_dual_vector ℂ (x a) (norm_ne_zero_iff.mpr
      (hx a (Finset.mem_insert_self _ _)))
    have hJa : J (x a) ≠ 0 := by simpa [hJ] using hx a (Finset.mem_insert_self _ _)
    obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset
      ((insert a F).image (fun i ↦ -(L (x i)) / J (x i)))
    refine ⟨L + t • J, fun i hi ↦ ?_⟩
    change L (x i) + t * J (x i) ≠ 0
    by_cases hJi : J (x i) = 0
    · have hi' : i ∈ F := (Finset.mem_insert.mp hi).resolve_left fun hi ↦ hJa (hi ▸ hJi)
      simpa [hJi] using hL i hi'
    · intro hd
      apply ht
      refine Finset.mem_image.mpr ⟨i, hi, ?_⟩
      exact ((eq_div_iff hJi).mpr (by linear_combination hd)).symm

private theorem finite_zero_set_of_analyticOnNhd {f : ℂ → ℂ} {K : Set ℂ}
    (hK : IsCompact K) (hf : AnalyticOnNhd ℂ f K) (hfin : ∀ z ∈ K, analyticOrderAt f z ≠ ⊤) :
    (K \ {z | f z ≠ 0}).Finite := by
  apply hK.finite_sdiff_of_mem_codiscreteWithin
  rw [← Filter.eventually_iff, eventually_codiscreteWithin_iff_forall_eventually_nhdsNE]
  intro z hz
  have hp := (hf z hz).eventually_eq_zero_or_eventually_ne_zero.resolve_left
    (fun hh ↦ hfin z hz (analyticOrderAt_eq_top.mpr hh))
  exact hp.mono fun _ hn _ ↦ hn

/-- Two analytic scalar functions with no common zero admit an analytic Bézout
identity on a compact set when the first has isolated zeros there. The coefficient
of the second function can be taken to be a polynomial. -/
theorem exists_analytic_polynomial_bezout_on_compact {f g : ℂ → ℂ} {K : Set ℂ}
    (hK : IsCompact K) (hf : AnalyticOnNhd ℂ f K) (hg : AnalyticOnNhd ℂ g K)
    (hfin : ∀ z ∈ K, analyticOrderAt f z ≠ ⊤)
    (hno : ∀ z ∈ K, f z = 0 → g z ≠ 0) :
    ∃ q : Polynomial ℂ, ∃ h : ℂ → ℂ, AnalyticOnNhd ℂ h K ∧
      ∀ z ∈ K, f z * h z + g z * q.eval z = 1 := by
  classical
  have hp (z : ℂ) (hz : z ∈ K) : ∀ᶠ w in 𝓝[≠] z, f w ≠ 0 :=
    (hf z hz).eventually_eq_zero_or_eventually_ne_zero.resolve_left
      (fun hh ↦ hfin z hz (analyticOrderAt_eq_top.mpr hh))
  have hF := finite_zero_set_of_analyticOnNhd hK hf hfin
  let F := hF.toFinset
  have hF' (z : ℂ) : z ∈ F ↔ z ∈ K ∧ f z = 0 := by
    simp [F]
  let m := analyticOrderNatAt f
  obtain ⟨q, hq⟩ := exists_polynomial_interpolate_analytic_germs F m (fun z ↦ (g z)⁻¹)
    (fun z hz ↦ (hg z ((hF' z).mp hz).1).inv (hno z ((hF' z).mp hz).1 ((hF' z).mp hz).2))
  let h₀ (z : ℂ) := (1 - g z * q.eval z) / f z
  have hl (z : ℂ) (hz : z ∈ F) : ∃ r : ℂ → ℂ, AnalyticAt ℂ r z ∧ h₀ =ᶠ[𝓝[≠] z] r := by
    have ⟨hzK, hzf⟩ := (hF' z).mp hz
    obtain ⟨s, hs, hsne, hse⟩ := (hf z hzK).analyticOrderAt_ne_top.mp (hfin z hzK)
    obtain ⟨r, hr, hre⟩ := hq z hz
    refine ⟨fun w ↦ g w * r w / s w, ((hg z hzK).mul hr).div hs hsne, ?_⟩
    have hgn := (hg z hzK).continuousAt.eventually_ne (hno z hzK hzf)
    filter_upwards [hse.filter_mono nhdsWithin_le_nhds,
      hre.filter_mono nhdsWithin_le_nhds, hp z hzK, hgn.filter_mono nhdsWithin_le_nhds]
      with w hsw hrw hwf hwg
    have hnum : 1 - g w * q.eval w = (w - z) ^ m z * (g w * r w) := by
      linear_combination g w * hrw + (mul_inv_cancel₀ hwg).symm
    change (1 - g w * q.eval w) / f w = _
    rw [hnum, hsw, smul_eq_mul]
    exact mul_div_mul_left _ _ (fun h ↦ hwf (by rw [hsw, show (w - z) ^ analyticOrderNatAt f z = 0 from h, zero_smul]))
  choose R hRa hR using hl
  let h (z : ℂ) := if hz : z ∈ F then R z hz z else h₀ z
  have he (z : ℂ) : h =ᶠ[𝓝[≠] z] h₀ := by
    have hFco := compl_finite_mem_codiscreteWithin (s := (univ : Set ℂ)) F.finite_toSet
    have ht := eventually_codiscreteWithin_iff_forall_eventually_nhdsNE.mp hFco z (mem_univ z)
    filter_upwards [ht] with w hw
    have hw' : w ∉ F := hw (mem_univ w)
    simp [h, hw']
  have hAnalytic : AnalyticOnNhd ℂ h K := by
    intro z hz
    by_cases hzF : z ∈ F
    · exact (hRa z hzF).congr (eventuallyEq_nhds_of_eventuallyEq_nhdsNE ((he z).trans (hR z hzF)).symm (by simp [h, hzF]))
    · have hzf : f z ≠ 0 := fun hfz ↦ hzF ((hF' z).mpr ⟨hz, hfz⟩)
      have h₀a : AnalyticAt ℂ h₀ z := (analyticAt_const.sub
        ((hg z hz).mul (AnalyticOnNhd.eval_polynomial (𝕜 := ℂ) q _ (mem_univ _)))).div (hf z hz) hzf
      exact h₀a.congr (eventuallyEq_nhds_of_eventuallyEq_nhdsNE (he z).symm (by simp [h, hzF]))
  refine ⟨q, h, hAnalytic, ?_⟩
  intro z hz
  have heq : (fun w ↦ f w * h w + g w * q.eval w) =ᶠ[𝓝[≠] z] fun _ ↦ 1 := by
    filter_upwards [he z, hp z hz] with w hew hw
    rw [hew]
    dsimp [h₀]
    field_simp
    ring
  have hc : ContinuousAt (fun w ↦ f w * h w + g w * q.eval w) z :=
    ((hf z hz).continuousAt.mul (hAnalytic z hz).continuousAt).add
      ((hg z hz).continuousAt.mul (AnalyticOnNhd.eval_polynomial (𝕜 := ℂ) q _ (mem_univ _)).continuousAt)
  exact (hc.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE continuousAt_const).mp heq |>.eq_of_nhds

private theorem aeval_apply_of_apply_eq_smul {T : E →L[ℂ] E} {z : ℂ} {x : E}
    (hx : T x = z • x) (p : Polynomial ℂ) :
    Polynomial.aeval T p x = p.eval z • x := by
  let e : (E →L[ℂ] E) →ₐ[ℂ] E →ₗ[ℂ] E :=
    { ContinuousLinearMap.toLinearMapRingHom with commutes' := fun _ ↦ rfl }
  have h := Polynomial.aeval_algHom_apply e T p
  change Polynomial.aeval T.toLinearMap p = (Polynomial.aeval T p).toLinearMap at h
  rw [← ContinuousLinearMap.coe_coe, ← h]
  exact Module.End.aeval_apply_of_mem_apply_eq_smul hx

/-- A nonvanishing analytic eigenvector family on a Runge compact set admits
one continuous linear functional nonzero on every vector of the family. -/
theorem exists_functional_approx_one_on_analytic_eigenfamily
    {T : E →L[ℂ] E} {u : ℂ → E} {K : Set ℂ} (hK : IsCompact K) (hKc : IsConnected Kᶜ)
    (hu : AnalyticOnNhd ℂ u K) (hune : ∀ z ∈ K, u z ≠ 0)
    (heig : ∀ z ∈ K, T (u z) = z • u z) (L₁ : E →L[ℂ] ℂ)
    (hfin : ∀ z ∈ K, analyticOrderAt (fun w ↦ L₁ (u w)) z ≠ ⊤) {ε : ℝ} (hε : 0 < ε) :
    ∃ L : E →L[ℂ] ℂ, ∀ z ∈ K, ‖L (u z) - 1‖ < ε := by
  classical
  let f (z : ℂ) : ℂ := L₁ (u z)
  have hf : AnalyticOnNhd ℂ f K := fun z hz ↦ (L₁.analyticAt _).comp (hu z hz)
  let F := (finite_zero_set_of_analyticOnNhd hK hf hfin).toFinset
  have hF (z : ℂ) : z ∈ F ↔ z ∈ K ∧ f z = 0 := by simp [F]
  obtain ⟨L₂, hL₂⟩ := exists_functional_ne_zero_on_finset F u
    (fun z hz ↦ hune z ((hF z).mp hz).1)
  let g (z : ℂ) : ℂ := L₂ (u z)
  have hg : AnalyticOnNhd ℂ g K := fun z hz ↦ (L₂.analyticAt _).comp (hu z hz)
  obtain ⟨q, h, hh, hb⟩ := exists_analytic_polynomial_bezout_on_compact hK hf hg hfin
    (fun z hz hz0 ↦ hL₂ z ((hF z).mpr ⟨hz, hz0⟩))
  have hfc : ContinuousOn (fun z ↦ ‖f z‖) K := fun z hz ↦ (hf z hz).continuousAt.norm.continuousWithinAt
  obtain ⟨M, hM⟩ := hK.bddAbove_image hfc
  let B := max 1 M
  have hB : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hBF (z : ℂ) (hz : z ∈ K) : ‖f z‖ ≤ B :=
    (hM (mem_image_of_mem _ hz)).trans (le_max_right _ _)
  obtain ⟨p, hp⟩ := Lavrentiev.exists_polynomial_uniform_approx_of_analyticOnNhd
    hK hKc (isOpen_analyticAt ℂ h) (fun z hz ↦ hh z hz) (fun _ hz ↦ hz) (div_pos hε hB)
  let L := L₁.comp (Polynomial.aeval T p) + L₂.comp (Polynomial.aeval T q)
  refine ⟨L, fun z hz ↦ ?_⟩
  change ‖L₁ (Polynomial.aeval T p (u z)) + L₂ (Polynomial.aeval T q (u z)) - 1‖ < ε
  rw [aeval_apply_of_apply_eq_smul (heig z hz), aeval_apply_of_apply_eq_smul (heig z hz),
    map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  change ‖p.eval z * f z + q.eval z * g z - 1‖ < ε
  have heq : p.eval z * f z + q.eval z * g z - 1 = (p.eval z - h z) * f z := by
    linear_combination hb z hz
  rw [heq, norm_mul]
  calc
    ‖p.eval z - h z‖ * ‖f z‖ ≤ ‖p.eval z - h z‖ * B :=
      mul_le_mul_of_nonneg_left (hBF z hz) (norm_nonneg _)
    _ < (ε / B) * B := mul_lt_mul_of_pos_right (hp z hz) hB
    _ = ε := div_mul_cancel₀ _ hB.ne'

/-- Runge approximation to a locally constant cutoff on finitely many disjoint
compacts with connected union complement. -/
private theorem exists_polynomial_near_component_cutoff {ι : Type*} [DecidableEq ι]
    (I : Finset ι) (K : ι → Set ℂ) (hK : ∀ i ∈ I, IsCompact (K i))
    (hdis : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (K i) (K j))
    (hconn : IsConnected (⋃ i ∈ I, K i)ᶜ) (i : ι) (hi : i ∈ I) {ε : ℝ} (hε : 0 < ε) :
    ∃ p : Polynomial ℂ, ∀ j ∈ I, ∀ z ∈ K j, ‖p.eval z - (if j = i then 1 else 0)‖ < ε := by
  classical
  let R := ⋃ j ∈ I.erase i, K j
  have hR : IsCompact R := (I.erase i).isCompact_biUnion
    (fun j hj ↦ hK j (Finset.mem_of_mem_erase hj))
  have hdisR : Disjoint (K i) R := Set.disjoint_left.mpr fun z hz hzR ↦ by
    obtain ⟨j, hj, h⟩ := mem_iUnion₂.mp hzR
    exact Set.disjoint_left.mp (hdis i hi j (Finset.mem_of_mem_erase hj)
      (Finset.ne_of_mem_erase hj).symm) hz h
  obtain ⟨U, V, hU, hV, hKU, hRV, hUV⟩ := normal_separation (hK i hi).isClosed hR.isClosed hdisR
  let f (z : ℂ) : ℂ := if z ∈ U then 1 else 0
  have hf : AnalyticOnNhd ℂ f (U ∪ V) := by
    intro z hz
    rcases hz with hz | hz
    · refine (show AnalyticAt ℂ (fun _ : ℂ ↦ (1 : ℂ)) z from analyticAt_const).congr ?_
      have hU' : ∀ᶠ w in 𝓝 z, w ∈ U := hU.mem_nhds hz
      filter_upwards [hU'] with w hw
      simp [f, hw]
    · refine (show AnalyticAt ℂ (fun _ : ℂ ↦ (0 : ℂ)) z from analyticAt_const).congr ?_
      have hV' : ∀ᶠ w in 𝓝 z, w ∈ V := hV.mem_nhds hz
      filter_upwards [hV'] with w hw
      have hn : w ∉ U := fun h ↦ Set.disjoint_left.mp hUV h hw
      simp [f, hn]
  have hsub : (⋃ j ∈ I, K j) ⊆ U ∪ V := by
    intro z hz
    obtain ⟨j, hj, hz⟩ := mem_iUnion₂.mp hz
    by_cases hij : j = i
    · exact Or.inl (hKU (hij ▸ hz))
    · exact Or.inr (hRV (mem_iUnion₂.mpr ⟨j, Finset.mem_erase.mpr ⟨hij, hj⟩, hz⟩))
  obtain ⟨p, hp⟩ := Lavrentiev.exists_polynomial_uniform_approx_of_analyticOnNhd
    (I.isCompact_biUnion hK) hconn (hU.union hV) hsub hf hε
  refine ⟨p, fun j hj z hz ↦ ?_⟩
  have h := hp z (mem_iUnion₂.mpr ⟨j, hj, hz⟩)
  by_cases hij : j = i
  · simpa [f, hij, hKU (hij ▸ hz)] using h
  · have hV : z ∈ V := hRV (mem_iUnion₂.mpr ⟨j, Finset.mem_erase.mpr ⟨hij, hj⟩, hz⟩)
    have hn : z ∉ U := fun h ↦ Set.disjoint_left.mp hUV h hV
    simpa [f, hij, hn] using h

/-- Local eigenvector functionals on finitely many disjoint spectral compacts can
be combined into one functional for their whole union. -/
theorem exists_functional_nonzero_on_analytic_eigenfamilies
    {ι : Type*} (I : Finset ι) (K : ι → Set ℂ) (u : ι → ℂ → E) (T : E →L[ℂ] E)
    (hK : ∀ i ∈ I, IsCompact (K i)) (hKc : ∀ i ∈ I, IsConnected (K i)ᶜ)
    (hdis : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (K i) (K j))
    (hconn : IsConnected (⋃ i ∈ I, K i)ᶜ)
    (hu : ∀ i ∈ I, AnalyticOnNhd ℂ (u i) (K i))
    (hune : ∀ i ∈ I, ∀ z ∈ K i, u i z ≠ 0)
    (heig : ∀ i ∈ I, ∀ z ∈ K i, T (u i z) = z • u i z)
    (hfin : ∀ i ∈ I, ∃ L : E →L[ℂ] ℂ, ∀ z ∈ K i,
      analyticOrderAt (fun w ↦ L (u i w)) z ≠ ⊤) :
    ∃ L : E →L[ℂ] ℂ, ∀ i ∈ I, ∀ z ∈ K i, L (u i z) ≠ 0 := by
  classical
  have hloc (i : ι) : i ∈ I → ∃ L : E →L[ℂ] ℂ, ∀ z ∈ K i, ‖L (u i z) - 1‖ < 1 / 2 := by
    intro hi
    obtain ⟨L, hL⟩ := hfin i hi
    exact exists_functional_approx_one_on_analytic_eigenfamily
      (hK i hi) (hKc i hi) (hu i hi) (hune i hi) (heig i hi) L hL (by norm_num)
  choose L hL using hloc
  have hbound (i : ι) : i ∈ I → ∃ M : ℝ, ∀ z ∈ K i, ‖u i z‖ ≤ M := by
    intro hi
    obtain ⟨M, hM⟩ := (hK i hi).bddAbove_image (fun z hz ↦
      ((hu i hi z hz).continuousAt.norm.continuousWithinAt :
        ContinuousWithinAt (fun z ↦ ‖u i z‖) (K i) z))
    exact ⟨M, fun z hz ↦ hM (mem_image_of_mem _ hz)⟩
  choose M hM using hbound
  let A : ℝ := ∑ i ∈ I.attach, ‖L i i.2‖
  let B : ℝ := ∑ i ∈ I.attach, max 0 (M i i.2)
  let ε := 1 / (2 * (A * B + 1))
  have hA : 0 ≤ A := Finset.sum_nonneg (fun _ _ ↦ norm_nonneg _)
  have hB : 0 ≤ B := Finset.sum_nonneg (fun _ _ ↦ le_max_left _ _)
  have hD : 0 < A * B + 1 := by positivity
  have hε : 0 < ε := one_div_pos.mpr (mul_pos (by norm_num) hD)
  have hεAB : ε * A * B < 1 / 2 := by
    dsimp [ε]
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, lt_div_iff₀ (by norm_num : (0 : ℝ) < 2),
      div_mul_eq_mul_div, div_lt_iff₀ (by positivity : 0 < 2 * (A * B + 1))]
    ring_nf
    linarith
  choose p hp using fun i hi ↦ exists_polynomial_near_component_cutoff I K hK hdis hconn i hi hε
  let J := ∑ i ∈ I.attach, (L i i.2).comp (Polynomial.aeval T (p i i.2))
  refine ⟨J, fun j hj z hz ↦ ?_⟩
  let j' : I := ⟨j, hj⟩
  have hBJ : ‖u j z‖ ≤ B := by
    have hMB : max 0 (M j hj) ≤ B := by
      exact Finset.single_le_sum (f := fun i : I ↦ max 0 (M i i.2))
        (fun i _ ↦ le_max_left _ _) (Finset.mem_attach I j')
    exact (hM j hj z hz).trans ((le_max_right _ _).trans hMB)
  have hJ : J (u j z) = ∑ i ∈ I.attach, (p i i.2).eval z * L i i.2 (u j z) := by
    dsimp [J]
    simp [aeval_apply_of_apply_eq_smul (heig j hj z hz), smul_eq_mul]
  have hdiff : J (u j z) - L j hj (u j z) =
      ∑ i ∈ I.attach, ((p i i.2).eval z - (if j = (i : ι) then 1 else 0)) * L i i.2 (u j z) := by
    rw [hJ]
    simp only [sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul]
    congr 1
    rw [← Finset.add_sum_erase _ _ (Finset.mem_attach I j')]
    simp only [j']
    have hf : ∑ i ∈ I.attach.erase j', (if j = (i : ι) then L i i.2 (u j z) else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      have hn : j ≠ (i : ι) := fun he ↦ Finset.ne_of_mem_erase hi (Subtype.ext he.symm)
      simp [hn]
    simp [hf, j']
  have herr : ‖J (u j z) - L j hj (u j z)‖ < 1 / 2 := by
    rw [hdiff]
    calc
      _ ≤ ∑ i ∈ I.attach, ‖((p i i.2).eval z - (if j = (i : ι) then 1 else 0)) *
          L i i.2 (u j z)‖ := norm_sum_le ..
      _ ≤ ∑ i ∈ I.attach, ε * (‖L i i.2‖ * B) := by
        apply Finset.sum_le_sum
        intro i hi
        rw [norm_mul]
        apply mul_le_mul (hp i i.2 j hj z hz).le
        · exact ((L i i.2).le_opNorm _).trans (mul_le_mul_of_nonneg_left hBJ (norm_nonneg _))
        · exact norm_nonneg _
        · exact hε.le
      _ = ε * A * B := by
        simp only [A, Finset.mul_sum, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro i hi
        ring
      _ < 1 / 2 := hεAB
  have hfinal : ‖J (u j z) - 1‖ < 1 := by
    rw [show J (u j z) - 1 = (J (u j z) - L j hj (u j z)) + (L j hj (u j z) - 1) by ring]
    exact (norm_add_le _ _).trans_lt (by linarith [hL j hj z hz])
  intro hz0
  norm_num [hz0] at hfinal

end TransitiveOperators
