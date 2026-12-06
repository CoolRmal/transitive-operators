module

public import TransitiveOperators.Approx.FredholmAdjoint
public import TransitiveOperators.Approx.FredholmFunctional

/-! # Simultaneously reducing Fredholm nullity on separated compacts -/

@[expose] public section

noncomputable section

open ContinuousLinearMap Set
open scoped InnerProductSpace Topology

namespace TransitiveOperators

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A single arbitrarily small rank-one update drops nullity by one at every point
where a fixed pair of functionals detects both defect spaces. -/
theorem exists_rankOne_drop_of_kernel_functionals
    (T : H →L[ℂ] H) {K : Set ℂ} (L R : H →L[ℂ] ℂ)
    (hfin : ∀ z ∈ K, FiniteDimensional ℂ (T - algebraMap ℂ (H →L[ℂ] H) z).ker)
    (hL : ∀ z ∈ K, ∃ x ∈ (T - algebraMap ℂ (H →L[ℂ] H) z).ker, L x ≠ 0)
    (hR : ∀ z ∈ K, ∃ y ∈ (T - algebraMap ℂ (H →L[ℂ] H) z).adjoint.ker, R y ≠ 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ u v : H, ∃ t : ℂ, t ≠ 0 ∧
      let J := t • InnerProductSpace.rankOne ℂ u v
      J.toLinearMap.HasFiniteRange ∧ ‖J‖ < ε ∧ ∀ z ∈ K,
        Module.finrank ℂ (T + J - algebraMap ℂ (H →L[ℂ] H) z).ker + 1 =
          Module.finrank ℂ (T - algebraMap ℂ (H →L[ℂ] H) z).ker := by
  let u := (InnerProductSpace.toDual ℂ H).symm R
  let v := (InnerProductSpace.toDual ℂ H).symm L
  let B := InnerProductSpace.rankOne ℂ u v
  let s : ℝ := ε / (‖B‖ + 1)
  have hs : 0 < s := div_pos hε (by positivity)
  have ht : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  let J := (s : ℂ) • B
  have hJ : J.toLinearMap.HasFiniteRange := by
    have hr : J.range ≤ ℂ ∙ u := by
      rintro _ ⟨x, rfl⟩
      exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))
    let : FiniteDimensional ℂ J.range := Submodule.finiteDimensional_of_le hr
    exact Submodule.FG.of_finite
  have hJnorm : ‖J‖ < ε := by
    rw [show J = (s : ℂ) • B from rfl, norm_smul, Complex.norm_real, Real.norm_of_nonneg hs.le]
    dsimp [s]
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith only [hε]
  refine ⟨u, v, s, ht, hJ, hJnorm, fun z hz ↦ ?_⟩
  let A := T - algebraMap ℂ (H →L[ℂ] H) z
  let : FiniteDimensional ℂ A.ker := hfin z hz
  have hu : u ∉ A.range := by
    obtain ⟨y, hy, hy'⟩ := hR z hz
    rw [← A.orthogonal_range] at hy
    intro h
    apply hy'
    rw [← InnerProductSpace.toDual_symm_apply (𝕜 := ℂ)]
    exact Submodule.inner_right_of_mem_orthogonal h hy
  have hv : ∃ x ∈ A.ker, ⟪v, x⟫_ℂ ≠ 0 := by
    obtain ⟨x, hx, hx'⟩ := hL z hz
    exact ⟨x, hx, by rwa [InnerProductSpace.toDual_symm_apply]⟩
  have he : T + J - algebraMap ℂ (H →L[ℂ] H) z = A + J := by
    dsimp [A]
    abel
  change Module.finrank ℂ (T + J - algebraMap ℂ (H →L[ℂ] H) z).ker + 1 = _
  rw [he]
  exact finrank_ker_add_smul_rankOne_succ_eq hu hv ht

private theorem isConnected_star_image_compl {S : Set ℂ} (hS : IsConnected Sᶜ) :
    IsConnected (star '' S)ᶜ := by
  rw [← image_compl_eq (star_involutive.bijective : Function.Bijective (star : ℂ → ℂ))]
  exact hS.image _ continuous_star.continuousOn

/-- Analytic sections for an operator and its adjoint over finite families of
disjoint Runge compacts give a common rank-one update decreasing nullity on every
component. -/
theorem exists_rankOne_drop_on_finite_analytic_components
    {ι : Type*} (I : Finset ι) (K : ι → Set ℂ) (T : H →L[ℂ] H)
    (hK : ∀ i ∈ I, IsCompact (K i)) (hKc : ∀ i ∈ I, IsConnected (K i)ᶜ)
    (hdis : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (K i) (K j))
    (hconn : IsConnected (⋃ i ∈ I, K i)ᶜ)
    (hfin : ∀ i ∈ I, ∀ z ∈ K i,
      FiniteDimensional ℂ (T - algebraMap ℂ (H →L[ℂ] H) z).ker)
    (hsec : ∀ i ∈ I, ∃ f : ℂ → H, AnalyticOnNhd ℂ f (K i) ∧ (∀ z ∈ K i, f z ≠ 0) ∧
      (∀ z ∈ K i, (T - algebraMap ℂ (H →L[ℂ] H) z) (f z) = 0) ∧
      ∃ L : H →L[ℂ] ℂ, ∀ z ∈ K i, analyticOrderAt (fun w ↦ L (f w)) z ≠ ⊤)
    (hsecA : ∀ i ∈ I, ∃ g : ℂ → H, AnalyticOnNhd ℂ g (star '' K i) ∧
      (∀ z ∈ star '' K i, g z ≠ 0) ∧
      (∀ z ∈ star '' K i, (T.adjoint - algebraMap ℂ (H →L[ℂ] H) z) (g z) = 0) ∧
      ∃ L : H →L[ℂ] ℂ, ∀ z ∈ star '' K i, analyticOrderAt (fun w ↦ L (g w)) z ≠ ⊤)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ u v : H, ∃ t : ℂ, t ≠ 0 ∧
      let J := t • InnerProductSpace.rankOne ℂ u v
      J.toLinearMap.HasFiniteRange ∧ ‖J‖ < ε ∧ ∀ i ∈ I, ∀ z ∈ K i,
        Module.finrank ℂ (T + J - algebraMap ℂ (H →L[ℂ] H) z).ker + 1 =
          Module.finrank ℂ (T - algebraMap ℂ (H →L[ℂ] H) z).ker := by
  classical
  let F := ⋃ i ∈ I, K i
  let K' (i : ι) := star '' K i
  have hconn' : IsConnected (⋃ i ∈ I, K' i)ᶜ := by
    rw [← image_iUnion₂]
    exact isConnected_star_image_compl hconn
  have hchoose (P : ι → (ℂ → H) → Prop) (h : ∀ i ∈ I, ∃ f, P i f) :
      ∃ f : ι → ℂ → H, ∀ i ∈ I, P i (f i) := by
    have hx (i : ι) : ∃ f, i ∈ I → P i f := by
      by_cases hi : i ∈ I
      · obtain ⟨f, hf⟩ := h i hi
        exact ⟨f, fun _ ↦ hf⟩
      · exact ⟨0, fun hi' ↦ (hi hi').elim⟩
    exact Classical.axiomOfChoice hx
  obtain ⟨f, hf⟩ := hchoose _ hsec
  obtain ⟨g, hg⟩ := hchoose _ hsecA
  have heig {A : H →L[ℂ] H} {x : H} {z : ℂ}
      (h : (A - algebraMap ℂ (H →L[ℂ] H) z) x = 0) : A x = z • x := by
    simpa [sub_apply, ContinuousLinearMap.algebraMap_apply, sub_eq_zero] using h
  obtain ⟨L, hL⟩ := exists_functional_nonzero_on_analytic_eigenfamilies I K f T hK hKc hdis hconn
    (fun i hi ↦ (hf i hi).1) (fun i hi ↦ (hf i hi).2.1)
    (fun i hi z hz ↦ heig ((hf i hi).2.2.1 z hz)) (fun i hi ↦ (hf i hi).2.2.2)
  obtain ⟨R, hR⟩ := exists_functional_nonzero_on_analytic_eigenfamilies I K' g T.adjoint
    (fun i hi ↦ (hK i hi).image continuous_star)
    (fun i hi ↦ isConnected_star_image_compl (hKc i hi))
    (fun i hi j hj hne ↦ Set.disjoint_image_of_injective star_injective (hdis i hi j hj hne))
    hconn' (fun i hi ↦ (hg i hi).1) (fun i hi ↦ (hg i hi).2.1)
    (fun i hi z hz ↦ heig ((hg i hi).2.2.1 z hz)) (fun i hi ↦ (hg i hi).2.2.2)
  have hLF (z : ℂ) (hz : z ∈ F) :
      ∃ x ∈ (T - algebraMap ℂ (H →L[ℂ] H) z).ker, L x ≠ 0 := by
    obtain ⟨i, hi, hz⟩ := mem_iUnion₂.mp hz
    exact ⟨f i z, (hf i hi).2.2.1 z hz, hL i hi z hz⟩
  have hRF (z : ℂ) (hz : z ∈ F) :
      ∃ y ∈ (T - algebraMap ℂ (H →L[ℂ] H) z).adjoint.ker, R y ≠ 0 := by
    obtain ⟨i, hi, hz⟩ := mem_iUnion₂.mp hz
    have hz' : star z ∈ K' i := mem_image_of_mem star hz
    have hEq : (T - algebraMap ℂ (H →L[ℂ] H) z).adjoint =
        T.adjoint - algebraMap ℂ (H →L[ℂ] H) (star z) := by
      rw [map_sub]
      change _ - adjoint (z • (1 : H →L[ℂ] H)) = _
      rw [map_smulₛₗ, adjoint_one]
      rfl
    exact ⟨g i (star z), by rw [hEq]; exact (hg i hi).2.2.1 _ hz', hR i hi _ hz'⟩
  obtain ⟨u, v, t, ht, hJ, hJnorm, hdrop⟩ := exists_rankOne_drop_of_kernel_functionals T L R
    (K := F) (fun z hz ↦ by
      obtain ⟨i, hi, hz⟩ := mem_iUnion₂.mp hz
      exact hfin i hi z hz) hLF hRF hε
  exact ⟨u, v, t, ht, hJ, hJnorm, fun i hi z hz ↦ hdrop z (mem_iUnion₂.mpr ⟨i, hi, hz⟩)⟩

/-- A common rank-one perturbation lowers the nullity on every active Fredholm
component. The inactive compact components are handled by openness of invertibility. -/
theorem exists_rankOne_drop_on_finite_fredholm_components
    {ι : Type*} [Fintype ι] (T : H →L[ℂ] H) {S K : ι → Set ℂ}
    (hS : ∀ i, IsPreconnected (S i)) (hSo : ∀ i, IsOpen (S i)) (hSn : ∀ i, (S i).Nonempty)
    (hKS : ∀ i, K i ⊆ S i) (hK : ∀ i, IsCompact (K i)) (hKc : ∀ i, IsConnected (K i)ᶜ)
    (hKdis : ∀ i j, i ≠ j → Disjoint (K i) (K j))
    (hconn : ∀ I : Finset ι, IsConnected (⋃ i ∈ I, K i)ᶜ)
    (hF : ∀ i, ∀ z ∈ S i, (T - algebraMap ℂ (H →L[ℂ] H) z).IsFredholm)
    (hind : ∀ i, ∀ z ∈ S i, (T - algebraMap ℂ (H →L[ℂ] H) z).index = 0)
    (m : ι → ℕ) (hgen : ∀ i, ∀ z ∈ S i, ∀ᶠ w in 𝓝[≠] z,
      Module.finrank ℂ (T - algebraMap ℂ (H →L[ℂ] H) w).ker = m i)
    (hreg : ∀ i, ∀ z ∈ K i,
      Module.finrank ℂ (T - algebraMap ℂ (H →L[ℂ] H) z).ker = m i)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (u v : H) (t : ℂ), ‖t • InnerProductSpace.rankOne ℂ u v‖ < ε ∧
      ∀ i, 0 < m i → ∀ z ∈ K i,
        Module.finrank ℂ (T + t • InnerProductSpace.rankOne ℂ u v -
          algebraMap ℂ (H →L[ℂ] H) z).ker = m i - 1 := by
  classical
  let I := Finset.univ.filter (fun i ↦ 0 < m i)
  have hI (i : ι) (hi : i ∈ I) : 0 < m i := (Finset.mem_filter.mp hi).2
  obtain ⟨u, v, t, -, -, hnorm, hdrop⟩ :=
    exists_rankOne_drop_on_finite_analytic_components I K T (fun i _ ↦ hK i) (fun i _ ↦ hKc i)
      (fun i _ j _ hij ↦ hKdis i j hij) (hconn I)
      (fun i _ z hz ↦ (hF i z (hKS i hz)).finite_ker)
      (fun i hi ↦ exists_nonvanishing_analytic_fredholm_section_of_generic_nullity
        (hSo i) (hS i) (hSn i) (hF i) (hind i) (hK i) (hKS i) (hI i hi) (hgen i))
      (fun i hi ↦ exists_nonvanishing_analytic_adjoint_fredholm_section_of_generic_nullity
        (hSo i) (hS i) (hSn i) (hF i) (hind i) (hK i) (hKS i) (hI i hi) (hgen i)) hε
  refine ⟨u, v, t, hnorm, fun i hi z hz ↦ ?_⟩
  have hd := hdrop i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩) z hz
  rw [hreg i z hz] at hd
  omega

end TransitiveOperators
