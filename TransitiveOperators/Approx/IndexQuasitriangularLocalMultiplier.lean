module

public import TransitiveOperators.Approx.IndexQuasitriangularDilation
public import TransitiveOperators.Approx.IndexQuasitriangularMultiplier
public import Mathlib.MeasureTheory.Function.L2Space

/-!
# Finite-dimensional simulation of a multiplier

A finite measurable partition approximates the symbol by elements of the left essential
spectrum. Cutting a finite-dimensional trial subspace by the partition gives a finite-dimensional
orthogonal sum on which the resulting simple multiplier is diagonal.
-/

@[expose] public section

noncomputable section

open ContinuousLinearMap Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace

namespace TransitiveOperators

variable {H L : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]

omit [CompleteSpace L] in
private theorem exists_orthonormalBasis_diagonal_restriction {ι : Type*} [Fintype ι]
    (F : ι → Submodule ℂ L) (hF : ∀ i, FiniteDimensional ℂ (F i))
    (hForth : Pairwise fun i j ↦ F i ⟂ F j) {N : L →L[ℂ] L} {d : ι → ℂ}
    (hN : ∀ i x, x ∈ F i → N x = d i • x) :
    let E := ⨆ i, F i
    ∃ (b : OrthonormalBasis (Σ i, Fin (Module.finrank ℂ (F i))) ℂ E),
      ∀ i, compressTo E N (b i) = d i.1 • b i := by
  let E := ⨆ i, F i
  let b (i : ι) := stdOrthonormalBasis ℂ (F i)
  let u (i : Σ i, Fin (Module.finrank ℂ (F i))) : E :=
    ⟨b i.1 i.2, Submodule.mem_iSup_of_mem i.1 (b i.1 i.2).prop⟩
  have hnorm : Orthonormal ℂ u := by
    refine ⟨fun i ↦ (b i.1).orthonormal.1 i.2, ?_⟩
    rintro ⟨i, j⟩ ⟨i', j'⟩ h
    by_cases he : i = i'
    · subst i'
      exact (b i).orthonormal.2 (fun hj ↦ h (congrArg (Sigma.mk i) hj))
    · change ⟪(b i j : L), (b i' j' : L)⟫_ℂ = 0
      exact Submodule.inner_right_of_mem_orthogonal (b i j).prop
        (hForth (Ne.symm he) (b i' j').prop)
  have hsp : ⊤ ≤ Submodule.span ℂ (Set.range u) := by
    intro x _
    let U := Submodule.span ℂ (Set.range u)
    have hFi (i : ι) : F i ≤ U.map E.subtype := by
      intro y hy
      let v : F i := ⟨y, hy⟩
      refine ⟨⟨y, Submodule.mem_iSup_of_mem i hy⟩, ?_, rfl⟩
      let incl : F i →ₗ[ℂ] E := Submodule.inclusion (le_iSup F i)
      change incl v ∈ U
      rw [← (b i).sum_repr v, map_sum]
      exact Submodule.sum_mem _ fun j _ ↦ by
        rw [map_smul]
        exact U.smul_mem _ (Submodule.subset_span (Set.mem_range_self
          (f := u) ⟨i, j⟩))
    obtain ⟨z, hz, hz'⟩ := (iSup_le hFi) x.prop
    exact (Subtype.ext hz' : z = x) ▸ hz
  refine ⟨OrthonormalBasis.mk hnorm hsp, fun i ↦ ?_⟩
  rw [OrthonormalBasis.coe_mk]
  change E.orthogonalProjectionOnto (N (b i.1 i.2)) = d i.1 • u i
  rw [hN i.1 _ (b i.1 i.2).prop, map_smul]
  exact congrArg (fun x : E ↦ d i.1 • x)
    (Submodule.orthogonalProjectionOnto_mem_subspace_eq_self (u i))

section Lp

variable {α X : Type*} [MeasurableSpace α] {μ : Measure α}
  [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]

omit [CompleteSpace X] in
private theorem exists_finite_orthogonal_scalar_cover_simpleMultiplier
    {ι : Type*} [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {q : α → ι} (hq : Measurable q) (d : ι → ℂ)
    (Y : Submodule ℂ (Lp X 2 μ)) [FiniteDimensional ℂ Y]
    {N : Lp X 2 μ →L[ℂ] Lp X 2 μ}
    (hN : ∀ y, ⇑(N y) =ᵐ[μ] fun x ↦ d (q x) • y x) :
    ∃ F : ι → Submodule ℂ (Lp X 2 μ), (∀ i, FiniteDimensional ℂ (F i)) ∧
      Pairwise (fun i j ↦ F i ⟂ F j) ∧ Y ≤ ⨆ i, F i ∧ ∀ i x, x ∈ F i → N x = d i • x := by
  classical
  let s (i : ι) := q ⁻¹' {i}
  have hs (i : ι) : MeasurableSet (s i) := hq (measurableSet_singleton i)
  let t (i : ι) := (s i).indicator (fun _ : α ↦ (1 : ℂ))
  have ht (i : ι) : MemLp (t i) ∞ μ := by
    refine memLp_top_of_bound ((measurable_const.indicator (hs i)).aestronglyMeasurable) 1 ?_
    exact Eventually.of_forall fun x ↦ by by_cases h : x ∈ s i <;> simp [t, h]
  let P (i : ι) : Lp X 2 μ →L[ℂ] Lp X 2 μ := scalarMultiplier ((ht i).toLp (t i))
  have hP (i : ι) (y : Lp X 2 μ) : ⇑(P i y) =ᵐ[μ] (s i).indicator y := by
    refine (coeFn_scalarMultiplier_toLp (ht i) y).trans (Eventually.of_forall fun x ↦ ?_)
    by_cases h : x ∈ s i <;> simp [t, h]
  let F (i : ι) := Y.map (P i).toLinearMap
  have hPsum (y : Lp X 2 μ) : ∑ i, P i y = y := by
    apply Lp.ext
    refine (Lp.coeFn_finsetSum Finset.univ (fun i ↦ P i y)).trans ?_
    filter_upwards [ae_all_iff.2 (fun i ↦ hP i y)] with x hx
    rw [Finset.sum_apply]
    rw [Finset.sum_eq_single (q x)]
    · rw [hx, indicator_of_mem (show x ∈ s (q x) from rfl)]
    · intro i _ hi
      rw [hx, indicator_of_notMem (show x ∉ s i from fun h ↦ hi h.symm)]
    · simp
  refine ⟨F, fun _ ↦ inferInstance, ?_, ?_, ?_⟩
  · intro i j hij
    rw [Submodule.isOrtho_iff_inner_eq]
    rintro _ ⟨y, _, rfl⟩ _ ⟨z, _, rfl⟩
    rw [L2.inner_def]
    apply integral_eq_zero_of_ae
    filter_upwards [hP i y, hP j z] with x hx hy
    change ⟪P i y x, P j z x⟫_ℂ = 0
    rw [hx, hy]
    by_cases h : x ∈ s i
    · rw [indicator_of_notMem (show x ∉ s j from fun h' ↦ hij (h.symm.trans h')),
        inner_zero_right]
    · rw [indicator_of_notMem h, inner_zero_left]
  · intro y hy
    rw [← hPsum y]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.mem_iSup_of_mem i ⟨y, hy, rfl⟩
  · rintro i _ ⟨y, _, rfl⟩
    apply Lp.ext
    filter_upwards [hN (P i y), hP i y, Lp.coeFn_smul (d i) (P i y)] with x h₁ h₂ h₃
    change N (P i y) x = (d i • P i y) x
    rw [h₁, h₃]
    change d (q x) • P i y x = d i • P i y x
    by_cases h : x ∈ s i
    · rw [show q x = i from h]
    · rw [h₂, indicator_of_notMem h, smul_zero, smul_zero]

omit [CompleteSpace X] in
private theorem norm_scalarMultiplier_sub_le
    {g g' : α → ℂ} (hg : MemLp g ∞ μ) (hg' : MemLp g' ∞ μ) {a : ℝ} (ha : 0 ≤ a)
    (h : ∀ᵐ x ∂μ, ‖g x - g' x‖ ≤ a) :
    ‖(scalarMultiplier (X := X) (hg.toLp g) - scalarMultiplier (hg'.toLp g'))‖ ≤ a := by
  apply ContinuousLinearMap.opNorm_le_bound _ ha
  intro y
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [coeFn_scalarMultiplier_toLp hg y, coeFn_scalarMultiplier_toLp hg' y, h,
    Lp.coeFn_sub (scalarMultiplier (hg.toLp g) y) (scalarMultiplier (hg'.toLp g') y)]
    with x h₁ h₂ hx h₃
  rw [sub_apply, h₃]
  change ‖(scalarMultiplier (hg.toLp g) y) x -
    (scalarMultiplier (hg'.toLp g') y) x‖ ≤ a * ‖y x‖
  rw [h₁, h₂, ← sub_smul, norm_smul]
  exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)

omit [CompleteSpace H] in
private theorem exists_measurable_approx_symbol {T : H →L[ℂ] H}
    {g : α → ℂ} (hg : Measurable g) {S : Set ℂ} (hS : IsCompact S) (hne : S.Nonempty)
    (hST : S ⊆ leftEssentialSpectrum T) {a : ℝ}
    (hnear : ∀ᵐ x ∂μ, ∃ z ∈ S, ‖g x - z‖ ≤ a) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (m : ℕ) (q : α → Fin m), (∀ i, MeasurableSet (q ⁻¹' {i})) ∧
      ∃ d : Fin m → ℂ, (∀ i, d i ∈ leftEssentialSpectrum T) ∧
        (∀ᵐ x ∂μ, ‖g x - d (q x)‖ ≤ a + δ) := by
  classical
  obtain ⟨p, hpS⟩ := hne
  obtain ⟨s, hsS, hs, hcov⟩ := hS.finite_cover_balls hδ
  let t := hs.toFinset ∪ {p}
  let m := Fintype.card t
  have hm : 0 < m := by
    dsimp [m]
    rw [Fintype.card_coe]
    exact Finset.card_pos.mpr ⟨p, Finset.mem_union_right _ (Finset.mem_singleton_self _)⟩
  let e : Fin m ≃ t := (Fintype.equivFin t).symm
  let d (i : Fin m) : ℂ := e i
  have hd (i : Fin m) : d i ∈ S := by
    have hi := (e i).property
    rcases Finset.mem_union.mp hi with h | h
    · exact hsS (hs.mem_toFinset.mp h)
    · change (e i).val ∈ S
      rwa [Finset.mem_singleton.mp h]
  let ν (n : ℕ) : ℂ := if hn : n < m then d ⟨n, hn⟩ else p
  let f (x : α) := Nat.findGreatest (fun n ↦ ‖g x - ν n‖ ≤ a + δ) (m - 1)
  have hf (x : α) : f x < m := (Nat.findGreatest_le _).trans_lt (by omega)
  let q (x : α) : Fin m := ⟨f x, hf x⟩
  have hfm : Measurable f := by
    refine measurable_findGreatest fun n _ ↦ ?_
    exact measurableSet_le ((hg.sub measurable_const).norm) measurable_const
  refine ⟨m, q, fun i ↦ ?_, d, fun i ↦ hST (hd i), ?_⟩
  · have he : q ⁻¹' {i} = f ⁻¹' {(i : ℕ)} := by
      ext x
      exact Fin.ext_iff
    rw [he]
    exact hfm (measurableSet_singleton _)
  filter_upwards [hnear] with x hx
  obtain ⟨z, hz, hzx⟩ := hx
  obtain ⟨w, hw, hzw⟩ := Set.mem_iUnion₂.mp (hcov hz)
  let i := e.symm ⟨w, Finset.mem_union_left _ (hs.mem_toFinset.mpr hw)⟩
  have hi : d i = w := congrArg Subtype.val (e.apply_symm_apply _)
  have hwfit : ‖g x - ν i‖ ≤ a + δ := by
    dsimp only [ν]
    rw [dite_eq_left i.isLt, Fin.eta, hi]
    have hdist : ‖z - w‖ ≤ δ := by
      simpa only [dist_eq_norm] using (Metric.mem_ball.mp hzw).le
    exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add hzx hdist)
  have hfit : ‖g x - ν (f x)‖ ≤ a + δ := by
    unfold f
    exact Nat.findGreatest_spec (P := fun n ↦ ‖g x - ν n‖ ≤ a + δ) (m := i) (n := m - 1)
      (by have := i.isLt; omega) hwfit
  dsimp only [ν] at hfit
  rwa [dite_eq_left (hf x)] at hfit

omit [CompleteSpace X] in
/-- A scalar multiplier whose symbol stays near a compact subset of the left essential spectrum
can be simulated, on any finite-dimensional trial space, by almost-invariant vectors in the
orthogonal complement of another prescribed trial space. -/
theorem exists_local_intertwine_scalarMultiplier {T : H →L[ℂ] H}
    {g : α → ℂ} (hg : Measurable g) (hgb : MemLp g ∞ μ)
    {S : Set ℂ} (hS : IsCompact S) (hne : S.Nonempty) (hST : S ⊆ leftEssentialSpectrum T)
    {a : ℝ} (ha : 0 ≤ a) (hnear : ∀ᵐ x ∂μ, ∃ z ∈ S, ‖g x - z‖ ≤ a)
    (E : Submodule ℂ H) [FiniteDimensional ℂ E] (Y : Submodule ℂ (Lp X 2 μ))
    [FiniteDimensional ℂ Y] {δ : ℝ} (hδ : 0 < δ) :
    ∃ V : Lp X 2 μ →L[ℂ] H, (∀ y, V y ∈ Eᗮ) ∧ ‖V‖ ≤ 1 ∧
      ∀ y ∈ Y, ‖V y‖ = ‖y‖ ∧
        ‖T (V y) - V (scalarMultiplier (hgb.toLp g) y)‖ ≤ (a + δ) * ‖y‖ := by
  classical
  obtain ⟨m, q, hq, d, hdT, hclose⟩ :=
    exists_measurable_approx_symbol hg hS hne hST hnear (half_pos hδ)
  let g' := d ∘ q
  have hq' : Measurable q := measurable_to_countable' hq
  have hg'm : Measurable g' := (measurable_of_finite d).comp hq'
  have hg'b : MemLp g' ∞ μ := by
    obtain ⟨M, hM⟩ := (Set.finite_range fun i ↦ ‖d i‖).bddAbove
    exact memLp_top_of_bound hg'm.aestronglyMeasurable M
      (Eventually.of_forall fun x ↦ hM (Set.mem_range_self (q x)))
  let A : Lp X 2 μ →L[ℂ] Lp X 2 μ := scalarMultiplier (hg'b.toLp g')
  have hA : ∀ y, ⇑(A y) =ᵐ[μ] fun x ↦ d (q x) • y x :=
    coeFn_scalarMultiplier_toLp hg'b
  obtain ⟨F, hF, horth, hY, hAF⟩ :=
    exists_finite_orthogonal_scalar_cover_simpleMultiplier hq' d Y hA
  let P := ⨆ i, F i
  obtain ⟨b, hb⟩ := exists_orthonormalBasis_diagonal_restriction F hF horth hAF
  obtain ⟨J, hJ, hTJ⟩ := exists_isometry_intertwine_finite_eigenbasis E b
    (fun i ↦ hdT i.1) (hne.mono hST) (compressTo P A) hb (half_pos hδ)
  let V := J.toContinuousLinearMap.comp P.orthogonalProjectionOnto
  have hVA (y : Lp X 2 μ) (hy : y ∈ Y) : ‖T (V y) - V (A y)‖ ≤ (δ / 2) * ‖y‖ := by
    have hyP := hY hy
    have h := hTJ ⟨y, hyP⟩
    have hyproj := P.orthogonalProjectionOnto_mem_subspace_eq_self ⟨y, hyP⟩
    change ‖T (J (P.orthogonalProjectionOnto y)) - J (P.orthogonalProjectionOnto (A y))‖ ≤ _
    rwa [hyproj]
  have hV : ‖V‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro y
    simpa only [V, comp_apply, LinearIsometry.coe_toContinuousLinearMap, J.norm_map, one_mul]
      using P.norm_orthogonalProjectionOnto_apply_le y
  refine ⟨V, fun _ ↦ hJ _, hV, fun y hy ↦ ⟨?_, ?_⟩⟩
  · change ‖J (P.orthogonalProjectionOnto y)‖ = ‖y‖
    rw [J.norm_map, P.orthogonalProjectionOnto_mem_subspace_eq_self ⟨y, hY hy⟩]
    rfl
  · have hdiff := norm_scalarMultiplier_sub_le (X := X) (a := a + δ / 2) hg'b hgb (by positivity)
      (hclose.mono fun x hx ↦ by simpa only [g', Function.comp_apply, norm_sub_rev] using hx)
    let N := scalarMultiplier (X := X) (hgb.toLp g)
    calc
      ‖T (V y) - V (N y)‖ ≤ ‖T (V y) - V (A y)‖ + ‖V ((A - N) y)‖ := by
        rw [sub_apply, map_sub]
        exact norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ (δ / 2) * ‖y‖ + (a + δ / 2) * ‖y‖ := by
        refine add_le_add (hVA y hy) ((V.le_of_opNorm_le hV _).trans ?_)
        rw [one_mul]
        exact (A - N).le_of_opNorm_le hdiff y
      _ = (a + δ) * ‖y‖ := by ring

end Lp

end TransitiveOperators
