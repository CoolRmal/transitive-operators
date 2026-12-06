module

public import TransitiveOperators.Basic.Spectrum
public import TransitiveOperators.Closure.Calkin
public import TransitiveOperators.Closure.SemiFredholm
public import TransitiveOperators.Closure.Hilden
public import TransitiveOperators.Closure.Classical

/-!
# The norm closure of the transitive operators

Section 11 of the manuscript.

* Proposition C1 (`closure_transitive_subset_aux`): a norm limit `A` of transitive operators on
  an infinite-dimensional Banach space has connected spectrum and essential spectrum, and index
  zero at every semi-Fredholm point. A disconnection of `σ(A)` or `σₑ(A)` would survive small
  perturbations (Riesz idempotents, in `L(X)` and in the Calkin algebra), but transitive operators
  `T` have `σₑ(T) = σ(T)` connected. A semi-Fredholm point with unequal defect numbers would also
  survive small perturbations, but `T - z` is injective with dense range for transitive `T`.
* Proposition C4 (`transitive_nowhereDense_aux`): every operator `A` is a limit of operators with
  disconnected spectrum. Take `z₀ ∈ σ(A)` of maximal real part and `z = z₀ + t`; a rank-one
  perturbation `K = f ⊗ (z - A) u` of norm `< 2 t` makes `z` an eigenvalue of `A + K`. On the
  half-plane `re w > re z₀` the points of `σ(A + K)` are the zeros of the holomorphic function
  `w ↦ f ((w - A)⁻¹ (z - A) u) - 1`, which tends to `-1` at infinity; so `z` is isolated in
  `σ(A + K)`, which also contains the nonempty set `σₑ(A + K) = σₑ(A)`.
* Theorem C2 (`closure_transitive_hilbert_tfae_aux`): on a separable infinite-dimensional Hilbert
  space, relative to the theorems of Apostol–Foiaş–Voiculescu and of Apostol–Herrero (taken as
  hypotheses), the conditions of C1 characterise the norm closure of the transitive operators.
-/

@[expose] public section

noncomputable section

open Filter Topology

namespace TransitiveOperators

section General

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

/-- Transitivity passes to conjugates by invertible operators. -/
theorem IsTransitive.units_conj {T : X →L[ℂ] X} (hT : IsTransitive T) (V : (X →L[ℂ] X)ˣ) :
    IsTransitive ((V : X →L[ℂ] X) * T * ((V⁻¹ : (X →L[ℂ] X)ˣ) : X →L[ℂ] X)) := by
  have h := hT.conj (ContinuousLinearEquiv.unitsEquiv ℂ X V)
  convert h using 1
  ext x
  rfl

theorem mem_essentialSpectrum_sub_algebraMap_iff (A : X →L[ℂ] X) (c z : ℂ) :
    z ∈ essentialSpectrum (A - algebraMap ℂ (X →L[ℂ] X) c) ↔ c + z ∈ essentialSpectrum A := by
  simp only [essentialSpectrum, Set.mem_ofPred_eq, sub_sub, map_add]

theorem essentialSpectrum_sub_algebraMap (A : X →L[ℂ] X) (c : ℂ) :
    essentialSpectrum (A - algebraMap ℂ (X →L[ℂ] X) c) =
      (fun z => z - c) '' essentialSpectrum A := by
  ext z
  rw [mem_essentialSpectrum_sub_algebraMap_iff]
  constructor
  · intro h
    exact ⟨c + z, h, by ring⟩
  · rintro ⟨w, hw, rfl⟩
    simpa using hw

theorem IndexZeroAtSemiFredholmPoints.sub_algebraMap {A : X →L[ℂ] X}
    (hA : IndexZeroAtSemiFredholmPoints A) (c : ℂ) :
    IndexZeroAtSemiFredholmPoints (A - algebraMap ℂ (X →L[ℂ] X) c) := by
  intro z
  rw [sub_sub, ← map_add]
  exact hA (c + z)

variable [CompleteSpace X]

/-- Off the spectrum, the kernel and the cokernel of `T - z` both vanish. -/
theorem rank_ker_eq_rank_coker_of_notMem_spectrum {T : X →L[ℂ] X} {z : ℂ}
    (hz : z ∉ spectrum ℂ T) :
    Module.rank ℂ (LinearMap.ker ((T - algebraMap ℂ (X →L[ℂ] X) z : X →L[ℂ] X) :
        X →ₗ[ℂ] X)) =
      Module.rank ℂ (X ⧸ (T - algebraMap ℂ (X →L[ℂ] X) z).range) := by
  rw [spectrum.notMem_iff] at hz
  have hu : IsUnit (T - algebraMap ℂ (X →L[ℂ] X) z) := by simpa [neg_sub] using hz.neg
  have hbij := ContinuousLinearMap.isUnit_iff_bijective.mp hu
  have hker : LinearMap.ker ((T - algebraMap ℂ (X →L[ℂ] X) z : X →L[ℂ] X) : X →ₗ[ℂ] X) = ⊥ :=
    LinearMap.ker_eq_bot.mpr hbij.1
  have hrange : (T - algebraMap ℂ (X →L[ℂ] X) z).range = ⊤ :=
    LinearMap.range_eq_top.mpr hbij.2
  rw [hker, hrange, rank_bot]
  have : Subsingleton (X ⧸ (⊤ : Submodule ℂ X)) := Submodule.Quotient.subsingleton_iff.mpr rfl
  rw [rank_subsingleton']

/-- A transitive operator has index zero at its semi-Fredholm points: at spectral points the
range is not closed, and off the spectrum kernel and cokernel vanish. -/
theorem IsTransitive.indexZeroAtSemiFredholmPoints (hX : 1 < Module.rank ℂ X) {T : X →L[ℂ] X}
    (hT : IsTransitive T) : IndexZeroAtSemiFredholmPoints T := by
  intro z hcl _
  by_cases hz : z ∈ spectrum ℂ T
  · exact absurd hcl (hT.not_isClosed_range_sub hX hz)
  · exact rank_ker_eq_rank_coker_of_notMem_spectrum hz

/-- A nilpotent operator on a nonzero Banach space has spectrum `{0}`. -/
theorem spectrum_eq_zero_of_isNilpotent [Nontrivial X] {N : X →L[ℂ] X} (hN : IsNilpotent N) :
    spectrum ℂ N = {0} := by
  have hsub : spectrum ℂ N ⊆ {0} := by
    intro w hw
    by_contra hw0
    apply spectrum.mem_iff.mp hw
    have hu : IsUnit (algebraMap ℂ (X →L[ℂ] X) w) :=
      (isUnit_iff_ne_zero.mpr hw0).map (algebraMap ℂ (X →L[ℂ] X))
    have h := hN.neg.isUnit_add_left_of_commute hu
      (Algebra.commute_algebraMap_left w (-N)).symm
    simpa [sub_eq_add_neg] using h
  exact (Set.Nonempty.subset_singleton_iff (spectrum.nonempty N)).mp hsub

end General

/-! ### Proposition C1 -/

section Closure

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]

omit [CompleteSpace X] in
/-- A property holding near a norm limit of transitive operators holds for some transitive
operator. -/
theorem exists_isTransitive_of_mem_closure {A : X →L[ℂ] X}
    (hA : A ∈ closure {T : X →L[ℂ] X | IsTransitive T}) {P : (X →L[ℂ] X) → Prop}
    (hP : ∀ᶠ B in 𝓝 A, P B) : ∃ T : X →L[ℂ] X, IsTransitive T ∧ P T :=
  ((mem_closure_iff_frequently.mp hA).and_eventually hP).exists

theorem isConnected_spectrum_of_mem_closure (hX : ¬ FiniteDimensional ℂ X) {A : X →L[ℂ] X}
    (hA : A ∈ closure {T : X →L[ℂ] X | IsTransitive T}) : IsConnected (spectrum ℂ A) := by
  have := nontrivial_of_not_finiteDimensional hX
  refine ⟨spectrum.nonempty A, ?_⟩
  by_contra h
  obtain ⟨T, hT, hT'⟩ := exists_isTransitive_of_mem_closure hA
    (eventually_not_isPreconnected_spectrum h)
  exact hT' hT.isConnected_spectrum.isPreconnected

theorem isConnected_essentialSpectrum_of_mem_closure (hX : ¬ FiniteDimensional ℂ X)
    {A : X →L[ℂ] X} (hA : A ∈ closure {T : X →L[ℂ] X | IsTransitive T}) :
    IsConnected (essentialSpectrum A) := by
  refine ⟨essentialSpectrum_nonempty hX A, ?_⟩
  by_contra h
  obtain ⟨T, hT, hT'⟩ := exists_isTransitive_of_mem_closure hA
    (eventually_not_isPreconnected_essentialSpectrum h)
  exact hT' (hT.isConnected_essentialSpectrum hX).isPreconnected

theorem indexZeroAtSemiFredholmPoints_of_mem_closure (hX : ¬ FiniteDimensional ℂ X)
    {A : X →L[ℂ] X} (hA : A ∈ closure {T : X →L[ℂ] X | IsTransitive T}) :
    IndexZeroAtSemiFredholmPoints A := by
  intro z hcl hfin
  have hrank := one_lt_rank_of_not_finiteDimensional hX
  have htend : Tendsto (fun B : X →L[ℂ] X => B - algebraMap ℂ (X →L[ℂ] X) z) (𝓝 A)
      (𝓝 (A - algebraMap ℂ (X →L[ℂ] X) z)) := (continuous_sub_right _).tendsto A
  rcases lt_trichotomy
      (Module.rank ℂ (LinearMap.ker ((A - algebraMap ℂ (X →L[ℂ] X) z : X →L[ℂ] X) :
        X →ₗ[ℂ] X)))
      (Module.rank ℂ (X ⧸ (A - algebraMap ℂ (X →L[ℂ] X) z).range)) with hlt | heq | hgt
  · exfalso
    have hker : FiniteDimensional ℂ
        (LinearMap.ker ((A - algebraMap ℂ (X →L[ℂ] X) z : X →L[ℂ] X) : X →ₗ[ℂ] X)) := by
      rcases hfin with h | h
      · exact h
      · exact Module.rank_lt_aleph0_iff.mp (hlt.trans (Module.rank_lt_aleph0_iff.mpr h))
    obtain ⟨T, hT, hTcl, hTne⟩ := exists_isTransitive_of_mem_closure hA
      (htend.eventually (eventually_isClosed_range_ne_top hcl hker hlt))
    apply hTne
    have hdense : Dense ((T - algebraMap ℂ (X →L[ℂ] X) z).range : Set X) := by
      rw [LinearMap.coe_range]
      exact hT.denseRange_sub hrank z
    rw [← hTcl.submodule_topologicalClosure_eq]
    exact Submodule.dense_iff_topologicalClosure_eq_top.mp hdense
  · exact heq
  · exfalso
    have hcoker : FiniteDimensional ℂ (X ⧸ (A - algebraMap ℂ (X →L[ℂ] X) z).range) := by
      rcases hfin with h | h
      · exact Module.rank_lt_aleph0_iff.mp (hgt.trans (Module.rank_lt_aleph0_iff.mpr h))
      · exact h
    obtain ⟨T, hT, hTker⟩ := exists_isTransitive_of_mem_closure hA
      (htend.eventually (eventually_ker_ne_bot hcl hcoker hgt))
    exact hTker (LinearMap.ker_eq_bot.mpr (hT.injective_sub hrank z))

end Closure

/-- Proposition C1: on an infinite-dimensional complex Banach space, every norm limit of
transitive operators has connected spectrum and connected essential spectrum, and index zero at
every semi-Fredholm point. -/
theorem closure_transitive_subset_aux {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [CompleteSpace X] (hX : ¬ FiniteDimensional ℂ X) (A : X →L[ℂ] X)
    (hA : A ∈ closure {T : X →L[ℂ] X | IsTransitive T}) :
    IsConnected (spectrum ℂ A) ∧ IsConnected (essentialSpectrum A) ∧
      IndexZeroAtSemiFredholmPoints A :=
  ⟨isConnected_spectrum_of_mem_closure hX hA, isConnected_essentialSpectrum_of_mem_closure hX hA,
    indexZeroAtSemiFredholmPoints_of_mem_closure hX hA⟩

/-! ### Proposition C4 -/

section NowhereDense

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]

omit [CompleteSpace X] in
/-- `1 - f ⊗ y` is invertible when `f y ≠ 1`, with inverse `1 + (1 - f y)⁻¹ f ⊗ y`. -/
theorem isUnit_one_sub_smulRight (f : StrongDual ℂ X) (y : X) (h : f y ≠ 1) :
    IsUnit (1 - f.smulRight y : X →L[ℂ] X) := by
  have hc : (1 - f y) ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
  have hcc : (1 - f y)⁻¹ * (1 - f y) = 1 := inv_mul_cancel₀ hc
  refine isUnit_iff_exists.mpr ⟨1 + (1 - f y)⁻¹ • f.smulRight y, ?_, ?_⟩
  · ext x
    simp only [mul_apply_eq_comp, sub_apply, add_apply, one_apply_eq_self, smul_apply,
      ContinuousLinearMap.smulRight_apply, map_add, map_smul, smul_smul]
    linear_combination (norm := module) (f x) • hcc • y
  · ext x
    simp only [mul_apply_eq_comp, sub_apply, add_apply, one_apply_eq_self, smul_apply,
      ContinuousLinearMap.smulRight_apply, map_sub, map_smul, smul_smul]
    linear_combination (norm := module) (f x) • hcc • y

omit [CompleteSpace X] in
/-- A rank-one perturbation and the resolvent set: if `w ∉ σ(A)` and `f ((w - A)⁻¹ v) ≠ 1`,
then `w ∉ σ(A + f ⊗ v)`, since `w - A - f ⊗ v = (w - A) (1 - f ⊗ (w - A)⁻¹ v)`. -/
theorem notMem_spectrum_add_smulRight {A : X →L[ℂ] X} {w : ℂ} (hw : w ∉ spectrum ℂ A)
    (f : StrongDual ℂ X) (v : X) (hf : f (resolvent A w v) ≠ 1) :
    w ∉ spectrum ℂ (A + f.smulRight v) := by
  rw [spectrum.notMem_iff] at hw ⊢
  have hR : (algebraMap ℂ (X →L[ℂ] X) w - A) * resolvent A w = 1 :=
    Ring.mul_inverse_cancel _ hw
  have hRv : (algebraMap ℂ (X →L[ℂ] X) w - A) (resolvent A w v) = v := by
    have h := congrArg (fun S : X →L[ℂ] X => S v) hR
    simpa only [mul_apply_eq_comp, one_apply_eq_self] using h
  have hP : (algebraMap ℂ (X →L[ℂ] X) w - A) * f.smulRight (resolvent A w v) =
      f.smulRight v := by
    ext x
    rw [mul_apply_eq_comp, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.smulRight_apply, map_smul, hRv]
  have hfac : algebraMap ℂ (X →L[ℂ] X) w - (A + f.smulRight v) =
      (algebraMap ℂ (X →L[ℂ] X) w - A) * (1 - f.smulRight (resolvent A w v)) := by
    rw [mul_sub, mul_one, hP, sub_add_eq_sub_sub]
  rw [hfac]
  exact hw.mul (isUnit_one_sub_smulRight f _ hf)

/-- Every operator on an infinite-dimensional Banach space is a norm limit of operators with
disconnected spectrum. -/
theorem exists_norm_sub_lt_not_isPreconnected_spectrum (hX : ¬ FiniteDimensional ℂ X)
    (A : X →L[ℂ] X) {ε : ℝ} (hε : 0 < ε) :
    ∃ B : X →L[ℂ] X, ‖B - A‖ < ε ∧ ¬ IsPreconnected (spectrum ℂ B) := by
  have hnt : Nontrivial X := nontrivial_of_not_finiteDimensional hX
  -- `z₀ ∈ σ(A)` of maximal real part
  obtain ⟨z₀, hz₀σ, hz₀max⟩ := (spectrum.isCompact ℂ A).exists_isMaxOn (spectrum.nonempty A)
    Complex.continuous_re.continuousOn
  -- the open half-plane `U` to the right of `z₀` lies in the resolvent set of `A`
  set U : Set ℂ := {w | z₀.re < w.re} with hUdef
  have hUopen : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hUres : ∀ w ∈ U, w ∉ spectrum ℂ A := fun w hw hwσ =>
    absurd (hz₀max hwσ) (not_le.mpr hw)
  obtain ⟨t, ht, htε⟩ : ∃ t : ℝ, 0 < t ∧ 2 * t < ε := ⟨ε / 4, by positivity, by linarith⟩
  set z : ℂ := z₀ + t with hzdef
  have hzU : z ∈ U := by
    show z₀.re < (z₀ + t).re
    simp [ht]
  set M : X →L[ℂ] X := algebraMap ℂ (X →L[ℂ] X) z - A with hMdef
  have hM : IsUnit M := spectrum.notMem_iff.mp (hUres z hzU)
  -- an approximate eigenvector: `‖(z - A) u‖ < 2 t ‖u‖`, since `dist(z, σ(A)) ≤ t`
  obtain ⟨u, hu⟩ : ∃ u : X, ‖M u‖ < 2 * t * ‖u‖ := by
    by_contra! hlow
    set R : X →L[ℂ] X := Ring.inverse M with hRdef
    have hMR : ∀ x, M (R x) = x := fun x => by
      have h := congrArg (fun S : X →L[ℂ] X => S x) (Ring.mul_inverse_cancel M hM)
      simpa only [mul_apply_eq_comp, one_apply_eq_self] using h
    have hRle : ‖R‖ ≤ (2 * t)⁻¹ := by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
      have h1 := hlow (R x)
      rw [hMR x] at h1
      rw [inv_mul_eq_div, le_div_iff₀ (by positivity)]
      linarith
    have hR0 : R ≠ 0 := by
      intro h0
      have h := Ring.mul_inverse_cancel M hM
      rw [← hRdef, h0, mul_zero] at h
      exact zero_ne_one h
    have hRpos : 0 < ‖R‖ := norm_pos_iff.mpr hR0
    have hlt : ‖algebraMap ℂ (X →L[ℂ] X) (-(t : ℂ))‖ < ‖(↑hM.unit⁻¹ : X →L[ℂ] X)‖⁻¹ := by
      rw [norm_algebraMap', norm_neg, Complex.norm_real, Real.norm_of_nonneg ht.le,
        ← Ring.inverse_unit, IsUnit.unit_spec]
      calc t < 2 * t := by linarith
        _ = ((2 * t)⁻¹)⁻¹ := (inv_inv _).symm
        _ ≤ ‖R‖⁻¹ := inv_anti₀ hRpos hRle
    have hunit := (hM.unit.add _ hlt).isUnit
    rw [Units.val_add, IsUnit.unit_spec] at hunit
    apply spectrum.mem_iff.mp hz₀σ
    convert hunit using 1
    rw [hMdef, hzdef, map_add, map_neg]
    abel
  have hu0 : u ≠ 0 := by
    rintro rfl
    simp at hu
  have hupos : 0 < ‖u‖ := norm_pos_iff.mpr hu0
  -- a functional `f` with `f u = 1` and `‖f‖ = ‖u‖⁻¹`
  obtain ⟨g, hg1, hgu⟩ := exists_dual_vector ℂ u (norm_ne_zero_iff.mpr hu0)
  set f : StrongDual ℂ X := ((‖u‖ : ℂ)⁻¹) • g with hfdef
  have hgu' : g u = ((‖u‖ : ℝ) : ℂ) := hgu
  have hfu : f u = 1 := by
    rw [hfdef, smul_apply, hgu', smul_eq_mul, inv_mul_cancel₀]
    exact_mod_cast hupos.ne'
  have hfnorm : ‖f‖ = ‖u‖⁻¹ := by
    rw [hfdef, norm_smul, hg1, mul_one, norm_inv, Complex.norm_real, norm_norm]
  -- the rank-one perturbation `K = f ⊗ (z - A) u`
  set v := M u with hvdef
  set K : X →L[ℂ] X := f.smulRight v with hKdef
  have hKnorm : ‖K‖ < ε := by
    rw [hKdef, ContinuousLinearMap.norm_smulRight_apply, hfnorm]
    calc ‖u‖⁻¹ * ‖v‖ < ‖u‖⁻¹ * (2 * t * ‖u‖) := mul_lt_mul_of_pos_left hu (inv_pos.mpr hupos)
      _ = 2 * t := by field_simp
      _ < ε := htε
  have hKc : IsCompactOperator K := by
    have h := (isCompactOperator_of_locallyCompactSpace_dom f).clm_comp
      ((1 : ℂ →L[ℂ] ℂ).smulRight v)
    convert h using 1
    ext x
    simp [hKdef]
  set B := A + K with hBdef
  refine ⟨B, by rwa [hBdef, add_sub_cancel_left], ?_⟩
  -- `z` is an eigenvalue of `B`
  have hzB : z ∈ spectrum ℂ B := by
    rw [spectrum.mem_iff]
    intro hunit
    have hinj := (ContinuousLinearMap.isUnit_iff_bijective.mp hunit).1
    apply hu0
    apply hinj
    rw [map_zero]
    have hBM : algebraMap ℂ (X →L[ℂ] X) z - B = M - K := by
      rw [hBdef, hMdef]
      abel
    rw [hBM, sub_apply, hKdef, ContinuousLinearMap.smulRight_apply, hfu, one_smul, ← hvdef,
      sub_self]
  -- a point of the essential spectrum of `B`, which is not `z`
  obtain ⟨e, he⟩ := essentialSpectrum_nonempty hX A
  have heσB : e ∈ spectrum ℂ B := by
    apply essentialSpectrum_subset_spectrum B
    rw [hBdef, essentialSpectrum_add_of_isCompactOperator A hKc]
    exact he
  have hez : e ≠ z := by
    rintro rfl
    exact hUres _ hzU (essentialSpectrum_subset_spectrum A he)
  -- `φ w = f ((w - A)⁻¹ v) - 1` is holomorphic on `U`, vanishes at `z`, and is not
  -- identically zero there
  set L : (X →L[ℂ] X) →L[ℂ] ℂ := f.comp (ContinuousLinearMap.apply ℂ X v) with hLdef
  have hL : ∀ S : X →L[ℂ] X, L S = f (S v) := fun S => rfl
  set φ : ℂ → ℂ := fun w => L (resolvent A w) - 1 with hφdef
  have hφz : φ z = 0 := by
    have hRM : resolvent A z * M = 1 := Ring.inverse_mul_cancel M hM
    have h := congrArg (fun S : X →L[ℂ] X => S u) hRM
    simp only [mul_apply_eq_comp, one_apply_eq_self] at h
    simp only [hφdef, hL]
    rw [show resolvent A z v = u from h, hfu, sub_self]
  have hφan : AnalyticOnNhd ℂ φ U := by
    refine DifferentiableOn.analyticOnNhd (fun w hw => ?_) hUopen
    have hres : w ∈ resolventSet ℂ A :=
      spectrum.mem_resolventSet_iff.mpr (spectrum.notMem_iff.mp (hUres w hw))
    have h1 : DifferentiableAt ℂ (resolvent A) w :=
      (spectrum.hasDerivAt_resolvent_const_left hres).differentiableAt
    exact ((L.differentiableAt.comp w h1).sub_const 1).differentiableWithinAt
  have hφne : ∃ w ∈ U, φ w ≠ 0 := by
    have hlim : Tendsto φ (Bornology.cobounded ℂ) (𝓝 (-1)) := by
      have h := ((L.continuous.tendsto 0).comp (resolvent_tendsto_cobounded (𝕜 := ℂ) A)).sub_const 1
      rw [map_zero, zero_sub] at h
      exact h
    have hpath : Tendsto (fun s : ℝ => z + s) atTop (Bornology.cobounded ℂ) := by
      rw [← tendsto_norm_atTop_iff_cobounded]
      refine tendsto_atTop_mono (fun s => ?_)
        (tendsto_atTop_add_const_right _ (-‖z‖) tendsto_norm_atTop_atTop)
      have h1 : ‖(s : ℂ)‖ ≤ ‖z + s‖ + ‖z‖ := by
        calc ‖(s : ℂ)‖ = ‖(z + s) - z‖ := by rw [add_sub_cancel_left]
          _ ≤ ‖z + s‖ + ‖z‖ := norm_sub_le _ _
      rw [Complex.norm_real] at h1
      linarith
    obtain ⟨s, hs, hs0⟩ := (((hlim.comp hpath).eventually_ne
      (by norm_num : (-1 : ℂ) ≠ 0)).and (eventually_gt_atTop 0)).exists
    refine ⟨z + s, ?_, hs⟩
    show z₀.re < (z + s).re
    simp only [hzdef, Complex.add_re, Complex.ofReal_re]
    linarith
  -- so `z` is an isolated point of `σ(B)`
  have hiso : ∀ᶠ w in 𝓝[≠] z, w ∉ spectrum ℂ B := by
    have h1 : ∀ᶠ w in 𝓝[≠] z, φ w ≠ 0 := by
      refine Filter.not_frequently.mp fun hfreq => ?_
      obtain ⟨w₁, hw₁U, hw₁⟩ := hφne
      exact hw₁ (hφan.eqOn_zero_of_preconnected_of_frequently_eq_zero
        (convex_halfSpace_re_gt z₀.re).isPreconnected hzU hfreq hw₁U)
    have h2 : ∀ᶠ w in 𝓝[≠] z, w ∈ U := nhdsWithin_le_nhds (hUopen.mem_nhds hzU)
    filter_upwards [h1, h2] with w hw1 hw2
    refine notMem_spectrum_add_smulRight (hUres w hw2) f v fun h => hw1 ?_
    simp only [hφdef, hL, h, sub_self]
  -- an isolated point of a set with at least two points disconnects it
  intro hpre
  obtain ⟨V, hV, hVo, hzV⟩ := eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hiso)
  obtain ⟨w, hwσ, hwV, hwz⟩ := hpre V {z}ᶜ hVo isOpen_compl_singleton
    (fun w _ => by
      by_cases h : w = z
      · exact Or.inl (h ▸ hzV)
      · exact Or.inr h)
    ⟨z, hzB, hzV⟩ ⟨e, heσB, hez⟩
  exact hV w hwV hwz hwσ

end NowhereDense

/-- Proposition C4: on every infinite-dimensional complex Banach space the transitive operators
form a nowhere dense set of operators. -/
theorem transitive_nowhereDense_aux {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [CompleteSpace X] (hX : ¬ FiniteDimensional ℂ X) :
    IsNowhereDense {T : X →L[ℂ] X | IsTransitive T} := by
  rw [IsNowhereDense, Set.eq_empty_iff_forall_notMem]
  intro A hA
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hA
  obtain ⟨ε, hε, hball⟩ := hA
  obtain ⟨B, hBA, hB⟩ := exists_norm_sub_lt_not_isPreconnected_spectrum hX A hε
  have hBmem : B ∈ closure {T : X →L[ℂ] X | IsTransitive T} :=
    hball (by rwa [Metric.mem_ball, dist_eq_norm])
  exact hB (isConnected_spectrum_of_mem_closure hX hBmem).isPreconnected

/-! ### Theorem C2 -/

section Hilbert

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- By the theorem of Apostol–Foiaş–Voiculescu, a transitive quasinilpotent operator is a norm
limit of nilpotents. -/
theorem mem_closure_isNilpotent_of_isTransitive (hH : ¬ FiniteDimensional ℂ H)
    (hAFV : ClosureOfNilpotentsTheorem H) {T : H →L[ℂ] H} (hT : IsTransitive T)
    (hσ : spectrum ℂ T = {0}) : T ∈ closure {N : H →L[ℂ] H | IsNilpotent N} := by
  have hσe : essentialSpectrum T = {0} := (hT.essentialSpectrum_eq hH).trans hσ
  refine (hAFV T).mpr ⟨?_, ?_,
    hT.indexZeroAtSemiFredholmPoints (one_lt_rank_of_not_finiteDimensional hH), ?_⟩
  · rw [hσ]
    exact isConnected_singleton
  · rw [hσe]
    exact isConnected_singleton
  · rw [hσe]
    exact Set.mem_singleton 0

/-- By the theorem of Apostol–Herrero and Hilden's argument, every norm limit of nilpotents is a
norm limit of operators similar to a transitive quasinilpotent `Q`. -/
theorem closure_isNilpotent_subset_closure_similarityOrbit (hH : ¬ FiniteDimensional ℂ H)
    (hAH : UniversalQuasinilpotentTheorem H) {Q : H →L[ℂ] H} (hQ : spectrum ℂ Q = {0})
    (hQT : IsTransitive Q) :
    closure {N : H →L[ℂ] H | IsNilpotent N} ⊆ closure (similarityOrbit Q) := by
  have := nontrivial_of_not_finiteDimensional hH
  refine closure_minimal (fun N hN => ?_) isClosed_closure
  exact hAH Q hQ (fun j hj => not_isCompactOperator_pow_of_isTransitive hH hQ hQT hj) N
    (spectrum_eq_zero_of_isNilpotent hN)

/-- Conversely the operators similar to a transitive quasinilpotent `Q` are norm limits of
nilpotents. -/
theorem closure_similarityOrbit_subset_closure_isNilpotent (hH : ¬ FiniteDimensional ℂ H)
    (hAFV : ClosureOfNilpotentsTheorem H) {Q : H →L[ℂ] H} (hQ : spectrum ℂ Q = {0})
    (hQT : IsTransitive Q) :
    closure (similarityOrbit Q) ⊆ closure {N : H →L[ℂ] H | IsNilpotent N} := by
  refine closure_minimal ?_ isClosed_closure
  rintro _ ⟨V, rfl⟩
  exact mem_closure_isNilpotent_of_isTransitive hH hAFV (hQT.units_conj V)
    (by rw [spectrum.units_conjugate, hQ])

end Hilbert

/-- Theorem C2, relative to the two classical approximation theorems taken as hypotheses: on a
separable infinite-dimensional Hilbert space, for any transitive quasinilpotent `Q` and any
operator `A`, the following are equivalent: `A` is a norm limit of transitive operators; `A`
satisfies the conditions of Proposition C1; `A - z` is a norm limit of operators similar to `Q`
for every `z` in the essential spectrum of `A`; `A - z` is a norm limit of nilpotents for some
`z`. -/
theorem closure_transitive_hilbert_tfae_aux (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [TopologicalSpace.SeparableSpace H]
    (hH : ¬ FiniteDimensional ℂ H) (hAFV : ClosureOfNilpotentsTheorem H)
    (hAH : UniversalQuasinilpotentTheorem H) (Q : H →L[ℂ] H) (hQ : spectrum ℂ Q = {0})
    (hQT : IsTransitive Q) (A : H →L[ℂ] H) :
    [A ∈ closure {T : H →L[ℂ] H | IsTransitive T},
      IsConnected (spectrum ℂ A) ∧ IsConnected (essentialSpectrum A) ∧
        IndexZeroAtSemiFredholmPoints A,
      ∀ z ∈ essentialSpectrum A, A - algebraMap ℂ (H →L[ℂ] H) z ∈ closure (similarityOrbit Q),
      ∃ z : ℂ, A - algebraMap ℂ (H →L[ℂ] H) z ∈ closure {N : H →L[ℂ] H | IsNilpotent N}].TFAE := by
  have hNil := closure_isNilpotent_subset_closure_similarityOrbit hH hAH hQ hQT
  have hOrb := closure_similarityOrbit_subset_closure_isNilpotent hH hAFV hQ hQT
  tfae_have 1 → 2 := closure_transitive_subset_aux hH A
  tfae_have 2 → 3 := by
    rintro ⟨hσ, hσe, hind⟩ z hz
    apply hNil
    refine (hAFV _).mpr ⟨?_, ?_, hind.sub_algebraMap z, ?_⟩
    · rw [← spectrum.sub_singleton_eq, Set.sub_singleton]
      exact hσ.image _ (continuous_sub_right z).continuousOn
    · rw [essentialSpectrum_sub_algebraMap]
      exact hσe.image _ (continuous_sub_right z).continuousOn
    · rw [mem_essentialSpectrum_sub_algebraMap_iff, add_zero]
      exact hz
  tfae_have 3 → 4 := by
    intro h
    obtain ⟨z, hz⟩ := essentialSpectrum_nonempty hH A
    exact ⟨z, hOrb (h z hz)⟩
  tfae_have 4 → 1 := by
    rintro ⟨z, hz⟩
    have h1 := hNil hz
    have h2 : (fun B : H →L[ℂ] H => B + algebraMap ℂ (H →L[ℂ] H) z)
        (A - algebraMap ℂ (H →L[ℂ] H) z) ∈ closure {T : H →L[ℂ] H | IsTransitive T} := by
      refine map_mem_closure (f := fun B : H →L[ℂ] H => B + algebraMap ℂ (H →L[ℂ] H) z)
        (continuous_id.add continuous_const) h1 ?_
      rintro _ ⟨V, rfl⟩
      have h := (isTransitive_sub_algebraMap_iff _ (-z)).mpr (hQT.units_conj V)
      simpa [sub_neg_eq_add] using h
    simpa using h2
  tfae_finish

end TransitiveOperators
