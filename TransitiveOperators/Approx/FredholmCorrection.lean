module

public import TransitiveOperators.Approx.LeftEssential
public import TransitiveOperators.Approx.ReducingKernel

/-!
# Finite-rank corrections of Fredholm operators

An index-zero Fredholm operator is the orthogonal direct sum of an isomorphism and zero
between two finite-dimensional defect spaces of equal dimension. Replacing the zero
block by a small multiple of an isomorphism makes the full operator invertible.

A rank-one perturbation nonzero on the kernel and with output outside the range cuts
out a hyperplane of the kernel. This is the pointwise dimension-reduction step in the
proof of AFV II, Lemma 2.5.
-/

@[expose] public section

noncomputable section

open Filter Topology LinearMap.FiniteRangeSetoid
open scoped InnerProductSpace

namespace TransitiveOperators

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

section SinglePoint

variable [CompleteSpace H]

/-- A Hilbert space operator with closed range and equal finite defect numbers can be
made invertible by an arbitrarily small perturbation of finite rank. -/
theorem exists_finiteRank_add_isUnit_of_finrank_ker_eq_coker_with_rank
    (A : H →L[ℂ] H) (hcl : IsClosed (A.range : Set H))
    (hker : FiniteDimensional ℂ A.ker)
    (hcoker : FiniteDimensional ℂ (H ⧸ A.range))
    (hdim : Module.finrank ℂ A.ker = Module.finrank ℂ (H ⧸ A.range))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ K : H →L[ℂ] H, FiniteDimensional ℂ K.range ∧
      Module.finrank ℂ K.range = Module.finrank ℂ A.ker ∧ ‖K‖ < ε ∧ IsUnit (A + K) := by
  let N := A.ker
  let R := A.range
  let : FiniteDimensional ℂ N := hker
  let : FiniteDimensional ℂ (H ⧸ R) := hcoker
  let : CompleteSpace R := hcl.completeSpace_coe
  let ec := Submodule.quotientEquivOfIsCompl R Rᗮ R.isCompl_orthogonal
  let : FiniteDimensional ℂ Rᗮ := ec.finiteDimensional
  let e : N ≃L[ℂ] Rᗮ := ContinuousLinearEquiv.ofFinrankEq (hdim.trans ec.finrank_eq)
  let F : H →L[ℂ] H :=
    Rᗮ.subtypeL.comp ((e : N →L[ℂ] Rᗮ).comp N.orthogonalProjectionOnto)
  let t : ℝ := ε / (‖F‖ + 1)
  have ht : 0 < t := div_pos hε (by positivity)
  have ht0 : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  let K : H →L[ℂ] H := (t : ℂ) • F
  have hK_apply (x : H) : K x = (t : ℂ) • (e (N.orthogonalProjectionOnto x) : H) := rfl
  have hK_mem (x : H) : K x ∈ Rᗮ := by
    rw [hK_apply]
    exact Rᗮ.smul_mem _ (e (N.orthogonalProjectionOnto x)).2
  have hK_range : K.range ≤ Rᗮ := by
    rintro _ ⟨x, rfl⟩
    exact hK_mem x
  have hK_norm : ‖K‖ < ε := by
    rw [show K = (t : ℂ) • F from rfl, norm_smul, Complex.norm_real,
      Real.norm_of_nonneg ht.le]
    change ε / (‖F‖ + 1) * ‖F‖ < ε
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith only [hε]
  have hK_range_eq : K.range = Rᗮ := by
    refine le_antisymm hK_range ?_
    intro y hy
    let x := e.symm ((t : ℂ)⁻¹ • (⟨y, hy⟩ : Rᗮ))
    refine ⟨(x : H), ?_⟩
    change K (x : H) = y
    rw [hK_apply, N.orthogonalProjectionOnto_mem_subspace_eq_self]
    change (t : ℂ) • (e (e.symm ((t : ℂ)⁻¹ • (⟨y, hy⟩ : Rᗮ))) : H) = y
    rw [e.apply_symm_apply]
    change (t : ℂ) • ((t : ℂ)⁻¹ • y) = y
    rw [smul_smul, mul_inv_cancel₀ ht0, one_smul]
  have hKrank : Module.finrank ℂ K.range = Module.finrank ℂ A.ker := by
    rw [hK_range_eq]
    exact e.toLinearEquiv.finrank_eq.symm
  refine ⟨K, Submodule.finiteDimensional_of_le hK_range, hKrank, hK_norm,
    ContinuousLinearMap.isUnit_iff_bijective.mpr ⟨?_, ?_⟩⟩
  · rw [← (A + K).coe_coe, ← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    have hx' : A x + K x = 0 := hx
    have hAx : A x = -K x := eq_neg_of_add_eq_zero_left hx'
    have hAx0 : A x = 0 :=
      Submodule.disjoint_def.mp R.isCompl_orthogonal.disjoint _ (LinearMap.mem_range_self _ x)
        (hAx ▸ neg_mem (hK_mem x))
    have hxN : x ∈ N := hAx0
    have hK0 : K x = 0 := by simpa [hAx0] using hx'
    have he0 : e ⟨x, hxN⟩ = 0 := by
      rw [hK_apply, N.orthogonalProjectionOnto_mem_subspace_eq_self ⟨x, hxN⟩,
        smul_eq_zero] at hK0
      exact Subtype.ext (hK0.resolve_left ht0)
    exact congrArg Subtype.val (e.injective (he0.trans e.map_zero.symm))
  · obtain ⟨B, _, hB⟩ := exists_pseudoInverse hcl
    intro y
    let x := Nᗮ.starProjection (B y)
    let Dy : Rᗮ := ⟨y - A (B y), hB y⟩
    let k : N := e.symm ((t : ℂ)⁻¹ • Dy)
    have hAx : A x = A (B y) := by
      change A (Nᗮ.starProjection (B y)) = _
      have hN0 : A (N.starProjection (B y)) = 0 := N.starProjection_apply_mem (B y)
      rw [Submodule.starProjection_orthogonal_val, map_sub, hN0, sub_zero]
    have hKx : K x = 0 := by
      rw [hK_apply, Submodule.orthogonalProjectionOnto_apply_of_mem_orthogonal
        (Nᗮ.starProjection_apply_mem (B y)), map_zero]
      simp
    have hAk : A (k : H) = 0 := k.2
    have hKk : K (k : H) = y - A (B y) := by
      rw [hK_apply, N.orthogonalProjectionOnto_mem_subspace_eq_self k]
      change (t : ℂ) • (e (e.symm ((t : ℂ)⁻¹ • Dy)) : H) = _
      rw [e.apply_symm_apply]
      change (t : ℂ) • ((t : ℂ)⁻¹ • (y - A (B y))) = _
      rw [smul_smul, mul_inv_cancel₀ ht0, one_smul]
    refine ⟨x + k, ?_⟩
    change A (x + k) + K (x + k) = y
    rw [map_add, map_add, hAx, hAk, hKx, hKk]
    abel

/-- Arbitrarily small finite-rank perturbations make an index-zero Fredholm operator
invertible. -/
theorem exists_finiteRank_add_isUnit_of_finrank_ker_eq_coker
    (A : H →L[ℂ] H) (hcl : IsClosed (A.range : Set H))
    (hker : FiniteDimensional ℂ A.ker)
    (hcoker : FiniteDimensional ℂ (H ⧸ A.range))
    (hdim : Module.finrank ℂ A.ker = Module.finrank ℂ (H ⧸ A.range))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ K : H →L[ℂ] H, FiniteDimensional ℂ K.range ∧ ‖K‖ < ε ∧ IsUnit (A + K) := by
  obtain ⟨K, hK, -, hnorm, hunit⟩ :=
    exists_finiteRank_add_isUnit_of_finrank_ker_eq_coker_with_rank A hcl hker hcoker hdim hε
  exact ⟨K, hK, hnorm, hunit⟩

omit [CompleteSpace H] in
private theorem hasFiniteRange_of_range_le {A : H →L[ℂ] H} {P : Submodule ℂ H}
    [FiniteDimensional ℂ P] (h : A.range ≤ P) : A.toLinearMap.HasFiniteRange := by
  let : FiniteDimensional ℂ A.range := Submodule.finiteDimensional_of_le h
  exact Submodule.FG.of_finite

/-- Closed range and finite defect numbers imply the Hilbert space Fredholm property. -/
theorem isFredholm_of_closedRange_finiteDefect (A : H →L[ℂ] H)
    (hcl : IsClosed (A.range : Set H)) [FiniteDimensional ℂ A.ker]
    [FiniteDimensional ℂ (H ⧸ A.range)] : A.IsFredholm := by
  let : CompleteSpace A.range := hcl.completeSpace_coe
  let : FiniteDimensional ℂ A.rangeᗮ :=
    (Submodule.quotientEquivOfIsCompl _ _ A.range.isCompl_orthogonal).finiteDimensional
  obtain ⟨B, hBA, hAB⟩ := exists_pseudoInverse hcl
  apply ContinuousLinearMap.IsFredholm.of_isQuasiInverse (v := B)
  change (B.toLinearMap ∘ₗ A.toLinearMap ≈ LinearMap.id) ∧
    (A.toLinearMap ∘ₗ B.toLinearMap ≈ LinearMap.id)
  rw [equiv_iff_hasFiniteRange, equiv_iff_hasFiniteRange]
  constructor
  · have he : B.toLinearMap ∘ₗ A.toLinearMap - LinearMap.id = (B * A - 1).toLinearMap := by
      ext x
      rfl
    rw [he]
    apply hasFiniteRange_of_range_le (A := B * A - 1) (P := A.ker)
    rintro _ ⟨x, rfl⟩
    change B (A x) - x ∈ A.ker
    rw [← neg_sub]
    exact neg_mem (hBA x)
  · have he : A.toLinearMap ∘ₗ B.toLinearMap - LinearMap.id = (A * B - 1).toLinearMap := by
      ext x
      rfl
    rw [he]
    apply hasFiniteRange_of_range_le (A := A * B - 1) (P := A.rangeᗮ)
    rintro _ ⟨x, rfl⟩
    change A (B x) - x ∈ A.rangeᗮ
    rw [← neg_sub]
    exact neg_mem (hAB x)

/-- A point in the complement of the essential spectrum is Fredholm. -/
theorem isFredholm_sub_of_notMem_essentialSpectrum {T : H →L[ℂ] H} {z : ℂ}
    (hz : z ∉ essentialSpectrum T) :
    (T - algebraMap ℂ (H →L[ℂ] H) z).IsFredholm := by
  let A : H →L[ℂ] H := T - algebraMap ℂ (H →L[ℂ] H) z
  have hcl : IsClosed (A.range : Set H) := isClosed_range_of_not_mem_essentialSpectrum hz
  let : FiniteDimensional ℂ A.ker := finiteDimensional_ker_sub_of_notMem_leftEssentialSpectrum
    (fun hz' ↦ hz (leftEssentialSpectrum_subset_essentialSpectrum T hz'))
  let : FiniteDimensional ℂ (H ⧸ A.range) :=
    finiteDimensional_coker_sub_of_notMem_rightEssentialSpectrum
      (fun hz' ↦ hz (rightEssentialSpectrum_subset_essentialSpectrum T hz'))
  exact isFredholm_of_closedRange_finiteDefect A hcl

omit [CompleteSpace H] in
/-- A finite-rank perturbation preserves the index of a Fredholm operator. Both
operators have the same restriction to the finite-codimensional kernel of the perturbation. -/
theorem fredholm_index_add_hasFiniteRange {A K : H →L[ℂ] H} (hA : A.IsFredholm)
    (hK : K.toLinearMap.HasFiniteRange) : (A + K).index = A.index := by
  have hAK := hA.add_hasFiniteRange hK
  let : K.ker.CoFG := hK.cofg_ker
  have hi := Submodule.isFredholm_subtypeL K.isClosed_ker
  have hcomp : (A + K).comp K.ker.subtypeL = A.comp K.ker.subtypeL := by
    ext x
    have hx : K (x : H) = 0 := x.2
    simp [hx]
  have h1 := hAK.index_comp hi
  have h2 := hA.index_comp hi
  change ((A + K).comp K.ker.subtypeL).index = _ at h1
  change (A.comp K.ker.subtypeL).index = _ at h2
  rw [hcomp, h2] at h1
  exact (add_right_cancel h1).symm

private theorem exists_finiteRank_add_isUnit_of_index_eq_zero {A : H →L[ℂ] H}
    (hA : A.IsFredholm) (hidx : A.index = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : H →L[ℂ] H, K.toLinearMap.HasFiniteRange ∧ ‖K‖ < ε ∧ IsUnit (A + K) := by
  have hdim : Module.finrank ℂ A.ker = Module.finrank ℂ (H ⧸ A.range) := by
    rw [LinearMap.index_eq_finrank_sub] at hidx
    omega
  obtain ⟨K, hK, hn, hu⟩ :=
    exists_finiteRank_add_isUnit_of_finrank_ker_eq_coker A hA.isClosed_range
      hA.finite_ker hA.finite_coker hdim hε
  exact ⟨K, @Submodule.FG.of_finite _ _ _ _ _ _ hK, hn, hu⟩

/-- Under the semi-Fredholm index condition, any point outside the essential spectrum can
be removed from the spectrum by an arbitrarily small finite-rank perturbation. -/
theorem exists_finiteRank_notMem_spectrum_add_of_notMem_essentialSpectrum
    {T : H →L[ℂ] H} {z : ℂ} (hz : z ∉ essentialSpectrum T)
    (hindex : IndexZeroAtSemiFredholmPoints T) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : H →L[ℂ] H, FiniteDimensional ℂ K.range ∧ ‖K‖ < ε ∧ z ∉ spectrum ℂ (T + K) := by
  let A : H →L[ℂ] H := T - algebraMap ℂ (H →L[ℂ] H) z
  have hcl : IsClosed (A.range : Set H) := isClosed_range_of_not_mem_essentialSpectrum hz
  let : FiniteDimensional ℂ A.ker := finiteDimensional_ker_sub_of_notMem_leftEssentialSpectrum
    (fun hz' ↦ hz (leftEssentialSpectrum_subset_essentialSpectrum T hz'))
  let : FiniteDimensional ℂ (H ⧸ A.range) := finiteDimensional_coker_sub_of_notMem_rightEssentialSpectrum
    (fun hz' ↦ hz (rightEssentialSpectrum_subset_essentialSpectrum T hz'))
  have hdimRank : Module.rank ℂ A.ker = Module.rank ℂ (H ⧸ A.range) :=
    hindex z hcl (.inl inferInstance)
  have hdim : Module.finrank ℂ A.ker = Module.finrank ℂ (H ⧸ A.range) := by
    rw [← Nat.cast_inj (R := Cardinal), Module.finrank_eq_rank, Module.finrank_eq_rank]
    exact hdimRank
  obtain ⟨K, hKfin, hKnorm, hKunit⟩ :=
    exists_finiteRank_add_isUnit_of_finrank_ker_eq_coker A hcl inferInstance inferInstance hdim hε
  refine ⟨K, hKfin, hKnorm, spectrum.notMem_iff.mpr (IsUnit.sub_iff.mp ?_)⟩
  convert hKunit using 1
  dsimp [A]
  abel


/-- Any finite set of points outside the essential spectrum can be moved to the resolvent
by one arbitrarily small finite-rank perturbation. -/
theorem exists_finiteRank_avoid_finset_spectrum {T : H →L[ℂ] H}
    (hindex : IndexZeroAtSemiFredholmPoints T) (s : Finset ℂ)
    (hs : ∀ z ∈ s, z ∉ essentialSpectrum T) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : H →L[ℂ] H, K.toLinearMap.HasFiniteRange ∧ ‖K‖ < ε ∧
      ∀ z ∈ s, z ∉ spectrum ℂ (T + K) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp, by simpa using hε, by simp⟩
  | insert z s hzs ih =>
    obtain ⟨K, hK, hKε, hKs⟩ := ih (fun w hw ↦ hs w (Finset.mem_insert_of_mem hw))
    let A : H →L[ℂ] H := T - algebraMap ℂ (H →L[ℂ] H) z
    have hA : A.IsFredholm := isFredholm_sub_of_notMem_essentialSpectrum (hs z (by simp))
    have hr := hindex z hA.isClosed_range (.inl hA.finite_ker)
    let : FiniteDimensional ℂ A.ker := hA.finite_ker
    let : FiniteDimensional ℂ (H ⧸ A.range) := hA.finite_coker
    have hn : Module.finrank ℂ A.ker = Module.finrank ℂ (H ⧸ A.range) := by
      rw [← Nat.cast_inj (R := Cardinal), Module.finrank_eq_rank, Module.finrank_eq_rank]
      exact hr
    have hidx : A.index = 0 := by
      rw [LinearMap.index_eq_finrank_sub]
      rw [hn, sub_self]
    have hidx' := (fredholm_index_add_hasFiniteRange hA hK).trans hidx
    have hprev : ∀ᶠ J : H →L[ℂ] H in 𝓝 0,
        ∀ w ∈ s, IsUnit (T + K + J - algebraMap ℂ (H →L[ℂ] H) w) := by
      apply (eventually_all_finset s).mpr
      intro w hw
      have hu := IsUnit.sub_iff.mpr (spectrum.notMem_iff.mp (hKs w hw))
      have hc : Continuous (fun J : H →L[ℂ] H ↦ T + K + J - algebraMap ℂ (H →L[ℂ] H) w) := by
        fun_prop
      exact hc.continuousAt.eventually
        (Units.isOpen.mem_nhds (show IsUnit (T + K + 0 - algebraMap ℂ (H →L[ℂ] H) w) by
          simpa using hu))
    obtain ⟨δ, hδ, hδb⟩ := Metric.mem_nhds_iff.mp hprev
    obtain ⟨J, hJ, hJnorm, hJunit⟩ :=
      exists_finiteRank_add_isUnit_of_index_eq_zero (hA.add_hasFiniteRange hK) hidx'
        (lt_min hδ (sub_pos.mpr hKε))
    refine ⟨K + J, hK.add hJ, ?_, ?_⟩
    · exact (norm_add_le _ _).trans_lt (by linarith [lt_of_lt_of_le hJnorm (min_le_right _ _)])
    · intro w hw
      apply spectrum.notMem_iff.mpr
      apply IsUnit.sub_iff.mp
      rcases Finset.mem_insert.mp hw with rfl | hws
      · convert hJunit using 1
        dsimp [A]
        abel
      · rw [← add_assoc]
        exact hδb (by simpa using lt_of_lt_of_le hJnorm (min_le_left _ _)) w hws

end SinglePoint

/-- If the range of a rank-one perturbation is transverse to the range of `A`,
its contribution can be separated in a kernel equation. -/
theorem ker_add_smul_rankOne_of_notMem_range {A : H →L[ℂ] H} {u v : H}
    (hu : u ∉ A.range) {t : ℂ} (ht : t ≠ 0) :
    (A + t • InnerProductSpace.rankOne ℂ u v).ker =
      A.ker ⊓ (innerSL ℂ v).ker := by
  ext x
  simp only [LinearMap.mem_ker, Submodule.mem_inf, ContinuousLinearMap.coe_coe,
    add_apply, smul_apply,
    InnerProductSpace.rankOne_apply]
  constructor
  · intro hx
    have hh : ⟪v, x⟫_ℂ = 0 := by
      by_contra h
      have hne : t * ⟪v, x⟫_ℂ ≠ 0 := mul_ne_zero ht h
      apply hu
      refine ⟨-(t * ⟪v, x⟫_ℂ)⁻¹ • x, ?_⟩
      change A (-(t * ⟪v, x⟫_ℂ)⁻¹ • x) = u
      rw [map_smul, show A x = -(t • (⟪v, x⟫_ℂ • u)) by
        exact eq_neg_of_add_eq_zero_left hx, smul_smul, smul_neg, neg_smul, neg_neg, smul_smul,
        inv_mul_cancel₀ hne, one_smul]
    exact ⟨by simpa [hh] using hx, hh⟩
  · rintro ⟨hA, hv⟩
    change ⟪v, x⟫_ℂ = 0 at hv
    simp [hA, hv]

/-- A transverse rank-one perturbation removes exactly one kernel dimension. -/
theorem finrank_ker_add_smul_rankOne_succ_eq {A : H →L[ℂ] H}
    [FiniteDimensional ℂ A.ker] {u v : H} (hu : u ∉ A.range)
    (hv : ∃ x ∈ A.ker, ⟪v, x⟫_ℂ ≠ 0) {t : ℂ} (ht : t ≠ 0) :
    Module.finrank ℂ (A + t • InnerProductSpace.rankOne ℂ u v).ker + 1 =
      Module.finrank ℂ A.ker := by
  let L := (innerSL ℂ v).toLinearMap.domRestrict A.ker
  have hL : Function.Surjective L := by
    obtain ⟨x, hx, hx0⟩ := hv
    intro z
    refine ⟨(z / ⟪v, x⟫_ℂ) • ⟨x, hx⟩, ?_⟩
    change ⟪v, (z / ⟪v, x⟫_ℂ) • x⟫_ℂ = z
    rw [inner_smul_right, div_mul_cancel₀ _ hx0]
  have hD : Submodule.map A.ker.subtype L.ker = A.ker ⊓ (innerSL ℂ v).ker := by
    rw [show L.ker = Submodule.comap A.ker.subtype (innerSL ℂ v).ker from rfl,
      Submodule.map_comap_subtype]
  have hK : Module.finrank ℂ ↥(A.ker ⊓ (innerSL ℂ v).ker) = Module.finrank ℂ L.ker := by
    rw [← hD, Submodule.finrank_map_subtype_eq]
  rw [ker_add_smul_rankOne_of_notMem_range hu ht, hK]
  have hr := L.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hL, finrank_top, Module.finrank_self] at hr
  exact (Nat.add_comm _ _).trans hr

open scoped ComplexConjugate in
/-- If the input and output meet the two defect spaces, the same rank-one
perturbation removes exactly one cokernel dimension. -/
theorem finrank_adjoint_ker_add_smul_rankOne_succ_eq [CompleteSpace H]
    {A : H →L[ℂ] H} [FiniteDimensional ℂ A.adjoint.ker] {u v : H}
    (hv : v ∉ A.adjoint.range) (hu : ∃ y ∈ A.adjoint.ker, ⟪u, y⟫_ℂ ≠ 0)
    {t : ℂ} (ht : t ≠ 0) :
    Module.finrank ℂ ((A + t • InnerProductSpace.rankOne ℂ u v).adjoint).ker + 1 =
      Module.finrank ℂ A.adjoint.ker := by
  have he : (A + t • InnerProductSpace.rankOne ℂ u v).adjoint =
      A.adjoint + (star t) • InnerProductSpace.rankOne ℂ v u := by
    rw [map_add, map_smulₛₗ, InnerProductSpace.adjoint_rankOne]
    rfl
  rw [he]
  exact finrank_ker_add_smul_rankOne_succ_eq hv hu (by simpa using ht)

end TransitiveOperators
