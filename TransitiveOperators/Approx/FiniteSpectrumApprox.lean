module

public import TransitiveOperators.Approx.AlgebraicApprox
public import TransitiveOperators.Approx.FredholmStableRange
public import TransitiveOperators.Approx.Quasinilpotent
public import TransitiveOperators.Basic.Spectrum
public import TransitiveOperators.Riesz.Projection
public import Mathlib.Analysis.Normed.Operator.Prod
public import Mathlib.RingTheory.IntegralClosure.Algebra.Basic

/-!
# Approximation of finite-spectrum operators by algebraic operators

An isolated spectral point splits off a closed invariant summand by a Riesz idempotent.
On the summand, subtracting the isolated scalar reduces to quasinilpotent approximation.
-/

@[expose] public section

noncomputable section

open ContinuousLinearMap Set Topology

namespace TransitiveOperators

open Riesz

universe u

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in
/-- A right and left inverse up to a projection restricts to an inverse on its range. -/
theorem notMem_spectrum_restrict_of_mul_eq_projection
    {T P U : H →L[ℂ] H} {M : Submodule ℂ H} (hTM : MapsTo T M M)
    (hP : ∀ x, P x ∈ M) (hPM : ∀ x ∈ M, P x = x)
    {z : ℂ} (hPT : Commute P T) (hU : Commute (algebraMap ℂ (H →L[ℂ] H) z - T) U)
    (hPU : (algebraMap ℂ (H →L[ℂ] H) z - T) * U = P) :
    z ∉ spectrum ℂ (T.restrict hTM) := by
  let A := algebraMap ℂ (H →L[ℂ] H) z - T
  let V := (P * U).restrict (show MapsTo (P * U) M M from fun x _ ↦ hP (U x))
  let B := algebraMap ℂ (M →L[ℂ] M) z - T.restrict hTM
  have hPA : Commute P A := (Algebra.commute_algebraMap_left z P).symm.sub_right hPT
  have hP2 : P * P = P := ContinuousLinearMap.ext fun x ↦ hPM (P x) (hP x)
  have hAV : A * (P * U) = P := by rw [← mul_assoc, ← hPA.eq, mul_assoc, hPU, hP2]
  have hVA : (P * U) * A = P := by rw [mul_assoc, ← hU.eq, hPU, hP2]
  have hBV : B * V = 1 := by
    apply ContinuousLinearMap.ext
    intro x
    apply Subtype.ext
    change ((B (V x) : M) : H) = (x : H)
    simp only [B, sub_apply, ContinuousLinearMap.algebraMap_apply, Submodule.coe_sub,
      Submodule.coe_smul, V]
    exact (congrArg (fun C : H →L[ℂ] H ↦ C x) hAV).trans (hPM x x.property)
  have hVB : V * B = 1 := by
    apply ContinuousLinearMap.ext
    intro x
    apply Subtype.ext
    change ((V (B x) : M) : H) = (x : H)
    simp only [V, B, sub_apply, ContinuousLinearMap.algebraMap_apply]
    exact (congrArg (fun C : H →L[ℂ] H ↦ C x) hVA).trans (hPM x x.property)
  exact spectrum.notMem_iff.mpr (show IsUnit B from ⟨⟨B, V, hBV, hVB⟩, rfl⟩)

/-- A commuting idempotent splits a spectrum covered by two disjoint compact sets into
restrictions whose spectra lie in the respective sets. -/
theorem exists_spectral_split_of_disjoint_compacts (T : H →L[ℂ] H) {S₁ S₂ : Set ℂ}
    (h₁ : IsCompact S₁) (h₂ : IsCompact S₂) (hdis : Disjoint S₁ S₂)
    (hσ : spectrum ℂ T ⊆ S₁ ∪ S₂) :
    ∃ (P : H →L[ℂ] H) (_ : IsIdempotentElem P)
      (hR : MapsTo T P.range P.range) (hK : MapsTo T P.ker P.ker),
      spectrum ℂ (T.restrict hR) ⊆ S₁ ∧ spectrum ℂ (T.restrict hK) ⊆ S₂ := by
  classical
  obtain ⟨ε, hε, hεS⟩ := h₁.exists_thickening_subset_open h₂.isClosed.isOpen_compl
    hdis.subset_compl_right
  let g : Grid := ⟨ε / 10, 0⟩
  have hd : 0 < g.δ := by change 0 < ε / 10; positivity
  obtain ⟨F, hF⟩ := g.exists_region hd h₁.isBounded
  let Q := Grid.nbhd F
  let Q' := Grid.nbhd Q
  have hnot₂ (q) (hq : q ∈ Q') {z} (hz : z ∈ g.square q) : z ∉ S₂ := by
    obtain ⟨p, hp, hqp₁, hqp₂⟩ := Grid.mem_nbhd.mp hq
    have hpc : g.corner p ∈ g.square p := by
      rw [g.mem_square_iff hd]
      simp only [Grid.corner, le_refl, true_and]
      exact ⟨(g.x_le_x_iff hd).mpr (by omega), (g.y_le_y_iff hd).mpr (by omega)⟩
    obtain ⟨y, hy, hyD⟩ := g.exists_dist_le_of_mem_nbhd hd hF hp hpc
    have hzD := g.dist_le_of_mem_square hd hz hpc
      (by rwa [abs_sub_comm]) (by rwa [abs_sub_comm])
    apply hεS
    refine Metric.mem_thickening_iff.mpr ⟨y, hy, ?_⟩
    have h := dist_triangle z (g.corner p) y
    change dist z (g.corner p) ≤ 4 * (ε / 10) at hzD
    change dist (g.corner p) y ≤ 4 * (ε / 10) at hyD
    linarith
  have hQ' (q) (hq : q ∈ Q') {z} (hz : z ∈ g.square q) (hzσ : z ∈ spectrum ℂ T) : z ∈ S₁ :=
    (hσ hzσ).resolve_right (hnot₂ q hq hz)
  have hS (z) (hz : z ∈ S₁) : ∃ p ∈ F, z ∈ g.square p := by
    obtain ⟨p, hp, -⟩ := g.exists_isInner_add hd z
    exact ⟨p, (hF p).mpr ⟨z, hp, hz⟩, hp⟩
  have hb (z) (hz : z ∈ g.bdrySet Q) : z ∉ spectrum ℂ T := by
    intro hzσ
    obtain ⟨q, hq, hzq, -⟩ := g.exists_of_mem_bdrySet hz
    obtain ⟨p, hp, hzp⟩ := hS _ (hQ' q (Grid.subset_nbhd Q hq) hzq hzσ)
    exact g.notMem_bdrySet_nbhd hd hp hzp hz
  have hb' (z) (hz : z ∈ g.bdrySet Q') : z ∉ spectrum ℂ T := by
    intro hzσ
    obtain ⟨q, hq, hzq, -⟩ := g.exists_of_mem_bdrySet hz
    obtain ⟨p, hp, hzp⟩ := hS _ (hQ' q hq hzq hzσ)
    exact g.notMem_bdrySet_nbhd hd (Grid.subset_nbhd F hp) hzp hz
  let P := g.riesz Q T
  have hP : IsIdempotentElem P :=
    g.isIdempotentElem_riesz hd (Grid.subset_nbhd Q) hb hb'
      (fun p hp hpn z hz hzσ ↦ hpn (Grid.subset_nbhd F ((hF p).mpr ⟨z, hz, hQ' p hp hz hzσ⟩)))
      (fun _ hp _ hz ↦ g.notMem_bdrySet_nbhd hd hp hz)
      (fun p hp p' h₁ h₂ ↦ Grid.mem_nbhd.mpr ⟨p, hp, h₁, h₂⟩)
  have hc : Commute P T := Grid.commute_riesz hb
  have hPc : Commute (1 - P) T := (Commute.one_left T).sub_left hc
  obtain ⟨hR, hK⟩ := hP.commute_iff.mp hc
  change MapsTo T P.range P.range at hR
  change MapsTo T P.ker P.ker at hK
  have hPr (x : H) : P x ∈ P.range := ⟨x, rfl⟩
  have hPr' (x : H) (hx : x ∈ P.range) : P x = x := by
    obtain ⟨y, rfl⟩ := hx
    exact congrArg (fun C : H →L[ℂ] H ↦ C y) hP.eq
  have hPk (x : H) : (1 - P) x ∈ P.ker := by
    change P (x - P x) = 0
    rw [map_sub, hPr' _ (hPr x), sub_self]
  have hPk' (x : H) (hx : x ∈ P.ker) : (1 - P) x = x := by
    change P x = 0 at hx
    change x - P x = x
    rw [hx, sub_zero]
  let A (z : ℂ) := algebraMap ℂ (H →L[ℂ] H) z - T
  have hres (z : ℂ) (hz : z ∉ spectrum ℂ T) (D : H →L[ℂ] H) (hD : Commute D T) :
      Commute (A z) (D * resolvent T z) ∧ A z * (D * resolvent T z) = D := by
    have hDA : Commute D (A z) := (Algebra.commute_algebraMap_left z D).symm.sub_right hD
    refine ⟨hDA.symm.mul_right (commute_ringInverse (Commute.refl (A z))), ?_⟩
    rw [← mul_assoc, ← hDA.eq, mul_assoc]
    change D * ((algebraMap ℂ (H →L[ℂ] H) z - T) *
      Ring.inverse (algebraMap ℂ (H →L[ℂ] H) z - T)) = D
    rw [Ring.mul_inverse_cancel _ (spectrum.notMem_iff.mp hz), mul_one]
  let J (z : ℂ) := (2 * Real.pi * Complex.I)⁻¹ •
    g.bdry Q (fun w ↦ (z - w)⁻¹ • resolvent T w)
  have hJ (z : ℂ) (hz : z ∉ g.bdrySet Q) : Commute (A z) (J z) :=
    (Grid.commute_bdry_smul_resolvent hb hz).smul_right _
  have hJmul (z : ℂ) (hz : z ∉ g.bdrySet Q) : A z * J z = P -
      ((2 * Real.pi * Complex.I)⁻¹ * g.sqSum Q (fun w ↦ (w - z)⁻¹)) • 1 := by
    dsimp only [A, J, P, Grid.riesz]
    rw [mul_smul_comm, Grid.mul_bdry_eq hb hz, smul_sub, smul_smul]
  refine ⟨P, hP, hR, hK, ?_, ?_⟩
  · intro z hz
    by_contra hzS
    by_cases hzT : z ∈ spectrum ℂ T
    · have hzbd : z ∉ g.bdrySet Q := fun hzq ↦ hb z hzq hzT
      have hzout (q) (hq : q ∈ Q) (hzq : z ∈ g.square q) : False :=
        hzS (hQ' q (Grid.subset_nbhd Q hq) hzq hzT)
      have hm := hJmul z hzbd
      rw [Grid.sqSum_inv_sub_of_forall_notMem hzout, mul_zero, zero_smul, sub_zero] at hm
      exact notMem_spectrum_restrict_of_mul_eq_projection hR hPr hPr' hc (hJ z hzbd) hm hz
    · obtain ⟨hu, hmul⟩ := hres z hzT P hc
      exact notMem_spectrum_restrict_of_mul_eq_projection hR hPr hPr' hc hu hmul hz
  · intro z hz
    by_contra hzS
    by_cases hzT : z ∈ spectrum ℂ T
    · have hzbd : z ∉ g.bdrySet Q := fun hzq ↦ hb z hzq hzT
      obtain ⟨p, hp, hzp⟩ := hS _ ((hσ hzT).resolve_right hzS)
      have hm := hJmul z hzbd
      have hw : g.sqSum Q (fun w ↦ (w - z)⁻¹) = 2 * Real.pi * Complex.I := by
        rw [Grid.sqSum_eq_bdry]
        exact Grid.bdry_inv_sub_eq_of_mem_square hd
          (fun p hp p' h₁ h₂ ↦ Grid.mem_nbhd.mpr ⟨p, hp, h₁, h₂⟩) hp hzp hzbd
      rw [hw, inv_mul_cancel₀ Grid.two_pi_I_ne_zero, one_smul] at hm
      have hm' : A z * (-J z) = 1 - P := by rw [mul_neg, hm, neg_sub]
      exact notMem_spectrum_restrict_of_mul_eq_projection hK hPk hPk' hPc (hJ z hzbd).neg_right
        hm' hz
    · obtain ⟨hu, hmul⟩ := hres z hzT (1 - P) hPc
      exact notMem_spectrum_restrict_of_mul_eq_projection hK hPk hPk' hPc hu hmul hz

/-- For a commuting idempotent, the compression to the orthogonal complement of its
range is similar to the restriction to its kernel. -/
theorem spectrum_compressTo_orthogonal_range_idempotent {T P : H →L[ℂ] H}
    (hP : IsIdempotentElem P) (hR : MapsTo T P.range P.range) (hK : MapsTo T P.ker P.ker) :
    letI : CompleteSpace P.range := hP.isClosed_range.completeSpace_coe
    spectrum ℂ (compressTo P.rangeᗮ T) = spectrum ℂ (T.restrict hK) := by
  let : CompleteSpace P.range := hP.isClosed_range.completeSpace_coe
  let : CompleteSpace P.ker := P.isClosed_ker.completeSpace_coe
  let φ := P.rangeᗮ.orthogonalProjectionOnto.comp P.ker.subtypeL
  have hφ (x : P.ker) : φ x = P.rangeᗮ.orthogonalProjectionOnto (x : H) := rfl
  have hi : Function.Injective φ := by
    refine (injective_iff_map_eq_zero φ).mpr fun x hx ↦ ?_
    have hr : (x : H) ∈ P.range := by
      rw [hφ, Submodule.orthogonalProjectionOnto_eq_zero_iff,
        Submodule.orthogonal_orthogonal] at hx
      exact hx
    exact Subtype.ext (hP.isTopCompl.isCompl.disjoint.le_bot ⟨hr, x.property⟩)
  have hs : Function.Surjective φ := by
    intro y
    have hy : (y : H) - P y ∈ P.ker := by
      change P ((y : H) - P y) = 0
      rw [map_sub, show P (P y) = P y from congrArg (fun C : H →L[ℂ] H ↦ C y) hP.eq, sub_self]
    refine ⟨⟨(y : H) - P y, hy⟩, ?_⟩
    rw [hφ, Submodule.coe_mk, map_sub, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self,
      Submodule.orthogonalProjectionOnto_orthogonal_apply_eq_zero
        (show P y ∈ P.range from ⟨y, rfl⟩),
      sub_zero]
  let e := ContinuousLinearEquiv.ofBijective φ (LinearMap.ker_eq_bot.mpr hi)
    (LinearMap.range_eq_top.mpr hs)
  have he : e.conjContinuousAlgEquiv (T.restrict hK) = compressTo P.rangeᗮ T := by
    apply ContinuousLinearMap.ext
    intro x
    obtain ⟨y, rfl⟩ := e.surjective x
    rw [ContinuousLinearEquiv.conjContinuousAlgEquiv_apply_apply, e.symm_apply_apply]
    exact (compressTo_orthogonal_apply_projection hR (y : H)).symm
  rw [← he, AlgEquiv.spectrum_eq]

/-- An orthogonal triangular decomposition across two disjoint compact spectral sets. -/
theorem exists_compressTo_spectra_subset_of_disjoint_compacts (T : H →L[ℂ] H) {S₁ S₂ : Set ℂ}
    (h₁ : IsCompact S₁) (h₂ : IsCompact S₂) (hdis : Disjoint S₁ S₂)
    (hσ : spectrum ℂ T ⊆ S₁ ∪ S₂) :
    ∃ (E : Submodule ℂ H) (_ : CompleteSpace E), MapsTo T E E ∧
      spectrum ℂ (compressTo E T) ⊆ S₁ ∧ spectrum ℂ (compressTo Eᗮ T) ⊆ S₂ := by
  obtain ⟨P, hP, hR, hK, hσ₁, hσ₂⟩ := exists_spectral_split_of_disjoint_compacts T h₁ h₂ hdis hσ
  let : CompleteSpace P.range := hP.isClosed_range.completeSpace_coe
  have hr : compressTo P.range T = T.restrict hR := by
    apply ContinuousLinearMap.ext
    intro x
    exact Submodule.orthogonalProjectionOnto_mem_subspace_eq_self ⟨T x, hR x.property⟩
  exact ⟨P.range, inferInstance, hR, hr ▸ hσ₁,
    (spectrum_compressTo_orthogonal_range_idempotent hP hR hK).symm ▸ hσ₂⟩

/-- Isolate one point from a finite spectral cover by a commuting idempotent. -/
theorem exists_spectral_split_of_finite_cover (T : H →L[ℂ] H) {s : Finset ℂ}
    (hT : spectrum ℂ T ⊆ (s : Set ℂ)) (a : ℂ) :
    ∃ (P : H →L[ℂ] H) (_ : IsIdempotentElem P)
      (hR : MapsTo T P.range P.range) (hK : MapsTo T P.ker P.ker),
      spectrum ℂ (T.restrict hR) ⊆ {a} ∧ spectrum ℂ (T.restrict hK) ⊆ spectrum ℂ T \ {a} := by
  classical
  let K : Set ℂ := spectrum ℂ T ∩ (s.erase a : Finset ℂ)
  have hK : IsCompact K := (spectrum.isCompact ℂ T).inter_right
    (s.erase a).finite_toSet.isClosed
  have hdis : Disjoint ({a} : Set ℂ) K := by simp [K]
  have hTK : spectrum ℂ T ⊆ {a} ∪ K := by
    intro z hz
    rcases eq_or_ne z a with rfl | hza
    · exact Or.inl rfl
    · exact Or.inr ⟨hz, Finset.mem_erase.mpr ⟨hza, hT hz⟩⟩
  obtain ⟨P, hP, hR, hker, hσ₁, hσ₂⟩ :=
    exists_spectral_split_of_disjoint_compacts T isCompact_singleton hK hdis hTK
  exact ⟨P, hP, hR, hker, hσ₁, hσ₂.trans fun _ hz ↦
    ⟨hz.1, (Finset.mem_erase.mp hz.2).1⟩⟩

private theorem mem_closure_isIntegral_of_spectrum_subset_singleton
    [TopologicalSpace.SeparableSpace H] {T : H →L[ℂ] H} {a : ℂ}
    (hT : spectrum ℂ T ⊆ {a}) : T ∈ closure {B : H →L[ℂ] H | IsIntegral ℂ B} := by
  by_cases hH : FiniteDimensional ℂ H
  · let := hH
    let e : (H →L[ℂ] H) →ₐ[ℂ] (H →ₗ[ℂ] H) :=
      { ContinuousLinearMap.toLinearMapRingHom with commutes' := fun _ ↦ rfl }
    have he : Function.Injective e := fun _ _ h ↦ ContinuousLinearMap.coe_inj.mp h
    apply subset_closure
    exact (isIntegral_algHom_iff e he).mp (Algebra.IsIntegral.isIntegral T.toLinearMap)
  have := nontrivial_of_not_finiteDimensional hH
  have hσ := (spectrum.nonempty T).subset_singleton_iff.mp hT
  let S := T - algebraMap ℂ (H →L[ℂ] H) a
  have hS : spectrum ℂ S = {0} := by
    rw [show S = T - algebraMap ℂ (H →L[ℂ] H) a from rfl, ← spectrum.sub_singleton_eq, hσ,
      Set.singleton_sub_singleton, sub_self]
  refine Metric.mem_closure_iff.mpr fun δ hδ ↦ ?_
  obtain ⟨N, hN, hdist⟩ := Metric.mem_closure_iff.mp
    (mem_closure_isNilpotent_of_spectrum_eq_zero hH hS) δ hδ
  obtain ⟨n, hn⟩ := hN
  let B := N + algebraMap ℂ (H →L[ℂ] H) a
  refine ⟨B, ?_, ?_⟩
  · refine ⟨(Polynomial.X - Polynomial.C a) ^ n, (Polynomial.monic_X_sub_C a).pow _, ?_⟩
    change Polynomial.aeval B ((Polynomial.X - Polynomial.C a) ^ n) = 0
    dsimp only [B]
    rw [map_pow, map_sub, Polynomial.aeval_X, Polynomial.aeval_C, add_sub_cancel_right]
    exact hn
  · rw [dist_eq_norm, show T - B = S - N by dsimp [B, S]; abel, ← dist_eq_norm]
    exact hdist

private theorem mem_closure_isIntegral_of_spectrum_subset_finset (s : Finset ℂ) :
    ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      [TopologicalSpace.SeparableSpace H] (T : H →L[ℂ] H),
      spectrum ℂ T ⊆ (s : Set ℂ) → T ∈ closure {B : H →L[ℂ] H | IsIntegral ℂ B} := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro H _ _ _ _ T hT
    exact mem_closure_isIntegral_of_spectrum_subset_singleton (a := 0)
      (hT.trans (Finset.coe_empty ▸ Set.empty_subset _))
  | insert a s ha ih =>
    intro H _ _ _ _ T hT
    obtain ⟨P, hP, hR, hK, hσR, hσK⟩ := exists_spectral_split_of_finite_cover T hT a
    let R := P.range
    let K := P.ker
    let : CompleteSpace R := hP.isClosed_range.completeSpace_coe
    let : CompleteSpace K := P.isClosed_ker.completeSpace_coe
    let e := R.prodEquivOfIsTopCompl K hP.isTopCompl
    let T₁ := T.restrict hR
    let T₂ := T.restrict hK
    have h₁ := mem_closure_isIntegral_of_spectrum_subset_singleton hσR
    have h₂ := ih K T₂ (fun z hz ↦ by
      obtain ⟨hzt, hza⟩ := hσK hz
      exact (Finset.mem_insert.mp (hT hzt)).resolve_left hza)
    let F (p : (R →L[ℂ] R) × (K →L[ℂ] K)) :=
      e.conjContinuousAlgEquiv (upperTriangularOp p.1 0 p.2)
    have hcont : Continuous F := by
      apply e.conjContinuousAlgEquiv.continuous.comp
      simp only [upperTriangularOp, zero_comp, add_zero]
      change Continuous (fun p : (R →L[ℂ] R) × (K →L[ℂ] K) ↦
        prodₗᵢ ℂ (p.1.comp (fst ℂ R K), p.2.comp (snd ℂ R K)))
      let C₁ := (compL ℂ (R × K) R R).flip (fst ℂ R K)
      let C₂ := (compL ℂ (R × K) K K).flip (snd ℂ R K)
      change Continuous (fun p : (R →L[ℂ] R) × (K →L[ℂ] K) ↦ prodₗᵢ ℂ (C₁ p.1, C₂ p.2))
      exact (prodₗᵢ ℂ).continuous.comp
        ((C₁.continuous.comp continuous_fst).prodMk (C₂.continuous.comp continuous_snd))
    have he : F (T₁, T₂) = T := by
      apply ContinuousLinearMap.ext
      intro x
      rcases e.surjective x with ⟨⟨u, v⟩, rfl⟩
      change e (upperTriangularOp T₁ 0 T₂ (e.symm (e (u, v)))) = T (e (u, v))
      simp [Submodule.prodEquivOfIsTopCompl_apply, T₁, T₂, e]
      rfl
    rw [← he]
    have hpair : (T₁, T₂) ∈ closure
        ({B : R →L[ℂ] R | IsIntegral ℂ B} ×ˢ {B : K →L[ℂ] K | IsIntegral ℂ B}) := by
      rw [closure_prod_eq]
      exact ⟨h₁, h₂⟩
    refine map_mem_closure (f := F)
      (s := {B : R →L[ℂ] R | IsIntegral ℂ B} ×ˢ {B : K →L[ℂ] K | IsIntegral ℂ B})
      hcont hpair ?_
    rintro ⟨B₁, B₂⟩ ⟨hB₁, hB₂⟩
    exact (isIntegral_upperTriangularOp _ _ _ hB₁ hB₂).map e.conjContinuousAlgEquiv.toAlgHom

/-- Every bounded Hilbert-space operator with finite spectrum is a norm limit of algebraic
operators. -/
theorem mem_closure_isIntegral_of_spectrum_finite [TopologicalSpace.SeparableSpace H]
    {T : H →L[ℂ] H} (hT : (spectrum ℂ T).Finite) :
    T ∈ closure {B : H →L[ℂ] H | IsIntegral ℂ B} :=
  mem_closure_isIntegral_of_spectrum_subset_finset hT.toFinset H T (by rw [hT.coe_toFinset])

end TransitiveOperators
