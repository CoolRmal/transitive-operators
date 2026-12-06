module

public import TransitiveOperators.Approx.IndexQuasitriangular
public import TransitiveOperators.Approx.FredholmStableRange
public import TransitiveOperators.Approx.IndexQuasitriangularExtension

@[expose] public section

noncomputable section

open Filter Set Topology
open scoped InnerProductSpace

namespace TransitiveOperators

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private local instance (M : ClosedSubmodule ℂ H) : CompleteSpace M.toSubmodule :=
  inferInstanceAs (CompleteSpace M)

omit [CompleteSpace H] in
private theorem compressTo_apply_eq_mk {T : H →L[ℂ] H} {N : Submodule ℂ H}
    [N.HasOrthogonalProjection] (x : N) (hx : T (x : H) ∈ N) :
    compressTo N T x = ⟨T (x : H), hx⟩ :=
  Submodule.orthogonalProjectionOnto_mem_subspace_eq_self ⟨T (x : H), hx⟩

omit [CompleteSpace H] in
private theorem mapsTo_sub_smul_one {T : H →L[ℂ] H} {M : Submodule ℂ H}
    (hM : Set.MapsTo T M M) (μ : ℂ) : Set.MapsTo (T - μ • 1 : H →L[ℂ] H) M M := by
  intro x hx
  exact M.sub_mem (hM hx) (M.smul_mem μ hx)

omit [CompleteSpace H] in
private theorem compressTo_sub_smul_one (M : Submodule ℂ H) [M.HasOrthogonalProjection]
    (T : H →L[ℂ] H) (μ : ℂ) :
    compressTo M (T - μ • 1) = compressTo M T - μ • 1 := by
  apply ContinuousLinearMap.ext
  intro x
  change M.orthogonalProjectionOnto (T (x : H) - μ • (x : H)) =
    M.orthogonalProjectionOnto (T (x : H)) - μ • x
  rw [map_sub, map_smul, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self x]

/-- Extending an invariant subspace by the orbit of a good vector creates a cyclic quotient
whose local defect is bounded by the growth radius of that orbit. -/
theorem exists_closed_invariant_extension_with_small_cyclic_quotient
    {T : H →L[ℂ] H} (M : ClosedSubmodule ℂ H) (hM : MapsTo T M M)
    (y : H) (μ : ℂ) {r : ℝ} (hr : 0 < r)
    (hy : Tendsto (fun n : ℕ => ‖((T - μ • 1) ^ n) y‖ / r ^ n) atTop (𝓝 0)) :
    ∃ N : ClosedSubmodule ℂ H, M ≤ N ∧ y ∈ N ∧ MapsTo T N N ∧
      letI : CompleteSpace N.toSubmodule := N.isClosed.isComplete.completeSpace_coe
      let Q := (M.comap N.toSubmodule.subtypeL).orthogonal
      letI : CompleteSpace Q.toSubmodule := Q.isClosed.isComplete.completeSpace_coe
      letI : Q.toSubmodule.HasOrthogonalProjection :=
        Submodule.HasOrthogonalProjection.ofCompleteSpace Q.toSubmodule
      HasLocalInvariantDefectLe (H := Q.toSubmodule)
        (compressTo Q.toSubmodule (compressTo N.toSubmodule T)) r := by
  let A := T - μ • 1
  let U := ⨆ n : ℕ, krylovSpace A y n
  have hUmem (n : ℕ) : (A ^ n) y ∈ U :=
    Submodule.mem_iSup_of_mem (n + 1) (pow_apply_mem_krylovSpace A y (Nat.lt_succ_self n))
  have hU : MapsTo A U U := by
    intro x hx
    obtain ⟨n, hn⟩ := (Submodule.mem_iSup_of_directed _ (krylovSpace_mono A y).directed_le).mp hx
    exact Submodule.mem_iSup_of_mem (n + 1) (apply_mem_krylovSpace_succ A y hn)
  let V := M.toSubmodule ⊔ U
  have hV : MapsTo A V V := by
    intro x hx
    obtain ⟨z, hz, w, hw, rfl⟩ := Submodule.mem_sup.mp hx
    rw [map_add]
    exact Submodule.add_mem_sup (mapsTo_sub_smul_one hM μ hz) (hU hw)
  let N : ClosedSubmodule ℂ H := ⟨V.topologicalClosure, Submodule.isClosed_topologicalClosure _⟩
  have hVN : V ≤ N.toSubmodule := Submodule.le_topologicalClosure _
  have hMN : M ≤ N := show M.toSubmodule ≤ N.toSubmodule from le_sup_left.trans hVN
  have hyN : y ∈ N := hVN (Submodule.mem_sup_right (by simpa using hUmem 0))
  have hAN : MapsTo A N N := hV.closure A.continuous
  have hTN : MapsTo T N N := by
    intro x hx
    have h := N.add_mem (hAN hx) (N.smul_mem μ hx)
    simpa [A] using h
  refine ⟨N, hMN, hyN, hTN, ?_⟩
  let N' := N.toSubmodule
  let M' := M.comap N'.subtypeL
  let Q := M'.toSubmoduleᗮ
  let C := compressTo N' T
  let C' := compressTo N' A
  let B := compressTo Q C
  let B' := B - μ • 1
  let G := Q.orthogonalProjectionOnto.comp N'.orthogonalProjectionOnto
  have hC' : C' = C - μ • 1 := compressTo_sub_smul_one N' T μ
  have hB' : compressTo Q C' = B' := by
    rw [hC', compressTo_sub_smul_one]
  have hC'M' : MapsTo C' M'.toSubmodule M'.toSubmodule := by
    intro x hx
    rw [show C' x = ⟨A (x : H), hAN x.prop⟩ from compressTo_apply_eq_mk x (hAN x.prop)]
    exact mapsTo_sub_smul_one hM μ hx
  have hG {x : H} (hx : x ∈ N) : B' (G x) = G (A x) := by
    change B' (Q.orthogonalProjectionOnto (N'.orthogonalProjectionOnto x)) = _
    rw [← hB', compressTo_orthogonal_apply_projection hC'M']
    have hx' : N'.orthogonalProjectionOnto x = (⟨x, hx⟩ : N') :=
      Submodule.orthogonalProjectionOnto_mem_subspace_eq_self ⟨x, hx⟩
    rw [hx', show C' ⟨x, hx⟩ = ⟨A x, hAN hx⟩ from
      compressTo_apply_eq_mk ⟨x, hx⟩ (hAN hx)]
    change _ = Q.orthogonalProjectionOnto (N'.orthogonalProjectionOnto (A x))
    rw [Submodule.orthogonalProjectionOnto_mem_subspace_eq_self ⟨A x, hAN hx⟩]
  have hpow (n : ℕ) : (B' ^ n) (G y) = G ((A ^ n) y) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', mul_apply_eq_comp, ih, hG (hVN (Submodule.mem_sup_right (hUmem n))),
        pow_succ', mul_apply_eq_comp]
  have hGM (x : H) (hx : x ∈ M) : G x = 0 := by
    change Q.orthogonalProjectionOnto (N'.orthogonalProjectionOnto x) = 0
    rw [Submodule.orthogonalProjectionOnto_mem_subspace_eq_self ⟨x, hMN hx⟩]
    exact Submodule.orthogonalProjectionOnto_apply_of_mem_orthogonal
      (K := Q) (M'.toSubmodule.le_orthogonal_orthogonal hx)
  have hGU (n : ℕ) : krylovSpace A y n ≤
      (krylovSpace B' (G y) n).comap G.toLinearMap := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨i, hi, rfl⟩
    change G ((A ^ i) y) ∈ krylovSpace B' (G y) n
    rw [← hpow]
    exact pow_apply_mem_krylovSpace _ _ hi
  have hGV : MapsTo G V (⋃ n : ℕ, (krylovSpace B' (G y) n : Set Q)) := by
    intro x hx
    obtain ⟨z, hz, w, hw, rfl⟩ := Submodule.mem_sup.mp hx
    obtain ⟨n, hn⟩ := (Submodule.mem_iSup_of_directed _ (krylovSpace_mono A y).directed_le).mp hw
    rw [map_add, hGM _ hz, zero_add]
    exact Set.mem_iUnion.mpr ⟨n, hGU n hn⟩
  have hcyc : Dense (⋃ n : ℕ, (krylovSpace B' (G y) n : Set Q)) := by
    intro w
    have hw := hGV.closure G.continuous (show ((w : N') : H) ∈ closure (V : Set H) from w.val.prop)
    change G ((w : N') : H) ∈ _ at hw
    have hGw : G ((w : N') : H) = w := by
      change Q.orthogonalProjectionOnto (N'.orthogonalProjectionOnto ((w : N') : H)) = w
      rw [Submodule.orthogonalProjectionOnto_mem_subspace_eq_self (w : N'),
        Submodule.orthogonalProjectionOnto_mem_subspace_eq_self w]
    rwa [hGw] at hw
  have hBgrowth : Tendsto (fun n : ℕ => ‖(B' ^ n) (G y)‖ / r ^ n) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hy
    · intro n
      positivity
    · intro n
      change ‖(B' ^ n) (G y)‖ / r ^ n ≤ ‖(A ^ n) y‖ / r ^ n
      rw [hpow]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      exact (Q.norm_orthogonalProjectionOnto_apply_le _).trans
        (N'.norm_orthogonalProjectionOnto_apply_le _)
  change HasLocalInvariantDefectLe B r
  intro X hX ε hε
  exact exists_finiteDimensional_le_err_le_add_of_cyclic B (G y) μ hr hcyc hBgrowth X hε

set_option maxHeartbeats 800000 in
private theorem localDefect_compressTo_comap {T : H →L[ℂ] H} {M N : ClosedSubmodule ℂ H}
    (hMN : M ≤ N) (hM : MapsTo T M M) (hN : MapsTo T N N) {r : ℝ}
    (h : HasLocalInvariantDefectLe (compressTo M.toSubmodule T) r) :
    let M' := (M.comap N.toSubmodule.subtypeL).toSubmodule
    HasLocalInvariantDefectLe (H := M') (compressTo M' (compressTo N.toSubmodule T)) r := by
  let M' := M.comap N.toSubmodule.subtypeL
  let e : M.toSubmodule ≃ₗᵢ[ℂ] M'.toSubmodule :=
    { toFun := fun x => ⟨⟨x.val, hMN x.prop⟩, x.prop⟩
      invFun := fun x => ⟨x.val.val, x.prop⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      norm_map' := fun _ => rfl }
  let : CompleteSpace M.toSubmodule := M.isClosed.isComplete.completeSpace_coe
  let : CompleteSpace M'.toSubmodule := M'.isClosed.isComplete.completeSpace_coe
  let e₀ := LinearIsometryEquiv.conjStarAlgEquiv (𝕜 := ℂ)
    (H := M.toSubmodule) (K := M'.toSubmodule) e
  have he : e₀ (compressTo M.toSubmodule T) =
      compressTo M'.toSubmodule (compressTo N.toSubmodule T) := by
    apply ContinuousLinearMap.ext
    intro x
    change e (compressTo M.toSubmodule T (e.symm x)) =
      M'.toSubmodule.orthogonalProjectionOnto (compressTo N.toSubmodule T x.val)
    rw [compressTo_apply_eq_mk _ (hM (e.symm x).prop),
      compressTo_apply_eq_mk x.val (hN x.val.prop)]
    change e ⟨T (x.val : H), hM x.prop⟩ =
      M'.toSubmodule.orthogonalProjectionOnto ⟨T (x.val : H), hN x.val.prop⟩
    exact (Submodule.orthogonalProjectionOnto_mem_subspace_eq_self
      (e ⟨T (x.val : H), hM x.prop⟩)).symm
  have h' := @HasLocalInvariantDefectLe.conjStarAlgEquiv
    M.toSubmodule M.toSubmodule.normedAddCommGroup M.toSubmodule.innerProductSpace
    (inferInstanceAs (CompleteSpace M.toSubmodule))
    M'.toSubmodule M'.toSubmodule.normedAddCommGroup M'.toSubmodule.innerProductSpace
    (inferInstanceAs (CompleteSpace M'.toSubmodule)) (compressTo M.toSubmodule T) r h e
  exact (congrArg (fun A => HasLocalInvariantDefectLe (H := M'.toSubmodule) A r) he).mp h'

private theorem exists_closed_invariant_of_finite_small_power
    {T : H →L[ℂ] H} {r : ℝ} (hr : 0 < r) (s : Finset H)
    (hs : ∀ x ∈ s, ∃ μ : ℂ,
      Tendsto (fun n : ℕ => ‖((T - μ • 1) ^ n) x‖ / r ^ n) atTop (𝓝 0)) :
    ∃ M : ClosedSubmodule ℂ H, (∀ x ∈ s, x ∈ M) ∧ MapsTo T M M ∧
      HasLocalInvariantDefectLe (compressTo M.toSubmodule T) r := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨⊥, by simp, ?_, ?_⟩
    · intro x hx
      simp_all
    · intro X hX ε hε
      refine ⟨X, hX, le_rfl, ?_⟩
      let : Subsingleton ((⊥ : ClosedSubmodule ℂ H).toSubmodule : Type _) :=
        Submodule.subsingleton_iff_eq_bot.mpr rfl
      have hzero (P : (⊥ : ClosedSubmodule ℂ H).toSubmodule →L[ℂ]
          (⊥ : ClosedSubmodule ℂ H).toSubmodule) : P = 0 := Subsingleton.elim _ _
      have he : (1 - X.starProjection) * compressTo (⊥ : ClosedSubmodule ℂ H).toSubmodule T *
          X.starProjection = 0 := hzero _
      rw [he, norm_zero]
      positivity
  | insert y s _ ih =>
    obtain ⟨M, hMs, hMT, hMr⟩ := ih (fun x hx => hs x (Finset.mem_insert_of_mem hx))
    obtain ⟨μ, hy⟩ := hs y (Finset.mem_insert_self ..)
    obtain ⟨N, hMN, hyN, hNT, hQ⟩ :=
      exists_closed_invariant_extension_with_small_cyclic_quotient M hMT y μ hr hy
    have hC : MapsTo (compressTo N.toSubmodule T) (M.comap N.toSubmodule.subtypeL).toSubmodule
        (M.comap N.toSubmodule.subtypeL).toSubmodule := by
      intro x hx
      rw [compressTo_apply_eq_mk x (hNT x.prop)]
      exact hMT hx
    refine ⟨N, ?_, hNT, HasLocalInvariantDefectLe.of_compressTo
      (M.comap N.toSubmodule.subtypeL).toSubmodule hr.le (fun _ hx => hC hx)
      (localDefect_compressTo_comap hMN hMT hNT hMr) hQ⟩
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact hyN
    · exact hMN (hMs x hx)

/-- If vectors with arbitrarily small local power growth around some scalar densely span the
space, then the operator is quasitriangular. -/
theorem isLocallyQuasitriangular_of_dense_span_small_power {T : H →L[ℂ] H}
    (hT : ∀ r : ℝ, 0 < r → Dense (Submodule.span ℂ {x | ∃ μ : ℂ,
      Tendsto (fun n : ℕ => ‖((T - μ • 1) ^ n) x‖ / r ^ n) atTop (𝓝 0)} : Set H)) :
    IsLocallyQuasitriangular T := by
  classical
  intro X hX ε hε
  let r := ε / 2
  let D := {x : H | ∃ μ : ℂ, Tendsto (fun n : ℕ => ‖((T - μ • 1) ^ n) x‖ / r ^ n) atTop (𝓝 0)}
  have hr : 0 < r := half_pos hε
  have hloc : HasLocalInvariantDefectLe T r := by
    refine hasLocalInvariantDefectLe_of_approximating_invariant_subspaces hr.le fun u hu d hd => ?_
    have hnear : ∀ x ∈ u, ∃ z ∈ Submodule.span ℂ D, dist x z < d := fun x _ =>
      Metric.mem_closure_iff.mp (hT r hr x) d hd
    choose z hz hdist using hnear
    have hfinite (a : {x // x ∈ hu.toFinset}) : ∃ s : Finset H,
        (s : Set H) ⊆ D ∧ z a.val (hu.mem_toFinset.mp a.property) ∈ Submodule.span ℂ (s : Set H) :=
      Submodule.mem_span_finite_of_mem_span (hz a.val (hu.mem_toFinset.mp a.property))
    choose s hs hzs using hfinite
    let t := hu.toFinset.attach.biUnion s
    have ht (x : H) (hx : x ∈ t) : x ∈ D := by
      obtain ⟨a, -, hxa⟩ := Finset.mem_biUnion.mp hx
      exact hs a hxa
    obtain ⟨M, hMt, hMT, hMr⟩ := exists_closed_invariant_of_finite_small_power hr t ht
    refine ⟨M, hMT, hMr, ?_⟩
    intro x hx
    let a : {x // x ∈ hu.toFinset} := ⟨x, hu.mem_toFinset.mpr hx⟩
    have hza : z x hx ∈ M := (Submodule.span_le.mpr fun w hw =>
      hMt w (Finset.mem_biUnion.mpr ⟨a, Finset.mem_attach _ _, hw⟩)) (hzs a)
    rw [← dist_eq_norm, M.toSubmodule.dist_starProjection_eq_infDist]
    exact (Metric.infDist_le_dist_of_mem hza).trans (hdist x hx).le
  obtain ⟨F, hF, hXF, hTF⟩ := hloc X hX (ε / 2) (half_pos hε)
  exact ⟨F, hF, hXF, hTF.trans (by dsimp [r]; linarith)⟩

omit [CompleteSpace H] in
/-- A bounded intertwiner with dense range transfers small local power growth from a dense
linear span in its domain to a dense linear span in its codomain. -/
theorem dense_span_small_power_of_intertwines {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] {A : K →L[ℂ] K} {T : H →L[ℂ] H}
    (S : K →L[ℂ] H) (hS : DenseRange S) (hST : ∀ x, T (S x) = S (A x))
    {r : ℝ} (hr : 0 < r)
    (hA : Dense (Submodule.span ℂ {x | ∃ μ : ℂ,
      Tendsto (fun n : ℕ => ‖((A - μ • 1) ^ n) x‖ / r ^ n) atTop (𝓝 0)} : Set K)) :
    Dense (Submodule.span ℂ {x | ∃ μ : ℂ,
      Tendsto (fun n : ℕ => ‖((T - μ • 1) ^ n) x‖ / r ^ n) atTop (𝓝 0)} : Set H) := by
  apply (hS.dense_image S.continuous hA).mono
  change Submodule.map S.toLinearMap (Submodule.span ℂ _) ≤ Submodule.span ℂ _
  rw [Submodule.map_span]
  refine Submodule.span_mono ?_
  rintro _ ⟨x, ⟨μ, hx⟩, rfl⟩
  refine ⟨μ, ?_⟩
  have hinter (v : K) : (T - μ • 1) (S v) = S ((A - μ • 1) v) := by
    change T (S v) - μ • S v = S (A v - μ • v)
    rw [map_sub, map_smul, hST]
  have hpow (n : ℕ) : ((T - μ • 1) ^ n) (S x) = S (((A - μ • 1) ^ n) x) := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', mul_apply_eq_comp, ih, hinter, pow_succ', mul_apply_eq_comp]
  have hupper : Tendsto (fun n : ℕ => ‖S‖ * (‖((A - μ • 1) ^ n) x‖ / r ^ n)) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul hx
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
    (fun n => by positivity) fun n => ?_
  change ‖((T - μ • 1) ^ n) (S x)‖ / r ^ n ≤ ‖S‖ * (‖((A - μ • 1) ^ n) x‖ / r ^ n)
  rw [hpow, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (S.le_opNorm _) (pow_nonneg hr.le _)

omit [CompleteSpace H] in
/-- The complementary compression of an operator by a closed invariant subspace inherits
the spectral splitting property. -/
theorem dense_span_small_power_compressTo_orthogonal
    {T : H →L[ℂ] H} {M : Submodule ℂ H} [CompleteSpace M] (hM : MapsTo T M M)
    {r : ℝ} (hr : 0 < r)
    (hT : Dense (Submodule.span ℂ {x | ∃ μ : ℂ,
      Tendsto (fun n : ℕ => ‖((T - μ • 1) ^ n) x‖ / r ^ n) atTop (𝓝 0)} : Set H)) :
    Dense (Submodule.span ℂ {x | ∃ μ : ℂ,
      Tendsto (fun n : ℕ => ‖((compressTo Mᗮ T - μ • 1) ^ n) x‖ / r ^ n) atTop (𝓝 0)} :
      Set Mᗮ) :=
  dense_span_small_power_of_intertwines Mᗮ.orthogonalProjectionOnto
    (fun x => subset_closure ⟨x, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self x⟩)
    (compressTo_orthogonal_apply_projection hM) hr hT

/-- An intertwining after a compact perturbation suffices to pass quasitriangularity from a
spectrally splitting source to the target. -/
theorem isLocallyQuasitriangular_of_intertwines_add_isCompactOperator
    {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    {A : K →L[ℂ] K} {T C : H →L[ℂ] H} (hC : IsCompactOperator C)
    (S : K →L[ℂ] H) (hS : DenseRange S) (hST : ∀ x, (T + C) (S x) = S (A x))
    (hA : ∀ r : ℝ, 0 < r → Dense (Submodule.span ℂ {x | ∃ μ : ℂ,
      Tendsto (fun n : ℕ => ‖((A - μ • 1) ^ n) x‖ / r ^ n) atTop (𝓝 0)} : Set K)) :
    IsLocallyQuasitriangular T :=
  (isLocallyQuasitriangular_add_isCompactOperator_iff hC).mp
    (isLocallyQuasitriangular_of_dense_span_small_power fun r hr =>
      dense_span_small_power_of_intertwines S hS hST hr (hA r hr))

end TransitiveOperators
