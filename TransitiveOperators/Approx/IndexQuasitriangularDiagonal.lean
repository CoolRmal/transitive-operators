module

public import TransitiveOperators.Approx.AbsorptionModel
public import TransitiveOperators.Approx.IndexQuasitriangularModel

/-!
# Diagonal summands with entries in the left essential spectrum

A diagonal operator whose diagonal entries belong to the left essential spectrum of an
operator can be approximately realized on an orthonormal family orthogonal to any prescribed
finite-dimensional space. This allows finite-dimensional nearly invariant subspaces of the
direct sum to be moved back into the original Hilbert space.
-/

@[expose] public section

noncomputable section

open ContinuousLinearMap Set
open scoped ENNReal InnerProductSpace

namespace TransitiveOperators

variable {H K : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

private theorem exists_orthonormal_in_orthogonal_approxEigen
    {T : H →L[ℂ] H} (E : Submodule ℂ H) [FiniteDimensional ℂ E]
    {d : ℕ → ℂ} (hd : ∀ n, d n ∈ leftEssentialSpectrum T)
    {δ : ℕ → ℝ} (hδ : ∀ n, 0 < δ n) :
    ∃ e : ℕ → H, Orthonormal ℂ e ∧ (∀ n, e n ∈ Eᗮ) ∧
      ∀ n, ‖T (e n) - d n • e n‖ ≤ δ n := by
  obtain ⟨e, he⟩ := exists_seq_of_forall_exists
    (R := fun n (prev : Fin n → H) x ↦
      ‖x‖ = 1 ∧ x ∈ Eᗮ ∧ (∀ i, ⟪prev i, x⟫_ℂ = 0) ∧
        ‖T x - d n • x‖ ≤ δ n) fun n prev ↦ by
    let F := E ⊔ Submodule.span ℂ (Set.range prev)
    let : FiniteDimensional ℂ (Submodule.span ℂ (Set.range prev)) :=
      FiniteDimensional.span_of_finite ℂ (Set.finite_range prev)
    obtain ⟨x, hx, hx₁, hTx⟩ := exists_mem_orthogonal_norm_sub_apply_le (hd n) F (hδ n)
    refine ⟨x, hx₁, Submodule.orthogonal_le (show E ≤ F from le_sup_left) hx, ?_, hTx⟩
    exact fun i ↦ Submodule.inner_right_of_mem_orthogonal
      (Submodule.mem_sup_right (Submodule.subset_span (Set.mem_range_self i))) hx
  refine ⟨e, ⟨fun n ↦ (he n).1, ?_⟩, fun n ↦ (he n).2.1, fun n ↦ (he n).2.2.2⟩
  intro m n hmn
  rcases lt_or_gt_of_ne hmn with h | h
  · exact (he n).2.2.1 ⟨m, h⟩
  · rw [inner_eq_zero_symm]
    exact (he m).2.2.1 ⟨n, h⟩

omit [CompleteSpace H] [CompleteSpace K] in
private theorem norm_intertwine_le_of_summable
    (b : HilbertBasis ℕ ℂ K) {d : ℕ → ℂ} (hd : Memℓp d ∞)
    (V : K →ₗᵢ[ℂ] H) (T : H →L[ℂ] H) {δ : ℕ → ℝ} (hδ : Summable δ)
    (hV : ∀ n, ‖T (V (b n)) - d n • V (b n)‖ ≤ δ n) (y : K) :
    ‖T (V y) - V (diagonalOp b d y)‖ ≤ (∑' n, δ n) * ‖y‖ := by
  let A := T.comp V.toContinuousLinearMap - V.toContinuousLinearMap.comp (diagonalOp b d)
  have hs : HasSum (fun n ↦ b.repr y n • (T (V (b n)) - d n • V (b n))) (A y) := by
    simpa only [A, ContinuousLinearMap.map_smul, sub_apply, comp_apply,
      LinearIsometry.coe_toContinuousLinearMap, diagonalOp_apply_basis b hd, map_smul]
      using (b.hasSum_repr y).mapL A
  refine hs.norm_le_of_bounded (hδ.hasSum.mul_right ‖y‖) fun n ↦ ?_
  rw [norm_smul, mul_comm (δ n)]
  have hcoeff : ‖b.repr y n‖ ≤ ‖y‖ :=
    (lp.norm_apply_le_norm (by norm_num) (b.repr y) n).trans_eq (b.repr.norm_map y)
  exact mul_le_mul hcoeff (hV n) (norm_nonneg _) (norm_nonneg _)

omit [CompleteSpace K] in
/-- Diagonals from the left essential spectrum admit approximate isometric intertwiners whose
ranges avoid any prescribed finite-dimensional subspace. -/
theorem exists_isometry_intertwine_diagonalOp
    {T : H →L[ℂ] H} (E : Submodule ℂ H) [FiniteDimensional ℂ E]
    (b : HilbertBasis ℕ ℂ K) {d : ℕ → ℂ} (hd : Memℓp d ∞)
    (hₑ : ∀ n, d n ∈ leftEssentialSpectrum T) {δ : ℝ} (hδ : 0 < δ) :
    ∃ V : K →ₗᵢ[ℂ] H, (∀ y, V y ∈ Eᗮ) ∧
      ∀ y, ‖T (V y) - V (diagonalOp b d y)‖ ≤ δ * ‖y‖ := by
  let a := fun n : ℕ ↦ δ / 2 / 2 ^ n
  have hapos (n : ℕ) : 0 < a n := by dsimp [a]; positivity
  obtain ⟨e, he, heE, hTe⟩ := exists_orthonormal_in_orthogonal_approxEigen E hₑ hapos
  obtain ⟨c, hc⟩ := exists_hilbertBasis_closedSpan he
  let V := (closedSpan e).subtypeₗᵢ.comp (basisUnitary b c (Equiv.refl ℕ)).toLinearIsometry
  have hVe (n : ℕ) : V (b n) = e n := by
    change (↑(basisUnitary b c (Equiv.refl ℕ) (b n)) : H) = e n
    rw [basisUnitary_apply]
    exact hc n
  have hspan : closedSpan e ≤ Eᗮ := Submodule.topologicalClosure_minimal _
    (Submodule.span_le.mpr (Set.range_subset_iff.mpr heE)) E.isClosed_orthogonal
  refine ⟨V, fun y ↦ hspan (Subtype.prop _), fun y ↦ ?_⟩
  have ha := norm_intertwine_le_of_summable b hd V T (summable_geometric_two' δ)
    (fun n ↦ by rw [hVe]; exact hTe n) y
  rwa [tsum_geometric_two'] at ha

/-- A finite orthonormal eigenbasis with eigenvalues in the left essential spectrum can be
placed isometrically in the orthogonal complement of a prescribed trial space. -/
theorem exists_isometry_intertwine_finite_eigenbasis
    {T : H →L[ℂ] H} (E : Submodule ℂ H) [FiniteDimensional ℂ E]
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℂ K) {d : ι → ℂ}
    (hₑ : ∀ i, d i ∈ leftEssentialSpectrum T) (h₀ : (leftEssentialSpectrum T).Nonempty)
    (A : K →L[ℂ] K) (hA : ∀ i, A (b i) = d i • b i) {δ : ℝ} (hδ : 0 < δ) :
    ∃ V : K →ₗᵢ[ℂ] H, (∀ y, V y ∈ Eᗮ) ∧ ∀ y, ‖T (V y) - V (A y)‖ ≤ δ * ‖y‖ := by
  classical
  let k := Fintype.card ι
  let q : ι ≃ Fin k := Fintype.equivFin ι
  obtain ⟨z, hz⟩ := h₀
  let d' (n : ℕ) := if hn : n < k then d (q.symm ⟨n, hn⟩) else z
  have hd' (n : ℕ) : d' n ∈ leftEssentialSpectrum T := by
    dsimp [d']
    split
    · exact hₑ _
    · exact hz
  let a := δ / (k + 1 : ℝ)
  have ha : 0 < a := by dsimp [a]; positivity
  obtain ⟨e, he, heE, hTe⟩ := exists_orthonormal_in_orthogonal_approxEigen E hd'
    (fun _ ↦ ha)
  let f (i : ι) := e (q i)
  have hf : Orthonormal ℂ f := he.comp (fun i ↦ ((q i : Fin k) : ℕ))
    (Fin.val_injective.comp q.injective)
  obtain ⟨c, hc⟩ := exists_hilbertBasis_closedSpan hf
  let V := (closedSpan f).subtypeₗᵢ.comp
    (basisUnitary b.toHilbertBasis c (Equiv.refl ι)).toLinearIsometry
  have hV (i : ι) : V (b i) = f i := by
    rw [← OrthonormalBasis.coe_toHilbertBasis b]
    change (↑(basisUnitary b.toHilbertBasis c (Equiv.refl ι) (b.toHilbertBasis i)) : H) = f i
    rw [basisUnitary_apply]
    exact hc i
  have hnorm (i : ι) : ‖T (V (b i)) - d i • V (b i)‖ ≤ a := by
    rw [hV]
    simpa only [f, d', dite_eq_left (q i).isLt, Fin.eta, Equiv.symm_apply_apply]
      using hTe (q i)
  have hspan : closedSpan f ≤ Eᗮ := Submodule.topologicalClosure_minimal _
    (Submodule.span_le.mpr (Set.range_subset_iff.mpr (fun i ↦ heE (q i)))) E.isClosed_orthogonal
  refine ⟨V, fun y ↦ hspan (Subtype.prop _), fun y ↦ ?_⟩
  let C := T.comp V.toContinuousLinearMap - V.toContinuousLinearMap.comp A
  have hC (i : ι) : ‖C (b i)‖ ≤ a := by simpa only [C, comp_apply, sub_apply,
    LinearIsometry.coe_toContinuousLinearMap, hA, map_smul] using hnorm i
  change ‖C y‖ ≤ δ * ‖y‖
  nth_rw 1 [← b.sum_repr y]
  rw [map_sum]
  have hs (i : ι) : ‖C (b.repr y i • b i)‖ ≤ a * ‖y‖ := by
    rw [map_smul, norm_smul, mul_comm a]
    exact mul_le_mul ((PiLp.norm_apply_le (b.repr y) i).trans_eq (b.repr.norm_map y))
      (hC i) (norm_nonneg _) (norm_nonneg _)
  have hak : (k : ℝ) * a ≤ δ := by
    dsimp [a]
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    linarith
  calc
    _ ≤ ∑ i : ι, a * ‖y‖ := norm_sum_le_of_le _ fun i _ ↦ hs i
    _ = ((k : ℝ) * a) * ‖y‖ := by simp [k, mul_assoc]
    _ ≤ δ * ‖y‖ := mul_le_mul_of_nonneg_right hak (norm_nonneg _)

omit [CompleteSpace H] [CompleteSpace K] in
private theorem norm_add_isometry_eq_of_mem_orthogonal
    {E : Submodule ℂ H} {V : K →ₗᵢ[ℂ] H} (hV : ∀ y, V y ∈ Eᗮ)
    (x : WithLp 2 (H × K)) (hx : x.fst ∈ E) :
    ‖x.fst + V x.snd‖ = ‖x‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [WithLp.prod_norm_sq_eq_of_L2]
  simpa only [sq, V.norm_map] using norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _
    (Submodule.inner_right_of_mem_orthogonal hx (hV x.snd))

omit [CompleteSpace K] in
/-- Adding a diagonal supported on the left essential spectrum cannot lower the local
quasitriangularity defect. -/
theorem HasLocalInvariantDefectLe.of_diagonalOp
    {T : H →L[ℂ] H} {r : ℝ} (hr : 0 ≤ r)
    (b : HilbertBasis ℕ ℂ K) {d : ℕ → ℂ} (hd : Memℓp d ∞)
    (hₑ : ∀ n, d n ∈ leftEssentialSpectrum T)
    (hD : HasLocalInvariantDefectLe (hilbertUpperTriangularOp T 0 (diagonalOp b d)) r) :
    HasLocalInvariantDefectLe T r := by
  intro X hX ε hε
  let D := diagonalOp b d
  let A := hilbertUpperTriangularOp T 0 D
  let e := WithLp.prodContinuousLinearEquiv 2 ℂ H K
  let L := e.symm.toContinuousLinearMap.comp (inl ℂ H K)
  let fst := (ContinuousLinearMap.fst ℂ H K).comp e.toContinuousLinearMap
  let snd := (ContinuousLinearMap.snd ℂ H K).comp e.toContinuousLinearMap
  obtain ⟨F, hF, hXF, hAF⟩ := hD (X.map L.toLinearMap) inferInstance (ε / 2) (half_pos hε)
  let E := (F ⊔ F.map A.toLinearMap).map fst.toLinearMap
  obtain ⟨V, hV, hTV⟩ := exists_isometry_intertwine_diagonalOp E b hd hₑ (half_pos hε)
  let J := fst + V.toContinuousLinearMap.comp snd
  let G := F.map J.toLinearMap
  have hJE (x : WithLp 2 (H × K)) (hx : x ∈ F ⊔ F.map A.toLinearMap) : ‖J x‖ = ‖x‖ :=
    norm_add_isometry_eq_of_mem_orthogonal hV x ⟨x, hx, rfl⟩
  refine ⟨G, inferInstance, ?_, ?_⟩
  · intro x hx
    refine ⟨L x, hXF ⟨x, hx, rfl⟩, ?_⟩
    change x + V 0 = x
    rw [map_zero, add_zero]
  · apply norm_one_sub_mul_mul_starProjection_le_of_forall (add_nonneg hr hε.le)
    rintro _ ⟨x, hxF, rfl⟩
    let p := F.starProjection (A x)
    have hp : p ∈ F := F.starProjection_apply_mem _
    have hJA : ‖T (J x) - J (A x)‖ ≤ ε / 2 * ‖x‖ := by
      have heq : T (J x) - J (A x) = T (V x.snd) - V (D x.snd) := by
        change T (x.fst + V x.snd) - (T x.fst + 0 + V (D x.snd)) = _
        simp only [map_add, add_zero, add_sub_add_left_eq_sub]
      rw [heq]
      exact (hTV x.snd).trans
        (mul_le_mul_of_nonneg_left (WithLp.norm_snd_le H x) (half_pos hε).le)
    have hsub : A x - p ∈ F ⊔ F.map A.toLinearMap :=
      Submodule.sub_mem _ (Submodule.mem_sup_right ⟨x, hxF, rfl⟩) (Submodule.mem_sup_left hp)
    have hc := norm_sub_starProjection_apply_le_of_norm_le hAF hxF
    change ‖T (J x) - G.starProjection (T (J x))‖ ≤ (r + ε) * ‖J x‖
    calc
      _ = Metric.infDist (T (J x)) (G : Set H) := by
        rw [← dist_eq_norm, G.dist_starProjection_eq_infDist]
      _ ≤ ‖T (J x) - J p‖ := by
        rw [← dist_eq_norm]
        exact Metric.infDist_le_dist_of_mem (show J p ∈ G from ⟨p, hp, rfl⟩)
      _ ≤ ‖T (J x) - J (A x)‖ + ‖J (A x - p)‖ := by
        rw [map_sub]
        exact norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ ε / 2 * ‖x‖ + (r + ε / 2) * ‖x‖ := by rw [hJE _ hsub]; exact add_le_add hJA hc
      _ = (r + ε) * ‖J x‖ := by rw [hJE _ (Submodule.mem_sup_left hxF)]; ring

omit [CompleteSpace K] in
/-- A diagonal supported on the left essential spectrum can be dropped from a
quasitriangular direct sum. -/
theorem isLocallyQuasitriangular_of_hilbertUpperTriangularOp_diagonalOp
    {T : H →L[ℂ] H} (b : HilbertBasis ℕ ℂ K) {d : ℕ → ℂ} (hd : Memℓp d ∞)
    (hₑ : ∀ n, d n ∈ leftEssentialSpectrum T)
    (hD : IsLocallyQuasitriangular (hilbertUpperTriangularOp T 0 (diagonalOp b d))) :
    IsLocallyQuasitriangular T := by
  have hD' : HasLocalInvariantDefectLe (hilbertUpperTriangularOp T 0 (diagonalOp b d)) 0 := by
    intro X hX ε hε
    simpa only [zero_add] using hD X hX ε hε
  intro X hX ε hε
  simpa only [zero_add] using (hD'.of_diagonalOp le_rfl b hd hₑ) X hX ε hε

end TransitiveOperators
