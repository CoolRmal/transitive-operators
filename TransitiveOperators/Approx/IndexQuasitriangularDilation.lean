module

public import TransitiveOperators.Approx.IndexQuasitriangularDiagonal

/-!
# Removing a summand with a compact isometric intertwining defect

The adjoint of the summand supplies a finite-dimensional space that absorbs the defect of the
dilation. Passing to its orthogonal complement makes the dilation nearly intertwining.
-/

@[expose] public section

noncomputable section

open ContinuousLinearMap
open scoped InnerProductSpace

namespace TransitiveOperators

variable {H H₀ K L : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup H₀] [InnerProductSpace ℂ H₀] [CompleteSpace H₀]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]

private theorem exists_finiteDimensional_norm_apply_orthogonal_le
    {C : K →L[ℂ] L} (hC : IsCompactOperator C)
    {B : K →L[ℂ] K} (hB : IsLocallyQuasitriangular B.adjoint) {η : ℝ} (hη : 0 < η) :
    ∃ (P : Submodule ℂ K) (_ : FiniteDimensional ℂ P),
      ∀ y ∈ Pᗮ, ‖C y‖ ≤ η * ‖y‖ ∧ ‖P.starProjection (B y)‖ ≤ η * ‖y‖ := by
  let D := C.adjoint.comp C
  have hD : IsCompactOperator D := hC.clm_comp C.adjoint
  obtain ⟨E, hE, hProj⟩ := exists_finiteDimensional_norm_one_sub_mul_le_of_isCompactOperator
    hD (show 0 < η ^ 2 by positivity)
  obtain ⟨P, hP, hEP, hBP⟩ := hB E hE η hη
  have hPself := (isStarProjection_starProjection (U := P)).isSelfAdjoint.star_eq
  have hBP' : ‖P.starProjection * B * (1 - P.starProjection)‖ ≤ η := by
    rw [← norm_star ((1 - P.starProjection) * B.adjoint * P.starProjection),
      star_mul, star_mul, star_sub, star_one, hPself] at hBP
    simpa only [← ContinuousLinearMap.star_eq_adjoint, star_star, mul_assoc] using hBP
  refine ⟨P, hP, fun y hy ↦ ?_⟩
  have hy0 : P.starProjection y = 0 := P.starProjection_apply_eq_zero_iff.mpr hy
  constructor
  · have hn : ‖((1 - P.starProjection) * D) y‖ ≤ η ^ 2 * ‖y‖ :=
      ((1 - P.starProjection) * D).le_of_opNorm_le (hProj P hEP) _
    have hinner : ‖C y‖ ^ 2 = (⟪((1 - P.starProjection) * D) y, y⟫_ℂ).re := by
      rw [← inner_self_eq_norm_sq (𝕜 := ℂ), sub_mul, one_mul, sub_apply, inner_sub_left]
      change (⟪C y, C y⟫_ℂ).re = (⟪D y, y⟫_ℂ - ⟪P.starProjection (D y), y⟫_ℂ).re
      rw [Submodule.inner_right_of_mem_orthogonal (P.starProjection_apply_mem _) hy, sub_zero]
      change (⟪C y, C y⟫_ℂ).re = (⟪C.adjoint (C y), y⟫_ℂ).re
      rw [ContinuousLinearMap.adjoint_inner_left]
    have hle : ‖C y‖ ^ 2 ≤ (η * ‖y‖) ^ 2 := by
      rw [hinner, mul_pow]
      have h₁ := re_inner_le_norm (𝕜 := ℂ) (((1 - P.starProjection) * D) y) y
      have h₂ := mul_le_mul_of_nonneg_right hn (norm_nonneg y)
      exact h₁.trans (by simpa only [pow_two, mul_assoc] using h₂)
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hle
  · simpa only [mul_apply_eq_comp, sub_apply, one_apply_eq_self, hy0, sub_zero] using
      (P.starProjection * B * (1 - P.starProjection)).le_of_opNorm_le hBP' y

omit [CompleteSpace H] [CompleteSpace H₀] [CompleteSpace K] in
private theorem norm_add_isometry_eq
    {E : Submodule ℂ H} {V : K →L[ℂ] H} (hV : ∀ y, V y ∈ Eᗮ)
    (i : H₀ →ₗᵢ[ℂ] H) (x : WithLp 2 (H₀ × K)) (hx : i x.fst ∈ E)
    (hiso : ‖V x.snd‖ = ‖x.snd‖) : ‖i x.fst + V x.snd‖ = ‖x‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [WithLp.prod_norm_sq_eq_of_L2]
  simpa only [sq, hiso, i.norm_map] using norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _
    (Submodule.inner_right_of_mem_orthogonal hx (hV x.snd))

omit [CompleteSpace H] [CompleteSpace K] in
private theorem apply_starProjection_snd_mem_orthogonal
    (P : Submodule ℂ K) (F : Submodule ℂ (WithLp 2 (H × K))) [F.HasOrthogonalProjection]
    (hPF : ∀ p ∈ P, WithLp.toLp 2 ((0 : H), p) ∈ F)
    (x : WithLp 2 (H × K)) (hx : x.snd ∈ Pᗮ) : (F.starProjection x).snd ∈ Pᗮ := by
  apply (Submodule.mem_orthogonal' P _).mpr
  intro p hp
  have h := F.starProjection_inner_eq_zero x (WithLp.toLp 2 ((0 : H), p)) (hPF p hp)
  rw [inner_sub_left, WithLp.prod_inner_apply, WithLp.prod_inner_apply] at h
  have hx' : ⟪x.ofLp.2, p⟫_ℂ = 0 := (Submodule.mem_orthogonal' P _).mp hx p hp
  change ⟪(F.starProjection x).ofLp.2, p⟫_ℂ = 0
  simpa only [WithLp.toLp_fst, WithLp.toLp_snd, inner_zero_right, zero_add, hx',
    zero_sub, neg_eq_zero] using h

omit [CompleteSpace H] [CompleteSpace K] in
private theorem compact_hilbertUpperTriangularOp_sub_of_compact
    (T : H →L[ℂ] H) {B B' : K →L[ℂ] K} (h : IsCompactOperator (B' - B)) :
    IsCompactOperator (hilbertUpperTriangularOp T 0 B' - hilbertUpperTriangularOp T 0 B) := by
  let e := WithLp.prodContinuousLinearEquiv 2 ℂ H K
  let inc := e.symm.toContinuousLinearMap.comp (inr ℂ H K)
  let proj := (snd ℂ H K).comp e.toContinuousLinearMap
  have heq : hilbertUpperTriangularOp T 0 B' - hilbertUpperTriangularOp T 0 B =
      inc.comp ((B' - B).comp proj) := by
    apply ContinuousLinearMap.ext
    intro x
    apply e.injective
    change (T x.fst + 0 - (T x.fst + 0), B' x.snd - B x.snd) = (0, B' x.snd - B x.snd)
    rw [sub_self]
  rw [heq]
  exact (h.comp_clm proj).clm_comp inc

omit [CompleteSpace H] in
/-- A compactly intertwined dilation can be removed from a quasitriangular direct sum when the
adjoint of the summand is quasitriangular. The approximate intertwining tolerance of the
dilation into the first summand bounds the resulting local defect. -/
theorem exists_finiteDimensional_le_defect_of_compact_dilation
    {T : H →L[ℂ] H} {B : K →L[ℂ] K} {N : L →L[ℂ] L} {a : ℝ} (ha : 0 ≤ a)
    {T₀ : H₀ →L[ℂ] H₀} (i : H₀ →ₗᵢ[ℂ] H) (hi : ∀ x, T (i x) = i (T₀ x))
    (W : K →ₗᵢ[ℂ] L) (hC : IsCompactOperator (N.comp W.toContinuousLinearMap -
      W.toContinuousLinearMap.comp B)) (hBa : IsLocallyQuasitriangular B.adjoint)
    (hTB : IsLocallyQuasitriangular (hilbertUpperTriangularOp T₀ 0 B))
    (hN : ∀ (E : Submodule ℂ H), FiniteDimensional ℂ E →
      ∀ (Y : Submodule ℂ L), FiniteDimensional ℂ Y → ∀ δ : ℝ, 0 < δ →
      ∃ V : L →L[ℂ] H, (∀ y, V y ∈ Eᗮ) ∧ ‖V‖ ≤ 1 ∧
        ∀ y ∈ Y, ‖V y‖ = ‖y‖ ∧ ‖T (V y) - V (N y)‖ ≤ (a + δ) * ‖y‖)
    (X : Submodule ℂ H₀) [FiniteDimensional ℂ X] {ε : ℝ} (hε : 0 < ε) :
    ∃ (G : Submodule ℂ H) (_ : FiniteDimensional ℂ G), X.map i.toLinearMap ≤ G ∧
      ‖(1 - G.starProjection) * T * G.starProjection‖ ≤ a + ε := by
  let η := ε / 4
  have hη : 0 < η := by dsimp [η]; positivity
  let C := N.comp W.toContinuousLinearMap - W.toContinuousLinearMap.comp B
  obtain ⟨P, hP, hCsmall⟩ :=
    exists_finiteDimensional_norm_apply_orthogonal_le (C := C) hC hBa hη
  let Q := 1 - P.starProjection
  let B' := Q * B * Q
  have hPc := isCompactOperator_starProjection P
  have hBc : IsCompactOperator (B' - B) := by
    have he : B' - B =
        - (P.starProjection * B) - B * P.starProjection + P.starProjection * B * P.starProjection :=
      by dsimp [B', Q]; noncomm_ring
    rw [he]
    exact ((hPc.comp_clm B).neg.sub (hPc.clm_comp B)).add ((hPc.comp_clm B).comp_clm _)
  let A := hilbertUpperTriangularOp T₀ 0 B'
  have hA : IsLocallyQuasitriangular A := by
    have h := hTB.add_isCompactOperator (compact_hilbertUpperTriangularOp_sub_of_compact T₀ hBc)
    change IsLocallyQuasitriangular
      (hilbertUpperTriangularOp T₀ 0 B + (A - hilbertUpperTriangularOp T₀ 0 B)) at h
    rwa [add_sub_cancel] at h
  let e := WithLp.prodContinuousLinearEquiv 2 ℂ H₀ K
  let inc₁ := e.symm.toContinuousLinearMap.comp (inl ℂ H₀ K)
  let inc₂ := e.symm.toContinuousLinearMap.comp (inr ℂ H₀ K)
  let fst := i.toContinuousLinearMap.comp
    ((ContinuousLinearMap.fst ℂ H₀ K).comp e.toContinuousLinearMap)
  let snd := (ContinuousLinearMap.snd ℂ H₀ K).comp e.toContinuousLinearMap
  let U := X.map inc₁.toLinearMap ⊔ P.map inc₂.toLinearMap
  obtain ⟨F, hF, hUF, hAF⟩ := hA U inferInstance η hη
  let F' := F ⊓ (Pᗮ.comap snd.toLinearMap)
  let E := (F ⊔ F.map A.toLinearMap).map fst.toLinearMap
  let Z := W.toContinuousLinearMap.comp snd
  let Y := (F ⊔ F.map A.toLinearMap).map Z.toLinearMap
  obtain ⟨V, hV, hV₁, hTV⟩ := hN E inferInstance Y inferInstance η hη
  let J := fst + V.comp Z
  let G := F'.map J.toLinearMap
  have hZmem (x : WithLp 2 (H₀ × K)) (hx : x ∈ F ⊔ F.map A.toLinearMap) : W x.snd ∈ Y :=
    ⟨x, hx, rfl⟩
  have hJE (x : WithLp 2 (H₀ × K)) (hx : x ∈ F ⊔ F.map A.toLinearMap) : ‖J x‖ = ‖x‖ := by
    refine norm_add_isometry_eq (V := V.comp W.toContinuousLinearMap) (fun y ↦ hV (W y)) i x
      ⟨x, hx, rfl⟩ ?_
    exact (hTV _ (hZmem x hx)).1.trans (W.norm_map _)
  have hB'_orth (y : K) : B' y ∈ Pᗮ := by
    change B (Q y) - P.starProjection (B (Q y)) ∈ Pᗮ
    exact Submodule.sub_starProjection_mem_orthogonal _
  have hPF (p : K) (hp : p ∈ P) : WithLp.toLp 2 ((0 : H₀), p) ∈ F :=
    hUF (Submodule.mem_sup_right ⟨p, hp, rfl⟩)
  refine ⟨G, inferInstance, ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    have ht : inc₁ x ∈ F' :=
      ⟨hUF (Submodule.mem_sup_left ⟨x, hx, rfl⟩), Pᗮ.zero_mem⟩
    refine ⟨inc₁ x, ht, ?_⟩
    change i x + V (W 0) = i x
    simp
  · apply norm_one_sub_mul_mul_starProjection_le_of_forall (add_nonneg ha hε.le)
    rintro _ ⟨x, hx, rfl⟩
    let p := F.starProjection (A x)
    have hp : p ∈ F' := ⟨F.starProjection_apply_mem _,
      apply_starProjection_snd_mem_orthogonal P F hPF _ (hB'_orth x.snd)⟩
    have hxorth : x.snd ∈ Pᗮ := hx.2
    have hdiff : N (W x.snd) - W (B' x.snd) = C x.snd + W (P.starProjection (B x.snd)) := by
      have hQ : Q x.snd = x.snd := by
        change x.snd - P.starProjection x.snd = x.snd
        rw [P.starProjection_apply_eq_zero_iff.mpr hxorth, sub_zero]
      have hB'snd : B' x.snd = B x.snd - P.starProjection (B x.snd) := by
        change Q (B (Q x.snd)) = _
        rw [hQ]
        rfl
      rw [hB'snd, map_sub]
      change N (W x.snd) - (W (B x.snd) - W (P.starProjection (B x.snd))) =
        (N (W x.snd) - W (B x.snd)) + W (P.starProjection (B x.snd))
      abel
    have hWd : ‖N (W x.snd) - W (B' x.snd)‖ ≤ (η + η) * ‖x.snd‖ := by
      rw [hdiff, add_mul]
      refine (norm_add_le _ _).trans (add_le_add (hCsmall _ hxorth).1 ?_)
      rw [W.norm_map]
      exact (hCsmall _ hxorth).2
    have hJA : ‖T (J x) - J (A x)‖ ≤ (a + η + (η + η)) * ‖x‖ := by
      have heq : T (J x) - J (A x) = T (V (W x.snd)) - V (W (B' x.snd)) := by
        change T (i x.fst + V (W x.snd)) - (i (T₀ x.fst + 0) + V (W (B' x.snd))) = _
        simp only [map_add T, hi, add_zero, add_sub_add_left_eq_sub]
      rw [heq]
      calc
        _ ≤ ‖T (V (W x.snd)) - V (N (W x.snd))‖ + ‖V (N (W x.snd)) - V (W (B' x.snd))‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ ≤ (a + η) * ‖x.snd‖ + (η + η) * ‖x.snd‖ := by
          rw [← map_sub V]
          refine add_le_add ?_ ((V.le_of_opNorm_le hV₁ _).trans ?_)
          · simpa only [W.norm_map] using (hTV _ (hZmem x (Submodule.mem_sup_left hx.1))).2
          · simpa only [one_mul] using hWd
        _ ≤ _ := by
          rw [← add_mul]
          exact mul_le_mul_of_nonneg_left (WithLp.norm_snd_le H₀ x) (by positivity)
    have hsub : A x - p ∈ F ⊔ F.map A.toLinearMap :=
      Submodule.sub_mem _ (Submodule.mem_sup_right ⟨x, hx.1, rfl⟩) (Submodule.mem_sup_left hp.1)
    have hc := norm_sub_starProjection_apply_le_of_norm_le hAF hx.1
    change ‖T (J x) - G.starProjection (T (J x))‖ ≤ (a + ε) * ‖J x‖
    calc
      _ = Metric.infDist (T (J x)) (G : Set H) := by
        rw [← dist_eq_norm, G.dist_starProjection_eq_infDist]
      _ ≤ ‖T (J x) - J p‖ := by
        rw [← dist_eq_norm]
        exact Metric.infDist_le_dist_of_mem (show J p ∈ G from ⟨p, hp, rfl⟩)
      _ ≤ ‖T (J x) - J (A x)‖ + ‖J (A x - p)‖ := by
        rw [map_sub]
        exact norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ (a + η + (η + η)) * ‖x‖ + η * ‖x‖ := by
        rw [hJE _ hsub]
        exact add_le_add hJA hc
      _ = (a + ε) * ‖J x‖ := by
        rw [hJE _ (Submodule.mem_sup_left hx.1)]
        dsimp [η]
        ring

end TransitiveOperators
