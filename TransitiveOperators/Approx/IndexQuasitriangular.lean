module

public import TransitiveOperators.Approx.TwoBlockModel
public import TransitiveOperators.Approx.Krylov
public import TransitiveOperators.Approx.Similarity
public import TransitiveOperators.Approx.TriangularSpectrum

/-!
# Local quasitriangularity and perturbations

Basic reductions for the spectral characterization of quasitriangularity:
finite-dimensional subspaces can capture the image of a compact operator to
arbitrary accuracy, and local quasitriangularity is invariant under compact
perturbations and closed in the operator norm.
-/

@[expose] public section

noncomputable section

open Set Topology
open scoped InnerProductSpace

namespace TransitiveOperators

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in
/-- Finite-dimensional subspaces can be enlarged with almost-invariance defect bounded, up to an
arbitrarily small increase, by `r`. -/
def HasLocalInvariantDefectLe (T : H →L[ℂ] H) (r : ℝ) : Prop :=
  ∀ X : Submodule ℂ H, FiniteDimensional ℂ X → ∀ ε : ℝ, 0 < ε →
    ∃ (F : Submodule ℂ H) (_ : FiniteDimensional ℂ F), X ≤ F ∧
      ‖(1 - F.starProjection) * T * F.starProjection‖ ≤ r + ε

theorem HasLocalInvariantDefectLe.conjStarAlgEquiv {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] {T : H →L[ℂ] H} {r : ℝ}
    (hT : HasLocalInvariantDefectLe T r) (e : H ≃ₗᵢ[ℂ] K) :
    HasLocalInvariantDefectLe (e.conjStarAlgEquiv T) r := by
  intro X _ ε hε
  let Y := X.map e.symm.toLinearEquiv.toLinearMap
  obtain ⟨F, hF, hYF, hTF⟩ := hT Y inferInstance ε hε
  let E := F.map e.toLinearEquiv.toLinearMap
  refine ⟨E, inferInstance, ?_, ?_⟩
  · intro x hx
    refine ⟨e.symm x, hYF ⟨x, hx, rfl⟩, e.apply_symm_apply x⟩
  · rw [show E.starProjection = e.conjStarAlgEquiv F.starProjection from
      (conjStarAlgEquiv_starProjection e F).symm, ← map_one e.conjStarAlgEquiv, ← map_sub,
      ← map_mul, ← map_mul, norm_conjStarAlgEquiv]
    exact hTF

omit [CompleteSpace H] in
/-- An invertible bounded change of coordinates preserves local quasitriangularity. -/
theorem IsLocallyQuasitriangular.conjContinuousAlgEquiv {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] {T : H →L[ℂ] H} (hT : IsLocallyQuasitriangular T)
    (e : H ≃L[ℂ] K) : IsLocallyQuasitriangular (e.conjContinuousAlgEquiv T) := by
  intro X _ ε hε
  let Y := X.map e.symm.toLinearEquiv.toLinearMap
  let a := ‖e.toContinuousLinearMap‖
  let b := ‖e.symm.toContinuousLinearMap‖
  let δ := ε / (a * b + 1)
  have ha : 0 ≤ a := norm_nonneg _
  have hb : 0 ≤ b := norm_nonneg _
  have hδ : 0 < δ := div_pos hε (by positivity)
  have hab : a * b * δ ≤ ε := by
    have heq : δ * (a * b + 1) = ε := div_mul_cancel₀ _ (by positivity)
    nlinarith
  obtain ⟨F, hF, hYF, hTF⟩ := hT Y inferInstance δ hδ
  let E := F.map e.toLinearEquiv.toLinearMap
  refine ⟨E, inferInstance, ?_, ?_⟩
  · intro x hx
    exact ⟨e.symm x, hYF ⟨x, hx, rfl⟩, e.apply_symm_apply x⟩
  refine norm_one_sub_mul_mul_starProjection_le_of_forall hε.le fun x hx => ?_
  obtain ⟨y, hy, rfl⟩ := hx
  change ‖(e.conjContinuousAlgEquiv T) (e y) -
    E.starProjection ((e.conjContinuousAlgEquiv T) (e y))‖ ≤ ε * ‖e y‖
  rw [ContinuousLinearEquiv.conjContinuousAlgEquiv_apply_apply, e.symm_apply_apply]
  have hmem : e (F.starProjection (T y)) ∈ E := ⟨_, F.starProjection_apply_mem _, rfl⟩
  have hyb : ‖y‖ ≤ b * ‖e y‖ := by
    simpa using e.symm.toContinuousLinearMap.le_opNorm (e y)
  calc
    ‖e (T y) - E.starProjection (e (T y))‖ = Metric.infDist (e (T y)) (E : Set K) := by
      rw [← dist_eq_norm, E.dist_starProjection_eq_infDist]
    _ ≤ dist (e (T y)) (e (F.starProjection (T y))) := Metric.infDist_le_dist_of_mem hmem
    _ ≤ a * ‖T y - F.starProjection (T y)‖ := by
      rw [dist_eq_norm, ← map_sub]
      exact e.toContinuousLinearMap.le_opNorm _
    _ ≤ a * (δ * ‖y‖) := mul_le_mul_of_nonneg_left
      (norm_sub_starProjection_apply_le_of_norm_le hTF hy) ha
    _ ≤ a * (δ * (b * ‖e y‖)) := by gcongr
    _ = a * b * δ * ‖e y‖ := by ring
    _ ≤ ε * ‖e y‖ := mul_le_mul_of_nonneg_right hab (norm_nonneg _)

/-- The image of a compact operator is uniformly approximated by the projection onto a
sufficiently large finite-dimensional subspace. -/
theorem exists_finiteDimensional_norm_one_sub_mul_le_of_isCompactOperator
    {K : H →L[ℂ] H} (hK : IsCompactOperator K) {r : ℝ} (hr : 0 < r) :
    ∃ (E : Submodule ℂ H) (_ : FiniteDimensional ℂ E),
      ∀ (F : Submodule ℂ H) [F.HasOrthogonalProjection], E ≤ F →
        ‖(1 - F.starProjection) * K‖ ≤ r := by
  have hs : IsCompact (closure (K '' Metric.closedBall (0 : H) 1)) :=
    hK.isCompact_closure_image_closedBall 1
  obtain ⟨u, _, hu, hcover⟩ := exists_finite_cover_balls_of_isCompact_closure hs hr
  refine ⟨Submodule.span ℂ u, FiniteDimensional.span_of_finite ℂ hu, ?_⟩
  intro F _ hF
  have h1 : ∀ y : H, ‖y‖ ≤ 1 → ‖((1 - F.starProjection) * K) y‖ ≤ r := by
    intro y hy
    have hy' : K y ∈ K '' Metric.closedBall (0 : H) 1 := ⟨y, by simpa using hy, rfl⟩
    obtain ⟨z, hz, hyz⟩ := Set.mem_iUnion₂.mp (hcover hy')
    have hzF : z ∈ F := hF (Submodule.subset_span hz)
    have hz0 : (1 - F.starProjection : H →L[ℂ] H) z = 0 := by
      simp [F.starProjection_eq_self_iff.mpr hzF]
    have hproj : ‖(1 - F.starProjection : H →L[ℂ] H)‖ ≤ 1 :=
      (isStarProjection_starProjection (U := F)).one_sub.norm_le
    calc
      ‖((1 - F.starProjection) * K) y‖ =
          ‖(1 - F.starProjection : H →L[ℂ] H) (K y - z)‖ := by simp [map_sub, hz0]
      _ ≤ 1 * ‖K y - z‖ :=
        (ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul_of_nonneg_right hproj (norm_nonneg _))
      _ ≤ r := by simpa [dist_eq_norm] using (Metric.mem_ball.mp hyz).le
  refine ContinuousLinearMap.opNorm_le_bound _ hr.le fun x => ?_
  by_cases hx : x = 0
  · simp [hx]
  have hx' : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hy : ‖(↑(‖x‖⁻¹) : ℂ) • x‖ ≤ 1 := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr hx'.le), inv_mul_cancel₀ hx'.ne']
  have hk := h1 _ hy
  rw [map_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr hx'.le), inv_mul_eq_div] at hk
  exact (div_le_iff₀ hx').mp hk

private theorem norm_one_sub_mul_mul_le_norm (F : Submodule ℂ H)
    [F.HasOrthogonalProjection] (A : H →L[ℂ] H) :
    ‖(1 - F.starProjection) * A * F.starProjection‖ ≤ ‖A‖ := by
  have h1 : ‖(1 - F.starProjection : H →L[ℂ] H)‖ ≤ 1 :=
    (isStarProjection_starProjection (U := F)).one_sub.norm_le
  calc
    _ ≤ (‖(1 - F.starProjection : H →L[ℂ] H)‖ * ‖A‖) * ‖F.starProjection‖ :=
      (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
    _ ≤ (1 * ‖A‖) * 1 := by
      gcongr
      exact F.starProjection_norm_le
    _ = _ := by simp

/-- Locally quasitriangular operators form a norm-closed set. -/
theorem isClosed_setOf_isLocallyQuasitriangular :
    IsClosed {T : H →L[ℂ] H | IsLocallyQuasitriangular T} := by
  refine isClosed_of_closure_subset fun T hT => ?_
  intro X hX ε hε
  obtain ⟨A, hA, hdist⟩ := Metric.mem_closure_iff.mp hT (ε / 2) (by positivity)
  have hdist' : ‖T - A‖ ≤ ε / 2 := by simpa only [dist_eq_norm] using hdist.le
  obtain ⟨F, hF, hXF, hFε⟩ := hA X hX (ε / 2) (by positivity)
  refine ⟨F, hF, hXF, ?_⟩
  rw [show T = A + (T - A) by abel, mul_add, add_mul]
  apply (norm_add_le _ _).trans
  linarith [norm_one_sub_mul_mul_le_norm F (T - A)]

/-- Compact additive perturbations preserve local quasitriangularity. -/
theorem IsLocallyQuasitriangular.add_isCompactOperator {T K : H →L[ℂ] H}
    (hT : IsLocallyQuasitriangular T) (hK : IsCompactOperator K) :
    IsLocallyQuasitriangular (T + K) := by
  intro X hX ε hε
  obtain ⟨E, hE, hKε⟩ := exists_finiteDimensional_norm_one_sub_mul_le_of_isCompactOperator
    hK (show 0 < ε / 2 by positivity)
  obtain ⟨F, hF, hXF, hFε⟩ := hT (X ⊔ E) inferInstance (ε / 2) (by positivity)
  refine ⟨F, hF, le_sup_left.trans hXF, ?_⟩
  have hbound : ‖(1 - F.starProjection) * K * F.starProjection‖ ≤ ε / 2 :=
    calc
      _ ≤ ‖(1 - F.starProjection) * K‖ * ‖F.starProjection‖ := norm_mul_le _ _
      _ ≤ (ε / 2) * 1 := by
        gcongr
        · exact hKε F (le_sup_right.trans hXF)
        · exact F.starProjection_norm_le
      _ = _ := mul_one _
  rw [mul_add, add_mul]
  exact (norm_add_le _ _).trans (by linarith)

theorem isLocallyQuasitriangular_add_isCompactOperator_iff {T K : H →L[ℂ] H}
    (hK : IsCompactOperator K) :
    IsLocallyQuasitriangular (T + K) ↔ IsLocallyQuasitriangular T :=
  ⟨fun h => by
    have h' : IsLocallyQuasitriangular (T + K + -K) := h.add_isCompactOperator hK.neg
    rwa [add_neg_cancel_right] at h', fun h => h.add_isCompactOperator hK⟩

/-- A locally quasitriangular operator bounded below is invertible. -/
theorem IsLocallyQuasitriangular.isUnit_of_boundedBelow {T : H →L[ℂ] H}
    (hT : IsLocallyQuasitriangular T) {c : ℝ} (hc : 0 < c)
    (hbelow : ∀ x : H, c * ‖x‖ ≤ ‖T x‖) : IsUnit T := by
  apply ContinuousLinearMap.isUnit_iff_bijective.mpr
  have hinj : Function.Injective T := by
    intro x y h
    have hxy := hbelow (x - y)
    rw [map_sub, h, sub_self, norm_zero] at hxy
    exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm (by nlinarith) (norm_nonneg _)))
  refine ⟨hinj, ?_⟩
  have hcl : IsClosed (T.range : Set H) :=
    isClosed_range_of_bound_orthogonal (F := ⊥) fun x _ => by
      rw [← div_eq_inv_mul, le_div_iff₀ hc, mul_comm]
      exact hbelow x
  let : CompleteSpace T.range := hcl.completeSpace_coe
  have hz : T.rangeᗮ = ⊥ := by
    refine (Submodule.eq_bot_iff _).mpr fun y hy => ?_
    let X := ℂ ∙ y
    obtain ⟨F, hF, hXF, hdef⟩ := hT X inferInstance (c / 2) (half_pos hc)
    have hyF : y ∈ F := hXF (Submodule.mem_span_singleton_self y)
    let B := compressTo F T
    have hnorm (x : F) : (c / 2) * ‖x‖ ≤ ‖B x‖ := by
      have hTx := hbelow (x : H)
      have hdiff := norm_sub_starProjection_apply_le_of_norm_le hdef x.prop
      have hsum := norm_add_le (T (x : H) - F.starProjection (T (x : H)))
        (F.starProjection (T (x : H)))
      rw [sub_add_cancel] at hsum
      change (c / 2) * ‖(x : H)‖ ≤ ‖F.starProjection (T (x : H))‖
      linarith
    have hinjB : Function.Injective B := by
      intro x z he
      have hh := hnorm (x - z)
      rw [map_sub, he, sub_self, norm_zero] at hh
      exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm (by nlinarith) (norm_nonneg _)))
    obtain ⟨x, hx⟩ := LinearMap.surjective_of_injective (f := B.toLinearMap) hinjB ⟨y, hyF⟩
    have hx' : F.starProjection (T (x : H)) = y := congrArg Subtype.val hx
    have hy' := (T.range.mem_orthogonal y).mp hy _
      (show T (x : H) ∈ T.range from ⟨x, rfl⟩)
    have horth := F.starProjection_inner_eq_zero (T (x : H)) y hyF
    rw [inner_sub_left, hx', hy', zero_sub, neg_eq_zero] at horth
    exact inner_self_eq_zero.mp horth
  have htop : T.range = ⊤ := by
    rw [← Submodule.orthogonal_orthogonal T.range, hz, Submodule.bot_orthogonal_eq_top]
  exact LinearMap.range_eq_top.mp htop

omit [CompleteSpace H] in
/-- If the power growth on one vector is slower than `r ^ n`, its Krylov chain has
arbitrarily late stages of almost-invariance defect at most `r`. -/
theorem exists_ge_krylov_err_le_of_tendsto_norm_pow_apply_div (T : H →L[ℂ] H) (y : H)
    {r : ℝ} (hr : 0 < r)
    (hT : Filter.Tendsto (fun n : ℕ => ‖(T ^ n) y‖ / r ^ n) Filter.atTop (𝓝 0)) (m : ℕ) :
    ∃ k ≥ m, ‖(1 - (krylovSpace T y k).starProjection) * T *
      (krylovSpace T y k).starProjection‖ ≤ r := by
  by_contra h
  push Not at h
  let d := fun k => ‖(T ^ k) y - (krylovSpace T y k).starProjection ((T ^ k) y)‖
  let a := fun k =>
    ‖(1 - (krylovSpace T y k).starProjection) * T * (krylovSpace T y k).starProjection‖
  have ha (k : ℕ) (hk : m ≤ k) : r < a k := h k hk
  have hdm : 0 < d m := by
    by_contra hm
    have hmem : (T ^ m) y ∈ krylovSpace T y m := by
      apply (krylovSpace T y m).starProjection_eq_self_iff.mp
      symm
      exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm (not_lt.mp hm) (norm_nonneg _)))
    have heq : krylovSpace T y (m + 1) = krylovSpace T y m := by
      rw [krylovSpace_succ, sup_eq_left, Submodule.span_singleton_le_iff_mem]
      exact hmem
    have hzero : a m = 0 := by
      apply norm_eq_zero.mpr
      ext z
      have hz := apply_mem_krylovSpace_succ T y
        ((krylovSpace T y m).starProjection_apply_mem z)
      rw [heq] at hz
      simp [(krylovSpace T y m).starProjection_eq_self_iff.mpr hz]
    exact hr.not_ge ((ha m le_rfl).le.trans_eq hzero)
  have hstep (k : ℕ) : d k * a (k + 1) ≤ d (k + 1) :=
    norm_sub_starProjection_mul_norm_le T y k
  have hlower (i : ℕ) : r ^ i * d m ≤ d (m + i) := by
    induction i with
    | zero => simp
    | succ i ih =>
      calc
        r ^ (i + 1) * d m = (r ^ i * d m) * r := by ring
        _ ≤ d (m + i) * r := mul_le_mul_of_nonneg_right ih hr.le
        _ ≤ d (m + i) * a (m + i + 1) :=
          mul_le_mul_of_nonneg_left (ha _ (by omega)).le (norm_nonneg _)
        _ ≤ d (m + (i + 1)) := hstep _
  have hb (n : ℕ) (hn : m ≤ n) : d m / r ^ m ≤ ‖(T ^ n) y‖ / r ^ n := by
    obtain ⟨i, rfl⟩ : ∃ i, n = m + i := ⟨n - m, by omega⟩
    apply (div_le_div_iff₀ (pow_pos hr _) (pow_pos hr _)).mpr
    rw [pow_add]
    calc
      d m * (r ^ m * r ^ i) = r ^ m * (r ^ i * d m) := by ring
      _ ≤ r ^ m * ‖(T ^ (m + i)) y‖ :=
        mul_le_mul_of_nonneg_left ((hlower i).trans (norm_sub_starProjection_apply_le _ _))
          (by positivity)
      _ = _ := mul_comm _ _
  have he := (hT.eventually_lt_const (show (0 : ℝ) < d m / r ^ m by positivity)).and
    (Filter.eventually_ge_atTop m)
  obtain ⟨n, hlt, hmn⟩ := he.exists
  exact hlt.not_ge (hb n hmn)

/-- Replace approximate containment of a finite-dimensional space by exact containment.
The replacement changes the orthogonal projection by at most three times the initial defect. -/
theorem exists_finiteDimensional_le_norm_starProjection_sub_le
    (X F : Submodule ℂ H) [FiniteDimensional ℂ X] [FiniteDimensional ℂ F]
    {d : ℝ} (hd : 0 ≤ d) (hd' : d ≤ 1 / 2)
    (hXF : ∀ x ∈ X, ‖x - F.starProjection x‖ ≤ d * ‖x‖) :
    ∃ (E : Submodule ℂ H) (_ : FiniteDimensional ℂ E), X ≤ E ∧
      ‖E.starProjection - F.starProjection‖ ≤ 3 * d := by
  let V := X.map F.starProjection.toLinearMap
  let W := F ⊓ Vᗮ
  have hV : V ≤ F := by
    rintro _ ⟨x, -, rfl⟩
    exact F.starProjection_apply_mem x
  have hW : W ≤ Xᗮ := by
    intro w hw
    have hwF : w ∈ F := hw.1
    have hwV : w ∈ Vᗮ := hw.2
    refine (X.mem_orthogonal w).mpr fun x hx => ?_
    have hxV : F.starProjection x ∈ V := ⟨x, hx, rfl⟩
    have h1 := (V.mem_orthogonal w).mp hwV _ hxV
    have h2 := (F.mem_orthogonal' (x - F.starProjection x)).mp
      (Submodule.sub_starProjection_mem_orthogonal _) _ hwF
    rw [inner_sub_left, h1, sub_zero] at h2
    exact h2
  have hWV : W ≤ Vᗮ := inf_le_right
  have hVW : V ⟂ W := (Submodule.isOrtho_iff_le.mpr hWV).symm
  have hXW : X ⟂ W := (Submodule.isOrtho_iff_le.mpr hW).symm
  have hF : V ⊔ W = F := by
    refine le_antisymm (sup_le hV inf_le_left) fun y hy => ?_
    have hyV : V.starProjection y ∈ V := V.starProjection_apply_mem y
    have hyW : y - V.starProjection y ∈ W :=
      ⟨F.sub_mem hy (hV hyV), Submodule.sub_starProjection_mem_orthogonal y⟩
    have h := Submodule.add_mem_sup hyV hyW
    rwa [add_sub_cancel] at h
  refine ⟨X ⊔ W, inferInstance, le_sup_left, ?_⟩
  have hdiff : (X ⊔ W).starProjection - F.starProjection = X.starProjection - V.starProjection := by
    calc
      _ = (X.starProjection + W.starProjection) - (V.starProjection + W.starProjection) :=
        congrArg₂ Sub.sub (starProjection_eq_add_of_isOrtho hXW rfl)
          (starProjection_eq_add_of_isOrtho hVW hF)
      _ = _ := by abel
  have hVX : ‖(1 - V.starProjection) * X.starProjection‖ ≤ d := by
    refine ContinuousLinearMap.opNorm_le_bound _ hd fun y => ?_
    let x := X.starProjection y
    have hx : x ∈ X := X.starProjection_apply_mem y
    have hxV : F.starProjection x ∈ V := ⟨x, hx, rfl⟩
    calc
      ‖((1 - V.starProjection) * X.starProjection) y‖ = ‖x - V.starProjection x‖ := rfl
      _ ≤ ‖x - F.starProjection x‖ := by
        rw [← dist_eq_norm, V.dist_starProjection_eq_infDist]
        simpa only [dist_eq_norm] using Metric.infDist_le_dist_of_mem hxV
      _ ≤ d * ‖x‖ := hXF x hx
      _ ≤ d * ‖y‖ := mul_le_mul_of_nonneg_left (X.norm_starProjection_apply_le y) hd
  have hXV : ‖(1 - X.starProjection) * V.starProjection‖ ≤ 2 * d := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y => ?_
    obtain ⟨x, hx, hx'⟩ := V.starProjection_apply_mem y
    change F.starProjection x = V.starProjection y at hx'
    have hxlo : ‖x‖ ≤ 2 * ‖V.starProjection y‖ := by
      have h := norm_add_le (F.starProjection x) (x - F.starProjection x)
      rw [add_sub_cancel] at h
      have h1 := hXF x hx
      have h2 := mul_le_mul_of_nonneg_right hd' (norm_nonneg x)
      linarith [congrArg norm hx']
    calc
      ‖((1 - X.starProjection) * V.starProjection) y‖ =
          ‖F.starProjection x - X.starProjection (F.starProjection x)‖ := by
        change ‖(1 - X.starProjection : H →L[ℂ] H) (V.starProjection y)‖ = _
        rw [← hx']
        rfl
      _ ≤ ‖F.starProjection x - x‖ := by
        rw [← dist_eq_norm, X.dist_starProjection_eq_infDist]
        simpa only [dist_eq_norm] using Metric.infDist_le_dist_of_mem hx
      _ ≤ d * ‖x‖ := by simpa only [norm_sub_rev] using hXF x hx
      _ ≤ (2 * d) * ‖y‖ := by
        have hy := V.norm_starProjection_apply_le y
        calc d * ‖x‖ ≤ d * (2 * ‖V.starProjection y‖) :=
              mul_le_mul_of_nonneg_left hxlo hd
          _ ≤ 2 * d * ‖y‖ := by rw [← mul_assoc, mul_comm d 2]; gcongr
  have hVX' : ‖X.starProjection * (1 - V.starProjection)‖ ≤ d := by
    have hX := (isStarProjection_starProjection (U := X)).isSelfAdjoint.star_eq
    have hV' := (isStarProjection_starProjection (U := V)).isSelfAdjoint.star_eq
    rwa [← norm_star ((1 - V.starProjection) * X.starProjection),
      star_mul, star_sub, star_one, hX, hV'] at hVX
  rw [hdiff, show X.starProjection - V.starProjection =
    X.starProjection * (1 - V.starProjection) - (1 - X.starProjection) * V.starProjection by
      noncomm_ring]
  exact (norm_sub_le _ _).trans (by linarith)

/-- A projection approximation to finitely many test vectors suffices for exact finite-dimensional
containment with arbitrarily little increase in the almost-invariance defect. -/
theorem exists_finiteDimensional_le_err_le_add_of_approximates_finite
    {T : H →L[ℂ] H} {r : ℝ}
    (hT : ∀ u : Set H, u.Finite → ∀ d : ℝ, 0 < d →
      ∃ (F : Submodule ℂ H) (_ : FiniteDimensional ℂ F),
        (∀ u₀ ∈ u, ‖u₀ - F.starProjection u₀‖ ≤ d) ∧
        ‖(1 - F.starProjection) * T * F.starProjection‖ ≤ r)
    (X : Submodule ℂ H) [FiniteDimensional ℂ X] {ε : ℝ} (hε : 0 < ε) :
    ∃ (E : Submodule ℂ H) (_ : FiniteDimensional ℂ E), X ≤ E ∧
      ‖(1 - E.starProjection) * T * E.starProjection‖ ≤ r + ε := by
  let d := min (1 / 2) (ε / (6 * (‖T‖ + 1)))
  have hd : 0 < d := lt_min (by norm_num) (by positivity)
  have hd' : d ≤ 1 / 2 := min_le_left _ _
  have hdc : d * (6 * (‖T‖ + 1)) ≤ ε :=
    (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  have hcompact : IsCompact (Subtype.val '' Metric.closedBall (0 : X) 1) :=
    (isCompact_closedBall (0 : X) 1).image continuous_subtypeVal
  obtain ⟨s, -, hs, hcover⟩ := hcompact.finite_cover_balls (half_pos hd)
  obtain ⟨F, hF, hsF, hTF⟩ := hT s hs (d / 2) (half_pos hd)
  have hFX : ∀ x ∈ X, ‖x - F.starProjection x‖ ≤ d * ‖x‖ := by
    have hu : ∀ x ∈ X, ‖x‖ ≤ 1 → ‖x - F.starProjection x‖ ≤ d := by
      intro x hx hx'
      have hmem : x ∈ Subtype.val '' Metric.closedBall (0 : X) 1 :=
        ⟨⟨x, hx⟩, by simpa using hx', rfl⟩
      obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.mp (hcover hmem)
      have hdist : ‖x - y‖ ≤ d / 2 := by
        simpa only [dist_eq_norm] using (Metric.mem_ball.mp hxy).le
      have htri := norm_add_le ((1 - F.starProjection : H →L[ℂ] H) (x - y))
        ((1 - F.starProjection : H →L[ℂ] H) y)
      rw [← map_add, sub_add_cancel] at htri
      change ‖x - F.starProjection x‖ ≤
        ‖x - y - F.starProjection (x - y)‖ + ‖y - F.starProjection y‖ at htri
      linarith [norm_sub_starProjection_apply_le F (x - y), hsF y hy]
    intro x hx
    by_cases hx' : x = 0
    · simp [hx']
    have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx'
    let c : ℂ := ↑(‖x‖⁻¹)
    have hc : ‖c‖ = ‖x‖⁻¹ := by
      rw [show c = ((‖x‖⁻¹ : ℝ) : ℂ) by rfl, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (by positivity)]
    have h := hu (c • x) (X.smul_mem c hx) (by
      rw [norm_smul, hc, inv_mul_cancel₀ hxpos.ne'])
    rw [map_smul, ← smul_sub, norm_smul, hc, ← div_eq_inv_mul] at h
    exact (div_le_iff₀ hxpos).mp h
  obtain ⟨E, hE, hXE, hEF⟩ :=
    exists_finiteDimensional_le_norm_starProjection_sub_le X F hd.le hd' hFX
  refine ⟨E, hE, hXE, ?_⟩
  let P := E.starProjection
  let Q := F.starProjection
  have hP : ‖1 - P‖ ≤ 1 := (isStarProjection_starProjection (U := E)).one_sub.norm_le
  have hQ : ‖Q‖ ≤ 1 := F.starProjection_norm_le
  have hsplit : (1 - P) * T * P = (1 - Q) * T * Q +
      ((1 - P) * T * (P - Q) - (P - Q) * T * Q) := by noncomm_ring
  have h₁ : ‖(1 - P) * T * (P - Q)‖ ≤ ‖T‖ * (3 * d) := by
    calc
      _ ≤ ‖1 - P‖ * ‖T‖ * ‖P - Q‖ := norm_mul₃_le
      _ ≤ 1 * ‖T‖ * (3 * d) := by gcongr
      _ = _ := by rw [one_mul]
  have h₂ : ‖(P - Q) * T * Q‖ ≤ (3 * d) * ‖T‖ := by
    calc
      _ ≤ ‖P - Q‖ * ‖T‖ * ‖Q‖ := norm_mul₃_le
      _ ≤ (3 * d) * ‖T‖ * 1 := by gcongr
      _ = _ := by rw [mul_one]
  change ‖(1 - P) * T * P‖ ≤ r + ε
  rw [hsplit]
  refine (norm_add_le _ _).trans ?_
  nlinarith [norm_sub_le ((1 - P) * T * (P - Q)) ((P - Q) * T * Q)]

/-- A cyclic operator with slow growth on its cyclic vector has small local almost-invariance
defect. The constant shift has no effect on this defect. -/
theorem exists_finiteDimensional_le_err_le_add_of_cyclic
    (T : H →L[ℂ] H) (y : H) (μ : ℂ) {r : ℝ} (hr : 0 < r)
    (hcyc : Dense (⋃ n : ℕ, (krylovSpace (T - μ • 1) y n : Set H)))
    (hT : Filter.Tendsto (fun n : ℕ => ‖((T - μ • 1) ^ n) y‖ / r ^ n) Filter.atTop (𝓝 0))
    (X : Submodule ℂ H) [FiniteDimensional ℂ X] {ε : ℝ} (hε : 0 < ε) :
    ∃ (E : Submodule ℂ H) (_ : FiniteDimensional ℂ E), X ≤ E ∧
      ‖(1 - E.starProjection) * T * E.starProjection‖ ≤ r + ε := by
  classical
  let A := T - μ • 1
  apply exists_finiteDimensional_le_err_le_add_of_approximates_finite _ X hε
  intro u hu d hd
  have hnear : ∀ x ∈ u, ∃ n : ℕ, ‖x - (krylovSpace A y n).starProjection x‖ ≤ d := by
    intro x _
    obtain ⟨z, hz, hxz⟩ := Metric.mem_closure_iff.mp (hcyc x) d hd
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hz
    refine ⟨n, ?_⟩
    calc
      _ = Metric.infDist x (krylovSpace A y n : Set H) := by
        rw [← dist_eq_norm, (krylovSpace A y n).dist_starProjection_eq_infDist]
      _ ≤ dist x z := Metric.infDist_le_dist_of_mem hn
      _ ≤ d := hxz.le
  choose f hf using hnear
  let f' (x : {x // x ∈ hu.toFinset}) : ℕ := f x.val (hu.mem_toFinset.mp x.property)
  let m := hu.toFinset.attach.sup f'
  obtain ⟨k, hk, herr⟩ := exists_ge_krylov_err_le_of_tendsto_norm_pow_apply_div A y hr hT m
  let F := krylovSpace A y k
  refine ⟨F, inferInstance, ?_, ?_⟩
  · intro x hx
    have hx' : x ∈ hu.toFinset := hu.mem_toFinset.mpr hx
    have hfm : f x hx ≤ m := Finset.le_sup (f := f') (Finset.mem_attach hu.toFinset ⟨x, hx'⟩)
    exact (norm_sub_starProjection_le_of_le (krylovSpace_mono A y (hfm.trans hk)) x).trans (hf x hx)
  · have hPA : (1 - F.starProjection) * A * F.starProjection =
        (1 - F.starProjection) * T * F.starProjection := by
      have hP := (isStarProjection_starProjection (U := F)).one_sub_mul_self
      simp [A, mul_sub, sub_mul, hP]
    rwa [← hPA]

/-- A strongly dense family of closed invariant subspaces on which the local defect is at most `r`
gives the same bound on the entire Hilbert space. Density is tested on finite sets of vectors. -/
theorem hasLocalInvariantDefectLe_of_approximating_invariant_subspaces
    {T : H →L[ℂ] H} {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ u : Set H, u.Finite → ∀ d : ℝ, 0 < d →
      ∃ (M : ClosedSubmodule ℂ H), Set.MapsTo T M M ∧
        HasLocalInvariantDefectLe (compressTo M.toSubmodule T) r ∧
        (∀ v ∈ u, ‖v - M.toSubmodule.starProjection v‖ ≤ d)) :
    HasLocalInvariantDefectLe T r := by
  intro X hX ε hε
  have hbound := exists_finiteDimensional_le_err_le_add_of_approximates_finite
    (T := T) (r := r + ε / 2) ?_ X (half_pos hε)
  · obtain ⟨E, hE, hXE, hT⟩ := hbound
    exact ⟨E, hE, hXE, hT.trans (by linarith)⟩
  intro u hu d hd
  obtain ⟨M, hM, hMT, hnear⟩ := h u hu d hd
  let M' := M.toSubmodule
  let U := Submodule.span ℂ (M'.orthogonalProjectionOnto '' u)
  have hU : FiniteDimensional ℂ U := FiniteDimensional.span_of_finite ℂ (hu.image _)
  obtain ⟨F, hF, hUF, hTF⟩ := hMT U hU (ε / 2) (half_pos hε)
  let G := F.map M'.subtype
  have hGM : G ≤ M' := by
    rintro _ ⟨x, -, rfl⟩
    exact x.prop
  refine ⟨G, inferInstance, ?_, ?_⟩
  · intro v hv
    apply (le_trans ?_ (hnear v hv))
    rw [← dist_eq_norm, G.dist_starProjection_eq_infDist]
    have hv' : M'.orthogonalProjectionOnto v ∈ F :=
      hUF (Submodule.subset_span ⟨v, hv, rfl⟩)
    simpa only [dist_eq_norm] using
      (Metric.infDist_le_dist_of_mem (x := v) (show M'.starProjection v ∈ G from ⟨_, hv', rfl⟩))
  refine norm_one_sub_mul_mul_starProjection_le_of_forall (by positivity) fun x hx => ?_
  let x' : M' := ⟨x, hGM hx⟩
  have hx' : x' ∈ F := by
    obtain ⟨w, hw, hwx⟩ := hx
    have he : w = x' := Subtype.ext hwx
    rwa [← he]
  have hTx : T x ∈ M' := hM x'.prop
  have heq : compressTo M' T x' = (⟨T x, hTx⟩ : M') := by
    rw [compressTo_apply]
    exact Submodule.orthogonalProjectionOnto_mem_subspace_eq_self ⟨T x, hTx⟩
  have hproj : ((F.starProjection (⟨T x, hTx⟩ : M') : M') : H) = G.starProjection (T x) :=
    M'.subtypeₗᵢ.map_starProjection F ⟨T x, hTx⟩
  have hdef := norm_sub_starProjection_apply_le_of_norm_le hTF hx'
  rw [heq] at hdef
  change ‖T x - ((F.starProjection (⟨T x, hTx⟩ : M') : M') : H)‖ ≤
    (r + ε / 2) * ‖x‖ at hdef
  rwa [hproj] at hdef

end TransitiveOperators
