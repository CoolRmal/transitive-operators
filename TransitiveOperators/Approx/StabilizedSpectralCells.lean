module

public import TransitiveOperators.Approx.SpectralCellApprox
public import TransitiveOperators.Approx.SpectralReserve
public import TransitiveOperators.Approx.SpectralReserveProduct
public import TransitiveOperators.Approx.AbsorptionSpectrum
public import TransitiveOperators.Approx.RectangularSpectralCells
public import TransitiveOperators.Approx.AFVStabilizedReduction

/-!
# Matching a stabilized spectral cover with a repeated diagonal
-/

@[expose] public section

noncomputable section

namespace TransitiveOperators

open ContinuousLinearMap LinearIsometryEquiv Set
open scoped ENNReal InnerProductSpace Topology

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

private theorem conj_orthogonalDecomposition_comm_liftFrom_add
    (E : Submodule ℂ W) [CompleteSpace E] (A : Eᗮ →L[ℂ] Eᗮ) (D : E →L[ℂ] E) :
    (E.orthogonalDecomposition.trans (withLpProdComm 2 ℂ E Eᗮ)).conjStarAlgEquiv
      (liftFrom Eᗮ A + liftFrom E D) = hilbertUpperTriangularOp A 0 D := by
  let e := E.orthogonalDecomposition.trans (withLpProdComm 2 ℂ E Eᗮ)
  apply ContinuousLinearMap.ext
  intro x
  obtain ⟨y, rfl⟩ := e.surjective x
  rw [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply, symm_apply_apply,
    hilbertUpperTriangularOp_zero_apply]
  have hAE (x : Eᗮ) : E.orthogonalProjectionOnto (A x : W) = 0 :=
    (E.orthogonalProjectionOnto_eq_zero_iff).mpr (A x).property
  have hDE (x : E) : Eᗮ.orthogonalProjectionOnto (D x : W) = 0 :=
    E.orthogonalProjectionOnto_orthogonal_apply_eq_zero (D x).property
  simp [e, liftFrom, hAE, hDE, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]

private theorem conj_hilbertUpperTriangularOp_zero
    {X Y X' Y' : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [NormedAddCommGroup X'] [InnerProductSpace ℂ X']
    [NormedAddCommGroup Y'] [InnerProductSpace ℂ Y']
    [CompleteSpace X] [CompleteSpace Y] [CompleteSpace X'] [CompleteSpace Y']
    (u : X ≃ₗᵢ[ℂ] X') (v : Y ≃ₗᵢ[ℂ] Y')
    (A : X →L[ℂ] X) (D : Y →L[ℂ] Y) :
    (withLpProdCongr 2 u v).conjStarAlgEquiv (hilbertUpperTriangularOp A 0 D) =
      hilbertUpperTriangularOp (u.conjStarAlgEquiv A) 0 (v.conjStarAlgEquiv D) := by
  let e := withLpProdCongr 2 u v
  apply ContinuousLinearMap.ext
  intro x
  obtain ⟨y, rfl⟩ := e.surjective x
  simp only [e, LinearIsometryEquiv.conjStarAlgEquiv_apply_apply, symm_apply_apply,
    hilbertUpperTriangularOp_zero_apply]
  change WithLp.toLp 2 (u (A y.fst), v (D y.snd)) =
    WithLp.toLp 2 (u (A (u.symm (u y.fst))), v (D (v.symm (v y.snd))))
  simp

private def moveMiddleToEnd (X Y F P : Type*)
    [NormedAddCommGroup X] [NormedSpace ℂ X] [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedAddCommGroup P] [NormedSpace ℂ P] :
    WithLp 2 (X × WithLp 2 (Y × WithLp 2 (F × P))) ≃ₗᵢ[ℂ]
      WithLp 2 (WithLp 2 (WithLp 2 (X × F) × P) × Y) :=
  (withLpProdCongr 2 (refl ℂ X) (withLpProdComm 2 ℂ Y (WithLp 2 (F × P)))).trans
    ((withLpProdAssoc 2 ℂ X (WithLp 2 (F × P)) Y).symm.trans
      (withLpProdCongr 2 (withLpProdAssoc 2 ℂ X F P).symm (refl ℂ Y)))

private theorem conj_moveMiddleToEnd {X Y F P : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℂ X] [NormedAddCommGroup Y] [InnerProductSpace ℂ Y]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [NormedAddCommGroup P] [InnerProductSpace ℂ P]
    [CompleteSpace X] [CompleteSpace Y] [CompleteSpace F] [CompleteSpace P]
    (A : X →L[ℂ] X) (D : Y →L[ℂ] Y) (B : F →L[ℂ] F) (C : P →L[ℂ] P) :
    (moveMiddleToEnd X Y F P).conjStarAlgEquiv
      (hilbertUpperTriangularOp A 0 (hilbertUpperTriangularOp D 0
        (hilbertUpperTriangularOp B 0 C))) =
      hilbertUpperTriangularOp (hilbertUpperTriangularOp
        (hilbertUpperTriangularOp A 0 B) 0 C) 0 D := by
  let e := moveMiddleToEnd X Y F P
  apply ContinuousLinearMap.ext
  intro x
  obtain ⟨y, rfl⟩ := e.surjective x
  simp only [e, LinearIsometryEquiv.conjStarAlgEquiv_apply_apply, symm_apply_apply,
    hilbertUpperTriangularOp_zero_apply]
  rfl

private theorem norm_hilbertUpperTriangularOp_zero_sub_le_left
    {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
      [NormedAddCommGroup Y] [InnerProductSpace ℂ Y]
    (A B : X →L[ℂ] X) (D : Y →L[ℂ] Y) :
    ‖hilbertUpperTriangularOp A 0 D - hilbertUpperTriangularOp B 0 D‖ ≤ ‖A - B‖ := by
  rw [hilbertUpperTriangularOp_zero_sub, sub_self]
  exact norm_hilbertUpperTriangularOp_zero_le _ _ le_rfl (norm_zero.trans_le (norm_nonneg _))

private theorem norm_conjStarAlgEquiv_sub
    (e : W ≃ₗᵢ[ℂ] F) (A B : W →L[ℂ] W) :
    ‖e.conjStarAlgEquiv A - e.conjStarAlgEquiv B‖ = ‖A - B‖ := by
  rw [← _root_.map_sub, norm_conjStarAlgEquiv]

variable [TopologicalSpace.SeparableSpace W] [TopologicalSpace.SeparableSpace F]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 120000 in
/-- After adjoining the scalar reserve and matching the enlarged diagonal, the original operator
is close to the orthogonal sum of an algebraic operator and the original repeated diagonal. -/
theorem exists_algebraic_sum_of_stabilized_spectral_cells
    {ι Q : Type*} [Countable ι] [Fintype Q]
    (E : Submodule ℂ W) [CompleteSpace E] (A : Eᗮ →L[ℂ] Eᗮ) (b : HilbertBasis ℕ ℂ E)
    (c : HilbertBasis ι ℂ F) {d : ℕ → ℂ} {f : ι → ℂ} {K : Set ℂ}
    (hK : IsCompact K) (hd : Memℓp d ∞) (hf : Memℓp f ∞) (hKd : closure (Set.range d) = K)
    (hmul : ∀ i, {j | d j = d i}.Infinite) {η γ r ε : ℝ} (hη : 0 < η)
    (hfK : ∀ i, ∃ z ∈ K, ‖f i - z‖ < η)
    (B : WithLp 2 (Eᗮ × F) →L[ℂ] WithLp 2 (Eᗮ × F))
    (hB : ‖B - hilbertUpperTriangularOp A 0 (diagonalOp c f)‖ ≤ γ)
    (C : Q → Set ℂ) (a : Q → ℂ) (hr : 0 ≤ r) (hrε : r < ε)
    (hC : ∀ i, IsCompact (C i)) (hdis : Pairwise (fun i j ↦ Disjoint (C i) (C j)))
    (ha : ∀ i, a i ∈ C i) (hwidth : ∀ i, C i ⊆ Metric.closedBall (a i) r)
    (haK : ∀ i, ∃ z ∈ K, ‖a i - z‖ < η) (hBσ : spectrum ℂ B ⊆ ⋃ i, C i) :
    let X := WithLp 2 (WithLp 2 (Eᗮ × F) × SpectralReserveSpace Q)
    ∃ (V : W ≃ₗᵢ[ℂ] WithLp 2 (X × E)) (P : X →L[ℂ] X),
      IsIntegral ℂ P ∧ spectrum ℂ P ⊆ Set.range a ∧
      ‖V.conjStarAlgEquiv (liftFrom Eᗮ A + liftFrom E (diagonalOp b d)) -
        hilbertUpperTriangularOp P 0 (diagonalOp b d)‖ < η + γ + ε := by
  classical
  let R := SpectralReserveSpace Q
  let X := WithLp 2 (WithLp 2 (Eᗮ × F) × R)
  let : TopologicalSpace.SeparableSpace R :=
    separableSpace_of_countable_hilbertBasis (spectralReserveBasis Q)
  let : TopologicalSpace.SeparableSpace (WithLp 2 (Eᗮ × F)) := separableSpace_hilbertProd
  let : TopologicalSpace.SeparableSpace X := separableSpace_hilbertProd
  let g (j : Q × ℕ) := a j.1
  let D := diagonalOp b d
  let Df := diagonalOp c f
  let Dr := spectralReserveDiagonal a
  let T := hilbertUpperTriangularOp B 0 Dr
  let T₀ := hilbertUpperTriangularOp (hilbertUpperTriangularOp A 0 Df) 0 Dr
  have hT : spectrum ℂ T ⊆ ⋃ i ∈ (Finset.univ : Finset Q), C i := by
    simpa only [Finset.mem_univ, iUnion_true] using
      spectrum_hilbertUpperTriangularOp_spectralReserve_subset C a B ha hBσ
  obtain ⟨P, hP, hTP, hPσ⟩ := exists_isIntegral_close_of_disjoint_spectral_cells C a Finset.univ
    hr hrε hC hdis ha hwidth X T hT
    (fun i _ ↦ exists_hasReducingKernel_hilbertUpperTriangularOp_spectralReserve B a i)
  let cR := spectralReserveBasis Q
  let b' := hilbertSumBasis b (hilbertSumBasis c cR)
  have hg : Memℓp g ∞ := memℓp_infty_comp_of_finite a Prod.fst
  have hfg : Memℓp (Sum.elim f g) ∞ := by
    obtain ⟨M, hM⟩ := memℓp_infty_iff.mp hf
    obtain ⟨N, hN⟩ := memℓp_infty_iff.mp hg
    refine memℓp_infty_of_norm_le (M := max M N) ?_
    rintro (i | j)
    · exact (hM (mem_range_self i)).trans (le_max_left _ _)
    · exact (hN (mem_range_self j)).trans (le_max_right _ _)
  have hdiagonal : diagonalOp b' (Sum.elim d (Sum.elim f g)) =
      hilbertUpperTriangularOp D 0 (hilbertUpperTriangularOp Df 0 Dr) := by
    rw [← hilbertUpperTriangularOp_diagonalOp_zero b (hilbertSumBasis c cR) hd hfg,
      ← hilbertUpperTriangularOp_diagonalOp_zero c cR hf hg]
    rfl
  obtain ⟨U, hU⟩ := exists_unitary_norm_conj_diagonalOp_sub_le_of_nearby_extension b b' hK hd
    hKd hmul hη (c := Sum.elim f g) (fun i ↦ Sum.rec hfK (fun j ↦ haK j.1) i)
  rw [hdiagonal] at hU
  let e₀ := E.orthogonalDecomposition.trans (withLpProdComm 2 ℂ E Eᗮ)
  let e₁ := withLpProdCongr 2 (refl ℂ Eᗮ) U
  let e₂ := moveMiddleToEnd Eᗮ E F R
  let V := (e₀.trans e₁).trans e₂
  refine ⟨V, P, hP, hPσ.trans (Set.image_subset_range _ _), ?_⟩
  have hconj : V.conjStarAlgEquiv (liftFrom Eᗮ A + liftFrom E D) =
      e₂.conjStarAlgEquiv (hilbertUpperTriangularOp A 0 (U.conjStarAlgEquiv D)) := by
    rw [show V = (e₀.trans e₁).trans e₂ from rfl, conjStarAlgEquiv_trans,
      StarAlgEquiv.trans_apply, conjStarAlgEquiv_trans, StarAlgEquiv.trans_apply]
    rw [show e₀.conjStarAlgEquiv (liftFrom Eᗮ A + liftFrom E D) =
        hilbertUpperTriangularOp A 0 D from conj_orthogonalDecomposition_comm_liftFrom_add E A D,
      show e₁ = withLpProdCongr 2 (refl ℂ Eᗮ) U from rfl, conj_hilbertUpperTriangularOp_zero]
    rfl
  have h₁ : ‖V.conjStarAlgEquiv (liftFrom Eᗮ A + liftFrom E D) -
      hilbertUpperTriangularOp T₀ 0 D‖ ≤ η := by
    rw [hconj, ← conj_moveMiddleToEnd A D Df Dr, norm_conjStarAlgEquiv_sub,
      hilbertUpperTriangularOp_zero_sub, sub_self]
    exact norm_hilbertUpperTriangularOp_zero_le _ _ (by simpa using hη.le) hU
  have h₂ : ‖hilbertUpperTriangularOp T₀ 0 D - hilbertUpperTriangularOp T 0 D‖ ≤ γ :=
    (norm_hilbertUpperTriangularOp_zero_sub_le_left _ _ _).trans
      ((norm_hilbertUpperTriangularOp_zero_sub_le_left _ _ _).trans
        ((norm_sub_rev _ _).trans_le hB))
  have h₃ : ‖hilbertUpperTriangularOp T 0 D - hilbertUpperTriangularOp P 0 D‖ < ε :=
    (norm_hilbertUpperTriangularOp_zero_sub_le_left _ _ _).trans_lt hTP
  have h₄ := norm_sub_le_norm_sub_add_norm_sub
    (hilbertUpperTriangularOp T₀ 0 D) (hilbertUpperTriangularOp T 0 D)
    (hilbertUpperTriangularOp P 0 D)
  calc
    _ ≤ ‖V.conjStarAlgEquiv (liftFrom Eᗮ A + liftFrom E D) - hilbertUpperTriangularOp T₀ 0 D‖ +
        ‖hilbertUpperTriangularOp T₀ 0 D - hilbertUpperTriangularOp P 0 D‖ :=
      norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ η + (‖hilbertUpperTriangularOp T₀ 0 D - hilbertUpperTriangularOp T 0 D‖ +
        ‖hilbertUpperTriangularOp T 0 D - hilbertUpperTriangularOp P 0 D‖) :=
      add_le_add h₁ h₄
    _ < η + γ + ε := by linarith

omit [TopologicalSpace.SeparableSpace W] in
/-- Transport nilpotent approximants of the sum back to the original space. -/
private theorem exists_nilpotent_close_of_unitary_near_algebraic_sum
    {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]
    [TopologicalSpace.SeparableSpace X] [TopologicalSpace.SeparableSpace Y]
    (V : W ≃ₗᵢ[ℂ] WithLp 2 (X × Y)) (A : W →L[ℂ] W)
    (P : X →L[ℂ] X) (hP : IsIntegral ℂ P) (b : HilbertBasis ℕ ℂ Y)
    {d : ℕ → ℂ} {K : Set ℂ} (hK : IsCompact K) (hKconn : IsConnected K) (hK0 : 0 ∈ K)
    (hd : Memℓp d ∞) (hKd : closure (Set.range d) = K) (hmul : ∀ i, {j | d j = d i}.Infinite)
    {η ε : ℝ} (hη : 0 ≤ η) (hε : 0 < ε)
    (hPη : ∀ z ∈ spectrum ℂ P, ∃ y ∈ K, ‖z - y‖ ≤ η)
    (hVP : ‖V.conjStarAlgEquiv A - hilbertUpperTriangularOp P 0 (diagonalOp b d)‖ < η + ε + 2 * ε) :
    ∃ N : W →L[ℂ] W, IsNilpotent N ∧ ‖A - N‖ < 2 * η + 4 * ε := by
  let B := hilbertUpperTriangularOp P 0 (diagonalOp b d)
  obtain ⟨N, hN, hBN⟩ := exists_nilpotent_close_of_algebraic_and_diagonal_prod b hP hd hmul
    hK hKconn.isPreconnected hK0 hKd hη hPη hε
  refine ⟨V.symm.conjStarAlgEquiv N, (isNilpotent_conjStarAlgEquiv_iff V.symm).mpr hN, ?_⟩
  rw [← norm_conjStarAlgEquiv_sub V, conjStarAlgEquiv_symm_conjStarAlgEquiv]
  calc
    _ ≤ ‖V.conjStarAlgEquiv A - B‖ + ‖B - N‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ < _ := by linarith only [hVP, hBN]

set_option maxHeartbeats 900000 in
set_option synthInstance.maxHeartbeats 120000 in
/-- A finite grid of resolvent lines on a stabilization gives a nilpotent approximant on the
original Hilbert space. The two uses of the spectral neighborhood bound come from matching
the auxiliary scalar summands and absorbing the algebraic summand. -/
theorem exists_nilpotent_close_of_stabilized_grid
    {ι : Type*} [Countable ι] (E : Submodule ℂ W) [CompleteSpace E]
    (A : Eᗮ →L[ℂ] Eᗮ) (b : HilbertBasis ℕ ℂ E) (c : HilbertBasis ι ℂ F)
    {d : ℕ → ℂ} {f : ι → ℂ} {K : Set ℂ}
    (hK : IsCompact K) (hKconn : IsConnected K) (hK0 : 0 ∈ K)
    (hd : Memℓp d ∞) (hKd : closure (Set.range d) = K) (hmul : ∀ i, {j | d j = d i}.Infinite)
    {η ε : ℝ} (hη : 0 < η) (hε : 0 < ε) (hfK : ∀ i, f i ∈ Metric.thickening η K)
    (B : WithLp 2 (Eᗮ × F) →L[ℂ] WithLp 2 (Eᗮ × F))
    (hB : ‖B - hilbertUpperTriangularOp A 0 (diagonalOp c f)‖ ≤ ε)
    (hBσ : spectrum ℂ B ⊆ Metric.thickening η K)
    (g : Riesz.Grid) (hg : 0 < g.δ) (hgε : 2 * g.δ < 2 * ε)
    {l u bot t : ℤ}
    (hbox : ∀ z ∈ spectrum ℂ B, g.x l < z.re ∧ z.re < g.x u ∧ g.y bot < z.im ∧ z.im < g.y t)
    (hx : ∀ i ∈ Finset.Icc l u, ∀ z ∈ spectrum ℂ B, z.re ≠ g.x i)
    (hy : ∀ i ∈ Finset.Icc bot t, ∀ z ∈ spectrum ℂ B, z.im ≠ g.y i) :
    ∃ N : W →L[ℂ] W, IsNilpotent N ∧
      ‖liftFrom Eᗮ A + liftFrom E (diagonalOp b d) - N‖ < 2 * η + 4 * ε := by
  let S := spectrum ℂ B
  obtain ⟨Q, a, hC, hdis, hcover⟩ := g.exists_disjoint_compact_spectral_cells hg
    (spectrum.isCompact ℂ B) hbox hx hy
  let C (q : Q) := S ∩ g.square q
  have hbound (z : ℂ) (hz : z ∈ Metric.thickening η K) : ∃ y ∈ K, ‖z - y‖ < η := by
    simpa only [Metric.mem_thickening_iff, dist_eq_norm] using hz
  have haK (i : Q) : ∃ z ∈ K, ‖a i - z‖ < η := hbound _ (hBσ (hC i).2.1.1)
  obtain ⟨M, hM⟩ := hK.isBounded.subset_closedBall (0 : ℂ)
  have hf : Memℓp f ∞ := memℓp_infty_of_norm_le (M := η + M) fun i ↦ by
    obtain ⟨y, hy, hiy⟩ := hbound _ (hfK i)
    have hyM : ‖y‖ ≤ M := by simpa [Metric.mem_closedBall, dist_zero_right] using hM hy
    exact (norm_le_norm_sub_add (f i) y).trans (add_le_add hiy.le hyM)
  obtain ⟨V, P, hP, hPσ, hVP⟩ := exists_algebraic_sum_of_stabilized_spectral_cells E A b c
    hK hd hf hKd hmul hη (fun i ↦ hbound _ (hfK i)) B hB C a (by positivity) hgε
    (fun i ↦ (hC i).1) hdis (fun i ↦ (hC i).2.1) (fun i ↦ (hC i).2.2) haK hcover.le
  let R := SpectralReserveSpace Q
  let X := WithLp 2 (WithLp 2 (Eᗮ × F) × R)
  let : TopologicalSpace.SeparableSpace R :=
    separableSpace_of_countable_hilbertBasis (spectralReserveBasis Q)
  let : TopologicalSpace.SeparableSpace (WithLp 2 (Eᗮ × F)) := separableSpace_hilbertProd
  let : TopologicalSpace.SeparableSpace X := separableSpace_hilbertProd
  have hPη (z : ℂ) (hz : z ∈ spectrum ℂ P) : ∃ y ∈ K, ‖z - y‖ ≤ η := by
    obtain ⟨i, rfl⟩ := hPσ hz
    obtain ⟨y, hy, hiy⟩ := haK i
    exact ⟨y, hy, hiy.le⟩
  exact exists_nilpotent_close_of_unitary_near_algebraic_sum (X := X) V _ P hP b hK hKconn hK0
    hd hKd hmul hη.le hε hPη hVP

end TransitiveOperators
