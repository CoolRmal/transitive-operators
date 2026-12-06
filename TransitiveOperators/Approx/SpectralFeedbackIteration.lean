module

public import TransitiveOperators.Approx.SpectralFeedbackBlocks
public import TransitiveOperators.Approx.SpectralReserveProduct
public import TransitiveOperators.Basic.Hilbert

/-!
# Finite iteration of scalar-block extensions

The new Hilbert summands at successive steps are grouped into a single diagonal reserve.
The norm errors add, and each successive spectral condition is transported by the isometry.
-/

@[expose] public section

noncomputable section

open ContinuousLinearMap LinearIsometryEquiv Set TopologicalSpace
open scoped ENNReal InnerProductSpace lp

namespace TransitiveOperators

universe u

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- An operator is an orthogonal sum of finite-dimensional reducing operators. -/
def HasReducingFiniteBlocks (A : H →L[ℂ] H) : Prop :=
  ∃ F : ℕ → Submodule ℂ H, (∀ k, FiniteDimensional ℂ (F k)) ∧
    Pairwise (fun i j ↦ F i ⟂ F j) ∧ (⨆ k, F k).topologicalClosure = ⊤ ∧
    (∀ k x, x ∈ F k → A x ∈ F k) ∧ (∀ k x, x ∈ F k → A.adjoint x ∈ F k)

/-- Finite reducing block decompositions are invariant under unitary transport. -/
theorem HasReducingFiniteBlocks.conjStarAlgEquiv {Y : Type u}
    [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]
    {A : H →L[ℂ] H} (hA : HasReducingFiniteBlocks A) (e : H ≃ₗᵢ[ℂ] Y) :
    HasReducingFiniteBlocks (e.conjStarAlgEquiv A) := by
  obtain ⟨F, hF, hFortho, hFtop, hFA, hFAa⟩ := hA
  let G k := (F k).map e.toLinearMap
  refine ⟨G, fun _ ↦ inferInstance, ?_, ?_, ?_, ?_⟩
  · intro i j hij
    apply Submodule.isOrtho_iff_inner_eq.mpr
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    exact (e.inner_map_map x y).trans ((Submodule.isOrtho_iff_inner_eq.mp (hFortho hij)) _ hx _ hy)
  · change (⨆ k, (F k).map e.toLinearMap).topologicalClosure = ⊤
    rw [← Submodule.map_iSup]
    exact e.surjective.denseRange.topologicalClosure_map_submodule
      (f := e.toContinuousLinearEquiv.toContinuousLinearMap) hFtop
  · rintro k _ ⟨x, hx, rfl⟩
    refine ⟨A x, hFA k x hx, ?_⟩
    simp
  · rintro k _ ⟨x, hx, rfl⟩
    refine ⟨A.adjoint x, hFAa k x hx, ?_⟩
    rw [← conjStarAlgEquiv_adjoint]
    simp

/-- A single spectral adjustment on a scalar-block enlargement, from forbidden set `P` to
forbidden set `Q`, with all new labels in `U`. -/
def SpectralFeedbackStep (U P Q : Set ℂ) : Prop :=
  ∀ (X : Type u) [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
    [SeparableSpace X] [Nontrivial X] (A : X →L[ℂ] X),
    HasReducingFiniteBlocks A → Disjoint (spectrum ℂ A) P →
    ∀ δ : ℝ, 0 < δ →
      ∃ (m : ℕ) (d : Fin m ⊕ Fin m → ℂ)
        (B : WithLp 2 (X × PiLp 2 (fun _ : Fin m ⊕ Fin m ↦ X)) →L[ℂ]
          WithLp 2 (X × PiLp 2 (fun _ : Fin m ⊕ Fin m ↦ X))),
        (∀ j, d j ∈ U) ∧ ‖B - coupledOp A (scalarBlockDiagonal d) 0 0‖ < δ ∧
          HasReducingFiniteBlocks B ∧ Disjoint (spectrum ℂ B) Q

/-- The result of several spectral adjustments, with all auxiliary summands collected into
one diagonal reserve. -/
structure NormalizedSpectralFeedback (A : H →L[ℂ] H) (U P : Set ℂ) (ε : ℝ) where
  /-- The Hilbert space carrying the combined reserve. -/
  reserve : Type u
  [normedReserve : NormedAddCommGroup reserve]
  [innerReserve : InnerProductSpace ℂ reserve]
  [completeReserve : CompleteSpace reserve]
  /-- A countable index type for the reserve basis. -/
  index : Type u
  [countableIndex : Countable index]
  /-- The reserve basis. -/
  basis : HilbertBasis index ℂ reserve
  /-- The combined reserve labels. -/
  labels : index → ℂ
  labels_mem : ∀ j, labels j ∈ U
  labels_bounded : Memℓp labels ∞
  /-- The corrected operator on the original Hilbert space plus the reserve. -/
  op : WithLp 2 (H × reserve) →L[ℂ] WithLp 2 (H × reserve)
  reducingBlocks : HasReducingFiniteBlocks op
  disjoint_spectrum : Disjoint (spectrum ℂ op) P
  norm_sub_lt : ‖op - hilbertUpperTriangularOp A 0 (diagonalOp basis labels)‖ < ε

attribute [instance] NormalizedSpectralFeedback.normedReserve NormalizedSpectralFeedback.innerReserve
  NormalizedSpectralFeedback.completeReserve NormalizedSpectralFeedback.countableIndex

section Product

variable {X Y Z : Type u}
  [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]
  [NormedAddCommGroup Z] [InnerProductSpace ℂ Z] [CompleteSpace Z]

private theorem conj_assoc_hilbertUpperTriangularOp_zero
    (A : X →L[ℂ] X) (D : Y →L[ℂ] Y) (C : Z →L[ℂ] Z) :
    (withLpProdAssoc 2 ℂ X Y Z).conjStarAlgEquiv
      (hilbertUpperTriangularOp (hilbertUpperTriangularOp A 0 D) 0 C) =
      hilbertUpperTriangularOp A 0 (hilbertUpperTriangularOp D 0 C) := by
  let e := withLpProdAssoc 2 ℂ X Y Z
  apply ContinuousLinearMap.ext
  intro x
  obtain ⟨y, rfl⟩ := e.surjective x
  simp only [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply,
    hilbertUpperTriangularOp_zero_apply]
  rfl

end Product

omit [CompleteSpace H] in
private theorem coupledOp_scalarBlockDiagonal_zero_eq_hilbertUpperTriangularOp
    {ι : Type*} [Fintype ι] (A : H →L[ℂ] H) (d : ι → ℂ) :
    coupledOp A (scalarBlockDiagonal d) 0 0 =
      hilbertUpperTriangularOp A 0 (scalarBlockDiagonal d) := by
  apply ContinuousLinearMap.ext
  intro x
  rw [coupledOp_apply, hilbertUpperTriangularOp_zero_apply]
  simp

private theorem sum_label_memℓp {ι κ : Type*} {d : ι → ℂ} {e : κ → ℂ}
    (hd : Memℓp d ∞) (he : Memℓp e ∞) : Memℓp (Sum.elim d e) ∞ := by
  obtain ⟨M, hM⟩ := memℓp_infty_iff.mp hd
  obtain ⟨N, hN⟩ := memℓp_infty_iff.mp he
  apply memℓp_infty_of_norm_le (M := max M N)
  rintro (j | j)
  · exact (hM (mem_range_self j)).trans (le_max_left _ _)
  · exact (hN (mem_range_self j)).trans (le_max_right _ _)

section Initialization

private theorem exists_initial_normalized_feedback (A : H →L[ℂ] H) {U P : Set ℂ} {ε : ℝ}
    (hA : HasReducingFiniteBlocks A) (hP : Disjoint (spectrum ℂ A) P) (hε : 0 < ε) :
    Nonempty (NormalizedSpectralFeedback A U P ε) := by
  let κ := PEmpty.{u + 1}
  let G := lp (fun _ : κ ↦ ℂ) 2
  let b : HilbertBasis κ ℂ G := HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℂ G)
  let d : κ → ℂ := PEmpty.elim
  have hd (i : κ) : d i ∈ U := i.elim
  have hdb : Memℓp d ∞ := memℓp_infty_of_norm_le (M := 0) (fun i ↦ i.elim)
  let : Subsingleton G := ⟨fun x y ↦ Subtype.ext (funext fun i ↦ i.elim)⟩
  let : Unique G := uniqueOfSubsingleton 0
  let e := withLpProdUnique 2 ℂ H G
  let B := e.symm.conjStarAlgEquiv A
  have hB : B = hilbertUpperTriangularOp A 0 (diagonalOp b d) := by
    apply ContinuousLinearMap.ext
    intro x
    rw [hilbertUpperTriangularOp_zero_apply]
    change e.symm (A (e x)) = _
    apply WithLp.ofLp_injective 2
    apply Prod.ext
    · rfl
    · exact Subsingleton.elim _ _
  refine Nonempty.intro {
    reserve := G
    index := κ
    basis := b
    labels := d
    labels_mem := hd
    labels_bounded := hdb
    op := B
    reducingBlocks := hA.conjStarAlgEquiv e.symm
    disjoint_spectrum := ?_
    norm_sub_lt := ?_ }
  · simpa only [B, spectrum_conjStarAlgEquiv] using hP
  · rwa [hB, sub_self, norm_zero]

end Initialization

section Iteration

variable [SeparableSpace H] [Nontrivial H]

private theorem extend_normalized_feedback {A : H →L[ℂ] H} {U P Q : Set ℂ} {ε δ : ℝ}
    (h : NormalizedSpectralFeedback A U P ε) (hstep : SpectralFeedbackStep.{u} U P Q)
    (hδ : 0 < δ) : Nonempty (NormalizedSpectralFeedback A U Q (ε + δ)) := by
  let X := WithLp 2 (H × h.reserve)
  let : SeparableSpace h.reserve := separableSpace_of_countable_hilbertBasis h.basis
  let : SeparableSpace X := separableSpace_hilbertProd
  obtain ⟨w, b, -⟩ := exists_hilbertBasis ℂ H
  let : Countable w := countable_of_hilbertBasis b
  obtain ⟨m, d, C, hd, hC, hCr, hCσ⟩ :=
    hstep X h.op h.reducingBlocks h.disjoint_spectrum δ hδ
  let ι := Fin m ⊕ Fin m
  let Y := PiLp 2 (fun _ : ι ↦ X)
  let c := piLpHilbertBasis ι (hilbertSumBasis b h.basis)
  let E := WithLp 2 (h.reserve × Y)
  let e := withLpProdAssoc 2 ℂ H h.reserve Y
  let d' (j : ι × (w ⊕ h.index)) := d j.1
  have hd' : Memℓp d' ∞ := memℓp_infty_comp_of_finite d Prod.fst
  let D := diagonalOp h.basis h.labels
  let R := diagonalOp c d'
  have hR : scalarBlockDiagonal (H := X) d = R :=
    scalarBlockDiagonal_eq_diagonalOp (hilbertSumBasis b h.basis) d
  have heC : ‖C - hilbertUpperTriangularOp h.op 0 R‖ < δ := by
    rwa [coupledOp_scalarBlockDiagonal_zero_eq_hilbertUpperTriangularOp h.op d, hR] at hC
  let C' := e.conjStarAlgEquiv C
  let D' := diagonalOp (hilbertSumBasis h.basis c) (Sum.elim h.labels d')
  have hD' : hilbertUpperTriangularOp D 0 R = D' :=
    hilbertUpperTriangularOp_diagonalOp_zero h.basis c h.labels_bounded hd'
  let K := hilbertUpperTriangularOp (hilbertUpperTriangularOp A 0 D) 0 R
  have hsub : C' - e.conjStarAlgEquiv K = e.conjStarAlgEquiv (C - K) := by
    apply ContinuousLinearMap.ext
    intro x
    simp only [C', LinearIsometryEquiv.conjStarAlgEquiv_apply_apply, sub_apply, e.map_sub]
  have hC' : ‖C' - hilbertUpperTriangularOp A 0 D'‖ < ε + δ := by
    rw [← hD', ← conj_assoc_hilbertUpperTriangularOp_zero]
    change ‖C' - e.conjStarAlgEquiv K‖ < _
    rw [hsub, norm_conjStarAlgEquiv]
    dsimp only [K]
    refine (norm_sub_le_norm_sub_add_norm_sub _ (hilbertUpperTriangularOp h.op 0 R) _).trans_lt ?_
    refine add_lt_add_of_lt_of_le heC ?_ |>.trans_eq (add_comm _ _)
    rw [hilbertUpperTriangularOp_zero_sub, sub_self]
    exact (norm_hilbertUpperTriangularOp_zero_le _ _ le_rfl (by simp)).trans h.norm_sub_lt.le
  refine Nonempty.intro {
    reserve := E
    index := h.index ⊕ (ι × (w ⊕ h.index))
    basis := hilbertSumBasis h.basis c
    labels := Sum.elim h.labels d'
    labels_mem := Sum.rec h.labels_mem (fun j ↦ hd j.1)
    labels_bounded := sum_label_memℓp h.labels_bounded hd'
    op := C'
    reducingBlocks := hCr.conjStarAlgEquiv e
    disjoint_spectrum := ?_
    norm_sub_lt := hC' }
  simpa only [C', spectrum_conjStarAlgEquiv] using hCσ

private theorem exists_normalized_finite_feedback_nontrivial (A : H →L[ℂ] H) {U : Set ℂ}
    (P : ℕ → Set ℂ) (n : ℕ) (hstep : ∀ k < n, SpectralFeedbackStep.{u} U (P k) (P (k + 1)))
    (hA : HasReducingFiniteBlocks A) (hP : Disjoint (spectrum ℂ A) (P 0))
    (ε : ℝ) (hε : 0 < ε) : Nonempty (NormalizedSpectralFeedback A U (P n) ε) := by
  induction n generalizing ε with
  | zero => exact exists_initial_normalized_feedback A hA hP hε
  | succ n ih =>
    have hhalf : 0 < ε / 2 := half_pos hε
    obtain ⟨hprev⟩ := ih (fun k hk ↦ hstep k (Nat.lt_succ_of_lt hk)) _ hhalf
    have h := extend_normalized_feedback hprev (hstep n (Nat.lt_succ_self n)) hhalf
    simpa only [add_halves] using h

end Iteration

/-- A finite sequence of scalar-block extensions preserves the original summand up to the
chosen total error and collects all added labels into a single diagonal reserve. -/
theorem exists_normalized_finite_feedback [SeparableSpace H]
    (A : H →L[ℂ] H) {U : Set ℂ}
    (P : ℕ → Set ℂ) (n : ℕ) (hstep : ∀ k < n, SpectralFeedbackStep.{u} U (P k) (P (k + 1)))
    (hA : HasReducingFiniteBlocks A) (hP : Disjoint (spectrum ℂ A) (P 0))
    (ε : ℝ) (hε : 0 < ε) : Nonempty (NormalizedSpectralFeedback A U (P n) ε) := by
  rcases subsingleton_or_nontrivial H with h | h
  · apply exists_initial_normalized_feedback A hA _ hε
    simp [spectrum.of_subsingleton]
  · exact exists_normalized_finite_feedback_nontrivial A P n hstep hA hP ε hε

end TransitiveOperators
