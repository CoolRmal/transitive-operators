module

public import TransitiveOperators.Approx.ScalarBlockBasis

/-!
# Reducing blocks of an operator with feedback

The finite reducing blocks persist when the operator is enlarged by finitely many copies of
its Hilbert space and the feedback preserves every block coordinatewise.
-/

@[expose] public section

noncomputable section

open ContinuousLinearMap Set
open scoped InnerProductSpace

namespace TransitiveOperators

section Total

variable {E κ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

private theorem eq_zero_of_mem_each_orthogonal {F : κ → Submodule ℂ E}
    (hF : (⨆ k, F k).topologicalClosure = ⊤)
    {x : E} (hx : ∀ k, x ∈ (F k)ᗮ) : x = 0 := by
  have h : x ∈ (⨆ k, F k).topologicalClosureᗮ := by
    rw [Submodule.orthogonal_closure, ← Submodule.iInf_orthogonal]
    exact (Submodule.mem_iInf _).mpr hx
  rwa [hF, Submodule.top_orthogonal_eq_bot, Submodule.mem_bot] at h

private theorem adjoint_mem_of_mem_each_orthogonal_block [CompleteSpace E]
    {F : κ → Submodule ℂ E} [∀ k, (F k).HasOrthogonalProjection]
    (hF : (⨆ k, F k).topologicalClosure = ⊤) (hFortho : Pairwise fun i j ↦ F i ⟂ F j)
    {T : E →L[ℂ] E} (hT : ∀ k x, x ∈ F k → T x ∈ F k) (k : κ) {x : E} (hx : x ∈ F k) :
    T.adjoint x ∈ F k := by
  let y := T.adjoint x - (F k).starProjection (T.adjoint x)
  have hy : y = 0 := by
    apply eq_zero_of_mem_each_orthogonal hF
    intro j
    by_cases hj : j = k
    · subst j
      exact Submodule.sub_starProjection_mem_orthogonal _
    · apply ((F j).mem_orthogonal _).mpr
      intro z hz
      have hzx : ⟪T z, x⟫_ℂ = 0 :=
        (Submodule.isOrtho_iff_inner_eq.mp (hFortho hj)) _ (hT j z hz) _ hx
      have hproj : ⟪z, (F k).starProjection (T.adjoint x)⟫_ℂ = 0 :=
        (Submodule.isOrtho_iff_inner_eq.mp (hFortho hj)) _ hz _ ((F k).starProjection_apply_mem _)
      change ⟪z, T.adjoint x - (F k).starProjection (T.adjoint x)⟫_ℂ = 0
      rw [inner_sub_right, adjoint_inner_right, hzx, hproj, sub_zero]
  exact sub_eq_zero.mp hy ▸ (F k).starProjection_apply_mem _

end Total

section Feedback

variable {H ι κ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [Fintype ι]

local notation "W" => (WithLp 2 (H × (PiLp 2 fun _ : ι ↦ H)))

/-- The enlarged block consists of the vectors whose coordinates all lie in the original
block. -/
def feedbackBlock (F : Submodule ℂ H) : Submodule ℂ W where
  carrier := {x | x.fst ∈ F ∧ ∀ i, x.snd i ∈ F}
  zero_mem' := ⟨F.zero_mem, fun _ ↦ F.zero_mem⟩
  add_mem' hx hy := ⟨F.add_mem hx.1 hy.1, fun i ↦ F.add_mem (hx.2 i) (hy.2 i)⟩
  smul_mem' c _ hx := ⟨F.smul_mem c hx.1, fun i ↦ F.smul_mem c (hx.2 i)⟩

omit [Fintype ι] in
@[simp]
theorem mem_feedbackBlock {F : Submodule ℂ H} {x : W} :
    x ∈ feedbackBlock (ι := ι) F ↔ x.fst ∈ F ∧ ∀ i, x.snd i ∈ F :=
  Iff.rfl

instance finiteDimensional_feedbackBlock (F : Submodule ℂ H) [FiniteDimensional ℂ F] :
    FiniteDimensional ℂ (feedbackBlock (ι := ι) F) := by
  let e : feedbackBlock (ι := ι) F →ₗ[ℂ] F × (ι → F) :=
    { toFun := fun x ↦ (⟨x.val.fst, x.prop.1⟩, fun i ↦ ⟨x.val.snd i, x.prop.2 i⟩)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  apply FiniteDimensional.of_injective e
  intro x y h
  apply Subtype.ext
  apply WithLp.ofLp_injective 2
  apply Prod.ext
  · exact congrArg (fun v : F × (ι → F) ↦ (v.1 : H)) h
  · apply PiLp.ext
    intro i
    exact congrArg (fun v : F × (ι → F) ↦ (v.2 i : H)) h

theorem isOrtho_feedbackBlock {F G : Submodule ℂ H} (h : F ⟂ G) :
    feedbackBlock (ι := ι) F ⟂ feedbackBlock (ι := ι) G := by
  apply Submodule.isOrtho_iff_inner_eq.mpr
  intro x hx y hy
  rw [mem_feedbackBlock] at hx hy
  have he := Submodule.isOrtho_iff_inner_eq.mp h
  rw [WithLp.prod_inner_apply]
  change ⟪x.fst, y.fst⟫_ℂ + ⟪x.snd, y.snd⟫_ℂ = 0
  rw [he _ hx.1 _ hy.1, zero_add, PiLp.inner_apply]
  exact Finset.sum_eq_zero fun i _ ↦ he _ (hx.2 i) _ (hy.2 i)

theorem topologicalClosure_iSup_feedbackBlock [CompleteSpace H] {F : κ → Submodule ℂ H}
    (hF : (⨆ k, F k).topologicalClosure = ⊤) :
    (⨆ k, feedbackBlock (ι := ι) (F k)).topologicalClosure = ⊤ := by
  classical
  let E := ⨆ k, feedbackBlock (ι := ι) (F k)
  let Q := E.topologicalClosure
  let : CompleteSpace Q := (Submodule.isClosed_topologicalClosure E).completeSpace_coe
  apply Submodule.orthogonal_eq_bot_iff.mp
  rw [Submodule.orthogonal_closure, Submodule.eq_bot_iff]
  intro x hx
  have hor (k : κ) {v : W} (hv : v ∈ feedbackBlock (ι := ι) (F k)) : ⟪v, x⟫_ℂ = 0 :=
    (Submodule.mem_orthogonal E x).mp hx _ (Submodule.mem_iSup_of_mem k hv)
  have hfirst : x.fst = 0 := by
    apply eq_zero_of_mem_each_orthogonal hF
    intro k
    apply ((F k).mem_orthogonal _).mpr
    intro v hv
    have he := hor k (v := WithLp.toLp 2 (v, 0)) (by exact ⟨hv, fun _ ↦ (F k).zero_mem⟩)
    change ⟪v, x.ofLp.1⟫_ℂ = 0
    simpa only [WithLp.prod_inner_apply, WithLp.ofLp_toLp, inner_zero_left, add_zero] using he
  have hsecond (i : ι) : x.snd i = 0 := by
    apply eq_zero_of_mem_each_orthogonal hF
    intro k
    apply ((F k).mem_orthogonal _).mpr
    intro v hv
    have hmem : WithLp.toLp 2 ((0 : H), PiLp.single 2 i v) ∈
        feedbackBlock (ι := ι) (F k) := by
      refine ⟨(F k).zero_mem, fun j ↦ ?_⟩
      change (PiLp.single 2 i v : PiLp 2 fun _ : ι ↦ H) j ∈ F k
      by_cases hj : j = i
      · subst j
        rwa [PiLp.single_eq_same]
      · rw [PiLp.single_eq_of_ne 2 hj]
        exact (F k).zero_mem
    have he := hor k hmem
    change ⟪v, x.ofLp.2.ofLp i⟫_ℂ = 0
    simpa only [WithLp.prod_inner_apply, WithLp.ofLp_toLp, inner_zero_left, zero_add,
      inner_piLp_single_left] using he
  apply WithLp.ofLp_injective 2
  exact Prod.ext hfirst (PiLp.ext fun i ↦ hsecond i)

/-- An operator preserving all enlarged blocks coordinatewise is again an orthogonal sum of
finite-dimensional reducing operators when the original blocks span densely. -/
theorem exists_reducing_finite_blocks_of_feedback_blocks [CompleteSpace H]
    {F : κ → Submodule ℂ H} [∀ k, FiniteDimensional ℂ (F k)]
    (hFortho : Pairwise fun i j ↦ F i ⟂ F j) (hFtop : (⨆ k, F k).topologicalClosure = ⊤)
    {B : W →L[ℂ] W}
    (hB : ∀ k (x : W), x.fst ∈ F k → (∀ i, x.snd i ∈ F k) →
      (B x).fst ∈ F k ∧ ∀ i, (B x).snd i ∈ F k) :
    ∃ G : κ → Submodule ℂ W, (∀ k, FiniteDimensional ℂ (G k)) ∧
      Pairwise (fun i j ↦ G i ⟂ G j) ∧ (⨆ k, G k).topologicalClosure = ⊤ ∧
      (∀ k x, x ∈ G k → B x ∈ G k) ∧ (∀ k x, x ∈ G k → B.adjoint x ∈ G k) := by
  let G (k : κ) := feedbackBlock (ι := ι) (F k)
  have hGortho : Pairwise fun i j ↦ G i ⟂ G j := fun _ _ hij ↦ isOrtho_feedbackBlock (hFortho hij)
  have hGtop : (⨆ k, G k).topologicalClosure = ⊤ := topologicalClosure_iSup_feedbackBlock hFtop
  have hBG (k : κ) (x : W) (hx : x ∈ G k) : B x ∈ G k := hB k x hx.1 hx.2
  refine ⟨G, fun _ ↦ inferInstance, hGortho, hGtop, hBG, fun k _ hx ↦ ?_⟩
  exact adjoint_mem_of_mem_each_orthogonal_block hGtop hGortho hBG k hx

end Feedback

end TransitiveOperators
