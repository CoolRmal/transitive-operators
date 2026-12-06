module

public import TransitiveOperators.Approx.AbsorptionSpectrum

/-!
# Finite blocks of the residual compressions
-/

@[expose] public section

noncomputable section

namespace TransitiveOperators

open scoped ENNReal InnerProductSpace InnerProduct

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The closed span of one vector from each mutually orthogonal block can be removed by a
compression, with the remaining space still split into blockwise compressions. -/
theorem exists_reducing_finite_blocks_compressTo_closedSpan_orthogonal
    (F : ℕ → Submodule ℂ H) [∀ k, FiniteDimensional ℂ (F k)]
    (hortho : Pairwise fun i j ↦ F i ⟂ F j) (hF : (⨆ k, F k).topologicalClosure = ⊤)
    {T : H →L[ℂ] H} (hT : ∀ k x, x ∈ F k → T x ∈ F k)
    (hT' : ∀ k x, x ∈ F k → (T†) x ∈ F k)
    {f : ℕ → H} (hf : Orthonormal ℂ f) (hfF : ∀ k, f k ∈ F k) :
    ∃ (G : ℕ → Submodule ℂ (closedSpan f)ᗮ) (_ : ∀ k, FiniteDimensional ℂ (G k)),
      Pairwise (fun i j ↦ G i ⟂ G j) ∧ (⨆ k, G k).topologicalClosure = ⊤ ∧
      (∀ k x, x ∈ G k → compressTo (closedSpan f)ᗮ T x ∈ G k) ∧
      (∀ k x, x ∈ G k → ((compressTo (closedSpan f)ᗮ T)†) x ∈ G k) := by
  let E := closedSpan f
  let G (k : ℕ) : Submodule ℂ Eᗮ := (F k).comap Eᗮ.subtype
  let _ (k) : FiniteDimensional ℂ (G k) := by
    apply FiniteDimensional.of_injective (Eᗮ.subtype.restrict (p := G k) (q := F k) fun _ hx ↦ hx)
    intro x y hxy
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun w : F k ↦ (w : H)) hxy
  have hp (k x) (hx : x ∈ F k) : E.starProjection x = ⟪f k, x⟫_ℂ • f k := by
    refine E.eq_starProjection_of_mem_orthogonal
      (Submodule.smul_mem _ _ (mem_closedSpan_range f k)) ?_
    change x - ⟪f k, x⟫_ℂ • f k ∈ (Submodule.span ℂ (Set.range f)).topologicalClosureᗮ
    rw [Submodule.orthogonal_closure, Submodule.mem_orthogonal]
    intro y hy
    refine Submodule.span_induction (s := Set.range f)
      (p := fun y _ ↦ ⟪y, x - ⟪f k, x⟫_ℂ • f k⟫_ℂ = 0)
      ?_ (by simp) (fun _ _ _ _ ha hb ↦ by simp [inner_add_left, ha, hb])
      (fun _ _ _ ha ↦ by simp [inner_smul_left, ha]) hy
    rintro _ ⟨i, rfl⟩
    rcases eq_or_ne i k with rfl | hik
    · simp [inner_sub_right, inner_smul_right, hf.1 i]
    · simp [inner_sub_right, inner_smul_right, (hortho hik).inner_eq (hfF i) hx, hf.2 hik]
  have hpres (k x) (hx : x ∈ F k) : Eᗮ.starProjection x ∈ F k := by
    rw [Submodule.starProjection_orthogonal_val, hp k x hx]
    exact (F k).sub_mem hx ((F k).smul_mem _ (hfF k))
  refine ⟨G, inferInstance, ?_, ?_, ?_, ?_⟩
  · intro i j hij x hx
    rw [Submodule.mem_orthogonal']
    intro y hy
    exact (hortho hij).inner_eq hx hy
  · rw [← Submodule.orthogonal_eq_bot_iff, Submodule.eq_bot_iff]
    intro x hx
    have hxall : ∀ k y, y ∈ F k → ⟪(x : H), y⟫_ℂ = 0 := by
      intro k y hy
      have hGy : Eᗮ.orthogonalProjectionOnto y ∈ G k := hpres _ _ hy
      have hxy := Submodule.inner_left_of_mem_orthogonal hGy
        (Submodule.orthogonal_le ((le_iSup G k).trans (Submodule.le_topologicalClosure _)) hx)
      change ⟪(x : H), Eᗮ.starProjection y⟫_ℂ = 0 at hxy
      rwa [← Submodule.inner_starProjection_left_eq_right,
        Eᗮ.starProjection_eq_self_iff.mpr x.property] at hxy
    have ho : (x : H) ∈ (⨆ k, F k).topologicalClosureᗮ :=
      mem_orthogonal_topologicalClosure_iSup (fun k y hy ↦ hxall k y hy)
    rw [hF, Submodule.top_orthogonal_eq_bot] at ho
    exact Subtype.ext (by simpa using ho)
  · intro k x hx
    exact hpres _ _ (hT k x hx)
  · intro k x hx
    rw [adjoint_compressTo]
    exact hpres _ _ (hT' k x hx)


private theorem exists_reducing_finite_blocks_in_model_corner
    (E : Submodule ℂ H) [CompleteSpace E] (F : ℕ → Submodule ℂ H)
    [∀ k, FiniteDimensional ℂ (F k)] (hFE : ∀ k, F k ≤ E)
    (hortho : Pairwise fun i j ↦ F i ⟂ F j) (hF : (⨆ k, F k).topologicalClosure = E)
    {T : H →L[ℂ] H}
    (hT : ∀ k x, x ∈ F k → E.starProjection (T x) ∈ F k)
    (hT' : ∀ k x, x ∈ F k → E.starProjection ((T†) x) ∈ F k)
    {f : ℕ → E} (hf : Orthonormal ℂ f) (hfF : ∀ k, (f k : H) ∈ F k) :
    ∃ (G : ℕ → Submodule ℂ (closedSpan f)ᗮ) (_ : ∀ k, FiniteDimensional ℂ (G k)),
      Pairwise (fun i j ↦ G i ⟂ G j) ∧ (⨆ k, G k).topologicalClosure = ⊤ ∧
      (∀ k x, x ∈ G k → compressTo (closedSpan f)ᗮ (compressTo E T) x ∈ G k) ∧
      (∀ k x, x ∈ G k → ((compressTo (closedSpan f)ᗮ (compressTo E T))†) x ∈ G k) := by
  let K (k : ℕ) : Submodule ℂ E := (F k).comap E.subtype
  let _ (k) : FiniteDimensional ℂ (K k) := by
    apply FiniteDimensional.of_injective (E.subtype.restrict (p := K k) (q := F k) fun _ hx ↦ hx)
    intro x y hxy
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun w : F k ↦ (w : H)) hxy
  have horthK : Pairwise fun i j ↦ K i ⟂ K j := by
    intro i j hij x hx
    rw [Submodule.mem_orthogonal']
    exact fun y hy ↦ (hortho hij).inner_eq hx hy
  have hK : (⨆ k, K k).topologicalClosure = ⊤ := by
    rw [← Submodule.orthogonal_eq_bot_iff, Submodule.eq_bot_iff]
    intro x hx
    have ho : (x : H) ∈ (⨆ k, F k).topologicalClosureᗮ := by
      refine mem_orthogonal_topologicalClosure_iSup fun k y hy ↦ ?_
      exact Submodule.inner_left_of_mem_orthogonal (K := K k)
        (show (⟨y, hFE k hy⟩ : E) ∈ K k from hy)
        (Submodule.orthogonal_le ((le_iSup K k).trans (Submodule.le_topologicalClosure _)) hx)
    rw [hF] at ho
    exact Subtype.ext (Submodule.disjoint_def.mp E.orthogonal_disjoint _ x.property ho)
  refine exists_reducing_finite_blocks_compressTo_closedSpan_orthogonal K horthK hK
    (fun k x hx ↦ hT k x hx) (fun k x hx ↦ ?_) hf hfF
  rw [adjoint_compressTo]
  exact hT' k x hx

namespace TwoBlockModel

variable {T : H →L[ℂ] H} {d : ℕ → ℂ} {ε : ℕ → ℝ}
  (M : TwoBlockModel T d (star d) ε)

local instance : CompleteSpace M.H₁ := M.isClosed_H₁.completeSpace_coe

abbrev firstResidual := compressTo (closedSpan M.eCorner)ᗮ (compressTo M.H₁ M.T')
abbrev secondResidual := compressTo (closedSpan M.fCorner)ᗮ (compressTo M.H₁ᗮ M.T')

theorem exists_reducing_finite_blocks_firstResidual :
    ∃ (G : ℕ → Submodule ℂ (closedSpan M.eCorner)ᗮ) (_ : ∀ k, FiniteDimensional ℂ (G k)),
      Pairwise (fun i j ↦ G i ⟂ G j) ∧ (⨆ k, G k).topologicalClosure = ⊤ ∧
      (∀ k x, x ∈ G k → M.firstResidual x ∈ G k) ∧
      (∀ k x, x ∈ G k → (M.firstResidual†) x ∈ G k) := by
  have he : Orthonormal ℂ M.eCorner := ⟨M.orthonormal_e.1, M.orthonormal_e.2⟩
  refine exists_reducing_finite_blocks_in_model_corner M.H₁ M.α M.α_le_H₁ M.isOrtho_α rfl
    ?_ ?_ he M.e_mem
  · intro k x hx
    rw [M.H₁.starProjection_eq_self_iff.mpr (M.apply_mem_H₁ (M.α_le_H₁ k hx))]
    exact M.apply_mem_α hx
  · intro k x hx
    have h := M.starProjection_H₁_adjoint_apply_of_mem_α 0 hx
    simp only [map_zero, sub_zero] at h
    rw [h]
    exact (M.α k).starProjection_apply_mem _

theorem exists_reducing_finite_blocks_secondResidual :
    ∃ (G : ℕ → Submodule ℂ (closedSpan M.fCorner)ᗮ) (_ : ∀ k, FiniteDimensional ℂ (G k)),
      Pairwise (fun i j ↦ G i ⟂ G j) ∧ (⨆ k, G k).topologicalClosure = ⊤ ∧
      (∀ k x, x ∈ G k → M.secondResidual x ∈ G k) ∧
      (∀ k x, x ∈ G k → (M.secondResidual†) x ∈ G k) := by
  have hf : Orthonormal ℂ M.fCorner := ⟨M.orthonormal_f.1, M.orthonormal_f.2⟩
  refine exists_reducing_finite_blocks_in_model_corner M.H₁ᗮ M.γ M.γ_le_orthogonal_H₁
    M.isOrtho_γ M.orthogonal_H₁_eq.symm ?_ ?_ hf M.f_mem
  · intro k x hx
    have h := M.starProjection_orthogonal_H₁_sub_algebraMap_apply_of_mem_γ 0 hx
    simp only [map_zero, sub_zero] at h
    rw [h]
    exact (M.γ k).starProjection_apply_mem _
  · intro k x hx
    have h := M.adjoint_apply_of_mem_γ 0 hx
    simp only [map_zero, sub_zero] at h
    rw [h, M.H₁ᗮ.starProjection_eq_self_iff.mpr
      (M.γ_le_orthogonal_H₁ k ((M.γ k).starProjection_apply_mem _))]
    exact (M.γ k).starProjection_apply_mem _

private theorem injective_sub_scalar_of_surjective_of_reducing_finite_blocks
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    {A : V →L[ℂ] V} (F : ℕ → Submodule ℂ V) [∀ k, FiniteDimensional ℂ (F k)]
    (hF : (⨆ k, F k).topologicalClosure = ⊤) (hA : ∀ k x, x ∈ F k → A.adjoint x ∈ F k)
    (z : ℂ) (hz : Function.Surjective (A - algebraMap ℂ (V →L[ℂ] V) z)) :
    Function.Injective (A - algebraMap ℂ (V →L[ℂ] V) z) := by
  refine injective_of_surjective_of_adjoint_mapsTo_finiteDimensional hz F hF fun k x hx ↦ ?_
  simp only [← ContinuousLinearMap.star_eq_adjoint, Algebra.algebraMap_eq_smul_one,
    star_sub, star_smul, star_one, sub_apply, smul_apply, one_apply_eq_self]
  exact (F k).sub_mem (hA k x hx) ((F k).smul_mem _ hx)

/-- The unmodified finite-block residuals have their spectra inside that of the operator
obtained by removing the small couplings to the diagonal reserves. -/
theorem exists_operator_with_spectra_of_finite_block_residuals
    (hd : Memℓp d ∞) (hε : Summable ε) :
    ∃ B : H →L[ℂ] H, ‖T - B‖ ≤ 6 * (∑' k, ε k) ∧
      spectrum ℂ M.firstResidual ∪ spectrum ℂ M.secondResidual ⊆ spectrum ℂ B := by
  obtain ⟨F, hF, -, hFtop, -, hFadj⟩ := M.exists_reducing_finite_blocks_firstResidual
  obtain ⟨G, hG, -, hGtop, -, hGadj⟩ := M.exists_reducing_finite_blocks_secondResidual
  obtain ⟨B, hB, hs⟩ := M.exists_operator_with_spectra_of_residuals hd hε
    (injective_sub_scalar_of_surjective_of_reducing_finite_blocks F hFtop hFadj)
    (injective_sub_scalar_of_surjective_of_reducing_finite_blocks G hGtop hGadj)
    (η := 0) (by simp) (by simp)
  exact ⟨B, by simpa using hB, hs⟩

end TwoBlockModel

universe u

/-- The case of Voiculescu's algebraic approximation theorem used by AFV's two-block
argument. It applies to orthogonal sums of finite-dimensional operators. -/
def FiniteBlockAlgebraicApproximation : Prop :=
  ∀ (V : Type u) [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    [TopologicalSpace.SeparableSpace V] (A : V →L[ℂ] V)
    (F : ℕ → Submodule ℂ V) [∀ k, FiniteDimensional ℂ (F k)],
    Pairwise (fun i j ↦ F i ⟂ F j) → (⨆ k, F k).topologicalClosure = ⊤ →
    (∀ k x, x ∈ F k → A x ∈ F k) → (∀ k x, x ∈ F k → (A†) x ∈ F k) →
    ∀ η : ℝ, 0 < η → ∃ B : V →L[ℂ] V, IsIntegral ℂ B ∧ ‖A - B‖ ≤ η

/-- AFV's near-spectrum step under the finite-block case of Voiculescu's algebraic
approximation theorem. -/
theorem exists_nilpotent_close_of_finiteBlockAlgebraicApproximation
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] (hAlg : FiniteBlockAlgebraicApproximation.{u})
    {T : H →L[ℂ] H} (hQT : IsLocallyQuasitriangular T)
    (hQT' : IsLocallyQuasitriangular (T†))
    {K : Set ℂ} (hKc : IsCompact K) (hK : IsPreconnected K) (hK0 : 0 ∈ K)
    (hd₁ : K ⊆ leftEssentialSpectrum T) (hd₂ : ∀ z ∈ K, star z ∈ leftEssentialSpectrum (T†))
    {r ρ : ℝ} (hr : 0 < r) (hρ : r < ρ)
    (hσ : ∀ w ∈ spectrum ℂ T, ∃ z ∈ K, ‖w - z‖ < r) :
    ∃ N : H →L[ℂ] H, IsNilpotent N ∧ ‖T - N‖ < ρ := by
  obtain ⟨d, hd, hKd, hmul⟩ := exists_seq_closure_range_eq hKc.isClosed ⟨0, hK0⟩
  refine exists_nilpotent_close_of_algebraic_residual_approximation hQT hQT' hKc hK hK0 hKd hmul
    (fun n ↦ hd₁ (hd n)) (fun n ↦ hd₂ _ (hd n)) ?_ hr hρ hσ
  intro ε M η hη
  let _ : CompleteSpace M.H₁ := M.isClosed_H₁.completeSpace_coe
  obtain ⟨F, hF, hFortho, hFtop, hF₁, hF₂⟩ := M.exists_reducing_finite_blocks_firstResidual
  obtain ⟨G, hG, hGortho, hGtop, hG₁, hG₂⟩ := M.exists_reducing_finite_blocks_secondResidual
  obtain ⟨A₁, hA₁, hn₁⟩ := hAlg _ M.firstResidual F hFortho hFtop hF₁ hF₂ η hη
  obtain ⟨A₂, hA₂, hn₂⟩ := hAlg _ M.secondResidual G hGortho hGtop hG₁ hG₂ η hη
  exact ⟨A₁, A₂, hA₁, hA₂, hn₁, hn₂⟩

end TransitiveOperators
