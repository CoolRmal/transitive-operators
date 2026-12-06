module

public import TransitiveOperators.Approx.Absorption
public import TransitiveOperators.Approx.TwoBlockModel

/-!
# Diagonal summands in the two-block model
-/

@[expose] public section

noncomputable section

namespace TransitiveOperators

open scoped ENNReal InnerProductSpace InnerProduct

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The closed linear span of an orthonormal family. -/
def closedSpan {ι : Type*} (f : ι → H) : Submodule ℂ H :=
  (Submodule.span ℂ (Set.range f)).topologicalClosure

instance {ι : Type*} (f : ι → H) : CompleteSpace (closedSpan f) :=
  (Submodule.isClosed_topologicalClosure _).completeSpace_coe

omit [CompleteSpace H] in
theorem mem_closedSpan_range {ι : Type*} (f : ι → H) (i : ι) : f i ∈ closedSpan f :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span (Set.mem_range_self i))

/-- An orthonormal family indexes a Hilbert basis of its own closed span. -/
theorem exists_hilbertBasis_closedSpan {ι : Type*} {f : ι → H} (hf : Orthonormal ℂ f) :
    ∃ b : HilbertBasis ι ℂ (closedSpan f), ∀ i, (b i : H) = f i := by
  let E := closedSpan f
  let g : ι → E := fun i ↦ ⟨f i, mem_closedSpan_range f i⟩
  have hg : Orthonormal ℂ g := ⟨hf.1, hf.2⟩
  have hOrth : (Submodule.span ℂ (Set.range g))ᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro x hx
    have hxOrth : (x : H) ∈ Eᗮ := by
      change (x : H) ∈ (Submodule.span ℂ (Set.range f)).topologicalClosureᗮ
      rw [Submodule.orthogonal_closure, Submodule.mem_orthogonal]
      intro v hv
      refine Submodule.span_induction (s := Set.range f) (p := fun v _ ↦ ⟪v, (x : H)⟫_ℂ = 0)
        ?_ (by simp) (fun _ _ _ _ ha hb ↦ by simp [inner_add_left, ha, hb])
        (fun _ _ _ ha ↦ by simp [inner_smul_left, ha]) hv
      rintro _ ⟨i, rfl⟩
      exact (Submodule.mem_orthogonal _ _).mp hx _ (Submodule.subset_span (Set.mem_range_self i))
    exact Subtype.ext (Submodule.disjoint_def.mp E.orthogonal_disjoint _ x.property hxOrth)
  refine ⟨HilbertBasis.mkOfOrthogonalEqBot hg hOrth, fun i ↦ ?_⟩
  change ((HilbertBasis.mkOfOrthogonalEqBot hg hOrth i : E) : H) = f i
  rw [HilbertBasis.coe_mkOfOrthogonalEqBot]

/-- Split the diagonal into finitely many exact copies of itself when every value occurs
infinitely often. -/
theorem exists_reindex_diagonalOp_repeat
    (b : HilbertBasis ℕ ℂ H) {d : ℕ → ℂ}
    (hdInfinite : ∀ i, {j | d j = d i}.Infinite) {J : Type*} [Countable J] (j₀ : J) :
    ∃ e : ℕ ≃ J × ℕ,
      diagonalOp (b.reindex e) (fun p ↦ d p.2) = diagonalOp b d := by
  have f (i : ℕ) : {p : J × ℕ | d i = d p.2}.Infinite := by
    apply ((hdInfinite i).image (f := fun j ↦ (j₀, j))
      (fun _ _ _ _ h ↦ congrArg Prod.snd h)).mono
    rintro _ ⟨j, hj, rfl⟩
    exact Eq.symm hj
  obtain ⟨e, he⟩ := exists_equiv_forall_rel (fun i (p : J × ℕ) ↦ d i = d p.2)
    f (fun p ↦ hdInfinite p.2)
  refine ⟨e, ?_⟩
  rw [diagonalOp_reindex]
  congr 1
  exact funext fun i ↦ (he i).symm

/-- A summably approximate reducing eigenvector family yields a reducing diagonal summand on
the closed span of that family. -/
theorem exists_reducing_diagonal_of_orthonormal_summable
    {f : ℕ → H} (hf : Orthonormal ℂ f) {d : ℕ → ℂ} (hd : Memℓp d ∞)
    {T : H →L[ℂ] H}
    (hs : Summable (fun n ↦ ‖T (f n) - d n • f n‖ + ‖(T†) (f n) - star (d n) • f n‖)) :
    ∃ (b : HilbertBasis ℕ ℂ (closedSpan f)) (T' : H →L[ℂ] H),
      ‖T - T'‖ ≤ ∑' n, (‖T (f n) - d n • f n‖ + ‖(T†) (f n) - star (d n) • f n‖) ∧
      IsCompactOperator (T - T') ∧
      T' = liftFrom (closedSpan f)ᗮ (compressTo (closedSpan f)ᗮ T) +
        liftFrom (closedSpan f) (diagonalOp b d) := by
  obtain ⟨b, hb⟩ := exists_hilbertBasis_closedSpan hf
  have hs' : Summable (fun n ↦ ‖T (b n) - d n • (b n : H)‖ +
      ‖(T†) (b n) - star (d n) • (b n : H)‖) := by simpa only [hb] using hs
  obtain ⟨T', hn, hc, hT'⟩ := exists_reducing_diagonal_of_summable (closedSpan f) b hd hs'
  refine ⟨b, T', by simpa only [hb] using hn, hc, ?_⟩
  simpa only [liftFrom_compressTo, Submodule.starProjection_orthogonal'] using hT'


theorem exists_reducing_diagonal_of_orthonormal_le
    {f : ℕ → H} (hf : Orthonormal ℂ f) {d : ℕ → ℂ} (hd : Memℓp d ∞)
    {T : H →L[ℂ] H} {ε : ℕ → ℝ} (hε : Summable ε)
    (hle : ∀ n, ‖T (f n) - d n • f n‖ + ‖(T†) (f n) - star (d n) • f n‖ ≤ ε n) :
    ∃ b : HilbertBasis ℕ ℂ (closedSpan f),
      ‖T - (liftFrom (closedSpan f)ᗮ (compressTo (closedSpan f)ᗮ T) +
        liftFrom (closedSpan f) (diagonalOp b d))‖ ≤ ∑' n, ε n := by
  have hs : Summable (fun n ↦ ‖T (f n) - d n • f n‖ + ‖(T†) (f n) - star (d n) • f n‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ add_nonneg (norm_nonneg _) (norm_nonneg _)) hle hε
  obtain ⟨b, T', hn, -, hT'⟩ := exists_reducing_diagonal_of_orthonormal_summable hf hd hs
  rw [hT'] at hn
  exact ⟨b, hn.trans (hs.tsum_le_tsum hle hε)⟩

namespace TwoBlockModel

variable {T : H →L[ℂ] H} {d : ℕ → ℂ} {ε : ℕ → ℝ}
  (M : TwoBlockModel T d (star d) ε)

local instance : CompleteSpace M.H₁ := M.isClosed_H₁.completeSpace_coe

abbrev eCorner (k : ℕ) : M.H₁ := ⟨M.e k, M.e_mem_H₁ k⟩
abbrev fCorner (k : ℕ) : M.H₁ᗮ := ⟨M.f k, M.f_mem_orthogonal_H₁ k⟩

theorem norm_corner_defect_e (k : ℕ) :
    ‖compressTo M.H₁ M.T' (M.eCorner k) - d k • M.eCorner k‖ +
      ‖((compressTo M.H₁ M.T')†) (M.eCorner k) - star (d k) • M.eCorner k‖ ≤ ε k := by
  have en := M.norm_sub_apply_e_le k
  have ena := M.norm_starProjection_adjoint_sub_apply_e_le k
  rw [adjoint_compressTo]
  change ‖M.H₁.starProjection (M.T' (M.e k)) - d k • M.e k‖ +
      ‖M.H₁.starProjection ((M.T'†) (M.e k)) - star (d k) • M.e k‖ ≤ ε k
  rw [M.H₁.starProjection_eq_self_iff.mpr (M.apply_mem_H₁ (M.e_mem_H₁ k))]
  have h1 : M.T' (M.e k) - d k • M.e k =
      (M.T' - algebraMap ℂ (H →L[ℂ] H) (d k)) (M.e k) := by
    rw [sub_apply, ContinuousLinearMap.algebraMap_apply]
  have h2 : M.H₁.starProjection ((M.T'†) (M.e k)) - star (d k) • M.e k =
      M.H₁.starProjection (((M.T' - algebraMap ℂ (H →L[ℂ] H) (d k))†) (M.e k)) := by
    rw [adjoint_sub_algebraMap, sub_apply, ContinuousLinearMap.algebraMap_apply,
      map_sub, map_smul, M.H₁.starProjection_eq_self_iff.mpr (M.e_mem_H₁ k)]
    rfl
  rw [h1, h2, M.sub_algebraMap_apply_of_mem_α _ (M.e_mem k),
    M.starProjection_H₁_adjoint_apply_of_mem_α _ (M.e_mem k), adjoint_sub_algebraMap]
  have h3 := (M.α k).norm_starProjection_apply_le
    ((T - algebraMap ℂ (H →L[ℂ] H) (d k)) (M.e k))
  linarith

theorem norm_corner_defect_f (k : ℕ) :
    ‖compressTo M.H₁ᗮ M.T' (M.fCorner k) - d k • M.fCorner k‖ +
      ‖((compressTo M.H₁ᗮ M.T')†) (M.fCorner k) - star (d k) • M.fCorner k‖ ≤ ε k := by
  have en := M.norm_adjoint_sub_apply_f_le k
  have ena := M.norm_starProjection_sub_apply_f_le k
  rw [adjoint_compressTo]
  change ‖M.H₁ᗮ.starProjection (M.T' (M.f k)) - d k • M.f k‖ +
      ‖M.H₁ᗮ.starProjection ((M.T'†) (M.f k)) - star (d k) • M.f k‖ ≤ ε k
  have h1 : M.H₁ᗮ.starProjection (M.T' (M.f k)) - d k • M.f k =
      M.H₁ᗮ.starProjection ((M.T' - algebraMap ℂ (H →L[ℂ] H) (d k)) (M.f k)) := by
    rw [sub_apply, ContinuousLinearMap.algebraMap_apply, map_sub, map_smul,
      M.H₁ᗮ.starProjection_eq_self_iff.mpr (M.f_mem_orthogonal_H₁ k)]
  have h2 : M.H₁ᗮ.starProjection ((M.T'†) (M.f k)) - star (d k) • M.f k =
      M.H₁ᗮ.starProjection (((M.T' - algebraMap ℂ (H →L[ℂ] H) (d k))†) (M.f k)) := by
    rw [adjoint_sub_algebraMap, sub_apply, ContinuousLinearMap.algebraMap_apply,
      map_sub, map_smul, M.H₁ᗮ.starProjection_eq_self_iff.mpr (M.f_mem_orthogonal_H₁ k)]
    rfl
  rw [h1, h2, M.starProjection_orthogonal_H₁_sub_algebraMap_apply_of_mem_γ _ (M.f_mem k),
    M.adjoint_apply_of_mem_γ _ (M.f_mem k)]
  rw [M.H₁ᗮ.starProjection_eq_self_iff.mpr
    (M.γ_le_orthogonal_H₁ k ((M.γ k).starProjection_apply_mem _)), adjoint_sub_algebraMap]
  have h3 := (M.γ k).norm_starProjection_apply_le
    ((T† - algebraMap ℂ (H →L[ℂ] H) (star (d k))) (M.f k))
  change ‖(T† - algebraMap ℂ (H →L[ℂ] H) (star (d k))) (M.f k)‖ ≤ ε k / 2 at en
  change ‖(M.γ k).starProjection ((T - algebraMap ℂ (H →L[ℂ] H)
    (star (star (d k)))) (M.f k))‖ ≤ ε k / 2 at ena
  rw [star_star] at ena
  exact (add_le_add ena (h3.trans en)).trans (by ring_nf; exact le_rfl)

/-- Extract the first reducing diagonal reservoir from the two-block model. -/
theorem exists_diagonal_corner_e (hd : Memℓp d ∞) (hε : Summable ε) :
    ∃ b : HilbertBasis ℕ ℂ (closedSpan M.eCorner),
      ‖compressTo M.H₁ M.T' -
        (liftFrom (closedSpan M.eCorner)ᗮ (compressTo (closedSpan M.eCorner)ᗮ (compressTo M.H₁ M.T')) +
          liftFrom (closedSpan M.eCorner) (diagonalOp b d))‖ ≤ ∑' n, ε n := by
  have he : Orthonormal ℂ M.eCorner := ⟨M.orthonormal_e.1, M.orthonormal_e.2⟩
  exact exists_reducing_diagonal_of_orthonormal_le he hd hε M.norm_corner_defect_e

/-- Extract the second reducing diagonal reservoir from the two-block model. -/
theorem exists_diagonal_corner_f (hd : Memℓp d ∞) (hε : Summable ε) :
    ∃ b : HilbertBasis ℕ ℂ (closedSpan M.fCorner),
      ‖compressTo M.H₁ᗮ M.T' -
        (liftFrom (closedSpan M.fCorner)ᗮ (compressTo (closedSpan M.fCorner)ᗮ (compressTo M.H₁ᗮ M.T')) +
          liftFrom (closedSpan M.fCorner) (diagonalOp b d))‖ ≤ ∑' n, ε n := by
  have hf : Orthonormal ℂ M.fCorner := ⟨M.orthonormal_f.1, M.orthonormal_f.2⟩
  exact exists_reducing_diagonal_of_orthonormal_le hf hd hε M.norm_corner_defect_f

/-- Replace both diagonal corners of the model simultaneously by nilpotent approximants. -/
theorem exists_nilpotent_close_of_corner_approximants
    {δ : ℝ} {N₁ : M.H₁ →L[ℂ] M.H₁} {N₂ : M.H₁ᗮ →L[ℂ] M.H₁ᗮ}
    (hN₁ : IsNilpotent N₁) (hN₂ : IsNilpotent N₂)
    (h₁ : ‖compressTo M.H₁ M.T' - N₁‖ ≤ δ)
    (h₂ : ‖compressTo M.H₁ᗮ M.T' - N₂‖ ≤ δ) :
    ∃ N : H →L[ℂ] H, IsNilpotent N ∧ ‖T - N‖ ≤ 4 * (∑' k, ε k) + δ := by
  obtain ⟨N, hN, hn⟩ := exists_nilpotent_close_of_compressTo
    (fun _ hx ↦ M.apply_mem_H₁ hx) hN₁ hN₂ h₁ h₂
  refine ⟨N, hN, ?_⟩
  rw [show T - N = (T - M.T') + (M.T' - N) by abel]
  exact (norm_add_le _ _).trans (add_le_add M.norm_sub_le hn)

end TwoBlockModel

end TransitiveOperators
