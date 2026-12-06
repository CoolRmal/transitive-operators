module

public import TransitiveOperators.Approx.AbsorptionFlag
public import TransitiveOperators.Approx.AlgebraicApprox
public import TransitiveOperators.Approx.Splitting

/-!
# Splitting the reducing diagonal reserve
-/

@[expose] public section

noncomputable section

namespace TransitiveOperators

open scoped ENNReal InnerProductSpace InnerProduct

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Split a Hilbert basis with an ordered first index into an invariant flag whose (i)-th
orthogonal layer is spanned by the basis vectors with first index (i). -/
theorem exists_reserve_flag {E : Submodule ℂ H} [CompleteSpace E]
    {m : ℕ} (b : HilbertBasis (Fin m × ℕ) ℂ E)
    {d : ℕ → ℂ} {T : H →L[ℂ] H} (hTb : ∀ i n, T (b (i, n)) = d n • (b (i, n) : H)) :
    ∃ (G : Fin (m + 1) → Submodule ℂ H)
      (_ : ∀ j, (G j).HasOrthogonalProjection)
      (_ : ∀ i, CompleteSpace (flagBlock G i))
      (c : ∀ i, HilbertBasis ℕ ℂ (flagBlock G i)),
      Monotone G ∧ G 0 = ⊥ ∧ G (Fin.last m) = E ∧ (∀ j x, x ∈ G j → T x ∈ G j) ∧
      ∀ i n, (c i n : H) = b (i, n) := by
  let f : Fin m × ℕ → H := fun p ↦ b p
  let s (j : Fin (m + 1)) : Set H := f '' {p | p.1.val < j.val}
  let G (j : Fin (m + 1)) : Submodule ℂ H := (Submodule.span ℂ (s j)).topologicalClosure
  let e (i : Fin m) (n : ℕ) : H := f (i, n)
  let Y (i : Fin m) := closedSpan (e i)
  have hG (j) : IsClosed (G j : Set H) := Submodule.isClosed_topologicalClosure _
  let _ (j) : CompleteSpace (G j) := (hG j).completeSpace_coe
  let _ (i) : CompleteSpace (flagBlock G i) :=
    ((hG i.succ).inter (G i.castSucc).isClosed_orthogonal).completeSpace_coe
  have hE : IsClosed (E : Set H) := completeSpace_coe_iff_isComplete.mp inferInstance |>.isClosed
  have hGE (j) : G j ≤ E := by
    refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_) hE
    rintro _ ⟨p, -, rfl⟩
    exact (b p).property
  have hmon : Monotone G := by
    intro i j hij
    apply Submodule.topologicalClosure_mono
    refine Submodule.span_mono (Set.image_mono fun p hp ↦ ?_)
    exact Nat.lt_of_lt_of_le hp (Fin.le_def.mp hij)
  have hG0 : G 0 = ⊥ := by
    have hs0 : s 0 = ∅ := by ext; simp [s]
    simp [G, hs0, Submodule.span_empty]
  have hGlast : G (Fin.last m) = E := by
    refine (hGE _).antisymm ?_
    let P := (G (Fin.last m)).comap E.subtype
    have htop : (⊤ : Submodule ℂ E) ≤ P := by
      rw [← b.dense_span]
      refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_) ?_
      · rintro _ ⟨p, rfl⟩
        exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨p, p.1.isLt, rfl⟩)
      · exact (hG _).preimage continuous_subtypeVal
    exact fun x hx ↦ htop (Submodule.mem_top (x := (⟨x, hx⟩ : E)))
  have hTG (j) (x) (hx : x ∈ G j) : T x ∈ G j := by
    refine mapsTo_topologicalClosure_span (T := T) (s := s j) ?_ x hx
    rintro _ ⟨⟨i, n⟩, hin, rfl⟩
    change T (b (i, n)) ∈ Submodule.span ℂ (s j)
    rw [hTb]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(i, n), hin, rfl⟩)
  have hY (i : Fin m) : Y i ⟂ G i.castSucc := by
    rw [Submodule.isOrtho_iff_le]
    change (Submodule.span ℂ (Set.range (e i))).topologicalClosure ≤
      (Submodule.span ℂ (s i.castSucc)).topologicalClosureᗮ
    rw [Submodule.orthogonal_closure]
    refine Submodule.topologicalClosure_minimal _ ?_ (Submodule.isClosed_orthogonal _)
    rw [← Submodule.isOrtho_iff_le, Submodule.isOrtho_span]
    rintro _ ⟨n, rfl⟩ _ ⟨⟨j, k⟩, hj, rfl⟩
    have hne : (i, n) ≠ (j, k) := by
      intro h
      have : j.val < i.val := hj
      have hij : i = j := congrArg Prod.fst h
      rw [← hij] at this
      exact (lt_irrefl i.val) this
    exact b.orthonormal.2 hne
  have hs (i : Fin m) : s i.succ = s i.castSucc ∪ Set.range (e i) := by
    ext x
    constructor
    · rintro ⟨⟨j, n⟩, hj, rfl⟩
      have hj' : j.val ≤ i.val := Nat.lt_succ_iff.mp hj
      rcases lt_or_eq_of_le hj' with hlt | heq
      · exact Or.inl ⟨(j, n), hlt, rfl⟩
      · have hji : j = i := Fin.ext heq
        exact Or.inr ⟨n, by simp [e, hji]⟩
    · rintro (⟨p, hp, rfl⟩ | ⟨n, rfl⟩)
      · exact ⟨p, Nat.lt_succ_of_lt hp, rfl⟩
      · exact ⟨(i, n), Nat.lt_succ_self i.val, rfl⟩
  have hsucc (i : Fin m) : G i.succ = G i.castSucc ⊔ Y i := by
    let _ : (G i.castSucc ⊔ Y i).HasOrthogonalProjection :=
      hasOrthogonalProjection_sup_of_isOrtho _ _ (hY i).symm
    apply le_antisymm
    · refine Submodule.topologicalClosure_minimal _ ?_ (isClosed_of_hasOrthogonalProjection _)
      rw [hs, Submodule.span_union]
      exact sup_le_sup (Submodule.le_topologicalClosure _) (Submodule.le_topologicalClosure _)
    · apply sup_le (hmon (Fin.castSucc_le_succ i))
      refine Submodule.topologicalClosure_minimal _ ?_ (hG i.succ)
      refine (Submodule.span_mono ?_).trans (Submodule.le_topologicalClosure _)
      rw [hs]
      exact Set.subset_union_right
  have hblock (i : Fin m) : flagBlock G i = Y i := by
    apply le_antisymm
    · intro x hx
      obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp (hsucc i ▸ hx.1)
      have hy' : y ∈ (G i.castSucc)ᗮ := by
        have h := (G i.castSucc)ᗮ.sub_mem hx.2 (hY i hz)
        simpa only [add_sub_cancel_right] using h
      have hy0 := Submodule.disjoint_def.mp (G i.castSucc).orthogonal_disjoint y hy hy'
      simpa only [hy0, zero_add] using hz
    · exact le_inf ((le_sup_right : Y i ≤ G i.castSucc ⊔ Y i).trans (hsucc i).ge) (hY i)
  have hb (i : Fin m) : ∃ c : HilbertBasis ℕ ℂ (flagBlock G i), ∀ n, (c n : H) = b (i, n) := by
    have he : Orthonormal ℂ (e i) := by
      refine ⟨fun n ↦ b.orthonormal.1 (i, n), fun n k hnk ↦ ?_⟩
      exact b.orthonormal.2 (fun h ↦ hnk (congrArg Prod.snd h))
    let P (V : Submodule ℂ H) := ∃ c : HilbertBasis ℕ ℂ V, ∀ n, (c n : H) = b (i, n)
    have hY' : P (Y i) := exists_hilbertBasis_closedSpan he
    exact (hblock i).symm ▸ hY'
  choose c hc using hb
  exact ⟨G, inferInstance, inferInstance, c, hmon, hG0, hGlast, hTG, hc⟩


variable [TopologicalSpace.SeparableSpace H]

/-- A reducing diagonal with repeated entries supplies one diagonal reserve for each layer
of a scalar flag on its orthogonal complement. -/
theorem exists_nilpotent_close_of_reducing_diagonal_and_flag
    (E : Submodule ℂ H) [CompleteSpace E] (b : HilbertBasis ℕ ℂ E)
    {A : Eᗮ →L[ℂ] Eᗮ} {d : ℕ → ℂ} (hd : Memℓp d ∞) (hmul : ∀ i, {j | d j = d i}.Infinite)
    {m : ℕ} (hm : 0 < m) (F : Fin (m + 1) → Submodule ℂ Eᗮ)
    [∀ j, (F j).HasOrthogonalProjection]
    (hF : Monotone F) (hF0 : F 0 = ⊥) (hFlast : F (Fin.last m) = ⊤)
    (hAF : ∀ i x, x ∈ F i → A x ∈ F i)
    {K : Set ℂ} (hKc : IsCompact K) (hK : IsPreconnected K) (hK0 : 0 ∈ K)
    (a : Fin m → ℂ) (hKd : closure (Set.range d) = K)
    {r : ℝ} (hr : 0 ≤ r) (ha : ∀ i, ∃ z ∈ K, ‖a i - z‖ ≤ r)
    (hA : ∀ i x, x ∈ F i.succ → A x - a i • x ∈ F i.castSucc)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ N : H →L[ℂ] H, IsNilpotent N ∧
      ‖(liftFrom Eᗮ A + liftFrom E (diagonalOp b d)) - N‖ ≤ r + δ := by
  let B := liftFrom Eᗮ A + liftFrom E (diagonalOp b d)
  let F' (i) := (F i).map Eᗮ.subtype
  have hF' (i) : IsClosed (F' i : Set H) :=
    E.isClosed_orthogonal.isClosedEmbedding_subtypeVal.isClosedMap _
      (isClosed_of_hasOrthogonalProjection (F i))
  let _ (j) : CompleteSpace (F' j) := (hF' j).completeSpace_coe
  let _ (i) : CompleteSpace (flagBlock F' i) :=
    ((hF' i.succ).inter (F' i.castSucc).isClosed_orthogonal).completeSpace_coe
  have hBE (x : E) :
      B x = (diagonalOp b d x : H) := by
    have hE₀ := E.orthogonalProjectionOnto_orthogonal_apply_eq_zero x.property
    simp [B, liftFrom, hE₀, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]
  have hBE' (x : Eᗮ) : B x = (A x : H) := by
    have hE₀ : E.orthogonalProjectionOnto (x : H) = 0 :=
      (E.orthogonalProjectionOnto_eq_zero_iff).mpr x.property
    simp [B, liftFrom, hE₀, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]
  obtain ⟨e, he⟩ := exists_reindex_diagonalOp_repeat b hmul (⟨0, hm⟩ : Fin m)
  have hd' : Memℓp (fun p : Fin m × ℕ ↦ d p.2) ∞ := by
    obtain ⟨M, hM⟩ := memℓp_infty_iff.mp hd
    exact memℓp_infty_of_norm_le (fun p ↦ hM (Set.mem_range_self p.2))
  obtain ⟨G, hGP, hGC, c, hGm, hG0, hGl, hBG, hc⟩ := exists_reserve_flag (b.reindex e)
    (T := B) (d := d) (fun i n ↦ by
      rw [hBE, ← he, diagonalOp_apply_basis _ hd']
      rfl)
  have hGle (i) : G i ≤ E := hGl ▸ hGm (Fin.le_last i)
  have hFle (i) : F' i ≤ Eᗮ := by
    rintro _ ⟨x, -, rfl⟩
    exact x.property
  have hF'0 : F' 0 = ⊥ := by simp [F', hF0]
  have hF'l : F' (Fin.last m) = Eᗮ := by simp [F', hFlast, Submodule.range_subtype]
  have hBF (i) (x) (hx : x ∈ F' i) : B x ∈ F' i := by
    obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.mp hx
    change B (y : H) ∈ F' i
    rw [hBE']
    exact Submodule.mem_map_of_mem (hAF i y hy)
  refine exists_nilpotent_close_of_scalar_flag_and_reserve F' G
    (fun i j ↦ (Submodule.isOrtho_orthogonal_left E).mono (hFle i) (hGle j))
    (fun _ _ hij ↦ Submodule.map_mono (hF hij)) hGm hF'0 hG0 ?_ hBF hBG hKc hK hK0
    a c d hKd hr ha ?_ ?_ hδ
  · rw [hF'l, hGl, sup_comm]
    exact Submodule.sup_orthogonal_of_hasOrthogonalProjection
  · intro i x hx
    obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.mp hx.1
    change B (y : H) - a i • (y : H) ∈ F' i.castSucc
    rw [hBE']
    exact Submodule.mem_map_of_mem (hA i y hy)
  · intro i n
    rw [hc, hBE, ← he, diagonalOp_apply_basis _ hd']
    rfl


/-- Adding a reducing diagonal reserve makes a bounded algebraic summand approximately
nilpotent when its spectrum is close to the connected spectrum of the reserve. -/
theorem exists_nilpotent_close_of_algebraic_and_diagonal
    (E : Submodule ℂ H) [CompleteSpace E] (b : HilbertBasis ℕ ℂ E)
    {A : Eᗮ →L[ℂ] Eᗮ} (hA : IsIntegral ℂ A)
    {d : ℕ → ℂ} (hd : Memℓp d ∞) (hmul : ∀ i, {j | d j = d i}.Infinite)
    {K : Set ℂ} (hKc : IsCompact K) (hK : IsPreconnected K) (hK0 : 0 ∈ K)
    (hKd : closure (Set.range d) = K)
    {r : ℝ} (hr : 0 ≤ r) (ha : ∀ a ∈ spectrum ℂ A, ∃ z ∈ K, ‖a - z‖ ≤ r)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ N : H →L[ℂ] H, IsNilpotent N ∧
      ‖(liftFrom Eᗮ A + liftFrom E (diagonalOp b d)) - N‖ ≤ r + δ := by
  obtain ⟨m, F, a, hFP, _, hF, hF0, hFl, hAF, hspec, hdefect⟩ :=
    exists_invariant_scalarFlag_of_isIntegral A hA
  by_cases hm : 0 < m
  · exact exists_nilpotent_close_of_reducing_diagonal_and_flag E b hd hmul hm F hF hF0 hFl hAF
      hKc hK hK0 a hKd hr (fun i ↦ ha _ (hspec i).1) hdefect hδ
  · have heq : (⊥ : Submodule ℂ Eᗮ) = ⊤ := by
      have hm0 : m = 0 := Nat.eq_zero_of_not_pos hm
      subst m
      have hi : (Fin.last 0) = 0 := Fin.ext (by simp)
      rw [hi, hF0] at hFl
      exact hFl
    let F' (_ : Fin (1 + 1)) : Submodule ℂ Eᗮ := ⊥
    have hF'l : F' (Fin.last 1) = ⊤ := heq
    exact exists_nilpotent_close_of_reducing_diagonal_and_flag E b hd hmul one_pos F'
      monotone_const rfl hF'l (by simp [F']) hKc hK hK0 (fun _ ↦ 0) hKd hr
      (fun _ ↦ ⟨0, hK0, by simpa using hr⟩) (by simp [F']) hδ


namespace TwoBlockModel

variable {T : H →L[ℂ] H} {d : ℕ → ℂ} {ε : ℕ → ℝ}
  (M : TwoBlockModel T d (star d) ε)

local instance : CompleteSpace M.H₁ := M.isClosed_H₁.completeSpace_coe

/-- Quantitative AFV absorption for a two-block model. Algebraic approximants to the residual
corners, with spectrum within `r` of the common reserve spectrum, give a nilpotent
approximant to the original operator. -/
theorem exists_nilpotent_close_of_algebraic_residuals
    (hd : Memℓp d ∞) (hmul : ∀ i, {j | d j = d i}.Infinite) (hε : Summable ε)
    {K : Set ℂ} (hKc : IsCompact K) (hK : IsPreconnected K) (hK0 : 0 ∈ K)
    (hKd : closure (Set.range d) = K)
    {r : ℝ} (hr : 0 ≤ r) {η δ : ℝ} (hδ : 0 < δ)
    {A₁ : (closedSpan M.eCorner)ᗮ →L[ℂ] (closedSpan M.eCorner)ᗮ}
    {A₂ : (closedSpan M.fCorner)ᗮ →L[ℂ] (closedSpan M.fCorner)ᗮ}
    (hA₁ : IsIntegral ℂ A₁) (hA₂ : IsIntegral ℂ A₂)
    (h₁ : ‖compressTo (closedSpan M.eCorner)ᗮ (compressTo M.H₁ M.T') - A₁‖ ≤ η)
    (h₂ : ‖compressTo (closedSpan M.fCorner)ᗮ (compressTo M.H₁ᗮ M.T') - A₂‖ ≤ η)
    (hσ₁ : ∀ a ∈ spectrum ℂ A₁, ∃ z ∈ K, ‖a - z‖ ≤ r)
    (hσ₂ : ∀ a ∈ spectrum ℂ A₂, ∃ z ∈ K, ‖a - z‖ ≤ r) :
    ∃ N : H →L[ℂ] H, IsNilpotent N ∧ ‖T - N‖ ≤ 5 * (∑' k, ε k) + η + r + δ := by
  obtain ⟨b₁, hb₁⟩ := M.exists_diagonal_corner_e hd hε
  obtain ⟨b₂, hb₂⟩ := M.exists_diagonal_corner_f hd hε
  let S₁ := liftFrom (closedSpan M.eCorner)ᗮ A₁ + liftFrom (closedSpan M.eCorner) (diagonalOp b₁ d)
  let S₂ := liftFrom (closedSpan M.fCorner)ᗮ A₂ + liftFrom (closedSpan M.fCorner) (diagonalOp b₂ d)
  obtain ⟨N₁, hN₁, hn₁⟩ := exists_nilpotent_close_of_algebraic_and_diagonal
    (closedSpan M.eCorner) b₁ hA₁ hd hmul hKc hK hK0 hKd hr hσ₁ hδ
  obtain ⟨N₂, hN₂, hn₂⟩ := exists_nilpotent_close_of_algebraic_and_diagonal
    (closedSpan M.fCorner) b₂ hA₂ hd hmul hKc hK hK0 hKd hr hσ₂ hδ
  have hS₁ : ‖compressTo M.H₁ M.T' - S₁‖ ≤ (∑' k, ε k) + η :=
    norm_sub_liftFrom_add_liftFrom_le (closedSpan M.eCorner) hb₁ h₁
  have hS₂ : ‖compressTo M.H₁ᗮ M.T' - S₂‖ ≤ (∑' k, ε k) + η :=
    norm_sub_liftFrom_add_liftFrom_le (closedSpan M.fCorner) hb₂ h₂
  have h₁' : ‖compressTo M.H₁ M.T' - N₁‖ ≤ ((∑' k, ε k) + η) + (r + δ) := by
    rw [show compressTo M.H₁ M.T' - N₁ = (compressTo M.H₁ M.T' - S₁) + (S₁ - N₁) by abel]
    exact (norm_add_le _ _).trans (add_le_add hS₁ hn₁)
  have h₂' : ‖compressTo M.H₁ᗮ M.T' - N₂‖ ≤ ((∑' k, ε k) + η) + (r + δ) := by
    rw [show compressTo M.H₁ᗮ M.T' - N₂ = (compressTo M.H₁ᗮ M.T' - S₂) + (S₂ - N₂) by abel]
    exact (norm_add_le _ _).trans (add_le_add hS₂ hn₂)
  obtain ⟨N, hN, hn⟩ := M.exists_nilpotent_close_of_corner_approximants hN₁ hN₂ h₁' h₂'
  exact ⟨N, hN, hn.trans (by linarith)⟩

end TwoBlockModel

end TransitiveOperators
