module

public import TransitiveOperators.Approx.AbsorptionModel
public import TransitiveOperators.Approx.Corner

/-!
# Diagonal absorption of scalar flags
-/

@[expose] public section

noncomputable section

namespace TransitiveOperators

open scoped ENNReal InnerProductSpace InnerProduct

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private theorem sub_add_starProjection_mem_orthogonal (K L : Submodule ℂ H)
    [K.HasOrthogonalProjection] [L.HasOrthogonalProjection] (hKL : K ⟂ L) (x : H) :
    x - (K.starProjection x + L.starProjection x) ∈ (K ⊔ L)ᗮ := by
  rw [← Submodule.inf_orthogonal, Submodule.mem_inf]
  constructor
  · have h1 := K.sub_starProjection_mem_orthogonal x
    have h2 := hKL.symm (L.starProjection_apply_mem x)
    simpa only [sub_add_eq_sub_sub] using Kᗮ.sub_mem h1 h2
  · have h1 := L.sub_starProjection_mem_orthogonal x
    have h2 := hKL (K.starProjection_apply_mem x)
    simpa only [add_comm (K.starProjection x), sub_add_eq_sub_sub] using Lᗮ.sub_mem h1 h2

/-- Orthogonal closed summands have a closed sum. -/
theorem hasOrthogonalProjection_sup_of_isOrtho (K L : Submodule ℂ H)
    [K.HasOrthogonalProjection] [L.HasOrthogonalProjection] (hKL : K ⟂ L) :
    (K ⊔ L).HasOrthogonalProjection :=
  ⟨fun x ↦ ⟨K.starProjection x + L.starProjection x,
    Submodule.add_mem _ (Submodule.mem_sup_left (K.starProjection_apply_mem x))
      (Submodule.mem_sup_right (L.starProjection_apply_mem x)),
    sub_add_starProjection_mem_orthogonal K L hKL x⟩⟩

/-- Concatenating Hilbert bases of orthogonal summands produces a Hilbert basis of their sum. -/
theorem exists_hilbertBasis_of_isOrtho_sup {K L : Submodule ℂ H}
    {ι ι' : Type*} [CompleteSpace K] [CompleteSpace L] [CompleteSpace (K ⊔ L : Submodule ℂ H)]
    (b : HilbertBasis ι ℂ K) (c : HilbertBasis ι' ℂ L) (hKL : K ⟂ L) :
    ∃ u : HilbertBasis (ι ⊕ ι') ℂ (K ⊔ L : Submodule ℂ H),
      (∀ i, (u (Sum.inl i) : H) = b i) ∧ (∀ j, (u (Sum.inr j) : H) = c j) := by
  let f : ι ⊕ ι' → (K ⊔ L : Submodule ℂ H) := Sum.elim
    (fun i ↦ ⟨b i, Submodule.mem_sup_left (b i).property⟩)
    (fun j ↦ ⟨c j, Submodule.mem_sup_right (c j).property⟩)
  have hf : Orthonormal ℂ f := by
    constructor
    · rintro (i | j)
      · exact b.orthonormal.1 i
      · exact c.orthonormal.1 j
    · rintro (i | j) (i' | j') hij
      · exact b.orthonormal.2 (fun h ↦ hij (congrArg Sum.inl h))
      · change ⟪(b i : H), (c j' : H)⟫_ℂ = 0
        exact Submodule.inner_right_of_mem_orthogonal (b i).property (hKL.symm (c j').property)
      · change ⟪(c j : H), (b i' : H)⟫_ℂ = 0
        exact Submodule.inner_right_of_mem_orthogonal (c j).property (hKL (b i').property)
      · exact c.orthonormal.2 (fun h ↦ hij (congrArg Sum.inr h))
  have horth : (Submodule.span ℂ (Set.range f))ᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro x hx
    rw [Submodule.mem_orthogonal] at hx
    obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.mp x.property
    have hy0 : (⟨y, hy⟩ : K) = 0 := by
      apply b.repr.injective
      ext i
      rw [HilbertBasis.repr_apply_apply, map_zero, lp.coeFn_zero, Pi.zero_apply]
      have hi := hx (f (Sum.inl i)) (Submodule.subset_span (Set.mem_range_self _))
      change ⟪(b i : H), (x : H)⟫_ℂ = 0 at hi
      change ⟪(b i : H), y⟫_ℂ = 0
      rwa [← hyz, inner_add_right,
        Submodule.inner_right_of_mem_orthogonal (b i).property (hKL.symm hz), add_zero] at hi
    have hz0 : (⟨z, hz⟩ : L) = 0 := by
      apply c.repr.injective
      ext j
      rw [HilbertBasis.repr_apply_apply, map_zero, lp.coeFn_zero, Pi.zero_apply]
      have hj := hx (f (Sum.inr j)) (Submodule.subset_span (Set.mem_range_self _))
      change ⟪(c j : H), (x : H)⟫_ℂ = 0 at hj
      change ⟪(c j : H), z⟫_ℂ = 0
      rwa [← hyz, inner_add_right,
        Submodule.inner_right_of_mem_orthogonal (c j).property (hKL hy), zero_add] at hj
    apply Subtype.ext
    change (x : H) = 0
    have hyy : y = 0 := congrArg Subtype.val hy0
    have hzz : z = 0 := congrArg Subtype.val hz0
    rw [← hyz, hyy, hzz, add_zero]
  refine ⟨HilbertBasis.mkOfOrthogonalEqBot hf horth, fun i ↦ ?_, fun j ↦ ?_⟩
  · change ((HilbertBasis.mkOfOrthogonalEqBot hf horth (Sum.inl i) : (K ⊔ L : Submodule ℂ H)) : H) = _
    rw [HilbertBasis.coe_mkOfOrthogonalEqBot]
    rfl
  · change ((HilbertBasis.mkOfOrthogonalEqBot hf horth (Sum.inr j) : (K ⊔ L : Submodule ℂ H)) : H) = _
    rw [HilbertBasis.coe_mkOfOrthogonalEqBot]
    rfl


/-- A scalar summand can use a diagonal summand to reach the norm closure of the nilpotents,
up to the distance of its scalar from the connected diagonal spectrum. -/
theorem exists_nilpotent_close_of_scalar_and_diagonal
    [TopologicalSpace.SeparableSpace H]
    {X Y : Submodule ℂ H} [CompleteSpace X] [CompleteSpace Y]
    [CompleteSpace (X ⊔ Y : Submodule ℂ H)] (hXY : X ⟂ Y)
    (b : HilbertBasis ℕ ℂ Y) {d : ℕ → ℂ} {K : Set ℂ}
    (hKc : IsCompact K) (hK : IsPreconnected K) (hK0 : 0 ∈ K)
    (hKd : closure (Set.range d) = K)
    {a : ℂ} {r : ℝ} (hr : 0 ≤ r) (ha : ∃ z ∈ K, ‖a - z‖ ≤ r)
    {S : (X ⊔ Y : Submodule ℂ H) →L[ℂ] (X ⊔ Y : Submodule ℂ H)}
    (hX : ∀ x (hx : x ∈ X),
      (S ⟨x, Submodule.mem_sup_left hx⟩ : H) = a • x)
    (hY : ∀ n, (S ⟨b n, Submodule.mem_sup_right (b n).property⟩ : H) = d n • (b n : H))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ N : (X ⊔ Y : Submodule ℂ H) →L[ℂ] (X ⊔ Y : Submodule ℂ H),
      IsNilpotent N ∧ ‖S - N‖ ≤ r + δ := by
  let E : Submodule ℂ H := X ⊔ Y
  obtain ⟨ι, c, -⟩ := exists_hilbertBasis ℂ X
  obtain ⟨u, hl, hr'⟩ := exists_hilbertBasis_of_isOrtho_sup c b hXY
  let e : ι ⊕ ℕ → ℂ := Sum.elim (fun _ ↦ a) d
  have hdK (i : ℕ) : d i ∈ K := hKd ▸ subset_closure (Set.mem_range_self i)
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp hKc.isBounded
  have he : Memℓp e ∞ := memℓp_infty_of_norm_le (M := max ‖a‖ M) (by
    rintro (i | n)
    · exact le_max_left _ _
    · exact (hM _ (hdK n)).trans (le_max_right _ _))
  have hS : S = diagonalOp u e := by
    refine (eq_diagonalOp_iff u he).mpr ?_
    rintro (i | n)
    · apply Subtype.ext
      change (S (u (Sum.inl i)) : H) = a • (u (Sum.inl i) : H)
      have h : u (Sum.inl i) = ⟨c i, Submodule.mem_sup_left (c i).property⟩ :=
        Subtype.ext (hl i)
      rw [h]
      exact hX _ (c i).property
    · apply Subtype.ext
      change (S (u (Sum.inr n)) : H) = d n • (u (Sum.inr n) : H)
      have h : u (Sum.inr n) = ⟨b n, Submodule.mem_sup_right (b n).property⟩ :=
        Subtype.ext (hr' n)
      rw [h]
      exact hY n
  have hE : ¬ FiniteDimensional ℂ E := by
    intro hfin
    have hu : Orthonormal ℂ fun n : ℕ ↦ u (Sum.inr n) :=
      u.orthonormal.comp Sum.inr Sum.inr_injective
    exact Module.Finite.not_linearIndependent_of_infinite _ hu.linearIndependent
  have hI : closure (e '' Set.range Sum.inr) = K := by
    rw [← Set.range_comp]
    exact hKd
  obtain ⟨D, hD, hSD⟩ := exists_diagonalOp_close_to_nilpotentClosure hE u hKc hK hK0 he hr
    (by rintro (i | n); exact ha; exact ⟨d n, hdK n, by simpa [e] using hr⟩) hI
  obtain ⟨N, hN, hdN⟩ := Metric.mem_closure_iff.1 hD δ hδ
  refine ⟨N, hN, ?_⟩
  rw [hS, show diagonalOp u e - N = (diagonalOp u e - D) + (D - N) by abel]
  rw [dist_eq_norm] at hdN
  exact (norm_add_le _ _).trans (add_le_add hSD hdN.le)


theorem flagBlock_sup_of_isOrtho {m : ℕ} (F G : Fin (m + 1) → Submodule ℂ H)
    (hFG : ∀ i j, F i ⟂ G j) (i : Fin m) :
    flagBlock (fun j ↦ F j ⊔ G j) i = flagBlock F i ⊔ flagBlock G i := by
  ext x
  change (x ∈ F i.succ ⊔ G i.succ ∧ x ∈ (F i.castSucc ⊔ G i.castSucc)ᗮ) ↔
    x ∈ (F i.succ ⊓ (F i.castSucc)ᗮ) ⊔ (G i.succ ⊓ (G i.castSucc)ᗮ)
  rw [← Submodule.inf_orthogonal, Submodule.mem_inf]
  constructor
  · rintro ⟨hxs, hxF, hxG⟩
    obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp hxs
    have hyF : y ∈ (F i.castSucc)ᗮ := by
      simpa only [add_sub_cancel_right] using
        (F i.castSucc)ᗮ.sub_mem hxF ((hFG _ _).symm hz)
    have hzG : z ∈ (G i.castSucc)ᗮ := by
      simpa only [add_sub_cancel_left] using
        (G i.castSucc)ᗮ.sub_mem hxG (hFG _ _ hy)
    exact Submodule.mem_sup.mpr ⟨y, ⟨hy, hyF⟩, z, ⟨hz, hzG⟩, rfl⟩
  · intro hx
    obtain ⟨y, ⟨hy, hyF⟩, z, ⟨hz, hzG⟩, rfl⟩ := Submodule.mem_sup.mp hx
    exact ⟨Submodule.mem_sup.mpr ⟨y, hy, z, hz, rfl⟩,
      (F i.castSucc)ᗮ.add_mem hyF ((hFG _ _).symm hz),
      (G i.castSucc)ᗮ.add_mem (hFG _ _ hy) hzG⟩

variable [CompleteSpace H] [TopologicalSpace.SeparableSpace H]

/-- Each scalar layer of an invariant flag can use one diagonal reservoir copy. -/
theorem exists_nilpotent_close_of_scalar_flag_and_reserve
    {m : ℕ} (F G : Fin (m + 1) → Submodule ℂ H)
    [∀ i, (F i).HasOrthogonalProjection] [∀ i, (G i).HasOrthogonalProjection]
    [∀ i, CompleteSpace (flagBlock F i)] [∀ i, CompleteSpace (flagBlock G i)]
    (hFG : ∀ i j, F i ⟂ G j)
    (hF : Monotone F) (hG : Monotone G)
    (hF0 : F 0 = ⊥) (hG0 : G 0 = ⊥) (hlast : F (Fin.last m) ⊔ G (Fin.last m) = ⊤)
    {T : H →L[ℂ] H} (hTF : ∀ i, ∀ x ∈ F i, T x ∈ F i) (hTG : ∀ i, ∀ x ∈ G i, T x ∈ G i)
    {K : Set ℂ} (hKc : IsCompact K) (hK : IsPreconnected K) (hK0 : 0 ∈ K)
    (a : Fin m → ℂ) (b : ∀ i, HilbertBasis ℕ ℂ (flagBlock G i)) (d : ℕ → ℂ)
    (hKd : closure (Set.range d) = K)
    {r : ℝ} (hr : 0 ≤ r) (ha : ∀ i, ∃ z ∈ K, ‖a i - z‖ ≤ r)
    (hA : ∀ i x, x ∈ flagBlock F i → T x - a i • x ∈ F i.castSucc)
    (hD : ∀ i n, T (b i n) = d n • (b i n : H))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ N : H →L[ℂ] H, IsNilpotent N ∧ ‖T - N‖ ≤ r + δ := by
  let W (i : Fin (m + 1)) := F i ⊔ G i
  let _ (i) : (W i).HasOrthogonalProjection := hasOrthogonalProjection_sup_of_isOrtho _ _ (hFG i i)
  have hX (i : Fin m) : flagBlock F i ⟂ flagBlock G i :=
    (hFG i.succ i.succ).mono inf_le_left inf_le_left
  let _ (i : Fin m) : (flagBlock W i).HasOrthogonalProjection := by
    rw [flagBlock_sup_of_isOrtho _ _ hFG]
    exact hasOrthogonalProjection_sup_of_isOrtho _ _ (hX i)
  have hWT (i) (x) (hx : x ∈ W i) : T x ∈ W i := by
    obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp hx
    rw [map_add]
    exact Submodule.mem_sup.mpr ⟨_, hTF i _ hy, _, hTG i _ hz, rfl⟩
  refine exists_nilpotent_close_of_flag W (fun _ _ hij ↦ sup_le_sup (hF hij) (hG hij))
    (by simp [W, hF0, hG0]) hlast hWT (by positivity) fun i ↦ ?_
  let X := flagBlock F i
  let Y := flagBlock G i
  have hWi : flagBlock W i = X ⊔ Y := flagBlock_sup_of_isOrtho F G hFG i
  have hle : F i.castSucc ≤ (X ⊔ Y)ᗮ := by
    rw [← Submodule.inf_orthogonal]
    exact le_inf (by
      have : X ≤ (F i.castSucc)ᗮ := inf_le_right
      exact (Submodule.isOrtho_iff_le.2 this).symm) (hFG i.castSucc i.succ |>.mono_right (show Y ≤ G i.succ from inf_le_left))
  let _ : (X ⊔ Y).HasOrthogonalProjection := hasOrthogonalProjection_sup_of_isOrtho _ _ (hX i)
  let _ : CompleteSpace (X ⊔ Y : Submodule ℂ H) :=
    (isClosed_of_hasOrthogonalProjection (X ⊔ Y)).completeSpace_coe
  have hin : ∀ x (hx : x ∈ X),
      (compressTo (X ⊔ Y) T ⟨x, Submodule.mem_sup_left hx⟩ : H) = a i • x := by
    intro x hx
    have h₁ : (X ⊔ Y).starProjection (T x - a i • x) = 0 :=
      (Submodule.starProjection_apply_eq_zero_iff _).mpr (hle (hA i x hx))
    rw [map_sub, sub_eq_zero, (X ⊔ Y).starProjection_eq_self_iff.mpr
      (Submodule.smul_mem _ _ (Submodule.mem_sup_left hx))] at h₁
    exact h₁
  have hdn : ∀ n,
      (compressTo (X ⊔ Y) T ⟨b i n, Submodule.mem_sup_right (b i n).property⟩ : H) =
        d n • (b i n : H) := by
    intro n
    change (X ⊔ Y).starProjection (T (b i n)) = _
    rw [hD]
    exact (X ⊔ Y).starProjection_eq_self_iff.mpr
      (Submodule.smul_mem _ _ (Submodule.mem_sup_right (b i n).property))
  have hnil := exists_nilpotent_close_of_scalar_and_diagonal
    (hX i) (b i) hKc hK hK0 hKd hr (ha i) hin hdn hδ
  let P (E : Submodule ℂ H) :=
    ∀ [E.HasOrthogonalProjection], ∃ N : E →L[ℂ] E,
      IsNilpotent N ∧ ‖compressTo E T - N‖ ≤ r + δ
  have he : P (X ⊔ Y) := hnil
  have hw : P (flagBlock W i) := @Eq.mp _ _ (congrArg P hWi.symm) @he
  exact hw

end TransitiveOperators
