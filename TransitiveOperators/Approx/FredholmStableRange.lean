module

public import TransitiveOperators.Approx.FredholmCorrection
public import TransitiveOperators.Approx.TriangularSpectrum
public import Mathlib.Analysis.Normed.Operator.Fredholm.Open

/-!
# The stable range of a Fredholm operator

The descending spaces `ker A ∩ range (A ^ n)` stabilize because the kernel is finite
dimensional. This implies surjectivity of `A` on its stable range
`⋂ n, range (A ^ n)`: a preimage at a stabilization level differs from every
deeper preimage by a vector in the stabilized space.
-/

@[expose] public section

noncomputable section

open ContinuousLinearMap Filter Topology
open scoped InnerProductSpace

namespace TransitiveOperators

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The algebraic intersection of the ranges of all powers. -/
def stableRange (A : H →L[ℂ] H) : Submodule ℂ H :=
  ⨅ n : ℕ, (A ^ n : H →L[ℂ] H).range

theorem mem_stableRange_iff {A : H →L[ℂ] H} {x : H} :
    x ∈ stableRange A ↔ ∀ n : ℕ, x ∈ (A ^ n : H →L[ℂ] H).range :=
  Submodule.mem_iInf _

theorem stableRange_le_range_pow (A : H →L[ℂ] H) (n : ℕ) :
    stableRange A ≤ (A ^ n : H →L[ℂ] H).range := iInf_le _ _

theorem stableRange_le_range (A : H →L[ℂ] H) : stableRange A ≤ A.range := by
  simpa using stableRange_le_range_pow A 1

/-- The power ranges form a descending sequence. -/
theorem antitone_range_pow (A : H →L[ℂ] H) :
    Antitone (fun n : ℕ ↦ (A ^ n : H →L[ℂ] H).range) := by
  intro i j hij
  rintro y ⟨x, rfl⟩
  refine ⟨(A ^ (j-i)) x, ?_⟩
  change (A ^ i) ((A ^ (j-i)) x) = (A ^ j) x
  rw [← mul_apply_eq_comp, ← pow_add]
  congr 2
  omega

/-- A finite-dimensional kernel meets the power ranges in an eventually constant subspace. -/
theorem exists_kernel_inf_range_pow_eq (A : H →L[ℂ] H) [FiniteDimensional ℂ A.ker] :
    ∃ N : ℕ, ∀ n ≥ N,
      A.ker ⊓ (A ^ n : H →L[ℂ] H).range = A.ker ⊓ stableRange A := by
  classical
  let D : ℕ → Submodule ℂ H := fun n ↦ A.ker ⊓ (A ^ n : H →L[ℂ] H).range
  let ld : ℕ → ℕ := fun n ↦ Module.finrank ℂ (D n)
  have hfin (n : ℕ) : FiniteDimensional ℂ (D n) :=
    Submodule.finiteDimensional_of_le inf_le_left
  have hD : Antitone D := fun _ _ h ↦ inf_le_inf_left _ (antitone_range_pow A h)
  have hM : ∃ d : ℕ, d ∈ Set.range ld := ⟨ld 0, 0, rfl⟩
  let d := Nat.find hM
  obtain ⟨N, hN⟩ : d ∈ Set.range ld := Nat.find_spec hM
  have heq (n : ℕ) (hn : N ≤ n) : D n = D N := by
    let : FiniteDimensional ℂ (D N) := hfin N
    apply Submodule.eq_of_le_of_finrank_le (hD hn)
    change ld N ≤ ld n
    rw [hN]
    exact Nat.find_min' hM ⟨n, rfl⟩
  refine ⟨N, fun n hn ↦ (heq n hn).trans ?_⟩
  refine le_antisymm ?_ (inf_le_inf_left _ (stableRange_le_range_pow A N))
  intro x hx
  change x ∈ A.ker ∧ x ∈ stableRange A
  refine ⟨hx.1, mem_stableRange_iff.mpr fun m ↦ ?_⟩
  rcases le_total m N with h | h
  · exact (hD h hx).2
  · exact (show x ∈ D m by rwa [heq m h]).2

theorem mapsTo_stableRange (A : H →L[ℂ] H) : Set.MapsTo A (stableRange A) (stableRange A) := by
  intro x hx
  apply mem_stableRange_iff.mpr
  intro n
  obtain ⟨y, hy⟩ := (mem_stableRange_iff.mp hx) n
  refine ⟨A y, ?_⟩
  change (A ^ n) (A y) = A x
  rw [← mul_apply_eq_comp, ← pow_succ, pow_succ', mul_apply_eq_comp]
  exact congrArg A hy

/-- On its stable range an operator with finite-dimensional kernel is onto. -/
theorem exists_preimage_mem_stableRange (A : H →L[ℂ] H) [FiniteDimensional ℂ A.ker]
    {y : H} (hy : y ∈ stableRange A) : ∃ x ∈ stableRange A, A x = y := by
  obtain ⟨N, hN⟩ := exists_kernel_inf_range_pow_eq A
  have hpre (n : ℕ) : ∃ x ∈ (A ^ n : H →L[ℂ] H).range, A x = y := by
    obtain ⟨u, hu⟩ := (mem_stableRange_iff.mp hy) (n + 1)
    refine ⟨(A ^ n) u, ⟨u, rfl⟩, ?_⟩
    rwa [← mul_apply_eq_comp, ← pow_succ']
  obtain ⟨x, hx, hxy⟩ := hpre N
  refine ⟨x, mem_stableRange_iff.mpr fun n ↦ ?_, hxy⟩
  rcases le_total n N with h | h
  · exact antitone_range_pow A h hx
  · obtain ⟨z, hz, hzy⟩ := hpre n
    have hdiff : x-z ∈ A.ker ⊓ (A ^ N : H →L[ℂ] H).range := by
      refine ⟨?_, Submodule.sub_mem _ hx (antitone_range_pow A h hz)⟩
      change A (x-z) = 0
      rw [map_sub, hxy, hzy, sub_self]
    have hzn : x-z ∈ (A ^ n : H →L[ℂ] H).range := by
      rw [hN N le_rfl] at hdiff
      exact stableRange_le_range_pow A n hdiff.2
    simpa using Submodule.add_mem _ hzn hz

theorem isFredholm_pow {A : H →L[ℂ] H} (hA : A.IsFredholm) (n : ℕ) :
    (A ^ n).IsFredholm := by
  induction n with
  | zero =>
    rw [pow_zero]
    exact ContinuousLinearMap.IsFredholm.id (𝕜 := ℂ) (E := H)
  | succ n ih =>
    rw [pow_succ']
    exact hA.comp ih

/-- All power ranges of a Fredholm operator are closed, so their intersection is closed. -/
theorem isClosed_stableRange (A : H →L[ℂ] H) (hA : A.IsFredholm) :
    IsClosed (stableRange A : Set H) := by
  rw [stableRange, Submodule.coe_iInf]
  exact isClosed_iInter (fun n ↦ (isFredholm_pow hA n).isClosed_range)


section Compression

/-- The quotient compression by an invariant closed subspace intertwines the original
operator and its orthogonal projection onto the complement. -/
theorem compressTo_orthogonal_apply_projection {A : H →L[ℂ] H} {M : Submodule ℂ H}
    [CompleteSpace M] (hAM : Set.MapsTo A M M) (x : H) :
    compressTo Mᗮ A (Mᗮ.orthogonalProjectionOnto x) = Mᗮ.orthogonalProjectionOnto (A x) := by
  rw [compressTo_apply, Submodule.coe_orthogonalProjectionOnto_apply,
    Submodule.starProjection_orthogonal_val, map_sub, map_sub]
  have h0 := Submodule.orthogonalProjectionOnto_apply_of_mem_orthogonal
    (K := Mᗮ) (M.le_orthogonal_orthogonal (hAM (M.starProjection_apply_mem x)))
  rw [h0, sub_zero]

/-- The same intertwining holds for all powers. -/
theorem compressTo_orthogonal_pow_apply_projection {A : H →L[ℂ] H} {M : Submodule ℂ H}
    [CompleteSpace M] (hAM : Set.MapsTo A M M) (x : H) (n : ℕ) :
    (compressTo Mᗮ A ^ n) (Mᗮ.orthogonalProjectionOnto x) =
      Mᗮ.orthogonalProjectionOnto ((A ^ n) x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, compressTo_orthogonal_apply_projection hAM,
      pow_succ', mul_apply_eq_comp]

/-- Compression onto the orthogonal complement of an invariant subspace represents the
quotient of the range. -/
theorem mem_range_compressTo_orthogonal_pow_iff {A : H →L[ℂ] H} {M : Submodule ℂ H}
    [CompleteSpace M] (hAM : Set.MapsTo A M M) (n : ℕ) (x : Mᗮ) :
    x ∈ (compressTo Mᗮ A ^ n : Mᗮ →L[ℂ] Mᗮ).range ↔
      (x : H) ∈ (A ^ n : H →L[ℂ] H).range ⊔ M := by
  constructor
  · rintro ⟨y, rfl⟩
    have hs := compressTo_orthogonal_pow_apply_projection hAM (y : H) n
    rw [Submodule.orthogonalProjectionOnto_mem_subspace_eq_self y] at hs
    change ((compressTo Mᗮ A ^ n) y : H) ∈ _
    rw [hs, Submodule.coe_orthogonalProjectionOnto_apply, Submodule.starProjection_orthogonal_val]
    apply Submodule.sub_mem _
    · exact (le_sup_left : (A ^ n : H →L[ℂ] H).range ≤ _ ⊔ M) (LinearMap.mem_range_self _ _)
    · exact (le_sup_right : M ≤ (A ^ n : H →L[ℂ] H).range ⊔ _) (M.starProjection_apply_mem _)
  · intro hx
    obtain ⟨p, ⟨y, hpy⟩, q, hq, hpq⟩ := Submodule.mem_sup.mp hx
    refine ⟨Mᗮ.orthogonalProjectionOnto y, ?_⟩
    change (compressTo Mᗮ A ^ n) (Mᗮ.orthogonalProjectionOnto y) = x
    rw [compressTo_orthogonal_pow_apply_projection hAM, show (A ^ n) y = p from hpy,
      ← Submodule.orthogonalProjectionOnto_mem_subspace_eq_self x, ← hpq, map_add,
      Submodule.orthogonalProjectionOnto_apply_of_mem_orthogonal (M.le_orthogonal_orthogonal hq),
      add_zero]

/-- Compressing off a closed invariant subspace with a closed sum with the original
range again gives a closed range. -/
theorem isClosed_range_compressTo_orthogonal {A : H →L[ℂ] H} {M : Submodule ℂ H}
    [CompleteSpace M] (hAM : Set.MapsTo A M M) (hcl : IsClosed (↑(A.range ⊔ M) : Set H)) :
    IsClosed ((compressTo Mᗮ A).range : Set Mᗮ) := by
  have he : ((compressTo Mᗮ A).range : Set Mᗮ) =
      (fun x : Mᗮ ↦ (x : H)) ⁻¹' (↑(A.range ⊔ M) : Set H) := by
    ext x
    simpa using mem_range_compressTo_orthogonal_pow_iff hAM 1 x
  rw [he]
  exact hcl.preimage continuous_subtypeVal

/-- If an invariant subspace is mapped onto by a power, the corresponding kernel of
the quotient is obtained by projecting the original power kernel. -/
theorem finiteDimensional_ker_compressTo_orthogonal_pow {A : H →L[ℂ] H} {M : Submodule ℂ H}
    [CompleteSpace M] (hAM : Set.MapsTo A M M) (n : ℕ)
    (honto : ∀ y ∈ M, ∃ x ∈ M, (A ^ n) x = y)
    [FiniteDimensional ℂ (A ^ n : H →L[ℂ] H).ker] :
    FiniteDimensional ℂ (compressTo Mᗮ A ^ n : Mᗮ →L[ℂ] Mᗮ).ker := by
  let B := compressTo Mᗮ A
  have hp (x : (A ^ n : H →L[ℂ] H).ker) : Mᗮ.orthogonalProjectionOnto (x : H) ∈
      (B ^ n : Mᗮ →L[ℂ] Mᗮ).ker := by
    change (B ^ n) (Mᗮ.orthogonalProjectionOnto (x : H)) = 0
    rw [compressTo_orthogonal_pow_apply_projection hAM, show (A ^ n) (x : H) = 0 from x.2,
      map_zero]
  let f := (Mᗮ.orthogonalProjectionOnto.toLinearMap.comp
    (A ^ n : H →L[ℂ] H).ker.subtype).codRestrict _ hp
  apply Module.Finite.of_surjective f
  intro x
  have hx0 : Mᗮ.orthogonalProjectionOnto ((A ^ n) (x : Mᗮ)) = 0 := by
    rw [← compressTo_orthogonal_pow_apply_projection hAM,
      Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]
    exact x.2
  have hxM : (A ^ n) (x : Mᗮ) ∈ M := by
    rw [Submodule.orthogonalProjectionOnto_eq_zero_iff] at hx0
    simpa using hx0
  obtain ⟨y, hy, hyx⟩ := honto _ hxM
  have hxk : (x : H) - y ∈ (A ^ n : H →L[ℂ] H).ker := by
    change (A ^ n) ((x : H) - y) = 0
    rw [map_sub, hyx, sub_self]
  refine ⟨⟨(x : H) - y, hxk⟩, ?_⟩
  apply Subtype.ext
  change Mᗮ.orthogonalProjectionOnto ((x : H) - y) = (x : Mᗮ)
  rw [map_sub, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self,
    Submodule.orthogonalProjectionOnto_apply_of_mem_orthogonal (M.le_orthogonal_orthogonal hy),
    sub_zero]

theorem exists_preimage_pow_mem_stableRange (A : H →L[ℂ] H) [FiniteDimensional ℂ A.ker]
    (n : ℕ) {y : H} (hy : y ∈ stableRange A) :
    ∃ x ∈ stableRange A, (A ^ n) x = y := by
  induction n generalizing y with
  | zero => exact ⟨y, hy, by simp⟩
  | succ n ih =>
    obtain ⟨z, hz, hzy⟩ := exists_preimage_mem_stableRange A hy
    obtain ⟨x, hx, hxz⟩ := ih hz
    refine ⟨x, hx, ?_⟩
    rwa [pow_succ', mul_apply_eq_comp, hxz]

theorem ker_inf_range_pow_compressTo_stableRange_eq_bot (A : H →L[ℂ] H)
    [FiniteDimensional ℂ A.ker] [CompleteSpace (stableRange A)]
    (n : ℕ) (hn : A.ker ⊓ (A ^ n : H →L[ℂ] H).range = A.ker ⊓ stableRange A) :
    (compressTo (stableRange A)ᗮ A).ker ⊓
        (compressTo (stableRange A)ᗮ A ^ n : _ →L[ℂ] _).range = ⊥ := by
  let M := stableRange A
  apply le_antisymm ?_ bot_le
  intro x hx
  have hx0 : Mᗮ.orthogonalProjectionOnto (A (x : H)) = 0 := hx.1
  have hxM : A (x : H) ∈ M := by
    rw [Submodule.orthogonalProjectionOnto_eq_zero_iff] at hx0
    simpa [M] using hx0
  obtain ⟨y, hy, hyx⟩ := exists_preimage_mem_stableRange A hxM
  have hxran : (x : H) ∈ (A ^ n : H →L[ℂ] H).range := by
    have h := (mem_range_compressTo_orthogonal_pow_iff (mapsTo_stableRange A) n x).mp hx.2
    rwa [sup_eq_left.mpr (stableRange_le_range_pow A n)] at h
  have hdiff : (x : H) - y ∈ A.ker ⊓ (A ^ n : H →L[ℂ] H).range := by
    refine ⟨?_, Submodule.sub_mem _ hxran (stableRange_le_range_pow A n hy)⟩
    change A ((x : H) - y) = 0
    rw [map_sub, hyx, sub_self]
  rw [hn] at hdiff
  have hx' : (x : H) ∈ M := by
    simpa using M.add_mem hdiff.2 hy
  rw [Submodule.mem_bot]
  exact Subtype.ext (Submodule.disjoint_def.mp M.orthogonal_disjoint (x : H) hx' x.2)

/-- Injectivity of a closed-range operator persists through small scalar shifts. -/
private theorem eventually_injective_sub_scalar_of_isClosed_range [CompleteSpace H]
    (A : H →L[ℂ] H) (hA : Function.Injective A) (hcl : IsClosed (A.range : Set H)) :
    ∀ᶠ z : ℂ in 𝓝 0, Function.Injective (A - algebraMap ℂ (H →L[ℂ] H) z) := by
  obtain ⟨C, hC⟩ := A.antilipschitz_of_injective_of_isClosed_range hA hcl
  have hz : ∀ᶠ z : ℂ in 𝓝 0, (C : ℝ) * ‖z‖ < 1 := by
    apply (isOpen_lt ((continuous_const : Continuous fun _ : ℂ ↦ (C : ℝ)).mul
      continuous_norm) continuous_const).mem_nhds
    simp
  filter_upwards [hz] with z hz
  apply (A - algebraMap ℂ (H →L[ℂ] H) z).toLinearMap.ker_eq_bot.mp ?_
  apply le_antisymm ?_ bot_le
  intro x hx
  have hx' : A x = z • x := by
    simpa [sub_apply, ContinuousLinearMap.algebraMap_apply, sub_eq_zero]
      using (show (A - algebraMap ℂ (H →L[ℂ] H) z) x = 0 from hx)
  have hb := A.bound_of_antilipschitz hC x
  rw [hx', norm_smul, ← mul_assoc] at hb
  rw [Submodule.mem_bot]
  by_contra h
  exact (not_lt_of_ge hb) (by nlinarith [mul_lt_mul_of_pos_right hz (norm_pos_iff.mpr h)])

/-- A closed-range operator whose kernel separates from a power range has no nonzero
eigenvalues near zero, provided the corresponding power kernel is finite-dimensional. -/
theorem eventually_injective_sub_scalar_of_ker_inf_range_pow_eq_bot [CompleteSpace H]
    (A : H →L[ℂ] H) (hcl : IsClosed (A.range : Set H)) (n : ℕ)
    [FiniteDimensional ℂ (A ^ n : H →L[ℂ] H).ker]
    (hn : A.ker ⊓ (A ^ n : H →L[ℂ] H).range = ⊥) :
    ∀ᶠ z : ℂ in 𝓝[≠] 0, Function.Injective (A - algebraMap ℂ (H →L[ℂ] H) z) := by
  let G := (A ^ n : H →L[ℂ] H).ker
  have hG : Set.MapsTo A G G := by
    intro x hx
    change (A ^ n) x = 0 at hx
    change (A ^ n) (A x) = 0
    rw [← mul_apply_eq_comp, ← pow_succ, pow_succ', mul_apply_eq_comp, hx, map_zero]
  let B := compressTo Gᗮ A
  have hB : Function.Injective B := by
    apply B.toLinearMap.ker_eq_bot.mp
    apply le_antisymm ?_ bot_le
    intro x hx
    have hx0 : Gᗮ.orthogonalProjectionOnto (A (x : H)) = 0 := hx
    rw [Submodule.orthogonalProjectionOnto_eq_zero_iff] at hx0
    have hx' : A (x : H) ∈ G := by simpa using hx0
    have hAn : (A ^ n) (x : H) ∈ A.ker ⊓ (A ^ n : H →L[ℂ] H).range := by
      refine ⟨?_, ⟨(x : H), rfl⟩⟩
      change A ((A ^ n) (x : H)) = 0
      rw [← mul_apply_eq_comp, ← pow_succ', pow_succ, mul_apply_eq_comp]
      exact hx'
    rw [hn, Submodule.mem_bot] at hAn
    rw [Submodule.mem_bot]
    exact Subtype.ext (Submodule.disjoint_def.mp G.orthogonal_disjoint (x : H) hAn x.2)
  have hBcl : IsClosed (B.range : Set Gᗮ) :=
    isClosed_range_compressTo_orthogonal hG (Submodule.isClosed_sup_finiteDimensional _ _ hcl)
  have he := eventually_injective_sub_scalar_of_isClosed_range B hB hBcl
  filter_upwards [he.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with z hz hzne
  apply (A - algebraMap ℂ (H →L[ℂ] H) z).toLinearMap.ker_eq_bot.mp
  apply le_antisymm ?_ bot_le
  intro x hx
  have hAx : A x = z • x := by
    simpa [sub_apply, ContinuousLinearMap.algebraMap_apply, sub_eq_zero]
      using (show (A - algebraMap ℂ (H →L[ℂ] H) z) x = 0 from hx)
  have hBx : B (Gᗮ.orthogonalProjectionOnto x) = z • Gᗮ.orthogonalProjectionOnto x := by
    rw [compressTo_orthogonal_apply_projection hG, hAx, map_smul]
  have hP : Gᗮ.orthogonalProjectionOnto x = 0 := by
    apply hz
    simp [ContinuousLinearMap.algebraMap_apply, hBx]
  rw [Submodule.orthogonalProjectionOnto_eq_zero_iff] at hP
  have hxG : x ∈ G := by simpa using hP
  have hp (m : ℕ) : (A ^ m) x = z ^ m • x := by
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ, mul_apply_eq_comp, hAx, map_smul, ih, smul_smul, mul_comm z, pow_succ]
  have hx0 : (A ^ n) x = 0 := hxG
  rw [hp] at hx0
  change z ≠ 0 at hzne
  rw [Submodule.mem_bot]
  exact (smul_eq_zero.mp hx0).resolve_left (pow_ne_zero _ hzne)

end Compression

/-- Intersecting the kernel with an invariant subspace gives the kernel of the
restricted operator. -/
def kerRestrictEquivInf {A : H →L[ℂ] H} {M : Submodule ℂ H} (hAM : Set.MapsTo A M M) :
    (A.restrict hAM).ker ≃ₗ[ℂ] ↥(A.ker ⊓ M) where
  toFun x := ⟨x, congrArg Subtype.val x.2, x.1.2⟩
  invFun x := ⟨⟨x, x.2.2⟩, Subtype.ext x.2.1⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem mapsTo_sub_scalar_of_mapsTo {A : H →L[ℂ] H} {M : Submodule ℂ H}
    (hAM : Set.MapsTo A M M) (z : ℂ) :
    Set.MapsTo (A - algebraMap ℂ (H →L[ℂ] H) z) M M := by
  intro x hx
  simpa [ContinuousLinearMap.algebraMap_apply] using M.sub_mem (hAM hx) (M.smul_mem z hx)

theorem restrict_sub_scalar {A : H →L[ℂ] H} {M : Submodule ℂ H}
    (hAM : Set.MapsTo A M M) (z : ℂ) :
    (A - algebraMap ℂ (H →L[ℂ] H) z).restrict (mapsTo_sub_scalar_of_mapsTo hAM z) =
      A.restrict hAM - algebraMap ℂ (M →L[ℂ] M) z := by
  apply ContinuousLinearMap.ext
  intro x
  apply Subtype.ext
  change (A - algebraMap ℂ (H →L[ℂ] H) z) (x : H) =
    A (x : H) - z • (x : H)
  rw [sub_apply, ContinuousLinearMap.algebraMap_apply]

private theorem tendsto_sub_scalar_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] (A : E →L[ℂ] E) :
    Tendsto (fun z : ℂ ↦ A - algebraMap ℂ (E →L[ℂ] E) z) (𝓝 0) (𝓝 A) := by
  have h : Continuous (fun z : ℂ ↦ A - algebraMap ℂ (E →L[ℂ] E) z) := by
    change Continuous (fun z : ℂ ↦ A - z • (1 : E →L[ℂ] E))
    exact continuous_const.sub (continuous_id.smul continuous_const)
  have ht := h.continuousAt (x := 0)
  change Tendsto _ _ (𝓝 (A - algebraMap ℂ (E →L[ℂ] E) 0)) at ht
  simpa using ht

/-- Surjectivity of a Hilbert-space operator persists through sufficiently small
scalar shifts. -/
private theorem eventually_surjective_sub_scalar [CompleteSpace H]
    (A : H →L[ℂ] H) (hA : Function.Surjective A) :
    ∀ᶠ z : ℂ in 𝓝 0, Function.Surjective (A - algebraMap ℂ (H →L[ℂ] H) z) := by
  have hr : A.range = ⊤ := LinearMap.range_eq_top.mpr hA
  have hcl : IsClosed (A.range : Set H) := by simp [hr]
  obtain ⟨R, -, hR⟩ := exists_pseudoInverse hcl
  have hAR : A * R = 1 := by
    ext x
    have hr0 := hR x
    rw [hr, Submodule.top_orthogonal_eq_bot, Submodule.mem_bot] at hr0
    exact (sub_eq_zero.mp hr0).symm
  have hU : ∀ᶠ z : ℂ in 𝓝 0, IsUnit ((A - algebraMap ℂ (H →L[ℂ] H) z) * R) := by
    have hT := (tendsto_sub_scalar_zero A).mul_const R
    rw [hAR] at hT
    exact hT (Units.isOpen.mem_nhds isUnit_one)
  filter_upwards [hU] with z hz
  intro x
  obtain ⟨U, hU⟩ := hz
  refine ⟨R ((↑U⁻¹ : H →L[ℂ] H) x), ?_⟩
  rw [← mul_apply_eq_comp, ← hU, ← mul_apply_eq_comp, Units.mul_inv]
  rfl

private theorem finrank_ker_eq_index_of_surjective {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] (A : E →L[ℂ] E) (hA : Function.Surjective A) :
    (Module.finrank ℂ A.ker : ℤ) = A.index := by
  exact (LinearMap.index_of_surjective (f := A.toLinearMap) hA).symm

/-- Near zero, the punctured nullity of a Fredholm pencil equals the dimension of
the kernel in its stable range. This is the stable-range formula in AFV II, Lemma 2.1. -/
theorem eventually_finrank_ker_sub_scalar_eq_stableRange [CompleteSpace H]
    (A : H →L[ℂ] H) (hA : A.IsFredholm) :
    ∀ᶠ z : ℂ in 𝓝[≠] 0,
      Module.finrank ℂ (A - algebraMap ℂ (H →L[ℂ] H) z).ker =
        Module.finrank ℂ (A.ker ⊓ stableRange A : Submodule ℂ H) := by
  let : FiniteDimensional ℂ A.ker := hA.finite_ker
  obtain ⟨n, hn⟩ := exists_kernel_inf_range_pow_eq A
  let M := stableRange A
  let : CompleteSpace M := (isClosed_stableRange A hA).completeSpace_coe
  let B := compressTo Mᗮ A
  let : FiniteDimensional ℂ (A ^ n : H →L[ℂ] H).ker := (isFredholm_pow hA n).finite_ker
  let : FiniteDimensional ℂ (B ^ n : Mᗮ →L[ℂ] Mᗮ).ker :=
    finiteDimensional_ker_compressTo_orthogonal_pow (mapsTo_stableRange A) n
      (fun _ hx ↦ exists_preimage_pow_mem_stableRange A n hx)
  have hBcl : IsClosed (B.range : Set Mᗮ) := by
    apply isClosed_range_compressTo_orthogonal (mapsTo_stableRange A)
    simpa [sup_eq_left.mpr (stableRange_le_range A)] using hA.isClosed_range
  have hinj :=
    eventually_injective_sub_scalar_of_ker_inf_range_pow_eq_bot B hBcl n
      (ker_inf_range_pow_compressTo_stableRange_eq_bot A n (hn n le_rfl))
  let C := A.restrict (mapsTo_stableRange A)
  have hCsurj : Function.Surjective C := by
    intro y
    obtain ⟨x, hx, he⟩ := exists_preimage_mem_stableRange A y.2
    exact ⟨⟨x, hx⟩, Subtype.ext he⟩
  have hCker : FiniteDimensional ℂ C.ker :=
    (kerRestrictEquivInf (mapsTo_stableRange A)).symm.finiteDimensional
      (V := ↥(A.ker ⊓ M))
  let : FiniteDimensional ℂ C.ker := hCker
  have hCR : C.range = ⊤ := LinearMap.range_eq_top.mpr hCsurj
  let : Subsingleton (M ⧸ C.range) := Submodule.Quotient.subsingleton_iff.mpr hCR
  have hCF : C.IsFredholm := isFredholm_of_closedRange_finiteDefect C (by simp [hCR])
  have hidx : ∀ᶠ z : ℂ in 𝓝 0, (C - algebraMap ℂ (M →L[ℂ] M) z).index = C.index :=
    (tendsto_sub_scalar_zero C) hCF.eventually_nhds_index_eq
  filter_upwards [hinj, (eventually_surjective_sub_scalar C hCsurj).filter_mono
    nhdsWithin_le_nhds, hidx.filter_mono nhdsWithin_le_nhds] with z hiz hsz hdz
  let D := A - algebraMap ℂ (H →L[ℂ] H) z
  have hDM := mapsTo_sub_scalar_of_mapsTo (mapsTo_stableRange A) z
  have hc : D.ker ≤ M := by
    intro x hx
    have hPx : Mᗮ.orthogonalProjectionOnto x = 0 := by
      apply hiz
      rw [← compressTo_sub_scalar, compressTo_orthogonal_apply_projection hDM]
      change Mᗮ.orthogonalProjectionOnto (D x) = _
      rw [show D x = 0 from hx, map_zero, map_zero]
    rw [Submodule.orthogonalProjectionOnto_eq_zero_iff] at hPx
    simpa using hPx
  have hd := (kerRestrictEquivInf hDM).finrank_eq
  rw [restrict_sub_scalar (mapsTo_stableRange A), inf_eq_left.mpr hc] at hd
  have hc0 := (kerRestrictEquivInf (mapsTo_stableRange A)).finrank_eq
  have h : (Module.finrank ℂ (C - algebraMap ℂ (M →L[ℂ] M) z).ker : ℤ) =
      (Module.finrank ℂ C.ker : ℤ) := by
    rw [finrank_ker_eq_index_of_surjective _ hsz, finrank_ker_eq_index_of_surjective _ hCsurj, hdz]
  exact hd.symm.trans ((Int.ofNat_inj.mp h).trans hc0)

end TransitiveOperators
