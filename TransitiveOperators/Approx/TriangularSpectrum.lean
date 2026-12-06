module

public import Mathlib.Analysis.Normed.Operator.Banach
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.Normed.Module.Complemented

/-!
# Spectra of triangular block operators

For an upper triangular operator on a product of two Banach spaces, the spectrum is
contained in the union of the spectra of the diagonal blocks. The reverse inclusion
holds if every surjective scalar shift of the second block is injective.
This is the two-block argument of Apostol–Foiaş–Voiculescu, *On the norm-closure of
nilpotents II*, Proposition 1.1, with only the needed one-sided hypothesis.
-/

@[expose] public section

noncomputable section

namespace TransitiveOperators

open ContinuousLinearMap

variable {𝕜 X Y : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X] [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]

/-- The operator `(x, y) ↦ (A x + C y, B y)`. -/
def upperTriangularOp (A : X →L[𝕜] X) (C : Y →L[𝕜] X) (B : Y →L[𝕜] Y) :
    (X × Y) →L[𝕜] (X × Y) :=
  (A.comp (fst 𝕜 X Y) + C.comp (snd 𝕜 X Y)).prod (B.comp (snd 𝕜 X Y))

@[simp]
theorem upperTriangularOp_apply (A : X →L[𝕜] X) (C : Y →L[𝕜] X) (B : Y →L[𝕜] Y)
    (x : X × Y) : upperTriangularOp A C B x = (A x.1 + C x.2, B x.2) := rfl

theorem bijective_upperTriangularOp {A : X →L[𝕜] X} {B : Y →L[𝕜] Y}
    (C : Y →L[𝕜] X) (hA : Function.Bijective A) (hB : Function.Bijective B) :
    Function.Bijective (upperTriangularOp A C B) := by
  constructor
  · rintro ⟨x, y⟩ ⟨x', y'⟩ h
    have hy : y = y' := hB.1 (congrArg Prod.snd h)
    subst y'
    simp only [upperTriangularOp_apply, Prod.mk.injEq, add_left_inj, and_true] at h
    exact congrArg (fun x ↦ (x, y)) (hA.1 h)
  · rintro ⟨u, v⟩
    obtain ⟨y, hy⟩ := hB.2 v
    obtain ⟨x, hx⟩ := hA.2 (u - C y)
    exact ⟨(x, y), by simp [hx, hy]⟩

theorem bijective_diagonal_of_upperTriangularOp {A : X →L[𝕜] X} {B : Y →L[𝕜] Y}
    {C : Y →L[𝕜] X} (hT : Function.Bijective (upperTriangularOp A C B))
    (hB : Function.Surjective B → Function.Injective B) :
    Function.Bijective A ∧ Function.Bijective B := by
  have hsurj : Function.Surjective B := fun v ↦ by
    obtain ⟨⟨x, y⟩, h⟩ := hT.2 (0, v)
    exact ⟨y, congrArg Prod.snd h⟩
  have hinj := hB hsurj
  refine ⟨⟨fun x x' h ↦ ?_, fun u ↦ ?_⟩, hinj, hsurj⟩
  · have h' : upperTriangularOp A C B (x, 0) = upperTriangularOp A C B (x', 0) := by
      simp [h]
    exact congrArg Prod.fst (hT.1 h')
  · obtain ⟨⟨x, y⟩, h⟩ := hT.2 (u, 0)
    have hy : y = 0 := hinj (by simpa using congrArg Prod.snd h)
    exact ⟨x, by simpa [hy] using congrArg Prod.fst h⟩

theorem upperTriangularOp_sub_scalar (A : X →L[𝕜] X) (C : Y →L[𝕜] X) (B : Y →L[𝕜] Y)
    (z : 𝕜) :
    upperTriangularOp A C B - algebraMap 𝕜 ((X × Y) →L[𝕜] (X × Y)) z =
      upperTriangularOp (A - algebraMap 𝕜 (X →L[𝕜] X) z) C
        (B - algebraMap 𝕜 (Y →L[𝕜] Y) z) := by
  apply ContinuousLinearMap.ext
  intro v
  rcases v with ⟨x, y⟩
  apply Prod.ext
  · simp [Algebra.algebraMap_eq_smul_one, sub_eq_add_neg, add_assoc, add_comm]
  · simp [Algebra.algebraMap_eq_smul_one]

variable [CompleteSpace X] [CompleteSpace Y]

private theorem notMem_spectrum_iff_bijective_sub {E : Type*}
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
    (T : E →L[𝕜] E) (z : 𝕜) :
    z ∉ spectrum 𝕜 T ↔ Function.Bijective (T - algebraMap 𝕜 (E →L[𝕜] E) z) :=
  spectrum.notMem_iff.trans (IsUnit.sub_iff.trans ContinuousLinearMap.isUnit_iff_bijective)

/-- The spectrum of a triangular block operator is contained in the union of the
spectra of its diagonal blocks. -/
theorem spectrum_upperTriangularOp_subset (A : X →L[𝕜] X) (C : Y →L[𝕜] X) (B : Y →L[𝕜] Y) :
    spectrum 𝕜 (upperTriangularOp A C B) ⊆ spectrum 𝕜 A ∪ spectrum 𝕜 B := by
  intro z
  contrapose
  rw [Set.mem_union, not_or, notMem_spectrum_iff_bijective_sub,
    notMem_spectrum_iff_bijective_sub, notMem_spectrum_iff_bijective_sub,
    upperTriangularOp_sub_scalar]
  exact fun h ↦ bijective_upperTriangularOp C h.1 h.2

/-- A two-block triangular operator has exactly the union of the two diagonal
spectra if every surjective scalar shift of the second block is injective. -/
theorem spectrum_upperTriangularOp_eq_union (A : X →L[𝕜] X) (C : Y →L[𝕜] X) (B : Y →L[𝕜] Y)
    (hB : ∀ z : 𝕜, Function.Surjective (B - algebraMap 𝕜 (Y →L[𝕜] Y) z) →
      Function.Injective (B - algebraMap 𝕜 (Y →L[𝕜] Y) z)) :
    spectrum 𝕜 (upperTriangularOp A C B) = spectrum 𝕜 A ∪ spectrum 𝕜 B := by
  refine (spectrum_upperTriangularOp_subset A C B).antisymm fun z ↦ ?_
  contrapose
  rw [Set.mem_union, not_or, notMem_spectrum_iff_bijective_sub,
    notMem_spectrum_iff_bijective_sub, notMem_spectrum_iff_bijective_sub,
    upperTriangularOp_sub_scalar]
  exact fun h ↦ bijective_diagonal_of_upperTriangularOp h (hB z)

section Hilbert

open scoped InnerProductSpace InnerProduct

variable {𝕜 : Type*} [RCLike 𝕜]

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- The diagonal compression of an operator to a subspace with orthogonal projection. -/
def compressTo (K : Submodule 𝕜 H) [K.HasOrthogonalProjection] (T : H →L[𝕜] H) :
    K →L[𝕜] K :=
  K.orthogonalProjectionOnto.comp (T.comp K.subtypeL)

@[simp]
theorem compressTo_apply (K : Submodule 𝕜 H) [K.HasOrthogonalProjection] (T : H →L[𝕜] H)
    (v : K) : compressTo K T v = K.orthogonalProjectionOnto (T v) := rfl

theorem compressTo_sub_scalar (K : Submodule 𝕜 H) [K.HasOrthogonalProjection] (T : H →L[𝕜] H)
    (z : 𝕜) :
    compressTo K (T - algebraMap 𝕜 (H →L[𝕜] H) z) =
      compressTo K T - algebraMap 𝕜 (K →L[𝕜] K) z := by
  apply ContinuousLinearMap.ext
  intro x
  simp [K.orthogonalProjectionOnto_mem_subspace_eq_self, ContinuousLinearMap.algebraMap_apply]

variable [CompleteSpace H]

theorem adjoint_compressTo (K : Submodule 𝕜 H) [CompleteSpace K] (T : H →L[𝕜] H) :
    (compressTo K T)† = compressTo K (T†) := by
  simp only [compressTo, ContinuousLinearMap.adjoint_comp,
    Submodule.adjoint_subtypeL, Submodule.adjoint_orthogonalProjectionOnto,
    ContinuousLinearMap.comp_assoc]

/-- A surjective operator whose adjoint preserves finite-dimensional subspaces with dense span
is injective. Each finite-dimensional restriction of the adjoint is invertible, so the range of
the adjoint is dense. -/
theorem injective_of_surjective_of_adjoint_mapsTo_finiteDimensional
    {B : H →L[𝕜] H} (hsurj : Function.Surjective B)
    {ι : Type*} (F : ι → Submodule 𝕜 H) [∀ i, FiniteDimensional 𝕜 (F i)]
    (hF : (⨆ i, F i).topologicalClosure = ⊤)
    (hinv : ∀ i, ∀ x ∈ F i, (B†) x ∈ F i) :
    Function.Injective B := by
  have hadjInj : Function.Injective (B†) := by
    apply (injective_iff_map_eq_zero (B†)).mpr
    intro x hx
    obtain ⟨y, hy⟩ := hsurj x
    apply (inner_self_eq_zero (𝕜 := 𝕜)).mp
    calc
      ⟪x, x⟫_𝕜 = ⟪x, B y⟫_𝕜 := congrArg (inner 𝕜 x) hy.symm
      _ = 0 := by rw [← adjoint_inner_left, hx, inner_zero_left]
  have hB' (i : ι) : Function.Surjective ((B† : H →ₗ[𝕜] H).restrict (hinv i)) :=
    LinearMap.injective_iff_surjective.mp fun x y hxy ↦
      Subtype.ext (hadjInj (congrArg Subtype.val hxy))
  apply (injective_iff_map_eq_zero B).mpr
  intro x hx
  have hOrth : x ∈ (⨆ i, F i).topologicalClosureᗮ := by
    rw [Submodule.orthogonal_closure, ← Submodule.iInf_orthogonal, Submodule.mem_iInf]
    intro i
    rw [Submodule.mem_orthogonal']
    intro y hy
    obtain ⟨z, hz⟩ := hB' i ⟨y, hy⟩
    have hzy : (B†) (z : H) = y := congrArg Subtype.val hz
    rw [← hzy, adjoint_inner_right, hx, inner_zero_left]
  simpa [hF] using hOrth

omit [CompleteSpace H] in
/-- In the coordinates of an invariant orthogonal splitting the operator is upper triangular. -/
theorem conj_compressTo_eq_upperTriangularOp {K : Submodule 𝕜 H} [CompleteSpace K]
    {T : H →L[𝕜] H} (hK : Set.MapsTo T K K) :
    (K.prodEquivOfIsTopCompl Kᗮ K.isTopCompl_orthogonal).symm.conjContinuousAlgEquiv T =
      upperTriangularOp (compressTo K T)
        (K.orthogonalProjectionOnto.comp (T.comp Kᗮ.subtypeL)) (compressTo Kᗮ T) := by
  let e := K.prodEquivOfIsTopCompl Kᗮ K.isTopCompl_orthogonal
  have heAux (x : H) :
      e.symm x = (K.orthogonalProjectionOnto x, Kᗮ.orthogonalProjectionOnto x) := by
    apply e.injective
    rw [ContinuousLinearEquiv.apply_symm_apply]
    exact (K.starProjection_add_starProjection_orthogonal x).symm
  apply ContinuousLinearMap.ext
  rintro ⟨x, y⟩
  change e.symm (T ((x : H) + y)) = _
  simp only [heAux, map_add, upperTriangularOp_apply, compressTo_apply, Prod.mk.injEq]
  refine ⟨rfl, ?_⟩
  simp [Submodule.orthogonalProjectionOnto_orthogonal_apply_eq_zero (hK x.property)]

/-- Exact spectrum decomposition across an invariant orthogonal splitting, assuming that a
surjective scalar shift of the second diagonal compression is injective. -/
theorem spectrum_eq_union_compressTo {K : Submodule 𝕜 H} [CompleteSpace K] {T : H →L[𝕜] H}
    (hK : ∀ x ∈ K, T x ∈ K)
    (h : ∀ z : 𝕜, Function.Surjective (compressTo Kᗮ (T - algebraMap 𝕜 (H →L[𝕜] H) z)) →
      Function.Injective (compressTo Kᗮ (T - algebraMap 𝕜 (H →L[𝕜] H) z))) :
    spectrum 𝕜 T = spectrum 𝕜 (compressTo K T) ∪ spectrum 𝕜 (compressTo Kᗮ T) := by
  let e := K.prodEquivOfIsTopCompl Kᗮ K.isTopCompl_orthogonal
  rw [← AlgEquiv.spectrum_eq e.symm.conjContinuousAlgEquiv T,
    conj_compressTo_eq_upperTriangularOp (fun _ hx ↦ hK _ hx)]
  apply spectrum_upperTriangularOp_eq_union
  intro z
  rw [← compressTo_sub_scalar]
  exact h z

end Hilbert

end TransitiveOperators
