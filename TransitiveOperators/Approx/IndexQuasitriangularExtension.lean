module

public import TransitiveOperators.Approx.IndexQuasitriangular
public import TransitiveOperators.Approx.TriangularSpectrum

@[expose] public section

noncomputable section

open scoped InnerProductSpace

namespace TransitiveOperators

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private theorem starProjection_map_subtype_apply (M : Submodule ℂ H)
    [M.HasOrthogonalProjection] (L : Submodule ℂ M) [FiniteDimensional ℂ L] (y : H) :
    (L.map M.subtype).starProjection y = (L.starProjection (M.orthogonalProjectionOnto y) : H) := by
  have hLM : L.map M.subtype ≤ M := fun _ ⟨v, _, hv⟩ => hv ▸ v.property
  have hproj : (L.map M.subtype).starProjection (M.starProjection y) =
      (L.map M.subtype).starProjection y :=
    congrArg (fun P : H →L[ℂ] H => P y) (Submodule.starProjection_comp_starProjection_of_le hLM)
  rw [← hproj]
  exact (M.subtypeₗᵢ.map_starProjection L (M.orthogonalProjectionOnto y)).symm

/-- The larger of the two local defects bounds the defect of a triangular extension. -/
theorem HasLocalInvariantDefectLe.of_compressTo [CompleteSpace H]
    (M : Submodule ℂ H) [M.HasOrthogonalProjection] {T : H →L[ℂ] H} {r : ℝ} (hr : 0 ≤ r)
    (hM : ∀ x ∈ M, T x ∈ M)
    (hA : HasLocalInvariantDefectLe (compressTo M T) r)
    (hB : HasLocalInvariantDefectLe (compressTo Mᗮ T) r) : HasLocalInvariantDefectLe T r := by
  intro X hX ε hε
  let C : Mᗮ →L[ℂ] M := M.orthogonalProjectionOnto.comp (T.comp Mᗮ.subtypeL)
  let X₁ := X.map M.orthogonalProjectionOnto.toLinearMap
  let X₂ := X.map Mᗮ.orthogonalProjectionOnto.toLinearMap
  obtain ⟨K, hK, hX₂, hKB⟩ := hB X₂ inferInstance ε hε
  obtain ⟨L, hL, hX₁, hLA⟩ := hA (X₁ ⊔ K.map C.toLinearMap) inferInstance ε hε
  let U := L.map M.subtype
  let V := K.map Mᗮ.subtype
  let F := U ⊔ V
  have hUM : U ≤ M := fun _ ⟨u, _, hu⟩ => hu ▸ u.property
  have hVM : V ≤ Mᗮ := fun _ ⟨v, _, hv⟩ => hv ▸ v.property
  have hUV : U ⟂ V := (M.isOrtho_orthogonal_right).mono hUM hVM
  have hF (y : H) : F.starProjection y =
      (L.starProjection (M.orthogonalProjectionOnto y) : H) +
        (K.starProjection (Mᗮ.orthogonalProjectionOnto y) : H) := by
    rw [starProjection_eq_add_of_isOrtho hUV (rfl : U ⊔ V = F),
      add_apply, starProjection_map_subtype_apply, starProjection_map_subtype_apply]
  have hC (v : Mᗮ) (hv : v ∈ K) : C v ∈ L :=
    (le_sup_right.trans hX₁) (show C v ∈ K.map C.toLinearMap from ⟨v, hv, rfl⟩)
  have hadd (y : H) : (M.orthogonalProjectionOnto y : H) +
      (Mᗮ.orthogonalProjectionOnto y : H) = y := M.starProjection_add_starProjection_orthogonal y
  refine ⟨F, inferInstance, ?_, ?_⟩
  · intro x hx
    rw [← hadd x]
    apply Submodule.add_mem_sup
    · exact ⟨_, (le_sup_left.trans hX₁) (show _ ∈ X₁ from ⟨x, hx, rfl⟩), rfl⟩
    · exact ⟨_, hX₂ ⟨x, hx, rfl⟩, rfl⟩
  · have hrε : 0 ≤ r + ε := add_nonneg hr hε.le
    apply norm_one_sub_mul_mul_starProjection_le_of_forall hrε
    intro x hx
    obtain ⟨_, ⟨u, hu, rfl⟩, _, ⟨v, hv, rfl⟩, rfl⟩ := Submodule.mem_sup.mp hx
    change ‖T ((u : H) + (v : H)) - F.starProjection (T ((u : H) + (v : H)))‖ ≤
      (r + ε) * ‖(u : H) + (v : H)‖
    have hp : M.orthogonalProjectionOnto (T ((u : H) + (v : H))) =
        compressTo M T u + C v := by simp [C]
    have hq : Mᗮ.orthogonalProjectionOnto (T ((u : H) + (v : H))) = compressTo Mᗮ T v := by
      simp [Submodule.orthogonalProjectionOnto_orthogonal_apply_eq_zero (hM u u.property)]
    let a := compressTo M T u - L.starProjection (compressTo M T u)
    let b := compressTo Mᗮ T v - K.starProjection (compressTo Mᗮ T v)
    have hres : T ((u : H) + (v : H)) - F.starProjection (T ((u : H) + (v : H))) =
        (a : H) + (b : H) := by
      rw [hF]
      nth_rw 1 [← hadd (T ((u : H) + (v : H)))]
      rw [hp, hq]
      rw [map_add, L.starProjection_eq_self_iff.mpr (hC v hv)]
      simp only [a, b, Submodule.coe_add, Submodule.coe_sub]
      abel
    have ha : ‖a‖ ≤ (r + ε) * ‖u‖ := norm_sub_starProjection_apply_le_of_norm_le hLA hu
    have hb : ‖b‖ ≤ (r + ε) * ‖v‖ := norm_sub_starProjection_apply_le_of_norm_le hKB hv
    have hpyth (s : M) (t : Mᗮ) : ‖(s : H) + (t : H)‖ ^ 2 = ‖s‖ ^ 2 + ‖t‖ ^ 2 := by
      change ‖(s : H) + (t : H)‖ ^ 2 = ‖(s : H)‖ ^ 2 + ‖(t : H)‖ ^ 2
      simpa only [sq] using norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (s : H) (t : H)
        (Submodule.inner_right_of_mem_orthogonal s.property t.property)
    rw [hres, ← sq_le_sq₀ (norm_nonneg _) (mul_nonneg hrε (norm_nonneg _)), mul_pow,
      hpyth a b, hpyth u v]
    calc
      _ ≤ ((r + ε) * ‖u‖) ^ 2 + ((r + ε) * ‖v‖) ^ 2 :=
        add_le_add ((sq_le_sq₀ (norm_nonneg _) (by positivity)).2 ha)
          ((sq_le_sq₀ (norm_nonneg _) (by positivity)).2 hb)
      _ = _ := by ring

end TransitiveOperators
