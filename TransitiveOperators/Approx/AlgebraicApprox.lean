module

public import TransitiveOperators.Approx.TriangularSpectrum
public import Mathlib.FieldTheory.Minpoly.Field
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Scalar flags of algebraic operators

An annihilating polynomial provides a finite invariant chain with scalar diagonal corners.
Using the minimal polynomial ensures the scalars lie in the spectrum.
-/

@[expose] public section

noncomputable section

namespace TransitiveOperators

open ContinuousLinearMap Polynomial
open scoped InnerProductSpace

section Intertwining

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y]

/-- Polynomial evaluation respects an intertwining relation between operators on two spaces. -/
theorem aeval_apply_intertwine {T : X →L[ℂ] X} {S : Y →L[ℂ] Y} (f : X →L[ℂ] Y)
    (h : ∀ x, f (T x) = S (f x)) (p : ℂ[X]) (x : X) :
    f (aeval T p x) = aeval S p (f x) := by
  have hp : ∀ (n : ℕ) (x : X), f ((T ^ n) x) = (S ^ n) (f x) := by
    intro n
    induction n with
    | zero => intro x; simp
    | succ n ih =>
      intro x
      simp only [pow_succ', mul_apply_eq_comp, h, ih]
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq =>
    simp only [map_add, add_apply, ihp, ihq]
  | monomial n a =>
    simp only [aeval_monomial, mul_apply_eq_comp, ContinuousLinearMap.algebraMap_apply,
      map_smul, hp]

/-- A block triangular operator with algebraic diagonal corners is algebraic. -/
theorem isIntegral_upperTriangularOp (A : X →L[ℂ] X) (C : Y →L[ℂ] X) (B : Y →L[ℂ] Y)
    (hA : IsIntegral ℂ A) (hB : IsIntegral ℂ B) :
    IsIntegral ℂ (upperTriangularOp A C B) := by
  obtain ⟨p, hp, hpA⟩ := hA
  obtain ⟨q, hq, hqB⟩ := hB
  let T := upperTriangularOp A C B
  change aeval A p = 0 at hpA
  change aeval B q = 0 at hqB
  refine ⟨p * q, hp.mul hq, ?_⟩
  apply ContinuousLinearMap.ext
  intro x
  change aeval T (p * q) x = 0
  rw [map_mul, mul_apply_eq_comp]
  have hfst (u : X) : aeval T p (u, (0 : Y)) = 0 := by
    let f := ContinuousLinearMap.inl ℂ X Y
    have hf : ∀ z, f (A z) = T (f z) := by intro z; simp [f, T]
    have h := aeval_apply_intertwine f hf p u
    simpa [f, hpA, Prod.zero_eq_mk] using h.symm
  have hsnd : (aeval T q x).2 = 0 := by
    let g := ContinuousLinearMap.snd ℂ X Y
    have hg : ∀ z, g (T z) = B (g z) := by intro z; simp [g, T]
    have h := aeval_apply_intertwine g hg q x
    simpa [g, hqB] using h
  have heq : aeval T q x = ((aeval T q x).1, 0) := Prod.ext rfl hsnd
  change aeval T p (aeval T q x) = 0
  rw [heq, hfst]

end Intertwining

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A root of the minimal polynomial of an algebraic element belongs to its spectrum. -/
theorem mem_spectrum_of_mem_roots_minpoly {A : Type*} [Ring A] [Algebra ℂ A]
    {T : A} (hi : IsIntegral ℂ T) {z : ℂ} (hz : z ∈ (minpoly ℂ T).roots) :
    z ∈ spectrum ℂ T := by
  intro hn
  have hu := (spectrum.mem_resolventSet_iff.mp hn).neg
  have hu' : IsUnit (T - algebraMap ℂ A z) := by simpa using hu
  obtain ⟨q, hq⟩ := dvd_iff_isRoot.mpr (isRoot_of_mem_roots hz)
  have hprod : (T - algebraMap ℂ A z) * aeval T q = 0 := by
    have h := minpoly.aeval ℂ T
    rwa [hq, map_mul, map_sub, aeval_X, aeval_C] at h
  have hqzero : aeval T q = 0 := hu'.mul_right_eq_zero.mp hprod
  have hqne : q ≠ 0 := by
    rintro rfl
    exact (minpoly.ne_zero hi) (by simp at hq; exact hq)
  have hd := natDegree_le_of_dvd (minpoly.dvd ℂ T hqzero) hqne
  rw [hq, natDegree_mul (X_sub_C_ne_zero z) hqne, natDegree_X_sub_C] at hd
  omega

/-- An algebraic operator has a finite invariant flag whose successive orthogonal
compressions are scalar operators with scalars in the spectrum of the original operator. -/
theorem exists_invariant_scalarFlag_of_isIntegral (T : H →L[ℂ] H) (hT : IsIntegral ℂ T) :
    ∃ (m : ℕ) (F : Fin (m + 1) → Submodule ℂ H) (a : Fin m → ℂ)
      (_ : ∀ i, (F i).HasOrthogonalProjection)
      (hG : ∀ i : Fin m, (F i.succ ⊓ (F i.castSucc)ᗮ).HasOrthogonalProjection),
      Monotone F ∧ F 0 = ⊥ ∧ F (Fin.last m) = ⊤ ∧ (∀ i (x : H), x ∈ F i → T x ∈ F i) ∧
      (∀ i : Fin m, a i ∈ spectrum ℂ T ∧
        @compressTo ℂ _ H _ _ (F i.succ ⊓ (F i.castSucc)ᗮ) (hG i) T = algebraMap ℂ _ (a i)) ∧
      ∀ (i : Fin m) (x : H), x ∈ F i.succ → T x - a i • x ∈ F i.castSucc := by
  classical
  let p : ℂ[X] := minpoly ℂ T
  let l : List ℂ := p.roots.toList
  let m := l.length
  let a (i : Fin m) := l[i.val]
  let q (i : ℕ) : ℂ[X] := ((l.map fun z => X - C z).take i).prod
  let F (i : Fin (m + 1)) : Submodule ℂ H := LinearMap.ker (aeval T (q i.val)).toLinearMap
  have hq (i : Fin m) : q i.succ.val = q i.castSucc.val * (X - C (a i)) := by
    have h := List.prod_take_succ (l.map fun z => X - C z) i.val (by simp [m])
    simpa [q, a] using h
  have hfull : q m = p := by
    have hsplit := (IsAlgClosed.splits p).natDegree_eq_card_roots
    have hp := prod_multiset_X_sub_C_of_monic_of_roots_card_eq (minpoly.monic hT) hsplit.symm
    change ((l.map fun z => X - C z).take m).prod = p
    rw [List.take_of_length_le (by simp [m])]
    change (p.roots.toList.map fun z => X - C z).prod = p
    rw [Multiset.prod_map_toList]
    exact hp
  have hF (i : Fin (m + 1)) {x : H} :
      x ∈ F i ↔ aeval T (q i.val) x = 0 := by rfl
  have hclosed (i : Fin (m + 1)) : IsClosed (F i : Set H) := by
    change IsClosed {x : H | aeval T (q i.val) x = 0}
    exact isClosed_eq (aeval T (q i.val)).continuous continuous_const
  let hproj (i) : (F i).HasOrthogonalProjection := by
    let : CompleteSpace (F i) := (hclosed i).completeSpace_coe
    infer_instance
  let hproj' (i : Fin m) : (F i.succ ⊓ (F i.castSucc)ᗮ).HasOrthogonalProjection := by
    have hc : IsClosed (F i.succ ⊓ (F i.castSucc)ᗮ : Set H) :=
      (hclosed i.succ).inter (F i.castSucc).isClosed_orthogonal
    let : CompleteSpace (F i.succ ⊓ (F i.castSucc)ᗮ : Submodule ℂ H) := hc.completeSpace_coe
    infer_instance
  have hsmall (i : Fin m) (x : H) (hx : x ∈ F i.succ) : T x - a i • x ∈ F i.castSucc := by
    rw [hF, hq, map_mul, mul_apply_eq_comp, map_sub, aeval_X, aeval_C,
      sub_apply, ContinuousLinearMap.algebraMap_apply] at hx
    exact (hF i.castSucc).mpr hx
  refine ⟨m, F, a, hproj, hproj', Fin.monotone_iff_le_succ.mpr fun i x hx => ?_,
    ?_, ?_, fun i x hx => ?_, fun i => ?_, hsmall⟩
  · rw [hF, hq, mul_comm, map_mul, mul_apply_eq_comp, (hF i.castSucc).mp hx, map_zero]
  · apply (Submodule.eq_bot_iff (F 0)).mpr
    intro x hx
    simpa [q] using (hF 0).mp hx
  · apply eq_top_iff.mpr
    intro x _
    rw [hF, Fin.val_last, hfull, minpoly.aeval]
    rfl
  · have hComm : Commute (aeval T (q i.val)) T := by
      simpa only [aeval_X] using (Commute.all (q i.val) X).map (aeval T)
    rw [hF, ← mul_apply_eq_comp, hComm.eq, mul_apply_eq_comp, (hF i).mp hx, map_zero]
  · have hroot : a i ∈ p.roots := by
      exact Multiset.mem_toList.mp (List.getElem_mem (l := l) i.isLt)
    refine ⟨mem_spectrum_of_mem_roots_minpoly hT hroot, ?_⟩
    apply ContinuousLinearMap.ext
    intro v
    let E : Submodule ℂ H := F i.succ ⊓ (F i.castSucc)ᗮ
    let : E.HasOrthogonalProjection := hproj' i
    have hv₀ : E.orthogonalProjectionOnto (T v - a i • (v : H)) = 0 := by
      rw [Submodule.orthogonalProjectionOnto_eq_zero_iff, Submodule.mem_orthogonal]
      intro y hy
      exact Submodule.inner_left_of_mem_orthogonal (hsmall i v v.property.1) hy.2
    rw [map_sub, sub_eq_zero] at hv₀
    rw [compressTo_apply, hv₀, ContinuousLinearMap.algebraMap_apply]
    simp

end TransitiveOperators
