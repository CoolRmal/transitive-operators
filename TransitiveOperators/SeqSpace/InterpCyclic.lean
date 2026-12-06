module

public import Mathlib

/-!
# The cyclic algebra of a cyclic operator

Let `S` be an operator on a finite-dimensional complex normed space `E` with a cyclic vector
`e`, i.e. `span {S^j e} = E`. Every `x : E` is `f(S) e` for some polynomial `f`, and an operator
commuting with `S` that kills `e` is `0` (`eq_zero_of_commute`). Hence `M x = f(S)` is well
defined; `exists_isCycMul` provides it as a continuous linear map `M : E →L[ℂ] (E →L[ℂ] E)`
(`IsCycMul S e M`). The bilinear map `(x, y) ↦ M x y` makes `E` a commutative algebra with unit
`e`, a model of `ℂ[s]/(s^n)` when `S` is nilpotent:
`M x y = M y x`, `M (M x y) z = M x (M y z)`, `M e = 1`, `M (S^j y) = S^j * M y`.
If `S` is nilpotent, `M x` is invertible for `x ∉ ran S` (`IsCycMul.isUnit`), and `M x = f(S)`
with `f(0) = 0` for `x ∈ ran S` (`IsCycMul.exists_poly`).

The file also provides the linear algebra that splits a vector into its low- and high-degree
parts (`exists_split`) and divides by `S^(2m)` (`exists_div`).
-/

@[expose] public section

noncomputable section

open Polynomial

namespace TransitiveOperators.Interp

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- `ran S^j` as a submodule. -/
abbrev rg (S : E →L[ℂ] E) (j : ℕ) : Submodule ℂ E :=
  LinearMap.range ((S ^ j : E →L[ℂ] E) : E →ₗ[ℂ] E)

theorem mem_rg {S : E →L[ℂ] E} {j : ℕ} {y : E} : y ∈ rg S j ↔ ∃ x, (S ^ j) x = y :=
  LinearMap.mem_range

theorem pow_apply_mem_rg (S : E →L[ℂ] E) (j : ℕ) (x : E) : (S ^ j) x ∈ rg S j :=
  mem_rg.2 ⟨x, rfl⟩

theorem rg_anti (S : E →L[ℂ] E) {i j : ℕ} (h : i ≤ j) : rg S j ≤ rg S i := by
  intro y hy
  obtain ⟨x, rfl⟩ := mem_rg.1 hy
  refine mem_rg.2 ⟨(S ^ (j - i)) x, ?_⟩
  rw [← mul_apply_eq_comp, ← pow_add, Nat.add_sub_cancel' h]

theorem commute_aeval (S : E →L[ℂ] E) (f : ℂ[X]) : Commute (aeval S f) S := by
  simpa using (Commute.all f X).map (aeval S)

/-- An operator commuting with `S` and killing a cyclic vector is zero. -/
theorem eq_zero_of_commute {S : E →L[ℂ] E} {e : E}
    (hcyc : Submodule.span ℂ (Set.range fun j : ℕ => (S ^ j) e) = ⊤) {T : E →L[ℂ] E}
    (hT : Commute T S) (he : T e = 0) : T = 0 := by
  have hle : Submodule.span ℂ (Set.range fun j : ℕ => (S ^ j) e) ≤
      LinearMap.ker (T : E →ₗ[ℂ] E) := by
    rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    change T ((S ^ j) e) = 0
    rw [← mul_apply_eq_comp, (hT.pow_right j).eq, mul_apply_eq_comp, he, map_zero]
  ext x
  have hx : x ∈ LinearMap.ker (T : E →ₗ[ℂ] E) := hle (hcyc ▸ Submodule.mem_top)
  simpa using hx

/-- `M` is the multiplication of the cyclic algebra of `S` with unit `e`. -/
structure IsCycMul (S : E →L[ℂ] E) (e : E) (M : E →L[ℂ] (E →L[ℂ] E)) : Prop where
  span_eq : Submodule.span ℂ (Set.range fun j : ℕ => (S ^ j) e) = ⊤
  poly : ∀ x, ∃ f : ℂ[X], M x = aeval S f
  apply_unit : ∀ x, M x e = x

theorem exists_isCycMul [FiniteDimensional ℂ E] {S : E →L[ℂ] E} {e : E}
    (hcyc : Submodule.span ℂ (Set.range fun j : ℕ => (S ^ j) e) = ⊤) :
    ∃ M : E →L[ℂ] (E →L[ℂ] E), IsCycMul S e M := by
  let ev : ℂ[X] →ₗ[ℂ] E :=
    { toFun := fun f => aeval S f e
      map_add' := fun f g => by simp
      map_smul' := fun c f => by simp }
  have hsurj : LinearMap.range ev = ⊤ := by
    rw [eq_top_iff, ← hcyc, Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    exact LinearMap.mem_range.2 ⟨X ^ j, by simp [ev]⟩
  obtain ⟨g, hg⟩ := ev.exists_rightInverse_of_surjective hsurj
  refine ⟨LinearMap.toContinuousLinearMap ((aeval S).toLinearMap ∘ₗ g), hcyc,
    fun x => ⟨g x, by simp⟩, fun x => ?_⟩
  have h := LinearMap.congr_fun hg x
  simpa [ev] using h

namespace IsCycMul

variable {S : E →L[ℂ] E} {e : E} {M : E →L[ℂ] (E →L[ℂ] E)} (hM : IsCycMul S e M)
include hM

theorem commute (x : E) : Commute (M x) S := by
  obtain ⟨f, hf⟩ := hM.poly x
  rw [hf]
  exact commute_aeval S f

theorem eq_of_commute {T : E →L[ℂ] E} (hT : Commute T S) : M (T e) = T := by
  refine sub_eq_zero.1 (eq_zero_of_commute hM.span_eq ((hM.commute _).sub_left hT) ?_)
  rw [sub_apply, hM.apply_unit, sub_self]

theorem map_apply (x y : E) : M (M x y) = M x * M y := by
  have h := hM.eq_of_commute ((hM.commute x).mul_left (hM.commute y))
  rwa [mul_apply_eq_comp, hM.apply_unit] at h

theorem map_mul_comm (x y : E) : M x * M y = M y * M x := by
  obtain ⟨f, hf⟩ := hM.poly x
  obtain ⟨g, hg⟩ := hM.poly y
  rw [hf, hg, ← map_mul, ← map_mul, mul_comm]

theorem apply_comm (x y : E) : M x y = M y x := by
  calc M x y = M x (M y e) := by rw [hM.apply_unit]
    _ = (M y * M x) e := by rw [← hM.map_mul_comm, mul_apply_eq_comp]
    _ = M y x := by rw [mul_apply_eq_comp, hM.apply_unit]

theorem apply_assoc (x y z : E) : M (M x y) z = M x (M y z) := by
  rw [hM.map_apply, mul_apply_eq_comp]

theorem map_unit : M e = 1 := by
  have h := hM.eq_of_commute (Commute.one_left S)
  rwa [one_apply_eq_self] at h

theorem map_pow_apply (j : ℕ) (y : E) : M ((S ^ j) y) = S ^ j * M y := by
  have h := hM.eq_of_commute (((Commute.refl S).pow_left j).mul_left (hM.commute y))
  rwa [mul_apply_eq_comp, hM.apply_unit] at h

theorem apply_pow (x y : E) (j : ℕ) : M x ((S ^ j) y) = (S ^ j) (M x y) := by
  rw [← mul_apply_eq_comp, ((hM.commute x).pow_right j).eq, mul_apply_eq_comp]

theorem apply_mem_rg (x : E) {y : E} {j : ℕ} (hy : y ∈ rg S j) : M x y ∈ rg S j := by
  obtain ⟨y', rfl⟩ := mem_rg.1 hy
  rw [hM.apply_pow]
  exact pow_apply_mem_rg S j _

theorem apply_sub_add (v u : E) : M (v - u) (v + u) = M v v - M u u := by
  rw [map_sub, sub_apply, map_add, map_add, hM.apply_comm v u]
  abel

/-- If `S` is nilpotent, `M x` is invertible for `x ∉ ran S`. -/
theorem isUnit (hS : IsNilpotent S) {x : E} (hx : x ∉ rg S 1) : IsUnit (M x) := by
  obtain ⟨f, hf⟩ := hM.poly x
  have hdec : aeval S f = algebraMap ℂ (E →L[ℂ] E) (f.coeff 0) + S * aeval S f.divX := by
    conv_lhs => rw [← X_mul_divX_add f]
    rw [map_add, map_mul, aeval_X, aeval_C, add_comm]
  have hc : f.coeff 0 ≠ 0 := by
    intro h0
    apply hx
    refine mem_rg.2 ⟨aeval S f.divX e, ?_⟩
    have h := hM.apply_unit x
    rw [hf, hdec, h0, map_zero, zero_add, mul_apply_eq_comp] at h
    rwa [pow_one]
  rw [hf, hdec]
  exact ((commute_aeval S f.divX).symm.isNilpotent_mul_right hS).isUnit_add_left_of_commute
    ((isUnit_iff_ne_zero.2 hc).map _) (Algebra.commute_algebraMap_right _ _)

/-- For `x ∈ ran S`, `M x = f(S)` with `f(0) = 0`. -/
theorem exists_poly {x : E} (hx : x ∈ rg S 1) : ∃ f : ℂ[X], f.coeff 0 = 0 ∧ M x = aeval S f := by
  obtain ⟨y, rfl⟩ := mem_rg.1 hx
  obtain ⟨g, hg⟩ := hM.poly y
  refine ⟨X * g, coeff_X_mul_zero g, ?_⟩
  rw [hM.map_pow_apply, hg, pow_one, map_mul, aeval_X]

/-- The algebraic identity behind the interpolation step: if `M a i = e` (`i = a⁻¹`), then
`(i² y) (S^m a)² = S^{2m} y`. -/
theorem key (m : ℕ) {a i : E} (hai : M a i = e) (y : E) :
    M (M i (M i y)) (M ((S ^ m) a) ((S ^ m) a)) = (S ^ m) ((S ^ m) y) := by
  have h1 : M ((S ^ m) a) ((S ^ m) a) = (S ^ m) ((S ^ m) (M a a)) := by
    rw [hM.map_pow_apply, mul_apply_eq_comp, hM.apply_pow]
  have h2 : M (M i (M i y)) (M a a) = y := by
    rw [hM.apply_comm (M i (M i y)) (M a a), hM.apply_assoc a a, ← hM.apply_assoc a i (M i y),
      hai, hM.map_unit, one_apply_eq_self, ← hM.apply_assoc a i y, hai, hM.map_unit,
      one_apply_eq_self]
  rw [h1, hM.apply_pow, hM.apply_pow, h2]

end IsCycMul

/-- A right inverse of `A` on its range. -/
theorem exists_rightInv_on_range [FiniteDimensional ℂ E] (A : E →L[ℂ] E) :
    ∃ T : E →L[ℂ] E, ∀ y ∈ LinearMap.range (A : E →ₗ[ℂ] E), A (T y) = y := by
  set U := LinearMap.range (A : E →ₗ[ℂ] E)
  obtain ⟨C, hC⟩ := U.exists_isCompl
  obtain ⟨g, hg⟩ := (A : E →ₗ[ℂ] E).rangeRestrict.exists_rightInverse_of_surjective
    (LinearMap.range_rangeRestrict _)
  refine ⟨LinearMap.toContinuousLinearMap (g ∘ₗ U.projectionOnto C hC), fun y hy => ?_⟩
  have h := congrArg Subtype.val (LinearMap.congr_fun hg ⟨y, hy⟩)
  simp only [LinearMap.coe_toContinuousLinearMap', LinearMap.comp_apply,
    Submodule.projectionOnto_apply_of_mem_left hC hy]
  simpa using h

/-- The splitting `z = w z + S^m (h z)` with `w z = 0 ↔ z ∈ ran S^m`. -/
theorem exists_split [FiniteDimensional ℂ E] (S : E →L[ℂ] E) (m : ℕ) :
    ∃ w h : E →L[ℂ] E, (∀ z, (S ^ m) (h z) = z - w z) ∧ ∀ z, w z = 0 ↔ z ∈ rg S m := by
  obtain ⟨C, hC⟩ := (rg S m).exists_isCompl
  obtain ⟨T, hT⟩ := exists_rightInv_on_range (S ^ m)
  refine ⟨LinearMap.toContinuousLinearMap (LinearMap.id - (rg S m).projection C hC),
    T.comp (LinearMap.toContinuousLinearMap ((rg S m).projection C hC)), fun z => ?_,
    fun z => ?_⟩
  · simp only [LinearMap.coe_toContinuousLinearMap', ContinuousLinearMap.comp_apply,
      LinearMap.sub_apply, LinearMap.id_apply, sub_sub_cancel]
    exact hT _ (Submodule.projection_apply_mem hC z)
  · simp only [LinearMap.coe_toContinuousLinearMap', LinearMap.sub_apply, LinearMap.id_apply,
      sub_eq_zero]
    constructor
    · intro h
      rw [h]
      exact Submodule.projection_apply_mem hC z
    · intro h
      exact (Submodule.projection_apply_of_mem_left hC h).symm

/-- Division by `S^(2m)` on `ran S^(2m+1)`, with quotient in `ran S`. -/
theorem exists_div [FiniteDimensional ℂ E] (S : E →L[ℂ] E) (m : ℕ) :
    ∃ D : E →L[ℂ] E, ∀ y ∈ rg S (2 * m + 1), (S ^ (2 * m)) (D y) = y ∧ D y ∈ rg S 1 := by
  obtain ⟨T, hT⟩ := exists_rightInv_on_range (S ^ (2 * m + 1))
  refine ⟨S.comp T, fun y hy => ⟨?_, ?_⟩⟩
  · rw [ContinuousLinearMap.comp_apply, ← mul_apply_eq_comp, ← pow_succ]
    exact hT y hy
  · rw [ContinuousLinearMap.comp_apply]
    exact mem_rg.2 ⟨T y, by rw [pow_one]⟩

end TransitiveOperators.Interp
