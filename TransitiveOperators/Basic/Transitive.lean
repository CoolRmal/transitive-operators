module

public import TransitiveOperators.Statement

/-!
# Basic facts about transitive operators

Section 1 of the manuscript. `cyclicSubspace T x` is the closed linear span of the orbit of `x`;
an operator is transitive exactly when every nonzero vector is cyclic. On a space of dimension at
least two a transitive operator is not a scalar, so `T - z` is injective with dense range for
every `z`; on a Banach space this forces `T - z` to have non-closed range at every spectral point.
-/

@[expose] public section

noncomputable section

open Polynomial

namespace TransitiveOperators

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

/-- The closed linear span `W_x(T)` of the orbit `{Tⁿ x}`. -/
def cyclicSubspace (T : X →L[ℂ] X) (x : X) : Submodule ℂ X :=
  (Submodule.span ℂ (Set.range fun n : ℕ => (T ^ n) x)).topologicalClosure

theorem isClosed_cyclicSubspace (T : X →L[ℂ] X) (x : X) :
    IsClosed (cyclicSubspace T x : Set X) :=
  Submodule.isClosed_topologicalClosure _

theorem mem_cyclicSubspace_self (T : X →L[ℂ] X) (x : X) : x ∈ cyclicSubspace T x :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨0, by simp⟩)

/-- The linear span of the orbit is invariant. -/
theorem span_orbit_le_comap (T : X →L[ℂ] X) (x : X) :
    Submodule.span ℂ (Set.range fun n : ℕ => (T ^ n) x) ≤
      (Submodule.span ℂ (Set.range fun n : ℕ => (T ^ n) x)).comap (T : X →ₗ[ℂ] X) := by
  rw [Submodule.span_le]
  rintro _ ⟨n, rfl⟩
  exact Submodule.subset_span ⟨n + 1, by simp [pow_succ']⟩

theorem apply_mem_cyclicSubspace (T : X →L[ℂ] X) (x : X) {y : X}
    (hy : y ∈ cyclicSubspace T x) : T y ∈ cyclicSubspace T x := by
  rw [cyclicSubspace, ← SetLike.mem_coe, Submodule.topologicalClosure_coe] at hy ⊢
  exact map_mem_closure T.continuous hy fun z hz => span_orbit_le_comap T x hz

theorem aeval_mem_cyclicSubspace (T : X →L[ℂ] X) (x : X) (p : ℂ[X]) :
    aeval T p x ∈ cyclicSubspace T x := by
  apply Submodule.le_topologicalClosure
  rw [aeval_eq_sum_range, sum_apply]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

theorem cyclicSubspace_le {T : X →L[ℂ] X} {x : X} {M : Submodule ℂ X}
    (hM : IsClosed (M : Set X)) (hinv : ∀ y ∈ M, T y ∈ M) (hx : x ∈ M) :
    cyclicSubspace T x ≤ M := by
  have h : ∀ n : ℕ, (T ^ n) x ∈ M := by
    intro n
    induction n with
    | zero => simpa using hx
    | succ n ih => simpa [pow_succ'] using hinv _ ih
  refine Submodule.topologicalClosure_minimal _ ?_ hM
  rw [Submodule.span_le]
  rintro _ ⟨n, rfl⟩
  exact h n

theorem isTransitive_iff_forall_cyclicSubspace_eq_top {T : X →L[ℂ] X} :
    IsTransitive T ↔ ∀ x : X, x ≠ 0 → cyclicSubspace T x = ⊤ := by
  constructor
  · intro hT x hx
    rcases hT _ (isClosed_cyclicSubspace T x) fun y hy => apply_mem_cyclicSubspace T x hy with
      h | h
    · have := mem_cyclicSubspace_self T x
      rw [h, Submodule.mem_bot] at this
      exact absurd this hx
    · exact h
  · intro h M hM hinv
    by_cases hbot : M = ⊥
    · exact Or.inl hbot
    · right
      obtain ⟨x, hxM, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
      rw [eq_top_iff, ← h x hx0]
      exact cyclicSubspace_le hM hinv hxM

/-- For a transitive operator the polynomial orbit of every nonzero vector is dense. -/
theorem IsTransitive.dense_aeval {T : X →L[ℂ] X} (hT : IsTransitive T) {x : X} (hx : x ≠ 0) :
    Dense (Set.range fun p : ℂ[X] => aeval T p x) := by
  have htop := isTransitive_iff_forall_cyclicSubspace_eq_top.mp hT x hx
  let f : ℂ[X] →ₗ[ℂ] X :=
    (ContinuousLinearMap.apply ℂ X x).toLinearMap ∘ₗ (aeval T).toLinearMap
  have hf : (Set.range fun p : ℂ[X] => aeval T p x) = (LinearMap.range f : Set X) := by
    rw [LinearMap.coe_range]
    rfl
  have hle : Submodule.span ℂ (Set.range fun n : ℕ => (T ^ n) x) ≤ LinearMap.range f := by
    rw [Submodule.span_le]
    rintro _ ⟨n, rfl⟩
    exact ⟨Polynomial.X ^ n, by simp [f]⟩
  rw [hf, Submodule.dense_iff_topologicalClosure_eq_top, eq_top_iff, ← htop]
  exact Submodule.topologicalClosure_mono hle

/-- Transitivity passes to conjugates. -/
theorem IsTransitive.conj {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    (e : X ≃L[ℂ] Y) {T : X →L[ℂ] X} (hT : IsTransitive T) :
    IsTransitive ((e : X →L[ℂ] Y) ∘L T ∘L (e.symm : Y →L[ℂ] X)) := by
  intro N hN hinv
  let M : Submodule ℂ X := N.comap (e : X →L[ℂ] Y).toLinearMap
  have hM : IsClosed (M : Set X) := hN.preimage e.continuous
  have hMinv : ∀ x ∈ M, T x ∈ M := by
    intro x hx
    have := hinv (e x) hx
    simpa [M] using this
  rcases hT M hM hMinv with h | h
  · left
    rw [eq_bot_iff]
    intro y hy
    have hy' : e.symm y ∈ M := by simpa [M] using hy
    rw [h, Submodule.mem_bot] at hy'
    rw [Submodule.mem_bot]
    simpa using congrArg e hy'
  · right
    rw [eq_top_iff]
    intro y _
    have hy' : e.symm y ∈ M := h ▸ Submodule.mem_top
    simpa [M] using hy'

/-- Transitivity is invariant under similarity. -/
theorem isTransitive_conj_iff {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    (e : X ≃L[ℂ] Y) (T : X →L[ℂ] X) :
    IsTransitive ((e : X →L[ℂ] Y) ∘L T ∘L (e.symm : Y →L[ℂ] X)) ↔ IsTransitive T := by
  refine ⟨fun h => ?_, fun h => h.conj e⟩
  have := h.conj e.symm
  convert this using 1
  ext x
  simp

/-- The spectrum is invariant under similarity. -/
theorem spectrum_conj {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    (e : X ≃L[ℂ] Y) (T : X →L[ℂ] X) :
    spectrum ℂ ((e : X →L[ℂ] Y) ∘L T ∘L (e.symm : Y →L[ℂ] X)) = spectrum ℂ T :=
  AlgEquiv.spectrum_eq e.conjContinuousAlgEquiv T

theorem isTransitive_sub_algebraMap_iff (T : X →L[ℂ] X) (z : ℂ) :
    IsTransitive (T - algebraMap ℂ (X →L[ℂ] X) z) ↔ IsTransitive T := by
  have key : ∀ M : Submodule ℂ X,
      (∀ x ∈ M, (T - algebraMap ℂ (X →L[ℂ] X) z) x ∈ M) ↔ (∀ x ∈ M, T x ∈ M) := by
    intro M
    refine forall₂_congr fun x hx => ?_
    have hz : (algebraMap ℂ (X →L[ℂ] X) z) x ∈ M := by
      simpa using M.smul_mem z hx
    rw [sub_apply, M.sub_mem_iff_left hz]
  simp only [IsTransitive, key]

theorem isTransitive_smul_iff (T : X →L[ℂ] X) {c : ℂ} (hc : c ≠ 0) :
    IsTransitive (c • T) ↔ IsTransitive T := by
  have key : ∀ M : Submodule ℂ X, (∀ x ∈ M, (c • T) x ∈ M) ↔ (∀ x ∈ M, T x ∈ M) := by
    intro M
    refine forall₂_congr fun x _ => ?_
    rw [smul_apply, M.smul_mem_iff hc]
  simp only [IsTransitive, key]

/-- On a space of dimension at least two a transitive operator is not a scalar. -/
theorem IsTransitive.ne_algebraMap {T : X →L[ℂ] X} (hT : IsTransitive T)
    (hX : 1 < Module.rank ℂ X) (z : ℂ) : T ≠ algebraMap ℂ (X →L[ℂ] X) z := by
  rintro rfl
  have : Nontrivial X := rank_pos_iff_nontrivial.mp (zero_lt_one.trans hX)
  obtain ⟨x, hx⟩ := exists_ne (0 : X)
  let M : Submodule ℂ X := ℂ ∙ x
  have hM : IsClosed (M : Set X) := Submodule.isClosed_of_finiteDimensional M
  have hinv : ∀ y ∈ M, algebraMap ℂ (X →L[ℂ] X) z y ∈ M := fun y hy => by
    simpa using M.smul_mem z hy
  rcases hT M hM hinv with h | h
  · exact hx (Submodule.span_singleton_eq_bot.mp h)
  · have hle : Module.rank ℂ M ≤ 1 := (rank_span_le _).trans (by simp)
    rw [h, rank_top] at hle
    exact absurd hX (not_lt.mpr hle)

theorem IsTransitive.injective_sub {T : X →L[ℂ] X} (hT : IsTransitive T)
    (hX : 1 < Module.rank ℂ X) (z : ℂ) :
    Function.Injective (T - algebraMap ℂ (X →L[ℂ] X) z) := by
  set S := T - algebraMap ℂ (X →L[ℂ] X) z with hSdef
  have hS : IsTransitive S := (isTransitive_sub_algebraMap_iff T z).mpr hT
  have hS0 : S ≠ 0 := fun h => hT.ne_algebraMap hX z (sub_eq_zero.mp h)
  rcases hS (LinearMap.ker (S : X →ₗ[ℂ] X)) S.isClosed_ker
      (fun x hx => by simp_all [LinearMap.mem_ker]) with h | h
  · exact LinearMap.ker_eq_bot.mp h
  · refine absurd (ContinuousLinearMap.ext fun x => ?_) hS0
    have hx : x ∈ LinearMap.ker (S : X →ₗ[ℂ] X) := h ▸ Submodule.mem_top
    simpa using hx

theorem IsTransitive.denseRange_sub {T : X →L[ℂ] X} (hT : IsTransitive T)
    (hX : 1 < Module.rank ℂ X) (z : ℂ) :
    DenseRange (T - algebraMap ℂ (X →L[ℂ] X) z) := by
  set S := T - algebraMap ℂ (X →L[ℂ] X) z with hSdef
  have hS : IsTransitive S := (isTransitive_sub_algebraMap_iff T z).mpr hT
  have hS0 : S ≠ 0 := fun h => hT.ne_algebraMap hX z (sub_eq_zero.mp h)
  let M := (LinearMap.range (S : X →ₗ[ℂ] X)).topologicalClosure
  have hmem : ∀ x, S x ∈ M := fun x =>
    Submodule.le_topologicalClosure _ (LinearMap.mem_range_self (S : X →ₗ[ℂ] X) x)
  rcases hS M (Submodule.isClosed_topologicalClosure _) (fun x _ => hmem x) with h | h
  · refine absurd (ContinuousLinearMap.ext fun x => ?_) hS0
    have hx := hmem x
    rw [h, Submodule.mem_bot] at hx
    simpa using hx
  · rw [DenseRange, ← ContinuousLinearMap.coe_coe, ← LinearMap.coe_range,
      Submodule.dense_iff_topologicalClosure_eq_top]
    exact h

/-- At a spectral point of a transitive operator on a Banach space the range is not closed. -/
theorem IsTransitive.not_isClosed_range_sub [CompleteSpace X] {T : X →L[ℂ] X}
    (hT : IsTransitive T) (hX : 1 < Module.rank ℂ X) {z : ℂ} (hz : z ∈ spectrum ℂ T) :
    ¬ IsClosed ((T - algebraMap ℂ (X →L[ℂ] X) z).range : Set X) := by
  intro hcl
  have hd := hT.denseRange_sub hX z
  have hsurj : Function.Surjective (T - algebraMap ℂ (X →L[ℂ] X) z) := by
    rw [← Set.range_eq_univ, ← hd.closure_range]
    rw [LinearMap.coe_range] at hcl
    exact hcl.closure_eq.symm
  have hunit : IsUnit (T - algebraMap ℂ (X →L[ℂ] X) z) :=
    ContinuousLinearMap.isUnit_iff_bijective.mpr ⟨hT.injective_sub hX z, hsurj⟩
  rw [spectrum.mem_iff] at hz
  exact hz (by simpa [neg_sub] using hunit.neg)

theorem one_lt_rank_of_not_finiteDimensional (hX : ¬ FiniteDimensional ℂ X) :
    1 < Module.rank ℂ X := by
  have h : ¬ Module.rank ℂ X < Cardinal.aleph0 := fun h => hX (Module.rank_lt_aleph0_iff.mp h)
  exact Cardinal.one_lt_aleph0.trans_le (not_lt.mp h)

end TransitiveOperators
