module

public import TransitiveOperators.Matrix.Lemma2A
public import TransitiveOperators.Tower.Coord

/-!
# Lemma 2A in operator norm on finite `ℓ^p` spaces, with linear lifts

`matOp p A` is the matrix `A` acting on `ℓ^p(ι)`. Lemma 2A is topological (entrywise topology on
matrices); since all norms on a finite-dimensional space are equivalent, its neighbourhoods may be
taken to be operator-norm balls on `ℓ^p`. The manuscript also asserts that the lifts can be chosen
*linearly* in the pair `(P, Q)`, with operator-norm error proportional to `‖P‖ + ‖Q‖`: lift the
pairs `(P_k(t), 0)` and `(0, P_k(t))` for polynomials `P_k` without constant term whose actions
form a basis of the span of the powers `tⁱ`, `i ≥ 1`, then extend linearly; the error constant is
absorbed by the equivalence of norms on that finite-dimensional span (the coordinate functionals
are bounded). This is the form used by the construction of §7 (`SpecRecord.lift`).
-/

@[expose] public section

noncomputable section

open Polynomial Matrix
open scoped ENNReal Topology

namespace TransitiveOperators

section matOp

variable (p : ℝ≥0∞) [Fact (1 ≤ p)] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A square matrix acting on `ℓ^p(ι)`. -/
def matOp (A : Matrix ι ι ℂ) : FinLp p ι →L[ℂ] FinLp p ι :=
  LinearMap.toContinuousLinearMap (Matrix.toLpLin p p A)

/-- `matOp` as an isomorphism of algebras. -/
def matOpAlgEquiv : Matrix ι ι ℂ ≃ₐ[ℂ] (FinLp p ι →L[ℂ] FinLp p ι) :=
  (Matrix.toLpLinAlgEquiv p).trans (Module.End.toContinuousLinearMap (FinLp p ι))

theorem matOpAlgEquiv_apply (A : Matrix ι ι ℂ) : matOpAlgEquiv p A = matOp p A :=
  rfl

theorem matOp_apply (A : Matrix ι ι ℂ) (x : FinLp p ι) :
    matOp p A x = WithLp.toLp p (A *ᵥ x.ofLp) :=
  rfl

theorem matOp_one : matOp p (1 : Matrix ι ι ℂ) = 1 :=
  map_one (matOpAlgEquiv p)

theorem matOp_mul (A B : Matrix ι ι ℂ) :
    matOp p (A * B) = matOp p A * matOp p B :=
  map_mul (matOpAlgEquiv p) A B

theorem matOp_add (A B : Matrix ι ι ℂ) :
    matOp p (A + B) = matOp p A + matOp p B :=
  map_add (matOpAlgEquiv p) A B

theorem matOp_sub (A B : Matrix ι ι ℂ) :
    matOp p (A - B) = matOp p A - matOp p B :=
  map_sub (matOpAlgEquiv p) A B

theorem matOp_smul (c : ℂ) (A : Matrix ι ι ℂ) :
    matOp p (c • A) = c • matOp p A :=
  map_smul (matOpAlgEquiv p) c A

theorem matOp_sum {κ : Type*} (s : Finset κ) (A : κ → Matrix ι ι ℂ) :
    matOp p (∑ k ∈ s, A k) = ∑ k ∈ s, matOp p (A k) :=
  map_sum (matOpAlgEquiv p) A s

theorem aeval_matOp (A : Matrix ι ι ℂ) (f : ℂ[X]) :
    aeval (matOp p A) f = matOp p (aeval A f) :=
  aeval_algHom_apply (matOpAlgEquiv p) A f

theorem continuous_matOp : Continuous (matOp p : Matrix ι ι ℂ → FinLp p ι →L[ℂ] FinLp p ι) :=
  LinearMap.continuous_of_finiteDimensional (𝕜 := ℂ)
    { toFun := matOp p, map_add' := matOp_add p, map_smul' := matOp_smul p }

theorem matOp_bijective :
    Function.Bijective (matOp p : Matrix ι ι ℂ → FinLp p ι →L[ℂ] FinLp p ι) :=
  (matOpAlgEquiv p).bijective

/-- Reindexing a matrix conjugates its action by the coordinate permutation. -/
theorem matOp_reindex {κ : Type*} [Fintype κ] [DecidableEq κ] (e : ι ≃ κ) (A : Matrix ι ι ℂ)
    (x : FinLp p κ) :
    matOp p (Matrix.reindex e e A) x = LinearIsometryEquiv.piLpCongrLeft p ℂ ℂ e
      (matOp p A ((LinearIsometryEquiv.piLpCongrLeft p ℂ ℂ e).symm x)) := by
  ext k
  simp only [matOp_apply, Matrix.reindex_apply, Matrix.submatrix_mulVec_equiv,
    LinearIsometryEquiv.piLpCongrLeft_symm, LinearIsometryEquiv.piLpCongrLeft_apply,
    Equiv.piCongrLeft'_apply, Equiv.symm_symm, Function.comp_apply]
  rfl

theorem norm_matOp_reindex {κ : Type*} [Fintype κ] [DecidableEq κ] (e : ι ≃ κ)
    (A : Matrix ι ι ℂ) : ‖matOp p (Matrix.reindex e e A)‖ = ‖matOp p A‖ := by
  set L := LinearIsometryEquiv.piLpCongrLeft p ℂ ℂ e
  have h : matOp p (Matrix.reindex e e A) =
      (L : FinLp p ι →L[ℂ] FinLp p κ).comp
        ((matOp p A).comp (L.symm : FinLp p κ →L[ℂ] FinLp p ι)) := by
    ext1 x
    exact matOp_reindex p e A x
  rw [h, ContinuousLinearMap.opNorm_linearIsometryEquiv_comp,
    ContinuousLinearMap.opNorm_comp_linearIsometryEquiv]

end matOp

section slotTarget

/-- `placeMat f` is linear in the matrix. -/
def placeMatLin {ι κ : Type*} [Fintype κ] [DecidableEq ι] (f : κ ↪ ι) :
    Matrix κ κ ℂ →ₗ[ℂ] Matrix ι ι ℂ where
  toFun := placeMat f
  map_add' A B := by
    ext i j
    simp only [placeMat, Matrix.add_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    split_ifs <;> simp
  map_smul' c A := by
    ext i j
    simp only [placeMat, Matrix.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    split_ifs <;> simp

theorem slotTarget_eq {d L : ℕ} (h : 2 * d ≤ L) (P Q : Matrix (Fin d) (Fin d) ℂ) :
    slotTarget h P Q = placeMatLin (slotFirst h) P + placeMatLin (slotLast h) Q :=
  rfl

end slotTarget

/-- **Lemma 2A**, operator-norm form with linear lifts. -/
theorem lemma2A_op (p : ℝ≥0∞) [Fact (1 ≤ p)] {d L : ℕ} (h : 2 * d ≤ L)
    (t : Matrix (Fin d) (Fin d) ℂ) (ht : IsNilpotent t) (V₁ V₂ : Matrix (Fin L) (Fin L) ℂ)
    (hV₁ : IsNilpotent V₁) (hV₂ : IsNilpotent V₂) {θ η : ℝ} (hθ : 0 < θ) (hη : 0 < η) :
    ∃ S : Matrix (Fin 4 × Fin L) (Fin 4 × Fin L) ℂ, IsCyclicNilpotent S ∧
      ‖matOp p S - matOp p (slotBlocks h t V₁ V₂)‖ ≤ θ ∧
      (∀ f g : ℂ[X], f.coeff 0 = 0 → g.coeff 0 = 0 → ∃ k : ℂ[X], k.coeff 0 = 0 ∧
        ‖matOp p (aeval S k) - matOp p (slotTarget h (aeval t f) (aeval t g))‖ ≤
          η * (‖matOp p (aeval t f)‖ + ‖matOp p (aeval t g)‖)) ∧
      ∀ z : Fin 4 × Fin L → ℂ, (∃ j, z (slotFirst h j) ≠ 0) →
        ∀ w : Fin d → ℂ, ∃ f : ℂ[X], f.coeff 0 = 0 ∧ aeval S f *ᵥ z = placeVec (slotLast h) w := by
  -- the actions `f(t)`, `f(0) = 0`, on `ℓ^p` form a finite-dimensional space `W`
  let Λ : ℂ[X] →ₗ[ℂ] (FinLp p (Fin d) →L[ℂ] FinLp p (Fin d)) :=
    (matOpAlgEquiv p).toLinearMap ∘ₗ (aeval t).toLinearMap ∘ₗ LinearMap.mulLeft ℂ X
  have hΛ : ∀ P, Λ P = matOp p (aeval t (X * P)) := fun _ => rfl
  let W := LinearMap.range Λ
  -- a basis of `W`, realized by polynomials `X * P k`
  have : Module.Free ℂ W := Module.Free.of_divisionRing ℂ W
  let b := Module.finBasis ℂ W
  choose P hP using fun k => (b k).2
  -- the coordinates in this basis are bounded by the operator norm
  obtain ⟨C, hC0, hC⟩ : ∃ C : ℝ, 0 ≤ C ∧ ∀ w : W, ∑ k, ‖b.equivFun w k‖ ≤ C * ‖(w : _)‖ := by
    -- extend the coordinate functionals to the whole (finite-dimensional) operator space
    choose φ hφ using fun k => LinearMap.exists_extend (b.coord k)
    refine ⟨∑ k, ‖LinearMap.toContinuousLinearMap (φ k)‖, by positivity, fun w => ?_⟩
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun k _ => ?_
    have h1 : b.equivFun w k = LinearMap.toContinuousLinearMap (φ k) w := by
      rw [LinearMap.coe_toContinuousLinearMap', Module.Basis.equivFun_apply,
        ← Module.Basis.coord_apply, ← hφ k]
      rfl
    rw [h1]
    exact (LinearMap.toContinuousLinearMap (φ k)).le_opNorm _
  set δ := η / (C + 1) with hδ
  have hδ0 : 0 < δ := div_pos hη (by linarith)
  have hδC : δ * C ≤ η := by
    rw [hδ, div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
    nlinarith
  -- Lemma 2A for the pairs `(X * P k, 0)` and `(0, X * P k)`, with operator-norm neighbourhoods
  let pairs : Finset (ℂ[X] × ℂ[X]) := Finset.univ.image (fun k => (X * P k, (0 : ℂ[X]))) ∪
    Finset.univ.image (fun k => ((0 : ℂ[X]), X * P k))
  have hpairs : ∀ pq ∈ pairs, pq.1.coeff 0 = 0 ∧ pq.2.coeff 0 = 0 := by
    intro pq hpq
    simp only [pairs, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hpq
    rcases hpq with ⟨k, rfl⟩ | ⟨k, rfl⟩ <;> simp
  let N := matOp p ⁻¹' Metric.ball (matOp p (slotBlocks h t V₁ V₂)) θ
  have hN : N ∈ 𝓝 (slotBlocks h t V₁ V₂) :=
    (continuous_matOp p).continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds _ hθ)
  let G : ℂ[X] × ℂ[X] → Set (Matrix (Fin 4 × Fin L) (Fin 4 × Fin L) ℂ) := fun pq =>
    matOp p ⁻¹' Metric.ball (matOp p (slotTarget h (aeval t pq.1) (aeval t pq.2))) δ
  have hG : ∀ pq ∈ pairs, G pq ∈ 𝓝 (slotTarget h (aeval t pq.1) (aeval t pq.2)) := fun _ _ =>
    (continuous_matOp p).continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds _ hδ0)
  obtain ⟨S, hSN, hScyc, hSlift, hSreach⟩ :=
    lemma2A h t ht V₁ V₂ hV₁ hV₂ pairs hpairs N hN G hG
  refine ⟨S, hScyc, ?_, ?_, hSreach⟩
  · have hS := Metric.mem_ball.mp hSN
    rw [dist_eq_norm] at hS
    exact hS.le
  -- (b) the lifts of the basis pairs, combined linearly
  have hF : ∀ k, ∃ F : ℂ[X], F.coeff 0 = 0 ∧ aeval S F ∈ G (X * P k, 0) := fun k =>
    hSlift _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ k)))
  have hF' : ∀ k, ∃ F : ℂ[X], F.coeff 0 = 0 ∧ aeval S F ∈ G (0, X * P k) := fun k =>
    hSlift _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ k)))
  choose F hF0 hFG using hF
  choose F' hF'0 hF'G using hF'
  have hFδ : ∀ k, ‖matOp p (aeval S (F k)) - matOp p (slotTarget h (aeval t (X * P k)) 0)‖ < δ :=
    fun k => by simpa [G, dist_eq_norm] using hFG k
  have hF'δ : ∀ k,
      ‖matOp p (aeval S (F' k)) - matOp p (slotTarget h 0 (aeval t (X * P k)))‖ < δ :=
    fun k => by simpa [G, dist_eq_norm] using hF'G k
  -- the coordinates of `f(t)` in the basis
  have hcoord : ∀ f₁ : ℂ[X], aeval t (X * f₁) =
      ∑ k, b.equivFun ⟨Λ f₁, f₁, rfl⟩ k • aeval t (X * P k) := by
    intro f₁
    apply (matOp_bijective p).injective
    have h1 := congrArg Subtype.val (b.sum_equivFun ⟨Λ f₁, f₁, rfl⟩)
    simp only [Submodule.coe_sum, Submodule.coe_smul, ← hP] at h1
    rw [matOp_sum]
    simp only [matOp_smul]
    exact h1.symm
  intro f g hf hg
  obtain ⟨f₁, rfl⟩ := X_dvd_iff.mpr hf
  obtain ⟨g₁, rfl⟩ := X_dvd_iff.mpr hg
  set a := b.equivFun ⟨Λ f₁, f₁, rfl⟩ with ha
  set c := b.equivFun ⟨Λ g₁, g₁, rfl⟩ with hc
  refine ⟨∑ k, a k • F k + ∑ k, c k • F' k, ?_, ?_⟩
  · simp [hF0, hF'0]
  have hS' : matOp p (aeval S (∑ k, a k • F k + ∑ k, c k • F' k)) =
      ∑ k, a k • matOp p (aeval S (F k)) + ∑ k, c k • matOp p (aeval S (F' k)) := by
    simp only [map_add, map_sum, map_smul, matOp_add, matOp_sum, matOp_smul]
  have hT : matOp p (slotTarget h (aeval t (X * f₁)) (aeval t (X * g₁))) =
      ∑ k, a k • matOp p (slotTarget h (aeval t (X * P k)) 0) +
        ∑ k, c k • matOp p (slotTarget h 0 (aeval t (X * P k))) := by
    rw [hcoord f₁, hcoord g₁, ← ha, ← hc]
    simp only [slotTarget_eq, map_sum, map_smul, map_zero, add_zero, zero_add, matOp_add,
      matOp_sum, matOp_smul]
  have hdiff : matOp p (aeval S (∑ k, a k • F k + ∑ k, c k • F' k)) -
      matOp p (slotTarget h (aeval t (X * f₁)) (aeval t (X * g₁))) =
      ∑ k, a k • (matOp p (aeval S (F k)) - matOp p (slotTarget h (aeval t (X * P k)) 0)) +
        ∑ k, c k • (matOp p (aeval S (F' k)) - matOp p (slotTarget h 0 (aeval t (X * P k)))) := by
    rw [hS', hT]
    simp only [smul_sub, Finset.sum_sub_distrib]
    abel
  have hfC : ∑ k, ‖a k‖ ≤ C * ‖matOp p (aeval t (X * f₁))‖ := hC _
  have hgC : ∑ k, ‖c k‖ ≤ C * ‖matOp p (aeval t (X * g₁))‖ := hC _
  rw [hdiff]
  calc _ ≤ ∑ k, ‖a k‖ * δ + ∑ k, ‖c k‖ * δ := by
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
        · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
          rw [norm_smul]
          exact mul_le_mul_of_nonneg_left (hFδ k).le (norm_nonneg _)
        · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
          rw [norm_smul]
          exact mul_le_mul_of_nonneg_left (hF'δ k).le (norm_nonneg _)
    _ = δ * (∑ k, ‖a k‖ + ∑ k, ‖c k‖) := by
        rw [← Finset.sum_mul, ← Finset.sum_mul]
        ring
    _ ≤ δ * (C * ‖matOp p (aeval t (X * f₁))‖ + C * ‖matOp p (aeval t (X * g₁))‖) := by
        gcongr
    _ = δ * C * (‖matOp p (aeval t (X * f₁))‖ + ‖matOp p (aeval t (X * g₁))‖) := by ring
    _ ≤ η * (‖matOp p (aeval t (X * f₁))‖ + ‖matOp p (aeval t (X * g₁))‖) := by
        gcongr

end TransitiveOperators
