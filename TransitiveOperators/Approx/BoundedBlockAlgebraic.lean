module

public import TransitiveOperators.Approx.AlgebraicApprox
public import TransitiveOperators.Approx.Diagonal
public import TransitiveOperators.Approx.Blocks
public import TransitiveOperators.Approx.Similarity
public import Mathlib.RingTheory.IntegralClosure.Algebra.Basic

/-!
# Algebraic approximation with bounded block dimensions

An orthogonal sum of finite-dimensional operators of uniformly bounded dimension has
arbitrarily close algebraic approximants. Finite nets in the spaces of matrices give
approximants that share a single annihilating polynomial across all blocks.
-/

@[expose] public section

noncomputable section

namespace TransitiveOperators

open ContinuousLinearMap Polynomial
open scoped InnerProductSpace

private abbrev MatrixOp (d : ℕ) :=
  EuclideanSpace ℂ (Fin d) →L[ℂ] EuclideanSpace ℂ (Fin d)

private theorem exists_common_polynomial_of_finrank_le (d : ℕ) (M ε : ℝ) (hε : 0 < ε) :
    ∃ p : ℂ[X], p.Monic ∧ ∀ e ≤ d, ∀ A : MatrixOp e, ‖A‖ ≤ M →
      ∃ B : MatrixOp e, aeval B p = 0 ∧ ‖A - B‖ ≤ ε := by
  classical
  let K (e : Fin (d + 1)) := Metric.closedBall (0 : MatrixOp e.val) M
  have hc (e : Fin (d + 1)) : IsCompact (K e) := isCompact_closedBall _ _
  have hnet (e : Fin (d + 1)) : ∃ (s : Set (MatrixOp e.val)),
      s.Finite ∧ K e ⊆ ⋃ B ∈ s, Metric.ball B ε := by
    obtain ⟨s, _, hs, hcover⟩ := (hc e).finite_cover_balls hε
    exact ⟨s, hs, hcover⟩
  choose s hs hscover using hnet
  let p (e : Fin (d + 1)) (B : MatrixOp e.val) := minpoly ℂ B
  let q (e : Fin (d + 1)) := ∏ B ∈ (hs e).toFinset, p e B
  have hp (e : Fin (d + 1)) (B : MatrixOp e.val) : (p e B).Monic :=
    minpoly.monic (IsIntegral.of_finite ℂ B)
  have hq (e : Fin (d + 1)) : (q e).Monic := monic_prod_of_monic _ _ fun B _ ↦ hp e B
  refine ⟨∏ e, q e, monic_prod_of_monic _ _ (fun e _ ↦ hq e), ?_⟩
  intro e he A hA
  let i : Fin (d + 1) := ⟨e, Nat.lt_succ_of_le he⟩
  have hAK : A ∈ K i := by simpa [K] using hA
  obtain ⟨B, hBs, hAB⟩ := Set.mem_iUnion₂.mp (hscover i hAK)
  refine ⟨B, ?_, by simpa only [dist_eq_norm] using (Metric.mem_ball.mp hAB).le⟩
  have hBp : p i B ∣ q i :=
    Finset.dvd_prod_of_mem (f := p i) ((hs i).mem_toFinset.mpr hBs)
  have hBq : q i ∣ ∏ e, q e := Finset.dvd_prod_of_mem q (Finset.mem_univ i)
  obtain ⟨r, hr⟩ := hBp.trans hBq
  rw [hr, map_mul, show aeval B (p i B) = 0 from minpoly.aeval ℂ B, zero_mul]

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A bounded operator reducing an orthogonal sum of finite blocks of uniformly bounded
dimension can be approximated in operator norm by algebraic operators. -/
theorem exists_isIntegral_norm_sub_le_of_bounded_blocks
    (A : H →L[ℂ] H) (F : ℕ → Submodule ℂ H) [∀ k, FiniteDimensional ℂ (F k)]
    (hortho : Pairwise fun i j ↦ F i ⟂ F j) (hF : (⨆ k, F k).topologicalClosure = ⊤)
    (hA : ∀ k x, x ∈ F k → A x ∈ F k) {d : ℕ}
    (hd : ∀ k, Module.finrank ℂ (F k) ≤ d) {ε : ℝ} (hε : 0 < ε) :
    ∃ B : H →L[ℂ] H, IsIntegral ℂ B ∧ ‖A - B‖ ≤ ε := by
  classical
  let S (k : ℕ) := compressTo (F k) A
  have hS (k : ℕ) : ‖S k‖ ≤ ‖A‖ := by
    refine opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_
    exact ((F k).norm_orthogonalProjectionOnto_apply_le _).trans (A.le_opNorm (x : H))
  let e (k : ℕ) := (stdOrthonormalBasis ℂ (F k)).repr
  let T (k : ℕ) := (e k).conjStarAlgEquiv (S k)
  obtain ⟨p, hp, hApprox⟩ := exists_common_polynomial_of_finrank_le d ‖A‖ ε hε
  have hApprox' (k : ℕ) : ∃ U : MatrixOp (Module.finrank ℂ (F k)),
      aeval U p = 0 ∧ ‖T k - U‖ ≤ ε :=
    hApprox _ (hd k) _ (norm_conjStarAlgEquiv (e k) (S k) ▸ hS k)
  choose U hUp hU using hApprox'
  let A' (k : ℕ) := (e k).symm.conjStarAlgEquiv (U k)
  have hA'p (k : ℕ) : aeval (A' k) p = 0 := by
    change aeval ((e k).symm.conjStarAlgEquiv (U k)) p = 0
    rw [Polynomial.aeval_algHom_apply, hUp, map_zero]
  have hclose (k : ℕ) : ‖S k - A' k‖ ≤ ε := by
    have he : (e k).conjStarAlgEquiv (S k - A' k) = T k - U k := by simp [T, A']
    simpa only [← he, norm_conjStarAlgEquiv] using hU k
  let v (k : ℕ) := (F k).subtypeₗᵢ
  have horth : OrthogonalFamily ℂ (fun k => F k) v :=
    fun i j hij x y ↦ (hortho hij).inner_eq x.property y.property
  let hf := IsHilbertSum.mkInternal F horth hF.ge
  let f := hf.linearIsometryEquiv
  have hSb : BddAbove (Set.range fun k => ‖S k‖) :=
    ⟨‖A‖, by rintro _ ⟨k, rfl⟩; exact hS k⟩
  have hA'b : BddAbove (Set.range fun k => ‖A' k‖) := by
    refine ⟨‖A‖ + ε, ?_⟩
    rintro _ ⟨k, rfl⟩
    calc
      ‖A' k‖ = ‖S k - (S k - A' k)‖ := by rw [sub_sub_cancel]
      _ ≤ ‖S k‖ + ‖S k - A' k‖ := norm_sub_le (S k) (S k - A' k)
      _ ≤ ‖A‖ + ε := add_le_add (hS k) (hclose k)
  have hDiffb : BddAbove (Set.range fun k => ‖S k - A' k‖) :=
    ⟨ε, by rintro _ ⟨k, rfl⟩; exact hclose k⟩
  let D := lpMapCLM 2 A' hA'b
  let B := f.symm.conjStarAlgEquiv D
  have hSrepr : f.conjStarAlgEquiv A = lpMapCLM 2 S hSb := by
    ext1 x
    apply f.symm.injective
    rw [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply, LinearIsometryEquiv.symm_apply_apply]
    apply HasSum.unique (((hf.hasSum_linearIsometryEquiv_symm x).map A.toAddMonoidHom A.continuous)) _
    have h := hf.hasSum_linearIsometryEquiv_symm (lpMapCLM 2 S hSb x)
    convert h using 1
    ext1 k
    change A (x k : H) = (compressTo (F k) A (x k) : H)
    rw [compressTo_apply]
    exact ((F k).starProjection_eq_self_iff.mpr (hA k _ (x k).property)).symm
  have hDpoly : aeval D p = 0 := by
    ext x k
    have hcoord : (aeval D p x) k = (aeval (A' k) p) (x k) := by
      let g : lp (fun j => F j) 2 →L[ℂ] F k := lp.evalCLM ℂ (fun j ↦ F j) 2 k
      exact aeval_apply_intertwine (T := D) (S := A' k) g (fun _ ↦ rfl) p x
    simp only [hcoord, hA'p, zero_apply, lp.coeFn_zero, Pi.zero_apply]
  refine ⟨B, ⟨p, hp, ?_⟩, ?_⟩
  · change aeval (f.symm.conjStarAlgEquiv D) p = 0
    rw [Polynomial.aeval_algHom_apply, hDpoly, map_zero]
  · rw [← norm_conjStarAlgEquiv f (A - B), map_sub, hSrepr]
    have hB : f.conjStarAlgEquiv B = D := by
      simp [B]
    rw [hB]
    have hDiff : lpMapCLM 2 S hSb - D = lpMapCLM 2 (fun k ↦ S k - A' k) hDiffb := by
      ext x k
      rfl
    rw [hDiff]
    exact norm_lpMapCLM_le hDiffb hε.le hclose

end TransitiveOperators
