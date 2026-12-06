module

public import TransitiveOperators.Polynomial.GradedNormal
public import TransitiveOperators.Hypercyclic.Step

/-!
# The graded copying step (§12, Lemma `graded`)

Section 12 of the manuscript ("Keeping a cyclic grading", Lemma `graded`). Gradings
(`IsGraded`) and their elementary properties are in `GradedDef.lean`, the normal form of Lemma
`graded` in `GradedNormal.lean`. The gradings need not be unitary (the remark "Compatible
finite-order gradings" of the proof of Theorem `prime`): only the parts added by the steps are
isometric. This file proves:

* `exists_initStage`: the weighted shift `e_k ↦ c e_{k+1}` on `Fin (2q)`, graded by
  `G = diag (ω ^ k)` with cyclic vector `e_0`, starts the recursion;
* `exists_gradedCopy` (Lemma `graded` in the coordinates of a `coordStep`): in the Krylov basis of
  `t` (`IsGraded.exists_krylov`), `t` is the standard shift `N`; the normal form
  `S = Σ sgn · A + τ R` of `GradedNormal.lean` is conjugated by `diag (B, 1, B)`. At `ε = τ = 0`,
  `S`, `(S + Y) / 2` and `(S - Y) / 2` are `diag (t, 0, t)`, `diag (t, 0, 0)` and
  `diag (0, 0, t)`; these are continuous in `ε` at `τ = 0`, and in `τ`, so for small `ε ≠ 0` and
  then small `τ ≠ 0` the increment and the lifts of the pairs of a basis of the actions of `t`
  (`exists_lift_basis`) are small. Since `Y` commutes with the cyclic nilpotent `S`, it is a
  polynomial in `S`, hence so are these lifts, and `OrdStep.lift_of_basis` makes them linear;
* `exists_gradedStep`: one step of §7 for `K = {0}` keeping a grading. Its proof is that of
  `exists_powStepOut` without the power stage, with `exists_gradedCopy` as the coupling: no path
  lemma is needed for `K = {0}`, since `V = 0` meets `res_V`, `eig` and `poly` directly.
-/

@[expose] public section

noncomputable section

open Polynomial Matrix
open scoped ENNReal

namespace TransitiveOperators

/-- Polynomials without constant term vanish at `0`. -/
theorem aeval_zero_of_coeff_zero' {A : Type*} [Semiring A] [Algebra ℂ A] {f : ℂ[X]}
    (hf : f.coeff 0 = 0) : aeval (0 : A) f = 0 := by
  rw [← coeff_zero_eq_aeval_zero', hf, map_zero]

/-- A composition of polynomials without constant term has no constant term. -/
theorem coeff_zero_comp {f r : ℂ[X]} (hf : f.coeff 0 = 0) (hr : r.coeff 0 = 0) :
    (f.comp r).coeff 0 = 0 := by
  rw [coeff_zero_eq_eval_zero, eval_comp, ← coeff_zero_eq_eval_zero r, hr,
    ← coeff_zero_eq_eval_zero, hf]

/-- A continuous curve that starts in an open set meets it at some nonzero time. -/
theorem exists_ne_zero_mem_of_continuous {Y : Type*} [TopologicalSpace Y] {g : ℂ → Y}
    (hg : Continuous g) {U : Set Y} (hU : IsOpen U) (h0 : g 0 ∈ U) :
    ∃ z : ℂ, z ≠ 0 ∧ g z ∈ U := by
  have h : ∀ᶠ z in nhdsWithin (0 : ℂ) {0}ᶜ, g z ∈ U :=
    Filter.Eventually.filter_mono nhdsWithin_le_nhds
      (hg.continuousAt.preimage_mem_nhds (hU.mem_nhds h0))
  obtain ⟨z, hz, hz0⟩ := (h.and self_mem_nhdsWithin).exists
  exact ⟨z, hz0, hz⟩

/-- **The initial stage.** The weighted shift `e_k ↦ c e_{k+1}` on `Fin (2q)`, `c = (2q)⁻²`
(small enough for the norm bound `4` of level `0`), graded by `G = diag (ω ^ k)` with cyclic
vector `e_0`; `G` is an isometry of `ℓ^p`. -/
theorem exists_initStage (p : ℝ≥0∞) [Fact (1 ≤ p)] {q : ℕ} (hq : 0 < q) :
    ∃ (st : Stage p 0) (G : Matrix (Fin st.d) (Fin st.d) ℂ) (e : Fin st.d → ℂ),
      1 < st.d ∧ IsGraded q st.T G e ∧ ∀ x, ‖matOp p G x‖ = ‖x‖ := by
  have hq2 : ((2 * q : ℕ) : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.2 (by omega))
  obtain ⟨c, hcdef⟩ : ∃ c : ℂ, c = (((2 * q : ℕ) : ℂ) ^ 2)⁻¹ := ⟨_, rfl⟩
  have hc0 : c ≠ 0 := hcdef ▸ inv_ne_zero hq2
  have hcn : ‖c‖ * ((2 * q : ℕ) : ℝ) ^ 2 = 1 := by
    rw [hcdef, norm_inv, norm_pow, Complex.norm_natCast,
      inv_mul_cancel₀ (pow_ne_zero 2 (Nat.cast_ne_zero.2 (by omega)))]
  have hS : ShiftLike (shiftBy 1 (fun _ => c) : Matrix (Fin (2 * q)) (Fin (2 * q)) ℂ) :=
    ⟨strictLower_shiftBy one_pos _, fun i j hij => by
      rw [shiftBy_apply, ite_eq_left hij]
      exact hc0⟩
  have hnorm :
      ‖matOp p (shiftBy 1 (fun _ => c) : Matrix (Fin (2 * q)) (Fin (2 * q)) ℂ)‖ ≤
        5 - (1 / 2) ^ 0 := by
    refine (norm_matOp_le_sum p _).trans ?_
    have h1 : ∀ i j : Fin (2 * q),
        ‖(shiftBy 1 (fun _ => c) : Matrix (Fin (2 * q)) (Fin (2 * q)) ℂ) i j‖ ≤ ‖c‖ := by
      intro i j
      rw [shiftBy_apply]
      split_ifs
      · exact le_rfl
      · rw [norm_zero]
        exact norm_nonneg _
    calc ∑ i : Fin (2 * q), ∑ j : Fin (2 * q),
          ‖(shiftBy 1 (fun _ => c) : Matrix (Fin (2 * q)) (Fin (2 * q)) ℂ) i j‖
        ≤ ∑ _i : Fin (2 * q), ∑ _j : Fin (2 * q), ‖c‖ :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => h1 i j
      _ = ‖c‖ * ((2 * q : ℕ) : ℝ) ^ 2 := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
      _ ≤ 5 - (1 / 2) ^ 0 := by
          rw [hcn]
          norm_num
  refine ⟨{ d := 2 * q
            T := shiftBy 1 (fun _ => c)
            isNilpotent_T := hS.1.isNilpotent
            norm_T_le := hnorm
            rmin := 1
            rmin_pos := one_pos
            rmin_le_one := le_rfl
            etaFac := 1
            etaFac_pos := one_pos
            etaFac_le_one := le_rfl
            Mmax := 0
            Mmax_nonneg := le_rfl
            ρreq := 1
            ρreq_pos := one_pos
            ηreq := 1
            ηreq_pos := one_pos
            Dreq := 0
            Areq := 0 }, rootDiag q (2 * q), e0 (2 * q), ?_, ?_, norm_matOp_rootDiag_apply p hq⟩
  · show 1 < 2 * q
    omega
  · exact isGraded_of_shiftLike hq hS (by rw [rootDiag_mul_shiftBy, pow_one]) (dvd_mul_left q 2)

/-- **Lemma `graded`** (graded enlargement) in the coordinates of an ordinary step. From a
graded nilpotent `t` of order `q`, a nilpotent `S` arbitrarily close to `diag (t, 0, t)` with a
grading `G' = diag (G, W, G)` of the same order (`W` diagonal unimodular on the roots), linear lifts
of pairs of polynomial actions, and reachability of the last copy from the first. -/
theorem exists_gradedCopy (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤) {q d : ℕ} (hq : 0 < q)
    (hd : 0 < d) {t G : Matrix (Fin d) (Fin d) ℂ} {e : Fin d → ℂ} (ht : IsNilpotent t)
    (hg : IsGraded q t G e) {θ η : ℝ} (hθ : 0 < θ) (hη : 0 < η) :
    ∃ (d' : ℕ) (ch : Fin d × Fin 2 ↪ Fin d') (S G' : Matrix (Fin d') (Fin d') ℂ)
      (e' : Fin d' → ℂ) (W : FinLp p (Roots ch) →L[ℂ] FinLp p (Roots ch)),
      (∃ i, i ∉ Set.range ch) ∧ IsNilpotent S ∧ IsGraded q S G' e' ∧ (∀ y, ‖W y‖ = ‖y‖) ∧
      matOp p G' = (coordStep p hp ch).diag (matOp p G) W (matOp p G) ∧
      ‖matOp p S - (coordStep p hp ch).diag (matOp p t) 0 (matOp p t)‖ ≤ θ ∧
      (∀ f g : ℂ[X], f.coeff 0 = 0 → g.coeff 0 = 0 → ∃ k : ℂ[X], k.coeff 0 = 0 ∧
        ‖aeval (matOp p S) k -
            (coordStep p hp ch).diag (aeval (matOp p t) f) 0 (aeval (matOp p t) g)‖ ≤
          η * (‖aeval (matOp p t) f‖ + ‖aeval (matOp p t) g‖)) ∧
      ∀ z : FinLp p (Fin d'), (coordStep p hp ch).fst z ≠ 0 → ∀ w : FinLp p (Fin d),
        ∃ f : ℂ[X], f.coeff 0 = 0 ∧ aeval (matOp p S) f z = (coordStep p hp ch).tri 0 0 w := by
  have hdq : q ∣ d := by simpa using hg.dvd
  obtain ⟨B, B', hBB', hB'B, htB, hGB, -⟩ := hg.exists_krylov ht
  have hBB'op : matOp p B * matOp p B' = 1 := by rw [← matOp_mul, hBB', matOp_one]
  have hB'Bop : matOp p B' * matOp p B = 1 := by rw [← matOp_mul, hB'B, matOp_one]
  have hBB'x : ∀ x, matOp p B (matOp p B' x) = x := fun x => by
    rw [← mul_apply_eq_comp, hBB'op, one_apply_eq_self]
  /- 1. The change of coordinates `diag (B, 1, B)` from the normal form. -/
  obtain ⟨P, hP⟩ : ∃ P : Matrix (Fin (nfDim q d)) (Fin (nfDim q d)) ℂ,
      matOp p P = (coordStep p hp (nfCh q d hq)).diag (matOp p B) 1 (matOp p B) :=
    (matOp_bijective p).2 _
  obtain ⟨P', hP'⟩ : ∃ P' : Matrix (Fin (nfDim q d)) (Fin (nfDim q d)) ℂ,
      matOp p P' = (coordStep p hp (nfCh q d hq)).diag (matOp p B') 1 (matOp p B') :=
    (matOp_bijective p).2 _
  have hPP' : P * P' = 1 := (matOp_bijective p).1 (by
    rw [matOp_mul, hP, hP', OrdStep.diag_mul, hBB'op, mul_one, OrdStep.diag_one, matOp_one])
  have hP'P : P' * P = 1 := (matOp_bijective p).1 (by
    rw [matOp_mul, hP', hP, OrdStep.diag_mul, hB'Bop, mul_one, OrdStep.diag_one, matOp_one])
  have hconj : ∀ (M : Matrix (Fin (nfDim q d)) (Fin (nfDim q d)) ℂ)
      (A C : Matrix (Fin d) (Fin d) ℂ)
      (V : FinLp p (Roots (nfCh q d hq)) →L[ℂ] FinLp p (Roots (nfCh q d hq))),
      matOp p M = (coordStep p hp (nfCh q d hq)).diag (matOp p A) V (matOp p C) →
      matOp p (P * M * P') =
        (coordStep p hp (nfCh q d hq)).diag (matOp p (B * A * B')) V (matOp p (B * C * B')) := by
    intro M A C V hM
    rw [matOp_mul p (P * M) P', matOp_mul p P M, hP, hP', hM, OrdStep.diag_mul, OrdStep.diag_mul,
      one_mul, mul_one, matOp_mul p (B * A) B', matOp_mul p B A, matOp_mul p (B * C) B',
      matOp_mul p B C]
  /- 2. The limits of `S`, `(S + Y) / 2` and `(S - Y) / 2` at `ε = τ = 0`. -/
  have hlim1 : matOp p (P * nfS q d 0 0 * P') =
      (coordStep p hp (nfCh q d hq)).diag (matOp p t) 0 (matOp p t) := by
    rw [hconj _ _ _ _ (matOp_nfS_zero p hp hq hd), ← htB]
  have hlim2 : matOp p (P * ((1 / 2 : ℂ) • (nfS q d 0 0 + nfY q d 0)) * P') =
      (coordStep p hp (nfCh q d hq)).diag (matOp p t) 0 0 := by
    rw [hconj _ _ _ _ (matOp_nf_add_zero p hp hq hd), ← htB, Matrix.mul_zero, Matrix.zero_mul,
      matOp_zero]
  have hlim3 : matOp p (P * ((1 / 2 : ℂ) • (nfS q d 0 0 - nfY q d 0)) * P') =
      (coordStep p hp (nfCh q d hq)).diag 0 0 (matOp p t) := by
    rw [hconj _ _ _ _ (matOp_nf_sub_zero p hp hq hd), ← htB, Matrix.mul_zero, Matrix.zero_mul,
      matOp_zero]
  /- 3. A basis of the actions of `t`, and the open set of triples `(S, S₊, S₋)` with a small
  increment and small errors of the basis lifts. -/
  obtain ⟨Clin, n, fs, hClin, hfs0, hfsne, hbasis⟩ := exists_lift_basis (matOp p t)
  have hClin0 : 0 < Clin := zero_lt_one.trans_le hClin
  have hδ : ∀ i, 0 < η / Clin * ‖aeval (matOp p t) (fs i)‖ := fun i =>
    mul_pos (div_pos hη hClin0) (norm_pos_iff.2 (hfsne i))
  obtain ⟨U, hUdef⟩ : ∃ U : Set ((FinLp p (Fin (nfDim q d)) →L[ℂ] FinLp p (Fin (nfDim q d))) ×
      (FinLp p (Fin (nfDim q d)) →L[ℂ] FinLp p (Fin (nfDim q d))) ×
      (FinLp p (Fin (nfDim q d)) →L[ℂ] FinLp p (Fin (nfDim q d)))),
      U = {x | ‖x.1 - (coordStep p hp (nfCh q d hq)).diag (matOp p t) 0 (matOp p t)‖ < θ} ∩
        ⋂ i, ({x | ‖aeval x.2.1 (fs i) -
            (coordStep p hp (nfCh q d hq)).diag (aeval (matOp p t) (fs i)) 0 0‖ <
              η / Clin * ‖aeval (matOp p t) (fs i)‖} ∩
          {x | ‖aeval x.2.2 (fs i) -
            (coordStep p hp (nfCh q d hq)).diag 0 0 (aeval (matOp p t) (fs i))‖ <
              η / Clin * ‖aeval (matOp p t) (fs i)‖}) := ⟨_, rfl⟩
  have hUo : IsOpen U := by
    rw [hUdef]
    refine (isOpen_lt (continuous_norm.comp (continuous_fst.sub continuous_const))
      continuous_const).inter (isOpen_iInter_of_finite fun i => ?_)
    exact (isOpen_lt (continuous_norm.comp (((Polynomial.continuous_aeval (fs i)).comp
      (continuous_fst.comp continuous_snd)).sub continuous_const)) continuous_const).inter
      (isOpen_lt (continuous_norm.comp (((Polynomial.continuous_aeval (fs i)).comp
        (continuous_snd.comp continuous_snd)).sub continuous_const)) continuous_const)
  have hL : (matOp p (P * nfS q d 0 0 * P'),
      matOp p (P * ((1 / 2 : ℂ) • (nfS q d 0 0 + nfY q d 0)) * P'),
      matOp p (P * ((1 / 2 : ℂ) • (nfS q d 0 0 - nfY q d 0)) * P')) ∈ U := by
    rw [hUdef]
    simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
    refine ⟨?_, fun i => ⟨?_, ?_⟩⟩
    · rw [hlim1, sub_self, norm_zero]
      exact hθ
    · rw [hlim2, OrdStep.aeval_diag, aeval_zero_of_coeff_zero' (hfs0 i),
        aeval_zero_of_coeff_zero' (hfs0 i), sub_self, norm_zero]
      exact hδ i
    · rw [hlim3, OrdStep.aeval_diag, aeval_zero_of_coeff_zero' (hfs0 i),
        aeval_zero_of_coeff_zero' (hfs0 i), sub_self, norm_zero]
      exact hδ i
  /- 4. Choose `ε ≠ 0` at `τ = 0`, then `τ ≠ 0`, keeping the triple in `U`. -/
  have hconjc : ∀ {Mf : ℂ → Matrix (Fin (nfDim q d)) (Fin (nfDim q d)) ℂ}, Continuous Mf →
      Continuous fun z => matOp p (P * Mf z * P') := fun hMf =>
    (continuous_matOp p).comp ((continuous_const.matrix_mul hMf).matrix_mul continuous_const)
  have htrip : ∀ {Sf Yf : ℂ → Matrix (Fin (nfDim q d)) (Fin (nfDim q d)) ℂ}, Continuous Sf →
      Continuous Yf → Continuous fun z => (matOp p (P * Sf z * P'),
        matOp p (P * ((1 / 2 : ℂ) • (Sf z + Yf z)) * P'),
        matOp p (P * ((1 / 2 : ℂ) • (Sf z - Yf z)) * P')) := by
    intro Sf Yf hSf hYf
    have hpl : Continuous fun z => (1 / 2 : ℂ) • (Sf z + Yf z) := by fun_prop
    have hmi : Continuous fun z => (1 / 2 : ℂ) • (Sf z - Yf z) := by fun_prop
    exact (hconjc hSf).prodMk ((hconjc hpl).prodMk (hconjc hmi))
  have hc1 : Continuous fun ε : ℂ => (matOp p (P * nfS q d ε 0 * P'),
      matOp p (P * ((1 / 2 : ℂ) • (nfS q d ε 0 + nfY q d ε)) * P'),
      matOp p (P * ((1 / 2 : ℂ) • (nfS q d ε 0 - nfY q d ε)) * P')) := by
    refine htrip ?_ (continuous_shiftBy fun j => continuous_nfA j)
    simp only [nfS, zero_smul, add_zero]
    exact continuous_shiftBy fun j => continuous_nfσ j
  obtain ⟨ε, hε, hεU⟩ := exists_ne_zero_mem_of_continuous hc1 hUo hL
  have hc2 : Continuous fun τ : ℂ => (matOp p (P * nfS q d ε τ * P'),
      matOp p (P * ((1 / 2 : ℂ) • (nfS q d ε τ + nfY q d ε)) * P'),
      matOp p (P * ((1 / 2 : ℂ) • (nfS q d ε τ - nfY q d ε)) * P')) := by
    refine htrip ?_ continuous_const
    unfold nfS
    fun_prop
  obtain ⟨τ, hτ, hτU⟩ := exists_ne_zero_mem_of_continuous hc2 hUo hεU
  rw [hUdef] at hτU
  simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq] at hτU
  obtain ⟨hinc, hτl⟩ := hτU
  /- 5. `Y` is a polynomial in `S`, so the lifts `fs i ((S ± Y) / 2)` are polynomials in `S`. -/
  have hSl : ShiftLike (nfS q d ε τ) := shiftLike_nfS hq hε hτ
  obtain ⟨y, hy0, hy⟩ := exists_eq_aeval_coeff_zero hSl.exists_aeval_mulVec_e0
    (commute_nfS_nfY hε τ) hSl.1.isNilpotent
    (show IsNilpotent (nfY q d ε) from (strictLower_shiftBy (Nat.succ_pos q) _).isNilpotent)
  have hSr : ∀ r : ℂ[X], aeval (matOp p (P * nfS q d ε τ * P')) r =
      matOp p (P * aeval (nfS q d ε τ) r * P') := fun r => by
    rw [aeval_matOp, aeval_conj hP'P hPP']
  have hrp : aeval (nfS q d ε τ) (C (1 / 2 : ℂ) * (X + y)) =
      (1 / 2 : ℂ) • (nfS q d ε τ + nfY q d ε) := by
    rw [map_mul, aeval_C, map_add, aeval_X, ← hy, Algebra.algebraMap_eq_smul_one, smul_mul_assoc,
      one_mul]
  have hrm : aeval (nfS q d ε τ) (C (1 / 2 : ℂ) * (X - y)) =
      (1 / 2 : ℂ) • (nfS q d ε τ - nfY q d ε) := by
    rw [map_mul, aeval_C, map_sub, aeval_X, ← hy, Algebra.algebraMap_eq_smul_one, smul_mul_assoc,
      one_mul]
  have hr0p : (C (1 / 2 : ℂ) * (X + y)).coeff 0 = 0 := by
    rw [mul_coeff_zero, coeff_C_zero, coeff_add, coeff_X_zero, hy0, add_zero, mul_zero]
  have hr0m : (C (1 / 2 : ℂ) * (X - y)).coeff 0 = 0 := by
    rw [mul_coeff_zero, coeff_C_zero, coeff_sub, coeff_X_zero, hy0, sub_zero, mul_zero]
  have hkp : ∀ i, ‖aeval (matOp p (P * nfS q d ε τ * P')) ((fs i).comp (C (1 / 2 : ℂ) * (X + y))) -
      (coordStep p hp (nfCh q d hq)).diag (aeval (matOp p t) (fs i)) 0 0‖ ≤
        η / Clin * ‖aeval (matOp p t) (fs i)‖ := fun i => by
    rw [aeval_comp, hSr, hrp]
    exact (hτl i).1.le
  have hkm : ∀ i, ‖aeval (matOp p (P * nfS q d ε τ * P')) ((fs i).comp (C (1 / 2 : ℂ) * (X - y))) -
      (coordStep p hp (nfCh q d hq)).diag 0 0 (aeval (matOp p t) (fs i))‖ ≤
        η / Clin * ‖aeval (matOp p t) (fs i)‖ := fun i => by
    rw [aeval_comp, hSr, hrm]
    exact (hτl i).2.le
  /- 6. The step: `S`, `G'`, `e'` conjugated from the normal form, `W = diag (ωʲ)`. -/
  refine ⟨nfDim q d, nfCh q d hq, P * nfS q d ε τ * P', P * rootDiag q (nfDim q d) * P',
    P *ᵥ e0 (nfDim q d), matOp p (diagonal fun r : Roots (nfCh q d hq) => rootQ q ^ (r.1 : ℕ)),
    nf_exists_root hq hd, isNilpotent_conj hP'P hPP' hSl.1.isNilpotent,
    (isGraded_nfS hq hdq hε hτ).conj hPP' hP'P,
    norm_matOp_diagonal_apply p fun _ => norm_rootQ_pow hq _, ?_, hinc.le, ?_, ?_⟩
  · -- the grading on the children
    rw [hconj _ _ _ _ (matOp_rootDiag_nf p hp hq hdq), hGB, rootDiag]
  · -- linear lifts
    intro f g hf hg
    obtain ⟨k, hk0, hk⟩ := (coordStep p hp (nfCh q d hq)).lift_of_basis hbasis
      (fun i => coeff_zero_comp (hfs0 i) hr0p) (fun i => coeff_zero_comp (hfs0 i) hr0m)
      (div_pos hη hClin0).le hkp hkm f g hf hg
    refine ⟨k, hk0, hk.trans_eq ?_⟩
    rw [← mul_div_assoc, mul_div_cancel_left₀ η hClin0.ne']
  · -- reachability of the second copy from the first
    intro z hz w
    have hz' : (coordStep p hp (nfCh q d hq)).fst (matOp p P' z) ≠ 0 := by
      rw [hP', OrdStep.diag_apply, OrdStep.fst_tri]
      intro h0
      apply hz
      rw [← hBB'x ((coordStep p hp (nfCh q d hq)).fst z), h0, map_zero]
    obtain ⟨f, hf0, hf⟩ := nf_reach p hp hq hSl (matOp p P' z) hz' (matOp p B' w)
    refine ⟨f, hf0, ?_⟩
    have h1 : aeval (matOp p (P * nfS q d ε τ * P')) f =
        matOp p P * aeval (matOp p (nfS q d ε τ)) f * matOp p P' := by
      rw [hSr, aeval_matOp, matOp_mul, matOp_mul]
    rw [h1, mul_apply_eq_comp, mul_apply_eq_comp, hf, hP, OrdStep.diag_tri, map_zero, map_zero,
      hBB'x]

/-- **One graded step of §7 for `K = {0}`.** The step has middle action `0`, and the next stage
carries a grading of the same order extending the old one by an isometry on the roots. -/
theorem exists_gradedStep (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤) {q m : ℕ} (hq : 0 < q)
    (st : Stage p m) (hd : 0 < st.d) {G : Matrix (Fin st.d) (Fin st.d) ℂ} {e : Fin st.d → ℂ}
    (hg : IsGraded q st.T G e) :
    ∃ (o : StepOut p hp {0} st) (G' : Matrix (Fin o.nx.d) (Fin o.nx.d) ℂ) (e' : Fin o.nx.d → ℂ)
      (W : FinLp p (Roots o.ch) →L[ℂ] FinLp p (Roots o.ch)),
      IsGraded q o.nx.T G' e' ∧ o.V = 0 ∧ (∀ y, ‖W y‖ = ‖y‖) ∧
      matOp p G' = (coordStep p hp o.ch).diag (matOp p G) W (matOp p G) := by
  have hhalf : (0 : ℝ) < (1 / 2) ^ m := by positivity
  have hhalf1 : ((1 : ℝ) / 2) ^ m ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hpow1 : ((1 : ℝ) / 2) ^ (m + 1) = (1 / 2) ^ m / 2 := by rw [pow_succ]; ring
  have hpow2 : ((1 : ℝ) / 2) ^ (m + 2) = (1 / 2) ^ m / 4 := by rw [pow_add]; norm_num; ring
  have h0 : (0 : ℂ) ∈ ({0} : Set ℂ) := Set.mem_singleton 0
  have hK1 : ({0} : Set ℂ) ⊆ Metric.closedBall (-1) 1 := by
    rw [Set.singleton_subset_iff, Metric.mem_closedBall, dist_eq_norm, sub_neg_eq_add, zero_add,
      norm_one]
  /- 1. The resolvent bound, the radius, the requests of the next stage and the modified
  representatives. -/
  obtain ⟨B, r, ρreq', ηreq', Dreq', Areq', hres_t, hB2, hr, -, hrB, hρreq', hρreq_le,
    hηreq', hηreq_le, hDreq_le, hAreq_le, hmod⟩ :=
    exists_stepNumbers p isCompact_singleton h0 hK1 st one_pos
  /- 2. The graded coupling (Lemma `graded`). -/
  obtain ⟨θ, hθdef⟩ : ∃ x : ℝ, x = (1 / 2) ^ (m + 2) * min st.rmin r := ⟨_, rfl⟩
  obtain ⟨ηl, hηldef⟩ : ∃ x : ℝ, x = (1 / 2) ^ (m + 2) * st.etaFac := ⟨_, rfl⟩
  have hθ : 0 < θ := hθdef ▸ mul_pos (by positivity) (lt_min st.rmin_pos hr)
  have hηl : 0 < ηl := hηldef ▸ mul_pos (by positivity) st.etaFac_pos
  have hθle : θ ≤ (1 / 2) ^ m / 4 := by
    rw [hθdef, ← hpow2]
    exact mul_le_of_le_one_right (by positivity) ((min_le_left _ _).trans st.rmin_le_one)
  obtain ⟨d', ch, S, G', e', W, ⟨i₀, hi₀⟩, hSnil, hSg, hW, hG', hSinc, hSlift, hSreach⟩ :=
    exists_gradedCopy p hp hq hd st.isNilpotent_T hg hθ hηl
  have hSold : ‖(coordStep p hp ch).diag (matOp p st.T) 0 (matOp p st.T)‖ ≤
      5 - (1 / 2) ^ m := by
    refine ((coordStep p hp ch).norm_diag_le _ _ _).trans
      (max_le st.norm_T_le (max_le ?_ st.norm_T_le))
    rw [norm_zero]
    linarith
  have hSle : ‖matOp p S‖ ≤ 5 - (1 / 2) ^ (m + 1) := by
    have h1 := norm_sub_norm_le (matOp p S)
      ((coordStep p hp ch).diag (matOp p st.T) 0 (matOp p st.T))
    rw [hpow1]
    linarith
  /- 3. The witness bound of the new target family. -/
  obtain ⟨Mbd, hMbd, hintro⟩ := (coordStep p hp ch).exists_intro_bound (matOp p S) hSreach
    (ε := (1 / 2) ^ m / 4) (by positivity)
  let nx : Stage p (m + 1) :=
    { d := d'
      T := S
      isNilpotent_T := hSnil
      norm_T_le := hSle
      rmin := min st.rmin r
      rmin_pos := lt_min st.rmin_pos hr
      rmin_le_one := (min_le_left _ _).trans st.rmin_le_one
      etaFac := min st.etaFac ((1 / 2) ^ m / (6 * Mbd + 1))
      etaFac_pos := lt_min st.etaFac_pos (div_pos hhalf (by linarith))
      etaFac_le_one := (min_le_left _ _).trans st.etaFac_le_one
      Mmax := max st.Mmax Mbd
      Mmax_nonneg := le_max_of_le_left st.Mmax_nonneg
      ρreq := ρreq'
      ρreq_pos := hρreq'
      ηreq := ηreq'
      ηreq_pos := hηreq'
      Dreq := Dreq'
      Areq := Areq' }
  refine ⟨{
    nx := nx
    ch := ch
    V := 0
    θ := θ
    ηl := ηl
    r := r
    B := B
    Mbd := Mbd
    roots := ⟨i₀, hi₀⟩
    norm_V_le := by rw [norm_zero]; norm_num
    inc := hSinc
    θ_le := hθdef.le
    r_pos := hr
    rmin_eq := rfl
    res_t := hres_t
    two_mul_le_B := hB2
    r_mul_B_lt := hrB
    res_V := fun _ _ _ hw => res_zero p hw
    eig := eig_zero p ⟨i₀, hi₀⟩ m
    ηl_nonneg := hηl.le
    ηl_le := hηldef.le
    etaFac_le := min_le_left _ _
    etaFac_le_Mbd := min_le_right _ _
    lift := hSlift
    Mbd_nonneg := hMbd
    intro := hintro
    Mmax_le := le_max_left _ _
    Mbd_le_Mmax := le_max_right _ _
    ρreq_le := hρreq_le
    ηreq_le := hηreq_le
    Dreq_le := hDreq_le
    Areq_le := hAreq_le
    poly := fun f hf0 _ _ => poly_zero p hρreq'.le hηreq'.le f hf0
    mod := hmod }, G', e', W, hSg, rfl, hW, hG'⟩

end TransitiveOperators
