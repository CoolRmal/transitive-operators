module

public import TransitiveOperators.SeqSpace.StepMiddle
public import TransitiveOperators.Hypercyclic.Step

/-!
# Auxiliary facts for the power stage of a sequence step

Generic tools for the leaves of `SeqSpace/HypLemmas.lean`:

* coordinates of extension by zero: restricting an extension gives the vector back
  (`zeroExt_zeroExt`), extension by zero of a block tuple (`zeroExt_toLp_append`), and the
  extension and restriction of `Hypercyclic/Enlarge.lean` along `finSumFinEquiv` are `zeroExt`
  (`extLp_finSumFinEquiv`, `resLp_finSumFinEquiv`);
* `zeroExtL`: `zeroExt` as a continuous linear map, and `f(ι t π) = ι f(t) π` for `f(0) = 0`
  (`aeval_zeroExtL_conj`), `ι` the inclusion and `π` the restriction;
* `sumConj`: the reindexing `ℓ^p(Fin a ⊕ Fin N) ≅ ℓ^p(Fin (a + N))` on operators, an isometric
  algebra isomorphism commuting with `exp`;
* `exists_coordBasis`: polynomials `f_i`, `f_i(0) = 0`, whose actions `f_i(t)` span
  `I(t) = {f(t) : f(0) = 0}`, with *continuous linear* coordinates `c_i` on the operator space
  (so that `z ↦ c_i(Q(z))` is Lipschitz for a Lipschitz field `Q`);
* conjugation by a continuous linear automorphism commutes with `aeval` and `exp`
  (`cle_aeval_apply`, `cle_exp_apply`).
-/

@[expose] public section

noncomputable section

open Polynomial Matrix
open scoped ENNReal NNReal

namespace TransitiveOperators

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-! ### Extension by zero -/

omit [Fact (1 ≤ p)] in
/-- Restricting an extension by zero gives the vector back. -/
theorem zeroExt_zeroExt {a b : ℕ} (h : a ≤ b) (x : FinLp p (Fin a)) :
    zeroExt p (b := a) (zeroExt p (b := b) x) = x := by
  ext i
  rw [SeqCoord.zeroExt_apply_dite, dite_eq_left (i.2.trans_le h), SeqCoord.zeroExt_apply_dite,
    dite_eq_left i.2]

omit [Fact (1 ≤ p)] in
/-- Extension by zero of a block tuple `(x, c)` extends the last block `c` by zero. -/
theorem zeroExt_toLp_append {m k₁ k₂ : ℕ} (x : Fin m → ℂ) (c : FinLp p (Fin k₁)) :
    zeroExt p (b := m + k₂) (WithLp.toLp p (Fin.append x (WithLp.ofLp c))) =
      WithLp.toLp p (Fin.append x (WithLp.ofLp (zeroExt p (b := k₂) c))) := by
  ext j
  rw [SeqCoord.zeroExt_apply_dite]
  refine Fin.addCases (fun i => ?_) (fun l => ?_) j
  · have hi : ((Fin.castAdd k₂ i : Fin (m + k₂)) : ℕ) < m + k₁ := by
      simp only [Fin.val_castAdd]
      omega
    rw [dite_eq_left hi, PiLp.toLp_apply, PiLp.toLp_apply, Fin.append_left,
      show (⟨(Fin.castAdd k₂ i : ℕ), hi⟩ : Fin (m + k₁)) = Fin.castAdd k₁ i from Fin.ext rfl,
      Fin.append_left]
  · rw [PiLp.toLp_apply, Fin.append_right, SeqCoord.zeroExt_apply_dite]
    by_cases hl : (l : ℕ) < k₁
    · have hl' : ((Fin.natAdd m l : Fin (m + k₂)) : ℕ) < m + k₁ := by
        simp only [Fin.val_natAdd]
        omega
      rw [dite_eq_left hl', dite_eq_left hl, PiLp.toLp_apply,
        show (⟨(Fin.natAdd m l : ℕ), hl'⟩ : Fin (m + k₁)) = Fin.natAdd m ⟨l, hl⟩ from Fin.ext rfl,
        Fin.append_right]
    · have hl' : ¬ ((Fin.natAdd m l : Fin (m + k₂)) : ℕ) < m + k₁ := by
        simp only [Fin.val_natAdd]
        omega
      rw [dite_eq_right hl', dite_eq_right hl]

/-- Extension by zero along `finSumFinEquiv` is `zeroExt`. -/
theorem extLp_finSumFinEquiv {a N : ℕ} (x : FinLp p (Fin a)) :
    extLp p (finSumFinEquiv : Fin a ⊕ Fin N ≃ Fin (a + N)) x = zeroExt p x := by
  ext j
  obtain ⟨s, rfl⟩ := (finSumFinEquiv : Fin a ⊕ Fin N ≃ Fin (a + N)).surjective j
  rw [SeqCoord.zeroExt_apply_dite]
  rcases s with i | l
  · rw [extLp_apply_inl, finSumFinEquiv_apply_left, dite_eq_left (by simp)]
    rfl
  · rw [extLp_apply_inr, finSumFinEquiv_apply_right, dite_eq_right (by simp)]

/-- Restriction along `finSumFinEquiv` is `zeroExt`. -/
theorem resLp_finSumFinEquiv {a N : ℕ} (z : FinLp p (Fin (a + N))) :
    resLp p (finSumFinEquiv : Fin a ⊕ Fin N ≃ Fin (a + N)) z = zeroExt p z := by
  ext i
  rw [resLp_apply, SeqCoord.zeroExt_apply_dite, dite_eq_left (by omega),
    finSumFinEquiv_apply_left]
  rfl

/-- `zeroExt p` as a continuous linear map. -/
def zeroExtL (p : ℝ≥0∞) [Fact (1 ≤ p)] (a b : ℕ) : FinLp p (Fin a) →L[ℂ] FinLp p (Fin b) :=
  LinearMap.toContinuousLinearMap (zeroExt p)

theorem zeroExtL_apply (a b : ℕ) (x : FinLp p (Fin a)) : zeroExtL p a b x = zeroExt p x :=
  rfl

/-- **Polynomials of `t ⊕ 0`.** For `f(0) = 0`, `f(ι t π) = ι f(t) π`, where `ι` is the
inclusion and `π` the restriction (`π ι = 1`). -/
theorem aeval_zeroExtL_conj {a b : ℕ} (hab : a ≤ b) (t : FinLp p (Fin a) →L[ℂ] FinLp p (Fin a))
    {f : ℂ[X]} (hf : f.coeff 0 = 0) (z : FinLp p (Fin b)) :
    aeval ((zeroExtL p a b).comp (t.comp (zeroExtL p b a))) f z =
      zeroExt p (aeval t f (zeroExt p z)) := by
  obtain ⟨g, rfl⟩ := X_dvd_iff.2 hf
  set s := (zeroExtL p a b).comp (t.comp (zeroExtL p b a)) with hs
  have hπ : ∀ w, zeroExtL p b a (s w) = t (zeroExtL p b a w) := fun w => by
    rw [hs, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, zeroExtL_apply,
      zeroExtL_apply, zeroExt_zeroExt hab]
  have hint := comp_aeval_eq_aeval_comp (zeroExtL p b a) hπ g z
  rw [zeroExtL_apply, zeroExtL_apply] at hint
  rw [map_mul, aeval_X, mul_apply_eq_comp, map_mul, aeval_X, mul_apply_eq_comp, ← hint, hs,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, zeroExtL_apply,
    zeroExtL_apply]

/-! ### Reindexing `Fin a ⊕ Fin N` as `Fin (a + N)` -/

/-- Conjugation of operators by the coordinate equivalence
`finSumFinEquiv : Fin a ⊕ Fin N ≃ Fin (a + N)`. -/
def sumConj (p : ℝ≥0∞) [Fact (1 ≤ p)] (a N : ℕ) :
    (FinLp p (Fin a ⊕ Fin N) →L[ℂ] FinLp p (Fin a ⊕ Fin N)) ≃ₐ[ℂ]
      (FinLp p (Fin (a + N)) →L[ℂ] FinLp p (Fin (a + N))) :=
  (matOpAlgEquiv p).symm.trans ((reindexAlgEquiv ℂ ℂ finSumFinEquiv).trans (matOpAlgEquiv p))

theorem sumConj_matOp {a N : ℕ} (A : Matrix (Fin a ⊕ Fin N) (Fin a ⊕ Fin N) ℂ) :
    sumConj p a N (matOp p A) = matOp p (reindex finSumFinEquiv finSumFinEquiv A) := by
  rw [sumConj, AlgEquiv.trans_apply, AlgEquiv.trans_apply, ← matOpAlgEquiv_apply,
    AlgEquiv.symm_apply_apply, coe_reindexAlgEquiv, matOpAlgEquiv_apply]

theorem norm_sumConj {a N : ℕ} (x : FinLp p (Fin a ⊕ Fin N) →L[ℂ] FinLp p (Fin a ⊕ Fin N)) :
    ‖sumConj p a N x‖ = ‖x‖ := by
  obtain ⟨A, rfl⟩ := (matOpAlgEquiv p).surjective x
  rw [matOpAlgEquiv_apply, sumConj_matOp, norm_matOp_reindex]

theorem sumConj_exp {a N : ℕ} (x : FinLp p (Fin a ⊕ Fin N) →L[ℂ] FinLp p (Fin a ⊕ Fin N)) :
    sumConj p a N (NormedSpace.exp x) = NormedSpace.exp (sumConj p a N x) := by
  have : CompleteSpace (FinLp p (Fin a ⊕ Fin N) →L[ℂ] FinLp p (Fin a ⊕ Fin N)) :=
    FiniteDimensional.completeSpace ℂ _
  exact algHom_exp (sumConj p a N).toAlgHom x

/-- `t ⊕ 0`, reindexed to `Fin (a + N)`, is `ι t π`. -/
theorem sumConj_matOp_fromBlocks_zero {a N : ℕ} (A : Matrix (Fin a) (Fin a) ℂ) :
    sumConj p a N (matOp p (fromBlocks A 0 0 (0 : Matrix (Fin N) (Fin N) ℂ))) =
      (zeroExtL p a (a + N)).comp ((matOp p A).comp (zeroExtL p (a + N) a)) := by
  rw [sumConj_matOp, matOp_reindex_fromBlocks_zero]
  ext1 z
  rw [extOp_apply, extLp_finSumFinEquiv, resLp_finSumFinEquiv]
  rfl

/-- A block-diagonal matrix `M ⊕ Z`, reindexed to `Fin (a + N)`, acts on the extensions by zero
through `M`. -/
theorem sumConj_matOp_fromBlocks_zeroExt {a N : ℕ} (M : Matrix (Fin a) (Fin a) ℂ)
    (Z : Matrix (Fin N) (Fin N) ℂ) (x : FinLp p (Fin a)) :
    sumConj p a N (matOp p (fromBlocks M 0 0 Z)) (zeroExt p x) = zeroExt p (matOp p M x) := by
  rw [sumConj_matOp, ← extLp_finSumFinEquiv, matOp_reindex_fromBlocks_extLp,
    extLp_finSumFinEquiv]

/-! ### Coordinates of `I(t)` -/

/-- **A basis of the actions `f(t)`, `f(0) = 0`, with continuous linear coordinates.** The
actions form a finite-dimensional subspace `W` of the operators; take a basis `f_i(t)` of `W` and
extend the coordinate functionals of the basis to the whole operator space. -/
theorem exists_coordBasis {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] (t : E →L[ℂ] E) :
    ∃ (m : ℕ) (fs : Fin m → ℂ[X]) (c : Fin m → ((E →L[ℂ] E) →L[ℂ] ℂ)),
      (∀ i, (fs i).coeff 0 = 0) ∧
      ∀ f : ℂ[X], f.coeff 0 = 0 → aeval t f = ∑ i, c i (aeval t f) • aeval t (fs i) := by
  let Λ : ℂ[X] →ₗ[ℂ] (E →L[ℂ] E) := (aeval t).toLinearMap ∘ₗ LinearMap.mulLeft ℂ X
  let W := LinearMap.range Λ
  have : Module.Free ℂ W := Module.Free.of_divisionRing ℂ W
  let b := Module.finBasis ℂ W
  choose P hP using fun k => (b k).2
  choose φ hφ using fun k => LinearMap.exists_extend (b.coord k)
  refine ⟨Module.finrank ℂ W, fun k => X * P k, fun k => LinearMap.toContinuousLinearMap (φ k),
    fun k => by simp, fun f hf => ?_⟩
  obtain ⟨f₁, rfl⟩ := X_dvd_iff.mpr hf
  let w₁ : W := ⟨aeval t (X * f₁), LinearMap.mem_range.2 ⟨f₁, rfl⟩⟩
  have h1 := congrArg Subtype.val (b.sum_repr w₁)
  simp only [Submodule.coe_sum, Submodule.coe_smul] at h1
  have hc : ∀ k, φ k (aeval t (X * f₁)) = b.repr w₁ k := fun k => by
    have h := LinearMap.congr_fun (hφ k) w₁
    rwa [LinearMap.comp_apply, Submodule.subtype_apply, Module.Basis.coord_apply] at h
  have hb : ∀ k, ((b k : W) : E →L[ℂ] E) = aeval t (X * P k) := fun k => (hP k).symm
  calc aeval t (X * f₁) = (w₁ : E →L[ℂ] E) := rfl
    _ = ∑ k, b.repr w₁ k • ((b k : W) : E →L[ℂ] E) := h1.symm
    _ = _ := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [LinearMap.coe_toContinuousLinearMap', hc, hb]

/-! ### Conjugation by a continuous linear automorphism -/

section conj

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Conjugation commutes with polynomials: `e (f(t) z) = f(e t e⁻¹) (e z)`. -/
theorem cle_aeval_apply (e : E ≃L[ℂ] E) (t : E →L[ℂ] E) (f : ℂ[X]) (z : E) :
    e (aeval t f z) = aeval (e.conjContinuousAlgEquiv t) f (e z) := by
  have h : aeval (e.conjContinuousAlgEquiv t) f = e.conjContinuousAlgEquiv (aeval t f) :=
    Polynomial.aeval_algHom_apply (e.conjContinuousAlgEquiv : (E →L[ℂ] E) →ₐ[ℂ] (E →L[ℂ] E))
      t f
  rw [h, ContinuousLinearEquiv.conjContinuousAlgEquiv_apply_apply,
    ContinuousLinearEquiv.symm_apply_apply]

/-- Conjugation commutes with the exponential (finite dimension):
`e (exp(t) z) = exp(e t e⁻¹) (e z)`. -/
theorem cle_exp_apply [FiniteDimensional ℂ E] (e : E ≃L[ℂ] E) (t : E →L[ℂ] E) (z : E) :
    e (NormedSpace.exp t z) = NormedSpace.exp (e.conjContinuousAlgEquiv t) (e z) := by
  have : CompleteSpace (E →L[ℂ] E) := FiniteDimensional.completeSpace ℂ _
  have h : e.conjContinuousAlgEquiv (NormedSpace.exp t) =
      NormedSpace.exp (e.conjContinuousAlgEquiv t) :=
    algHom_exp (e.conjContinuousAlgEquiv : (E →L[ℂ] E) →ₐ[ℂ] (E →L[ℂ] E)) t
  rw [← h, ContinuousLinearEquiv.conjContinuousAlgEquiv_apply_apply,
    ContinuousLinearEquiv.symm_apply_apply]

/-- The conjugate `e t e⁻¹` is bounded by `C` if `‖e (t z)‖ ≤ C ‖e z‖`. -/
theorem norm_conjContinuousAlgEquiv_le (e : E ≃L[ℂ] E) {t : E →L[ℂ] E} {C : ℝ} (hC : 0 ≤ C)
    (ht : ∀ z, ‖e (t z)‖ ≤ C * ‖e z‖) : ‖e.conjContinuousAlgEquiv t‖ ≤ C := by
  refine ContinuousLinearMap.opNorm_le_bound _ hC fun z => ?_
  rw [ContinuousLinearEquiv.conjContinuousAlgEquiv_apply_apply]
  have h := ht (e.symm z)
  rwa [ContinuousLinearEquiv.apply_symm_apply] at h

end conj

end TransitiveOperators
