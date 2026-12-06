module

public import TransitiveOperators.Approx.Rota
public import TransitiveOperators.Universal.ChainWeights
public import TransitiveOperators.Universal.HilbertGrading
public import TransitiveOperators.Universal.KrylovFamily

/-!
# Jordan models from orthogonal chains

For a small-norm operator, the part that moves a vector forward along its chain
can be amplified by diagonal similarity. The lower triangular part stays small.
-/

@[expose] public section

noncomputable section

namespace TransitiveOperators

open HilbertBasisGrading

private abbrev JordanIndex (n : ℕ) := (Fin (n + 1) × ℕ) ⊕ ℕ

private def forwardStep (n : ℕ) : JordanIndex n → Option (JordanIndex n)
  | .inl (j, m) =>
    if h : j.val < n then some (.inl ((⟨j.val, h⟩ : Fin n).succ, m)) else none
  | .inr _ => none

private theorem forwardStep_castSucc {n : ℕ} (j : Fin n) (m : ℕ) :
    forwardStep n (.inl (j.castSucc, m)) = some (.inl (j.succ, m)) := by
  simp [forwardStep, Fin.val_castSucc, j.isLt]

private theorem forwardStep_last (n m : ℕ) :
    forwardStep n (.inl (Fin.last n, m)) = none := by simp [forwardStep]

private theorem forwardStep_injective {n : ℕ} (k l z : JordanIndex n)
    (hk : forwardStep n k = some z) (hl : forwardStep n l = some z) : k = l := by
  rcases k with ⟨i, p⟩ | p <;> rcases l with ⟨j, q⟩ | q <;> simp [forwardStep] at hk hl
  obtain ⟨hi, hk⟩ := hk
  obtain ⟨hj, hl⟩ := hl
  have h := hk.trans hl.symm
  simp only [Sum.inl.injEq, Prod.mk.injEq] at h
  obtain ⟨h₁, rfl⟩ := h
  congr 2
  apply Fin.ext
  exact Nat.succ.inj (congrArg Fin.val h₁)

private def jordanGrade (n : ℕ) : JordanIndex n → Fin (n + 1) :=
  Sum.elim Prod.fst fun _ => Fin.last n

private theorem grade_lt_of_forwardStep {n : ℕ} (k z : JordanIndex n)
    (h : forwardStep n k = some z) : jordanGrade n k < jordanGrade n z := by
  rcases k with ⟨i, m⟩ | m <;> simp [forwardStep] at h
  obtain ⟨hi, h⟩ := h
  subst z
  exact Nat.lt_succ_self i.val

/-- Reverses the coordinates in each Jordan chain. -/
def jordanReverse (n : ℕ) : Equiv.Perm ((Fin (n + 1) × ℕ) ⊕ ℕ) :=
  (Fin.revPerm.prodCongr (Equiv.refl ℕ)).sumCongr (Equiv.refl ℕ)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private theorem basisMap_forwardStep_eq {n : ℕ} (b : HilbertBasis (JordanIndex n) ℂ H) :
    basisMap b (shiftVec b (forwardStep n)) = jordanModelOf (b.reindex (jordanReverse n)) := by
  apply ext_hilbertBasis_end b
  intro k
  have hb (x : JordanIndex n) :
      b.reindex (jordanReverse n) ((jordanReverse n) x) = b x := by simp
  rw [basisMap_shiftVec_apply forwardStep_injective, ← hb k, jordanModelOf_apply]
  rcases k with ⟨i, m⟩ | m
  · refine Fin.lastCases ?_ (fun j => ?_) i
    · simp [jordanReverse, jordanPred, forwardStep_last]
    · rw [forwardStep_castSucc]
      have hr : j.castSucc.rev.val = j.succ.rev.val + 1 := by
        have h₁ := Fin.rev_add_cast j.castSucc
        have h₂ := Fin.rev_add_cast j.succ
        simp only [Fin.val_castSucc, Fin.val_succ] at h₁ h₂
        omega
      have h₀ : j.castSucc.rev.val ≠ 0 := by omega
      have hfin : (⟨j.castSucc.rev.val - 1, by omega⟩ : Fin (n + 1)) = j.succ.rev := by
        ext
        change j.castSucc.rev.val - 1 = j.succ.rev.val
        omega
      have hpred : jordanPred (n + 1) (jordanReverse n (.inl (j.castSucc, m))) =
          some (jordanReverse n (.inl (j.succ, m))) := by
        change (if h : j.castSucc.rev.val = 0 then none
            else some (Sum.inl ((⟨j.castSucc.rev.val - 1, by omega⟩ : Fin (n + 1)), m)) :
            Option (JordanIndex n)) = some (Sum.inl (j.succ.rev, m))
        rw [dite_eq_right h₀, hfin]
      rw [hpred]
      exact (hb (.inl (j.succ, m))).symm
  · simp [jordanReverse, jordanPred, forwardStep]

omit [CompleteSpace H] in
private theorem projection_eq_zero_of_mem_span {n : ℕ}
    (b : HilbertBasis (JordanIndex n) ℂ H) (m : ℕ) {j i : Fin (n + 1)} (h : j < i) {x : H}
    (hx : x ∈ Submodule.span ℂ ((fun k : Fin (n + 1) => b (.inl (k, m))) '' Set.Iic j)) :
    projection b (jordanGrade n) i x = 0 := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨k, hk, rfl⟩ := hy
    have hk' : k ≤ j := hk
    exact (projection_apply_basis b (jordanGrade n) i _).trans
      (ite_eq_right (ne_of_lt (hk'.trans_lt h)))
  | zero => exact map_zero _
  | add u v _ _ hu hv => rw [map_add, hu, hv, add_zero]
  | smul c u _ hu => rw [map_smul, hu, smul_zero]

/-- An operator with small norm and orthogonal chains of uniformly controlled weights is similar
to an operator close to a Jordan model. The complement of the chains lies in the final grade. -/
theorem exists_similarity_close_to_jordanModelOf {n : ℕ}
    (b : HilbertBasis ((Fin (n + 1) × ℕ) ⊕ ℕ) ℂ H)
    (T : H →L[ℂ] H) {ε : ℝ} (hε : 0 ≤ ε) (hT : ‖T‖ ≤ ε)
    (a : Fin n → ℝ) (c : ℕ → Fin n → ℝ)
    (ha : ∀ j, 0 < a j ∧ a j ≤ 1) (hc : ∀ m j, ‖(a j)⁻¹ * c m j - 1‖ ≤ ε)
    (hchain : ∀ m (j : Fin n), T (b (.inl (j.castSucc, m))) -
        (c m j : ℂ) • b (.inl (j.succ, m)) ∈
        Submodule.span ℂ ((fun k : Fin (n + 1) => b (.inl (k, m))) '' Set.Iic j.castSucc)) :
    ∃ T' ∈ similarityOrbit T,
      ‖T' - jordanModelOf (b.reindex (jordanReverse n))‖ ≤ (n + 1 : ℝ)^2 * ε := by
  obtain ⟨w, hw, hwm, hrat⟩ := exists_chainWeights a ha
  let C : JordanIndex n → ℂ
    | .inl (j, m) => if h : j.val < n then (c m ⟨j.val, h⟩ : ℂ) else 0
    | .inr _ => 0
  have hC (m : ℕ) (j : Fin n) : C (.inl (j.castSucc, m)) = (c m j : ℂ) := by
    simp [C, j.isLt]
  have hu (k : JordanIndex n) (i : Fin (n + 1)) (hi : jordanGrade n k < i) :
      projection b (jordanGrade n) i (T (b k)) =
        C k • projection b (jordanGrade n) i (shiftVec b (forwardStep n) k) := by
    rcases k with ⟨j, m⟩ | m
    · revert hi
      refine Fin.lastCases ?_ (fun k hi => ?_) j
      · exact fun hi => (not_lt_of_ge (Fin.le_last i) hi).elim
      · have h := projection_eq_zero_of_mem_span b m hi (hchain m k)
        rw [map_sub, map_smul, sub_eq_zero] at h
        simpa [hC, shiftVec, forwardStep_castSucc] using h
    · exact (not_lt_of_ge (Fin.le_last i) hi).elim
  have hn (k z : JordanIndex n) (h : forwardStep n k = some z) :
      ‖((w (jordanGrade n z) / w (jordanGrade n k) : ℝ) : ℂ) * C k - 1‖ ≤ ε := by
    rcases k with ⟨j, m⟩ | m
    · revert h
      refine Fin.lastCases ?_ (fun k h => ?_) j
      · simp [forwardStep_last]
      · rw [forwardStep_castSucc, Option.some.injEq] at h
        subst z
        rw [hC]
        change ‖((w k.succ / w k.castSucc : ℝ) : ℂ) * (c m k : ℂ) - 1‖ ≤ ε
        rw [hrat, ← Complex.ofReal_mul, ← Complex.ofReal_one, ← Complex.ofReal_sub,
          Complex.norm_real]
        exact hc m k
    · simp [forwardStep] at h
  have h := exists_similarity_close_to_basisShift b (jordanGrade n) (forwardStep n)
    forwardStep_injective grade_lt_of_forwardStep w hw hwm T hε hT C hu hn
  simpa [basisMap_forwardStep_eq, Fintype.card_fin] using h

/-- A noncompact power of a quasinilpotent operator supplies a countable family of chains
in the norm closure of its similarity orbit. -/
theorem jordanModel_mem_closure_similarityOrbit [TopologicalSpace.SeparableSpace H]
    (hH : ¬ FiniteDimensional ℂ H) {Q : H →L[ℂ] H}
    (hQ : spectrum ℂ Q = {0}) (n : ℕ) (hn : ¬ IsCompactOperator (Q ^ n)) :
    jordanModel (H := H) (n + 1) ∈ closure (similarityOrbit Q) := by
  rw [Metric.mem_closure_iff]
  intro ε hε
  let D : ℝ := (n + 1 : ℝ)^2
  have hD : 0 < D := by dsimp [D]; positivity
  let η := min 1 (ε / (2 * D))
  have hη : 0 < η := lt_min zero_lt_one (by positivity)
  have hη1 : η ≤ 1 := min_le_left _ _
  have hηε : D * η < ε := by
    calc
      D * η ≤ D * (ε / (2 * D)) := mul_le_mul_of_nonneg_left (min_le_right _ _) hD.le
      _ = ε / 2 := by field_simp
      _ < ε := by linarith
  obtain ⟨m, hm, hQm⟩ := exists_norm_pow_le_pow_of_spectrum_eq_zero hQ hη
  obtain ⟨V, hV, -⟩ := exists_units_conj_norm_le_of_norm_pow_le hm hη hQm
  let T := (V : H →L[ℂ] H) * Q * (↑V⁻¹ : H →L[ℂ] H)
  have hT : ‖T‖ ≤ η := hV
  have hTs : spectrum ℂ T = {0} := by
    dsimp only [T]
    rw [spectrum.units_conjugate, hQ]
  have hTc : ¬ IsCompactOperator (T ^ n) := by
    intro hC
    have hpow : T ^ n = (V : H →L[ℂ] H) * Q ^ n * (↑V⁻¹ : H →L[ℂ] H) :=
      V.conj_pow Q n
    have h := (hC.comp_clm (V : H →L[ℂ] H)).clm_comp (↑V⁻¹ : H →L[ℂ] H)
    change IsCompactOperator ((↑V⁻¹ : H →L[ℂ] H) * (T ^ n * (↑V : H →L[ℂ] H))) at h
    exact hn (by simpa [hpow, mul_assoc] using h)
  obtain ⟨b, a, c, ha, hc, hchain⟩ :=
    exists_hilbertBasis_krylovChains hTs n hTc (hT.trans hη1) hη
  obtain ⟨T', hT', hnear⟩ := exists_similarity_close_to_jordanModelOf b T hη.le hT a c ha hc
    hchain
  have hT'Q : T' ∈ similarityOrbit Q := by
    rw [← similarityOrbit_eq_of_mem (show T ∈ similarityOrbit Q from ⟨V, rfl⟩)]
    exact hT'
  obtain ⟨b₀, hb₀⟩ := jordanModel_eq_jordanModelOf hH (n + 1)
  let U := hilbertBasisUnitary (b.reindex (jordanReverse n)) b₀
  have hJ : U.conjStarAlgEquiv (jordanModelOf (b.reindex (jordanReverse n))) =
      jordanModel (H := H) (n + 1) := by
    rw [hb₀]
    exact conjStarAlgEquiv_basisMap_shiftVec _ _ (jordanPred_injective (n + 1))
  refine ⟨U.conjStarAlgEquiv T', ?_, ?_⟩
  · rw [← similarityOrbit_eq_of_mem hT'Q]
    exact conjStarAlgEquiv_mem_similarityOrbit U T'
  · rw [dist_comm, dist_eq_norm, ← hJ, ← map_sub, norm_conjStarAlgEquiv]
    exact hnear.trans_lt hηε

end TransitiveOperators
