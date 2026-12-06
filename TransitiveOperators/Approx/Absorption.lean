module

public import TransitiveOperators.Approx.HerreroNormal
public import TransitiveOperators.Approx.Blocks
public import TransitiveOperators.Approx.ReducingKernel
public import TransitiveOperators.Approx.TriangularSpectrum
public import TransitiveOperators.Approx.NilClosure

/-!
# Nilpotent approximation on closed summands

A diagonal operator can borrow an infinite-dimensional diagonal summand whose eigenvalues
are dense in a compact connected set containing zero. We also pass from approximation of
compressions on subtypes to approximation of the entire upper triangular operator.
-/

@[expose] public section

noncomputable section

namespace TransitiveOperators

open scoped ENNReal InnerProductSpace InnerProduct

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

section Corners

variable (E : Submodule ℂ H) [E.HasOrthogonalProjection]

/-- Extension by zero on the orthogonal complement. -/
def liftFrom (S : E →L[ℂ] E) : H →L[ℂ] H :=
  E.subtypeL.comp (S.comp E.orthogonalProjectionOnto)

theorem norm_liftFrom_le (S : E →L[ℂ] E) : ‖liftFrom E S‖ ≤ ‖S‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg S) fun x ↦ ?_
  exact (S.le_opNorm _).trans
    (mul_le_mul_of_nonneg_left (E.norm_orthogonalProjectionOnto_apply_le x) (norm_nonneg _))

theorem liftFrom_sub (S N : E →L[ℂ] E) :
    liftFrom E (S - N) = liftFrom E S - liftFrom E N := by
  ext x
  rfl

theorem liftFrom_zero : liftFrom E (0 : E →L[ℂ] E) = 0 := by
  ext x
  simp [liftFrom]

theorem liftFrom_mul (S N : E →L[ℂ] E) :
    liftFrom E (S * N) = liftFrom E S * liftFrom E N := by
  ext x
  change ((S (N (E.orthogonalProjectionOnto x)) : E) : H) =
    (S (E.orthogonalProjectionOnto (N (E.orthogonalProjectionOnto x))) : H)
  rw [Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]

theorem liftFrom_pow (S : E →L[ℂ] E) {n : ℕ} (hn : n ≠ 0) :
    liftFrom E (S ^ n) = liftFrom E S ^ n := by
  induction n with
  | zero => contradiction
  | succ n ih =>
    by_cases hz : n = 0
    · simp [hz]
    rw [pow_succ, pow_succ, liftFrom_mul E, ih hz]

theorem isNilpotent_liftFrom {S : E →L[ℂ] E} (hS : IsNilpotent S) :
    IsNilpotent (liftFrom E S) := by
  obtain ⟨n, hn⟩ := hS
  refine ⟨n + 1, ?_⟩
  rw [← liftFrom_pow E S (Nat.succ_ne_zero _), pow_succ, hn, zero_mul, liftFrom_zero]

theorem liftFrom_compressTo (T : H →L[ℂ] H) :
    liftFrom E (compressTo E T) = E.starProjection * T * E.starProjection := by
  ext x
  rfl

theorem liftFrom_supported (T : E →L[ℂ] E) :
    liftFrom E T = E.starProjection * liftFrom E T * E.starProjection := by
  ext x
  change (T (E.orthogonalProjectionOnto x) : H) =
    E.starProjection (T (E.orthogonalProjectionOnto (E.orthogonalProjectionOnto x)) : H)
  rw [Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]
  exact (E.starProjection_eq_self_iff.mpr (Subtype.property _)).symm

theorem norm_sub_liftFrom_add_liftFrom_le [Eᗮ.HasOrthogonalProjection]
    {C : H →L[ℂ] H} {A : Eᗮ →L[ℂ] Eᗮ} {D : E →L[ℂ] E} {ε η : ℝ}
    (hC : ‖C - (liftFrom Eᗮ (compressTo Eᗮ C) + liftFrom E D)‖ ≤ ε)
    (hA : ‖compressTo Eᗮ C - A‖ ≤ η) :
    ‖C - (liftFrom Eᗮ A + liftFrom E D)‖ ≤ ε + η := by
  rw [show C - (liftFrom Eᗮ A + liftFrom E D) =
    (C - (liftFrom Eᗮ (compressTo Eᗮ C) + liftFrom E D)) +
      liftFrom Eᗮ (compressTo Eᗮ C - A) by rw [liftFrom_sub]; abel]
  exact (norm_add_le _ _).trans (add_le_add hC ((norm_liftFrom_le Eᗮ _).trans hA))

end Corners

variable [CompleteSpace H]

/-- Approximate a two-block upper triangular operator by replacing its diagonal corners
with nilpotent operators. -/
theorem exists_nilpotent_close_of_compressTo {E : Submodule ℂ H} [E.HasOrthogonalProjection]
    {T : H →L[ℂ] H} (hE : ∀ x ∈ E, T x ∈ E)
    {N₁ : E →L[ℂ] E} {N₂ : Eᗮ →L[ℂ] Eᗮ} (hN₁ : IsNilpotent N₁) (hN₂ : IsNilpotent N₂)
    {ε : ℝ} (h₁ : ‖compressTo E T - N₁‖ ≤ ε) (h₂ : ‖compressTo Eᗮ T - N₂‖ ≤ ε) :
    ∃ N : H →L[ℂ] H, IsNilpotent N ∧ ‖T - N‖ ≤ ε := by
  have h₁' : ‖E.starProjection * T * E.starProjection - liftFrom E N₁‖ ≤ ε := by
    rw [← liftFrom_compressTo, ← liftFrom_sub]
    exact (norm_liftFrom_le E _).trans h₁
  have h₂' : ‖(1 - E.starProjection) * T * (1 - E.starProjection) - liftFrom Eᗮ N₂‖ ≤ ε := by
    rw [← Submodule.starProjection_orthogonal', ← liftFrom_compressTo, ← liftFrom_sub]
    exact (norm_liftFrom_le Eᗮ _).trans h₂
  have hS₂ := liftFrom_supported Eᗮ N₂
  rw [Submodule.starProjection_orthogonal'] at hS₂
  exact ⟨_, isNilpotent_norm_sub_le_of_invariant E hE (isNilpotent_liftFrom E hN₁)
    (liftFrom_supported E N₁) (isNilpotent_liftFrom Eᗮ hN₂) hS₂ h₁' h₂'⟩

section ReducingDiagonal

variable (E : Submodule ℂ H) [CompleteSpace E]

theorem adjoint_liftFrom (S : E →L[ℂ] E) :
    (liftFrom E S)† = liftFrom E (S†) := by
  simp only [liftFrom, ContinuousLinearMap.adjoint_comp,
    Submodule.adjoint_subtypeL, Submodule.adjoint_orthogonalProjectionOnto,
    ContinuousLinearMap.comp_assoc]

/-- A summably approximate diagonal of a model corner can be made reducing by a small compact
perturbation, while leaving the complementary compression unchanged. -/
theorem exists_reducing_diagonal_of_summable
    (b : HilbertBasis ℕ ℂ E) {d : ℕ → ℂ} (hd : Memℓp d ∞)
    {T : H →L[ℂ] H}
    (hs : Summable (fun n ↦
      ‖T (b n) - d n • (b n : H)‖ + ‖(T†) (b n) - star (d n) • (b n : H)‖)) :
    ∃ T' : H →L[ℂ] H,
      ‖T - T'‖ ≤ ∑' n, (‖T (b n) - d n • (b n : H)‖ +
        ‖(T†) (b n) - star (d n) • (b n : H)‖) ∧
      IsCompactOperator (T - T') ∧
      T' = (1 - E.starProjection) * T * (1 - E.starProjection) + liftFrom E (diagonalOp b d) := by
  let f : ℕ → H := fun n ↦ b n
  let D := liftFrom E (diagonalOp b d)
  have hf : Orthonormal ℂ f := by
    refine ⟨fun n ↦ b.orthonormal.1 n, fun i j hij ↦ ?_⟩
    exact b.orthonormal.2 hij
  have hspan : E ≤ (Submodule.span ℂ (Set.range f)).topologicalClosure := by
    let F := (Submodule.span ℂ (Set.range f)).topologicalClosure
    have htop : (⊤ : Submodule ℂ E) ≤ F.comap E.subtype := by
      rw [← b.dense_span]
      refine Submodule.topologicalClosure_minimal _ ?_ ?_
      · rw [Submodule.span_le]
        rintro _ ⟨n, rfl⟩
        exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨n, rfl⟩)
      · exact IsClosed.preimage continuous_subtypeVal (Submodule.isClosed_topologicalClosure _)
    exact fun x hx ↦ htop (Submodule.mem_top (x := (⟨x, hx⟩ : E)))
  have hDe (n : ℕ) : D (f n) = d n • f n := by
    change (diagonalOp b d (E.orthogonalProjectionOnto (b n)) : H) = d n • (b n : H)
    rw [Submodule.orthogonalProjectionOnto_mem_subspace_eq_self, diagonalOp_apply_basis b hd]
    rfl
  have hD'e (n : ℕ) : (D†) (f n) = star (d n) • f n := by
    change ((liftFrom E (diagonalOp b d))†) (f n) = _
    rw [adjoint_liftFrom, adjoint_diagonalOp b hd]
    change (diagonalOp b (star d) (E.orthogonalProjectionOnto (b n)) : H) =
      star (d n) • (b n : H)
    rw [Submodule.orthogonalProjectionOnto_mem_subspace_eq_self, diagonalOp_apply_basis b hd.star_mem]
    rfl
  have hdefect (n : ℕ) : ‖(T - D) (f n)‖ + ‖((T - D)†) (f n)‖ =
      ‖T (b n) - d n • (b n : H)‖ + ‖(T†) (b n) - star (d n) • (b n : H)‖ := by
    rw [map_sub, sub_apply, sub_apply,
      hDe n, hD'e n]
  have hs' : Summable (fun n ↦ ‖(T - D) (f n)‖ + ‖((T - D)†) (f n)‖) := by
    simpa only [hdefect] using hs
  obtain ⟨-, hnorm, hcpt⟩ := hasReducingKernel_compression_of_summable
    (T := T - D) hf (K := E) (fun n ↦ (b n).property) hspan hs'
  let P := E.starProjection
  have hp : P * P = P := E.isIdempotentElem_starProjection.eq
  have hD₀ : (1 - P) * D = 0 := by
    calc
      (1 - P) * D = (1 - P) * (P * D * P) := by
        rw [← liftFrom_supported E (diagonalOp b d)]
      _ = 0 := by rw [← mul_assoc _ (P * D), ← mul_assoc, sub_mul, one_mul, hp, sub_self,
        zero_mul, zero_mul]
  have hcomp : (1 - P) * (T - D) * (1 - P) = (1 - P) * T * (1 - P) := by
    rw [mul_sub (1 - P) T D, hD₀, sub_zero]
  have heq : T - D - (1 - P) * (T - D) * (1 - P) =
      T - ((1 - P) * T * (1 - P) + D) := by rw [hcomp]; abel
  rw [heq, tsum_congr hdefect] at hnorm
  rw [heq] at hcpt
  exact ⟨_, hnorm, hcpt, rfl⟩

end ReducingDiagonal

section Flag

abbrev flagBlock {m : ℕ} (F : Fin (m + 1) → Submodule ℂ H) (i : Fin m) :
    Submodule ℂ H :=
  F i.succ ⊓ (F i.castSucc)ᗮ

/-- Nilpotent approximation passes from the diagonal compressions of a finite invariant flag
to the original operator, with the same uniform error. -/
theorem exists_nilpotent_close_of_flag {m : ℕ} (F : Fin (m + 1) → Submodule ℂ H)
    [∀ i, (F i).HasOrthogonalProjection] [∀ i, (flagBlock F i).HasOrthogonalProjection]
    (hF : Monotone F) (hF0 : F 0 = ⊥) (hFm : F (Fin.last m) = ⊤)
    {T : H →L[ℂ] H} (hT : ∀ i, ∀ x ∈ F i, T x ∈ F i)
    {ε : ℝ} (hε : 0 ≤ ε)
    (hD : ∀ i : Fin m,
      ∃ N : flagBlock F i →L[ℂ] flagBlock F i,
        IsNilpotent N ∧ ‖compressTo (flagBlock F i) T - N‖ ≤ ε) :
    ∃ N : H →L[ℂ] H, IsNilpotent N ∧ ‖T - N‖ ≤ ε := by
  refine exists_isNilpotent_norm_sub_le_of_flag F hF hF0 hFm hT hε fun i ↦ ?_
  let E := flagBlock F i
  obtain ⟨N, hN, hn⟩ :
      ∃ N : E →L[ℂ] E, IsNilpotent N ∧ ‖compressTo E T - N‖ ≤ ε := hD i
  have hProj : E.starProjection = (F i.succ).starProjection - (F i.castSucc).starProjection := by
    apply ContinuousLinearMap.ext
    intro x
    change E.starProjection x = (F i.succ).starProjection x - (F i.castSucc).starProjection x
    refine E.eq_starProjection_of_mem_of_inner_eq_zero
      (Submodule.mem_inf.mpr ⟨Submodule.sub_mem _ ((F i.succ).starProjection_apply_mem x)
        (hF (Fin.castSucc_le_succ i) ((F i.castSucc).starProjection_apply_mem x)), ?_⟩) ?_
    · rw [Submodule.mem_orthogonal']
      intro y hy
      rw [inner_sub_left, Submodule.inner_starProjection_left_eq_right,
        Submodule.inner_starProjection_left_eq_right,
        (F i.succ).starProjection_eq_self_iff.mpr (hF (Fin.castSucc_le_succ i) hy),
        (F i.castSucc).starProjection_eq_self_iff.mpr hy, sub_self]
    · intro y hy
      have h0 := (F i.succ).starProjection_inner_eq_zero x y hy.1
      have h1 := Submodule.inner_right_of_mem_orthogonal
        ((F i.castSucc).starProjection_apply_mem x) hy.2
      rw [show x - ((F i.succ).starProjection x - (F i.castSucc).starProjection x) =
        (x - (F i.succ).starProjection x) + (F i.castSucc).starProjection x by abel,
        inner_add_left, h0, h1, add_zero]
  refine ⟨liftFrom E N, isNilpotent_liftFrom E hN, ?_, ?_⟩
  · rw [← hProj]
    exact liftFrom_supported E N
  · rw [← hProj, ← liftFrom_compressTo, ← liftFrom_sub]
    exact (norm_liftFrom_le E _).trans hn

end Flag

section Diagonal

variable [TopologicalSpace.SeparableSpace H]

/-- A diagonal operator is within `r` of the norm closure of the nilpotents if its diagonal
can be moved into a compact connected set containing zero by changing the entries by at most
`r`, while keeping a dense family of entries fixed. -/
theorem exists_diagonalOp_close_to_nilpotentClosure
    (hH : ¬ FiniteDimensional ℂ H) {ι : Type*} (b : HilbertBasis ι ℂ H)
    {K : Set ℂ} (hKc : IsCompact K) (hK : IsPreconnected K) (hK0 : 0 ∈ K)
    {d : ι → ℂ} (hd : Memℓp d ∞) {r : ℝ} (hr : 0 ≤ r)
    (hnear : ∀ i, ∃ z ∈ K, ‖d i - z‖ ≤ r)
    {I : Set ι} (hdI : closure (d '' I) = K) :
    ∃ D ∈ closure {N : H →L[ℂ] H | IsNilpotent N}, ‖diagonalOp b d - D‖ ≤ r := by
  classical
  let c : ι → ℂ := fun i ↦ if i ∈ I then d i else (hnear i).choose
  have hcK (i : ι) : c i ∈ K := by
    by_cases hi : i ∈ I
    · rw [show c i = d i by simp [c, hi], ← hdI]
      exact subset_closure ⟨i, hi, rfl⟩
    · simp only [c, ite_eq_right hi]
      exact (hnear i).choose_spec.1
  have hcd (i : ι) : ‖d i - c i‖ ≤ r := by
    by_cases hi : i ∈ I
    · simp [c, hi, hr]
    · simp only [c, ite_eq_right hi]
      exact (hnear i).choose_spec.2
  have hcClosure : closure (Set.range c) = K := by
    refine (closure_minimal (Set.range_subset_iff.mpr hcK) hKc.isClosed).antisymm ?_
    rw [← hdI]
    exact closure_mono (by rintro z ⟨i, hi, rfl⟩; exact ⟨i, by simp [c, hi]⟩)
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp hKc.isBounded
  have hc : Memℓp c ∞ := memℓp_infty_of_norm_le (fun i ↦ hM _ (hcK i))
  refine ⟨diagonalOp b c, diagonalOp_mem_closure_isNilpotent hH b hc
    (by rwa [hcClosure]) (by rwa [hcClosure]), ?_⟩
  rw [← diagonalOp_sub b hd hc]
  exact norm_diagonalOp_le b hr hcd

end Diagonal

end TransitiveOperators
