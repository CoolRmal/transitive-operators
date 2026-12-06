module

public import TransitiveOperators.Basic.Hilbert
public import TransitiveOperators.Approx.Similarity

/-!
# Jordan models

A *Jordan model* with blocks of size at most `m` on a Hilbert space `H` is an operator of the form
`J = ⊕ₖ J_{k+1} ⊗ 1_{ℓ²(ι k)}` (`k < m`), where `J_n` is the `n × n` nilpotent Jordan block and
the multiplicity spaces `ℓ²(ι k)` are countable-dimensional (possibly zero). Concretely, `J` has a
Hilbert basis `b` indexed by `Σ k : Fin m, Fin (k + 1) × ι k` such that
`J (b ⟨k, (i, a)⟩) = b ⟨k, (i - 1, a)⟩` for `i ≠ 0` and `J (b ⟨k, (0, a)⟩) = 0`: every block is a
chain `b ⟨k, (k, a)⟩ ↦ ⋯ ↦ b ⟨k, (0, a)⟩ ↦ 0`. Such data is a `JordanBasis m J`, and
`IsJordanModel m J` says that one exists.

On a separable infinite-dimensional space, `jordanModel M` is the model `J_M^{(∞)} ⊕ 0^{(∞)}`,
defined through a Hilbert basis indexed by `(Fin M × ℕ) ⊕ ℕ` (`jordanModelOf`).

To build operators from their values on a Hilbert basis we use `basisMap b w`, the extension by
continuity of `∑ cᵢ bᵢ ↦ ∑ cᵢ wᵢ`; when the `w i` are pairwise orthogonal of norm at most `1`, the
map is bounded by `1` on finite combinations (Pythagoras), so `basisMap b w (b i) = w i` and
`‖basisMap b w‖ ≤ 1`.

## Main statements

* `basisMap_apply`, `norm_basisMap_le`, `ext_hilbertBasis_end`.
* `JordanBasis.pow_eq_zero`, `JordanBasis.norm_le_one`: a Jordan model with blocks of size at
  most `m` satisfies `J ^ m = 0` and `‖J‖ ≤ 1`.
* `JordanBasis.exists_linearIsometryEquiv`, `JordanBasis.similarityOrbit_eq`: two Jordan models
  whose block index types are equinumerous are unitarily equivalent, hence have the same
  similarity orbit.
* `jordanModelOf_apply_inl`, `jordanModelOf_apply_inr`, `isJordanModel_jordanModelOf`,
  `isJordanModel_jordanModel`, `similarityOrbit_jordanModelOf`: `jordanModel M` is a Jordan model
  with blocks of size at most `M` (for `1 ≤ M`), and its similarity orbit does not depend on the
  chosen basis.
-/

@[expose] public section

noncomputable section

open scoped InnerProductSpace

namespace TransitiveOperators

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

section BasisMap

variable {κ : Type*}

/-- Pythagoras for a finite family of pairwise orthogonal vectors. -/
theorem norm_sum_sq_of_inner_eq_zero {ι : Type*} (s : Finset ι) (v : ι → H)
    (hv : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ⟪v i, v j⟫_ℂ = 0) :
    ‖∑ i ∈ s, v i‖ ^ 2 = ∑ i ∈ s, ‖v i‖ ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have h0 : ⟪v a, ∑ i ∈ s, v i⟫_ℂ = 0 := by
      rw [inner_sum]
      refine Finset.sum_eq_zero fun j hj => hv a (Finset.mem_insert_self a s) j
        (Finset.mem_insert_of_mem hj) ?_
      rintro rfl
      exact ha hj
    have h := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ h0
    rw [← sq, ← sq, ← sq] at h
    rw [h, ih fun i hi j hj hij => hv i (Finset.mem_insert_of_mem hi) j
      (Finset.mem_insert_of_mem hj) hij]

/-- Pythagoras for a finite linear combination of a pairwise orthogonal family. -/
theorem norm_linearCombination_sq {w : κ → H} (hw : Pairwise fun i j => ⟪w i, w j⟫_ℂ = 0)
    (c : κ →₀ ℂ) :
    ‖Finsupp.linearCombination ℂ w c‖ ^ 2 = ∑ i ∈ c.support, ‖c i‖ ^ 2 * ‖w i‖ ^ 2 := by
  rw [Finsupp.linearCombination_apply, Finsupp.sum, norm_sum_sq_of_inner_eq_zero]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [norm_smul, mul_pow]
  · intro i _ j _ hij
    rw [inner_smul_left, inner_smul_right, hw hij, mul_zero, mul_zero]

/-- The finite linear combinations of a Hilbert basis are dense. -/
theorem denseRange_linearCombination_hilbertBasis (b : HilbertBasis κ ℂ H) :
    DenseRange (Finsupp.linearCombination ℂ b) := by
  have h : Dense ((Submodule.span ℂ (Set.range b) : Submodule ℂ H) : Set H) :=
    Submodule.dense_iff_topologicalClosure_eq_top.mpr b.dense_span
  rwa [← Finsupp.range_linearCombination, LinearMap.coe_range] at h

/-- Two operators that agree on a Hilbert basis are equal. -/
theorem ext_hilbertBasis_end (b : HilbertBasis κ ℂ H) {f g : H →L[ℂ] H}
    (h : ∀ i, f (b i) = g (b i)) : f = g :=
  ContinuousLinearMap.ext_on (Submodule.dense_iff_topologicalClosure_eq_top.mpr b.dense_span)
    (by rintro _ ⟨i, rfl⟩; exact h i)

theorem norm_linearCombination_le (b : HilbertBasis κ ℂ H) {w : κ → H}
    (hw : Pairwise fun i j => ⟪w i, w j⟫_ℂ = 0) (hw1 : ∀ i, ‖w i‖ ≤ 1) (c : κ →₀ ℂ) :
    ‖Finsupp.linearCombination ℂ w c‖ ≤ 1 * ‖Finsupp.linearCombination ℂ b c‖ := by
  rw [one_mul]
  have hb : Pairwise fun i j => ⟪b i, b j⟫_ℂ = 0 := fun i j hij => b.orthonormal.2 hij
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [norm_linearCombination_sq hw, norm_linearCombination_sq hb]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [b.orthonormal.1 i, one_pow, mul_one]
  exact mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ (norm_nonneg _) (hw1 i))

/-- The vectors `b (σ i)`, or `0` where `σ i = none`: the images of the basis vectors under the
partial isometry that moves the Hilbert basis `b` along the partial map `σ`. -/
def shiftVec (b : HilbertBasis κ ℂ H) (σ : κ → Option κ) (i : κ) : H :=
  (σ i).elim 0 b

theorem pairwise_inner_shiftVec (b : HilbertBasis κ ℂ H) {σ : κ → Option κ}
    (hσ : ∀ i j k, σ i = some k → σ j = some k → i = j) :
    Pairwise fun i j => ⟪shiftVec b σ i, shiftVec b σ j⟫_ℂ = 0 := by
  intro i j hij
  unfold shiftVec
  rcases hi : σ i with _ | k
  · simp
  rcases hj : σ j with _ | l
  · simp
  have hkl : k ≠ l := by
    rintro rfl
    exact hij (hσ i j k hi hj)
  exact b.orthonormal.2 hkl

theorem norm_shiftVec_le (b : HilbertBasis κ ℂ H) (σ : κ → Option κ) (i : κ) :
    ‖shiftVec b σ i‖ ≤ 1 := by
  unfold shiftVec
  rcases σ i with _ | k
  · simp
  · exact (b.orthonormal.1 k).le

variable [CompleteSpace H]

/-- The operator sending the Hilbert basis vector `b i` to `w i`: the extension by continuity of
`∑ cᵢ bᵢ ↦ ∑ cᵢ wᵢ`. It has the expected values when the `w i` are pairwise orthogonal of norm at
most `1` (`basisMap_apply`). -/
def basisMap (b : HilbertBasis κ ℂ H) (w : κ → H) : H →L[ℂ] H :=
  (Finsupp.linearCombination ℂ w).extendOfNorm (Finsupp.linearCombination ℂ b)

variable {b : HilbertBasis κ ℂ H} {w : κ → H}

theorem basisMap_apply_linearCombination (hw : Pairwise fun i j => ⟪w i, w j⟫_ℂ = 0)
    (hw1 : ∀ i, ‖w i‖ ≤ 1) (c : κ →₀ ℂ) :
    basisMap b w (Finsupp.linearCombination ℂ b c) = Finsupp.linearCombination ℂ w c :=
  LinearMap.extendOfNorm_eq (denseRange_linearCombination_hilbertBasis b)
    ⟨1, norm_linearCombination_le b hw hw1⟩ c

/-- `basisMap b w` sends `b i` to `w i` when the `w i` are pairwise orthogonal of norm at most
`1`. -/
theorem basisMap_apply (hw : Pairwise fun i j => ⟪w i, w j⟫_ℂ = 0) (hw1 : ∀ i, ‖w i‖ ≤ 1)
    (i : κ) : basisMap b w (b i) = w i := by
  have h := basisMap_apply_linearCombination (b := b) hw hw1 (Finsupp.single i 1)
  rwa [Finsupp.linearCombination_single, Finsupp.linearCombination_single, one_smul,
    one_smul] at h

theorem norm_basisMap_le (hw : Pairwise fun i j => ⟪w i, w j⟫_ℂ = 0) (hw1 : ∀ i, ‖w i‖ ≤ 1) :
    ‖basisMap b w‖ ≤ 1 :=
  LinearMap.opNorm_extendOfNorm_le (denseRange_linearCombination_hilbertBasis b) zero_le_one
    (norm_linearCombination_le b hw hw1)

theorem basisMap_shiftVec_apply {σ : κ → Option κ}
    (hσ : ∀ i j k, σ i = some k → σ j = some k → i = j) (i : κ) :
    basisMap b (shiftVec b σ) (b i) = (σ i).elim 0 b :=
  basisMap_apply (pairwise_inner_shiftVec b hσ) (norm_shiftVec_le b σ) i

theorem norm_basisMap_shiftVec_le {σ : κ → Option κ}
    (hσ : ∀ i j k, σ i = some k → σ j = some k → i = j) : ‖basisMap b (shiftVec b σ)‖ ≤ 1 :=
  norm_basisMap_le (pairwise_inner_shiftVec b hσ) (norm_shiftVec_le b σ)

end BasisMap

section JordanBasis

/-- A *Jordan basis* of `J` with blocks of size at most `m`: countable (possibly empty) index types
`ι k` for `k < m` and a Hilbert basis indexed by `Σ k : Fin m, Fin (k + 1) × ι k` on which `J`
acts by `b ⟨k, (i, a)⟩ ↦ b ⟨k, (i - 1, a)⟩` for `i ≠ 0` and `b ⟨k, (0, a)⟩ ↦ 0`. Thus `J` is the
orthogonal direct sum of `|ι k|` copies of the Jordan block of size `k + 1`. -/
structure JordanBasis (m : ℕ) (J : H →L[ℂ] H) where
  /-- The index type of the Jordan blocks of size `k + 1`. -/
  ι : Fin m → Type
  countable : ∀ k, Countable (ι k)
  /-- The Hilbert basis made of the Jordan chains. -/
  basis : HilbertBasis (Σ k : Fin m, Fin ((k : ℕ) + 1) × ι k) ℂ H
  apply_basis : ∀ (k : Fin m) (i : Fin ((k : ℕ) + 1)) (a : ι k),
    J (basis ⟨k, (i, a)⟩) = if i = 0 then 0 else basis ⟨k, (i - 1, a)⟩

/-- `J` is a *Jordan model with blocks of size at most `m`*: an orthogonal direct sum of
countably many Jordan blocks of sizes at most `m` (see `JordanBasis`). -/
def IsJordanModel (m : ℕ) (J : H →L[ℂ] H) : Prop :=
  Nonempty (JordanBasis m J)

namespace JordanBasis

variable {m : ℕ} {J : H →L[ℂ] H}

/-- The predecessor in a Jordan chain, `none` at the bottom of the chain. -/
def pred {ι : Fin m → Type} (x : Σ k : Fin m, Fin ((k : ℕ) + 1) × ι k) :
    Option (Σ k : Fin m, Fin ((k : ℕ) + 1) × ι k) :=
  if x.2.1 = 0 then none else some ⟨x.1, (x.2.1 - 1, x.2.2)⟩

theorem pred_injective {ι : Fin m → Type} (x y z : Σ k : Fin m, Fin ((k : ℕ) + 1) × ι k)
    (hx : pred x = some z) (hy : pred y = some z) : x = y := by
  obtain ⟨k, i, a⟩ := x
  obtain ⟨l, j, c⟩ := y
  unfold pred at hx hy
  split_ifs at hx hy with hi hj
  simp only [Option.some.injEq] at hx hy
  rw [← hy] at hx
  obtain ⟨rfl, h⟩ := Sigma.mk.inj_iff.mp hx
  simp only [heq_eq_eq, Prod.mk.injEq, sub_left_inj] at h
  obtain ⟨rfl, rfl⟩ := h
  rfl

theorem apply_basis' (c : JordanBasis m J) (x : Σ k : Fin m, Fin ((k : ℕ) + 1) × c.ι k) :
    J (c.basis x) = (pred x).elim 0 c.basis := by
  obtain ⟨k, i, a⟩ := x
  rw [c.apply_basis]
  unfold pred
  split_ifs <;> rfl

/-- The bottom of a chain is reached after `i + 1` steps from level `i`. -/
theorem pow_succ_apply_basis (c : JordanBasis m J) (k : Fin m) (i : Fin ((k : ℕ) + 1))
    (a : c.ι k) : (J ^ ((i : ℕ) + 1)) (c.basis ⟨k, (i, a)⟩) = 0 := by
  obtain ⟨n, hn⟩ := i
  induction n with
  | zero =>
    have h0 : (⟨0, hn⟩ : Fin ((k : ℕ) + 1)) = 0 := rfl
    rw [zero_add, pow_one, c.apply_basis, ite_eq_left h0]
  | succ n ih =>
    have hi : (⟨n + 1, hn⟩ : Fin ((k : ℕ) + 1)) ≠ 0 := by
      intro h
      exact Nat.succ_ne_zero n (congrArg Fin.val h)
    have hsub : (⟨n + 1, hn⟩ : Fin ((k : ℕ) + 1)) - 1 = ⟨n, by omega⟩ := by
      ext
      rw [Fin.coe_sub_one, ite_eq_right hi]
      rfl
    rw [pow_succ, mul_apply_eq_comp, c.apply_basis, ite_eq_right hi, hsub]
    exact ih (by omega)

/-- A Jordan model with blocks of size at most `m` satisfies `J ^ m = 0`. -/
theorem pow_eq_zero (c : JordanBasis m J) : J ^ m = 0 := by
  refine ext_hilbertBasis_end c.basis fun x => ?_
  obtain ⟨k, i, a⟩ := x
  have hm : J ^ m = J ^ (m - ((i : ℕ) + 1)) * J ^ ((i : ℕ) + 1) := by
    rw [← pow_add]
    congr 1
    have := i.2
    have := k.2
    omega
  rw [hm, mul_apply_eq_comp, c.pow_succ_apply_basis, map_zero, zero_apply]

theorem isNilpotent (c : JordanBasis m J) : IsNilpotent J :=
  ⟨m, c.pow_eq_zero⟩

variable [CompleteSpace H]

/-- A Jordan model is the partial isometry moving its Jordan basis one step down the chains. -/
theorem eq_basisMap (c : JordanBasis m J) : J = basisMap c.basis (shiftVec c.basis pred) :=
  ext_hilbertBasis_end c.basis fun x => by
    rw [basisMap_shiftVec_apply pred_injective, c.apply_basis']

/-- A Jordan model has norm at most `1`. -/
theorem norm_le_one (c : JordanBasis m J) : ‖J‖ ≤ 1 := by
  rw [c.eq_basisMap]
  exact norm_basisMap_shiftVec_le pred_injective


/-- Two Jordan models with equinumerous block index types are unitarily equivalent: the unitary
maps one Jordan basis onto the other. -/
theorem exists_linearIsometryEquiv {J' : H →L[ℂ] H} (c : JordanBasis m J)
    (c' : JordanBasis m J') (e : ∀ k, c.ι k ≃ c'.ι k) :
    ∃ U : H ≃ₗᵢ[ℂ] H, J' = U.conjStarAlgEquiv J := by
  let E : (Σ k : Fin m, Fin ((k : ℕ) + 1) × c.ι k) ≃ (Σ k : Fin m, Fin ((k : ℕ) + 1) × c'.ι k) :=
    Equiv.sigmaCongrRight fun k => Equiv.prodCongr (Equiv.refl _) (e k)
  let b' := c'.basis.reindex E.symm
  have hb' : ∀ x, b' x = c'.basis (E x) := fun x => by
    simp [b', HilbertBasis.reindex_apply]
  let U : H ≃ₗᵢ[ℂ] H := c.basis.repr.trans b'.repr.symm
  have hU : ∀ x, U (c.basis x) = c'.basis (E x) := fun x => by
    classical
    rw [← hb']
    simp only [U, LinearIsometryEquiv.trans_apply]
    rw [HilbertBasis.repr_self, HilbertBasis.repr_symm_single]
  refine ⟨U, ext_hilbertBasis_end c'.basis fun y => ?_⟩
  obtain ⟨k, i, a⟩ := y
  have hy : c'.basis ⟨k, (i, a)⟩ = U (c.basis ⟨k, (i, (e k).symm a)⟩) := by
    rw [hU]
    simp [E]
  have hJ : (U.conjStarAlgEquiv J) (c'.basis ⟨k, (i, a)⟩) =
      U (J (c.basis ⟨k, (i, (e k).symm a)⟩)) := by
    rw [hy, LinearIsometryEquiv.conjStarAlgEquiv_apply]
    simp
  rw [hJ, c'.apply_basis, c.apply_basis]
  split_ifs
  · simp
  · rw [hU]
    simp [E]

end JordanBasis

/-- Conjugation by a unitary is a similarity. -/
theorem conjStarAlgEquiv_mem_similarityOrbit [CompleteSpace H] (U : H ≃ₗᵢ[ℂ] H)
    (T : H →L[ℂ] H) : U.conjStarAlgEquiv T ∈ similarityOrbit T :=
  ⟨ContinuousLinearEquiv.toUnit U.toContinuousLinearEquiv, by
    ext x
    rw [LinearIsometryEquiv.conjStarAlgEquiv_apply]
    rfl⟩

/-- Two Jordan models with equinumerous block index types have the same similarity orbit. -/
theorem JordanBasis.similarityOrbit_eq [CompleteSpace H] {m : ℕ} {J J' : H →L[ℂ] H}
    (c : JordanBasis m J) (c' : JordanBasis m J') (e : ∀ k, c.ι k ≃ c'.ι k) :
    similarityOrbit J' = similarityOrbit J := by
  obtain ⟨U, hU⟩ := c.exists_linearIsometryEquiv c' e
  rw [hU]
  exact similarityOrbit_eq_of_mem (conjStarAlgEquiv_mem_similarityOrbit U J)

end JordanBasis

section Naturality

variable [CompleteSpace H] {κ : Type*}

/-- The unitary sending one Hilbert basis onto another one with the same index type. -/
def hilbertBasisUnitary (b b' : HilbertBasis κ ℂ H) : H ≃ₗᵢ[ℂ] H :=
  b.repr.trans b'.repr.symm

omit [CompleteSpace H] in
theorem hilbertBasisUnitary_apply (b b' : HilbertBasis κ ℂ H) (i : κ) :
    hilbertBasisUnitary b b' (b i) = b' i := by
  classical
  rw [hilbertBasisUnitary, LinearIsometryEquiv.trans_apply, HilbertBasis.repr_self,
    HilbertBasis.repr_symm_single]

/-- Moving a Hilbert basis along a partial injection commutes with unitaries between bases. -/
theorem conjStarAlgEquiv_basisMap_shiftVec (b b' : HilbertBasis κ ℂ H) {σ : κ → Option κ}
    (hσ : ∀ i j k, σ i = some k → σ j = some k → i = j) :
    (hilbertBasisUnitary b b').conjStarAlgEquiv (basisMap b (shiftVec b σ)) =
      basisMap b' (shiftVec b' σ) := by
  refine ext_hilbertBasis_end b' fun i => ?_
  have hi : b' i = hilbertBasisUnitary b b' (b i) := (hilbertBasisUnitary_apply b b' i).symm
  rw [LinearIsometryEquiv.conjStarAlgEquiv_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, basisMap_shiftVec_apply hσ, hi]
  simp only [ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
    LinearIsometryEquiv.symm_apply_apply]
  rw [basisMap_shiftVec_apply hσ]
  rcases σ i with _ | k
  · simp
  · simp [hilbertBasisUnitary_apply]

end Naturality

section JordanModel

/-- The predecessor map on the index type `(Fin M × ℕ) ⊕ ℕ` of `J_M^{(∞)} ⊕ 0^{(∞)}`: the chains
`inl (M - 1, n) ↦ ⋯ ↦ inl (0, n) ↦ 0`, and `inr n ↦ 0`. -/
def jordanPred (M : ℕ) : (Fin M × ℕ) ⊕ ℕ → Option ((Fin M × ℕ) ⊕ ℕ)
  | .inl (i, n) => if (i : ℕ) = 0 then none else some (.inl (⟨(i : ℕ) - 1, by omega⟩, n))
  | .inr _ => none

theorem jordanPred_injective (M : ℕ) (x y z : (Fin M × ℕ) ⊕ ℕ) (hx : jordanPred M x = some z)
    (hy : jordanPred M y = some z) : x = y := by
  rcases x with ⟨i, n⟩ | n <;> rcases y with ⟨j, n'⟩ | n' <;> simp only [jordanPred] at hx hy
  · split_ifs at hx hy with hi hj
    simp only [Option.some.injEq] at hx hy
    rw [← hy] at hx
    simp only [Sum.inl.injEq, Prod.mk.injEq, Fin.mk.injEq] at hx
    obtain ⟨h1, rfl⟩ := hx
    have : i = j := Fin.ext (by omega)
    rw [this]
  · simp at hy
  · simp at hx
  · simp at hx

variable [CompleteSpace H]

/-- The Jordan model `J_M^{(∞)} ⊕ 0^{(∞)}` written in a Hilbert basis indexed by
`(Fin M × ℕ) ⊕ ℕ`: `b (inl (i, n)) ↦ b (inl (i - 1, n))` for `i ≠ 0`, the other basis vectors are
killed. -/
def jordanModelOf {M : ℕ} (b : HilbertBasis ((Fin M × ℕ) ⊕ ℕ) ℂ H) : H →L[ℂ] H :=
  basisMap b (shiftVec b (jordanPred M))

theorem jordanModelOf_apply {M : ℕ} (b : HilbertBasis ((Fin M × ℕ) ⊕ ℕ) ℂ H)
    (x : (Fin M × ℕ) ⊕ ℕ) : jordanModelOf b (b x) = (jordanPred M x).elim 0 b :=
  basisMap_shiftVec_apply (jordanPred_injective M) x

theorem jordanModelOf_apply_inl {M : ℕ} (b : HilbertBasis ((Fin M × ℕ) ⊕ ℕ) ℂ H) (i : Fin M)
    (n : ℕ) : jordanModelOf b (b (.inl (i, n))) =
      if h : (i : ℕ) = 0 then 0 else b (.inl (⟨(i : ℕ) - 1, by omega⟩, n)) := by
  rw [jordanModelOf_apply]
  simp only [jordanPred]
  split_ifs <;> rfl

theorem jordanModelOf_apply_inr {M : ℕ} (b : HilbertBasis ((Fin M × ℕ) ⊕ ℕ) ℂ H) (n : ℕ) :
    jordanModelOf b (b (.inr n)) = 0 := by
  rw [jordanModelOf_apply]
  rfl

theorem norm_jordanModelOf_le {M : ℕ} (b : HilbertBasis ((Fin M × ℕ) ⊕ ℕ) ℂ H) :
    ‖jordanModelOf b‖ ≤ 1 :=
  norm_basisMap_shiftVec_le (jordanPred_injective M)

/-- The Jordan model `J_M^{(∞)} ⊕ 0^{(∞)}`: `jordanModelOf b` for a chosen Hilbert basis `b`
indexed by `(Fin M × ℕ) ⊕ ℕ` (such bases exist on every separable infinite-dimensional space;
the junk value `0` is used otherwise). -/
def jordanModel (M : ℕ) : H →L[ℂ] H :=
  haveI := Classical.propDecidable
  if h : Nonempty (HilbertBasis ((Fin M × ℕ) ⊕ ℕ) ℂ H) then jordanModelOf h.some else 0

/-- A separable infinite-dimensional Hilbert space has a Hilbert basis indexed by
`(Fin M × ℕ) ⊕ ℕ`. -/
theorem nonempty_hilbertBasis_jordanIndex [TopologicalSpace.SeparableSpace H]
    (hH : ¬ FiniteDimensional ℂ H) (M : ℕ) :
    Nonempty (HilbertBasis ((Fin M × ℕ) ⊕ ℕ) ℂ H) := by
  obtain ⟨w, b, -⟩ := exists_hilbertBasis ℂ H
  have := countable_of_hilbertBasis b
  have := infinite_of_hilbertBasis hH b
  obtain ⟨_⟩ := nonempty_denumerable w
  obtain ⟨_⟩ := nonempty_denumerable ((Fin M × ℕ) ⊕ ℕ)
  exact ⟨b.reindex ((Denumerable.eqv w).trans (Denumerable.eqv ((Fin M × ℕ) ⊕ ℕ)).symm)⟩

/-- The similarity orbit of `jordanModelOf b` does not depend on the Hilbert basis `b`: it is the
similarity orbit of `jordanModel M`. -/
theorem similarityOrbit_jordanModelOf {M : ℕ} (b : HilbertBasis ((Fin M × ℕ) ⊕ ℕ) ℂ H) :
    similarityOrbit (jordanModelOf b) = similarityOrbit (jordanModel M) := by
  have h : Nonempty (HilbertBasis ((Fin M × ℕ) ⊕ ℕ) ℂ H) := ⟨b⟩
  rw [jordanModel, dite_eq_left h]
  have hconj : jordanModelOf b =
      (hilbertBasisUnitary h.some b).conjStarAlgEquiv (jordanModelOf h.some) :=
    (conjStarAlgEquiv_basisMap_shiftVec h.some b (jordanPred_injective M)).symm
  rw [hconj]
  exact similarityOrbit_eq_of_mem (conjStarAlgEquiv_mem_similarityOrbit _ _)

theorem jordanModel_eq_jordanModelOf [TopologicalSpace.SeparableSpace H]
    (hH : ¬ FiniteDimensional ℂ H) (M : ℕ) :
    ∃ b : HilbertBasis ((Fin M × ℕ) ⊕ ℕ) ℂ H, jordanModel M = jordanModelOf b := by
  have h := nonempty_hilbertBasis_jordanIndex hH M
  exact ⟨h.some, by rw [jordanModel, dite_eq_left h]⟩

/-- The block index types of `J_M^{(∞)} ⊕ 0^{(∞)}`: copies of `ℕ` for the blocks of size `M`
(`inl`) and of size `1` (`inr`). -/
def jordanModelIndex (M : ℕ) (k : Fin M) : Type :=
  {x : ℕ ⊕ ℕ // Sum.elim (fun _ => (k : ℕ) + 1 = M) (fun _ => (k : ℕ) = 0) x}

instance (M : ℕ) (k : Fin M) : Countable (jordanModelIndex M k) := by
  unfold jordanModelIndex
  infer_instance

/-- The Jordan chains of `J_M^{(∞)} ⊕ 0^{(∞)}`, as an equivalence of index types. -/
def jordanModelEquiv {M : ℕ} (hM : 1 ≤ M) :
    (Σ k : Fin M, Fin ((k : ℕ) + 1) × jordanModelIndex M k) ≃ (Fin M × ℕ) ⊕ ℕ where
  toFun x := match x with
    | ⟨k, (i, ⟨.inl n, _⟩)⟩ => .inl (⟨i, by omega⟩, n)
    | ⟨_, (_, ⟨.inr n, _⟩)⟩ => .inr n
  invFun y := match y with
    | .inl (i, n) => ⟨⟨M - 1, by omega⟩, (⟨i, show (i : ℕ) < M - 1 + 1 by omega⟩,
        ⟨.inl n, show M - 1 + 1 = M by omega⟩)⟩
    | .inr n => ⟨⟨0, by omega⟩, (0, ⟨.inr n, rfl⟩)⟩
  left_inv x := by
    obtain ⟨⟨k, hk⟩, i, ⟨x, hx⟩⟩ := x
    rcases x with n | n
    · simp only [Sum.elim_inl] at hx
      subst hx
      rfl
    · simp only [Sum.elim_inr] at hx
      subst hx
      obtain ⟨i, hi⟩ := i
      have hi0 : i = 0 := by simp at hi; omega
      subst hi0
      rfl
  right_inv y := by
    rcases y with ⟨i, n⟩ | n <;> rfl

theorem jordanModelEquiv_inl {M : ℕ} (hM : 1 ≤ M) (k : Fin M) (i : Fin ((k : ℕ) + 1)) (n : ℕ)
    (h : Sum.elim (fun _ => (k : ℕ) + 1 = M) (fun _ => (k : ℕ) = 0) (Sum.inl n : ℕ ⊕ ℕ)) :
    jordanModelEquiv hM ⟨k, (i, ⟨.inl n, h⟩)⟩ =
      .inl ((⟨i, by have := i.2; have := k.2; omega⟩ : Fin M), n) := rfl

theorem jordanModelEquiv_inr {M : ℕ} (hM : 1 ≤ M) (k : Fin M) (i : Fin ((k : ℕ) + 1)) (n : ℕ)
    (h : Sum.elim (fun _ => (k : ℕ) + 1 = M) (fun _ => (k : ℕ) = 0) (Sum.inr n : ℕ ⊕ ℕ)) :
    jordanModelEquiv hM ⟨k, (i, ⟨.inr n, h⟩)⟩ = .inr n := rfl

/-- The Jordan basis of `jordanModelOf b`: blocks of size `M` indexed by `ℕ` and blocks of size
`1` indexed by `ℕ`. -/
def jordanBasisOf {M : ℕ} (hM : 1 ≤ M) (b : HilbertBasis ((Fin M × ℕ) ⊕ ℕ) ℂ H) :
    JordanBasis M (jordanModelOf b) where
  ι := jordanModelIndex M
  countable := inferInstance
  basis := b.reindex (jordanModelEquiv hM).symm
  apply_basis k i a := by
    simp only [HilbertBasis.reindex_apply, Equiv.symm_symm]
    obtain ⟨x, hx⟩ := a
    rcases x with n | n
    · rw [jordanModelEquiv_inl, jordanModelEquiv_inl, jordanModelOf_apply_inl]
      by_cases hi : i = 0
      · have : (i : ℕ) = 0 := by rw [hi]; rfl
        rw [dite_eq_left this, ite_eq_left hi]
      · have : (i : ℕ) ≠ 0 := fun h => hi (Fin.ext h)
        rw [dite_eq_right this, ite_eq_right hi]
        congr 3
        ext
        simp only
        rw [Fin.coe_sub_one, ite_eq_right hi]
    · rw [jordanModelEquiv_inr, jordanModelEquiv_inr, jordanModelOf_apply_inr]
      have hk : (k : ℕ) = 0 := hx
      have hi : i = 0 := Fin.ext (by have := i.2; omega)
      rw [ite_eq_left hi]

theorem isJordanModel_jordanModelOf {M : ℕ} (hM : 1 ≤ M)
    (b : HilbertBasis ((Fin M × ℕ) ⊕ ℕ) ℂ H) : IsJordanModel M (jordanModelOf b) :=
  ⟨jordanBasisOf hM b⟩

/-- On a separable infinite-dimensional Hilbert space, `jordanModel M = J_M^{(∞)} ⊕ 0^{(∞)}` is a
Jordan model with blocks of size at most `M`. -/
theorem isJordanModel_jordanModel [TopologicalSpace.SeparableSpace H]
    (hH : ¬ FiniteDimensional ℂ H) {M : ℕ} (hM : 1 ≤ M) :
    IsJordanModel M (jordanModel (H := H) M) := by
  obtain ⟨b, hb⟩ := jordanModel_eq_jordanModelOf hH M
  rw [hb]
  exact isJordanModel_jordanModelOf hM b

end JordanModel

end TransitiveOperators
