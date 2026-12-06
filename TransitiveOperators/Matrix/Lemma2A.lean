module

public import Mathlib
public import TransitiveOperators.Matrix.FourLists

/-!
# Lemma 2A: separating two polynomial actions in one cyclic nilpotent matrix

Section 2 of the manuscript. The coordinates of the enlarged space are `Fin 4 × Fin L`
(four *lists* of length `L`). A nilpotent `t` on `d ≤ L / 2` coordinates sits on the first `d`
places of list `0` (the *first slot*) and on the last `d` places of list `2` (the *last slot*);
nilpotents `V₁`, `V₂` act on lists `1` and `3`; everything else is a zero slot. Lemma 2A gives
cyclic nilpotents `S` arbitrarily close to this block matrix such that

* prescribed pairs `(p(t), q(t))`, `p(0) = q(0) = 0`, are approximated by polynomials in `S`
  acting as `p(t)` on the first slot, `q(t)` on the last slot and `0` elsewhere (in particular
  with zero action on lists `1`, `3`);
* from any vector with nonzero first-slot part, every vector of the last slot is reached by a
  polynomial in `S` without constant term.

All statements are topological (the entrywise topology on matrices), hence independent of the
norms used later.

The proof applies the *binary operation* of the manuscript twice: for strictly lower triangular
nilpotent `C₁, C₂`, fill the zero subdiagonal entries of `C₁` and `-C₂` with tiny nonzero numbers
to get cyclic nilpotents `A`, `B`, take a lower triangular `C` with `B = C A C⁻¹`, and put
`S₀ = !![A, τ C⁻¹; τ C A, -B]`, `Y = diag(A, B)`. In the interleaved order `g₁, f₁, g₂, f₂, …`
of the second and first lists `S₀` is strictly lower triangular with nonzero subdiagonal, hence
cyclic; `Y` commutes with `S₀`, hence `Y = g(S₀)` with `g(0) = 0`; and as `τ → 0` and the fill
tends to `0`, `p((S₀+Y)/2) + q((S₀-Y)/2) → diag(p(C₁), q(C₂))`. First apply it to the pairs
`(t ⊕ 0, V₁)` and `(0 ⊕ t, V₂)`, then to the two results.

In the formal proof `t`, `V₁`, `V₂` are first conjugated to strictly lower triangular form
(`exists_conj_strictLower`); the two rounds of the binary operation are `binop₂`, in the
interleaved order `listEquiv` of the four lists, in which the first slot comes before the last
slot; `listConj` changes coordinates back to the lists and undoes the conjugations.
-/

@[expose] public section

noncomputable section

open Polynomial Filter Topology Matrix

namespace TransitiveOperators

/-- A square matrix is a *cyclic nilpotent* when it is nilpotent and has a cyclic vector. -/
def IsCyclicNilpotent {ι : Type*} [Fintype ι] [DecidableEq ι] (S : Matrix ι ι ℂ) : Prop :=
  IsNilpotent S ∧ ∃ e : ι → ℂ, Submodule.span ℂ (Set.range fun k : ℕ => (S ^ k) *ᵥ e) = ⊤

/-- The matrix acting as `A` on the coordinates in the image of `f` and as zero elsewhere. -/
def placeMat {ι κ : Type*} [Fintype κ] [DecidableEq ι] (f : κ ↪ ι) (A : Matrix κ κ ℂ) :
    Matrix ι ι ℂ :=
  fun i j => ∑ k, ∑ l, if f k = i ∧ f l = j then A k l else 0

/-- The vector equal to `w` on the coordinates in the image of `f` and zero elsewhere. -/
def placeVec {ι κ : Type*} [Fintype κ] [DecidableEq ι] (f : κ ↪ ι) (w : κ → ℂ) : ι → ℂ :=
  fun i => ∑ k, if f k = i then w k else 0

/-- The first slot: the first `d` places of list `0`. -/
def slotFirst {d L : ℕ} (h : 2 * d ≤ L) : Fin d ↪ Fin 4 × Fin L where
  toFun j := (0, ⟨j, by omega⟩)
  inj' := by
    intro i j hij
    simp only [Prod.mk.injEq, Fin.mk.injEq, true_and] at hij
    exact Fin.ext hij

/-- The last slot: the last `d` places of list `2`. -/
def slotLast {d L : ℕ} (h : 2 * d ≤ L) : Fin d ↪ Fin 4 × Fin L where
  toFun j := (2, ⟨L - d + j, by omega⟩)
  inj' := by
    intro i j hij
    simp only [Prod.mk.injEq, Fin.mk.injEq, true_and] at hij
    exact Fin.ext (by omega)

/-- List `k` as a whole. -/
def slotList (L : ℕ) (k : Fin 4) : Fin L ↪ Fin 4 × Fin L where
  toFun j := (k, j)
  inj' := fun _ _ h => (Prod.mk.inj h).2

/-- The block matrix `t` on both outer slots, `V₁` on list `1`, `V₂` on list `3`. -/
def slotBlocks {d L : ℕ} (h : 2 * d ≤ L) (t : Matrix (Fin d) (Fin d) ℂ)
    (V₁ V₂ : Matrix (Fin L) (Fin L) ℂ) : Matrix (Fin 4 × Fin L) (Fin 4 × Fin L) ℂ :=
  placeMat (slotFirst h) t + placeMat (slotList L 1) V₁ + placeMat (slotLast h) t +
    placeMat (slotList L 3) V₂

/-- The target of a lift: `P` on the first slot, `Q` on the last slot, zero elsewhere. -/
def slotTarget {d L : ℕ} (h : 2 * d ≤ L) (P Q : Matrix (Fin d) (Fin d) ℂ) :
    Matrix (Fin 4 × Fin L) (Fin 4 × Fin L) ℂ :=
  placeMat (slotFirst h) P + placeMat (slotLast h) Q

/-! ### Placements as products with embedding matrices -/

theorem placeMat_eq_embMat {ι κ : Type*} [Fintype κ] [DecidableEq ι] (f : κ ↪ ι)
    (A : Matrix κ κ ℂ) : placeMat f A = embMat f * A * (embMat f)ᵀ := by
  ext i j
  rw [embMat_conj_apply]
  rfl

theorem placeVec_eq_embMat {ι κ : Type*} [Fintype κ] [DecidableEq ι] (f : κ ↪ ι)
    (w : κ → ℂ) : placeVec f w = embMat f *ᵥ w := by
  ext i
  rw [embMat_mulVec_apply]
  rfl

theorem placeMat_trans {ι κ ν : Type*} [Fintype κ] [Fintype ν] [DecidableEq ι] [DecidableEq ν]
    (f : κ ↪ ν) (g : ν ↪ ι) (A : Matrix κ κ ℂ) :
    placeMat g (placeMat f A) = placeMat (f.trans g) A := by
  rw [placeMat_eq_embMat, placeMat_eq_embMat, placeMat_eq_embMat, embMat_trans, transpose_mul]
  simp only [Matrix.mul_assoc]

theorem placeMat_zero {ι κ : Type*} [Fintype κ] [DecidableEq ι] (f : κ ↪ ι) :
    placeMat f (0 : Matrix κ κ ℂ) = 0 := by
  rw [placeMat_eq_embMat, Matrix.mul_zero, Matrix.zero_mul]

theorem placeMat_slotList_apply {L : ℕ} (m k l : Fin 4) (A : Matrix (Fin L) (Fin L) ℂ)
    (i j : Fin L) :
    placeMat (slotList L m) A (k, i) (l, j) = if m = k ∧ m = l then A i j else 0 := by
  show (∑ a, ∑ b, if (m, a) = (k, i) ∧ (m, b) = (l, j) then A a b else 0) = _
  rw [Finset.sum_eq_single i, Finset.sum_eq_single j]
  · simp
  · intro b _ hb
    simp [hb]
  · simp
  · intro a _ ha
    exact Finset.sum_eq_zero fun b _ => by simp [ha]
  · simp

/-- The block diagonal matrices of `FourLists` are the sums of placements on the four lists. -/
theorem diag4_eq_placeMat {L : ℕ} (A B C D : Matrix (Fin L) (Fin L) ℂ) :
    diag4 ![A, B, C, D] = placeMat (slotList L 0) A + placeMat (slotList L 1) B +
      placeMat (slotList L 2) C + placeMat (slotList L 3) D := by
  ext ⟨k, i⟩ ⟨l, j⟩
  simp only [Matrix.add_apply, placeMat_slotList_apply, diag4_apply]
  fin_cases k <;> fin_cases l <;> simp

theorem headEmb_trans_slotList {d L : ℕ} (h : 2 * d ≤ L) (hdL : d ≤ L) :
    (headEmb hdL).trans (slotList L 0) = slotFirst h :=
  Function.Embedding.ext fun _ => rfl

theorem tailEmb_trans_slotList {d L : ℕ} (h : 2 * d ≤ L) (hdL : d ≤ L) :
    (tailEmb hdL).trans (slotList L 2) = slotLast h :=
  Function.Embedding.ext fun _ => rfl

theorem slotBlocks_eq_diag4 {d L : ℕ} (h : 2 * d ≤ L) (hdL : d ≤ L)
    (t : Matrix (Fin d) (Fin d) ℂ) (V₁ V₂ : Matrix (Fin L) (Fin L) ℂ) :
    slotBlocks h t V₁ V₂ =
      diag4 ![placeMat (headEmb hdL) t, V₁, placeMat (tailEmb hdL) t, V₂] := by
  rw [slotBlocks, diag4_eq_placeMat, placeMat_trans, placeMat_trans,
    headEmb_trans_slotList h hdL, tailEmb_trans_slotList h hdL]

theorem slotTarget_eq_diag4 {d L : ℕ} (h : 2 * d ≤ L) (hdL : d ≤ L)
    (P Q : Matrix (Fin d) (Fin d) ℂ) :
    slotTarget h P Q = diag4 ![placeMat (headEmb hdL) P, 0, placeMat (tailEmb hdL) Q, 0] := by
  rw [slotTarget, diag4_eq_placeMat, placeMat_trans, placeMat_trans,
    headEmb_trans_slotList h hdL, tailEmb_trans_slotList h hdL]
  simp only [placeMat_zero, add_zero]

theorem placeVec_slotLast_apply_two {d L : ℕ} (h : 2 * d ≤ L) (hdL : d ≤ L) (w : Fin d → ℂ) :
    (fun j => placeVec (slotLast h) w (2, j)) = embMat (tailEmb hdL) *ᵥ w := by
  ext j
  rw [embMat_mulVec_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  show (if ((2 : Fin 4), tailEmb hdL a) = (2, j) then w a else 0) = _
  simp

theorem placeVec_slotLast_apply_of_ne {d L : ℕ} (h : 2 * d ≤ L) (w : Fin d → ℂ) {k : Fin 4}
    (hk : k ≠ 2) : (fun j => placeVec (slotLast h) w (k, j)) = 0 := by
  ext j
  refine Finset.sum_eq_zero fun a _ => ?_
  rw [ite_eq_right_iff]
  intro hak
  exact absurd (congrArg Prod.fst hak).symm hk

/-- **Lemma 2A** with the range structure of the construction: in addition, a vector with
nonzero first slot is not in the range of `S ^ (4 d)`, and every vector of the last slot lies in
the range of `S ^ (4 (L - d))`. In the interleaved order `listEquiv` the cyclic nilpotent is
`ShiftLike`, so the range of its `k`-th power consists of the vectors vanishing at the positions
`< k`; the first slot occupies positions `< 4 d`, the last slot positions `≥ 4 (L - d) + 2`, and
the block conjugations preserve these position sets. -/
theorem lemma2A_ranges {d L : ℕ} (h : 2 * d ≤ L) (t : Matrix (Fin d) (Fin d) ℂ)
    (ht : IsNilpotent t) (V₁ V₂ : Matrix (Fin L) (Fin L) ℂ) (hV₁ : IsNilpotent V₁)
    (hV₂ : IsNilpotent V₂) (pairs : Finset (ℂ[X] × ℂ[X]))
    (hpairs : ∀ pq ∈ pairs, pq.1.coeff 0 = 0 ∧ pq.2.coeff 0 = 0)
    (N : Set (Matrix (Fin 4 × Fin L) (Fin 4 × Fin L) ℂ)) (hN : N ∈ 𝓝 (slotBlocks h t V₁ V₂))
    (G : ℂ[X] × ℂ[X] → Set (Matrix (Fin 4 × Fin L) (Fin 4 × Fin L) ℂ))
    (hG : ∀ pq ∈ pairs, G pq ∈ 𝓝 (slotTarget h (aeval t pq.1) (aeval t pq.2))) :
    ∃ S ∈ N, IsCyclicNilpotent S ∧
      (∀ pq ∈ pairs, ∃ f : ℂ[X], f.coeff 0 = 0 ∧ aeval S f ∈ G pq) ∧
      (∀ z : Fin 4 × Fin L → ℂ, (∃ j, z (slotFirst h j) ≠ 0) →
        ∀ w : Fin d → ℂ, ∃ f : ℂ[X], f.coeff 0 = 0 ∧ aeval S f *ᵥ z = placeVec (slotLast h) w) ∧
      (∀ z : Fin 4 × Fin L → ℂ, (∃ j, z (slotFirst h j) ≠ 0) →
        z ∉ LinearMap.range (Matrix.mulVecLin (S ^ (4 * d)))) ∧
      ∀ w : Fin d → ℂ,
        placeVec (slotLast h) w ∈ LinearMap.range (Matrix.mulVecLin (S ^ (4 * (L - d)))) := by
  have hdL : d ≤ L := by omega
  -- strictly lower triangular forms of `t`, `V₁`, `V₂`
  obtain ⟨P, P', hP'P, hPP', ht'⟩ := exists_conj_strictLower t ht
  obtain ⟨Q₁, Q₁', hQ₁'Q₁, hQ₁Q₁', hV₁'⟩ := exists_conj_strictLower V₁ hV₁
  obtain ⟨Q₂, Q₂', hQ₂'Q₂, hQ₂Q₂', hV₂'⟩ := exists_conj_strictLower V₂ hV₂
  have hconj : ∀ {m : ℕ} {Q Q' M : Matrix (Fin m) (Fin m) ℂ}, Q * Q' = 1 →
      Q * (Q' * M * Q) * Q' = M := fun {m Q Q' M} hQ => by
    rw [show Q * (Q' * M * Q) * Q' = Q * Q' * M * (Q * Q') by simp only [Matrix.mul_assoc], hQ,
      Matrix.one_mul, Matrix.mul_one]
  -- the triangular form of `t` on the first and on the last places of a list
  obtain ⟨T₀, hT₀⟩ : ∃ T, T = embMat (headEmb hdL) * (P' * t * P) * (embMat (headEmb hdL))ᵀ :=
    ⟨_, rfl⟩
  obtain ⟨T₂, hT₂⟩ : ∃ T, T = embMat (tailEmb hdL) * (P' * t * P) * (embMat (tailEmb hdL))ᵀ :=
    ⟨_, rfl⟩
  have hT₀l : StrictLower T₀ := by
    rw [hT₀]
    exact ht'.embMat_conj _ fun a b hab => hab
  have hT₂l : StrictLower T₂ := by
    rw [hT₂]
    exact ht'.embMat_conj _ fun a b hab => by simp only [tailEmb_val]; omega
  -- the change of coordinates from the interleaved order back to the four lists
  obtain ⟨W, hW⟩ : ∃ W, W =
      listConj ![slotConj (headEmb hdL) P, Q₁, slotConj (tailEmb hdL) P, Q₂] :=
    ⟨_, rfl⟩
  obtain ⟨W', hW'⟩ : ∃ W', W' =
      listConj' ![slotConj (headEmb hdL) P', Q₁', slotConj (tailEmb hdL) P', Q₂'] :=
    ⟨_, rfl⟩
  have hW₁ : W' * W = 1 := by
    rw [hW, hW']
    exact listConj'_mul_listConj (by rw [slotConj_mul_slotConj, hP'P, slotConj_one]) hQ₁'Q₁
      (by rw [slotConj_mul_slotConj, hP'P, slotConj_one]) hQ₂'Q₂
  have hW₂ : W * W' = 1 := by
    rw [hW, hW']
    exact listConj_mul_listConj' (by rw [slotConj_mul_slotConj, hPP', slotConj_one]) hQ₁Q₁'
      (by rw [slotConj_mul_slotConj, hPP', slotConj_one]) hQ₂Q₂'
  -- the base point and the targets, in the interleaved order
  have hbase : W * ilv (ilv T₀ (Q₁' * V₁ * Q₁)) (ilv T₂ (Q₂' * V₂ * Q₂)) * W' =
      slotBlocks h t V₁ V₂ := by
    rw [hW, hW', listConj_mul_ilv_mul, slotBlocks_eq_diag4 h hdL, hT₀, hT₂,
      slotConj_conj_embMat, slotConj_conj_embMat, hconj hPP', hconj hQ₁Q₁', hconj hQ₂Q₂',
      placeMat_eq_embMat, placeMat_eq_embMat]
  have htarget : ∀ pq ∈ pairs, W * ilv (ilv (aeval T₀ pq.1) 0) (ilv (aeval T₂ pq.2) 0) * W' =
      slotTarget h (aeval t pq.1) (aeval t pq.2) := by
    intro pq hpq
    rw [hW, hW', listConj_mul_ilv_mul, slotTarget_eq_diag4 h hdL, hT₀, hT₂,
      aeval_embMat_conj _ _ (hpairs pq hpq).1, aeval_embMat_conj _ _ (hpairs pq hpq).2,
      slotConj_conj_embMat, slotConj_conj_embMat, ← aeval_conj hP'P hPP',
      ← aeval_conj hP'P hPP', hconj hPP', placeMat_eq_embMat, placeMat_eq_embMat]
    simp only [Matrix.mul_zero, Matrix.zero_mul]
  -- two rounds of the binary operation, pulled back along the change of coordinates
  have hΨ : Continuous fun X : Matrix (Fin (2 * (2 * L))) (Fin (2 * (2 * L))) ℂ => W * X * W' :=
    (continuous_const.matrix_mul continuous_id).matrix_mul continuous_const
  obtain ⟨S, hSN, hS, hSG⟩ := binop₂ hT₀l hV₁' hT₂l hV₂' (fun i : pairs => i.1.1)
    (fun i => i.1.2) (fun i => (hpairs _ i.2).1) (fun i => (hpairs _ i.2).2)
    (hΨ.continuousAt.preimage_mem_nhds (by simpa only [hbase] using hN))
    (G := fun i : pairs => (fun X => W * X * W') ⁻¹' G i.1)
    fun i => hΨ.continuousAt.preimage_mem_nhds (by simpa only [htarget _ i.2] using hG _ i.2)
  -- in the interleaved order the first slot lies before the position `4 d`
  have hfirst : ∀ z : Fin 4 × Fin L → ℂ, (∃ j, z (slotFirst h j) ≠ 0) →
      ∃ j : Fin (2 * (2 * L)), (j : ℕ) < 4 * d ∧ (W' *ᵥ z) j ≠ 0 := by
    rintro z ⟨j₀, hj₀⟩
    have hne : P' *ᵥ (fun j => z (slotFirst h j)) ≠ 0 := by
      intro h0
      apply hj₀
      have h1 := congrArg (P *ᵥ ·) h0
      simp only [Matrix.mulVec_mulVec, hPP', Matrix.one_mulVec, Matrix.mulVec_zero] at h1
      exact congrFun h1 j₀
    obtain ⟨j₁, hj₁⟩ := Function.ne_iff.1 hne
    refine ⟨listEquiv L (0, headEmb hdL j₁), ?_, ?_⟩
    · rw [listEquiv_zero_val, headEmb_val]
      omega
    · rw [hW', listConj'_mulVec_apply, Matrix.cons_val_zero, slotConj_mulVec_apply_self]
      exact hj₁
  -- and the last slot after the position `4 (L - d)`
  have hlast : ∀ w : Fin d → ℂ, ∀ j : Fin (2 * (2 * L)), (j : ℕ) < 4 * (L - d) →
      (W' *ᵥ placeVec (slotLast h) w) j = 0 := by
    intro w j hj
    obtain ⟨⟨k, i⟩, rfl⟩ := (listEquiv L).surjective j
    rw [hW', listConj'_mulVec_apply]
    by_cases hk : k = 2
    · subst hk
      rw [listEquiv_two_val] at hj
      rw [placeVec_slotLast_apply_two h hdL]
      show (slotConj (tailEmb hdL) P' *ᵥ (embMat (tailEmb hdL) *ᵥ w)) i = 0
      rw [slotConj_mulVec_embMat_mulVec]
      refine embMat_mulVec_apply_of_forall_ne _ _ fun a ha => ?_
      have hai := congrArg Fin.val ha
      rw [tailEmb_val] at hai
      omega
    · rw [placeVec_slotLast_apply_of_ne h w hk, Matrix.mulVec_zero, Pi.zero_apply]
  refine ⟨W * S * W', hSN, ⟨isNilpotent_conj hW₁ hW₂ hS.strictLower.isNilpotent, W *ᵥ e0 _,
    span_range_pow_mulVec_eq_top (exists_aeval_conj_mulVec hW₁ hW₂ hS.exists_aeval_mulVec_e0)⟩,
    fun pq hpq => ?_, fun z hz w => ?_, fun z hz hmem => ?_,
    fun w => (mem_range_conj_pow_iff hW₁ hW₂ S _ _).2 (hS.mem_range_pow (hlast w))⟩
  · -- the lifts of the pairs
    obtain ⟨f, hf0, hf⟩ := hSG ⟨pq, hpq⟩
    refine ⟨f, hf0, ?_⟩
    rw [aeval_conj hW₁ hW₂]
    exact hf
  · -- reachability from the first slot to the last slot
    obtain ⟨f, hf0, hf⟩ := hS.exists_poly_of_lt (hfirst z hz) fun j hj => hlast w j (by omega)
    exact ⟨f, hf0, aeval_conj_mulVec_eq hW₁ hW₂ hf⟩
  · -- a vector with nonzero first slot is not in the range of `S ^ (4 d)`
    obtain ⟨j, hj, hne⟩ := hfirst z hz
    obtain ⟨u, hu⟩ := LinearMap.mem_range.1 ((mem_range_conj_pow_iff hW₁ hW₂ S _ _).1 hmem)
    rw [Matrix.mulVecLin_apply] at hu
    refine hne ?_
    rw [← hu]
    exact hS.strictLower.pow_mulVec_eq_zero (a := 0) (fun _ h => absurd h (Nat.not_lt_zero _))
      _ j (by omega)

/-- **Lemma 2A** of the manuscript. -/
theorem lemma2A {d L : ℕ} (h : 2 * d ≤ L) (t : Matrix (Fin d) (Fin d) ℂ) (ht : IsNilpotent t)
    (V₁ V₂ : Matrix (Fin L) (Fin L) ℂ) (hV₁ : IsNilpotent V₁) (hV₂ : IsNilpotent V₂)
    (pairs : Finset (ℂ[X] × ℂ[X])) (hpairs : ∀ pq ∈ pairs, pq.1.coeff 0 = 0 ∧ pq.2.coeff 0 = 0)
    (N : Set (Matrix (Fin 4 × Fin L) (Fin 4 × Fin L) ℂ)) (hN : N ∈ 𝓝 (slotBlocks h t V₁ V₂))
    (G : ℂ[X] × ℂ[X] → Set (Matrix (Fin 4 × Fin L) (Fin 4 × Fin L) ℂ))
    (hG : ∀ pq ∈ pairs, G pq ∈ 𝓝 (slotTarget h (aeval t pq.1) (aeval t pq.2))) :
    ∃ S ∈ N, IsCyclicNilpotent S ∧
      (∀ pq ∈ pairs, ∃ f : ℂ[X], f.coeff 0 = 0 ∧ aeval S f ∈ G pq) ∧
      ∀ z : Fin 4 × Fin L → ℂ, (∃ j, z (slotFirst h j) ≠ 0) →
        ∀ w : Fin d → ℂ, ∃ f : ℂ[X], f.coeff 0 = 0 ∧ aeval S f *ᵥ z = placeVec (slotLast h) w := by
  obtain ⟨S, hSN, hS, hlift, hreach, -⟩ :=
    lemma2A_ranges h t ht V₁ V₂ hV₁ hV₂ pairs hpairs N hN G hG
  exact ⟨S, hSN, hS, hlift, hreach⟩

end TransitiveOperators
