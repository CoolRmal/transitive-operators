module

public import Mathlib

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
  sorry

end TransitiveOperators
