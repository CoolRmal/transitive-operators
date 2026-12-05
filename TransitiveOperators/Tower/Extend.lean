module

public import Mathlib

/-!
# Dense towers and the extension of compatible families

The constructions of the manuscript (§3, §7, §8, §10, §12) produce finite-dimensional spaces
`E 0, E 1, …` with isometric embeddings `J m : E m → E (m + 1)` and identify the union of the
levels with a dense subspace of a Banach space `X`. Here this identification is the data of a
`TowerEmbedding J X`: isometries `ι m : E m → X` with `ι (m + 1) ∘ J m = ι m` and dense union.
The completion is never built; `X` is given (in the applications `X = L^p[0,1]`).

A family of maps `G m : E m → E m` is *compatible from level `N` on* (`IsCompat J N G`) when
`G (m + 1) ∘ J m = J m ∘ G m` for `m ≥ N`. A map `F : X → X` *extends* it (`Extends N G F`) when
`F ∘ ι m = ι m ∘ G m` for `m ≥ N`. This is the manuscript's "iterating `D` extends each stage map
to a map `F̂` on the completion, by compatibility and the common Lipschitz bound":

* a compatible family of `L`-Lipschitz maps has an `L`-Lipschitz extension
  (`exists_lipschitzWith_extends`), and continuous extensions are unique (`Extends.unique`);
* a compatible family of linear maps of norm `≤ C` has an extension in `X →L[ℂ] X` of norm `≤ C`
  (`exists_extendsOp`); extensions of operators respect sums, products, scalars, polynomials and
  inverses.

All levels are indexed absolutely (`G m` acts on `E m`); `N` only marks where compatibility
starts, so no casts between `E (N + k)` and `E m` are needed.
-/

@[expose] public section

noncomputable section

open Filter Topology Polynomial

namespace TransitiveOperators

variable {E : ℕ → Type*} [∀ m, NormedAddCommGroup (E m)] [∀ m, NormedSpace ℂ (E m)]

/-- The iterated embedding `E N → E (N + K)`. -/
def Jpow (J : ∀ m, E m →ₗᵢ[ℂ] E (m + 1)) (N : ℕ) : ∀ K : ℕ, E N →ₗᵢ[ℂ] E (N + K)
  | 0 => LinearIsometry.id
  | K + 1 => (J (N + K)).comp (Jpow J N K)

/-- A family of maps `G m : E m → E m` is compatible with the embeddings from level `N` on. -/
def IsCompat (J : ∀ m, E m →ₗᵢ[ℂ] E (m + 1)) (N : ℕ) (G : ∀ m, E m → E m) : Prop :=
  ∀ m, N ≤ m → ∀ x, G (m + 1) (J m x) = J m (G m x)

/-- An embedding of the tower `(E, J)` into `X` with dense union of the levels. -/
structure TowerEmbedding (J : ∀ m, E m →ₗᵢ[ℂ] E (m + 1)) (X : Type*) [NormedAddCommGroup X]
    [NormedSpace ℂ X] where
  /-- the embedding of level `m` -/
  ι : ∀ m, E m →ₗᵢ[ℂ] X
  ι_J : ∀ m x, ι (m + 1) (J m x) = ι m x
  dense : Dense (⋃ m, Set.range (ι m))

namespace TowerEmbedding

variable {J : ∀ m, E m →ₗᵢ[ℂ] E (m + 1)} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
  (𝔈 : TowerEmbedding J X)

theorem ι_Jpow (N K : ℕ) (x : E N) : 𝔈.ι (N + K) (Jpow J N K x) = 𝔈.ι N x := by
  sorry

theorem range_ι_mono {m n : ℕ} (h : m ≤ n) : Set.range (𝔈.ι m) ⊆ Set.range (𝔈.ι n) := by
  sorry

/-- The levels from `N` on already have dense union. -/
theorem dense_iUnion_ge (N : ℕ) : Dense (⋃ m, ⋃ (_ : N ≤ m), Set.range (𝔈.ι m)) := by
  sorry

/-- `F : X → X` extends the family `G` from level `N` on. -/
def Extends (N : ℕ) (G : ∀ m, E m → E m) (F : X → X) : Prop :=
  ∀ m, N ≤ m → ∀ x, F (𝔈.ι m x) = 𝔈.ι m (G m x)

/-- `B : X →L[ℂ] X` extends the family of operators `A` from level `N` on. -/
def ExtendsOp (N : ℕ) (A : ∀ m, E m →L[ℂ] E m) (B : X →L[ℂ] X) : Prop :=
  ∀ m, N ≤ m → ∀ x, B (𝔈.ι m x) = 𝔈.ι m (A m x)

/-- Two continuous maps agreeing on the levels from `N` on are equal. -/
theorem eq_of_forall_ι {N : ℕ} {F G : X → X} (hF : Continuous F) (hG : Continuous G)
    (h : ∀ m, N ≤ m → ∀ x, F (𝔈.ι m x) = G (𝔈.ι m x)) : F = G := by
  sorry

theorem Extends.unique {N : ℕ} {G : ∀ m, E m → E m} {F₁ F₂ : X → X} (h₁ : 𝔈.Extends N G F₁)
    (h₂ : 𝔈.Extends N G F₂) (hF₁ : Continuous F₁) (hF₂ : Continuous F₂) : F₁ = F₂ := by
  sorry

/-- A compatible family of `L`-Lipschitz maps has an `L`-Lipschitz extension. -/
theorem exists_lipschitzWith_extends [CompleteSpace X] {N : ℕ} {G : ∀ m, E m → E m}
    (hG : IsCompat J N G) {L : NNReal} (hL : ∀ m, N ≤ m → LipschitzWith L (G m)) :
    ∃ F : X → X, LipschitzWith L F ∧ 𝔈.Extends N G F := by
  sorry

theorem ExtendsOp.unique {N : ℕ} {A : ∀ m, E m →L[ℂ] E m} {B₁ B₂ : X →L[ℂ] X}
    (h₁ : 𝔈.ExtendsOp N A B₁) (h₂ : 𝔈.ExtendsOp N A B₂) : B₁ = B₂ := by
  sorry

theorem ExtendsOp.mono {N N' : ℕ} {A : ∀ m, E m →L[ℂ] E m} {B : X →L[ℂ] X}
    (h : 𝔈.ExtendsOp N A B) (hN : N ≤ N') : 𝔈.ExtendsOp N' A B :=
  fun m hm x => h m (hN.trans hm) x

/-- Only the levels from `N` on matter. -/
theorem ExtendsOp.congr {N : ℕ} {A A' : ∀ m, E m →L[ℂ] E m} {B : X →L[ℂ] X}
    (h : 𝔈.ExtendsOp N A B) (hA : ∀ m, N ≤ m → A' m = A m) : 𝔈.ExtendsOp N A' B := by
  sorry

/-- A compatible family of operators of norm at most `C` has an extension of norm at most `C`. -/
theorem exists_extendsOp [CompleteSpace X] {N : ℕ} {A : ∀ m, E m →L[ℂ] E m}
    (hA : IsCompat J N fun m => A m) {C : ℝ} (hC : ∀ m, N ≤ m → ‖A m‖ ≤ C) :
    ∃ B : X →L[ℂ] X, 𝔈.ExtendsOp N A B := by
  sorry

theorem ExtendsOp.norm_le {N : ℕ} {A : ∀ m, E m →L[ℂ] E m} {B : X →L[ℂ] X}
    (h : 𝔈.ExtendsOp N A B) {C : ℝ} (hC : ∀ m, N ≤ m → ‖A m‖ ≤ C) : ‖B‖ ≤ C := by
  sorry

theorem extendsOp_one (N : ℕ) : 𝔈.ExtendsOp N (fun _ => 1) 1 := by
  sorry

theorem ExtendsOp.add {N : ℕ} {A A' : ∀ m, E m →L[ℂ] E m} {B B' : X →L[ℂ] X}
    (h : 𝔈.ExtendsOp N A B) (h' : 𝔈.ExtendsOp N A' B') :
    𝔈.ExtendsOp N (fun m => A m + A' m) (B + B') := by
  sorry

theorem ExtendsOp.sub {N : ℕ} {A A' : ∀ m, E m →L[ℂ] E m} {B B' : X →L[ℂ] X}
    (h : 𝔈.ExtendsOp N A B) (h' : 𝔈.ExtendsOp N A' B') :
    𝔈.ExtendsOp N (fun m => A m - A' m) (B - B') := by
  sorry

theorem ExtendsOp.smul {N : ℕ} {A : ∀ m, E m →L[ℂ] E m} {B : X →L[ℂ] X}
    (h : 𝔈.ExtendsOp N A B) (c : ℂ) : 𝔈.ExtendsOp N (fun m => c • A m) (c • B) := by
  sorry

theorem ExtendsOp.mul {N : ℕ} {A A' : ∀ m, E m →L[ℂ] E m} {B B' : X →L[ℂ] X}
    (h : 𝔈.ExtendsOp N A B) (h' : 𝔈.ExtendsOp N A' B') :
    𝔈.ExtendsOp N (fun m => A m * A' m) (B * B') := by
  sorry

theorem ExtendsOp.algebraMap (N : ℕ) (c : ℂ) :
    𝔈.ExtendsOp N (fun m => algebraMap ℂ (E m →L[ℂ] E m) c) (algebraMap ℂ (X →L[ℂ] X) c) := by
  sorry

theorem ExtendsOp.aeval {N : ℕ} {A : ∀ m, E m →L[ℂ] E m} {B : X →L[ℂ] X}
    (h : 𝔈.ExtendsOp N A B) (f : ℂ[X]) :
    𝔈.ExtendsOp N (fun m => aeval (A m) f) (aeval B f) := by
  sorry

/-- If every `A m` (`m ≥ N`) is invertible with inverse of norm at most `C`, an extension of `A`
is invertible with inverse of norm at most `C`, and its inverse extends the inverses. -/
theorem ExtendsOp.isUnit [CompleteSpace X] {N : ℕ} {A : ∀ m, E m →L[ℂ] E m} {B : X →L[ℂ] X}
    (h : 𝔈.ExtendsOp N A B) (hcompat : IsCompat J N fun m => A m)
    (hA : ∀ m, N ≤ m → IsUnit (A m)) {C : ℝ} (hC : ∀ m, N ≤ m → ‖Ring.inverse (A m)‖ ≤ C) :
    IsUnit B ∧ ‖Ring.inverse B‖ ≤ C ∧ 𝔈.ExtendsOp N (fun m => Ring.inverse (A m)) (Ring.inverse B) := by
  sorry

end TowerEmbedding

end TransitiveOperators
