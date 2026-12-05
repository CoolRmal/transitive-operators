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

/-- Compatibility iterates along `Jpow`. -/
theorem IsCompat.apply_Jpow {J : ∀ m, E m →ₗᵢ[ℂ] E (m + 1)} {N : ℕ} {G : ∀ m, E m → E m}
    (hG : IsCompat J N G) {m : ℕ} (hm : N ≤ m) (K : ℕ) (x : E m) :
    G (m + K) (Jpow J m K x) = Jpow J m K (G m x) := by
  induction K with
  | zero => rfl
  | succ K ih =>
    change G (m + K + 1) (J (m + K) (Jpow J m K x)) = J (m + K) (Jpow J m K (G m x))
    rw [hG (m + K) (hm.trans (Nat.le_add_right m K)), ih]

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
  induction K with
  | zero => rfl
  | succ K ih =>
    change 𝔈.ι (N + K + 1) (J (N + K) (Jpow J N K x)) = 𝔈.ι N x
    rw [𝔈.ι_J, ih]

theorem range_ι_mono {m n : ℕ} (h : m ≤ n) : Set.range (𝔈.ι m) ⊆ Set.range (𝔈.ι n) := by
  obtain ⟨K, rfl⟩ := Nat.exists_eq_add_of_le h
  rintro _ ⟨x, rfl⟩
  exact ⟨Jpow J m K x, 𝔈.ι_Jpow m K x⟩

/-- The levels from `N` on already have dense union. -/
theorem dense_iUnion_ge (N : ℕ) : Dense (⋃ m, ⋃ (_ : N ≤ m), Set.range (𝔈.ι m)) := by
  refine 𝔈.dense.mono (Set.iUnion_subset fun m y hy => ?_)
  exact Set.mem_iUnion₂.2 ⟨m + N, Nat.le_add_left N m, 𝔈.range_ι_mono (Nat.le_add_right m N) hy⟩

/-- Two points of the union of the levels lie in a common level `n ≥ N`. -/
theorem exists_common_level (N : ℕ) {a b : X} (ha : a ∈ ⋃ m, Set.range (𝔈.ι m))
    (hb : b ∈ ⋃ m, Set.range (𝔈.ι m)) :
    ∃ n, N ≤ n ∧ ∃ x y, 𝔈.ι n x = a ∧ 𝔈.ι n y = b := by
  obtain ⟨m, hm⟩ := Set.mem_iUnion.1 ha
  obtain ⟨m', hm'⟩ := Set.mem_iUnion.1 hb
  obtain ⟨x, hx⟩ := 𝔈.range_ι_mono (le_max_of_le_right (le_max_left m m')) hm
  obtain ⟨y, hy⟩ := 𝔈.range_ι_mono (le_max_of_le_right (le_max_right m m')) hm'
  exact ⟨max N (max m m'), le_max_left _ _, x, y, hx, hy⟩

/-- A closed property of points holding on the levels from `N` on holds everywhere. -/
theorem forall_of_forall_ι {N : ℕ} {P : X → Prop} (hP : IsClosed {a | P a})
    (h : ∀ m, N ≤ m → ∀ x, P (𝔈.ι m x)) (a : X) : P a := by
  refine isClosed_property 𝔈.dense.denseRange_subtypeVal hP (fun s => ?_) a
  obtain ⟨n, hn, x, -, hx, -⟩ := 𝔈.exists_common_level N s.2 s.2
  rw [← hx]
  exact h n hn x

/-- A closed property of pairs of points holding on the levels from `N` on holds everywhere. -/
theorem forall₂_of_forall_ι {N : ℕ} {P : X → X → Prop} (hP : IsClosed {q : X × X | P q.1 q.2})
    (h : ∀ m, N ≤ m → ∀ x y, P (𝔈.ι m x) (𝔈.ι m y)) (a b : X) : P a b := by
  refine isClosed_property2 𝔈.dense.denseRange_subtypeVal hP (fun s t => ?_) a b
  obtain ⟨n, hn, x, y, hx, hy⟩ := 𝔈.exists_common_level N s.2 t.2
  rw [← hx, ← hy]
  exact h n hn x y

/-- `F : X → X` extends the family `G` from level `N` on. -/
def Extends (N : ℕ) (G : ∀ m, E m → E m) (F : X → X) : Prop :=
  ∀ m, N ≤ m → ∀ x, F (𝔈.ι m x) = 𝔈.ι m (G m x)

/-- `B : X →L[ℂ] X` extends the family of operators `A` from level `N` on. -/
def ExtendsOp (N : ℕ) (A : ∀ m, E m →L[ℂ] E m) (B : X →L[ℂ] X) : Prop :=
  ∀ m, N ≤ m → ∀ x, B (𝔈.ι m x) = 𝔈.ι m (A m x)

/-- Two continuous maps agreeing on the levels from `N` on are equal. -/
theorem eq_of_forall_ι {N : ℕ} {F G : X → X} (hF : Continuous F) (hG : Continuous G)
    (h : ∀ m, N ≤ m → ∀ x, F (𝔈.ι m x) = G (𝔈.ι m x)) : F = G :=
  funext <| 𝔈.forall_of_forall_ι (isClosed_eq hF hG) h

theorem Extends.unique {N : ℕ} {G : ∀ m, E m → E m} {F₁ F₂ : X → X} (h₁ : 𝔈.Extends N G F₁)
    (h₂ : 𝔈.Extends N G F₂) (hF₁ : Continuous F₁) (hF₂ : Continuous F₂) : F₁ = F₂ :=
  𝔈.eq_of_forall_ι hF₁ hF₂ fun m hm x => (h₁ m hm x).trans (h₂ m hm x).symm

/-- The value of an extension at a point of the levels does not depend on the chosen level. -/
theorem ι_apply_eq_of_ι_eq {N : ℕ} {G : ∀ m, E m → E m} (hG : IsCompat J N G) {m m' : ℕ}
    (hm : N ≤ m) (hm' : N ≤ m') {x : E m} {x' : E m'} (h : 𝔈.ι m x = 𝔈.ι m' x') :
    𝔈.ι m (G m x) = 𝔈.ι m' (G m' x') := by
  wlog hmm' : m ≤ m' generalizing m m'
  · exact (this hm' hm h.symm (le_of_not_ge hmm')).symm
  obtain ⟨K, rfl⟩ := Nat.exists_eq_add_of_le hmm'
  obtain rfl : x' = Jpow J m K x :=
    (𝔈.ι (m + K)).injective (h.symm.trans (𝔈.ι_Jpow m K x).symm)
  rw [hG.apply_Jpow hm, 𝔈.ι_Jpow]

/-- A compatible family of `L`-Lipschitz maps has an `L`-Lipschitz extension. -/
theorem exists_lipschitzWith_extends [CompleteSpace X] {N : ℕ} {G : ∀ m, E m → E m}
    (hG : IsCompat J N G) {L : NNReal} (hL : ∀ m, N ≤ m → LipschitzWith L (G m)) :
    ∃ F : X → X, LipschitzWith L F ∧ 𝔈.Extends N G F := by
  set D : Set X := ⋃ m, Set.range (𝔈.ι m)
  -- the map on the dense set `D`, through a choice of a level `≥ N` for each point
  have hrep (s : D) : ∃ m, N ≤ m ∧ ∃ x, 𝔈.ι m x = s := by
    obtain ⟨n, hn, x, -, hx, -⟩ := 𝔈.exists_common_level N s.2 s.2
    exact ⟨n, hn, x, hx⟩
  choose lv hlv vec hvec using hrep
  let g : D → X := fun s => 𝔈.ι (lv s) (G (lv s) (vec s))
  have hg (s : D) {m : ℕ} (hm : N ≤ m) {x : E m} (hx : 𝔈.ι m x = s) : g s = 𝔈.ι m (G m x) :=
    𝔈.ι_apply_eq_of_ι_eq hG (hlv s) hm ((hvec s).trans hx.symm)
  have hgL : LipschitzWith L g := by
    refine LipschitzWith.of_dist_le_mul fun s t => ?_
    obtain ⟨n, hn, x, y, hx, hy⟩ := 𝔈.exists_common_level N s.2 t.2
    rw [hg s hn hx, hg t hn hy, Subtype.dist_eq, ← hx, ← hy, LinearIsometry.dist_map,
      LinearIsometry.dist_map]
    exact (hL n hn).dist_le_mul x y
  -- its extension by continuity
  have hd : DenseRange ((↑) : D → X) := 𝔈.dense.denseRange_subtypeVal
  have hui : IsUniformInducing ((↑) : D → X) := isUniformInducing_val D
  have hF : UniformContinuous ((hui.isDenseInducing hd).extend g) :=
    uniformContinuous_uniformly_extend hui hd hgL.uniformContinuous
  have hFg (s : D) : (hui.isDenseInducing hd).extend g s = g s :=
    uniformly_extend_of_ind hui hd hgL.uniformContinuous s
  refine ⟨(hui.isDenseInducing hd).extend g, ?_, fun m hm x => ?_⟩
  · refine LipschitzWith.of_dist_le_mul fun a b => ?_
    refine isClosed_property2 hd (p := fun a b => dist ((hui.isDenseInducing hd).extend g a)
      ((hui.isDenseInducing hd).extend g b) ≤ L * dist a b) ?_ (fun s t => ?_) a b
    · exact isClosed_le ((hF.continuous.comp continuous_fst).dist
        (hF.continuous.comp continuous_snd)) (continuous_const.mul (continuous_fst.dist
          continuous_snd))
    · rw [hFg, hFg, ← Subtype.dist_eq]
      exact hgL.dist_le_mul s t
  · have hx : 𝔈.ι m x ∈ D := Set.mem_iUnion.2 ⟨m, x, rfl⟩
    exact (hFg ⟨_, hx⟩).trans (hg ⟨_, hx⟩ hm rfl)

theorem ExtendsOp.unique {N : ℕ} {A : ∀ m, E m →L[ℂ] E m} {B₁ B₂ : X →L[ℂ] X}
    (h₁ : 𝔈.ExtendsOp N A B₁) (h₂ : 𝔈.ExtendsOp N A B₂) : B₁ = B₂ :=
  DFunLike.ext' <| 𝔈.eq_of_forall_ι B₁.continuous B₂.continuous fun m hm x =>
    (h₁ m hm x).trans (h₂ m hm x).symm

theorem ExtendsOp.mono {N N' : ℕ} {A : ∀ m, E m →L[ℂ] E m} {B : X →L[ℂ] X}
    (h : 𝔈.ExtendsOp N A B) (hN : N ≤ N') : 𝔈.ExtendsOp N' A B :=
  fun m hm x => h m (hN.trans hm) x

/-- Only the levels from `N` on matter. -/
theorem ExtendsOp.congr {N : ℕ} {A A' : ∀ m, E m →L[ℂ] E m} {B : X →L[ℂ] X}
    (h : 𝔈.ExtendsOp N A B) (hA : ∀ m, N ≤ m → A' m = A m) : 𝔈.ExtendsOp N A' B := by
  intro m hm x
  rw [hA m hm]
  exact h m hm x

/-- A compatible family of operators of norm at most `C` has an extension of norm at most `C`. -/
theorem exists_extendsOp [CompleteSpace X] {N : ℕ} {A : ∀ m, E m →L[ℂ] E m}
    (hA : IsCompat J N fun m => A m) {C : ℝ} (hC : ∀ m, N ≤ m → ‖A m‖ ≤ C) :
    ∃ B : X →L[ℂ] X, 𝔈.ExtendsOp N A B := by
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC N le_rfl)
  obtain ⟨F, hF, hFA⟩ := 𝔈.exists_lipschitzWith_extends hA (L := ⟨C, hC0⟩) fun m hm =>
    (A m).lipschitzWith.weaken (NNReal.coe_le_coe.1 (hC m hm))
  have hFA' : ∀ m, N ≤ m → ∀ x, F (𝔈.ι m x) = 𝔈.ι m (A m x) := hFA
  have hadd : ∀ a b, F (a + b) = F a + F b := by
    refine 𝔈.forall₂_of_forall_ι (N := N) (isClosed_eq (hF.continuous.comp (continuous_fst.add
      continuous_snd)) ((hF.continuous.comp continuous_fst).add
        (hF.continuous.comp continuous_snd))) fun m hm x y => ?_
    rw [← map_add, hFA' m hm, hFA' m hm, hFA' m hm, map_add, map_add]
  have hsmul : ∀ (c : ℂ) a, F (c • a) = c • F a := fun c => by
    refine 𝔈.forall_of_forall_ι (N := N) (isClosed_eq (hF.continuous.comp (continuous_const_smul c))
      (hF.continuous.const_smul c)) fun m hm x => ?_
    rw [← map_smul, hFA' m hm, hFA' m hm, map_smul, map_smul]
  exact ⟨{ toFun := F, map_add' := hadd, map_smul' := hsmul, cont := hF.continuous }, hFA⟩

theorem ExtendsOp.norm_le {N : ℕ} {A : ∀ m, E m →L[ℂ] E m} {B : X →L[ℂ] X}
    (h : 𝔈.ExtendsOp N A B) {C : ℝ} (hC : ∀ m, N ≤ m → ‖A m‖ ≤ C) : ‖B‖ ≤ C := by
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC N le_rfl)
  refine B.opNorm_le_bound hC0 (𝔈.forall_of_forall_ι (N := N) (P := fun a => ‖B a‖ ≤ C * ‖a‖)
    (isClosed_le B.continuous.norm (continuous_const.mul continuous_norm)) fun m hm x => ?_)
  rw [h m hm x, LinearIsometry.norm_map, LinearIsometry.norm_map]
  exact ((A m).le_opNorm x).trans (mul_le_mul_of_nonneg_right (hC m hm) (norm_nonneg x))

theorem extendsOp_one (N : ℕ) : 𝔈.ExtendsOp N (fun _ => 1) 1 :=
  fun _ _ _ => rfl

theorem ExtendsOp.add {N : ℕ} {A A' : ∀ m, E m →L[ℂ] E m} {B B' : X →L[ℂ] X}
    (h : 𝔈.ExtendsOp N A B) (h' : 𝔈.ExtendsOp N A' B') :
    𝔈.ExtendsOp N (fun m => A m + A' m) (B + B') := by
  intro m hm x
  simp only [_root_.add_apply, h m hm x, h' m hm x, map_add]

theorem ExtendsOp.sub {N : ℕ} {A A' : ∀ m, E m →L[ℂ] E m} {B B' : X →L[ℂ] X}
    (h : 𝔈.ExtendsOp N A B) (h' : 𝔈.ExtendsOp N A' B') :
    𝔈.ExtendsOp N (fun m => A m - A' m) (B - B') := by
  intro m hm x
  simp only [_root_.sub_apply, h m hm x, h' m hm x, map_sub]

theorem ExtendsOp.smul {N : ℕ} {A : ∀ m, E m →L[ℂ] E m} {B : X →L[ℂ] X}
    (h : 𝔈.ExtendsOp N A B) (c : ℂ) : 𝔈.ExtendsOp N (fun m => c • A m) (c • B) := by
  intro m hm x
  simp only [_root_.smul_apply, h m hm x, map_smul]

theorem ExtendsOp.mul {N : ℕ} {A A' : ∀ m, E m →L[ℂ] E m} {B B' : X →L[ℂ] X}
    (h : 𝔈.ExtendsOp N A B) (h' : 𝔈.ExtendsOp N A' B') :
    𝔈.ExtendsOp N (fun m => A m * A' m) (B * B') := by
  intro m hm x
  simp only [mul_apply_eq_comp, h' m hm x, h m hm]

theorem ExtendsOp.algebraMap (N : ℕ) (c : ℂ) :
    𝔈.ExtendsOp N (fun m => algebraMap ℂ (E m →L[ℂ] E m) c) (algebraMap ℂ (X →L[ℂ] X) c) := by
  intro m _ x
  simp only [Algebra.algebraMap_eq_smul_one, _root_.smul_apply, one_apply_eq_self, map_smul]

theorem ExtendsOp.pow {N : ℕ} {A : ∀ m, E m →L[ℂ] E m} {B : X →L[ℂ] X}
    (h : 𝔈.ExtendsOp N A B) (n : ℕ) : 𝔈.ExtendsOp N (fun m => A m ^ n) (B ^ n) := by
  induction n with
  | zero => simpa only [pow_zero] using 𝔈.extendsOp_one N
  | succ n ih => simpa only [pow_succ] using ExtendsOp.mul 𝔈 ih h

theorem ExtendsOp.aeval {N : ℕ} {A : ∀ m, E m →L[ℂ] E m} {B : X →L[ℂ] X}
    (h : 𝔈.ExtendsOp N A B) (f : ℂ[X]) :
    𝔈.ExtendsOp N (fun m => aeval (A m) f) (aeval B f) := by
  induction f using Polynomial.induction_on' with
  | add f g hf hg => simpa only [map_add] using ExtendsOp.add 𝔈 hf hg
  | monomial n c =>
    simpa only [Polynomial.aeval_monomial] using
      ExtendsOp.mul 𝔈 (ExtendsOp.algebraMap 𝔈 N c) (ExtendsOp.pow 𝔈 h n)

/-- If every `A m` (`m ≥ N`) is invertible with inverse of norm at most `C`, an extension of `A`
is invertible with inverse of norm at most `C`, and its inverse extends the inverses. -/
theorem ExtendsOp.isUnit [CompleteSpace X] {N : ℕ} {A : ∀ m, E m →L[ℂ] E m} {B : X →L[ℂ] X}
    (h : 𝔈.ExtendsOp N A B) (hcompat : IsCompat J N fun m => A m)
    (hA : ∀ m, N ≤ m → IsUnit (A m)) {C : ℝ} (hC : ∀ m, N ≤ m → ‖Ring.inverse (A m)‖ ≤ C) :
    IsUnit B ∧ ‖Ring.inverse B‖ ≤ C ∧
      𝔈.ExtendsOp N (fun m => Ring.inverse (A m)) (Ring.inverse B) := by
  have hc : ∀ m, N ≤ m → ∀ x, A (m + 1) (J m x) = J m (A m x) := hcompat
  -- the inverses form a compatible family
  have hinv : IsCompat J N fun m => ((Ring.inverse (A m) : E m →L[ℂ] E m) : E m → E m) := by
    intro m hm x
    have hm1 : N ≤ m + 1 := hm.trans (Nat.le_succ m)
    have key : A (m + 1) (J m ((Ring.inverse (A m) : E m →L[ℂ] E m) x)) = J m x := by
      rw [hc m hm, ← mul_apply_eq_comp, Ring.mul_inverse_cancel _ (hA m hm), one_apply_eq_self]
    change (Ring.inverse (A (m + 1)) : E (m + 1) →L[ℂ] E (m + 1)) (J m x) =
      J m ((Ring.inverse (A m) : E m →L[ℂ] E m) x)
    rw [← key, ← mul_apply_eq_comp, Ring.inverse_mul_cancel _ (hA (m + 1) hm1),
      one_apply_eq_self]
  obtain ⟨B', hB'⟩ := 𝔈.exists_extendsOp hinv hC
  have h₁ : B * B' = 1 := ExtendsOp.unique 𝔈 (ExtendsOp.mul 𝔈 h hB')
    (ExtendsOp.congr 𝔈 (𝔈.extendsOp_one N) fun m hm => Ring.mul_inverse_cancel _ (hA m hm))
  have h₂ : B' * B = 1 := ExtendsOp.unique 𝔈 (ExtendsOp.mul 𝔈 hB' h)
    (ExtendsOp.congr 𝔈 (𝔈.extendsOp_one N) fun m hm => Ring.inverse_mul_cancel _ (hA m hm))
  let u : (X →L[ℂ] X)ˣ := ⟨B, B', h₁, h₂⟩
  have hu : Ring.inverse B = B' := Ring.inverse_unit u
  exact ⟨u.isUnit, hu ▸ ExtendsOp.norm_le 𝔈 hB' hC, hu ▸ hB'⟩

end TowerEmbedding

end TransitiveOperators
