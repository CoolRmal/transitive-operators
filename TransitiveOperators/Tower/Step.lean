module

public import TransitiveOperators.Tower.Extend
public import TransitiveOperators.Tower.Cesaro

/-!
# Ordinary steps of an `ℓ^p` tower

An *ordinary step* `E → E'` of the manuscript's constructions (§3, §7) presents `E'` as the `p`-sum
`E ⊕_p M ⊕_p E` (`OrdStep`): a vector of `E'` is a triple `(u, c, v)` of a *first slot* `u`, a
*middle* `c` and a *last slot* `v`, with `‖(u, c, v)‖^p = ‖u‖^p + ‖c‖^p + ‖v‖^p`. Put
`a = 2^{-1/p}` (`scale p`). Then

* `J x = (a x, 0, a x)` is an isometric embedding `E → E'`;
* `diag A W B (u, c, v) = (A u, W c, B v)` is multiplicative in `(A, W, B)`, has norm at most
  `max ‖A‖ ‖W‖ ‖B‖`, and `diag A W A ∘ J = J ∘ A` (the manuscript's `D(A) = diag(A, V, A)`);
* for `F : E → E`, `dmap F (u, c, v) = (F u, 0, F v)` (the manuscript's `DF`) keeps Lipschitz
  constants, and `dmap F ∘ J = J ∘ F` when `F` is positively homogeneous;
* `target b (u, c, v) = (0, 0, 2‖u‖ b)` is the manuscript's `F_{n,b}`, and
  `target b (J y) = ‖y‖ (J b + sgn b)` with `sgn b = (-a b, 0, a b)`.

A `StepTower` is a sequence of ordinary steps `E (m + 1) = E m ⊕_p M m ⊕_p E m`. On it:

* `iterDiag W N A` is the compatible family `A, diag A (W N) A, …` starting at level `N` with
  middles `W m` (the manuscript's reference operators `R_N` are its extensions);
* `iterDmap N F` is the compatible family `F, dmap F, dmap (dmap F), …` (the iterated copies
  `G_b` of the target maps);
* `sgnSum N b K = Σ_{j<K} J^{K-1-j} sgn (J^j b)` and
  `‖c J^K b + sgnSum N b K‖^p = ‖b‖^p ψ_K(c)` (`norm_smul_Jpow_add_sgnSum`), the finite-level
  identity behind the replacement of weak convergence by Cesàro means.
-/

@[expose] public section

noncomputable section

open Filter Topology Polynomial
open scoped ENNReal NNReal

namespace TransitiveOperators

/-- `F` is positively homogeneous: `F (r • x) = r • F x` for real `r ≥ 0`. -/
def PosHom {V : Type*} [AddCommGroup V] [Module ℂ V] (F : V → V) : Prop :=
  ∀ r : ℝ, 0 ≤ r → ∀ x, F ((r : ℂ) • x) = (r : ℂ) • F x

/-- The scalar `a = 2^{-1/p}` of an ordinary step, so that `2 a^p = 1`. -/
def scale (p : ℝ≥0∞) : ℝ := (2 : ℝ) ^ (-(1 / p.toReal))

/-- An ordinary step: `E'` is the `p`-sum `E ⊕_p M ⊕_p E`. -/
structure OrdStep (p : ℝ≥0∞) (E M E' : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup M] [NormedSpace ℂ M] [NormedAddCommGroup E'] [NormedSpace ℂ E'] where
  /-- the coordinates `(u, c, v)` of a vector of `E'` -/
  equiv : E' ≃ₗ[ℂ] E × M × E
  norm_rpow : ∀ z : E', ‖z‖ ^ p.toReal =
    ‖(equiv z).1‖ ^ p.toReal + ‖(equiv z).2.1‖ ^ p.toReal + ‖(equiv z).2.2‖ ^ p.toReal

namespace OrdStep

variable {p : ℝ≥0∞} {E M E' : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E] [NormedAddCommGroup M] [NormedSpace ℂ M] [FiniteDimensional ℂ M]
  [NormedAddCommGroup E'] [NormedSpace ℂ E'] [FiniteDimensional ℂ E'] (S : OrdStep p E M E')

/-- The norm identity forces `0 < p < ∞`. -/
theorem toReal_pos : 0 < p.toReal := by
  sorry

theorem scale_rpow : scale p ^ p.toReal = 1 / 2 := by
  sorry

/-- The vector with coordinates `(u, c, v)`. -/
def tri (u : E) (c : M) (v : E) : E' := S.equiv.symm (u, c, v)

/-- The first slot of a vector. -/
def fst (z : E') : E := (S.equiv z).1

/-- The middle of a vector. -/
def mid (z : E') : M := (S.equiv z).2.1

/-- The last slot of a vector. -/
def lst (z : E') : E := (S.equiv z).2.2

theorem tri_fst_mid_lst (z : E') : S.tri (S.fst z) (S.mid z) (S.lst z) = z := by
  sorry

@[simp] theorem fst_tri (u : E) (c : M) (v : E) : S.fst (S.tri u c v) = u := by
  sorry

@[simp] theorem mid_tri (u : E) (c : M) (v : E) : S.mid (S.tri u c v) = c := by
  sorry

@[simp] theorem lst_tri (u : E) (c : M) (v : E) : S.lst (S.tri u c v) = v := by
  sorry

theorem tri_add (u u' : E) (c c' : M) (v v' : E) :
    S.tri (u + u') (c + c') (v + v') = S.tri u c v + S.tri u' c' v' := by
  sorry

theorem tri_smul (r : ℂ) (u : E) (c : M) (v : E) : S.tri (r • u) (r • c) (r • v) = r • S.tri u c v := by
  sorry

theorem norm_tri_rpow (u : E) (c : M) (v : E) :
    ‖S.tri u c v‖ ^ p.toReal = ‖u‖ ^ p.toReal + ‖c‖ ^ p.toReal + ‖v‖ ^ p.toReal := by
  sorry

theorem norm_fst_le (z : E') : ‖S.fst z‖ ≤ ‖z‖ := by
  sorry

theorem norm_mid_le (z : E') : ‖S.mid z‖ ≤ ‖z‖ := by
  sorry

theorem norm_lst_le (z : E') : ‖S.lst z‖ ≤ ‖z‖ := by
  sorry

/-- A vector of the middle, as a vector of `E'`. -/
def midVec (c : M) : E' := S.tri 0 c 0

theorem norm_midVec (c : M) : ‖S.midVec c‖ = ‖c‖ := by
  sorry

/-- The embedding `J x = (a x, 0, a x)`, `a = 2^{-1/p}`. -/
def J : E →ₗᵢ[ℂ] E' where
  toLinearMap := S.equiv.symm.toLinearMap ∘ₗ
    LinearMap.prod ((scale p : ℂ) • LinearMap.id)
      (LinearMap.prod (0 : E →ₗ[ℂ] M) ((scale p : ℂ) • LinearMap.id))
  norm_map' := by
    sorry

theorem J_apply (x : E) : S.J x = S.tri ((scale p : ℂ) • x) 0 ((scale p : ℂ) • x) := by
  sorry

/-- `diag A W B (u, c, v) = (A u, W c, B v)`. -/
def diag (A : E →L[ℂ] E) (W : M →L[ℂ] M) (B : E →L[ℂ] E) : E' →L[ℂ] E' :=
  LinearMap.toContinuousLinearMap
    (S.equiv.symm.toLinearMap ∘ₗ
      LinearMap.prodMap (A : E →ₗ[ℂ] E) (LinearMap.prodMap (W : M →ₗ[ℂ] M) (B : E →ₗ[ℂ] E)) ∘ₗ
        S.equiv.toLinearMap)

theorem diag_tri (A : E →L[ℂ] E) (W : M →L[ℂ] M) (B : E →L[ℂ] E) (u : E) (c : M) (v : E) :
    S.diag A W B (S.tri u c v) = S.tri (A u) (W c) (B v) := by
  sorry

theorem diag_midVec (A : E →L[ℂ] E) (W : M →L[ℂ] M) (B : E →L[ℂ] E) (c : M) :
    S.diag A W B (S.midVec c) = S.midVec (W c) := by
  sorry

theorem norm_diag_le (A : E →L[ℂ] E) (W : M →L[ℂ] M) (B : E →L[ℂ] E) :
    ‖S.diag A W B‖ ≤ max ‖A‖ (max ‖W‖ ‖B‖) := by
  sorry

@[simp] theorem diag_one : S.diag 1 1 1 = 1 := by
  sorry

@[simp] theorem diag_zero : S.diag 0 0 0 = 0 := by
  sorry

theorem diag_mul (A A' : E →L[ℂ] E) (W W' : M →L[ℂ] M) (B B' : E →L[ℂ] E) :
    S.diag A W B * S.diag A' W' B' = S.diag (A * A') (W * W') (B * B') := by
  sorry

theorem diag_add (A A' : E →L[ℂ] E) (W W' : M →L[ℂ] M) (B B' : E →L[ℂ] E) :
    S.diag A W B + S.diag A' W' B' = S.diag (A + A') (W + W') (B + B') := by
  sorry

theorem diag_sub (A A' : E →L[ℂ] E) (W W' : M →L[ℂ] M) (B B' : E →L[ℂ] E) :
    S.diag A W B - S.diag A' W' B' = S.diag (A - A') (W - W') (B - B') := by
  sorry

theorem diag_smul (r : ℂ) (A : E →L[ℂ] E) (W : M →L[ℂ] M) (B : E →L[ℂ] E) :
    r • S.diag A W B = S.diag (r • A) (r • W) (r • B) := by
  sorry

theorem diag_algebraMap (r : ℂ) :
    S.diag (algebraMap ℂ _ r) (algebraMap ℂ _ r) (algebraMap ℂ _ r) = algebraMap ℂ (E' →L[ℂ] E') r := by
  sorry

theorem aeval_diag (A : E →L[ℂ] E) (W : M →L[ℂ] M) (B : E →L[ℂ] E) (f : ℂ[X]) :
    aeval (S.diag A W B) f = S.diag (aeval A f) (aeval W f) (aeval B f) := by
  sorry

theorem diag_J (A : E →L[ℂ] E) (W : M →L[ℂ] M) (x : E) : S.diag A W A (S.J x) = S.J (A x) := by
  sorry

theorem isUnit_diag {A : E →L[ℂ] E} {W : M →L[ℂ] M} {B : E →L[ℂ] E} (hA : IsUnit A)
    (hW : IsUnit W) (hB : IsUnit B) : IsUnit (S.diag A W B) := by
  sorry

theorem inverse_diag {A : E →L[ℂ] E} {W : M →L[ℂ] M} {B : E →L[ℂ] E} (hA : IsUnit A)
    (hW : IsUnit W) (hB : IsUnit B) :
    Ring.inverse (S.diag A W B) = S.diag (Ring.inverse A) (Ring.inverse W) (Ring.inverse B) := by
  sorry

/-- `dmap F (u, c, v) = (F u, 0, F v)`. -/
def dmap (F : E → E) (z : E') : E' := S.tri (F (S.fst z)) 0 (F (S.lst z))

theorem lipschitzWith_dmap {F : E → E} {L : ℝ≥0} (hF : LipschitzWith L F) :
    LipschitzWith L (S.dmap F) := by
  sorry

theorem posHom_dmap {F : E → E} (hF : PosHom F) : PosHom (S.dmap F) := by
  sorry

theorem dmap_J {F : E → E} (hF : PosHom F) (x : E) : S.dmap F (S.J x) = S.J (F x) := by
  sorry

/-- The manuscript's `F_{n,b}`: `(u, c, v) ↦ (0, 0, 2‖u‖ b)`. -/
def target (b : E) (z : E') : E' := S.tri 0 0 (((2 * ‖S.fst z‖ : ℝ) : ℂ) • b)

theorem lipschitzWith_target (b : E) : LipschitzWith (2 * ‖b‖₊) (S.target b) := by
  sorry

theorem posHom_target (b : E) : PosHom (S.target b) := by
  sorry

/-- The sign vector `sgn b = (-a b, 0, a b)`. -/
def sgn (b : E) : E' := S.tri (-((scale p : ℂ) • b)) 0 ((scale p : ℂ) • b)

theorem target_J (b y : E) : S.target b (S.J y) = (‖y‖ : ℂ) • (S.J b + S.sgn b) := by
  sorry

/-- The recursion behind `cesaroPsi`. -/
theorem norm_smul_J_add_J_add_sgn (c : ℝ) (x s : E) :
    ‖(c : ℂ) • S.J x + (S.J s + S.sgn x)‖ ^ p.toReal =
      (‖((c - 1 : ℝ) : ℂ) • x + s‖ ^ p.toReal + ‖((c + 1 : ℝ) : ℂ) • x + s‖ ^ p.toReal) / 2 := by
  sorry

/-- One step of the propagation of a test: if `P u ≈ G u` and `Q v ≈ G v` with relative error
`ε`, then `diag P 0 Q ≈ dmap G` at `(u, c, v)` with relative error `ε`. -/
theorem norm_diag_sub_dmap_le (P Q : E →L[ℂ] E) (G : E → E) (z : E') {ε : ℝ} (hε : 0 ≤ ε)
    (hu : ‖P (S.fst z) - G (S.fst z)‖ ≤ ε * ‖S.fst z‖)
    (hv : ‖Q (S.lst z) - G (S.lst z)‖ ≤ ε * ‖S.lst z‖) :
    ‖S.diag P 0 Q z - S.dmap G z‖ ≤ ε * ‖z‖ := by
  sorry

end OrdStep

/-- A sequence of ordinary steps `E (m + 1) = E m ⊕_p M m ⊕_p E m`. -/
structure StepTower (p : ℝ≥0∞) where
  /-- the levels -/
  E : ℕ → Type
  /-- the middles: `M m` is the middle of level `m + 1` -/
  M : ℕ → Type
  [nacgE : ∀ m, NormedAddCommGroup (E m)]
  [nsE : ∀ m, NormedSpace ℂ (E m)]
  [fdE : ∀ m, FiniteDimensional ℂ (E m)]
  [nacgM : ∀ m, NormedAddCommGroup (M m)]
  [nsM : ∀ m, NormedSpace ℂ (M m)]
  [fdM : ∀ m, FiniteDimensional ℂ (M m)]
  /-- the steps -/
  step : ∀ m, OrdStep p (E m) (M m) (E (m + 1))

attribute [instance] StepTower.nacgE StepTower.nsE StepTower.fdE StepTower.nacgM StepTower.nsM
  StepTower.fdM

namespace StepTower

variable {p : ℝ≥0∞} (𝔖 : StepTower p)

/-- The embeddings `J m = (step m).J`. -/
def J (m : ℕ) : 𝔖.E m →ₗᵢ[ℂ] 𝔖.E (m + 1) := (𝔖.step m).J

/-- The compatible family `A, diag A (W N) A, diag (…) (W (N+1)) (…), …` from level `N` on, with
middles `W`; it is `0` below level `N`. -/
def iterDiag (W : ∀ m, 𝔖.M m →L[ℂ] 𝔖.M m) (N : ℕ) (A : 𝔖.E N →L[ℂ] 𝔖.E N) :
    ∀ m, 𝔖.E m →L[ℂ] 𝔖.E m
  | 0 => if h : N = 0 then h ▸ A else 0
  | m + 1 =>
    if h : N = m + 1 then h ▸ A
    else if N ≤ m then
      (𝔖.step m).diag (iterDiag W N A m) (W m) (iterDiag W N A m)
    else 0

theorem iterDiag_self (W : ∀ m, 𝔖.M m →L[ℂ] 𝔖.M m) (N : ℕ) (A : 𝔖.E N →L[ℂ] 𝔖.E N) :
    𝔖.iterDiag W N A N = A := by
  sorry

theorem iterDiag_succ (W : ∀ m, 𝔖.M m →L[ℂ] 𝔖.M m) {N m : ℕ} (A : 𝔖.E N →L[ℂ] 𝔖.E N)
    (hm : N ≤ m) :
    𝔖.iterDiag W N A (m + 1) =
      (𝔖.step m).diag (𝔖.iterDiag W N A m) (W m) (𝔖.iterDiag W N A m) := by
  sorry

theorem iterDiag_of_lt (W : ∀ m, 𝔖.M m →L[ℂ] 𝔖.M m) {N m : ℕ} (A : 𝔖.E N →L[ℂ] 𝔖.E N)
    (hm : m < N) : 𝔖.iterDiag W N A m = 0 := by
  sorry

/-- Starting one level later from `diag A (W N) A` gives the same family. -/
theorem iterDiag_succ_base (W : ∀ m, 𝔖.M m →L[ℂ] 𝔖.M m) {N m : ℕ} (A : 𝔖.E N →L[ℂ] 𝔖.E N)
    (hm : N + 1 ≤ m) :
    𝔖.iterDiag W (N + 1) ((𝔖.step N).diag A (W N) A) m = 𝔖.iterDiag W N A m := by
  sorry

theorem isCompat_iterDiag (W : ∀ m, 𝔖.M m →L[ℂ] 𝔖.M m) (N : ℕ) (A : 𝔖.E N →L[ℂ] 𝔖.E N) :
    IsCompat 𝔖.J N fun m => 𝔖.iterDiag W N A m := by
  sorry

theorem norm_iterDiag_le (W : ∀ m, 𝔖.M m →L[ℂ] 𝔖.M m) {N : ℕ} (A : 𝔖.E N →L[ℂ] 𝔖.E N)
    {C : ℝ} (hA : ‖A‖ ≤ C) (hW : ∀ m, N ≤ m → ‖W m‖ ≤ C) (m : ℕ) (hm : N ≤ m) :
    ‖𝔖.iterDiag W N A m‖ ≤ C := by
  sorry

/-- The middles cancel in differences. -/
theorem iterDiag_sub (W : ∀ m, 𝔖.M m →L[ℂ] 𝔖.M m) {N : ℕ} (A A' : 𝔖.E N →L[ℂ] 𝔖.E N)
    (m : ℕ) :
    𝔖.iterDiag W N A m - 𝔖.iterDiag W N A' m = 𝔖.iterDiag (fun _ => 0) N (A - A') m := by
  sorry

theorem aeval_iterDiag (W : ∀ m, 𝔖.M m →L[ℂ] 𝔖.M m) {N : ℕ} (A : 𝔖.E N →L[ℂ] 𝔖.E N)
    (f : ℂ[X]) (m : ℕ) (hm : N ≤ m) :
    aeval (𝔖.iterDiag W N A m) f =
      𝔖.iterDiag (fun k => aeval (W k) f) N (aeval A f) m := by
  sorry

/-- Inverses: if `A` and all `W m` are invertible, so is every member of the family, with the
family of inverses as inverse. -/
theorem inverse_iterDiag (W : ∀ m, 𝔖.M m →L[ℂ] 𝔖.M m) {N : ℕ} (A : 𝔖.E N →L[ℂ] 𝔖.E N)
    (hA : IsUnit A) (hW : ∀ m, N ≤ m → IsUnit (W m)) (m : ℕ) (hm : N ≤ m) :
    IsUnit (𝔖.iterDiag W N A m) ∧
      Ring.inverse (𝔖.iterDiag W N A m) =
        𝔖.iterDiag (fun k => Ring.inverse (W k)) N (Ring.inverse A) m := by
  sorry

/-- The compatible family `F, dmap F, dmap (dmap F), …` from level `N` on (identity below `N`). -/
def iterDmap (N : ℕ) (F : 𝔖.E N → 𝔖.E N) : ∀ m, 𝔖.E m → 𝔖.E m
  | 0 => if h : N = 0 then h ▸ F else id
  | m + 1 =>
    if h : N = m + 1 then h ▸ F
    else if N ≤ m then (𝔖.step m).dmap (iterDmap N F m)
    else id

theorem iterDmap_self (N : ℕ) (F : 𝔖.E N → 𝔖.E N) : 𝔖.iterDmap N F N = F := by
  sorry

theorem iterDmap_succ {N m : ℕ} (F : 𝔖.E N → 𝔖.E N) (hm : N ≤ m) :
    𝔖.iterDmap N F (m + 1) = (𝔖.step m).dmap (𝔖.iterDmap N F m) := by
  sorry

theorem isCompat_iterDmap {N : ℕ} {F : 𝔖.E N → 𝔖.E N} (hF : PosHom F) :
    IsCompat 𝔖.J N (𝔖.iterDmap N F) := by
  sorry

theorem lipschitzWith_iterDmap {N : ℕ} {F : 𝔖.E N → 𝔖.E N} {L : ℝ≥0} (hF : LipschitzWith L F)
    (m : ℕ) (hm : N ≤ m) : LipschitzWith L (𝔖.iterDmap N F m) := by
  sorry

/-- `sgnSum N b K = Σ_{j<K} J^{K-1-j} sgn (J^j b)`, at level `N + K`. -/
def sgnSum (N : ℕ) (b : 𝔖.E N) : ∀ K, 𝔖.E (N + K)
  | 0 => 0
  | K + 1 => 𝔖.J (N + K) (sgnSum N b K) + (𝔖.step (N + K)).sgn (Jpow 𝔖.J N K b)

/-- The finite-level identity `‖c J^K b + sgnSum N b K‖^p = ‖b‖^p ψ_K(c)`. -/
theorem norm_smul_Jpow_add_sgnSum (N : ℕ) (b : 𝔖.E N) (K : ℕ) (c : ℝ) :
    ‖(c : ℂ) • Jpow 𝔖.J N K b + 𝔖.sgnSum N b K‖ ^ p.toReal =
      ‖b‖ ^ p.toReal * cesaroPsi p.toReal K c := by
  sorry

end StepTower

end TransitiveOperators
