module

public import TransitiveOperators.Matrix.Cyclic

/-!
# The binary operation of Section 2

Let `C₁, C₂` be strictly lower triangular `n × n` matrices. Filling the zero subdiagonal entries
of `C₁` and `C₂` with a small `η ≠ 0` gives `ShiftLike` matrices `A` and `B'`; put `B = -B'`.
With the Krylov matrices `P_A`, `P_B` (`A P_A = P_A J`, `B P_B = P_B J` for the standard shift
`J`) and `Q = diag(P_A, P_B)`, the matrices

* `S₀ = Q !![J, τ; τ J, -J] Q⁻¹`, which is `!![A, τ C⁻¹; τ C A, -B]` for `C = P_B P_A⁻¹`
  (so that `C A = B C`), and
* `Y = Q diag(J, J) Q⁻¹ = diag(A, B)`

commute, and `S₀` is `ShiftLike` in the interleaved order `g₀, f₀, g₁, f₁, …` of the two lists
(`f` the first list, `g` the second), because `Q` is lower triangular in that order. Hence
`Y = g(S₀)` with `g(0) = 0`, and `p((S₀+Y)/2) + q((S₀-Y)/2)` is a polynomial in `S₀` without
constant term; it tends to `diag(p(A), q(B'))` as `τ → 0`, and then to `diag(p(C₁), q(C₂))` as
`η → 0`, while `S₀ → diag(C₁, C₂)`.

The interleaved order is the equivalence `intlv n : Fin n ⊕ Fin n ≃ Fin (2 * n)`,
`inl i ↦ 2i+1`, `inr i ↦ 2i`, and `ilv X Y` is `diag(X, Y)` transported along it.
-/

@[expose] public section

noncomputable section

open Polynomial Matrix Filter Topology

namespace TransitiveOperators

variable {n : ℕ}

/-- Interleaving two lists of length `n`: the first list goes to the odd places
(`inl i ↦ 2i+1`), the second to the even places (`inr i ↦ 2i`). -/
def intlv (n : ℕ) : Fin n ⊕ Fin n ≃ Fin (2 * n) where
  toFun := Sum.elim (fun i => ⟨2 * i + 1, by omega⟩) (fun i => ⟨2 * i, by omega⟩)
  invFun k := if (k : ℕ) % 2 = 1 then Sum.inl ⟨k / 2, by omega⟩ else Sum.inr ⟨k / 2, by omega⟩
  left_inv := by
    rintro (i | i)
    · have h : (2 * (i : ℕ) + 1) % 2 = 1 := by omega
      have h' : (2 * (i : ℕ) + 1) / 2 = i := by omega
      simp [h, h']
    · have h' : (2 * (i : ℕ)) / 2 = i := by omega
      simp [h']
  right_inv := by
    intro k
    by_cases h : (k : ℕ) % 2 = 1
    · simp [h, Fin.ext_iff]; omega
    · simp [h, Fin.ext_iff]; omega

@[simp] theorem intlv_inl (i : Fin n) : ((intlv n (Sum.inl i) : Fin (2 * n)) : ℕ) = 2 * i + 1 :=
  rfl

@[simp] theorem intlv_inr (i : Fin n) : ((intlv n (Sum.inr i) : Fin (2 * n)) : ℕ) = 2 * i :=
  rfl

/-- `diag(X, Y)` in the interleaved order. -/
def ilv (X Y : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ :=
  reindex (intlv n) (intlv n) (fromBlocks X 0 0 Y)

@[simp] theorem reindex_intlv_apply (M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ)
    (x y : Fin n ⊕ Fin n) : reindex (intlv n) (intlv n) M (intlv n x) (intlv n y) = M x y := by
  simp [reindex_apply]

theorem ilv_apply (X Y : Matrix (Fin n) (Fin n) ℂ) (x y : Fin n ⊕ Fin n) :
    ilv X Y (intlv n x) (intlv n y) = fromBlocks X 0 0 Y x y :=
  reindex_intlv_apply _ x y

theorem continuous_ilv :
    Continuous fun XY : Matrix (Fin n) (Fin n) ℂ × Matrix (Fin n) (Fin n) ℂ => ilv XY.1 XY.2 := by
  unfold ilv
  fun_prop

theorem reindex_eq_reindexAlgEquiv {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    [DecidableEq κ] (e : ι ≃ κ) (M : Matrix ι ι ℂ) :
    reindex e e M = reindexAlgEquiv ℂ ℂ e M := rfl

theorem aeval_reindex {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (e : ι ≃ κ) (M : Matrix ι ι ℂ) (p : ℂ[X]) :
    aeval (reindex e e M) p = reindex e e (aeval M p) := by
  rw [reindex_eq_reindexAlgEquiv, reindex_eq_reindexAlgEquiv, aeval_algHom_apply]

theorem aeval_fromBlocks_diag {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    [DecidableEq κ] (X : Matrix ι ι ℂ) (Y : Matrix κ κ ℂ) (p : ℂ[X]) :
    aeval (fromBlocks X 0 0 Y) p = fromBlocks (aeval X p) 0 0 (aeval Y p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, hp, hq, fromBlocks_add, add_zero]
  | monomial k c =>
    simp only [aeval_monomial, fromBlocks_diagonal_pow, Algebra.algebraMap_eq_smul_one,
      smul_mul_assoc, one_mul, fromBlocks_smul, smul_zero]

theorem aeval_ilv (X Y : Matrix (Fin n) (Fin n) ℂ) (p : ℂ[X]) :
    aeval (ilv X Y) p = ilv (aeval X p) (aeval Y p) := by
  rw [ilv, aeval_reindex, aeval_fromBlocks_diag, ilv]

theorem ilv_add (X Y X' Y' : Matrix (Fin n) (Fin n) ℂ) :
    ilv X Y + ilv X' Y' = ilv (X + X') (Y + Y') := by
  rw [ilv, ilv, ilv, reindex_eq_reindexAlgEquiv, reindex_eq_reindexAlgEquiv,
    reindex_eq_reindexAlgEquiv, ← map_add, fromBlocks_add, add_zero]

theorem fromBlocks_sub' {ι κ : Type*} (A A' : Matrix ι ι ℂ) (B B' : Matrix ι κ ℂ)
    (C C' : Matrix κ ι ℂ) (D D' : Matrix κ κ ℂ) :
    fromBlocks A B C D - fromBlocks A' B' C' D' =
      fromBlocks (A - A') (B - B') (C - C') (D - D') := by
  ext (i | i) (j | j) <;> rfl

theorem aeval_zero_of_coeff_zero {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ℂ[X]}
    (hp : p.coeff 0 = 0) : aeval (0 : Matrix ι ι ℂ) p = 0 := by
  obtain ⟨r, rfl⟩ := X_dvd_iff.2 hp
  rw [map_mul, aeval_X, zero_mul]

theorem reindex_mul_reindex {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (e : ι ≃ κ) (M N : Matrix ι ι ℂ) : reindex e e M * reindex e e N = reindex e e (M * N) := by
  simp only [reindex_eq_reindexAlgEquiv, map_mul]

/-- The subdiagonal fill: `1` at the places `(j+1, j)` where `C` vanishes, `0` elsewhere. -/
def fillMat (C : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  fun i j => if (i : ℕ) = j + 1 ∧ C i j = 0 then 1 else 0

theorem StrictLower.shiftLike_add_fill {C : Matrix (Fin n) (Fin n) ℂ} (hC : StrictLower C)
    {η : ℂ} (hη : η ≠ 0) : ShiftLike (C + η • fillMat C) := by
  refine ⟨fun i j hij => ?_, fun i j hij => ?_⟩
  · have : ¬((i : ℕ) = j + 1) := by omega
    simp [fillMat, hC i j hij, this]
  · by_cases h : C i j = 0
    · simp [fillMat, h, hij, hη]
    · simp [fillMat, h]

/-! ### The model matrix -/

/-- The model matrix `!![J, τ; τ J, -J]` on two lists of length `n`. -/
def modelMat (n : ℕ) (τ : ℂ) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ :=
  fromBlocks (shiftMat n) (τ • 1) (τ • shiftMat n) (-shiftMat n)

theorem shiftLike_reindex_modelMat {τ : ℂ} (hτ : τ ≠ 0) :
    ShiftLike (reindex (intlv n) (intlv n) (modelMat n τ)) := by
  refine ⟨fun a b hab => ?_, fun a b hab => ?_⟩
  · obtain ⟨x, rfl⟩ := (intlv n).surjective a
    obtain ⟨y, rfl⟩ := (intlv n).surjective b
    rcases x with i | i <;> rcases y with j | j <;>
      simp [modelMat, shiftMat, Matrix.one_apply, Fin.ext_iff] at hab ⊢ <;> omega
  · obtain ⟨x, rfl⟩ := (intlv n).surjective a
    obtain ⟨y, rfl⟩ := (intlv n).surjective b
    rcases x with i | i <;> rcases y with j | j <;>
      simp [modelMat, shiftMat, Matrix.one_apply, Fin.ext_iff, hτ] at hab ⊢ <;> omega

theorem modelMat_commute (τ : ℂ) :
    Commute (modelMat n τ) (fromBlocks (shiftMat n) 0 0 (shiftMat n)) := by
  simp [Commute, SemiconjBy, modelMat, fromBlocks_multiply]

theorem lowerTri_reindex_fromBlocks {P P' : Matrix (Fin n) (Fin n) ℂ} (hP : LowerTri P)
    (hP' : LowerTri P') : LowerTri (reindex (intlv n) (intlv n) (fromBlocks P 0 0 P')) := by
  intro a b hab
  obtain ⟨x, rfl⟩ := (intlv n).surjective a
  obtain ⟨y, rfl⟩ := (intlv n).surjective b
  rcases x with i | i <;> rcases y with j | j <;>
    simp only [intlv_inl, intlv_inr] at hab <;> simp only [reindex_intlv_apply,
      fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂,
      Matrix.zero_apply]
  · exact hP i j (by omega)
  · exact hP' i j (by omega)

theorem commute_conj {ι : Type*} [Fintype ι] [DecidableEq ι] {Q Q' M D : Matrix ι ι ℂ}
    (h : Q' * Q = 1) (hMD : Commute M D) : Commute (Q * M * Q') (Q * D * Q') := by
  have e1 : Q * M * Q' * (Q * D * Q') = Q * (M * D) * Q' := by
    simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc Q' Q, h, Matrix.one_mul]
  have e2 : Q * D * Q' * (Q * M * Q') = Q * (D * M) * Q' := by
    simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc Q' Q, h, Matrix.one_mul]
  rw [Commute, SemiconjBy, e1, e2, hMD.eq]

theorem half_smul_add_self {ι κ : Type*} (M : Matrix ι κ ℂ) : (1 / 2 : ℂ) • (M + M) = M := by
  rw [← two_smul ℂ M, smul_smul]
  norm_num

/-! ### The binary operation -/

/-- The binary operation for `ShiftLike` inputs (the fill already done): for every neighbourhood
`U` of `diag(A, B')` and neighbourhoods `G i` of `diag(p_i(A), q_i(B'))`, there is a `ShiftLike`
matrix in `U` (in the interleaved order) with polynomial lifts in the `G i`. -/
theorem binop_shiftLike {A B' : Matrix (Fin n) (Fin n) ℂ} (hA : ShiftLike A) (hB' : ShiftLike B')
    {ι : Type*} [Finite ι] (p q : ι → ℂ[X]) (hp : ∀ i, (p i).coeff 0 = 0)
    (hq : ∀ i, (q i).coeff 0 = 0) {U : Set (Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ)}
    (hU : U ∈ 𝓝 (ilv A B')) {G : ι → Set (Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ)}
    (hG : ∀ i, G i ∈ 𝓝 (ilv (aeval A (p i)) (aeval B' (q i)))) :
    ∃ S ∈ U, ShiftLike S ∧ ∀ i, ∃ f : ℂ[X], f.coeff 0 = 0 ∧ aeval S f ∈ G i := by
  have hB : ShiftLike (-B') :=
    ⟨fun i j h => by simp [hB'.1 i j h], fun i j h => by simpa using hB'.2 i j h⟩
  obtain ⟨PA, PA', hPA1, hPA2, hPAl, hPA'l, hPA⟩ := hA.exists_krylov
  obtain ⟨PB, PB', hPB1, hPB2, hPBl, hPB'l, hPB⟩ := hB.exists_krylov
  set e := intlv n with he
  set Q := fromBlocks PA 0 0 PB with hQ
  set Q' := fromBlocks PA' 0 0 PB' with hQ'
  have hQ1 : Q' * Q = 1 := by simp [Q, Q', fromBlocks_multiply, hPA1, hPB1]
  have hAJ : PA * shiftMat n * PA' = A := by rw [← hPA, Matrix.mul_assoc, hPA2, Matrix.mul_one]
  have hBJ : PB * shiftMat n * PB' = -B' := by rw [← hPB, Matrix.mul_assoc, hPB2, Matrix.mul_one]
  -- the family `S₀(τ)` and the matrix `Y = diag(A, B)`
  set Sτ : ℂ → Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ := fun τ => reindex e e (Q * modelMat n τ * Q')
    with hSτ
  set Y : Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ := reindex e e (fromBlocks A 0 0 (-B')) with hYdef
  have hS0 : Sτ 0 = ilv A B' := by
    simp only [Sτ, ilv]
    congr 1
    simp only [Q, Q', modelMat, fromBlocks_multiply, zero_smul, Matrix.mul_zero, Matrix.zero_mul,
      add_zero, zero_add, Matrix.mul_neg, Matrix.neg_mul, hAJ, hBJ, neg_neg, neg_zero]
  have hY : Y = reindex e e (Q * fromBlocks (shiftMat n) 0 0 (shiftMat n) * Q') := by
    simp only [Y]
    congr 1
    simp only [Q, Q', fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
      hAJ, hBJ]
  have hYnil : IsNilpotent Y := by
    refine ⟨n, ?_⟩
    rw [hYdef, reindex_eq_reindexAlgEquiv, ← map_pow, fromBlocks_diagonal_pow,
      hA.1.pow_eq_zero, hB.1.pow_eq_zero, fromBlocks_zero, map_zero]
  have hshift : ∀ τ ≠ 0, ShiftLike (Sτ τ) := by
    intro τ hτ
    have h := (shiftLike_reindex_modelMat (n := n) hτ).conj (lowerTri_reindex_fromBlocks hPAl hPBl)
      (lowerTri_reindex_fromBlocks hPA'l hPB'l)
      (by rw [reindex_mul_reindex, ← hQ', ← hQ, hQ1, reindex_eq_reindexAlgEquiv, map_one])
    rwa [reindex_mul_reindex, reindex_mul_reindex] at h
  have hcomm : ∀ τ, Commute (Sτ τ) Y := by
    intro τ
    rw [hY]
    exact (commute_conj hQ1 (modelMat_commute τ)).map (reindexAlgEquiv ℂ ℂ e)
  -- the lifts `p((S₀+Y)/2) + q((S₀-Y)/2)`
  set L : ι → ℂ → Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ := fun i τ =>
    aeval ((1 / 2 : ℂ) • (Sτ τ + Y)) (p i) + aeval ((1 / 2 : ℂ) • (Sτ τ - Y)) (q i) with hL
  have hcS : Continuous Sτ := by
    simp only [hSτ, modelMat]
    fun_prop
  have hL0 : ∀ i, L i 0 = ilv (aeval A (p i)) (aeval B' (q i)) := by
    intro i
    have h1 : (1 / 2 : ℂ) • (Sτ 0 + Y) = ilv A 0 := by
      rw [hS0, ilv, ilv, hYdef, reindex_eq_reindexAlgEquiv, reindex_eq_reindexAlgEquiv,
        reindex_eq_reindexAlgEquiv, ← map_add, ← map_smul, fromBlocks_add, fromBlocks_smul]
      simp only [half_smul_add_self, add_zero, smul_zero, add_neg_cancel]
    have h2 : (1 / 2 : ℂ) • (Sτ 0 - Y) = ilv 0 B' := by
      rw [hS0, ilv, ilv, hYdef, reindex_eq_reindexAlgEquiv, reindex_eq_reindexAlgEquiv,
        reindex_eq_reindexAlgEquiv, ← map_sub, ← map_smul, fromBlocks_sub', fromBlocks_smul]
      simp only [sub_self, sub_neg_eq_add, half_smul_add_self, smul_zero]
    simp only [hL, h1, h2, aeval_ilv, aeval_zero_of_coeff_zero (hp i),
      aeval_zero_of_coeff_zero (hq i), ilv_add, add_zero, zero_add]
  have hev : ∀ᶠ τ in 𝓝 (0 : ℂ), Sτ τ ∈ U ∧ ∀ i, L i τ ∈ G i := by
    refine Filter.Eventually.and ?_ (Filter.eventually_all.2 fun i => ?_)
    · exact hcS.tendsto 0 (by rw [hS0]; exact hU)
    · have hc : Continuous (L i) := by
        simp only [hL]
        fun_prop
      exact hc.tendsto 0 (by rw [hL0 i]; exact hG i)
  have hev' : ∀ᶠ τ in 𝓝[≠] (0 : ℂ), (Sτ τ ∈ U ∧ ∀ i, L i τ ∈ G i) ∧ τ ≠ 0 :=
    (hev.filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin
  obtain ⟨τ, ⟨hτU, hτG⟩, hτ0⟩ := hev'.exists
  have hS := hshift τ hτ0
  obtain ⟨g, hg0, hgY⟩ := exists_eq_aeval_coeff_zero hS.exists_aeval_mulVec_e0 (hcomm τ)
    hS.1.isNilpotent hYnil
  refine ⟨Sτ τ, hτU, hS, fun i => ⟨(p i).comp (C (1 / 2) * (X + g)) +
    (q i).comp (C (1 / 2) * (X - g)), ?_, ?_⟩⟩
  · rw [coeff_add, coeff_zero_eq_eval_zero, coeff_zero_eq_eval_zero, eval_comp, eval_comp]
    simp only [eval_mul, eval_C, eval_add, eval_sub, eval_X, ← coeff_zero_eq_eval_zero, hg0,
      add_zero, sub_zero, mul_zero, hp i, hq i]
  · have : aeval (Sτ τ) ((p i).comp (C (1 / 2) * (X + g)) + (q i).comp (C (1 / 2) * (X - g))) =
        L i τ := by
      rw [map_add, aeval_comp, aeval_comp]
      simp only [hL, map_mul, map_add, map_sub, aeval_C, aeval_X, ← hgY,
        Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
    rw [this]
    exact hτG i

/-- **The binary operation.** For strictly lower triangular `C₁, C₂`, every neighbourhood of
`diag(C₁, C₂)` (interleaved order) contains a `ShiftLike` matrix `S` such that, for each of
finitely many pairs `(p_i, q_i)` without constant terms, some polynomial in `S` without constant
term lies in a prescribed neighbourhood of `diag(p_i(C₁), q_i(C₂))`. -/
theorem binop {C₁ C₂ : Matrix (Fin n) (Fin n) ℂ} (h₁ : StrictLower C₁) (h₂ : StrictLower C₂)
    {ι : Type*} [Finite ι] (p q : ι → ℂ[X]) (hp : ∀ i, (p i).coeff 0 = 0)
    (hq : ∀ i, (q i).coeff 0 = 0) {U : Set (Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ)}
    (hU : U ∈ 𝓝 (ilv C₁ C₂)) {G : ι → Set (Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ)}
    (hG : ∀ i, G i ∈ 𝓝 (ilv (aeval C₁ (p i)) (aeval C₂ (q i)))) :
    ∃ S ∈ U, ShiftLike S ∧ ∀ i, ∃ f : ℂ[X], f.coeff 0 = 0 ∧ aeval S f ∈ G i := by
  set A : ℂ → Matrix (Fin n) (Fin n) ℂ := fun η => C₁ + η • fillMat C₁ with hAdef
  set B : ℂ → Matrix (Fin n) (Fin n) ℂ := fun η => C₂ + η • fillMat C₂ with hBdef
  have hcA : Continuous A := by simp only [hAdef]; fun_prop
  have hcB : Continuous B := by simp only [hBdef]; fun_prop
  have hev : ∀ᶠ η in 𝓝 (0 : ℂ), ilv (A η) (B η) ∈ interior U ∧
      ∀ i, ilv (aeval (A η) (p i)) (aeval (B η) (q i)) ∈ interior (G i) := by
    refine Filter.Eventually.and ?_ (Filter.eventually_all.2 fun i => ?_)
    · have hc : Continuous fun η => ilv (A η) (B η) := continuous_ilv.comp (hcA.prodMk hcB)
      have := hc.tendsto 0
      simp only [hAdef, hBdef, zero_smul, add_zero] at this
      exact this (interior_mem_nhds.2 hU)
    · have hc : Continuous fun η => ilv (aeval (A η) (p i)) (aeval (B η) (q i)) :=
        continuous_ilv.comp
          (((p i).continuous_aeval.comp hcA).prodMk ((q i).continuous_aeval.comp hcB))
      have := hc.tendsto 0
      simp only [hAdef, hBdef, zero_smul, add_zero] at this
      exact this (interior_mem_nhds.2 (hG i))
  have hev' : ∀ᶠ η in 𝓝[≠] (0 : ℂ), (ilv (A η) (B η) ∈ interior U ∧
      ∀ i, ilv (aeval (A η) (p i)) (aeval (B η) (q i)) ∈ interior (G i)) ∧ η ≠ 0 :=
    (hev.filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin
  obtain ⟨η, ⟨hηU, hηG⟩, hη0⟩ := hev'.exists
  obtain ⟨S, hSU, hS, hSG⟩ := binop_shiftLike (h₁.shiftLike_add_fill hη0)
    (h₂.shiftLike_add_fill hη0) p q hp hq (isOpen_interior.mem_nhds hηU)
    (fun i => isOpen_interior.mem_nhds (hηG i))
  exact ⟨S, interior_subset hSU, hS, fun i => (hSG i).imp fun f hf => ⟨hf.1, interior_subset hf.2⟩⟩

end TransitiveOperators
