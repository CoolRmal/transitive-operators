module

public import TransitiveOperators.Adjoint.Coords
public import TransitiveOperators.Adjoint.Weights
public import TransitiveOperators.SeqSpace.Construction
public import TransitiveOperators.Spectrum.FunLp

/-!
# An operator on `c₀` transitive together with its adjoint on `ℓ^1` (§9)

Manuscript l. 1904–1993, Theorem 9.1: for every nonempty compact connected `K ⊆ ℂ` there is an
operator `T` on `c₀` with `σ(T) = K` such that `T` and its Banach adjoint `S = T^*` on
`ℓ^1 = c₀^*` (for the pairing `⟨f, x⟩ = ∑ f_i x_i`) are both transitive.

The operator (`c0AdjointTransitive_of_normalized`, for normalized `K`) is the limit operator of
the `c₀` construction of §5/§7 (`p = ∞`, `α_m = 1/(m+2)`) with the weights `ω_m = √(m+1)` on the
difference coordinates (`seqWeights_sqrtOmega`):

* `σ(T) = K` and the transitivity of `T` are the limit argument of the sequence-space record
  (`SeqRecord.spectrum_subset`, `SeqRecord.subset_spectrum`, `SeqRecord.isTransitive`), which
  only needs the weight certificate;
* `S` is the adjoint (`exists_adjoint_c0`, `(S f)_i = ⟨f, T e_i⟩`);
* `S` is transitive (l. 1910–1916, 1975–1993): let `f ≠ 0` and let a functional `ψ ≠ 0` on
  `ℓ^1` annihilate the polynomial orbit of `f` under `S`. Then `ψ` is a nonzero bounded sequence
  `x` (`exists_bounded_rep_seqLp_one`), the truncations of `x` form a nonzero bounded thread
  (`InitCoords.coordThread`), and `⟨f, ·⟩` annihilates the orbit of this thread under `T` in the
  limit (`pairC0_aeval_adjoint`) and has small tails (`InitCoords.norm_pairC0_le_tail`). So
  `⟨f, ·⟩ = 0` by the weak-star cyclicity of bounded threads (`SeqRecord.eq_zero_of_thread`), and
  `f = 0`, a contradiction. Hence no nonzero functional annihilates the orbit of `f ≠ 0`, and
  Hahn–Banach (`isTransitive_of_forall_dual`) excludes every nontrivial norm-closed
  `S`-invariant subspace.

`c0AndAdjointTransitive` (the target `c0_and_adjoint_transitive` of `Main.lean`) moves a general
`K` to a normalized one by an affine map and back by the polynomial `a⁻¹ (X - b)` in `T` and in
`S`, which keeps the adjoint relation.
-/

@[expose] public section

noncomputable section

open Filter Topology Polynomial
open scoped ENNReal Pointwise

namespace TransitiveOperators

/-- **§9 for normalized sets** `0 ∈ K ⊆ closedBall (-1) 1`. -/
theorem c0AdjointTransitive_of_normalized {K : Set ℂ} (hK : IsCompact K) (hKc : IsConnected K)
    (h0 : (0 : ℂ) ∈ K) (hK1 : K ⊆ Metric.closedBall (-1) 1) :
    ∃ (T : C0 →L[ℂ] C0) (S : SeqLp 1 →L[ℂ] SeqLp 1),
      spectrum ℂ T = K ∧ IsTransitive T ∧ IsTransitive S ∧
      ∀ (f : SeqLp 1) (x : C0), ∑' i, (S f) i * x i = ∑' i, f i * (T x) i := by
  have hw := seqWeights_sqrtOmega
  obtain ⟨𝔯, ⟨c⟩⟩ := exists_seqRecord ⊤ lpAlpha sqrtOmega hw.α_pos hw.α_lt_one hw.ω_pos hK hKc
    h0 hK1
  obtain ⟨R, hR⟩ := 𝔯.exists_ref c.towerEmbeddingC0
  obtain ⟨T, hT⟩ := 𝔯.exists_tendsto_R hR
  obtain ⟨S, hS⟩ := exists_adjoint_c0 T
  refine ⟨T, S, (𝔯.spectrum_subset hR hT hK hKc.nonempty).antisymm (𝔯.subset_spectrum hR hT),
    𝔯.isTransitive hR hT hw, isTransitive_of_forall_dual S fun f hf ψ hψ => ?_, hS⟩
  -- `ψ` is a bounded sequence `x`; if `ψ ≠ 0`, the truncations of `x` are a nonzero thread
  obtain ⟨x, hxb, hxψ⟩ := exists_bounded_rep_seqLp_one ψ
  by_contra hψ0
  have hx0 : ∃ i, x i ≠ 0 := by
    by_contra hx
    exact hψ0 (ContinuousLinearMap.ext fun g => by simp [hxψ g, not_exists_not.1 hx])
  refine hf (eq_zero_of_pairC0_eq_zero (𝔯.eq_zero_of_thread hR hT hw tendsto_sqrtOmega
    (c.isThread_coordThread x) (c.norm_coordThread_le hxb) (c.exists_coordThread_ne_zero hx0)
    (pairC0 f) (fun N => tsum_nonneg fun i => norm_nonneg _) (c.tendsto_tail f)
    (fun N K z hz => c.norm_pairC0_le_tail f N K z hz) fun g => ?_))
  -- `⟨f, g(T) x_m⟩ = ⟨g(S) f, x_m⟩` is a partial sum of `ψ (g(S) f) = 0`
  have hlim : Tendsto (fun n => ∑ i ∈ Finset.range n, (aeval S g f) i * x i) atTop
      (𝓝 (ψ (aeval S g f))) := by
    rw [hxψ]
    exact (summable_seqLp_one_mul _ hxb).tendsto_sum_tsum_nat
  rw [hψ g] at hlim
  refine (hlim.comp c.d_tendsto).congr fun m => ?_
  rw [Function.comp_apply, ← pairC0_finC0, ← c.towerEmbeddingC0_coordThread,
    pairC0_aeval_adjoint hS]

/-- The inverse affine map `w ↦ a⁻¹ (w - b)` moves the spectrum back (as in
`spectraOfTransitiveAreContinua_of_normalized`). -/
theorem spectrum_affine_inv {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [CompleteSpace X] [Nontrivial X] {T : X →L[ℂ] X} {K : Set ℂ} {a b : ℂ} (ha : a ≠ 0)
    (hσ : spectrum ℂ T = (fun z => a * z + b) '' K) :
    spectrum ℂ (a⁻¹ • (T - algebraMap ℂ (X →L[ℂ] X) b)) = K := by
  have hsmul : spectrum ℂ (a⁻¹ • (T - algebraMap ℂ (X →L[ℂ] X) b)) =
      a⁻¹ • spectrum ℂ (T - algebraMap ℂ (X →L[ℂ] X) b) :=
    spectrum.smul_eq_smul _ _ (spectrum.nonempty _)
  rw [hsmul, ← spectrum.sub_singleton_eq, hσ]
  ext w
  simp only [Set.mem_smul_set, Set.sub_singleton, Set.mem_image, smul_eq_mul]
  constructor
  · rintro ⟨_, ⟨_, ⟨z, hz, rfl⟩, rfl⟩, rfl⟩
    simpa [ha] using hz
  · intro hw
    exact ⟨_, ⟨_, ⟨w, hw, rfl⟩, rfl⟩, by simp [ha]⟩

/-- **An operator on `c₀` transitive together with its adjoint on `ℓ^1`** (§9, Theorem 9.1):
the statement of `c0_and_adjoint_transitive`. -/
theorem c0AndAdjointTransitive (K : Set ℂ) (hK : IsCompact K) (hK' : IsConnected K) :
    ∃ (T : C0 →L[ℂ] C0) (S : SeqLp 1 →L[ℂ] SeqLp 1),
      spectrum ℂ T = K ∧ IsTransitive T ∧ IsTransitive S ∧
      ∀ (f : SeqLp 1) (x : C0), ∑' i, (S f) i * x i = ∑' i, f i * (T x) i := by
  have := nontrivial_c0
  obtain ⟨a, b, ha, hsub, h0⟩ := exists_affine_normalize hK hK'.nonempty
  have hcont : Continuous fun z : ℂ => a * z + b := by fun_prop
  obtain ⟨T, S, hσ, hT, hS, hTS⟩ := c0AdjointTransitive_of_normalized (hK.image hcont)
    (hK'.image _ hcont.continuousOn) h0 hsub
  -- move back by the inverse affine map `w ↦ a⁻¹ (w - b)`, a polynomial in `T` and in `S`
  have hq : ∀ {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y] (A : Y →L[ℂ] Y),
      aeval A (C a⁻¹ * (X - C b)) = a⁻¹ • (A - algebraMap ℂ (Y →L[ℂ] Y) b) := fun A => by
    rw [map_mul, aeval_C, map_sub, aeval_X, aeval_C, Algebra.smul_def]
  refine ⟨aeval T (C a⁻¹ * (X - C b)), aeval S (C a⁻¹ * (X - C b)), ?_, ?_, ?_, fun f x => ?_⟩
  rotate_left 3
  · have h := pairC0_aeval_adjoint hTS (C a⁻¹ * (X - C b)) f x
    rwa [pairC0_apply, pairC0_apply] at h
  · rw [hq]
    exact spectrum_affine_inv ha hσ
  · rw [hq]
    exact (isTransitive_smul_iff _ (inv_ne_zero ha)).mpr
      ((isTransitive_sub_algebraMap_iff T b).mpr hT)
  · rw [hq]
    exact (isTransitive_smul_iff _ (inv_ne_zero ha)).mpr
      ((isTransitive_sub_algebraMap_iff S b).mpr hS)

end TransitiveOperators
