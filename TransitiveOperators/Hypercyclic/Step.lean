module

public import TransitiveOperators.Spectrum.ConstructionStep
public import TransitiveOperators.Hypercyclic.Enlarge
public import TransitiveOperators.Hypercyclic.PowerLemma
public import TransitiveOperators.Hypercyclic.Orbit

/-!
# One step of the power recursion (§10 merged into the steps of §3 at `K = {0}`)

The recursion of `Spectrum/Construction.lean` at `K = {0}`, with the power stage of the draft
merged into each ordinary step. The state at level `m` is a `PowStage`: a `Stage` of §7 together
with the radius `rreq` that the power stage of step `m - 1` requests of level `m` (field
`PowRecord.lip_le`: the future increments must be small against the Lipschitz constant of
`z ↦ e^{i μ z}` on the ball of radius `6`, a requirement on *later* steps that the numbers of a
`Stage` cannot carry, since `StepOut.rmin_eq` fixes `rmin` of the next stage). One step produces a
`PowStepOut`: a `StepOut` at `K = {0}` with `V = 0` and `r ≤ rreq`, plus the data of the power
stage of the step: time `μ`, Taylor degree `deg`, tolerance `ξ = (1/2)^m`, the estimates `est`,
`bnd`, and the request `rreq'` for the next level.

## The step (`exists_powStepOut`), in the order of choices

Stage `st` at level `m` with nilpotent `T` on `d` coordinates, `P = sched m`, `ξ = (1/2)^m`.

0. *No middle block*: `L = 2 d + 1`, `U = 0` (no path lemma at `K = {0}`), `V = 0`. Then `res_V`,
   `eig` (any unit vector of the middle) and `poly` (`aeval 0 q = 0` for `q(0) = 0`) are trivial.
1. *Resolvent bound, modified representatives, radius*: `exists_stepNumbers` at `K = {0}`, with
   the radius capped by `st.rreq`.
2. *Coupling*: `θ = (1/2)^(m+2) min st.rmin r`, `ηl = (1/2)^(m+2) st.etaFac`; a basis `fs` of
   the actions of `T` with constant `Clin` (`exists_lift_basis`, from `T` alone); Lemma 2A with
   `V₁ = V₂ = 0`, tolerance `θ / 2` and lift tolerance `ηl / (2 Clin)` (`exists_powCoupling`)
   gives a nilpotent `S'` on `Fin (4 L)` with exact reachability of the last slot; fix lifts
   `ks i`, `ks' i` of the basis pairs `(fs i (T), 0)`, `(0, fs i (T))` for `S'`.
3. *Margins*, chosen on the old step, before the number `N` of new coordinates is known:
   `exists_intro_family` for `S'` (with `(1/2)^m / 8`) gives finitely many witnesses `F`; put
   `η = min (θ / 2) δlift ((1/2)^m / 8 / (ΛF + 1)) (ξ / 4 / (lipConst P 6 + 1))`, where
   `ΛF = ∑_{f ∈ F} lipConst f 6` and `δlift ≤ ηl ‖fs i (T)‖ / (2 Clin (lipConst (ks i) 6 +
   lipConst (ks' i) 6 + 1))` for all `i`. These margins only involve polynomials and the number
   `‖s - S' ⊕ 0‖`, so they transfer to the enlarged step on `Fin (4 L) ⊕ Fin N` whatever `N` is
   (`f(S' ⊕ 0) = f(S') ⊕ 0` for `f(0) = 0`, and the targets and `diag` of the enlarged step are
   those of the old step `⊕ 0`: `Hypercyclic/Enlarge.lean`). A margin obtained from an
   existential perturbation lemma applied to the enlarged step would depend on `N`, which is
   chosen after it: circular.
4. *Power stage*: `exists_powerBlock` for `S'`, `P` and `η` gives `μ₀`; take `μ = μ₀`, and `N`,
   `s`, `Z`. Then `T' = s` reindexed to `Fin (4 L + N)`, children the two slots.
5. *Degree and request*: `deg` with `expTail (6 μ) deg ≤ ξ / 4` (`exists_expTail_le`);
   `rreq' = ξ / (lipConst (expPoly (μ i) deg - 1) 6 + 1)`.

The fields: `inc` from `η + θ / 2 ≤ θ` (`norm_matOp_reindex_sub_diag_le`); `lift` from
`OrdStep.lift_of_basis` on the enlarged step (the basis lifts `ks i (T') ≈ ks i (S') ⊕ 0` have
tolerance `2 · ηl / (2 Clin)`, `norm_aeval_reindex_sub_diag_le`, so every pair has tolerance
`Clin · ηl / Clin = ηl`); `intro` from `intro_of_family` and `exists_intro_enlarge`
(`(1/2)^m/8 + (1/2)^m/8 = (1/2)^m/4`, `Mbd = ∑_{f ∈ F} ‖f(S')‖ + 1`); `est`
(`norm_aeval_reindex_J_le`): on `J x` (supported in the old coordinates)
`E(T') - 1 - P(T') = (E(T') - ((1 + P(S')) ⊕ Z)) + (0 ⊕ (Z - 1)) + (P(S' ⊕ 0) - P(T'))` for the
Taylor polynomial `E`; the middle term vanishes on `J x`, so the error is at most
`ξ / 4 + η + lipConst P 6 · η ≤ ξ`; `bnd` (`norm_aeval_reindex_sub_one_le`):
`‖E(T') - 1‖ ≤ ξ / 4 + η + max (‖P(S')‖, ‖Z‖ + 1) ≤ powBound 5 P`.
`‖T'‖ ≤ 5 - (1/2)^(m+1)` as in `exists_stepOut`.
-/

@[expose] public section

noncomputable section

open Polynomial Matrix
open scoped ENNReal

namespace TransitiveOperators

section stable

variable {p : ℝ≥0∞} {E M E' : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E] [NormedAddCommGroup M] [NormedSpace ℂ M] [FiniteDimensional ℂ M]
  [NormedAddCommGroup E'] [NormedSpace ℂ E'] [FiniteDimensional ℂ E'] (S : OrdStep p E M E')

omit [FiniteDimensional ℂ E] [FiniteDimensional ℂ M] [FiniteDimensional ℂ E'] in
/-- Finitely many witnesses survive a perturbation of `t` that is small against their Lipschitz
constants. -/
theorem OrdStep.intro_of_family {t t' : E' →L[ℂ] E'} {F : Finset ℂ[X]} {ε C δ : ℝ}
    (hF : ∀ b : E, ‖b‖ = 1 → ∀ z : E', ∃ f ∈ F, ‖aeval t f z - S.target b z‖ ≤ ε * ‖z‖)
    (ht : ‖t‖ ≤ C) (ht' : ‖t'‖ ≤ C) (hδ : ∀ f ∈ F, lipConst f C * ‖t' - t‖ ≤ δ)
    (b : E) (hb : ‖b‖ = 1) (z : E') :
    ∃ f ∈ F, ‖aeval t' f‖ ≤ ‖aeval t f‖ + δ ∧
      ‖aeval t' f z - S.target b z‖ ≤ (ε + δ) * ‖z‖ := by
  obtain ⟨f, hfF, hf⟩ := hF b hb z
  have hd : ‖aeval t' f - aeval t f‖ ≤ δ := (norm_aeval_sub_aeval_le f ht' ht).trans (hδ f hfF)
  refine ⟨f, hfF, ?_, ?_⟩
  · calc ‖aeval t' f‖ = ‖aeval t f + (aeval t' f - aeval t f)‖ := by congr 1; abel
      _ ≤ ‖aeval t f‖ + ‖aeval t' f - aeval t f‖ := norm_add_le _ _
      _ ≤ ‖aeval t f‖ + δ := by linarith
  · calc ‖aeval t' f z - S.target b z‖ =
          ‖(aeval t' f - aeval t f) z + (aeval t f z - S.target b z)‖ := by
          rw [_root_.sub_apply]; congr 1; abel
      _ ≤ ‖(aeval t' f - aeval t f) z‖ + ‖aeval t f z - S.target b z‖ := norm_add_le _ _
      _ ≤ δ * ‖z‖ + ε * ‖z‖ := add_le_add (((aeval t' f - aeval t f).le_opNorm z).trans
          (mul_le_mul_of_nonneg_right hd (norm_nonneg _))) hf
      _ = (ε + δ) * ‖z‖ := by ring

/-- **A basis of the actions `f(t)`, `f(0) = 0`, with coefficients bounded by the operator
norm.** The actions form a finite-dimensional space; take a basis `fs i (t)` of it, and use the
equivalence of the operator norm with the norm `∑ ‖a i‖ ‖fs i (t)‖` (the argument at the start of
the proof of `exists_pairs_linearLift`). The constant `Clin` depends on `t` only, so the power
step can fix it before it knows the enlarged step. -/
theorem exists_lift_basis (t : E →L[ℂ] E) :
    ∃ (Clin : ℝ) (n : ℕ) (fs : Fin n → ℂ[X]), 1 ≤ Clin ∧ (∀ i, (fs i).coeff 0 = 0) ∧
      (∀ i, aeval t (fs i) ≠ 0) ∧ ∀ f : ℂ[X], f.coeff 0 = 0 → ∃ a : Fin n → ℂ,
        aeval t f = ∑ i, a i • aeval t (fs i) ∧
        ∑ i, ‖a i‖ * ‖aeval t (fs i)‖ ≤ Clin * ‖aeval t f‖ := by
  -- the actions `f(t)`, `f(0) = 0`, form a finite-dimensional space `W`
  let Λ : ℂ[X] →ₗ[ℂ] (E →L[ℂ] E) := (aeval t).toLinearMap ∘ₗ LinearMap.mulLeft ℂ X
  let W := LinearMap.range Λ
  -- a basis of `W`, realized by polynomials `X * P k`
  have : Module.Free ℂ W := Module.Free.of_divisionRing ℂ W
  let b := Module.finBasis ℂ W
  choose P hP using fun k => (b k).2
  -- the coordinates in this basis are bounded by the operator norm
  obtain ⟨C, hC0, hC⟩ : ∃ C : ℝ, 0 ≤ C ∧ ∀ w : W, ∑ k, ‖b.equivFun w k‖ ≤ C * ‖(w : _)‖ := by
    -- extend the coordinate functionals to the whole (finite-dimensional) operator space
    choose φ hφ using fun k => LinearMap.exists_extend (b.coord k)
    refine ⟨∑ k, ‖LinearMap.toContinuousLinearMap (φ k)‖, by positivity, fun w => ?_⟩
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun k _ => ?_
    have h1 : b.equivFun w k = LinearMap.toContinuousLinearMap (φ k) w := by
      rw [LinearMap.coe_toContinuousLinearMap', Module.Basis.equivFun_apply,
        ← Module.Basis.coord_apply, ← hφ k]
      rfl
    rw [h1]
    exact (LinearMap.toContinuousLinearMap (φ k)).le_opNorm _
  -- the norms of the basis vectors are at most their sum
  have hb : ∀ k, ‖(b k : E →L[ℂ] E)‖ ≤ ∑ j, ‖(b j : E →L[ℂ] E)‖ := fun k =>
    Finset.single_le_sum (f := fun j => ‖(b j : E →L[ℂ] E)‖) (fun _ _ => norm_nonneg _)
      (Finset.mem_univ k)
  refine ⟨max 1 ((∑ j, ‖(b j : E →L[ℂ] E)‖) * C), Module.finrank ℂ W, fun k => X * P k,
    le_max_left _ _, fun k => by simp, fun k h => b.ne_zero k ?_, fun f hf => ?_⟩
  · rw [← Submodule.coe_eq_zero, ← hP k]
    exact h
  obtain ⟨f₁, rfl⟩ := X_dvd_iff.mpr hf
  set w₁ : W := ⟨Λ f₁, LinearMap.mem_range_self Λ f₁⟩
  refine ⟨b.equivFun w₁, ?_, ?_⟩
  · have h1 := congrArg Subtype.val (b.sum_equivFun w₁)
    simp only [Submodule.coe_sum, Submodule.coe_smul, ← hP] at h1
    exact h1.symm
  calc ∑ k, ‖b.equivFun w₁ k‖ * ‖aeval t (X * P k)‖
      ≤ ∑ k, ‖b.equivFun w₁ k‖ * ∑ j, ‖(b j : E →L[ℂ] E)‖ := by
        refine Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        change ‖Λ (P k)‖ ≤ _
        rw [hP k]
        exact hb k
    _ = (∑ j, ‖(b j : E →L[ℂ] E)‖) * ∑ k, ‖b.equivFun w₁ k‖ := by
        rw [← Finset.sum_mul, mul_comm]
    _ ≤ (∑ j, ‖(b j : E →L[ℂ] E)‖) * (C * ‖Λ f₁‖) :=
        mul_le_mul_of_nonneg_left (hC w₁) (Finset.sum_nonneg fun _ _ => norm_nonneg _)
    _ = (∑ j, ‖(b j : E →L[ℂ] E)‖) * C * ‖aeval t (X * f₁)‖ := by
        rw [mul_assoc]
        rfl
    _ ≤ max 1 ((∑ j, ‖(b j : E →L[ℂ] E)‖) * C) * ‖aeval t (X * f₁)‖ :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)

/-- **Linear lifts.** If the pairs `(fs i (t), 0)` and `(0, fs i (t))` of a basis as in
`exists_lift_basis` have lifts `ks i (s)`, `ks' i (s)` of relative tolerance `η`, then every pair
`(f(t), g(t))` has the lift `∑ (a i ks i + b i ks' i)(s)` of tolerance `Clin η`. Only finitely
many lifts are involved, so this survives perturbations of `s` that are small against their
Lipschitz constants, and extra middle coordinates on which `s` vanishes do not matter. -/
theorem OrdStep.lift_of_basis {t : E →L[ℂ] E} {s : E' →L[ℂ] E'} {Clin η : ℝ} {n : ℕ}
    {fs ks ks' : Fin n → ℂ[X]}
    (hbasis : ∀ f : ℂ[X], f.coeff 0 = 0 → ∃ a : Fin n → ℂ,
      aeval t f = ∑ i, a i • aeval t (fs i) ∧
      ∑ i, ‖a i‖ * ‖aeval t (fs i)‖ ≤ Clin * ‖aeval t f‖)
    (hks : ∀ i, (ks i).coeff 0 = 0) (hks' : ∀ i, (ks' i).coeff 0 = 0) (hη : 0 ≤ η)
    (hk : ∀ i, ‖aeval s (ks i) - S.diag (aeval t (fs i)) 0 0‖ ≤ η * ‖aeval t (fs i)‖)
    (hk' : ∀ i, ‖aeval s (ks' i) - S.diag 0 0 (aeval t (fs i))‖ ≤ η * ‖aeval t (fs i)‖)
    (f g : ℂ[X]) (hf : f.coeff 0 = 0) (hg : g.coeff 0 = 0) :
    ∃ k : ℂ[X], k.coeff 0 = 0 ∧
      ‖aeval s k - S.diag (aeval t f) 0 (aeval t g)‖ ≤
        Clin * η * (‖aeval t f‖ + ‖aeval t g‖) := by
  obtain ⟨a, haf, ha⟩ := hbasis f hf
  obtain ⟨b, hbg, hb⟩ := hbasis g hg
  refine ⟨∑ i, (a i • ks i + b i • ks' i), ?_, ?_⟩
  · simp [hks, hks']
  -- `(A, B) ↦ diag A 0 B` is linear
  let Φ : (E →L[ℂ] E) × (E →L[ℂ] E) →ₗ[ℂ] (E' →L[ℂ] E') :=
    { toFun := fun AB => S.diag AB.1 0 AB.2
      map_add' := fun AB AB' => by rw [S.diag_add, add_zero]; rfl
      map_smul' := fun r AB => by rw [RingHom.id_apply, S.diag_smul, smul_zero]; rfl }
  have hΦ : ∀ A B, Φ (A, B) = S.diag A 0 B := fun _ _ => rfl
  have hpair : (aeval t f, aeval t g) = ∑ i, (a i • (aeval t (fs i), (0 : E →L[ℂ] E)) +
      b i • ((0 : E →L[ℂ] E), aeval t (fs i))) := by
    refine Prod.ext ?_ ?_ <;> simp [haf, hbg, Prod.fst_sum, Prod.snd_sum]
  have hdiag : S.diag (aeval t f) 0 (aeval t g) =
      ∑ i, (a i • S.diag (aeval t (fs i)) 0 0 + b i • S.diag 0 0 (aeval t (fs i))) := by
    rw [← hΦ, hpair, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_add, map_smul, map_smul, hΦ, hΦ]
  have heq : aeval s (∑ i, (a i • ks i + b i • ks' i)) - S.diag (aeval t f) 0 (aeval t g) =
      ∑ i, (a i • (aeval s (ks i) - S.diag (aeval t (fs i)) 0 0) +
        b i • (aeval s (ks' i) - S.diag 0 0 (aeval t (fs i)))) := by
    rw [hdiag, map_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [map_add, map_smul, smul_sub]
    abel
  rw [heq]
  calc _ ≤ ∑ i, (‖a i‖ * (η * ‖aeval t (fs i)‖) + ‖b i‖ * (η * ‖aeval t (fs i)‖)) := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [norm_smul]; exact mul_le_mul_of_nonneg_left (hk i) (norm_nonneg _)
        · rw [norm_smul]; exact mul_le_mul_of_nonneg_left (hk' i) (norm_nonneg _)
    _ = η * (∑ i, ‖a i‖ * ‖aeval t (fs i)‖) + η * (∑ i, ‖b i‖ * ‖aeval t (fs i)‖) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        ring
    _ ≤ η * (Clin * ‖aeval t f‖) + η * (Clin * ‖aeval t g‖) :=
        add_le_add (mul_le_mul_of_nonneg_left ha hη) (mul_le_mul_of_nonneg_left hb hη)
    _ = Clin * η * (‖aeval t f‖ + ‖aeval t g‖) := by ring

end stable

/-- Finitely many positive numbers have a positive lower bound. -/
theorem exists_pos_forall_le {ι : Type*} [Finite ι] (a : ι → ℝ) (ha : ∀ i, 0 < a i) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ i, δ ≤ a i := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact ⟨1, one_pos, fun i => isEmptyElim i⟩
  · obtain ⟨i₀, hi₀⟩ := Finite.exists_min a
    exact ⟨a i₀, ha i₀, hi₀⟩

/-- `‖f(a)‖ ≤ ∑ |f_k| C^k` for `‖a‖ ≤ C`: the bound in `powBound`. -/
theorem norm_aeval_le_sum_coeff {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {a : V →L[ℂ] V} {C : ℝ} (ha : ‖a‖ ≤ C) (f : ℂ[X]) :
    ‖aeval a f‖ ≤ ∑ k ∈ f.support, ‖f.coeff k‖ * C ^ k := by
  have hsum : aeval a f = ∑ k ∈ f.support, f.coeff k • a ^ k := by
    rw [aeval_def, eval₂_eq_sum, Polynomial.sum_def]
    exact Finset.sum_congr rfl fun k _ => (Algebra.smul_def _ _).symm
  rw [hsum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  refine (norm_smul_le (f.coeff k) (a ^ k)).trans
    (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  rcases k with _ | k
  · rw [pow_zero, pow_zero]
    exact ContinuousLinearMap.norm_id_le
  · exact (norm_pow_le' a k.succ_pos).trans (pow_le_pow_left₀ (norm_nonneg _) ha _)

/-- **The coupling of a power step**: Lemma 2A without a middle block (`V₁ = V₂ = 0`), in the
language of the step `coordStep (slotCh h)`. -/
theorem exists_powCoupling (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤) {d L : ℕ} (h : 2 * d ≤ L)
    (t : Matrix (Fin d) (Fin d) ℂ) (ht : IsNilpotent t) {θ η : ℝ} (hθ : 0 < θ) (hη : 0 < η) :
    ∃ S' : Matrix (Fin (4 * L)) (Fin (4 * L)) ℂ, IsNilpotent S' ∧
      ‖matOp p S' - (coordStep p hp (slotCh h)).diag (matOp p t) 0 (matOp p t)‖ ≤ θ ∧
      (∀ f g : ℂ[X], f.coeff 0 = 0 → g.coeff 0 = 0 → ∃ k : ℂ[X], k.coeff 0 = 0 ∧
        ‖aeval (matOp p S') k -
            (coordStep p hp (slotCh h)).diag (aeval (matOp p t) f) 0 (aeval (matOp p t) g)‖ ≤
          η * (‖aeval (matOp p t) f‖ + ‖aeval (matOp p t) g‖)) ∧
      ∀ z : FinLp p (Fin (4 * L)), (coordStep p hp (slotCh h)).fst z ≠ 0 →
        ∀ w : FinLp p (Fin d), ∃ f : ℂ[X], f.coeff 0 = 0 ∧
          aeval (matOp p S') f z = (coordStep p hp (slotCh h)).tri 0 0 w := by
  obtain ⟨S, hScyc, hSinc, hSlift, hSreach⟩ :=
    lemma2A_op p h t ht 0 0 IsNilpotent.zero IsNilpotent.zero hθ hη
  refine ⟨reindex finProdFinEquiv finProdFinEquiv S, isNilpotent_reindex _ hScyc.1, ?_, ?_,
    reach_slotCh p hp h hSreach⟩
  · have hdiag := diag_matOp_slotBlocks p hp h t 0
    rw [matOp_zero, OrdStep.diag_zero] at hdiag
    rw [hdiag, ← matOp_sub, ← reindex_sub, norm_matOp_reindex, matOp_sub]
    exact hSinc
  · intro f g hf hg
    obtain ⟨k, hk0, hk⟩ := hSlift f g hf hg
    refine ⟨k, hk0, ?_⟩
    simp only [aeval_matOp]
    rw [aeval_reindex, diag_matOp_zero, ← matOp_sub, ← reindex_sub, norm_matOp_reindex,
      matOp_sub]
    exact hk

/-! ### The enlarged step

The power step appends `κ` new coordinates to the coordinates `ι` of a step of §7
(`σ : ι ⊕ κ ≃ ι''`, `Hypercyclic/Enlarge.lean`); the operator `s` of the power lemma lives on
`ι ⊕ κ` and is close to `S' ⊕ 0`. The transfers below only involve the old step, finitely many
polynomials and the number `‖s - S' ⊕ 0‖`, so they are uniform in the number of new
coordinates. -/

section enlarged

variable (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤) {ι₀ ι κ ι'' : Type*} [Fintype ι₀]
  [DecidableEq ι₀] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype ι'']
  [DecidableEq ι''] (ch : ι₀ × Fin 2 ↪ ι) (σ : ι ⊕ κ ≃ ι'') (S' : Matrix ι ι ℂ)
  (s : Matrix (ι ⊕ κ) (ι ⊕ κ) ℂ)

/-- The increment of the enlarged step. -/
theorem norm_matOp_reindex_sub_diag_le (A B : FinLp p ι₀ →L[ℂ] FinLp p ι₀) :
    ‖matOp p (reindex σ σ s) - (coordStep p hp (ch.trans (inlEmb σ))).diag A 0 B‖ ≤
      ‖matOp p (s - fromBlocks S' 0 0 (0 : Matrix κ κ ℂ))‖ +
        ‖matOp p S' - (coordStep p hp ch).diag A 0 B‖ := by
  have h : matOp p (reindex σ σ s) - (coordStep p hp (ch.trans (inlEmb σ))).diag A 0 B =
      matOp p (reindex σ σ (s - fromBlocks S' 0 0 (0 : Matrix κ κ ℂ))) +
        extOp p σ (matOp p S' - (coordStep p hp ch).diag A 0 B) := by
    rw [reindex_sub, matOp_sub, matOp_reindex_fromBlocks_zero, coordStep_trans_diag, extOp_sub]
    abel
  rw [h]
  refine (norm_add_le _ _).trans (add_le_add ?_ (norm_extOp_le p σ hp _))
  rw [norm_matOp_reindex]

/-- Lifts for the old step remain lifts for the enlarged step, up to their Lipschitz constants
times `‖s - S' ⊕ 0‖`. -/
theorem norm_aeval_reindex_sub_diag_le {C : ℝ} (hs : ‖matOp p s‖ ≤ C) (hS' : ‖matOp p S'‖ ≤ C)
    {k : ℂ[X]} (hk : k.coeff 0 = 0) (A B : FinLp p ι₀ →L[ℂ] FinLp p ι₀) :
    ‖aeval (matOp p (reindex σ σ s)) k - (coordStep p hp (ch.trans (inlEmb σ))).diag A 0 B‖ ≤
      lipConst k C * ‖matOp p (s - fromBlocks S' 0 0 (0 : Matrix κ κ ℂ))‖ +
        ‖aeval (matOp p S') k - (coordStep p hp ch).diag A 0 B‖ := by
  have hT' : ‖matOp p (reindex σ σ s)‖ ≤ C := by rwa [norm_matOp_reindex]
  have hT₀ : ‖matOp p (reindex σ σ (fromBlocks S' 0 0 (0 : Matrix κ κ ℂ)))‖ ≤ C := by
    rw [matOp_reindex_fromBlocks_zero]
    exact (norm_extOp_le p σ hp _).trans hS'
  have h : aeval (matOp p (reindex σ σ s)) k -
      (coordStep p hp (ch.trans (inlEmb σ))).diag A 0 B =
      (aeval (matOp p (reindex σ σ s)) k -
        aeval (matOp p (reindex σ σ (fromBlocks S' 0 0 (0 : Matrix κ κ ℂ)))) k) +
        extOp p σ (aeval (matOp p S') k - (coordStep p hp ch).diag A 0 B) := by
    rw [aeval_matOp_reindex_fromBlocks_zero p σ S' hk, coordStep_trans_diag, extOp_sub]
    abel
  rw [h]
  refine (norm_add_le _ _).trans (add_le_add ?_ (norm_extOp_le p σ hp _))
  refine (norm_aeval_sub_aeval_le k hT' hT₀).trans_eq ?_
  rw [← matOp_sub, ← reindex_sub, norm_matOp_reindex]

/-- Witnesses of a target family of the old step are witnesses for the enlarged step, for the
operator `S' ⊕ 0`. -/
theorem exists_intro_enlarge {F : Finset ℂ[X]} (hF0 : ∀ f ∈ F, f.coeff 0 = 0) {ε : ℝ}
    (hε : 0 ≤ ε)
    (hF : ∀ b : FinLp p ι₀, ‖b‖ = 1 → ∀ z : FinLp p ι, ∃ f ∈ F,
      ‖aeval (matOp p S') f z - (coordStep p hp ch).target b z‖ ≤ ε * ‖z‖)
    (b : FinLp p ι₀) (hb : ‖b‖ = 1) (z : FinLp p ι'') :
    ∃ f ∈ F, ‖aeval (matOp p (reindex σ σ (fromBlocks S' 0 0 (0 : Matrix κ κ ℂ)))) f z -
      (coordStep p hp (ch.trans (inlEmb σ))).target b z‖ ≤ ε * ‖z‖ := by
  obtain ⟨f, hfF, hf⟩ := hF b hb (resLp p σ z)
  refine ⟨f, hfF, ?_⟩
  rw [aeval_matOp_reindex_fromBlocks_zero p σ S' (hF0 f hfF), extOp_apply,
    coordStep_trans_target, ← map_sub, norm_extLp p σ hp]
  exact hf.trans (mul_le_mul_of_nonneg_left (norm_resLp_le p σ hp z) hε)

/-- **The power estimate on the old level**, from the block form `E(s) ≈ (1 + P(S')) ⊕ Z` of the
power lemma: the vectors `J x` live on the old coordinates, where `(1 + P(S')) ⊕ Z` acts as
`1 + P(S')`. -/
theorem norm_aeval_reindex_J_le (Z : Matrix κ κ ℂ) (E P : ℂ[X]) (hP : P.coeff 0 = 0) {C : ℝ}
    (hs : ‖matOp p s‖ ≤ C) (hS' : ‖matOp p S'‖ ≤ C) (x : FinLp p ι₀) :
    ‖aeval (matOp p (reindex σ σ s)) (E - 1 - P)
        ((coordStep p hp (ch.trans (inlEmb σ))).J x)‖ ≤
      (‖aeval (matOp p s) E - matOp p (fromBlocks (1 + aeval S' P) 0 0 Z)‖ +
        lipConst P C * ‖matOp p (s - fromBlocks S' 0 0 (0 : Matrix κ κ ℂ))‖) * ‖x‖ := by
  set v := (coordStep p hp ch).J x with hv
  have hT' : ‖matOp p (reindex σ σ s)‖ ≤ C := by rwa [norm_matOp_reindex]
  have hT₀ : ‖matOp p (reindex σ σ (fromBlocks S' 0 0 (0 : Matrix κ κ ℂ)))‖ ≤ C := by
    rw [matOp_reindex_fromBlocks_zero]
    exact (norm_extOp_le p σ hp _).trans hS'
  have hB : matOp p (reindex σ σ (fromBlocks (1 + aeval S' P) 0 0 Z)) (extLp p σ v) =
      extLp p σ v + extLp p σ (aeval (matOp p S') P v) := by
    rw [matOp_reindex_fromBlocks_extLp, matOp_add, matOp_one, ← aeval_matOp, add_apply,
      one_apply_eq_self, map_add]
  have h₀ : aeval (matOp p (reindex σ σ (fromBlocks S' 0 0 (0 : Matrix κ κ ℂ)))) P
      (extLp p σ v) = extLp p σ (aeval (matOp p S') P v) := by
    rw [aeval_matOp_reindex_fromBlocks_zero p σ S' hP, extOp_apply, resLp_extLp]
  have hsplit : aeval (matOp p (reindex σ σ s)) (E - 1 - P) (extLp p σ v) =
      (aeval (matOp p (reindex σ σ s)) E -
        matOp p (reindex σ σ (fromBlocks (1 + aeval S' P) 0 0 Z))) (extLp p σ v) -
      (aeval (matOp p (reindex σ σ s)) P -
        aeval (matOp p (reindex σ σ (fromBlocks S' 0 0 (0 : Matrix κ κ ℂ)))) P)
          (extLp p σ v) := by
    simp only [map_sub, map_one, sub_apply, one_apply_eq_self]
    rw [hB, h₀]
    abel
  have h1 : ‖aeval (matOp p (reindex σ σ s)) E -
      matOp p (reindex σ σ (fromBlocks (1 + aeval S' P) 0 0 Z))‖ =
      ‖aeval (matOp p s) E - matOp p (fromBlocks (1 + aeval S' P) 0 0 Z)‖ := by
    have h : aeval (matOp p (reindex σ σ s)) E -
        matOp p (reindex σ σ (fromBlocks (1 + aeval S' P) 0 0 Z)) =
        matOp p (reindex σ σ (aeval s E - fromBlocks (1 + aeval S' P) 0 0 Z)) := by
      rw [reindex_sub, matOp_sub, aeval_matOp p (reindex σ σ s), aeval_reindex]
    rw [h, norm_matOp_reindex, matOp_sub, aeval_matOp p s]
  have h2 : ‖aeval (matOp p (reindex σ σ s)) P -
      aeval (matOp p (reindex σ σ (fromBlocks S' 0 0 (0 : Matrix κ κ ℂ)))) P‖ ≤
      lipConst P C * ‖matOp p (s - fromBlocks S' 0 0 (0 : Matrix κ κ ℂ))‖ := by
    refine (norm_aeval_sub_aeval_le P hT' hT₀).trans_eq ?_
    rw [← matOp_sub, ← reindex_sub, norm_matOp_reindex]
  have hnorm : ‖extLp p σ v‖ = ‖x‖ := by rw [norm_extLp p σ hp, hv, LinearIsometry.norm_map]
  rw [coordStep_trans_J, ← hv, hsplit, add_mul]
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · rw [← h1, ← hnorm]
    exact ContinuousLinearMap.le_opNorm _ _
  · rw [← hnorm]
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right h2 (norm_nonneg _))

/-- **The bound of the power returns**, from the block form `E(s) ≈ (1 + P(S')) ⊕ Z` of the
power lemma. -/
theorem norm_aeval_reindex_sub_one_le (Z : Matrix κ κ ℂ) (E P : ℂ[X]) :
    ‖aeval (matOp p (reindex σ σ s)) (E - 1)‖ ≤
      ‖aeval (matOp p s) E - matOp p (fromBlocks (1 + aeval S' P) 0 0 Z)‖ +
        max ‖aeval (matOp p S') P‖ (‖matOp p Z‖ + 1) := by
  have h1 : ‖aeval (matOp p (reindex σ σ s)) (E - 1)‖ = ‖aeval (matOp p s) E - 1‖ := by
    rw [aeval_matOp p (reindex σ σ s), aeval_reindex, norm_matOp_reindex, ← aeval_matOp,
      map_sub, map_one]
  have hB : matOp p (fromBlocks (1 + aeval S' P) 0 0 Z) - 1 =
      matOp p (fromBlocks (aeval S' P) 0 0 (Z - 1)) := by
    have h : fromBlocks (aeval S' P) 0 0 (Z - 1) = fromBlocks (1 + aeval S' P) 0 0 Z - 1 := by
      ext i j
      rcases i with i | i <;> rcases j with j | j <;> simp [Matrix.one_apply]
    rw [h, matOp_sub, matOp_one]
  have h2 : ‖matOp p (fromBlocks (aeval S' P) 0 0 (Z - 1 : Matrix κ κ ℂ))‖ ≤
      max ‖aeval (matOp p S') P‖ (‖matOp p Z‖ + 1) := by
    rw [norm_matOp_fromBlocks_diag, aeval_matOp, matOp_sub, matOp_one]
    exact max_le_max le_rfl
      ((norm_sub_le _ _).trans (add_le_add le_rfl ContinuousLinearMap.norm_id_le))
  rw [h1]
  calc ‖aeval (matOp p s) E - 1‖ =
      ‖(aeval (matOp p s) E - matOp p (fromBlocks (1 + aeval S' P) 0 0 Z)) +
        (matOp p (fromBlocks (1 + aeval S' P) 0 0 Z) - 1)‖ := by congr 1; abel
    _ ≤ _ := (norm_add_le _ _).trans (add_le_add le_rfl (hB ▸ h2))

/-- **Linear lifts for the enlarged step**, from lifts of a basis for the old step, when
`‖s - S' ⊕ 0‖` is small against the Lipschitz constants of the finitely many basis lifts. -/
theorem lift_enlarge {t : FinLp p ι₀ →L[ℂ] FinLp p ι₀} {Clin ηl C : ℝ} {n : ℕ}
    {fs ks ks' : Fin n → ℂ[X]} (hClin : 0 < Clin) (hηl : 0 ≤ ηl)
    (hbasis : ∀ f : ℂ[X], f.coeff 0 = 0 → ∃ a : Fin n → ℂ,
      aeval t f = ∑ i, a i • aeval t (fs i) ∧ ∑ i, ‖a i‖ * ‖aeval t (fs i)‖ ≤ Clin * ‖aeval t f‖)
    (hks0 : ∀ i, (ks i).coeff 0 = 0) (hks'0 : ∀ i, (ks' i).coeff 0 = 0)
    (hks : ∀ i, ‖aeval (matOp p S') (ks i) - (coordStep p hp ch).diag (aeval t (fs i)) 0 0‖ ≤
      ηl / (2 * Clin) * ‖aeval t (fs i)‖)
    (hks' : ∀ i, ‖aeval (matOp p S') (ks' i) - (coordStep p hp ch).diag 0 0 (aeval t (fs i))‖ ≤
      ηl / (2 * Clin) * ‖aeval t (fs i)‖)
    (hC : 0 ≤ C) (hs : ‖matOp p s‖ ≤ C) (hS' : ‖matOp p S'‖ ≤ C)
    (hδ : ∀ i, (lipConst (ks i) C + lipConst (ks' i) C + 1) *
      ‖matOp p (s - fromBlocks S' 0 0 (0 : Matrix κ κ ℂ))‖ ≤ ηl / (2 * Clin) * ‖aeval t (fs i)‖)
    (f g : ℂ[X]) (hf : f.coeff 0 = 0) (hg : g.coeff 0 = 0) :
    ∃ h : ℂ[X], h.coeff 0 = 0 ∧
      ‖aeval (matOp p (reindex σ σ s)) h -
        (coordStep p hp (ch.trans (inlEmb σ))).diag (aeval t f) 0 (aeval t g)‖ ≤
      ηl * (‖aeval t f‖ + ‖aeval t g‖) := by
  have hk : ∀ i, ‖aeval (matOp p (reindex σ σ s)) (ks i) -
      (coordStep p hp (ch.trans (inlEmb σ))).diag (aeval t (fs i)) 0 0‖ ≤
      ηl / Clin * ‖aeval t (fs i)‖ := by
    intro i
    refine (norm_aeval_reindex_sub_diag_le p hp ch σ S' s hs hS' (hks0 i) _ _).trans ?_
    have h1 : lipConst (ks i) C * ‖matOp p (s - fromBlocks S' 0 0 (0 : Matrix κ κ ℂ))‖ ≤
        ηl / (2 * Clin) * ‖aeval t (fs i)‖ := by
      refine le_trans ?_ (hδ i)
      have := lipConst_nonneg (ks' i) hC
      exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    calc _ ≤ ηl / (2 * Clin) * ‖aeval t (fs i)‖ + ηl / (2 * Clin) * ‖aeval t (fs i)‖ :=
          add_le_add h1 (hks i)
      _ = ηl / Clin * ‖aeval t (fs i)‖ := by ring
  have hk' : ∀ i, ‖aeval (matOp p (reindex σ σ s)) (ks' i) -
      (coordStep p hp (ch.trans (inlEmb σ))).diag 0 0 (aeval t (fs i))‖ ≤
      ηl / Clin * ‖aeval t (fs i)‖ := by
    intro i
    refine (norm_aeval_reindex_sub_diag_le p hp ch σ S' s hs hS' (hks'0 i) _ _).trans ?_
    have h1 : lipConst (ks' i) C * ‖matOp p (s - fromBlocks S' 0 0 (0 : Matrix κ κ ℂ))‖ ≤
        ηl / (2 * Clin) * ‖aeval t (fs i)‖ := by
      refine le_trans ?_ (hδ i)
      have := lipConst_nonneg (ks i) hC
      exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    calc _ ≤ ηl / (2 * Clin) * ‖aeval t (fs i)‖ + ηl / (2 * Clin) * ‖aeval t (fs i)‖ :=
          add_le_add h1 (hks' i)
      _ = ηl / Clin * ‖aeval t (fs i)‖ := by ring
  obtain ⟨k, hk0, hkf⟩ := (coordStep p hp (ch.trans (inlEmb σ))).lift_of_basis hbasis hks0 hks'0
    (div_nonneg hηl hClin.le) hk hk' f g hf hg
  refine ⟨k, hk0, hkf.trans_eq ?_⟩
  rw [mul_div_cancel₀ _ hClin.ne']

/-- **The new target family on the enlarged step**, from finitely many witnesses on the old step,
when `‖s - S' ⊕ 0‖` is small against their Lipschitz constants. -/
theorem intro_enlarge {F : Finset ℂ[X]} (hF0 : ∀ f ∈ F, f.coeff 0 = 0) {ε δ C : ℝ} (hε : 0 ≤ ε)
    (hF : ∀ b : FinLp p ι₀, ‖b‖ = 1 → ∀ z : FinLp p ι, ∃ f ∈ F,
      ‖aeval (matOp p S') f z - (coordStep p hp ch).target b z‖ ≤ ε * ‖z‖)
    (hs : ‖matOp p s‖ ≤ C) (hS' : ‖matOp p S'‖ ≤ C)
    (hδ : ∀ f ∈ F, lipConst f C * ‖matOp p (s - fromBlocks S' 0 0 (0 : Matrix κ κ ℂ))‖ ≤ δ)
    (b : FinLp p ι₀) (hb : ‖b‖ = 1) (z : FinLp p ι'') :
    ∃ f : ℂ[X], f.coeff 0 = 0 ∧
      ‖aeval (matOp p (reindex σ σ s)) f‖ ≤ ∑ f ∈ F, ‖aeval (matOp p S') f‖ + δ ∧
      ‖aeval (matOp p (reindex σ σ s)) f z -
        (coordStep p hp (ch.trans (inlEmb σ))).target b z‖ ≤ (ε + δ) * ‖z‖ := by
  have hT' : ‖matOp p (reindex σ σ s)‖ ≤ C := by rwa [norm_matOp_reindex]
  have hT₀ : ‖matOp p (reindex σ σ (fromBlocks S' 0 0 (0 : Matrix κ κ ℂ)))‖ ≤ C := by
    rw [matOp_reindex_fromBlocks_zero]
    exact (norm_extOp_le p σ hp _).trans hS'
  have hδ' : ∀ f ∈ F, lipConst f C * ‖matOp p (reindex σ σ s) -
      matOp p (reindex σ σ (fromBlocks S' 0 0 (0 : Matrix κ κ ℂ)))‖ ≤ δ := by
    intro f hf
    rw [← matOp_sub, ← reindex_sub, norm_matOp_reindex]
    exact hδ f hf
  obtain ⟨f, hfF, hfM, hfz⟩ := (coordStep p hp (ch.trans (inlEmb σ))).intro_of_family
    (exists_intro_enlarge p hp ch σ S' hF0 hε hF) hT₀ hT' hδ' b hb z
  refine ⟨f, hF0 f hfF, hfM.trans (add_le_add ?_ le_rfl), hfz⟩
  rw [aeval_matOp_reindex_fromBlocks_zero p σ S' (hF0 f hfF)]
  exact (norm_extOp_le p σ hp _).trans (Finset.single_le_sum
    (f := fun f => ‖aeval (matOp p S') f‖) (fun _ _ => norm_nonneg _) hfF)

/-- **The power stage on the enlarged step**: from the block form of the power lemma at time `μ`
with tolerance `η`, a Taylor degree with the estimate on the old level and the bound of the
returns. -/
theorem exists_powerFields (Z : Matrix κ κ ℂ) (P : ℂ[X]) (hP : P.coeff 0 = 0) (μ : ℕ)
    {ξ η : ℝ} (hξ : 0 < ξ) (hξ1 : ξ ≤ 1)
    (hs_near : ‖matOp p (s - fromBlocks S' 0 0 (0 : Matrix κ κ ℂ))‖ ≤ η)
    (hs_exp : ‖NormedSpace.exp (((μ : ℂ) * Complex.I) • matOp p s) -
      matOp p (fromBlocks (1 + aeval S' P) 0 0 Z)‖ ≤ η)
    (hZ : ‖matOp p Z‖ ≤ Cpow) (hs : ‖matOp p s‖ ≤ 5 + 1) (hS' : ‖matOp p S'‖ ≤ 5)
    (hη : (lipConst P (5 + 1) + 1) * η ≤ ξ / 4) :
    ∃ deg : ℕ, expTail ((μ : ℝ) * (5 + 1)) deg ≤ ξ ∧
      (∀ x : FinLp p ι₀, ‖aeval (matOp p (reindex σ σ s))
        (expPoly ((μ : ℂ) * Complex.I) deg - 1 - P)
          ((coordStep p hp (ch.trans (inlEmb σ))).J x)‖ ≤ ξ * ‖x‖) ∧
      ‖aeval (matOp p (reindex σ σ s)) (expPoly ((μ : ℂ) * Complex.I) deg - 1)‖ ≤
        powBound 5 P := by
  have hη0 : 0 ≤ η := (norm_nonneg _).trans hs_near
  have hlipP := lipConst_nonneg P (by norm_num : (0 : ℝ) ≤ 5 + 1)
  have : FiniteDimensional ℂ (FinLp p (ι ⊕ κ) →L[ℂ] FinLp p (ι ⊕ κ)) := inferInstance
  have : CompleteSpace (FinLp p (ι ⊕ κ) →L[ℂ] FinLp p (ι ⊕ κ)) :=
    FiniteDimensional.completeSpace ℂ _
  obtain ⟨deg, hdeg⟩ := exists_expTail_le ((μ : ℝ) * (5 + 1)) (by positivity : (0 : ℝ) < ξ / 4)
  have hexp : ‖aeval (matOp p s) (expPoly ((μ : ℂ) * Complex.I) deg) -
      matOp p (fromBlocks (1 + aeval S' P) 0 0 Z)‖ ≤ ξ / 4 + η := by
    have h1 := norm_exp_smul_sub_aeval_expPoly_le ((μ : ℂ) * Complex.I) (matOp p s) deg
    have hc : ‖(μ : ℂ) * Complex.I‖ = μ := by
      rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_natCast]
    have h2 : expTail (‖(μ : ℂ) * Complex.I‖ * ‖matOp p s‖) deg ≤ ξ / 4 := by
      refine (expTail_mono (by positivity) ?_ deg).trans hdeg
      rw [hc]
      exact mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg μ)
    calc _ ≤ ‖aeval (matOp p s) (expPoly ((μ : ℂ) * Complex.I) deg) -
          NormedSpace.exp (((μ : ℂ) * Complex.I) • matOp p s)‖ +
          ‖NormedSpace.exp (((μ : ℂ) * Complex.I) • matOp p s) -
            matOp p (fromBlocks (1 + aeval S' P) 0 0 Z)‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ ξ / 4 + η := add_le_add ((norm_sub_rev _ _).le.trans (h1.trans h2)) hs_exp
  -- `linarith` does not identify atoms such as `lipConst P (5 + 1)` reliably: name them
  generalize hA : lipConst P (5 + 1) = A at hη hlipP
  refine ⟨deg, hdeg.trans (by linarith), fun x => ?_, ?_⟩
  · refine (norm_aeval_reindex_J_le p hp ch σ S' s Z _ P hP hs (hS'.trans (by norm_num))
      x).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    rw [hA]
    have h1 : A * ‖matOp p (s - fromBlocks S' 0 0 (0 : Matrix κ κ ℂ))‖ ≤ A * η :=
      mul_le_mul_of_nonneg_left hs_near hlipP
    linarith
  · refine (norm_aeval_reindex_sub_one_le p σ S' s Z _ P).trans ?_
    have h1 : ‖aeval (matOp p S') P‖ ≤ ∑ k ∈ P.support, ‖P.coeff k‖ * 5 ^ k :=
      norm_aeval_le_sum_coeff hS' _
    have h2 : max ‖aeval (matOp p S') P‖ (‖matOp p Z‖ + 1) ≤
        max (∑ k ∈ P.support, ‖P.coeff k‖ * 5 ^ k) (Cpow + 1) := max_le_max h1 (by linarith)
    have h3 : η ≤ ξ / 4 := by linarith [mul_nonneg hlipP hη0]
    rw [powBound]
    calc _ ≤ (ξ / 4 + η) + max (∑ k ∈ P.support, ‖P.coeff k‖ * 5 ^ k) (Cpow + 1) :=
          add_le_add hexp h2
      _ ≤ max (∑ k ∈ P.support, ‖P.coeff k‖ * 5 ^ k) (Cpow + 1) + 1 := by linarith

end enlarged

/-! ### No middle block -/

section noMiddle

variable (p : ℝ≥0∞) [Fact (1 ≤ p)] {ι : Type*} [Fintype ι]

/-- The resolvent bounds of the middle action `V = 0`. -/
theorem res_zero {j : ℕ} {w : ℂ} (hw : w ∈ resolventZone {0} j) :
    IsUnit (algebraMap ℂ (FinLp p ι →L[ℂ] FinLp p ι) w - 0) ∧
      ‖Ring.inverse (algebraMap ℂ (FinLp p ι →L[ℂ] FinLp p ι) w - 0)‖ ≤ 2 * ((j : ℝ) + 1) := by
  obtain ⟨hw0, hwinv⟩ := ne_zero_and_norm_inv_le_of_mem_resolventZone (Set.mem_singleton 0) hw
  obtain ⟨hu, hinv⟩ := OrdStep.inverse_algebraMap (A := FinLp p ι →L[ℂ] FinLp p ι) hw0
  rw [sub_zero, hinv]
  refine ⟨hu, (OrdStep.norm_algebraMap_le _).trans ?_⟩
  rw [norm_inv]
  have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  linarith

/-- The approximate eigenvectors of the middle action `V = 0` at `K = {0}`. -/
theorem eig_zero [DecidableEq ι] (i : ι) (m : ℕ) (μ : ℂ) (hμ : μ ∈ ({0} : Set ℂ)) :
    ∃ c : FinLp p ι, ‖c‖ = 1 ∧
      ‖(0 : FinLp p ι →L[ℂ] FinLp p ι) c - μ • c‖ ≤ 2 / ((m : ℝ) + 1) := by
  rw [Set.mem_singleton_iff] at hμ
  subst hμ
  refine ⟨PiLp.single p i 1, by rw [PiLp.norm_single, norm_one], ?_⟩
  rw [zero_apply, zero_smul, sub_zero, norm_zero]
  positivity

/-- The polynomial requests are met by the middle action `V = 0`. -/
theorem poly_zero {ρ η : ℝ} (hρ : 0 ≤ ρ) (hη : 0 ≤ η) (q : ℂ[X]) (hq : q.coeff 0 = 0) (s : ℝ)
    (hs : ∀ z, Metric.infDist z {0} ≤ ρ → ‖q.eval z‖ ≤ s) :
    ‖aeval (0 : FinLp p ι →L[ℂ] FinLp p ι) q‖ ≤ 2 * s + η := by
  have hs0 : 0 ≤ s := (norm_nonneg _).trans
    (hs 0 (by rw [Metric.infDist_singleton, dist_self]; exact hρ))
  rw [← coeff_zero_eq_aeval_zero', hq, map_zero, norm_zero]
  linarith

end noMiddle

/-- The state of the power recursion at level `m`: a stage of the recursion of §7 and the radius
requested of level `m` by the power stage of step `m - 1`. -/
structure PowStage (p : ℝ≥0∞) [Fact (1 ≤ p)] (m : ℕ) extends Stage p m where
  /-- the radius requested by the previous power stage -/
  rreq : ℝ
  rreq_pos : 0 < rreq

/-- Level `0`: the stage `Stage.zero` and no request. -/
def PowStage.zero (p : ℝ≥0∞) [Fact (1 ≤ p)] : PowStage p 0 := ⟨Stage.zero p, 1, one_pos⟩

/-- What step `m` of the power recursion produces: a step of §7 at `K = {0}` with `V = 0` that
meets the request `st.rreq`, and the power stage of the step. -/
structure PowStepOut (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤) {m : ℕ} (st : PowStage p m)
    extends StepOut p hp {0} st.toStage where
  V_eq_zero : V = 0
  r_le_rreq : r ≤ st.rreq
  /-- the time of the power stage -/
  μ : ℕ
  /-- the Taylor degree -/
  deg : ℕ
  /-- the tolerance -/
  ξ : ℝ
  ξ_le : ξ ≤ (1 / 2) ^ m
  tail_le : expTail ((μ : ℝ) * (5 + 1)) deg ≤ ξ
  /-- the power estimate on the old level -/
  est : ∀ x : FinLp p (Fin st.d),
    ‖aeval (matOp p nx.T) (expPoly ((μ : ℂ) * Complex.I) deg - 1 - sched m)
      ((coordStep p hp ch).J x)‖ ≤ ξ * ‖x‖
  /-- the bound of the power returns -/
  bnd : ‖aeval (matOp p nx.T) (expPoly ((μ : ℂ) * Complex.I) deg - 1)‖ ≤ powBound 5 (sched m)
  /-- the radius requested of level `m + 1` -/
  rreq' : ℝ
  rreq'_pos : 0 < rreq'
  lip_le : lipConst (expPoly ((μ : ℂ) * Complex.I) deg - 1) (5 + 1) * rreq' ≤ ξ

/-- The next state of the power recursion. -/
def PowStepOut.next {p : ℝ≥0∞} [Fact (1 ≤ p)] {hp : p ≠ ⊤} {m : ℕ} {st : PowStage p m}
    (o : PowStepOut p hp st) : PowStage p (m + 1) :=
  ⟨o.nx, o.rreq', o.rreq'_pos⟩

/-- **One step of the power recursion** (see the module docstring for the order of choices). -/
theorem exists_powStepOut (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤) {m : ℕ} (st : PowStage p m) :
    Nonempty (PowStepOut p hp st) := by
  have hhalf : (0 : ℝ) < (1 / 2) ^ m := by positivity
  have hhalf1 : ((1 : ℝ) / 2) ^ m ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hpow1 : ((1 : ℝ) / 2) ^ (m + 1) = (1 / 2) ^ m / 2 := by rw [pow_succ]; ring
  have hpow2 : ((1 : ℝ) / 2) ^ (m + 2) = (1 / 2) ^ m / 4 := by rw [pow_add]; norm_num; ring
  have h0 : (0 : ℂ) ∈ ({0} : Set ℂ) := Set.mem_singleton 0
  have hK1 : ({0} : Set ℂ) ⊆ Metric.closedBall (-1) 1 := by
    rw [Set.singleton_subset_iff, Metric.mem_closedBall, dist_eq_norm, sub_neg_eq_add, zero_add,
      norm_one]
  have h6 : (0 : ℝ) ≤ 5 + 1 := by norm_num
  have hP0 : (sched m).coeff 0 = 0 := sched_coeff_zero m
  /- 1. The resolvent bound, the radius (capped by the request `st.rreq`), the requests of the
  next stage and the modified representatives. -/
  obtain ⟨B, r, ρreq', ηreq', Dreq', Areq', hres_t, hB2, hr, hr_le, hrB, hρreq', hρreq_le,
    hηreq', hηreq_le, hDreq_le, hAreq_le, hmod⟩ :=
    exists_stepNumbers p isCompact_singleton h0 hK1 st.toStage st.rreq_pos
  /- 2. The coupling: a basis of the actions of `T`, and Lemma 2A without middle block. -/
  obtain ⟨L, hL⟩ : ∃ L : ℕ, L = 2 * st.d + 1 := ⟨_, rfl⟩
  have h2d : 2 * st.d ≤ L := by omega
  have hL0 : 0 < L := by omega
  obtain ⟨Clin, n, fs, hClin, hfs0, hfsne, hbasis⟩ := exists_lift_basis (matOp p st.T)
  have hClin0 : 0 < Clin := zero_lt_one.trans_le hClin
  obtain ⟨θ, hθdef⟩ : ∃ x : ℝ, x = (1 / 2) ^ (m + 2) * min st.rmin r := ⟨_, rfl⟩
  obtain ⟨ηl, hηldef⟩ : ∃ x : ℝ, x = (1 / 2) ^ (m + 2) * st.etaFac := ⟨_, rfl⟩
  have hθ : 0 < θ := hθdef ▸ mul_pos (by positivity) (lt_min st.rmin_pos hr)
  have hηl : 0 < ηl := hηldef ▸ mul_pos (by positivity) st.etaFac_pos
  have hθle : θ ≤ (1 / 2) ^ m / 4 := by
    rw [hθdef, ← hpow2]
    exact mul_le_of_le_one_right (by positivity) ((min_le_left _ _).trans st.rmin_le_one)
  obtain ⟨S', hS'nil, hS'inc, hS'lift, hS'reach⟩ := exists_powCoupling p hp h2d st.T
    st.isNilpotent_T (half_pos hθ) (div_pos hηl (mul_pos two_pos hClin0))
  have hSold : ‖(coordStep p hp (slotCh h2d)).diag (matOp p st.T) 0 (matOp p st.T)‖ ≤
      5 - (1 / 2) ^ m := by
    refine ((coordStep p hp (slotCh h2d)).norm_diag_le _ _ _).trans
      (max_le st.norm_T_le (max_le ?_ st.norm_T_le))
    rw [norm_zero]
    linarith
  have hS'le : ‖matOp p S'‖ ≤ 5 - (1 / 2) ^ m + θ / 2 := by
    have h1 := norm_sub_norm_le (matOp p S')
      ((coordStep p hp (slotCh h2d)).diag (matOp p st.T) 0 (matOp p st.T))
    linarith
  have hS'5 : ‖matOp p S'‖ ≤ 5 := by linarith
  have hS'6 : ‖matOp p S'‖ ≤ 5 + 1 := by linarith
  -- lifts of the basis pairs `(fs i (T), 0)` and `(0, fs i (T))`
  have hks : ∀ i, ∃ k : ℂ[X], k.coeff 0 = 0 ∧ ‖aeval (matOp p S') k -
      (coordStep p hp (slotCh h2d)).diag (aeval (matOp p st.T) (fs i)) 0 0‖ ≤
        ηl / (2 * Clin) * ‖aeval (matOp p st.T) (fs i)‖ := by
    intro i
    obtain ⟨k, hk0, hk⟩ := hS'lift (fs i) 0 (hfs0 i) (coeff_zero 0)
    exact ⟨k, hk0, by simpa only [map_zero, norm_zero, add_zero] using hk⟩
  have hks' : ∀ i, ∃ k : ℂ[X], k.coeff 0 = 0 ∧ ‖aeval (matOp p S') k -
      (coordStep p hp (slotCh h2d)).diag 0 0 (aeval (matOp p st.T) (fs i))‖ ≤
        ηl / (2 * Clin) * ‖aeval (matOp p st.T) (fs i)‖ := by
    intro i
    obtain ⟨k, hk0, hk⟩ := hS'lift 0 (fs i) (coeff_zero 0) (hfs0 i)
    exact ⟨k, hk0, by simpa only [map_zero, norm_zero, zero_add] using hk⟩
  choose ks hks0 hksle using hks
  choose ks' hks'0 hks'le using hks'
  -- finitely many witnesses of the new target family
  obtain ⟨F, hF0, hF⟩ := (coordStep p hp (slotCh h2d)).exists_intro_family (matOp p S')
    hS'reach (ε := (1 / 2) ^ m / 8) (by positivity)
  /- 3. The margins, before the number of new coordinates is known. -/
  obtain ⟨δlift, hδlift, hδlift_le⟩ := exists_pos_forall_le
    (fun i => ηl / (2 * Clin) * ‖aeval (matOp p st.T) (fs i)‖ /
      (lipConst (ks i) (5 + 1) + lipConst (ks' i) (5 + 1) + 1))
    (fun i => by
      have := norm_pos_iff.2 (hfsne i)
      have := lipConst_nonneg (ks i) h6
      have := lipConst_nonneg (ks' i) h6
      positivity)
  obtain ⟨ΛF, hΛFdef⟩ : ∃ x : ℝ, x = ∑ f ∈ F, lipConst f (5 + 1) := ⟨_, rfl⟩
  have hΛF : 0 ≤ ΛF := hΛFdef ▸ Finset.sum_nonneg fun f _ => lipConst_nonneg f h6
  have hlipP := lipConst_nonneg (sched m) h6
  obtain ⟨η, hηdef⟩ : ∃ x : ℝ, x = min (min (θ / 2) δlift)
      (min ((1 / 2) ^ m / 8 / (ΛF + 1)) ((1 / 2) ^ m / 4 / (lipConst (sched m) (5 + 1) + 1))) :=
    ⟨_, rfl⟩
  have hη : 0 < η := by
    rw [hηdef]
    exact lt_min (lt_min (half_pos hθ) hδlift) (lt_min (by positivity) (by positivity))
  have hη1 : η ≤ θ / 2 := by
    rw [hηdef]; exact (min_le_left _ _).trans (min_le_left _ _)
  have hη2 : η ≤ δlift := by
    rw [hηdef]; exact (min_le_left _ _).trans (min_le_right _ _)
  have hη3 : (ΛF + 1) * η ≤ (1 / 2) ^ m / 8 := by
    have h : η ≤ (1 / 2) ^ m / 8 / (ΛF + 1) := by
      rw [hηdef]; exact (min_le_right _ _).trans (min_le_left _ _)
    rw [le_div_iff₀ (by linarith)] at h
    linarith
  have hη4 : (lipConst (sched m) (5 + 1) + 1) * η ≤ (1 / 2) ^ m / 4 := by
    have h : η ≤ (1 / 2) ^ m / 4 / (lipConst (sched m) (5 + 1) + 1) := by
      rw [hηdef]; exact (min_le_right _ _).trans (min_le_right _ _)
    rw [le_div_iff₀ (by linarith)] at h
    linarith
  /- 4. The power stage. -/
  obtain ⟨μ, hμ⟩ := exists_powerBlock p S' hS'nil (sched m) hP0 hη
  obtain ⟨N, s, Z, hscyc, hs_near, hs_exp, hZ⟩ := hμ μ le_rfl
  obtain ⟨σ⟩ : Nonempty (Fin (4 * L) ⊕ Fin N ≃ Fin (4 * L + N)) := ⟨finSumFinEquiv⟩
  have hs_le : ‖matOp p s‖ ≤ 5 - (1 / 2) ^ (m + 1) := by
    have h1 : ‖matOp p (fromBlocks S' 0 0 (0 : Matrix (Fin N) (Fin N) ℂ))‖ ≤ ‖matOp p S'‖ := by
      rw [← norm_matOp_reindex p σ, matOp_reindex_fromBlocks_zero]
      exact norm_extOp_le p σ hp _
    have h2 := norm_sub_norm_le (matOp p s)
      (matOp p (fromBlocks S' 0 0 (0 : Matrix (Fin N) (Fin N) ℂ)))
    rw [← matOp_sub] at h2
    rw [hpow1]
    linarith
  have hs6 : ‖matOp p s‖ ≤ 5 + 1 := by
    have : (0 : ℝ) < (1 / 2) ^ (m + 1) := by positivity
    linarith
  have hT'le : ‖matOp p (reindex σ σ s)‖ ≤ 5 - (1 / 2) ^ (m + 1) := by
    rw [norm_matOp_reindex]
    exact hs_le
  /- 5. The Taylor degree, the estimates of the power stage and the request for the next
  level. -/
  obtain ⟨deg, htail, hest, hbnd⟩ := exists_powerFields p hp (slotCh h2d) σ S' s Z (sched m) hP0
    μ hhalf hhalf1 hs_near hs_exp hZ hs6 hS'5 hη4
  obtain ⟨rreq', hrreq'def⟩ : ∃ x : ℝ, x = (1 / 2) ^ m /
      (lipConst (expPoly ((μ : ℂ) * Complex.I) deg - 1) (5 + 1) + 1) := ⟨_, rfl⟩
  have hlipE := lipConst_nonneg (expPoly ((μ : ℂ) * Complex.I) deg - 1) h6
  have hrreq' : 0 < rreq' := by
    rw [hrreq'def]
    positivity
  have hlip_le :
      lipConst (expPoly ((μ : ℂ) * Complex.I) deg - 1) (5 + 1) * rreq' ≤ (1 / 2) ^ m := by
    rw [hrreq'def]
    generalize lipConst (expPoly ((μ : ℂ) * Complex.I) deg - 1) (5 + 1) = A at hlipE ⊢
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith
  /- The increment, the lifts and the new target family of the enlarged step. -/
  have hinc : ‖matOp p (reindex σ σ s) - (coordStep p hp ((slotCh h2d).trans (inlEmb σ))).diag
      (matOp p st.T) 0 (matOp p st.T)‖ ≤ θ := by
    refine (norm_matOp_reindex_sub_diag_le p hp (slotCh h2d) σ S' s _ _).trans ?_
    linarith
  have hδ : ∀ i, (lipConst (ks i) (5 + 1) + lipConst (ks' i) (5 + 1) + 1) *
      ‖matOp p (s - fromBlocks S' 0 0 (0 : Matrix (Fin N) (Fin N) ℂ))‖ ≤
        ηl / (2 * Clin) * ‖aeval (matOp p st.T) (fs i)‖ := by
    intro i
    have hpos : 0 < lipConst (ks i) (5 + 1) + lipConst (ks' i) (5 + 1) + 1 := by
      have := lipConst_nonneg (ks i) h6
      have := lipConst_nonneg (ks' i) h6
      positivity
    have h1 := hδlift_le i
    rw [le_div_iff₀ hpos] at h1
    calc _ ≤ (lipConst (ks i) (5 + 1) + lipConst (ks' i) (5 + 1) + 1) * δlift :=
          mul_le_mul_of_nonneg_left (hs_near.trans hη2) hpos.le
      _ = δlift * (lipConst (ks i) (5 + 1) + lipConst (ks' i) (5 + 1) + 1) := mul_comm _ _
      _ ≤ _ := h1
  have hδF : ∀ f ∈ F, lipConst f (5 + 1) *
      ‖matOp p (s - fromBlocks S' 0 0 (0 : Matrix (Fin N) (Fin N) ℂ))‖ ≤ (1 / 2) ^ m / 8 := by
    intro f hf
    have h1 : lipConst f (5 + 1) ≤ ΛF := hΛFdef ▸ Finset.single_le_sum
      (f := fun f => lipConst f (5 + 1)) (fun f _ => lipConst_nonneg f h6) hf
    calc _ ≤ ΛF * η := mul_le_mul h1 hs_near (norm_nonneg _) hΛF
      _ ≤ (ΛF + 1) * η := by nlinarith
      _ ≤ _ := hη3
  obtain ⟨Mbd, hMbddef⟩ : ∃ x : ℝ, x = ∑ f ∈ F, ‖aeval (matOp p S') f‖ + 1 := ⟨_, rfl⟩
  have hMbd : 0 ≤ Mbd := by
    rw [hMbddef]
    exact add_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _) zero_le_one
  have hintro : ∀ b : FinLp p (Fin st.d), ‖b‖ = 1 → ∀ z : FinLp p (Fin (4 * L + N)),
      ∃ f : ℂ[X], f.coeff 0 = 0 ∧ ‖aeval (matOp p (reindex σ σ s)) f‖ ≤ Mbd ∧
        ‖aeval (matOp p (reindex σ σ s)) f z -
          (coordStep p hp ((slotCh h2d).trans (inlEmb σ))).target b z‖ ≤
          (1 / 2) ^ m / 4 * ‖z‖ := by
    intro b hb z
    obtain ⟨f, hf0, hfM, hfz⟩ := intro_enlarge p hp (slotCh h2d) σ S' s hF0 (by positivity) hF
      hs6 hS'6 hδF b hb z
    refine ⟨f, hf0, hfM.trans ?_, hfz.trans_eq ?_⟩
    · rw [hMbddef]
      linarith
    · ring
  -- a new root, also a unit vector of the middle
  obtain ⟨i₀, hi₀⟩ := exists_notMem_range_slotCh h2d hL0
  have hroot : σ (Sum.inl i₀) ∉ Set.range ((slotCh h2d).trans (inlEmb σ)) := by
    rintro ⟨q, hq⟩
    have hq' : σ (Sum.inl (slotCh h2d q)) = σ (Sum.inl i₀) := hq
    exact hi₀ ⟨q, Sum.inl_injective (σ.injective hq')⟩
  let nx : Stage p (m + 1) :=
    { d := 4 * L + N
      T := reindex σ σ s
      isNilpotent_T := isNilpotent_reindex σ hscyc.1
      norm_T_le := hT'le
      rmin := min st.rmin r
      rmin_pos := lt_min st.rmin_pos hr
      rmin_le_one := (min_le_left _ _).trans st.rmin_le_one
      etaFac := min st.etaFac ((1 / 2) ^ m / (6 * Mbd + 1))
      etaFac_pos := lt_min st.etaFac_pos (div_pos hhalf (by linarith))
      etaFac_le_one := (min_le_left _ _).trans st.etaFac_le_one
      Mmax := max st.Mmax Mbd
      Mmax_nonneg := le_max_of_le_left st.Mmax_nonneg
      ρreq := ρreq'
      ρreq_pos := hρreq'
      ηreq := ηreq'
      ηreq_pos := hηreq'
      Dreq := Dreq'
      Areq := Areq' }
  exact ⟨{
    nx := nx
    ch := (slotCh h2d).trans (inlEmb σ)
    V := 0
    θ := θ
    ηl := ηl
    r := r
    B := B
    Mbd := Mbd
    roots := ⟨_, hroot⟩
    norm_V_le := by rw [norm_zero]; norm_num
    inc := hinc
    θ_le := hθdef.le
    r_pos := hr
    rmin_eq := rfl
    res_t := hres_t
    two_mul_le_B := hB2
    r_mul_B_lt := hrB
    res_V := fun _ _ _ hw => res_zero p hw
    eig := eig_zero p ⟨_, hroot⟩ m
    ηl_nonneg := hηl.le
    ηl_le := hηldef.le
    etaFac_le := min_le_left _ _
    etaFac_le_Mbd := min_le_right _ _
    lift := lift_enlarge p hp (slotCh h2d) σ S' s hClin0 hηl.le hbasis hks0 hks'0 hksle hks'le
      h6 hs6 hS'6 hδ
    Mbd_nonneg := hMbd
    intro := hintro
    Mmax_le := le_max_left _ _
    Mbd_le_Mmax := le_max_right _ _
    ρreq_le := hρreq_le
    ηreq_le := hηreq_le
    Dreq_le := hDreq_le
    Areq_le := hAreq_le
    poly := fun q hq0 _ _ => poly_zero p hρreq'.le hηreq'.le q hq0
    mod := hmod
    V_eq_zero := rfl
    r_le_rreq := hr_le
    μ := μ
    deg := deg
    ξ := (1 / 2) ^ m
    ξ_le := le_rfl
    tail_le := htail
    est := hest
    bnd := hbnd
    rreq' := rreq'
    rreq'_pos := hrreq'
    lip_le := hlip_le }⟩

end TransitiveOperators
