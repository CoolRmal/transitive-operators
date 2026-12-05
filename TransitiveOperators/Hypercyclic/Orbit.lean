module

public import TransitiveOperators.Basic.Transitive

/-!
# Dense orbits from polynomial returns

Section 10 of the manuscript, the paragraph after the dense-orbit theorem. Let `Q` be transitive
on a space of dimension at least two, so `Q` is injective and `Q x` is cyclic for `x ≠ 0`. Then
the vectors `x + P(Q) x`, `P` running over the polynomials without constant term with Gaussian
rational coefficients, are dense (approximate the coefficients of `X g` by Gaussian rationals,
`exists_gaussPoly_near`). If all of them lie in the closure of the orbit `{U^k x}`, the orbit is
dense (`dense_range_pow_apply`).

The returns are obtained along a dense set of vectors only (the finite levels of the tower) and
extended to all vectors by a uniform bound on the powers used (`mem_closure_range_pow_apply`):
this replaces the draft's "density and uniform boundedness give strong convergence".

The polynomials are enumerated by `gaussPoly : ℕ → ℂ[X]` (lists of pairs of rationals, through
`Denumerable`), and the schedule of the power stages is `sched m = gaussPoly (Nat.unpair m).1`,
in which every `gaussPoly n` recurs at the steps `Nat.pair n j`, `j ∈ ℕ` (`exists_sched_eq_ge`).
-/

@[expose] public section

noncomputable section

open Polynomial

namespace TransitiveOperators

/-- `∑_k (a_k + b_k i) X^(k+1)` for the list `[(a_0, b_0), (a_1, b_1), …]`. -/
def gaussPolyOfList (l : List (ℚ × ℚ)) : ℂ[X] :=
  ∑ k ∈ Finset.range l.length,
    C (((l.getD k 0).1 : ℂ) + ((l.getD k 0).2 : ℂ) * Complex.I) * X ^ (k + 1)

/-- An enumeration of the polynomials without constant term with Gaussian rational
coefficients. -/
def gaussPoly (n : ℕ) : ℂ[X] := gaussPolyOfList (Denumerable.ofNat (List (ℚ × ℚ)) n)

/-- The schedule of the power stages: step `m` prescribes `gaussPoly (Nat.unpair m).1`, so that
every `gaussPoly n` recurs infinitely often. -/
def sched (m : ℕ) : ℂ[X] := gaussPoly (Nat.unpair m).1

theorem gaussPoly_coeff_zero (n : ℕ) : (gaussPoly n).coeff 0 = 0 := by
  simp [gaussPoly, gaussPolyOfList, coeff_X_pow]

theorem sched_coeff_zero (m : ℕ) : (sched m).coeff 0 = 0 := gaussPoly_coeff_zero _

/-- Every Gaussian polynomial is scheduled at arbitrarily late steps. -/
theorem exists_sched_eq_ge (n N : ℕ) : ∃ m, N ≤ m ∧ sched m = gaussPoly n :=
  ⟨Nat.pair n N, Nat.right_le_pair n N, by rw [sched, Nat.unpair_pair]⟩

/-- The Gaussian rationals `a + b i`, `a, b ∈ ℚ`, are dense in `ℂ`. -/
theorem exists_gaussRat_near (z : ℂ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ p : ℚ × ℚ, ‖((p.1 : ℂ) + (p.2 : ℂ) * Complex.I) - z‖ < δ := by
  obtain ⟨a, ha₁, ha₂⟩ := exists_rat_btwn (show z.re - δ / 2 < z.re + δ / 2 by linarith)
  obtain ⟨b, hb₁, hb₂⟩ := exists_rat_btwn (show z.im - δ / 2 < z.im + δ / 2 by linarith)
  refine ⟨(a, b), (Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_⟩
  have h₁ : |(a : ℝ) - z.re| < δ / 2 := abs_sub_lt_iff.2 ⟨by linarith, by linarith⟩
  have h₂ : |(b : ℝ) - z.im| < δ / 2 := abs_sub_lt_iff.2 ⟨by linarith, by linarith⟩
  simp
  linarith

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

/-- Gaussian polynomials approximate, in any polynomial action on a fixed vector, every
polynomial without constant term: approximate its finitely many coefficients by Gaussian
rationals and list them. -/
theorem exists_gaussPoly_near (Q : X →L[ℂ] X) (x : X) (f : ℂ[X]) (hf : f.coeff 0 = 0) {ε : ℝ}
    (hε : 0 < ε) : ∃ n, ‖aeval Q (gaussPoly n) x - aeval Q f x‖ < ε := by
  set d := f.natDegree
  set S := ∑ k ∈ Finset.range d, ‖(Q ^ (k + 1)) x‖ with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun _ _ => norm_nonneg _
  set δ := ε / (S + 1) with hδ
  have hδpos : 0 < δ := by positivity
  -- Gaussian rationals `z k` within `δ` of the coefficients `f.coeff (k + 1)`
  choose p hp using fun k : ℕ => exists_gaussRat_near (f.coeff (k + 1)) hδpos
  set z : ℕ → ℂ := fun k => ((p k).1 : ℂ) + ((p k).2 : ℂ) * Complex.I
  let l : List (ℚ × ℚ) := (List.range d).map p
  obtain ⟨n, hn⟩ : ∃ n, Denumerable.ofNat (List (ℚ × ℚ)) n = l := ⟨_, Denumerable.ofNat_encode l⟩
  refine ⟨n, ?_⟩
  have hlen : l.length = d := by simp [l]
  have hgQ : aeval Q (gaussPoly n) = ∑ k ∈ Finset.range d, z k • Q ^ (k + 1) := by
    rw [gaussPoly, hn, gaussPolyOfList, map_sum, hlen]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' : k < d := Finset.mem_range.1 hk
    rw [map_mul, aeval_C, aeval_X_pow, ← Algebra.smul_def]
    simp [l, z, List.getD_eq_getElem?_getD, List.getElem?_range hk']
  have hfQ : aeval Q f = ∑ k ∈ Finset.range d, f.coeff (k + 1) • Q ^ (k + 1) := by
    rw [aeval_eq_sum_range, Finset.sum_range_succ', hf, zero_smul, add_zero]
  have hdiff : aeval Q (gaussPoly n) x - aeval Q f x =
      ∑ k ∈ Finset.range d, (z k - f.coeff (k + 1)) • (Q ^ (k + 1)) x := by
    rw [hgQ, hfQ, ← sub_apply, ← Finset.sum_sub_distrib]
    simp [sub_smul]
  rw [hdiff]
  calc ‖∑ k ∈ Finset.range d, (z k - f.coeff (k + 1)) • (Q ^ (k + 1)) x‖
      ≤ ∑ k ∈ Finset.range d, ‖z k - f.coeff (k + 1)‖ * ‖(Q ^ (k + 1)) x‖ := by
        refine (norm_sum_le _ _).trans (le_of_eq ?_)
        simp only [norm_smul]
    _ ≤ ∑ k ∈ Finset.range d, δ * ‖(Q ^ (k + 1)) x‖ := by
        gcongr with k hk
        exact (hp k).le
    _ = δ * S := by rw [hS, Finset.mul_sum]
    _ < ε := by
        rw [hδ, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
        nlinarith

/-- **Dense orbits from polynomial returns.** If `Q` is transitive on a space of dimension at
least two and `x + P(Q) x` is in the closure of the orbit `{U^k x}` for every Gaussian
polynomial `P`, the orbit is dense. -/
theorem dense_range_pow_apply {Q U : X →L[ℂ] X} (hQ : IsTransitive Q)
    (hX : 1 < Module.rank ℂ X) {x : X} (hx : x ≠ 0)
    (h : ∀ n, x + aeval Q (gaussPoly n) x ∈ closure (Set.range fun k : ℕ => (U ^ k) x)) :
    Dense (Set.range fun k : ℕ => (U ^ k) x) := by
  have hinj : Function.Injective Q := by simpa using hQ.injective_sub hX 0
  have hQx : Q x ≠ 0 := fun h0 => hx (hinj (h0.trans (map_zero Q).symm))
  have hd := hQ.dense_aeval hQx
  set G := Set.range fun n => aeval Q (gaussPoly n) x with hGdef
  -- the polynomial orbit of `Q x` is in the closure of the Gaussian returns
  have hsub : (Set.range fun f : ℂ[X] => aeval Q f (Q x)) ⊆ closure G := by
    rintro _ ⟨f, rfl⟩
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨n, hn⟩ := exists_gaussPoly_near Q x (f * Polynomial.X) (by simp [mul_coeff_zero]) hε
    refine ⟨_, ⟨n, rfl⟩, ?_⟩
    rw [dist_eq_norm, norm_sub_rev]
    simpa [map_mul, aeval_X] using hn
  refine dense_iff_closure_eq.2 (Set.eq_univ_of_forall fun y => ?_)
  have hG : y - x ∈ closure G :=
    closure_minimal hsub isClosed_closure (hd.closure_eq ▸ Set.mem_univ (y - x))
  have hcont : Continuous fun z : X => x + z := continuous_const.add continuous_id
  have himg := image_closure_subset_closure_image hcont ⟨y - x, hG, rfl⟩
  have hsub2 : (fun z => x + z) '' G ⊆ closure (Set.range fun k : ℕ => (U ^ k) x) := by
    rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
    exact h n
  simpa using closure_minimal hsub2 isClosed_closure himg

/-- **Returns along a dense set.** If for every `y` of a dense set `U^k y` comes arbitrarily
close to `A y` at times `k` with `‖U^k‖ ≤ C`, then `A x` is in the closure of the orbit of every
`x`. -/
theorem mem_closure_range_pow_apply (U A : X →L[ℂ] X) {D : Set X} (hD : Dense D) {C : ℝ}
    (h : ∀ y ∈ D, ∀ ε > 0, ∃ k : ℕ, ‖U ^ k‖ ≤ C ∧ ‖(U ^ k) y - A y‖ ≤ ε) (x : X) :
    A x ∈ closure (Set.range fun k : ℕ => (U ^ k) x) := by
  obtain ⟨y₀, hy₀⟩ := hD.nonempty
  obtain ⟨k₀, hk₀, -⟩ := h y₀ hy₀ 1 one_pos
  have hC : 0 ≤ C := (norm_nonneg _).trans hk₀
  rw [Metric.mem_closure_iff]
  intro ε hε
  set δ := ε / (2 * (C + 1 + ‖A‖)) with hδdef
  have hδ : 0 < δ := by positivity
  obtain ⟨y, hyD, hxy⟩ := Metric.mem_closure_iff.1 (hD.closure_eq ▸ Set.mem_univ x) δ hδ
  obtain ⟨k, hkC, hk⟩ := h y hyD δ hδ
  refine ⟨(U ^ k) x, ⟨k, rfl⟩, ?_⟩
  rw [dist_eq_norm] at hxy ⊢
  have hsplit : A x - (U ^ k) x = A (x - y) - (U ^ k) (x - y) - ((U ^ k) y - A y) := by
    simp only [map_sub]
    abel
  have h1 : ‖A (x - y)‖ ≤ ‖A‖ * δ :=
    (A.le_opNorm _).trans (mul_le_mul_of_nonneg_left hxy.le (norm_nonneg _))
  have h2 : ‖(U ^ k) (x - y)‖ ≤ C * δ :=
    ((U ^ k).le_opNorm _).trans (mul_le_mul hkC hxy.le (norm_nonneg _) hC)
  have h3 : (C + 1 + ‖A‖) * δ = ε / 2 := by
    rw [hδdef]
    field_simp
  calc ‖A x - (U ^ k) x‖ ≤ ‖A (x - y)‖ + ‖(U ^ k) (x - y)‖ + ‖(U ^ k) y - A y‖ := by
        rw [hsplit]
        exact (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
    _ ≤ ‖A‖ * δ + C * δ + δ := by linarith
    _ = (C + 1 + ‖A‖) * δ := by ring
    _ < ε := by rw [h3]; linarith

end TransitiveOperators
