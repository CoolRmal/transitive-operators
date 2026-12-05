module

public import TransitiveOperators.Spectrum.RecordDef

/-!
# The tests of a record

The target family `n` of a `SpecRecord` (unit vectors `b` of level `n`, maps `target b` of level
`n + 1`) is reached at its introduction by polynomials in `t (n + 1)` of norm at most `Mbd n`
with relative error `ε n / 4` (the field `intro`). This module propagates these approximations to
all later levels (`exists_aeval_approx`, the statement of `SpecRecord.test`): at level `m + 1` a
vector `z = (u, c, v)` is treated by applying the approximations for `u` and `v` on the two slots
and lifting the pair of polynomials with `lift`. One step multiplies the norm bound by at most
`1 + 2 η (m + 1)` and adds `2 η (m + 1)` times the norm bound to the error, so with
`η (m + 1) ≤ 2^{-(m+2)}` the norms stay below `Mbd n (3 - 6 · 2^{-(m+1)}) ≤ 3 Mbd n`, and with
`6 Mbd n η (m + 1) ≤ ε n 2^{-(m+2)}` the errors stay below
`ε n / 4 + ε n (2^{-(n+2)} - 2^{-(m+1)}) ≤ ε n / 2` (`test_aux`).
-/

@[expose] public section

noncomputable section

open Filter Topology Polynomial
open scoped ENNReal NNReal

namespace TransitiveOperators

namespace SpecRecord

variable {p : ℝ≥0∞} {K : Set ℂ} (𝔯 : SpecRecord p K)

theorem bound_nonneg : 0 ≤ 𝔯.bound := (norm_nonneg _).trans (𝔯.norm_t_le 0)

/-- The witness bound of a family is nonnegative (as soon as the family has a member). -/
theorem Mbd_nonneg {n : ℕ} {b : 𝔯.E n} (hb : ‖b‖ = 1) : 0 ≤ 𝔯.Mbd n := by
  obtain ⟨f, -, hf, -⟩ := 𝔯.intro n b hb 0
  exact (norm_nonneg _).trans hf

/-- The induction behind `test`, with the explicit bounds
`‖f(t m)‖ ≤ Mbd n (3 - 6 · 2^{-(m+1)})` and error `ε n / 4 + ε n (2^{-(n+2)} - 2^{-(m+1)})`. -/
theorem test_aux (n : ℕ) (b : 𝔯.E n) (hb : ‖b‖ = 1) (m : ℕ) (hm : n + 1 ≤ m) :
    ∀ z : 𝔯.E m, ∃ f : ℂ[X], f.coeff 0 = 0 ∧
      ‖aeval (𝔯.t m) f‖ ≤ 𝔯.Mbd n * (3 - 6 * (1 / 2) ^ (m + 1)) ∧
      ‖aeval (𝔯.t m) f z - 𝔯.iterDmap (n + 1) ((𝔯.step n).target b) m z‖ ≤
        (𝔯.ε n / 4 + 𝔯.ε n * ((1 / 2) ^ (n + 2) - (1 / 2) ^ (m + 1))) * ‖z‖ := by
  have hMb := 𝔯.Mbd_nonneg hb
  induction m, hm using Nat.le_induction with
  | base =>
    intro z
    obtain ⟨f, hf0, hfn, hfz⟩ := 𝔯.intro n b hb z
    refine ⟨f, hf0, hfn.trans ?_, ?_⟩
    · have h4 : (1 / 2 : ℝ) ^ (n + 1 + 1) ≤ 1 / 4 := by
        calc (1 / 2 : ℝ) ^ (n + 1 + 1) ≤ (1 / 2) ^ 2 :=
              pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
          _ = 1 / 4 := by norm_num
      nlinarith
    · rw [𝔯.iterDmap_self]
      simpa using hfz
  | succ m hm ih =>
    intro z
    set S := 𝔯.step m with hS
    obtain ⟨f₁, hf₁0, hf₁n, hf₁z⟩ := ih (S.fst z)
    obtain ⟨f₂, hf₂0, hf₂n, hf₂z⟩ := ih (S.lst z)
    obtain ⟨h, hh0, hh⟩ := 𝔯.lift m f₁ f₂ hf₁0 hf₂0
    set P := aeval (𝔯.t m) f₁ with hP
    set Q := aeval (𝔯.t m) f₂ with hQ
    have hη0 := 𝔯.η_nonneg (m + 1)
    have hη1 : 𝔯.η (m + 1) ≤ (1 / 2) ^ (m + 1 + 1) := 𝔯.η_le_one m
    have hηε : 6 * 𝔯.Mbd n * 𝔯.η (m + 1) ≤ 𝔯.ε n * (1 / 2) ^ (m + 1 + 1) :=
      𝔯.η_le m n (by omega)
    have hy : (1 / 2 : ℝ) ^ (m + 1) = 2 * (1 / 2) ^ (m + 1 + 1) := by
      rw [pow_succ _ (m + 1)]
      ring
    have hy0 : (0 : ℝ) ≤ (1 / 2) ^ (m + 1 + 1) := by positivity
    have hPQ : ‖P‖ + ‖Q‖ ≤ 6 * 𝔯.Mbd n := by
      have : 𝔯.Mbd n * (3 - 6 * (1 / 2) ^ (m + 1)) ≤ 3 * 𝔯.Mbd n := by nlinarith
      linarith
    have hη : 𝔯.η (m + 1) * (‖P‖ + ‖Q‖) ≤ 6 * 𝔯.Mbd n * 𝔯.η (m + 1) := by nlinarith
    refine ⟨h, hh0, ?_, ?_⟩
    · have hD : ‖S.diag P 0 Q‖ ≤ 𝔯.Mbd n * (3 - 6 * (1 / 2) ^ (m + 1)) := by
        refine (S.norm_diag_le P 0 Q).trans (max_le hf₁n (max_le ?_ hf₂n))
        rw [norm_zero]
        exact (norm_nonneg _).trans hf₁n
      have hMη : 𝔯.Mbd n * 𝔯.η (m + 1) ≤ 𝔯.Mbd n * (1 / 2) ^ (m + 1 + 1) :=
        mul_le_mul_of_nonneg_left hη1 hMb
      calc ‖aeval (𝔯.t (m + 1)) h‖
          ≤ ‖S.diag P 0 Q‖ + ‖aeval (𝔯.t (m + 1)) h - S.diag P 0 Q‖ := norm_le_insert' _ _
        _ ≤ 𝔯.Mbd n * (3 - 6 * (1 / 2) ^ (m + 1)) + 6 * 𝔯.Mbd n * 𝔯.η (m + 1) :=
            add_le_add hD (hh.trans hη)
        _ ≤ 𝔯.Mbd n * (3 - 6 * (1 / 2) ^ (m + 1 + 1)) := by
            rw [hy]
            linarith
    · have hε0 := 𝔯.ε_pos n
      have herr0 : 0 ≤ 𝔯.ε n / 4 + 𝔯.ε n * ((1 / 2) ^ (n + 2) - (1 / 2) ^ (m + 1)) := by
        have : (1 / 2 : ℝ) ^ (m + 1) ≤ (1 / 2) ^ (n + 2) :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
        have : 0 ≤ 𝔯.ε n * ((1 / 2) ^ (n + 2) - (1 / 2) ^ (m + 1)) :=
          mul_nonneg hε0.le (by linarith)
        linarith
      have hdiag := S.norm_diag_sub_dmap_le P Q (𝔯.iterDmap (n + 1) ((𝔯.step n).target b) m) z
        herr0 hf₁z hf₂z
      have hlift : ‖(aeval (𝔯.t (m + 1)) h - S.diag P 0 Q) z‖ ≤
          𝔯.ε n * (1 / 2) ^ (m + 1 + 1) * ‖z‖ := by
        refine (ContinuousLinearMap.le_opNorm _ z).trans ?_
        gcongr
        exact (hh.trans hη).trans hηε
      rw [𝔯.iterDmap_succ _ (by omega : n + 1 ≤ m)]
      have hsplit : aeval (𝔯.t (m + 1)) h z - S.dmap (𝔯.iterDmap (n + 1)
            ((𝔯.step n).target b) m) z =
          (aeval (𝔯.t (m + 1)) h - S.diag P 0 Q) z +
            (S.diag P 0 Q z - S.dmap (𝔯.iterDmap (n + 1) ((𝔯.step n).target b) m) z) := by
        rw [sub_apply]
        abel
      rw [hsplit]
      refine (norm_add_le _ _).trans ((add_le_add hlift hdiag).trans (le_of_eq ?_))
      rw [hy]
      ring

/-- The statement of `SpecRecord.test`. -/
theorem exists_aeval_approx (n m : ℕ) (hnm : n < m) (b : 𝔯.E n) (hb : ‖b‖ = 1)
    (z : 𝔯.E m) :
    ∃ f : ℂ[X], f.coeff 0 = 0 ∧ ‖aeval (𝔯.t m) f‖ ≤ 3 * 𝔯.Mbd n ∧
      ‖aeval (𝔯.t m) f z - 𝔯.iterDmap (n + 1) ((𝔯.step n).target b) m z‖ ≤
        𝔯.ε n / 2 * ‖z‖ := by
  obtain ⟨f, hf0, hfn, hfz⟩ := 𝔯.test_aux n b hb m hnm z
  have hMb := 𝔯.Mbd_nonneg hb
  have hε := 𝔯.ε_pos n
  have h1 : (0 : ℝ) ≤ (1 / 2) ^ (m + 1) := by positivity
  have h2 : (1 / 2 : ℝ) ^ (n + 2) ≤ 1 / 4 := by
    calc (1 / 2 : ℝ) ^ (n + 2) ≤ (1 / 2) ^ 2 :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      _ = 1 / 4 := by norm_num
  refine ⟨f, hf0, hfn.trans (by nlinarith), hfz.trans ?_⟩
  exact mul_le_mul_of_nonneg_right (by nlinarith) (norm_nonneg z)

end SpecRecord

end TransitiveOperators
