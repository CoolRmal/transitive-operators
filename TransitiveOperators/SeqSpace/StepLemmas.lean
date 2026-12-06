module

public import TransitiveOperators.SeqSpace.Tower
public import TransitiveOperators.SeqSpace.Embedding
public import TransitiveOperators.SeqSpace.Interpolation
public import TransitiveOperators.Spectrum.RecordDef

/-!
# Lemmas for one step of the sequence-space recursion

The levels of the recursion are `ℓ^p(Fin d)` in the (rescaled) difference coordinates, with the
auxiliary norm `‖z‖_Y = ‖G z‖` for a linear automorphism `G` (the change from difference
coordinates to auxiliary coordinates). The lemmas:

* `exists_seqCoordStep` (l. 426–431, 1262–1267): the coordinate step: the new level is
  `ℓ^p(Fin (d + d + k))` with coordinates `(v, w G (u - v), c)`, the new auxiliary
  coordinates are `(a^{1/p} G u, (1-a)^{1/p} G v, c)`, and `J` is extension by zero.
* `exists_resolventBound` (l. 1378–1381): resolvent bounds of a nilpotent on the zones, in
  both norms (finite Neumann series, `|w| ≥ 1/(m+1)` on the zones as `0 ∈ K`).
* `MultField t P`: `P` is a multiplier field for `t`: values in `I(t) = {f(t) : f(0) = 0}`,
  Lipschitz, bounded support (the manuscript's compactly supported Lipschitz `P_m`, l. 719).
* `exists_liftField` (l. 724–751, 1276–1277, 1283–1284): lifting the old multipliers through a
  step with a linear lift `Λ` (`lemma2A_range`) and a large-ball cutoff `ψ`:
  `Q(z) = ψ(z) Λ(P(u), P(v))` approximates `DF` (`F(y) = P(y) y`) on the test ball, its
  auxiliary differences are those of `DF` up to `ε ‖Δz‖_Y`, and its auxiliary bound grows by at
  most `ε` (because `‖diag(P, 0, Q)‖_Y = max(‖P‖_Y, ‖Q‖_Y)`, l. 748–750).
* `exists_newField` (l. 752–759, 1279–1282): the new term `c φ(rd(u)) (0, 0, v₀)` of a group
  is realized by the interpolation lemma with `k = 4d - 1`, given the range conditions of
  `lemma2A_range` (`u ≠ 0 → z ∉ ran t^{4d}`, last slot `⊆ ran t^{8d}`) and a reading `rd`
  vanishing at `0` and Lipschitz in the auxiliary norm.
-/

@[expose] public section

noncomputable section

open Filter Topology Polynomial
open scoped ENNReal NNReal

namespace TransitiveOperators

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **The coordinate step** (l. 426–431, 1262–1267). -/
theorem exists_seqCoordStep (p : ℝ≥0∞) [Fact (1 ≤ p)] {a w : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hw : 0 < w) {d k : ℕ} (G : FinLp p (Fin d) ≃L[ℂ] FinLp p (Fin d)) :
    ∃ (G' : FinLp p (Fin (d + d + k)) ≃L[ℂ] FinLp p (Fin (d + d + k)))
      (S : SeqStep p a w (FinLp p (Fin d)) (FinLp p (Fin k)) (FinLp p (Fin (d + d + k)))
        (fun z => ‖G z‖) (fun z => ‖G' z‖)),
      (∀ x, S.Jlin x = zeroExt p x) ∧
      (∀ u c v, S.tri u c v = WithLp.toLp p
        (Fin.append (Fin.append (WithLp.ofLp v) (WithLp.ofLp ((w : ℂ) • G (u - v))))
          (WithLp.ofLp c))) ∧
      ∀ u c v, G' (S.tri u c v) = WithLp.toLp p
        (Fin.append (Fin.append (WithLp.ofLp ((pw p a : ℂ) • G u))
          (WithLp.ofLp ((pw p (1 - a) : ℂ) • G v))) (WithLp.ofLp c)) := by
  sorry

/-- **Resolvents of a nilpotent on the zones, in both norms** (l. 1378–1381). -/
theorem exists_resolventBound {K : Set ℂ} (h0 : (0 : ℂ) ∈ K) {d : ℕ}
    (G : FinLp p (Fin d) ≃L[ℂ] FinLp p (Fin d)) {T : FinLp p (Fin d) →L[ℂ] FinLp p (Fin d)}
    (hT : IsNilpotent T) (m : ℕ) :
    ∃ B : ℝ, 2 * ((m : ℝ) + 1) ≤ B ∧ ∀ w ∈ resolventZone K m,
      IsUnit (algebraMap ℂ (FinLp p (Fin d) →L[ℂ] FinLp p (Fin d)) w - T) ∧
      ‖Ring.inverse (algebraMap ℂ (FinLp p (Fin d) →L[ℂ] FinLp p (Fin d)) w - T)‖ ≤ B ∧
      ∀ z, ‖G (Ring.inverse (algebraMap ℂ (FinLp p (Fin d) →L[ℂ] FinLp p (Fin d)) w - T) z)‖ ≤
        B * ‖G z‖ := by
  sorry

/-- A multiplier field for `t`: values in `{f(t) : f(0) = 0}`, Lipschitz, bounded support. -/
structure MultField {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (t : E →L[ℂ] E)
    (P : E → (E →L[ℂ] E)) : Prop where
  mem : ∀ z, ∃ f : ℂ[X], f.coeff 0 = 0 ∧ P z = aeval t f
  lip : ∃ L : ℝ≥0, LipschitzWith L P
  supp : ∃ R : ℝ, ∀ z, R ≤ ‖z‖ → P z = 0

theorem MultField.zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (t : E →L[ℂ] E) :
    MultField t fun _ => 0 :=
  ⟨fun _ => ⟨0, by simp, by simp⟩, ⟨0, LipschitzWith.const 0⟩, ⟨0, fun _ _ => rfl⟩⟩

section fields

variable {a w : ℝ} {d k d' : ℕ} {G : FinLp p (Fin d) ≃L[ℂ] FinLp p (Fin d)}
  {G' : FinLp p (Fin d') ≃L[ℂ] FinLp p (Fin d')}

/-- **Lifting the old multipliers** (l. 724–751, 1276–1277, 1283–1284). For every tolerance
`ε` and test radius `ρ` there is `η > 0` such that any linear lift `Λ` of the pairs of actions
of `t`, `η`-close to `diag(·, 0, ·)` and with values in `I(t')`, yields a multiplier field `Q`
for `t'` which approximates `DF` on the test ball, has the auxiliary differences of `DF` up to
`ε ‖Δz‖_Y`, and auxiliary bound at most `Pbd + ε`. -/
theorem exists_liftField
    (S : SeqStep p a w (FinLp p (Fin d)) (FinLp p (Fin k)) (FinLp p (Fin d'))
      (fun z => ‖G z‖) (fun z => ‖G' z‖))
    (ha0 : 0 < a) (ha1 : a < 1) (hw : 0 < w) {t : FinLp p (Fin d) →L[ℂ] FinLp p (Fin d)}
    {P : FinLp p (Fin d) → (FinLp p (Fin d) →L[ℂ] FinLp p (Fin d))} (hP : MultField t P)
    {Pbd : ℝ} (hPbd : ∀ z y, ‖G (P z y)‖ ≤ Pbd * ‖G y‖) (ρ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ η > 0, ∀ (t' : FinLp p (Fin d') →L[ℂ] FinLp p (Fin d'))
      (Λ : (FinLp p (Fin d) →L[ℂ] FinLp p (Fin d)) × (FinLp p (Fin d) →L[ℂ] FinLp p (Fin d)) →ₗ[ℂ]
        (FinLp p (Fin d') →L[ℂ] FinLp p (Fin d'))),
      (∀ f g : ℂ[X], f.coeff 0 = 0 → g.coeff 0 = 0 →
        (∃ h : ℂ[X], h.coeff 0 = 0 ∧ Λ (aeval t f, aeval t g) = aeval t' h) ∧
        ‖Λ (aeval t f, aeval t g) - S.diag (aeval t f) 0 (aeval t g)‖ ≤
          η * (‖aeval t f‖ + ‖aeval t g‖)) →
      ∃ Q : FinLp p (Fin d') → (FinLp p (Fin d') →L[ℂ] FinLp p (Fin d')), MultField t' Q ∧
        (∀ z y, ‖G' (Q z y)‖ ≤ (Pbd + ε) * ‖G' y‖) ∧
        (∀ z, ‖z‖ ≤ ρ → ‖Q z z - S.dmap (fun y => P y y) z‖ ≤ ε) ∧
        ∀ z z', ‖G' (Q z z - Q z' z')‖ ≤
          ‖G' (S.dmap (fun y => P y y) z - S.dmap (fun y => P y y) z')‖ + ε * ‖G' (z - z')‖ := by
  sorry

/-- **Realizing a new term** (l. 752–759, 1279–1282): the interpolation lemma with
`k = 4 d - 1` applied to `ψ H`, `H(z) = c φ(rd(u)) (0, 0, v₀)`, `ψ` a large-ball cutoff; the
support of `ψ H` avoids `u = 0` because `rd` vanishes at `0` and `φ = 0` on `[0, 1/2]`. -/
theorem exists_newField
    (S : SeqStep p a w (FinLp p (Fin d)) (FinLp p (Fin k)) (FinLp p (Fin d'))
      (fun z => ‖G z‖) (fun z => ‖G' z‖))
    (ha0 : 0 < a) (ha1 : a < 1) (hw : 0 < w) (hd : 1 ≤ d)
    {t' : FinLp p (Fin d') →L[ℂ] FinLp p (Fin d')} (ht' : IsNilpotent t')
    (hcyc : ∃ e, Submodule.span ℂ (Set.range fun j : ℕ => (t' ^ j) e) = ⊤)
    (hfirst : ∀ z, S.fst z ≠ 0 →
      z ∉ LinearMap.range ((t' ^ (4 * d) : FinLp p (Fin d') →L[ℂ] FinLp p (Fin d')) :
        FinLp p (Fin d') →ₗ[ℂ] FinLp p (Fin d')))
    (hlast : ∀ v, S.tri 0 0 v ∈
      LinearMap.range ((t' ^ (8 * d) : FinLp p (Fin d') →L[ℂ] FinLp p (Fin d')) :
        FinLp p (Fin d') →ₗ[ℂ] FinLp p (Fin d')))
    {rd : FinLp p (Fin d) → ℝ} {C : ℝ} (hrd : ∀ u u', |rd u - rd u'| ≤ C * ‖G (u - u')‖)
    (hrd0 : rd 0 = 0) (c : ℝ) (v₀ : FinLp p (Fin d)) (ρ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ Q : FinLp p (Fin d') → (FinLp p (Fin d') →L[ℂ] FinLp p (Fin d')), MultField t' Q ∧
      (∃ Mq : ℝ, ∀ z y, ‖G' (Q z y)‖ ≤ Mq * ‖G' y‖) ∧
      (∀ z, ‖z‖ ≤ ρ → ‖Q z z - ((c * cutoff (rd (S.fst z)) : ℝ) : ℂ) • S.tri 0 0 v₀‖ ≤ ε) ∧
      ∀ z z', ‖G' (Q z z - Q z' z')‖ ≤
        ‖G' (((c * cutoff (rd (S.fst z)) : ℝ) : ℂ) • S.tri 0 0 v₀ -
          ((c * cutoff (rd (S.fst z')) : ℝ) : ℂ) • S.tri 0 0 v₀)‖ + ε * ‖G' (z - z')‖ := by
  sorry

end fields

end TransitiveOperators
