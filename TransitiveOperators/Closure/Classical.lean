module

public import TransitiveOperators.Basic.Spectrum
public import TransitiveOperators.Closure.Limits
public import TransitiveOperators.Approx.AFVAffineLines
public import TransitiveOperators.Approx.Quasinilpotent
public import TransitiveOperators.Universal.Approximation

/-!
# The approximation theorems of Apostol–Foiaş–Voiculescu and of Herrero

Theorem C2 of the manuscript rests on two classical theorems about a separable
infinite-dimensional Hilbert space `H`:

* `ClosureOfNilpotentsTheorem H` (Apostol–Foiaş–Voiculescu, *On the norm-closure of nilpotents
  II*, Rev. Roumaine Math. Pures Appl. 19 (1974), 549–557): an operator `B` is a norm limit of
  nilpotent operators exactly when `σ(B)` and `σₑ(B)` are connected, `0 ∈ σₑ(B)`, and the index
  of `B - z` vanishes at every semi-Fredholm point;
* `UniversalQuasinilpotentTheorem H` (Herrero, *Almost every quasinilpotent Hilbert space
  operator is a universal quasinilpotent*, Proc. Amer. Math. Soc. 71 (1978), 212–216, whose main
  theorem says that either some positive power of a quasinilpotent `Q` is compact or the norm
  closure of the similarity orbit of `Q` contains every quasinilpotent operator): if `Q` is
  quasinilpotent and no positive power of `Q` is compact, then every quasinilpotent operator is a
  norm limit of operators similar to `Q`.

The necessity half of AFV is proved in `spectralConditions_of_mem_closure_isNilpotent`.
The sufficiency direction is proved in `mem_closure_isNilpotent_of_spectralConditions` below.
Universality for nilpotent targets is proved in `Universal.Approximation`.
The quasinilpotent special case of AFV sufficiency is proved in `Approx.Quasinilpotent`
and is used to pass from nilpotent to quasinilpotent targets.

The necessity half, and the same conditions for quasinilpotent operators
(`spectralConditions_of_spectrum_eq_zero`), follow from the limit arguments of
`Closure/Limits.lean`: a nilpotent `N` has `σ(N) = σₑ(N) = {0}`, and at a semi-Fredholm point `z`
of a norm limit `B` of nilpotents, `B - z` is a norm limit of the invertible operators `N - w`,
`w ≠ 0`; for a quasinilpotent `B`, of the invertible operators `B - w`, `w ≠ 0`.
-/

@[expose] public section

noncomputable section

namespace TransitiveOperators

section Statements

variable (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The theorem of Apostol, Foiaş and Voiculescu on `H`: an operator `B` is a norm limit of
nilpotent operators exactly when `σ(B)` and the essential spectrum `σₑ(B)` are connected,
`0 ∈ σₑ(B)`, and the index of `B - z` vanishes at every semi-Fredholm point. -/
def ClosureOfNilpotentsTheorem : Prop :=
  ∀ B : H →L[ℂ] H, B ∈ closure {N : H →L[ℂ] H | IsNilpotent N} ↔
    IsConnected (spectrum ℂ B) ∧ IsConnected (essentialSpectrum B) ∧
      IndexZeroAtSemiFredholmPoints B ∧ 0 ∈ essentialSpectrum B

/-- Herrero's universal quasinilpotent theorem on `H`: if `Q` is quasinilpotent
and no positive power of `Q` is compact, then every quasinilpotent operator is a norm limit of
operators `V Q V⁻¹` similar to `Q`. -/
def UniversalQuasinilpotentTheorem : Prop :=
  ∀ Q : H →L[ℂ] H, spectrum ℂ Q = {0} → (∀ j : ℕ, 1 ≤ j → ¬ IsCompactOperator (Q ^ j)) →
    ∀ B : H →L[ℂ] H, spectrum ℂ B = {0} → B ∈ closure (similarityOrbit Q)

end Statements

section Banach

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]

/-- On an infinite-dimensional Banach space, an operator with spectrum `{0}` has essential
spectrum `{0}`. -/
theorem essentialSpectrum_eq_zero_of_spectrum_eq_zero (hX : ¬ FiniteDimensional ℂ X)
    {B : X →L[ℂ] X} (hB : spectrum ℂ B = {0}) : essentialSpectrum B = {0} :=
  (essentialSpectrum_nonempty hX B).subset_singleton_iff.mp
    (hB ▸ essentialSpectrum_subset_spectrum B)

/-- **Necessity in the theorem of Apostol–Foiaş–Voiculescu**, on any infinite-dimensional
Banach space: a norm limit of nilpotents has connected spectrum and essential spectrum, `0` in
its essential spectrum, and index zero at every semi-Fredholm point. -/
theorem spectralConditions_of_mem_closure_isNilpotent (hX : ¬ FiniteDimensional ℂ X)
    {B : X →L[ℂ] X} (hB : B ∈ closure {N : X →L[ℂ] X | IsNilpotent N}) :
    IsConnected (spectrum ℂ B) ∧ IsConnected (essentialSpectrum B) ∧
      IndexZeroAtSemiFredholmPoints B ∧ 0 ∈ essentialSpectrum B := by
  have := nontrivial_of_not_finiteDimensional hX
  -- a nilpotent `N` has `σ(N) = σₑ(N) = {0}`
  have hσ : ∀ N ∈ {N : X →L[ℂ] X | IsNilpotent N}, spectrum ℂ N = {0} :=
    fun N hN => spectrum_eq_zero_of_isNilpotent hN
  have hσe : ∀ N ∈ {N : X →L[ℂ] X | IsNilpotent N}, essentialSpectrum N = {0} :=
    fun N hN => essentialSpectrum_eq_zero_of_spectrum_eq_zero hX (hσ N hN)
  refine ⟨⟨spectrum.nonempty B, isPreconnected_spectrum_of_mem_closure (fun N hN => ?_) hB⟩,
    ⟨essentialSpectrum_nonempty hX B,
      isPreconnected_essentialSpectrum_of_mem_closure (fun N hN => ?_) hB⟩,
    indexZeroAtSemiFredholmPoints_of_forall_mem_closure fun z => ?_,
    closure_minimal (fun N hN => ?_) (isClosed_setOf_mem_essentialSpectrum 0) hB⟩
  · rw [hσ N hN]
    exact isPreconnected_singleton
  · rw [hσe N hN]
    exact isPreconnected_singleton
  · -- `B - z` is a norm limit of the invertible operators `N - w`, `N` nilpotent and `w ≠ 0`
    refine map_mem_closure (f := fun p : (X →L[ℂ] X) × ℂ => p.1 - algebraMap ℂ (X →L[ℂ] X) p.2)
      (s := {N : X →L[ℂ] X | IsNilpotent N} ×ˢ {0}ᶜ) (x := (B, z))
      (continuous_fst.sub ((continuous_algebraMap ℂ (X →L[ℂ] X)).comp continuous_snd))
      (by rw [closure_prod_eq]; exact ⟨hB, by simp⟩) ?_
    rintro ⟨N, w⟩ ⟨hN, hw⟩
    have hbij := bijective_sub_of_notMem_spectrum (T := N) (z := w) (by rw [hσ N hN]; exact hw)
    exact ⟨hbij.1, hbij.2.denseRange⟩
  · show (0 : ℂ) ∈ essentialSpectrum N
    rw [hσe N hN]
    exact Set.mem_singleton 0

/-- A quasinilpotent operator on an infinite-dimensional Banach space has essential spectrum
`{0}` and index zero at every semi-Fredholm point. -/
theorem spectralConditions_of_spectrum_eq_zero (hX : ¬ FiniteDimensional ℂ X) {B : X →L[ℂ] X}
    (hB : spectrum ℂ B = {0}) :
    IsConnected (essentialSpectrum B) ∧ IndexZeroAtSemiFredholmPoints B ∧
      0 ∈ essentialSpectrum B := by
  have hσe := essentialSpectrum_eq_zero_of_spectrum_eq_zero hX hB
  refine ⟨by rw [hσe]; exact isConnected_singleton,
    indexZeroAtSemiFredholmPoints_of_forall_mem_closure fun z => ?_,
    by rw [hσe]; exact Set.mem_singleton 0⟩
  -- `B - z` is the norm limit of the invertible operators `B - w` as `w → z`, `w ≠ 0`
  refine map_mem_closure (f := fun w : ℂ => B - algebraMap ℂ (X →L[ℂ] X) w) (s := {0}ᶜ)
    (continuous_const.sub (continuous_algebraMap ℂ (X →L[ℂ] X))) (by simp) fun w hw => ?_
  have hbij := bijective_sub_of_notMem_spectrum (T := B) (z := w) (by rw [hB]; exact hw)
  exact ⟨hbij.1, hbij.2.denseRange⟩

end Banach

section Hilbert

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [TopologicalSpace.SeparableSpace H]

/-- **Sufficiency in the theorem of Apostol–Foiaş–Voiculescu**: on a separable
infinite-dimensional Hilbert space, an operator with connected spectrum and essential spectrum,
`0` in its essential spectrum, and index zero at every semi-Fredholm point is a norm limit of
nilpotents. -/
theorem mem_closure_isNilpotent_of_spectralConditions (_hH : ¬ FiniteDimensional ℂ H)
    {B : H →L[ℂ] H} (hσ : IsConnected (spectrum ℂ B)) (hσe : IsConnected (essentialSpectrum B))
    (hind : IndexZeroAtSemiFredholmPoints B) (h0 : 0 ∈ essentialSpectrum B) :
    B ∈ closure {N : H →L[ℂ] H | IsNilpotent N} :=
  mem_closure_isNilpotent_of_spectralConditions_of_stabilized_finite_blocks
    stabilizedFiniteBlockNilpotentApproximation hσ hσe hind h0

/-- **Universality for nilpotent targets** (Herrero): if `Q` is quasinilpotent and no
positive power of `Q` is compact, every nilpotent operator is a norm limit of operators similar
to `Q`. -/
theorem isNilpotent_mem_closure_similarityOrbit (hH : ¬ FiniteDimensional ℂ H) {Q : H →L[ℂ] H}
    (hQ : spectrum ℂ Q = {0}) (hQc : ∀ j : ℕ, 1 ≤ j → ¬ IsCompactOperator (Q ^ j))
    {N : H →L[ℂ] H} (hN : IsNilpotent N) : N ∈ closure (similarityOrbit Q) :=
  isNilpotent_mem_closure_similarityOrbit_of_spectrum_eq_zero hH hQ hQc hN

theorem closureOfNilpotentsTheorem (hH : ¬ FiniteDimensional ℂ H) :
    ClosureOfNilpotentsTheorem H := fun _ =>
  ⟨spectralConditions_of_mem_closure_isNilpotent hH,
    fun ⟨hσ, hσe, hind, h0⟩ => mem_closure_isNilpotent_of_spectralConditions hH hσ hσe hind h0⟩

theorem universalQuasinilpotentTheorem (hH : ¬ FiniteDimensional ℂ H) :
    UniversalQuasinilpotentTheorem H := by
  intro Q hQ hQc B hB
  exact closure_minimal (fun N hN => isNilpotent_mem_closure_similarityOrbit hH hQ hQc hN)
    isClosed_closure (mem_closure_isNilpotent_of_spectrum_eq_zero hH hB)

end Hilbert

end TransitiveOperators
