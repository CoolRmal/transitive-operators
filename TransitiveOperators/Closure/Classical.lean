module

public import TransitiveOperators.Closure.Calkin
public import TransitiveOperators.Closure.SemiFredholm

/-!
# The approximation theorems of Apostol–Foiaş–Voiculescu and of Apostol–Herrero

Theorem C2 of the manuscript rests on two classical theorems about a separable
infinite-dimensional Hilbert space `H`:

* `ClosureOfNilpotentsTheorem H` (Apostol–Foiaş–Voiculescu, *On the norm-closure of nilpotents
  II*, Rev. Roumaine Math. Pures Appl. 19 (1974), 549–557): an operator `B` is a norm limit of
  nilpotent operators exactly when `σ(B)` and `σₑ(B)` are connected, `0 ∈ σₑ(B)`, and the index
  of `B - z` vanishes at every semi-Fredholm point;
* `UniversalQuasinilpotentTheorem H` (Herrero, Acta Sci. Math. (Szeged) 38 (1976); Apostol, Rev.
  Roumaine Math. Pures Appl. 25 (1980)): if `Q` is quasinilpotent and no positive power of `Q` is
  compact, then every quasinilpotent operator is a norm limit of operators similar to `Q`.

Both are proved here (`closureOfNilpotentsTheorem`, `universalQuasinilpotentTheorem`) from three
results: the necessity half of the first theorem (`spectralConditions_of_mem_closure_isNilpotent`,
valid on every Banach space), its sufficiency half
(`mem_closure_isNilpotent_of_spectralConditions`), and the universality of `Q` for nilpotent
targets (`isNilpotent_mem_closure_similarityOrbit`).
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

/-- The universal quasinilpotent theorem of Apostol and Herrero on `H`: if `Q` is quasinilpotent
and no positive power of `Q` is compact, then every quasinilpotent operator is a norm limit of
operators `V Q V⁻¹` similar to `Q`. -/
def UniversalQuasinilpotentTheorem : Prop :=
  ∀ Q : H →L[ℂ] H, spectrum ℂ Q = {0} → (∀ j : ℕ, 1 ≤ j → ¬ IsCompactOperator (Q ^ j)) →
    ∀ B : H →L[ℂ] H, spectrum ℂ B = {0} → B ∈ closure (similarityOrbit Q)

end Statements

section Banach

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]

/-- **Necessity in the theorem of Apostol–Foiaş–Voiculescu**, on any infinite-dimensional
Banach space: a norm limit of nilpotents has connected spectrum and essential spectrum, `0` in
its essential spectrum, and index zero at every semi-Fredholm point. -/
theorem spectralConditions_of_mem_closure_isNilpotent (hX : ¬ FiniteDimensional ℂ X)
    {B : X →L[ℂ] X} (hB : B ∈ closure {N : X →L[ℂ] X | IsNilpotent N}) :
    IsConnected (spectrum ℂ B) ∧ IsConnected (essentialSpectrum B) ∧
      IndexZeroAtSemiFredholmPoints B ∧ 0 ∈ essentialSpectrum B := by
  sorry

/-- A quasinilpotent operator on an infinite-dimensional Banach space has essential spectrum
`{0}` and index zero at every semi-Fredholm point. -/
theorem spectralConditions_of_spectrum_eq_zero (hX : ¬ FiniteDimensional ℂ X) {B : X →L[ℂ] X}
    (hB : spectrum ℂ B = {0}) :
    IsConnected (essentialSpectrum B) ∧ IndexZeroAtSemiFredholmPoints B ∧
      0 ∈ essentialSpectrum B := by
  sorry

end Banach

section Hilbert

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [TopologicalSpace.SeparableSpace H]

/-- **Sufficiency in the theorem of Apostol–Foiaş–Voiculescu**: on a separable
infinite-dimensional Hilbert space, an operator with connected spectrum and essential spectrum,
`0` in its essential spectrum, and index zero at every semi-Fredholm point is a norm limit of
nilpotents. -/
theorem mem_closure_isNilpotent_of_spectralConditions (hH : ¬ FiniteDimensional ℂ H)
    {B : H →L[ℂ] H} (hσ : IsConnected (spectrum ℂ B)) (hσe : IsConnected (essentialSpectrum B))
    (hind : IndexZeroAtSemiFredholmPoints B) (h0 : 0 ∈ essentialSpectrum B) :
    B ∈ closure {N : H →L[ℂ] H | IsNilpotent N} := by
  sorry

/-- **Universality for nilpotent targets** (Apostol–Herrero): if `Q` is quasinilpotent and no
positive power of `Q` is compact, every nilpotent operator is a norm limit of operators similar
to `Q`. -/
theorem isNilpotent_mem_closure_similarityOrbit (hH : ¬ FiniteDimensional ℂ H) {Q : H →L[ℂ] H}
    (hQ : spectrum ℂ Q = {0}) (hQc : ∀ j : ℕ, 1 ≤ j → ¬ IsCompactOperator (Q ^ j))
    {N : H →L[ℂ] H} (hN : IsNilpotent N) : N ∈ closure (similarityOrbit Q) := by
  sorry

theorem closureOfNilpotentsTheorem (hH : ¬ FiniteDimensional ℂ H) :
    ClosureOfNilpotentsTheorem H := fun _ =>
  ⟨spectralConditions_of_mem_closure_isNilpotent hH,
    fun ⟨hσ, hσe, hind, h0⟩ => mem_closure_isNilpotent_of_spectralConditions hH hσ hσe hind h0⟩

theorem universalQuasinilpotentTheorem (hH : ¬ FiniteDimensional ℂ H) :
    UniversalQuasinilpotentTheorem H := by
  intro Q hQ hQc B hB
  obtain ⟨hσe, hind, h0⟩ := spectralConditions_of_spectrum_eq_zero hH hB
  have hB' : B ∈ closure {N : H →L[ℂ] H | IsNilpotent N} :=
    mem_closure_isNilpotent_of_spectralConditions hH (by rw [hB]; exact isConnected_singleton)
      hσe hind h0
  exact closure_minimal (fun N hN => isNilpotent_mem_closure_similarityOrbit hH hQ hQc hN)
    isClosed_closure hB'

end Hilbert

end TransitiveOperators
