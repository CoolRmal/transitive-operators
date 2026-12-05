module

public import TransitiveOperators.Hypercyclic.Construction

/-!
# Hypercyclic exponentials on `L^p[0,1]` (§10, function-space case)

The power recursion (`exists_powRecord_funLp`) gives a power record whose tower embeds densely
into `L^p[0,1]`, `1 ≤ p < ∞`; its limit argument (`PowRecord.hasHypercyclicExponential`) gives a
transitive quasinilpotent `Q` with `σ(e^{iQ}) = {1}` and every nonzero orbit of `e^{iQ}` dense.

## Organization of `Hypercyclic/`

* `Exp.lean`: Taylor truncations `expPoly` of the exponential with the tail bound, `exp (c a)^μ`,
  `σ(exp (c Q)) = {1}` for quasinilpotent `Q`, the constants `Cpow` and `powBound`;
* `Orbit.lean`: Gaussian polynomials, the schedule `sched`, returns along a dense set, dense
  orbits from polynomial returns;
* `PowerLemma.lean`: the finite power lemma (P1), its four leaves and the norm of block-diagonal
  matrices;
* `Record.lean`: the abstract limit argument `hasHypercyclicExponential_of_returns` (shared with
  the sequence spaces), the record `PowRecord p` and its limit argument;
* `Step.lean`: states `PowStage`, steps `PowStepOut`, one step `exists_powStepOut` (and the
  stability lemmas it uses: finite witness families, linear lifts);
* `Construction.lean`: the recursion and the record;
* this file: the target.
-/

@[expose] public section

noncomputable section

open scoped ENNReal

namespace TransitiveOperators

/-- **Hypercyclic exponentials on `L^p[0,1]`** (§10). -/
theorem hasHypercyclicExponential_funLp (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤) :
    HasHypercyclicExponential (FunLp p) := by
  obtain ⟨𝔯, ⟨𝔈⟩⟩ := exists_powRecord_funLp p hp
  exact 𝔯.hasHypercyclicExponential 𝔈

end TransitiveOperators
