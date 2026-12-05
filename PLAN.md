# Plan of the formalization

This file is the working blueprint. It lists the modules of the development, what each must
prove, and which targets depend on it. Section numbers refer to the draft
*Transitive operators on classical Banach spaces* (5 December 2026).

Status marks: `[ ]` open, `[~]` in progress, `[x]` proved without `sorry` and with only the
standard axioms.

## Targets and what they need

| Target | Needs |
| --- | --- |
| `spectra_*` (only if) | transitive operators have connected spectrum (Riesz idempotents) |
| `spectra_*` (if) | the base constructions of §3–§5, the path lemma (§6), the spectrum construction (§7) |
| `nontransitiveInverse_*` | §8, built on the constructions of §3–§5; the Hilbert case transfers from $\ell^2$ |
| `c0_and_adjoint_transitive` | §9 (the $c_0$ construction together with its transpose on $\ell^1$) |
| `hypercyclicExponential_*` | §10 (power stages inserted into the constructions of §3–§5) |
| `closure_transitive_subset` | §11.1: Riesz idempotents, Fredholm stability, nonzero Calkin algebra |
| `closure_transitive_hilbert_*` | §11.2, relative to the hypotheses `ClosureOfNilpotentsTheorem` and `UniversalQuasinilpotentTheorem` |
| `transitive_nowhereDense` | §11 |
| `square_not_transitive`, `prescribed_prime_divisors` | §12 (graded constructions; the prime case also uses a polynomial approximation lemma) |

## Modules

### Foundations (`TransitiveOperators/Basic/`)

* [ ] `Transitive.lean`: invariance of transitivity under similarity
  (conjugation by a `ContinuousLinearEquiv`); on a complete space, $T$ is transitive iff every
  nonzero vector is cyclic, i.e. $\lbrace p(T)x \rbrace$ is dense.
* [ ] `Riesz.lean`: for a splitting of $\sigma(T)$ into two disjoint nonempty compact pieces, a
  nontrivial idempotent commuting with $T$, built from boundary integrals of the resolvent over a
  grid of squares (Mathlib has the rectangle Cauchy–Goursat theorem). Consequence: transitive
  operators on nonzero complete spaces have connected spectrum.
* [ ] `Hilbert.lean`: every separable infinite-dimensional complex Hilbert space is isometrically
  isomorphic to $\ell^2$; transitivity, spectra and adjoint relations transfer along it.
* [ ] `Limits.lean`: nested-ball limits of operator sequences and the polynomial continuity bound
  $\lVert p(S)-p(T)\rVert \le \ell(p)\lVert S-T\rVert$ for $\lVert S\rVert,\lVert T\rVert\le 1$.

### Finite matrices (§2, §6)

* [ ] `Matrix/Cyclic.lean`: strictly lower triangular matrices with nonzero subdiagonal are
  cyclic nilpotent; every polynomial in a cyclic operator is reached on the cyclic vector.
* [ ] `Matrix/TwoList.lean`: the two-list operation of §2
  ($S_0=\begin{pmatrix}A&\tau C^{-1}\\ \tau CA&-B\end{pmatrix}$, $Y=\operatorname{diag}(A,B)$)
  and the lifting of $p\big((S_0+Y)/2\big)+q\big((S_0-Y)/2\big)$.
* [ ] `Matrix/Path.lean`: the finite path lemma of §6, proved on functions on a product of
  finite index types, nilpotence by induction on the number of indices.

### Base constructions (§3–§5)

* [ ] `FunLp/`: four copies on $L^p[0,1]$, $1\le p<\infty$, via the root-interval (dyadic) model:
  a quasinilpotent transitive operator. For $p=2$ this also covers Hilbert space.
* [ ] `SeqLp/`: six copies on $\ell^p$, $1<p<\infty$ (atomic completion, difference coordinates,
  interpolation lemma, uniform Lipschitz recursion).
* [ ] `Endpoints/`: $c_0$ and $\ell^1$.

### Later sections

* [ ] `Spectrum/` (§7): prescribed spectrum along chains of complex numbers.
* [ ] `Inversion/` (§8): finite cyclic correction of inverse moments, the jet lemma, the two
  witnesses, the behaviour of $(T-z)^{-1}$ on both components of the resolvent set.
* [ ] `Adjoint/` (§9): weighted difference coordinates and weak-star cyclicity.
* [ ] `Hypercyclic/` (§10): the finite power lemma and power stages.
* [ ] `Closure/` (§11): perturbation stability (connected spectrum, connected essential
  spectrum, index zero), nowhere density, and the Hilbert characterisation from the two
  hypotheses. Hilden's argument replaces Schauder's fixed point theorem where the draft uses it.
* [ ] `Polynomial/` (§12): graded enlargements, the square problem, short stars, the graded
  intermediate step, prescribed prime divisors.

## Inputs not in Mathlib

Riesz idempotents, the Calkin algebra and Atkinson-type facts beyond Mathlib's
`ContinuousLinearMap.IsFredholm` API, $L^p$ models by disjoint indicators, and the
polynomial approximation used in §12 (the draft cites Mergelyan's theorem). Each is proved in
this repository; nothing is assumed except the two Hilbert-space theorems stated as explicit
hypotheses in `Challenge.lean`.

## Progress log

* 2026-12-05: project created; statements fixed in `Challenge.lean`; 0/17 targets proved.
