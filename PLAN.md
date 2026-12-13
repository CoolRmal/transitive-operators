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
| `closure_transitive_hilbert_*` | §11.2 and the theorems of Apostol–Foiaş–Voiculescu and Herrero (`Closure/Classical.lean`, `Approx/`) |
| `transitive_nowhereDense` | §11 |
| `square_not_transitive`, `prescribed_prime_divisors` | §12 (graded constructions; the prime case also uses a polynomial approximation lemma) |

## Modules

### Foundations

* [x] `Basic/Transitive.lean`: cyclic subspaces; transitivity is invariant under similarity and
  affine changes; transitive operators have injective, dense-range, non-closed-range `T - z`.
* [x] `Basic/Spectrum.lean`: transitive operators have connected spectrum, and on
  infinite-dimensional spaces connected essential spectrum equal to the spectrum (uses the Riesz
  idempotent).
* [x] `Riesz/`: for a disconnected spectrum, a nontrivial idempotent commuting with the operator,
  from boundary integrals of the resolvent over a grid of squares (rectangle Cauchy–Goursat);
  disconnection of the spectrum is an open condition.
* [x] `Basic/Hilbert.lean`: every separable infinite-dimensional complex Hilbert space is
  isometric to $L^2[0,1]$ (countable infinite Hilbert bases; disjoint indicators in $L^2$).
* [x] `Spectrum/Hilbert.lean`: transitivity and spectra transfer along isometries, which gives
  prescribed spectra and a transitive quasinilpotent on Hilbert space (the existence clause of
  `closure_transitive_hilbert_eq`).

### The tower framework (`Tower/`, `FunLp/Embedding.lean`)

* [x] `Tower/Extend.lean`: `TowerEmbedding J X` (levels embedded isometrically, compatibly and
  densely in a Banach space $X$); extension of compatible Lipschitz families and of compatible
  bounded operator families, with the algebra of extensions (sums, products, polynomials,
  inverses).
* [x] `Tower/Step.lean`: ordinary steps $E'=E\oplus_p M\oplus_p E$ (`OrdStep`), the maps $J$,
  $\operatorname{diag}(A,W,B)$, $DF$, the targets $F_{n,b}$ and sign vectors; `StepTower` with the
  families `iterDiag` (reference operators) and `iterDmap` (iterated targets).
* [x] `Tower/Cesaro.lean`: moments $\psi_K(c)$ of a simple random walk by recursion, and
  $\psi_K(0)^{1/p}/K\to0$. **Deviation from the draft:** the draft proves $h_n\rightharpoonup0$ in
  $L^p$ through $L^q$ duality; the formalization instead shows that Cesàro means of the $h_n$
  tend to $0$ in norm, from the finite-level identity
  $\lVert c\,J^Kb+\textstyle\sum h\rVert^p=\lVert b\rVert^p\psi_K(c)$, and concludes cyclicity
  without Hahn–Banach (an average of points within $\epsilon$ of a subspace is within $\epsilon$).
* [x] `Tower/Coord.lean`: finite $\ell^p$ spaces with coordinates; splitting coordinates into
  children.
* [x] `FunLp/Embedding.lean` (with `FunLp/Indicators`, `Intervals`, `Levels`, `Density`): the levels of a splitting tree embed densely into $L^p[0,1]$ by
  normalized indicators of root intervals and their equal parts (the only measure theory).
* [x] `Tower/CoordStep.lean`: ordinary steps in coordinates (`coordStep`) and binary splitting
  trees (`BinTree`), which are at once step towers and splitting trees with the same embeddings.

### Finite matrices (§2, §6) and polynomials (§7)

* [x] `Matrix/Lemma2A.lean` (with `Cyclic`, `BinOp`, `Embed`, `FourLists`): Lemma 2A (two
  applications of the binary operation), in the entrywise topology on matrices.
* [x] `Matrix/Lemma2AOp.lean`: the matrix action `matOp` on finite $\ell^p$ spaces and the
  operator-norm form of Lemma 2A with linear lifts (error proportional to $\lVert P\rVert+\lVert Q\rVert$).
* [x] `Path/PathLemma.lean` (with `LpBlock`, `Cauchy`, `ListModel`, `Model`, `Chain`): the
  finite path lemma of §6 in its net form for compact connected $K\ni0$ (approximate
  eigenvalues, polynomial bounds near $K$, resolvent bounds off $K$). Nilpotence by a
  filtration argument for Kronecker sums, not from small norm.
* [x] `Spectrum/Lemma7A.lean`: Lemma 7A (Taylor data with small values on $K$).

### Base constructions (§3–§5)

* [x] `Spectrum/Record.lean` (with `RecordDef`, `RecordAux`, `RecordTest`, `RecordLimit`,
  `RecordCyclic`): the record `SpecRecord p K` of what the §7 recursion delivers
  (per-step lifts, introduced targets, resolvent and polynomial bounds) and the limit argument
  (spectrum and cyclicity) on any Banach space containing the tower densely. §3 is the case
  $K=\lbrace 0\rbrace$.
* [x] `Spectrum/StepLemmas.lean`: one step of the recursion (uniform reachability of new targets
  by compactness, modified representatives from Lemma 7A, resolvents of nilpotents).
* [x] `Spectrum/Construction.lean` (with `ModFamily`, `Middle`, `ConstructionStep`): the recursion
  producing a `SpecRecord` on a binary splitting tree; the order of choices is in the module
  docstring.
* [x] `Spectrum/FunLp.lean`: `spectra_funLp` (affine normalization of $K$, necessity from
  `Basic/Spectrum.lean`).
* [x] `SeqSpace/` (with `Matrix/Lemma2ARange.lean`): one machine with parameters
  $(p,\alpha,\omega)$, $p\in[1,\infty]$, for §4, §5 and §7 on $\ell^p$ and $c_0$; only the
  certificate `SeqWeights` differs between $\ell^p$ ($1\lt p\lt\infty$), $c_0$ and $\ell^1$.
  Levels are $\ell^p(\mathrm{Fin}\,d)$ in difference coordinates with a second norm. The scalar
  lemmas and certificates, the embeddings, the tower, truncation and Lipschitz estimates,
  Lemma 2A with linear lifts and range information, the record `SeqRecord` and its limit
  argument (`RecordLimit`, `RecordCyclic`), the interpolation lemma (`Interpolation.lean`, with
  `InterpCyclic.lean`, `InterpLipschitz.lean`), the local step lemmas (`StepLemmas.lean`, with
  `StepLemmas/Coord.lean`, `StepLemmas/Analytic.lean`), the step `exists_seqStepOut`, the
  recursion and the assembly of `spectra_seqLp` and `spectra_c0` are proved. Gaps of the draft
  and their treatment are in the module docstrings.

### Later sections

* [x] `Inversion/` (§8): the four `nontransitiveInverse_*` targets. Key observation: in the
  nilpotent variable $w=z-1$ the forward construction of §8 is the §7 construction for the
  circle `circK` $=\lbrace w : \lvert w+1\rvert=1\rbrace$ (`Circle.lean`), whose middles
  $U\oplus 0\oplus U$ are exactly those of both §7 machines; so `SpecRecord p circK` and
  `SeqRecord p α ω circK` with their limit arguments are reused unchanged, and only the
  recursion changes. `Certificate.lean`: a transitive $T$ with $\sigma(T)=\mathbb T$ and
  $x,\Phi$ with $\Phi x=1$, $\Phi(T^{-k}x)=0$ ($k\ge1$) has a non-transitive inverse (both
  components of the resolvent set). `Transfer.lean`: transport along `≃L` (Hilbert case from
  $L^2$). `Witness.lean`: compatible functionals ($f_{m+1}\circ J=f_m$, replacing the draft's
  retractions $\pi_m$) extend to $X^*$; the moments survive the limit. `PowBound.lean`:
  algebraic perturbation of inverse moments (replacing the Cauchy estimate), unipotent power
  bounds. `Jet.lean`: the jet lemma (polynomials $q_j\equiv X^{j+1}$ mod $X^N$, small at every
  $U$ with $\lVert 1+U\rVert\le 1+\theta$) and the coefficient bound; they replace Lemma 7A in
  the `mod` field, with one request `θreq` on all later middles. `Correction*.lean`, `Cycle*.lean`:
  the finite correction lemma. `Stage`, `Step`, `Construction` ($L^p$) and `SeqAux`, `SeqStage`,
  `SeqStep`, `SeqConstruction` ($\ell^p$, $c_0$): the recursion with the witnesses carried along;
  `Targets.lean`: assembly ($T=1+T_0$).
* [x] `Adjoint/` (§9): `c0_and_adjoint_transitive`. The sequence-space machine on $c_0$ with
  the weights $\omega_m=\sqrt{m+1}$ (`Weights.lean`); the coordinate pairing and the Banach
  adjoint on $\ell^1$ (`Duality.lean`); the limit argument along bounded threads, which gives
  transitivity of the adjoint from the dual side without the bidual operator (`Thread.lean`);
  an explicit embedding of the tower into $c_0$ and the small tails of $\ell^1$ functionals
  (`Coords.lean`); the assembly with the affine normalization of $K$ (`Assembly.lean`).
* [x] `Hypercyclic/` (§10), function-space case; organization in the docstring of
  `Hypercyclic/FunLp.lean`. The power stage of the draft is merged into the middle of each §7
  step at $K=\lbrace 0\rbrace$ with $V=0$ (its new coordinates are extra roots), so the tower is
  still a binary splitting tree and no idle stages occur. `PowRecord p` extends
  `SpecRecord p {0}` by a time, a Taylor degree and estimates per step; its limit argument
  (`PowRecord.hasHypercyclicExponential`, through the abstract
  `hasHypercyclicExponential_of_returns`), the recursion (`Hypercyclic/Construction.lean`), the
  step `exists_powStepOut` with the finite power lemma `exists_powerBlock` (which uses the block
  model of the path lemma, `Path/BlockForm.lean`), `Hypercyclic/Exp.lean` (Taylor tails,
  $\sigma(e^{cq})=\lbrace 1\rbrace$ for quasinilpotent $q$) and `Hypercyclic/Orbit.lean` are
  proved.
* [x] `SeqSpace/Hyp*.lean` (§10 on $\ell^p$ and $c_0$): the same organization on the
  sequence-space machine. `SeqPowRecord` extends `SeqRecord p α ω {0}` by the power fields and a
  return bound in the auxiliary norm. The middle of each step carries the power block in both
  norms (auxiliary map $G'\oplus 1$); the endpoints are $p=1$ and $p=\infty$ of the same
  machine. The limit argument, the recursion, the step `exists_seqPowStepOut` (with
  `HypStepAux.lean`: a step and its enlargement by the power coordinates), its five sub-leaves
  (`HypLemmas.lean`, `HypLemmasAux.lean`) and the wiring of `hypercyclicExponential_seqLp` and
  `hypercyclicExponential_c0` are proved.
* [x] The Banach-space closure results (§11): the Calkin algebra (`CalkinAlgebra.lean`,
  `Calkin.lean`), semi-Fredholm
  perturbation (`SemiFredholm.lean`), Hilden's theorem (`Hilden.lean`, replacing Schauder's fixed
  point theorem), Riesz idempotents (`Riesz/`), spectral conditions passing to norm limits
  (`Limits.lean`), and Propositions C1 and C4 (`Main.lean`).
* [x] `Polynomial/` (§12): `square_not_transitive` and `prescribed_prime_divisors`.
  `DecRecursion.lean` (the §7 recursion with decorated stages), `Twist.lean` (twisting
  symmetries and their limits), `SquareRecord.lean` and `PolyRecord.lean` (the limit arguments
  of Theorems `square` and `prime`), `Grading.lean` with `GradedDef.lean`, `GradedShift.lean`,
  `GradedNormal.lean` (gradings, the normal form of Lemma `graded`, `exists_gradedCopy` and the
  graded step `exists_gradedStep` for `K = {0}` with middle `0`), `SquareConstruction.lean`,
  `Star.lean` with `ShortStar.lean` (Lemma `star`) and `StarApprox.lean` (the polynomial
  approximation of inverse branches, from `Analysis/Lavrentiev*.lean`), `PrimeStep.lean` with
  `IdleModel.lean`, `IdleChain.lean`, `IdleSplit.lean`, `IdleRecover.lean` (Lemma `idle`),
  `RefineChain.lean` (the change of grading order) and `PrimeRound.lean` (one round of the prime
  construction), `PrimeConstruction.lean` (schedule, records and normalization), `Hilbert.lean`
  (transfer to `H`); all proved.
* [x] `Universal/Approximation.lean`: Herrero's universality theorem on separable infinite-dimensional
  Hilbert space. A quasinilpotent with no compact positive power has sufficiently large
  orthogonal Krylov blocks. A similarity and a grading put each repeated finite Jordan block in
  the closure of its similarity orbit. Kernel flags and an orthogonal packing approximate
  arbitrary nilpotent targets by these repeated blocks. Together with the quasinilpotent
  approximation theorem in `Approx/Quasinilpotent.lean`, this proves `universalQuasinilpotentTheorem`.
* [x] `Closure/Classical.lean` with `Approx/`: the theorem of Apostol–Foiaş–Voiculescu
  on the closure of the nilpotents. Necessity and the spectral conditions for quasinilpotents
  are proved on every Banach space. Sufficiency on separable Hilbert spaces is
  `mem_closure_isNilpotent_of_spectralConditions`. Proved infrastructure in `Approx/`:
  `Similarity.lean` (closures of similarity orbits are invariant under similarity, compressions
  $PTP + \lambda(1-P)$ and idempotent corners), `NilClosure.lean` (nilpotent approximation along
  invariant flags), `Rota.lean` (Rota's similarity $\lVert V T V^{-1}\rVert \le \rho$ for
  $r(T) \lt \rho$; $0 \in \overline{S(Q)}$ for quasinilpotent $Q$), `Diagonal.lean` (diagonal
  operators, unitary matching of diagonals with $\varepsilon$-close entries),
  `HerreroMatrix.lean` and `HerreroNormal.lean` (diagonal operators with preconnected spectrum
  containing $0$ are norm limits of nilpotents), `ReducingKernel.lean` and
  `ApostolSalinas.lean` (approximately reducing kernels give nilpotents, after Apostol–Salinas),
  `LeftEssential.lean` and `Splitting.lean` (left and right essential spectra, index zero puts
  $\sigma_e$ into both, the three-block splitting at a uniformly diagonal part).
  `FredholmSpectralHoles.lean` proves that an arbitrarily small finite-rank perturbation moves
  the spectrum inside any open neighborhood of the essential spectrum under the AFV conditions.
  It uses regularization of exceptional nullities, meromorphic Fredholm inverses, Runge
  approximation and simultaneous rank-one corrections on the finitely many active components.
  `AbsorptionResidual.lean` reduces the near-spectrum approximation to local
  biquasitriangularity and the algebraic approximation theorem for orthogonal sums of finite
  blocks. The AFV-specific index criterion uses a cutoff resolvent integral, compact Cauchy
  transform, and finite-coordinate multiplier model in `IndexQuasitriangular*.lean`.
  The algebraic approximation proceeds by clearing spectral grid lines after adding scalar
  summands. `SpectralFeedback.lean`, `PoissonApproximation.lean`, and `InvertibleInterpolation.lean`
  give the rational feedback, pole approximation, and path estimates for this construction.
  `FiniteSpectrumApprox.lean` proves splitting across disjoint compact spectral sets, and
  `ApostolSalinas.lean` gives the spectral-radius estimate for an infinite-dimensional reducing
  kernel. `FiniteBlockLineCut.lean` clears one spectral line while preserving the previous
  cuts and the spectral neighborhood. `SpectralFeedbackIteration.lean` collects the successive
  scalar extensions into a single diagonal. `SpectralCellApprox.lean` and
  `StabilizedSpectralCells.lean` give the algebraic approximation and then the nilpotent
  approximation on the original space. `AFVAffineLines.lean` and
  `AFVStabilizedReduction.lean` apply these results to the two Hilbert closure targets.

## Inputs not in Mathlib

Riesz idempotents, the Calkin algebra and Atkinson-type facts beyond Mathlib's
`ContinuousLinearMap.IsFredholm` API, $L^p$ models by disjoint indicators, the polynomial
approximation used in §12 (the draft cites Mergelyan's theorem), and the two classical
Hilbert-space theorems of §11 with the tools of `Approx/`. Each is proved, or being proved, in
this repository; `Challenge.lean` assumes nothing beyond Mathlib.

## Progress log

* 2026-12-05: project created; statements fixed in `Challenge.lean`; 0/17 targets proved.
* 2026-12-05: basics, Calkin algebra, semi-Fredholm perturbation, Hilden's theorem; the three
  §11 targets `closure_transitive_subset`, `closure_transitive_hilbert_tfae`,
  `transitive_nowhereDense` are proved modulo the two Riesz lemmas. Skeletons of the tower
  framework (`Tower/`, `FunLp/Embedding.lean`, `Spectrum/Lemma7A.lean`) added.
* 2026-12-05: Riesz idempotents proved; **3/17 targets** (`closure_transitive_subset`,
  `closure_transitive_hilbert_tfae`, `transitive_nowhereDense`) proved with the standard axioms
  only. Interface of the §7 record (`Spectrum/Record.lean`) and the polynomial Lipschitz bound
  (`Basic/PolyLip.lean`) added.
* 2026-12-05: Cesàro moment bounds, Lemma 7A (with an explicit decay rate instead of
  compactness), the polynomial Lipschitz bound and the extension theorems of `Tower/Extend.lean`
  proved. Skeletons for the operator-norm Lemma 2A, the path lemma, coordinate steps, the step
  lemmas, the §7 recursion and `spectra_funLp` added.
* 2026-12-05: the tower framework is complete: ordinary steps, step towers, coordinate
  embeddings, and the dense embedding of splitting trees in $L^p[0,1]$
  (`SplitTree.exists_towerEmbedding`), all with the standard axioms only.
* 2026-12-05: the limit argument of §7 (`SpecRecord.exists_isTransitive_spectrum_eq`: a record
  and a dense embedding of its tower give a transitive operator with spectrum `K`) is proved with
  the standard axioms only.
* 2026-12-05: Lemma 2A (`Matrix/Lemma2A.lean`: cyclic nilpotents, the binary operation, block
  embeddings and the four-list coordinate changes) is proved with the standard axioms only.
* 2026-12-05: separable infinite-dimensional Hilbert spaces are isometric to $L^2[0,1]$;
  `closure_transitive_hilbert_eq` and `spectra_funLp` are now reduced to
  `spectraOfTransitiveAreContinua_funLp` (`Spectrum/FunLp.lean`), the only remaining `sorry`
  in their dependency closure.
* 2026-12-05: the operator-norm Lemma 2A with linear lifts, coordinate steps on binary splitting
  trees, the step lemmas of §7 and the assembly of `spectra_funLp` are proved with the standard
  axioms only. `spectra_funLp`, `closure_transitive_hilbert_eq` and the Hilbert transfer now
  depend only on the §7 recursion `exists_specRecord_funLp` and, through it, on the path lemma
  (both in progress).
* 2026-12-05: the §7 recursion (`exists_specRecord_funLp`) is proved. The only `sorry` in the
  dependency closure of `spectra_funLp` and `closure_transitive_hilbert_eq` is the path lemma
  `exists_pathNilpotent`. (`exists_modFamily` in `Spectrum/StepLemmas.lean` is not used: the
  recursion needs the constant chosen before the tolerance, `exists_modFamily_uniform`.)
* 2026-12-05: local preliminary Comparator run (`scripts/verify-comparator.sh --preliminary`,
  sandbox off, so not a Palomar report) on the three proved targets: accepted by the con-ron,
  NanoDa and Lean kernels (53692 declarations; 113 s; 4.7 GB peak memory).
* 2026-12-05: the path lemma of §6 is proved. **5/17 targets** (`spectra_funLp`,
  `closure_transitive_subset`, `closure_transitive_hilbert_tfae`,
  `closure_transitive_hilbert_eq`, `transitive_nowhereDense`) are proved with the standard
  axioms only. The local preliminary Comparator run on these five is accepted by the con-ron,
  NanoDa and Lean kernels (58993 declarations; 114 s; 5.5 GB peak memory).
* 2026-12-05: skeleton of §10 on $L^p[0,1]$ (`Hypercyclic/`): `hypercyclicExponential_funLp`
  is proved from the power recursion modulo one step `exists_powStepOut` and four analytic
  leaves; the power record, its limit argument and the recursion are sorry-free.
* 2026-12-05: §12 skeleton (`Polynomial/`, branch `wt/poly`): `square_not_transitive` and
  `prescribed_prime_divisors` are proved from 14 leaf lemmas (see the module docstrings). One
  round of the prime construction is one ordinary step (intermediate steps of Lemma `idle` and
  the change of order folded into the copying step). Open inputs: the model form of the path
  lemma along a segment (`exists_nilpotent_near_segment`) and the polynomial approximation of
  inverse branches on stars (`exists_comp_near_id`, Lavrentiev's theorem, not in Mathlib).
* 2026-12-05: skeletons of §12 (`Polynomial/`: `square_not_transitive` and
  `prescribed_prime_divisors` from 14 leaves) and of the sequence-space machine (`SeqSpace/`:
  `spectra_seqLp` and `spectra_c0` from leaf lemmas) merged; `Main.lean` wires all four
  targets through them.
* 2026-12-05: `lemma2A_range` (`Matrix/Lemma2ARange.lean`: Lemma 2A with a linear lift map and
  the range conditions used by the sequence-space step) is proved with the standard axioms only;
  `lemma2A` and `lemma2A_op` are now derived from the more informative `lemma2A_ranges` and
  `exists_pairs_linearLift`.
* 2026-12-05: the power step of §10 (`exists_powStepOut`, with `exists_lift_basis`,
  `OrdStep.exists_intro_family` and the enlargement lemmas of `Hypercyclic/Enlarge.lean`) is
  proved; the numbers of a §7 step are factored out as `exists_stepNumbers`, shared by
  `exists_stepOut` and `exists_powStepOut`. `hypercyclicExponential_funLp` now depends only on
  the finite power lemma (`exists_powerBlock`, `norm_matOp_fromBlocks_diag`).
* 2026-12-05: the finite power lemma of §10 (`Hypercyclic/PowerLemma.lean`, with the block form
  of the chain construction in `Path/BlockForm.lean`) is proved. **6/17 targets**:
  `hypercyclicExponential_funLp` is proved with the standard axioms only.
* 2026-12-05: `SeqSpace/Basic.lean`, `SeqSpace/Weights.lean` (the certificates `SeqWeights` for
  $\ell^p$ with $1\lt p\lt\infty$, for $c_0$ and for $\ell^1$, checked against the draft) and
  `SeqSpace/Embedding.lean` (dense embeddings into $\ell^p$ and $c_0$) are proved with the
  standard axioms only.
* 2026-12-05: the step of the sequence-space recursion (`exists_seqStepOut` and `SeqHyp.mod`,
  with `SeqSpace/StepMiddle.lean` and `SeqSpace/StepAux.lean`) and the tower, truncation and
  Lipschitz estimates (`SeqSpace/Tower.lean`, `Truncation.lean`, `Lipschitz.lean`; 43 lemmas)
  are proved. `spectra_seqLp` and `spectra_c0` now depend on 8 open declarations (the four
  local step lemmas and four lemmas of the limit argument of `SeqRecord`) and on the
  interpolation lemma.
* 2026-12-05: the limit argument of `SeqRecord` (`SeqSpace/RecordLimit.lean`: reference
  operators, the limit and its spectrum; `SeqSpace/RecordCyclic.lean`: telescoping, the orbit
  estimate and transitivity) is proved. `spectra_seqLp` and `spectra_c0` now depend only on the
  four local step lemmas and the interpolation lemma.
* 2026-12-05: the six §12 leaves of the square theorem (the twist exclusion, the graded
  lemmas, the initial stage, Lemma `graded` as `exists_gradedCopy` and the graded step) are
  proved. **7/17 targets**: `square_not_transitive` is proved with the standard axioms only.
* 2026-12-05: the interpolation lemma of the sequence-space step (`exists_interpolation`, by
  induction on the order with the cyclic algebra of the nilpotent) is proved with the standard
  axioms only. `spectra_seqLp` and `spectra_c0` now depend only on the four local step lemmas.
* 2026-12-05: §12 leaves L10 (`exists_nilpotent_near_segment`) and L11 (`exists_idle`, Lemma
  `idle`) are proved; L11 uses the statement of the recovery list. Skeleton of §10 on $\ell^p$
  and $c_0$ (`SeqSpace/Hyp*.lean`) merged: both targets are proved from one step
  `exists_seqPowStepOut`.
* 2026-12-05: the local lemmas of the sequence-space step (`exists_seqCoordStep`,
  `exists_resolventBound`, `exists_liftField`, `exists_newField`) are proved. The skeleton's
  statement of `exists_liftField` was false for `d = 0` (a negative auxiliary bound is then
  admissible); it now assumes `1 ≤ d`, which every stage has. **9/17 targets**: `spectra_seqLp`
  and `spectra_c0` are proved with the standard axioms only. The local preliminary Comparator
  run (sandbox off, so not a Palomar report) on the nine proved targets is accepted by the
  con-ron, NanoDa and Lean kernels (69617 declarations; 202 s; 4.4 GB peak memory).
* 2026-12-05: the step of §10 on $\ell^p$ and $c_0$ (`exists_seqPowStepOut`) is proved from the
  five sub-leaves of `SeqSpace/HypLemmas.lean`; `hypercyclicExponential_seqLp` and
  `hypercyclicExponential_c0` now depend only on them.
* 2026-12-05: §9 (`Adjoint/`) is proved. **10/17 targets**: `c0_and_adjoint_transitive` is
  proved with the standard axioms only. The draft's argument holds; the formalization re-indexes
  the weights, uses one group per level, absorbs the cutoff loss through the growth of the
  weights, and replaces the bidual operator by finite truncations. The local preliminary
  Comparator run (sandbox off) on the ten proved targets is accepted by the con-ron, NanoDa
  and Lean kernels (69784 declarations; 173 s; 4.7 GB peak memory).
* 2026-12-06: the five sub-leaves of the §10 step on $\ell^p$ and $c_0$, the polynomial
  approximation of inverse branches on stars (`exists_comp_near_id`, by Hartogs–Rosenthal,
  Runge's pole pushing and continuous logarithms instead of Mergelyan's theorem; 1133 lines in
  `Analysis/Lavrentiev*.lean` and `Polynomial/StarApprox.lean`) and the remaining §12 leaves
  (Lemma `star`, the recovery list, the change of order, the prime round, the normalization)
  are proved. **13/17 targets**: `hypercyclicExponential_seqLp`, `hypercyclicExponential_c0`
  and `prescribed_prime_divisors` are proved with the standard axioms only. Open: the four
  targets of §8.
* 2026-12-06: the local preliminary Comparator run (sandbox off, so not a Palomar report) on the
  thirteen proved targets is accepted by the con-ron, NanoDa and Lean kernels (75936
  declarations; 172 s; 6.3 GB peak memory).
* 2026-12-06: §8 (`Inversion/`) is proved. **17/17 targets**: `nontransitiveInverse_funLp`,
  `nontransitiveInverse_hilbert`, `nontransitiveInverse_seqLp` and `nontransitiveInverse_c0`
  are proved with the standard axioms only. The draft's argument holds. The formalization
  works in the nilpotent variable (the §7 recursions for the circle $\lvert w+1\rvert=1$),
  replaces the retractions $\pi_m$ by exactly compatible functionals, the Cauchy estimate by an
  algebraic perturbation bound for inverse powers, and Lemma 7A by the jet lemma with one
  request $\theta$ on later middles; moment radii $1-1/(4(m+1))$ and budgets $4\cdot 4^{-m}$ are
  re-chosen so that the zones of §7 for the circle are covered.
* 2026-12-06: the local preliminary Comparator run (sandbox off, so not a Palomar report) on all
  17 targets with `comparator.json` is accepted by the con-ron, NanoDa and Lean kernels (76819
  declarations; 203 s; 5.3 GB peak memory).
* 2026-12-06: the Banach-space half of `Closure/Classical.lean` is proved: the necessity half of
  the theorem of Apostol–Foiaş–Voiculescu (`spectralConditions_of_mem_closure_isNilpotent`) and
  the spectral conditions for quasinilpotents (`spectralConditions_of_spectrum_eq_zero`). The
  limit arguments of Proposition C1 are generalized to norm limits of any set of operators in
  `Closure/Limits.lean`, which now also holds `spectrum_eq_zero_of_isNilpotent`; C1 uses them.
* 2026-12-06: `Approx/` (4506 lines, ten modules) is proved: similarity orbits, nilpotents along
  flags, Rota's similarity, diagonal operators with Herrero's theorem in the diagonal case,
  reducing kernels and the Apostol–Salinas lemma, left and right essential spectra and the
  three-block splitting. The design's window lemma (§10.2 of the plan) is false (a $3\times3$
  counterexample); the replacement allows a perturbation after the similarity.
* 2026-12-06: `Approx/Quasinilpotent.lean` proves nilpotent approximation for quasinilpotents
  via finite Krylov subspaces, a two-block model and the Apostol–Salinas argument.
* 2026-12-06: Apostol–Herrero universality and the finite-rank spectral neighborhood theorem
  are proved. The two Hilbert closure targets now state the unconditional results and still
  depend on the single AFV sufficiency hole. The strict axiom audit reports 15/17 complete for
  these unconditional target statements.
* 2026-12-06: proved the adjoint invariance of the semi-Fredholm zero-index condition,
  spectral splitting across disjoint compact sets, and algebraic approximation for finite
  spectrum and for orthogonal sums of uniformly bounded finite blocks. Verified the cutoff
  resolvent identity, the compact Cauchy inverse on localized derivative tests, and the
  adjoint quasitriangularity of the derivative compression. Proved the spectral-radius bound
  for nilpotent approximation with a reducing kernel. The final AFV proof still needs the
  stabilized spectral cuts and the resulting algebraic approximations of the residual corners.
* 2026-12-06: proved the finite spectral cuts, their stability under scalar extensions, and the
  absorption of the resulting algebraic approximations. The AFV sufficiency proof now closes
  `closure_transitive_hilbert_tfae` and `closure_transitive_hilbert_eq`. The full build and
  the strict axiom audit passed for all 17 unconditional targets.
* 2026-12-06: the local preliminary Comparator run accepted all 17 unconditional targets in
  Lean, NanoDa and con-ron. The exported solution contained 85,896 declarations.
* 2026-12-13: answered the Palomar review of submission `rjq51jis152v` (commit e1a1b24). Its first
  two requests were already met by the metadata of 26febf4 (zero in the essential spectrum; the
  universality theorem stated as the containment used). For the third, the universality theorem
  is now attributed everywhere (metadata, README, `Challenge.lean`, Lean docstrings) to Herrero,
  *Almost every quasinilpotent Hilbert space operator is a universal quasinilpotent*, Proc. AMS
  71 (1978), whose main theorem, as stated in its abstract (checked through OpenAlex), is the
  dichotomy that `UniversalQuasinilpotentTheorem` formalizes; the citations of Herrero (1976)
  and Apostol (1980), whose texts were not checked, were dropped, and "Apostol–Herrero" became
  "Herrero". Since both classical theorems are proved in Lean, `formalization.yaml` no longer
  lists them as `literature_dependencies` (which the schema defines as results assumed, not
  proved). The workflow's concurrency group now includes the event name, so a push no longer
  cancels a dispatched run.
