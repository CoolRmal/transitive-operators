module

public import TransitiveOperators.SeqSpace.RecordLimit
public import TransitiveOperators.SeqSpace.Lipschitz
public import TransitiveOperators.SeqSpace.Truncation
public import TransitiveOperators.Basic.Transitive

/-!
# Cyclicity of the limit operator on sequence towers

Manuscript l. 619–660 (`ℓ^p`), l. 955–962 (`c₀`), l. 1016–1058 and 1084–1092 (`ℓ^1`),
l. 760–790 and 1402–1409 (the orbit estimate). Fix a record `𝔯`, a weight certificate, a dense
embedding `𝔈` into a Banach space `X`, the truncations `π`, the reference operators `R m` and
their limit `T`.

* *Orbit estimate* (`tendsto_infDist_F`, (ispseq-orbit), l. 619–622, 1402–1409): for a fixed
  group `N` and `x ∈ X`, `dist(F N K (π x), W_x(T)) → 0` as `K → ∞`. For `N + K` with
  `ρ (N + K) ≥ ‖x‖`, `mod` gives `g` with `g(t) (π x) = F (π x)`; then
  `dist ≤ ‖g(T) x - ι F(π x)‖ ≤ ‖g(T) - g(R)‖ ‖x‖ + ‖g(R) (x - ι π x)‖ ≤ γ ‖x‖ + max (Mb, 1)
  ‖x - ι π x‖`, by `norm_aeval_sub_aeval_le` with `‖T‖, ‖R‖ ≤ bound + 1`, `‖T - R‖ ≤ r`, the
  tail estimate (`Truncation.norm_sub_π_le`, with `aeval_iterDiag`) and `g(R) ι = ι g(t)`.
* *Telescoping* (`norm_ι_F_sub_le`, l. 623–655, 1046–1058, 955–961): if `‖x‖ ≤ ρ` on the group
  and `‖π N x‖_Y ≥ 1` (all cutoffs saturate at the old head), then for `K ≥ N + 1`
  `‖ι F N K (π x) - ι b N‖ ≤ ∑ ε + C_b ‖(ω δ)‖_p + 2 ‖b‖ ∑ λ ν^{-1/p} δ + ‖b‖_Y ‖(λ ω)‖_p`,
  with `C_b = lipC N K` (`SeqTower.ny_F_sub_le`): sum `approx` over the steps, write
  `DF (u, c, v) = J F v + (F u - F v, 0, 0)` and `w = J (J^K b) - (J^K b, 0, 0)`, and use the
  disjointness of difference coordinates (`SeqTower.norm_blockSum`) and
  `|φ(‖V u‖_Y) - φ(‖π N x‖_Y)| ≤ 2 ν^{-1/p} δ` (`SeqTower.pw_nuW_mul_ny_down_le`).
* *Transitivity* (`isTransitive`, l. 656–660, 1088–1092): for `x ≠ 0`, rescale so that
  `‖π N x‖_Y ≥ 1` eventually (`Truncation.exists_le_ny_π`); for a target `y = ι n s`,
  `s ∈ D n` (`recur`), along the groups `N = n + K'` with `b N = J^{K'} s` the telescoping
  bound tends to `0` (`SeqWeights.read`, `SeqWeights.target`, `exists_secNorm_le`,
  `SeqWeights.kap_lower`, summability of `ε`), so `y ∈ W_x(T)`; such `y` are dense.
-/

@[expose] public section

noncomputable section

open Filter Topology Polynomial
open scoped ENNReal NNReal

namespace TransitiveOperators

/-! ### Auxiliary facts on finite `ℓ^p` norms and the weights -/

section aux

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

private theorem toReal_pos_of_ne_top' (hp : p ≠ ⊤) : 0 < p.toReal :=
  ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hp

private theorem abs_le_norm_toLp' {ι : Type*} [Fintype ι] (f : ι → ℝ) (i : ι) :
    |f i| ≤ ‖(WithLp.toLp p f : PiLp p (fun _ : ι => ℝ))‖ := by
  simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (WithLp.toLp p f) i

private theorem norm_toLp_top_le' {ι : Type*} [Fintype ι] {f : ι → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ i, |f i| ≤ M) : ‖(WithLp.toLp ⊤ f : PiLp ⊤ (fun _ : ι => ℝ))‖ ≤ M := by
  rw [PiLp.norm_toLp]
  exact (pi_norm_le_iff_of_nonneg hM).2 fun i => by simpa [Real.norm_eq_abs] using h i

/-- The norm of `ℓ^p(ι)` is monotone in the moduli of the entries. -/
private theorem norm_toLp_le_of_abs_le {ι : Type*} [Fintype ι] {f g : ι → ℝ}
    (h : ∀ i, |f i| ≤ |g i|) :
    ‖(WithLp.toLp p f : PiLp p (fun _ : ι => ℝ))‖ ≤
      ‖(WithLp.toLp p g : PiLp p (fun _ : ι => ℝ))‖ := by
  rcases eq_or_ne p ⊤ with rfl | hp
  · exact norm_toLp_top_le' (norm_nonneg _) fun i => (h i).trans (abs_le_norm_toLp' g i)
  · have hP := toReal_pos_of_ne_top' hp
    rw [PiLp.norm_eq_sum hP, PiLp.norm_eq_sum hP]
    simp only [Real.norm_eq_abs]
    exact Real.rpow_le_rpow (by positivity)
      (Finset.sum_le_sum fun i _ => Real.rpow_le_rpow (abs_nonneg _) (h i) hP.le) (by positivity)

private theorem norm_toLp_mul {ι : Type*} [Fintype ι] {c : ℝ} (hc : 0 ≤ c) (g : ι → ℝ) :
    ‖(WithLp.toLp p (fun i => c * g i) : PiLp p (fun _ : ι => ℝ))‖ =
      c * ‖(WithLp.toLp p g : PiLp p (fun _ : ι => ℝ))‖ := by
  have h : (fun i => c * g i) = c • g := rfl
  rw [h, WithLp.toLp_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg hc]

/-- The steps of group `N` reindexed from `0`. -/
private theorem sum_Icc_eq_sum_range (g : ℕ → ℝ) (N : ℕ) :
    ∑ m ∈ Finset.Icc N (2 * N), g m = ∑ i ∈ Finset.range (N + 1), g (N + i) := by
  rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range,
    show 2 * N + 1 - N = N + 1 by omega]

private theorem pw_inv (p : ℝ≥0∞) {a : ℝ} (ha : 0 ≤ a) : pw p a⁻¹ = (pw p a)⁻¹ :=
  Real.inv_rpow ha _

end aux

/-! ### Facts on sequence towers -/

namespace SeqTower

variable {p : ℝ≥0∞} [Fact (1 ≤ p)] {α ω : ℕ → ℝ} (𝔗 : SeqTower p α ω) {X : Type*}
  [NormedAddCommGroup X] [NormedSpace ℂ X] {𝔈 : TowerEmbedding 𝔗.J X}

/-- `blockSum`, placed in `X`, is the sum of its terms. -/
private theorem ι_blockSum (N : ℕ) (y : ∀ i, 𝔗.E (N + i)) (K : ℕ) :
    𝔈.ι (N + K) (𝔗.blockSum N y K) =
      ∑ i ∈ Finset.range K, 𝔈.ι (N + i + 1) ((𝔗.step (N + i)).tri (y i) 0 0) := by
  induction K with
  | zero =>
    rw [Finset.sum_range_zero]
    exact map_zero _
  | succ K ih =>
    rw [Finset.sum_range_succ, ← ih]
    show 𝔈.ι (N + K + 1) (𝔗.J (N + K) (𝔗.blockSum N y K) + (𝔗.step (N + K)).tri (y K) 0 0) = _
    rw [map_add, 𝔈.ι_J]

/-- Terms vanishing from `n` on do not change `blockSum` in `X`. -/
private theorem ι_blockSum_eq_of_le (N : ℕ) (y : ∀ i, 𝔗.E (N + i)) {n : ℕ}
    (hy : ∀ i, n ≤ i → y i = 0) {K : ℕ} (hK : n ≤ K) :
    𝔈.ι (N + K) (𝔗.blockSum N y K) = 𝔈.ι (N + n) (𝔗.blockSum N y n) := by
  rw [ι_blockSum, ι_blockSum]
  symm
  refine Finset.sum_subset (Finset.range_mono hK) fun i _ hin => ?_
  rw [hy i (by simpa using hin), SeqStep.tri_zero, map_zero]

/-- The repeated last slot of a truncation is the earlier truncation. -/
private theorem down_π (π : 𝔗.Truncation 𝔈) (N : ℕ) (x : X) (K : ℕ) :
    𝔗.down N K (π.π (N + K) x) = π.π N x := by
  induction K with
  | zero => rfl
  | succ K ih =>
    show 𝔗.down N K ((𝔗.step (N + K)).lst (π.π (N + K + 1) x)) = π.π N x
    rw [π.lst_π, ih]

/-- `DF (u, c, v) = J F v + (F u - F v, 0, 0)`. -/
private theorem dmap_eq {m : ℕ} (G : 𝔗.E m → 𝔗.E m) (z : 𝔗.E (m + 1)) :
    (𝔗.step m).dmap G z = 𝔗.J m (G ((𝔗.step m).lst z)) +
      (𝔗.step m).tri (G ((𝔗.step m).fst z) - G ((𝔗.step m).lst z)) 0 0 := by
  rw [SeqStep.dmap, J_apply, ← SeqStep.tri_add, add_sub_cancel, add_zero, add_zero]

/-- `(0, 0, v) = J v - (v, 0, 0)`. -/
private theorem tri_zero_zero {m : ℕ} (v : 𝔗.E m) :
    (𝔗.step m).tri 0 0 v = 𝔗.J m v - (𝔗.step m).tri v 0 0 := by
  rw [J_apply, ← SeqStep.tri_sub]
  simp only [sub_self, sub_zero]

end SeqTower

namespace SeqRecord

open TowerEmbedding

variable {p : ℝ≥0∞} [Fact (1 ≤ p)] {α ω : ℕ → ℝ} {K : Set ℂ} (𝔯 : SeqRecord p α ω K)

/-- The Lipschitz constant `C_b` of group `N` through level `N + K`. -/
def lipC (N K : ℕ) : ℝ :=
  2 * pw p (kapW α N)⁻¹ * 𝔯.tower.ny N (𝔯.b N) + ∑ i ∈ Finset.range K, 𝔯.ε (N + i + 1)

/-- The group maps are Lipschitz in the auxiliary norm with constant `lipC`. -/
theorem ny_F_sub_le (N K : ℕ) (z z' : 𝔯.tower.E (N + K)) :
    𝔯.tower.ny (N + K) (𝔯.F N K z - 𝔯.F N K z') ≤ 𝔯.lipC N K * 𝔯.tower.ny (N + K) (z - z') :=
  𝔯.tower.ny_F_sub_le 𝔯.ε_nonneg 𝔯.F_zero 𝔯.diff N K z z'

private theorem lipC_nonneg (N K : ℕ) : 0 ≤ 𝔯.lipC N K := by
  have h1 := pw_nonneg p (inv_nonneg.2 (kapW_pos 𝔯.tower.α_pos 𝔯.tower.α_lt_one N).le)
  have h2 := 𝔯.tower.ny_nonneg N (𝔯.b N)
  have h3 : 0 ≤ ∑ i ∈ Finset.range K, 𝔯.ε (N + i + 1) :=
    Finset.sum_nonneg fun i _ => 𝔯.ε_nonneg _
  exact add_nonneg (mul_nonneg (mul_nonneg zero_le_two h1) h2) h3

private theorem lipC_mono (N : ℕ) {i K : ℕ} (h : i ≤ K) : 𝔯.lipC N i ≤ 𝔯.lipC N K :=
  add_le_add le_rfl
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h) fun _ _ _ => 𝔯.ε_nonneg _)

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
  {𝔈 : TowerEmbedding 𝔯.J X} (π : 𝔯.tower.Truncation 𝔈)

/-! ### The telescoping identity

Along the truncations `x_m = π m x`, write `x_{N+i+1} = (u, c, x_{N+i})`. Summing (ispseq-rec)
over the steps of group `N` gives
`ι F N K (x_{N+K}) = ∑ errors + ι blockSum tv + (∑ cf) ι b - ι blockSum tw`, with the
differences `tv i = F u - F x_{N+i}` and the target corrections `tw i = cf i J^i b` in the
difference coordinates, and the coefficients `cf i = λ φ` of the new terms. -/

/-- The cutoff value of group `N` at step `i` on the truncations of `x`. -/
private def phi (N : ℕ) (x : X) (i : ℕ) : ℝ :=
  cutoff (𝔯.tower.ny N (𝔯.tower.down N i ((𝔯.tower.step (N + i)).fst (π.π (N + i + 1) x))))

/-- The coefficient of the target in the new term of group `N` at step `i`. -/
private def cf (N : ℕ) (x : X) (i : ℕ) : ℂ :=
  if i ≤ N then ((lamW α N (N + i) * 𝔯.phi π N x i : ℝ) : ℂ) else 0

/-- The difference of the group map at the two endpoints of step `N + i`. -/
private def tv (N : ℕ) (x : X) (i : ℕ) : 𝔯.tower.E (N + i) :=
  𝔯.F N i ((𝔯.tower.step (N + i)).fst (π.π (N + i + 1) x)) - 𝔯.F N i (π.π (N + i) x)

/-- The correction of the target at step `N + i`. -/
private def tw (N : ℕ) (x : X) (i : ℕ) : 𝔯.tower.E (N + i) :=
  𝔯.cf π N x i • Jpow 𝔯.tower.J N i (𝔯.b N)

/-- The error of (ispseq-rec) at step `N + i`. -/
private def terr (N : ℕ) (x : X) (i : ℕ) : 𝔯.tower.E (N + i + 1) :=
  𝔯.F N (i + 1) (π.π (N + i + 1) x) -
    (𝔯.tower.step (N + i)).dmap (𝔯.F N i) (π.π (N + i + 1) x) -
    𝔯.tower.grpH 𝔯.b N i (π.π (N + i + 1) x)

omit [CompleteSpace X] in
private theorem ι_F_eq (N : ℕ) (x : X) (K : ℕ) :
    𝔈.ι (N + K) (𝔯.F N K (π.π (N + K) x)) =
      ∑ i ∈ Finset.range K, 𝔈.ι (N + i + 1) (𝔯.terr π N x i) +
        𝔈.ι (N + K) (𝔯.tower.blockSum N (𝔯.tv π N x) K) +
        (∑ i ∈ Finset.range K, 𝔯.cf π N x i) • 𝔈.ι N (𝔯.b N) -
        𝔈.ι (N + K) (𝔯.tower.blockSum N (𝔯.tw π N x) K) := by
  induction K with
  | zero =>
    rw [𝔯.F_zero, map_zero, Finset.sum_range_zero, Finset.sum_range_zero, zero_smul]
    show (0 : X) = 0 + 𝔈.ι (N + 0) 0 + 0 - 𝔈.ι (N + 0) 0
    simp
  | succ K ih =>
    have hz : (𝔯.tower.step (N + K)).lst (π.π (N + K + 1) x) = π.π (N + K) x := π.lst_π _ x
    have hF : 𝔯.F N (K + 1) (π.π (N + K + 1) x) =
        (𝔯.tower.step (N + K)).dmap (𝔯.F N K) (π.π (N + K + 1) x) +
          𝔯.tower.grpH 𝔯.b N K (π.π (N + K + 1) x) + 𝔯.terr π N x K := by
      simp only [terr]
      abel
    have hD : 𝔈.ι (N + K + 1) ((𝔯.tower.step (N + K)).dmap (𝔯.F N K) (π.π (N + K + 1) x)) =
        𝔈.ι (N + K) (𝔯.F N K (π.π (N + K) x)) +
          𝔈.ι (N + K + 1) ((𝔯.tower.step (N + K)).tri (𝔯.tv π N x K) 0 0) := by
      rw [𝔯.tower.dmap_eq, map_add, 𝔈.ι_J, hz]
      rfl
    have hG : 𝔈.ι (N + K + 1) (𝔯.tower.grpH 𝔯.b N K (π.π (N + K + 1) x)) =
        𝔯.cf π N x K • 𝔈.ι N (𝔯.b N) -
          𝔈.ι (N + K + 1) ((𝔯.tower.step (N + K)).tri (𝔯.tw π N x K) 0 0) := by
      by_cases hK : K ≤ N
      · set c : ℂ := ((lamW α N (N + K) * 𝔯.phi π N x K : ℝ) : ℂ) with hc
        have hcf : 𝔯.cf π N x K = c := by rw [cf, ite_eq_left hK]
        have hs : (𝔯.tower.step (N + K)).tri (c • Jpow 𝔯.tower.J N K (𝔯.b N)) 0 0 =
            c • (𝔯.tower.step (N + K)).tri (Jpow 𝔯.tower.J N K (𝔯.b N)) 0 0 := by
          rw [← SeqStep.tri_smul, smul_zero, smul_zero]
        rw [hcf, tw, hcf, hs, SeqTower.grpH, ite_eq_left hK]
        change 𝔈.ι (N + K + 1) (c • (𝔯.tower.step (N + K)).tri 0 0
          (Jpow 𝔯.tower.J N K (𝔯.b N))) = _
        rw [𝔯.tower.tri_zero_zero, smul_sub, map_sub, map_smul, map_smul, 𝔈.ι_J, 𝔈.ι_Jpow]
      · have hcf : 𝔯.cf π N x K = 0 := by rw [cf, ite_eq_right hK]
        rw [SeqTower.grpH, ite_eq_right hK, tw, hcf, zero_smul, zero_smul, SeqStep.tri_zero,
          map_zero, sub_zero]
    have hB : ∀ y : ∀ i, 𝔯.tower.E (N + i),
        𝔈.ι (N + (K + 1)) (𝔯.tower.blockSum N y (K + 1)) =
          𝔈.ι (N + K) (𝔯.tower.blockSum N y K) +
            𝔈.ι (N + K + 1) ((𝔯.tower.step (N + K)).tri (y K) 0 0) := fun y => by
      show 𝔈.ι (N + K + 1) (𝔯.tower.J (N + K) (𝔯.tower.blockSum N y K) +
        (𝔯.tower.step (N + K)).tri (y K) 0 0) = _
      rw [map_add, 𝔈.ι_J]
    show 𝔈.ι (N + K + 1) (𝔯.F N (K + 1) (π.π (N + K + 1) x)) = _
    rw [hF, map_add, map_add, hD, hG, hB, hB, Finset.sum_range_succ, Finset.sum_range_succ, ih,
      add_smul]
    abel

omit [CompleteSpace X] in
/-- The difference created at step `N + i`, with the last slot written as the truncation. -/
private theorem diffSeq_eq (N : ℕ) (x : X) (i : ℕ) :
    π.diffSeq x (N + i) = 𝔯.tower.ny (N + i)
      ((𝔯.tower.step (N + i)).fst (π.π (N + i + 1) x) - π.π (N + i) x) := by
  rw [SeqTower.Truncation.diffSeq, π.lst_π]

omit [CompleteSpace X] in
/-- The cutoff loss at step `N + i`: `|φ(‖V u‖_Y) - 1| ≤ 2 ν^{-1/p} δ` once
`‖π N x‖_Y ≥ 1`. -/
private theorem abs_phi_sub_one_le (N : ℕ) (x : X) (hφ : 1 ≤ 𝔯.tower.ny N (π.π N x)) (i : ℕ) :
    |𝔯.phi π N x i - 1| ≤ 2 * (pw p (nuW α N (N + i))⁻¹ * π.diffSeq x (N + i)) := by
  have h1 : cutoff (𝔯.tower.ny N (π.π N x)) = 1 := cutoff_eq_one hφ
  rw [phi, ← h1]
  refine (abs_cutoff_sub_le _ _).trans (mul_le_mul_of_nonneg_left ?_ zero_le_two)
  refine (𝔯.tower.abs_ny_sub_ny_le N _ _).trans ?_
  have hν0 := nuW_pos 𝔯.tower.α_lt_one N (N + i)
  have hν := pw_pos p hν0
  have hd := 𝔯.tower.pw_nuW_mul_ny_down_le N i
    ((𝔯.tower.step (N + i)).fst (π.π (N + i + 1) x) - π.π (N + i) x)
  rw [← 𝔯.tower.down_π π N x i, ← map_sub, pw_inv p hν0.le, 𝔯.diffSeq_eq π, inv_mul_eq_div,
    le_div_iff₀' hν]
  exact hd

set_option linter.unusedSectionVars false in
/-- **The telescoping estimate** (l. 623–655, 1046–1058, 955–961). -/
theorem norm_ι_F_sub_le (N : ℕ) (x : X) (hρ : ∀ K, ‖x‖ ≤ 𝔯.ρ (N + K + 1))
    (hφ : 1 ≤ 𝔯.tower.ny N (π.π N x)) (K : ℕ) (hK : N + 1 ≤ K) :
    ‖𝔈.ι (N + K) (𝔯.F N K (π.π (N + K) x)) - 𝔈.ι N (𝔯.b N)‖ ≤
      ∑ i ∈ Finset.range K, 𝔯.ε (N + i + 1) +
        𝔯.lipC N K * secNorm p (fun m => ω m * π.diffSeq x m) N K +
        2 * ‖𝔯.b N‖ *
          ∑ m ∈ Finset.Icc N (2 * N), lamW α N m * pw p (nuW α N m)⁻¹ * π.diffSeq x m +
        𝔯.tower.ny N (𝔯.b N) * secNorm p (fun m => lamW α N m * ω m) N (N + 1) := by
  have hα0 := 𝔯.tower.α_pos
  have hα1 := 𝔯.tower.α_lt_one
  have hω := 𝔯.tower.ω_pos
  have hlam : ∀ i, 0 ≤ lamW α N (N + i) := fun i => lamW_nonneg hα0 hα1 N (N + i)
  set A := ∑ i ∈ Finset.range K, 𝔈.ι (N + i + 1) (𝔯.terr π N x i) with hA
  set B := 𝔈.ι (N + K) (𝔯.tower.blockSum N (𝔯.tv π N x) K) with hB
  set S := ∑ i ∈ Finset.range K, 𝔯.cf π N x i with hS
  set D := 𝔈.ι (N + K) (𝔯.tower.blockSum N (𝔯.tw π N x) K) with hD
  have hsplit : 𝔈.ι (N + K) (𝔯.F N K (π.π (N + K) x)) - 𝔈.ι N (𝔯.b N) =
      A + B + (S - 1) • 𝔈.ι N (𝔯.b N) - D := by
    rw [𝔯.ι_F_eq π N x K, sub_smul, one_smul]
    abel
  -- the errors of (ispseq-rec)
  have e1 : ‖A‖ ≤ ∑ i ∈ Finset.range K, 𝔯.ε (N + i + 1) := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [LinearIsometry.norm_map]
    exact 𝔯.approx N i _ ((π.norm_le _ x).trans (hρ i))
  -- the differences, in disjoint difference coordinates
  have e2 : ‖B‖ ≤ 𝔯.lipC N K * secNorm p (fun m => ω m * π.diffSeq x m) N K := by
    rw [hB, LinearIsometry.norm_map, 𝔯.tower.norm_blockSum]
    calc _ ≤ ‖(WithLp.toLp p (fun i : Fin K => 𝔯.lipC N K * (ω (N + i) * π.diffSeq x (N + i))) :
          PiLp p (fun _ : Fin K => ℝ))‖ := norm_toLp_le_of_abs_le fun i => ?_
      _ = _ := norm_toLp_mul (𝔯.lipC_nonneg N K) _
    have hny := 𝔯.tower.ny_nonneg (N + i) (𝔯.tv π N x i)
    have hd := π.diffSeq_nonneg x (N + i)
    have hL := 𝔯.lipC_nonneg N K
    rw [abs_of_nonneg (mul_nonneg (hω _).le hny),
      abs_of_nonneg (mul_nonneg hL (mul_nonneg (hω _).le hd))]
    have h1 : 𝔯.tower.ny (N + i) (𝔯.tv π N x i) ≤ 𝔯.lipC N i * π.diffSeq x (N + i) := by
      rw [𝔯.diffSeq_eq π]
      exact 𝔯.ny_F_sub_le N i _ _
    have h2 : 𝔯.tower.ny (N + i) (𝔯.tv π N x i) ≤ 𝔯.lipC N K * π.diffSeq x (N + i) :=
      h1.trans (mul_le_mul_of_nonneg_right (𝔯.lipC_mono N i.isLt.le) hd)
    calc ω (N + i) * 𝔯.tower.ny (N + i) (𝔯.tv π N x i)
        ≤ ω (N + i) * (𝔯.lipC N K * π.diffSeq x (N + i)) :=
          mul_le_mul_of_nonneg_left h2 (hω _).le
      _ = 𝔯.lipC N K * (ω (N + i) * π.diffSeq x (N + i)) := by ring
  -- the cutoff loss
  have e3 : ‖(S - 1) • 𝔈.ι N (𝔯.b N)‖ ≤ 2 * ‖𝔯.b N‖ *
      ∑ m ∈ Finset.Icc N (2 * N), lamW α N m * pw p (nuW α N m)⁻¹ * π.diffSeq x m := by
    have hS' : S = ((∑ i ∈ Finset.range (N + 1), lamW α N (N + i) * 𝔯.phi π N x i : ℝ) : ℂ) := by
      rw [hS, ← Finset.sum_subset (Finset.range_mono hK) fun i _ hi => ?_]
      · rw [Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [cf, ite_eq_left (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))]
      · rw [cf, ite_eq_right]
        simpa using hi
    have hsum1 : ∑ i ∈ Finset.range (N + 1), lamW α N (N + i) = 1 := by
      rw [← sum_Icc_eq_sum_range (fun m => lamW α N m)]
      exact sum_lamW hα0 hα1 N
    have heq : ∑ i ∈ Finset.range (N + 1), lamW α N (N + i) * 𝔯.phi π N x i - 1 =
        ∑ i ∈ Finset.range (N + 1), lamW α N (N + i) * (𝔯.phi π N x i - 1) := by
      simp only [mul_sub, mul_one, Finset.sum_sub_distrib, hsum1]
    have habs : |∑ i ∈ Finset.range (N + 1), lamW α N (N + i) * 𝔯.phi π N x i - 1| ≤
        ∑ i ∈ Finset.range (N + 1),
          lamW α N (N + i) * (2 * (pw p (nuW α N (N + i))⁻¹ * π.diffSeq x (N + i))) := by
      rw [heq]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      rw [abs_mul, abs_of_nonneg (hlam i)]
      exact mul_le_mul_of_nonneg_left (𝔯.abs_phi_sub_one_le π N x hφ i) (hlam i)
    rw [hS', ← Complex.ofReal_one, ← Complex.ofReal_sub, norm_smul, Complex.norm_real,
      Real.norm_eq_abs, LinearIsometry.norm_map,
      sum_Icc_eq_sum_range (fun m => lamW α N m * pw p (nuW α N m)⁻¹ * π.diffSeq x m)]
    calc _ ≤ (∑ i ∈ Finset.range (N + 1),
          lamW α N (N + i) * (2 * (pw p (nuW α N (N + i))⁻¹ * π.diffSeq x (N + i)))) *
            ‖𝔯.b N‖ := mul_le_mul_of_nonneg_right habs (norm_nonneg _)
      _ = _ := by
        rw [Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ => by ring
  -- the target corrections, in disjoint difference coordinates
  have hw0 : ∀ i, N + 1 ≤ i → 𝔯.tw π N x i = 0 := fun i hi => by
    rw [tw, cf, ite_eq_right (by omega), zero_smul]
  have e4 : ‖D‖ ≤ 𝔯.tower.ny N (𝔯.b N) * secNorm p (fun m => lamW α N m * ω m) N (N + 1) := by
    have hb := 𝔯.tower.ny_nonneg N (𝔯.b N)
    rw [hD, 𝔯.tower.ι_blockSum_eq_of_le N _ hw0 hK, LinearIsometry.norm_map,
      𝔯.tower.norm_blockSum]
    calc _ ≤ ‖(WithLp.toLp p (fun i : Fin (N + 1) =>
          𝔯.tower.ny N (𝔯.b N) * (lamW α N (N + i) * ω (N + i))) :
          PiLp p (fun _ : Fin (N + 1) => ℝ))‖ := norm_toLp_le_of_abs_le fun i => ?_
      _ = _ := norm_toLp_mul hb _
    have hi : (i : ℕ) ≤ N := Nat.lt_succ_iff.1 i.isLt
    have hφ0 := cutoff_nonneg (𝔯.tower.ny N (𝔯.tower.down N i
      ((𝔯.tower.step (N + i)).fst (π.π (N + i + 1) x))))
    have hφ1 := cutoff_le_one (𝔯.tower.ny N (𝔯.tower.down N i
      ((𝔯.tower.step (N + i)).fst (π.π (N + i + 1) x))))
    have hφ1' : 𝔯.phi π N x i ≤ 1 := hφ1
    have hφ0' : 0 ≤ 𝔯.phi π N x i := hφ0
    have htw : 𝔯.tower.ny (N + i) (𝔯.tw π N x i) =
        lamW α N (N + i) * 𝔯.phi π N x i * 𝔯.tower.ny N (𝔯.b N) := by
      rw [tw, 𝔯.tower.ny_smul, 𝔯.tower.ny_Jpow, cf, ite_eq_left hi, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hlam i) hφ0')]
    rw [htw, abs_of_nonneg (mul_nonneg (hω _).le (mul_nonneg (mul_nonneg (hlam i) hφ0') hb)),
      abs_of_nonneg (mul_nonneg hb (mul_nonneg (hlam i) (hω _).le))]
    calc ω (N + i) * (lamW α N (N + i) * 𝔯.phi π N x i * 𝔯.tower.ny N (𝔯.b N))
        ≤ ω (N + i) * (lamW α N (N + i) * 1 * 𝔯.tower.ny N (𝔯.b N)) := by
          gcongr
          · exact (hω _).le
          · exact hlam i
      _ = 𝔯.tower.ny N (𝔯.b N) * (lamW α N (N + i) * ω (N + i)) := by ring
  rw [hsplit]
  have n1 := norm_sub_le (A + B + (S - 1) • 𝔈.ι N (𝔯.b N)) D
  have n2 := norm_add_le (A + B) ((S - 1) • 𝔈.ι N (𝔯.b N))
  have n3 := norm_add_le A B
  linarith

variable {R : ℕ → X →L[ℂ] X} (hR : ∀ m, 𝔈.ExtendsOp m (𝔯.tower.iterDiag 𝔯.V m (𝔯.t m)) (R m))
  {T : X →L[ℂ] X} (hT : Tendsto R atTop (𝓝 T))

set_option linter.unusedSectionVars false in
include hR hT in
/-- **The orbit estimate** ((ispseq-orbit), l. 619–622, 760–790, 1402–1409). -/
theorem tendsto_infDist_F (N : ℕ) (x : X) :
    Tendsto (fun K => Metric.infDist (𝔈.ι (N + K) (𝔯.F N K (π.π (N + K) x)))
      (cyclicSubspace T x : Set X)) atTop (𝓝 0) := by
  obtain ⟨Mb, hMb⟩ := 𝔯.mod N
  set C := max Mb 1 with hC_def
  have hC0 : 0 ≤ C := le_max_of_le_right zero_le_one
  have hb0 := 𝔯.bound_nonneg
  -- on the test ball: `dist ≤ γ ‖x‖ + max (Mb, 1) ‖x - ι π x‖`
  have hbound : ∀ K, ‖x‖ ≤ 𝔯.ρ (N + K) →
      Metric.infDist (𝔈.ι (N + K) (𝔯.F N K (π.π (N + K) x))) (cyclicSubspace T x : Set X) ≤
        𝔯.γ (N + K) * ‖x‖ + C * ‖x - 𝔈.ι (N + K) (π.π (N + K) x)‖ := by
    intro K hK
    obtain ⟨g, -, hgz, hgY, hgV, hglip⟩ :=
      hMb K (π.π (N + K) x) ((π.norm_le (N + K) x).trans hK)
    -- `g(R)` extends `iterDiag (g ∘ V) (g (t))` and is `g(t)` on the level
    have hgR : 𝔈.ExtendsOp (N + K)
        (𝔯.tower.iterDiag (fun k => aeval (𝔯.V k) g) (N + K) (aeval (𝔯.t (N + K)) g))
        (aeval (R (N + K)) g) :=
      ExtendsOp.congr 𝔈 (ExtendsOp.aeval 𝔈 (hR (N + K)) g)
        fun k hk => (𝔯.tower.aeval_iterDiag 𝔯.V (𝔯.t (N + K)) g k hk).symm
    have hgRz : aeval (R (N + K)) g (𝔈.ι (N + K) (π.π (N + K) x)) =
        𝔈.ι (N + K) (𝔯.F N K (π.π (N + K) x)) := by
      rw [hgR (N + K) le_rfl, 𝔯.tower.iterDiag_self, hgz]
    -- the tail estimate
    have htail : ‖aeval (R (N + K)) g (x - 𝔈.ι (N + K) (π.π (N + K) x))‖ ≤
        C * ‖x - 𝔈.ι (N + K) (π.π (N + K) x)‖ :=
      π.norm_sub_π_le hgR hC0
        (fun y => (hgY y).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
          (𝔯.tower.ny_nonneg _ _)))
        (fun k hk => (hgV k hk).trans (le_max_right _ _)) x
    -- `g(T)` is close to `g(R)`
    have hTR : ‖aeval T g - aeval (R (N + K)) g‖ ≤ 𝔯.γ (N + K) := by
      have hRn : ‖R (N + K)‖ ≤ 𝔯.bound + 1 := by linarith [𝔯.norm_R_le hR (N + K)]
      have hTn : ‖T‖ ≤ 𝔯.bound + 1 := by linarith [𝔯.norm_T_le hR hT]
      have hlip0 := lipConst_nonneg g (show 0 ≤ 𝔯.bound + 1 by linarith)
      refine (norm_aeval_sub_aeval_le g hTn hRn).trans (le_trans ?_ hglip)
      refine mul_le_mul_of_nonneg_left ((𝔯.norm_sub_R_le_mul hR hT (N + K)).trans ?_) hlip0
      have := 𝔯.r_pos (N + K)
      have h12 : (1 / 2 : ℝ) ^ (N + K + 1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      nlinarith
    refine (Metric.infDist_le_dist_of_mem (aeval_mem_cyclicSubspace T x g)).trans ?_
    rw [dist_eq_norm]
    have hsplit : 𝔈.ι (N + K) (𝔯.F N K (π.π (N + K) x)) - aeval T g x =
        -((aeval T g - aeval (R (N + K)) g) x) -
          aeval (R (N + K)) g (x - 𝔈.ι (N + K) (π.π (N + K) x)) := by
      rw [map_sub, hgRz, sub_apply]
      abel
    rw [hsplit]
    refine (norm_sub_le _ _).trans (add_le_add ?_ htail)
    rw [norm_neg]
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right hTR (norm_nonneg _))
  have hNK : Tendsto (fun K => N + K) atTop atTop :=
    tendsto_atTop_atTop.2 fun b => ⟨b, fun a ha => by omega⟩
  have hlim : Tendsto (fun K => 𝔯.γ (N + K) * ‖x‖ + C * ‖x - 𝔈.ι (N + K) (π.π (N + K) x)‖)
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun K => 𝔯.γ (N + K)) atTop (𝓝 0) := 𝔯.γ_tendsto.comp hNK
    have h2 : Tendsto (fun K => ‖x - 𝔈.ι (N + K) (π.π (N + K) x)‖) atTop (𝓝 0) := by
      have := tendsto_iff_norm_sub_tendsto_zero.1 ((π.tendsto x).comp hNK)
      simpa [norm_sub_rev] using this
    simpa using (h1.mul_const ‖x‖).add (h2.const_mul C)
  refine squeeze_zero' (Eventually.of_forall fun K => Metric.infDist_nonneg) ?_ hlim
  filter_upwards [(𝔯.ρ_tendsto.comp hNK).eventually_ge_atTop ‖x‖] with K hK
  exact hbound K hK

include hR hT in
/-- The telescoping estimate and the orbit estimate together: for a group `N` on which the
readings saturate, `dist (ι b N, W_x(T))` is bounded uniformly in the length of the group. -/
private theorem infDist_ι_b_le (N : ℕ) (x : X) (hρ : ∀ K, ‖x‖ ≤ 𝔯.ρ (N + K + 1))
    (hφ : 1 ≤ 𝔯.tower.ny N (π.π N x)) {S : ℝ}
    (hS : ∀ K, secNorm p (fun m => ω m * π.diffSeq x m) N K ≤ S) :
    Metric.infDist (𝔈.ι N (𝔯.b N)) (cyclicSubspace T x : Set X) ≤
      ∑' i, 𝔯.ε (N + i + 1) +
        (2 * pw p (kapW α N)⁻¹ * 𝔯.tower.ny N (𝔯.b N) + ∑' i, 𝔯.ε (N + i + 1)) * S +
        2 * ‖𝔯.b N‖ *
          ∑ m ∈ Finset.Icc N (2 * N), lamW α N m * pw p (nuW α N m)⁻¹ * π.diffSeq x m +
        𝔯.tower.ny N (𝔯.b N) * secNorm p (fun m => lamW α N m * ω m) N (N + 1) := by
  set U := ∑' i, 𝔯.ε (N + i + 1) +
    (2 * pw p (kapW α N)⁻¹ * 𝔯.tower.ny N (𝔯.b N) + ∑' i, 𝔯.ε (N + i + 1)) * S +
    2 * ‖𝔯.b N‖ *
      ∑ m ∈ Finset.Icc N (2 * N), lamW α N m * pw p (nuW α N m)⁻¹ * π.diffSeq x m +
    𝔯.tower.ny N (𝔯.b N) * secNorm p (fun m => lamW α N m * ω m) N (N + 1) with hU
  have hsumm : Summable fun i => 𝔯.ε (N + i + 1) :=
    ((summable_nat_add_iff (N + 1)).2 𝔯.ε_summable).congr fun i => by
      rw [show i + (N + 1) = N + i + 1 by omega]
  have htail : ∀ K, ∑ i ∈ Finset.range K, 𝔯.ε (N + i + 1) ≤ ∑' i, 𝔯.ε (N + i + 1) :=
    fun K => hsumm.sum_le_tsum _ fun i _ => 𝔯.ε_nonneg _
  have hS0 : 0 ≤ S := (norm_nonneg _).trans (hS 0)
  have hbd : ∀ K, N + 1 ≤ K → Metric.infDist (𝔈.ι N (𝔯.b N)) (cyclicSubspace T x : Set X) ≤
      Metric.infDist (𝔈.ι (N + K) (𝔯.F N K (π.π (N + K) x))) (cyclicSubspace T x : Set X) +
        U := by
    intro K hK
    refine Metric.infDist_le_infDist_add_dist.trans (add_le_add le_rfl ?_)
    rw [dist_comm, dist_eq_norm]
    refine (𝔯.norm_ι_F_sub_le π N x hρ hφ K hK).trans ?_
    have hL : 𝔯.lipC N K * secNorm p (fun m => ω m * π.diffSeq x m) N K ≤
        (2 * pw p (kapW α N)⁻¹ * 𝔯.tower.ny N (𝔯.b N) + ∑' i, 𝔯.ε (N + i + 1)) * S :=
      mul_le_mul (add_le_add le_rfl (htail K)) (hS K) (norm_nonneg _)
        ((𝔯.lipC_nonneg N 0).trans (add_le_add le_rfl (htail 0)))
    linarith [htail K]
  have hlim := (𝔯.tendsto_infDist_F π hR hT N x).add_const U
  rw [zero_add] at hlim
  exact ge_of_tendsto hlim (eventually_atTop.2 ⟨N + 1, hbd⟩)

include hR hT in
/-- **Transitivity** of the limit operator (l. 656–660, 955–962, 1084–1092, 1409–1411). -/
theorem isTransitive (hw : SeqWeights p α ω) : IsTransitive T := by
  rw [isTransitive_iff_forall_cyclicSubspace_eq_top]
  intro x₀ hx₀
  obtain ⟨π⟩ := 𝔯.tower.exists_truncation 𝔈
  -- rescale `x₀` once so that the readings of all late groups saturate (l. 514–519, 1010)
  obtain ⟨c, hc, hcev⟩ := π.exists_le_ny_π hw hx₀
  set x : X := ((c⁻¹ : ℝ) : ℂ) • x₀ with hx_def
  have hle : cyclicSubspace T x ≤ cyclicSubspace T x₀ :=
    cyclicSubspace_le (isClosed_cyclicSubspace T x₀)
      (fun y hy => apply_mem_cyclicSubspace T x₀ hy)
      ((cyclicSubspace T x₀).smul_mem _ (mem_cyclicSubspace_self T x₀))
  have hφev : ∀ᶠ m in atTop, 1 ≤ 𝔯.tower.ny m (π.π m x) := by
    filter_upwards [hcev] with m hm
    rw [hx_def, map_smul, 𝔯.tower.ny_smul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (inv_pos.2 hc), ← div_eq_inv_mul, one_le_div hc]
    exact hm
  -- the targets
  choose D hD hrec using 𝔯.recur
  -- every point `ι n s`, `s ∈ D n`, lies in `W_x(T)`
  have hsub : ∀ n, ∀ s ∈ D n, 𝔈.ι n s ∈ cyclicSubspace T x := by
    intro n s hs
    rw [← SetLike.mem_coe, (isClosed_cyclicSubspace T x).mem_iff_infDist_zero
      ⟨0, (cyclicSubspace T x).zero_mem⟩]
    refine le_antisymm (le_of_forall_pos_lt_add fun e he => ?_) Metric.infDist_nonneg
    obtain ⟨κ₀, hκ₀, hκ⟩ := hw.kap_lower
    set Cs := 2 * pw p κ₀⁻¹ * 𝔯.tower.ny n s + ∑' i, 𝔯.ε i with hCs
    have hCs0 : 0 ≤ Cs := add_nonneg
      (mul_nonneg (mul_nonneg zero_le_two (pw_nonneg p (inv_nonneg.2 hκ₀.le)))
        (𝔯.tower.ny_nonneg n s)) (tsum_nonneg 𝔯.ε_nonneg)
    set e₁ := e / (5 * (Cs + 1)) with he₁
    have he₁0 : 0 < e₁ := by positivity
    have hCe : Cs * e₁ ≤ e / 5 := by
      have : (Cs + 1) * e₁ = e / 5 := by
        rw [he₁]
        field_simp
      nlinarith
    -- the tails of `ω δ` in `ℓ^p` are small
    obtain ⟨N₀, hN₀⟩ := exists_secNorm_le (π.memℓp_diffSeq x) (π.tendsto_diffSeq x) he₁0
    -- the other terms are eventually small
    have htailEq : ∀ N, ∑' i, 𝔯.ε (N + i + 1) = ∑' i, 𝔯.ε (i + (N + 1)) := fun N =>
      tsum_congr fun i => by rw [show N + i + 1 = i + (N + 1) by omega]
    have hev1 : ∀ᶠ N in atTop, ∑' i, 𝔯.ε (N + i + 1) < e / 5 := by
      have h := (tendsto_sum_nat_add 𝔯.ε).comp (tendsto_add_atTop_nat 1)
      filter_upwards [h.eventually_lt_const (show (0 : ℝ) < e / 5 by positivity)] with N hN
      rw [htailEq]
      exact hN
    have hev2 : ∀ᶠ N in atTop, 2 * ‖s‖ *
        ∑ m ∈ Finset.Icc N (2 * N), lamW α N m * pw p (nuW α N m)⁻¹ * π.diffSeq x m < e / 5 := by
      have h := (hw.read (π.diffSeq x) (π.diffSeq_nonneg x) (π.memℓp_diffSeq x)
        (π.tendsto_diffSeq x)).const_mul (2 * ‖s‖)
      rw [mul_zero] at h
      exact h.eventually_lt_const (by positivity)
    have hev3 : ∀ᶠ N in atTop,
        𝔯.tower.ny n s * secNorm p (fun m => lamW α N m * ω m) N (N + 1) < e / 5 := by
      have h := hw.target.const_mul (𝔯.tower.ny n s)
      rw [mul_zero] at h
      exact h.eventually_lt_const (by positivity)
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.1 (((hev1.and hev2).and hev3).and hφev)
    obtain ⟨M, hM⟩ := eventually_atTop.1 (𝔯.ρ_tendsto.eventually_ge_atTop ‖x‖)
    -- a late group with target `s`
    obtain ⟨K', hK', hbK⟩ := hrec n s hs (max (max N₁ N₀) M)
    set N := n + K' with hN
    have hNge : max (max N₁ N₀) M ≤ N := hK'.trans (Nat.le_add_left K' n)
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, hφN⟩ := hN₁ N (by omega)
    have hι : 𝔈.ι N (𝔯.b N) = 𝔈.ι n s := by rw [hbK, 𝔈.ι_Jpow]
    have hnorm : ‖𝔯.b N‖ = ‖s‖ := by rw [hbK, LinearIsometry.norm_map]
    have hny : 𝔯.tower.ny N (𝔯.b N) = 𝔯.tower.ny n s := by rw [hbK, 𝔯.tower.ny_Jpow]
    have hpw : pw p (kapW α N)⁻¹ ≤ pw p κ₀⁻¹ :=
      Real.rpow_le_rpow (inv_nonneg.2 (kapW_pos 𝔯.tower.α_pos 𝔯.tower.α_lt_one N).le)
        (inv_anti₀ hκ₀ (hκ N)) (by positivity)
    have htot : ∑' i, 𝔯.ε (N + i + 1) ≤ ∑' i, 𝔯.ε i := by
      rw [htailEq, ← 𝔯.ε_summable.sum_add_tsum_nat_add (N + 1)]
      exact le_add_of_nonneg_left (Finset.sum_nonneg fun i _ => 𝔯.ε_nonneg i)
    have hbound := 𝔯.infDist_ι_b_le π hR hT N x (fun K => hM _ (by omega)) hφN
      (fun K => hN₀ N (by omega) K)
    rw [hι, hnorm, hny] at hbound
    have hny0 := 𝔯.tower.ny_nonneg n s
    have hL : (2 * pw p (kapW α N)⁻¹ * 𝔯.tower.ny n s + ∑' i, 𝔯.ε (N + i + 1)) * e₁ ≤
        Cs * e₁ := by
      refine mul_le_mul_of_nonneg_right ?_ he₁0.le
      rw [hCs]
      have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpw zero_le_two) hny0
      linarith
    linarith
  -- such points are dense, so `W_x(T) = X`
  have hdense : Dense (⋃ n, 𝔈.ι n '' D n) := by
    refine dense_closure.1 (𝔈.dense.mono (Set.iUnion_subset fun n => ?_))
    rintro _ ⟨s, rfl⟩
    have hs : s ∈ closure (D n) := by rw [(hD n).closure_eq]; trivial
    exact closure_mono (Set.subset_iUnion (fun n => 𝔈.ι n '' D n) n)
      (image_closure_subset_closure_image (𝔈.ι n).continuous ⟨s, hs, rfl⟩)
  have hcl : closure (⋃ n, 𝔈.ι n '' D n) ⊆ (cyclicSubspace T x : Set X) :=
    closure_minimal (Set.iUnion_subset fun n => Set.image_subset_iff.2 fun s hs => hsub n s hs)
      (isClosed_cyclicSubspace T x)
  rw [hdense.closure_eq] at hcl
  exact eq_top_iff.2 fun y _ => hle (hcl (Set.mem_univ y))

end SeqRecord

end TransitiveOperators
