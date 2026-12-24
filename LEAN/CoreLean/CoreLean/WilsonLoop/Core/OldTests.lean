module

public import CoreLean.WilsonLoop.Core.MeanTransportTests
public import CoreLean.WilsonLoop.Core.Minimiser
public import CoreLean.WilsonLoop.Core.StepBonds
public import CoreLean.WilsonLoop.Core.StepTests

@[expose] public section

/-!
# The old test functions on the new region — `lem:old-tests`

A step of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`, `sec:step-regions`) from the
scale `n` to the scale `n + 1` tests the new field `V_{n+1} = M(V_n)` on the cubes of `𝗌_{n+1}`
(`def:step-regions`(i)) and the deviation of `V_n` from the reference fields of these cubes
(`def:step-regions`(iii)).  `lem:old-tests` says what these tests, passed on the cubes of
`Ω_{n+1}^{∼2}`, give on the new region `Ω_{n+1}`: the old tests of the label pass there, the data
of the new sequence are regular, and the field `V^{(n)}` about which the step expands is close to
`V_n` and to the reference fields of the cubes.

## The statement of the Core

There are numbers `c₈ > 0` and `C₁₂`, which depend on `L` and `G` only, with the following
property.  Let `ϑ_n ≤ c₈ ε_n`, `½ ε_n ≤ ε_{n+1} ≤ 2 ε_n ≤ c₈`, `κ_s ≤ ¼`, `R_{n+1} ≥ 50` and
`C₁₂ e^{-¼ δ₂ M₂ R_{n+1}} ≤ ϑ_n / ε_n`.  Let the factors of the tests of `def:step-regions`(i) for
the cubes of `Ω^{∼2}_{n+1}` not vanish at `V_n`, and, except for the first assertion of (ii) and
for (iii), neither those of `def:step-regions`(iii).  For (ii) and (iii) let the data of the
label, with `V_n` on the bonds with an end in `Ω_n`, be regular with the constant
`ε' = 2 L² (1 + κ_s) ε̂` on a support `W ⊇ Ω^∼_{n+1}` of the new sequence, where
`ε_n ≤ ε̂ ≤ c₈` and `C₁₂ e^{-¼ δ₂ M₂ R_{n+1}} ε̂ ≤ ϑ_n`.  The minimisers of the cubes are in the
axial gauge of a transport rule `𝔱`, which in (ii) and (iii) is `m`.  Then

* (i) `f_□(V_n) ≤ ε_n` for the cubes `□` of `𝗌_n` in `Ω^∼_{n+1}`, and
  `‖V_{n,𝔱}(y, x) - 1‖ < ε_n` for `y ∈ T^{(n+1)} ∩ Ω^∼_{n+1}` and `x ∈ B^1(y)`;
* (ii) the data of the new sequence (the label's below `n`, `V_n` on `Ω_n \ Ω_{n+1}`, `V_{n+1}` on
  `𝖼(Ω_{n+1})`) are regular with the constant `ε'` on `W`; its minimal configuration `U_{n+1}` has
  `|U_{n+1}(∂p) - 1| ≤ 2 B₃ ε_{n+1} (a₀/a_{n+1})²` on `Ω_{n+1}`; and
  `‖V_n(b) V^{(n)}(b)⁻¹ - 1‖ ≤ C₁₂ ε_n` on `𝖻(Ω_{n+1})`;
* (iii) for a cube `□'` of `𝗌_{n+1}` with `□'^{∼4} ⊂ Ω_{n+1}`, in particular for the cubes in
  `Ω^{∼-1}_{n+1}`, and `b ∈ (□'^{∼2})^*`,
  `‖V^{(n)}(b) V^{(n)}_{□'}(b)⁻¹ - 1‖ ≤ C₁₂ e^{-¼ δ₂ M₂ R_{n+1}} ε̂`; for the cubes in
  `Ω^{∼-1}_{n+1}` it follows that `f'_{□'} ≤ 2 ϑ_n` whenever `f''_{□'}(A) < ϑ_n`.

## Main definitions

* `CoreLean.WilsonLoop.CubeTestParams.plaquetteTest`: `f_□(V_j)` of `eq:plaquette-test` at every
  scale, with the Core's convention at `j = 0`.
* `CoreLean.WilsonLoop.OldTestsConstants`: the numbers `c₈`, `C₁₂` and the rate `δ₂`;
  `OldTestsConstants.tailBound`: `C₁₂ e^{-¼ δ₂ M₂ R_j}`; `OldTestsConstants.withδ₂`: the numbers
  with a smaller rate.
* `CoreLean.WilsonLoop.HistoryTests.OldTestsNumbers`: the hypotheses of the lemma on the numbers
  (with `OldTestsParams`, the hypotheses "for the parameters" which `thm:step-identity` asks).
* `CoreLean.WilsonLoop.HistoryTests.newDataConstant`: `ε' = 2 L² (1 + κ_s) ε̂`;
  `HistoryTests.OldTestsParams`: the hypotheses of (ii) and (iii) on the support `W`, the number
  `ε̂` and the rule `m`; `HistoryTests.OldTestsRegular`: with them, the hypothesis of the lemma on
  the regularity of the data of the label; `HistoryTests.OldTestsNewRegular`: with them, the
  regularity of the data of the new sequence, which the proof of (iii) uses.
* `CoreLean.WilsonLoop.HistoryTests.stepMinimiser`, `HistoryTests.stepEvaluationField`:
  `U_{n+1}` and `V^{(n)} = M^n(U_{n+1})` for the data of the new sequence (`Data.afterStep`).
* `CoreLean.WilsonLoop.OldTestsConstants.Holds`: the conclusion of the lemma at the numbers, for
  the tests of one cube system.
* `CoreLean.WilsonLoop.MinimiserConstants.IsOldTestsConstants`: the numbers are those of the lemma
  for the numbers of `thm:minimiser` and the block size `M_c`: the conclusion holds for the tests
  of every cube system with these numbers.

## Main statements

* `CoreLean.WilsonLoop.MinimiserConstants.IsMinimalOrbit.exists_isOldTestsConstants`:
  `lem:old-tests` (sorried).
* `OldTestsConstants.Holds.plaquetteTest_le`, `Holds.transport_lt`: (i);
  `Holds.softChi_plaquetteTest_eq_one`: the factors of `χ_n` equal one on the cubes of
  `Ω^∼_{n+1}`.
* `OldTestsConstants.Holds.isRegularData`, `Holds.hasSmallPlaquettes`, `Holds.bondDeviation_le`:
  (ii); `Holds.oldTestsNewRegular`: its first assertion as the hypothesis of (iii).
* `OldTestsConstants.Holds.bondDeviation_cubeReferenceField_le`: (iii), first claim, under the
  regularity of the new data;
  `Holds.bondDeviation_reference_le_of_mem_innerCubes`: its case of the cubes in
  `Ω^{∼-1}_{n+1}`; `Holds.deviation_le_two_mul`: (iii), second claim, proved from the first.
* `OldTestsConstants.Holds.of_δ₂_le`, `MinimiserConstants.IsOldTestsConstants.of_δ₂_le`: the
  lemma holds with every smaller rate `δ₂`.

## Implementation notes

* **The numbers.**  `c₈` and `C₁₂` depend on `L` and `G` only.  In Lean the numbers of
  `thm:minimiser` (`MinimiserConstants`) are chosen for `G`, `r_G` and `L`, and so is the block
  size `M_c = L^{eMc}` of the minimal sequences of the cubes, which the Core defines as the least
  power of `L` with the conditions of `eq:layer-condition` (rates and numbers which are not
  formalised): `IsMinimalOrbit.exists_isOldTestsConstants` gives the numbers for every `eMc`
  beyond a bound.
  The numbers are then uniform in the scales (the cube system `C`, its `k`, the size of the torus
  and the parameters `M`, `M₂`, `R_j`) and in the numbers `κ_s`, `ε_j`, `ϑ_j` and the rule `𝔱` of
  the tests.  The rate `δ₂` of `thm:background-field` (`prop:linearising`), which enters the
  hypotheses and (iii), is not formalised; it is a third number of `OldTestsConstants`, so that
  the statements which use the lemma can name it; the lemma holds with every smaller rate
  (`Holds.of_δ₂_le`).
* **The standing conditions** of a system of parameters (`def:parameters`) which the lemma reads
  and which `CubeSystem` and `HistoryTests` do not carry are hypotheses of `OldTestsNumbers`:
  `M_c ≤ M₂`, `κ_s > 0`, `ε_n > 0` and `ϑ_n > 0`.  The numbers `ε_j`, `ϑ_j` are in `[0, ∞]`, as in
  `HistoryTests`; `2 ε_n ≤ c₈` makes them finite.  The condition
  `C₁₂ e^{-¼ δ₂ M₂ R_{n+1}} ≤ ϑ_n / ε_n` is written `C₁₂ e^{-¼ δ₂ M₂ R_{n+1}} ε_n ≤ ϑ_n`.
* **The fields.**  As everywhere in the Core files (`Data`), the field `V_n` is a gauge field on
  all of `T^{(n)}` and the data of the label are a family `V` of fields of the lattices `T^{(j)}`;
  the data of the label with `V_n` are `Function.update V n V_n` on the old sequence, and those of
  the new sequence are `Data.afterStep` on the sequence of the label formed by the step.  The tests
  of `def:step-regions`(i) and (iii) for the cubes of `Ω^{∼2}_{n+1}` are
  `HistoryTests.plaquetteTestProduct` and `HistoryTests.deviationTestProduct` on
  `Label.stepTestRegion`; that none of their factors vanishes is `HistoryTests.StepTestsPass`, as
  in `def:history`(ii)(c).
* **The regularity in (iii).**  The lemma takes the regularity of the data of the label with
  `V_n` (`OldTestsRegular`), which reads `V_n` on `𝖻(Ω_{n+1})` as well.  The Core says in the proof
  of `lem:step-term` that the proof of (iii) uses of it only the regularity of the data of the new
  sequence, which (ii) gives; (iii) is stated under that regularity (`OldTestsNewRegular`), which
  is more general, and `Holds.oldTestsNewRegular` recovers the lemma's form.  In the fibre of
  `(V^{out}_n, W)` of `thm:step-identity` the new data do not read `V_n` on `𝖻(Ω_{n+1})`, and
  their regularity is `W ∈ 𝒲`.
* **(iii), second claim.**  The field `V_n` of the step has the coordinates `A` about `V^{(n)}`
  (`thm:fluctuation-coordinates`), `V_n(b) = e^{i g_n A(b)} V^{(n)}(b)` on the bonds of
  `(□'^{∼2})^*`, and the Core uses only `‖V_n(b) V^{(n)}(b)⁻¹ - 1‖ ≤ g_n ‖A(b)‖`.  The statement
  here is for any magnitudes `a(b) ≥ ‖V_n(b) V^{(n)}(b)⁻¹ - 1‖` on `(□'^{∼2})^*`, the test
  `f''_{□'}` being `fluctuationTest` of the magnitudes (`def:step-regions`(v)).

## References

* Core, `lem:old-tests` and its proof, `def:step-regions`, `def:step-setting`,
  `def:cube-minimiser`(ii), `eq:plaquette-test`, `eq:deviation-test`, `eq:evaluation-field`,
  `def:regular-data`, `def:support`, `def:parameters`, `thm:step-identity`,
  `prop:boundary-change`.
-/

open Finset

open scoped ENNReal Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

namespace WilsonLoop

open Cubes CubeGrid

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-! ### The plaquette test at every scale -/

namespace CubeTestParams

variable {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem} (P : CubeTestParams C G)

/-- **The plaquette test `f_□(V_j)` at every scale** (Core, `def:cube-minimiser`(ii),
`eq:plaquette-test`): for `j ≥ 1` the test `CubeTestParams.test` of the minimiser of the cube, and
for `j = 0` the supremum of `|V₀(∂p) - 1|` over the plaquettes of `T^{(0)}` in `□^∼` (`plaqTest`),
the Core's convention at the scale `0`. -/
def plaquetteTest (j : ℕ) (hj : j ≤ C.k) (c : (C.s j hj).Idx) (V : GField G (C.cellNum j)) :
    ℝ≥0∞ :=
  if h : j = 0 then
    plaqTest (fun c ↦ cubeSupport C j hj c 1) (V.cast (by subst h; exact C.cellNum_zero)) c
  else P.test j hj c V

/-- At the scale `0` the plaquette test is the supremum of `|V₀(∂p) - 1|` over the plaquettes in
`□^∼`. -/
@[simp]
theorem plaquetteTest_zero {hj : 0 ≤ C.k} (c : (C.s 0 hj).Idx) (V : GField G (C.cellNum 0)) :
    P.plaquetteTest 0 hj c V =
      plaqTest (fun c ↦ cubeSupport C 0 hj c 1) (V.cast C.cellNum_zero) c :=
  dite_eq_left rfl

/-- At the scales `j ≥ 1` the plaquette test is the test of the minimiser of the cube. -/
@[simp]
theorem plaquetteTest_of_ne_zero {j : ℕ} (hj0 : j ≠ 0) (hj : j ≤ C.k) (c : (C.s j hj).Idx)
    (V : GField G (C.cellNum j)) : P.plaquetteTest j hj c V = P.test j hj c V :=
  dite_eq_right hj0

end CubeTestParams

/-! ### The numbers of the lemma -/

/-- **The numbers of `lem:old-tests`** (Core): `c₈ > 0` and `C₁₂ ≥ 0`, which depend on `L` and `G`
only, and the rate `δ₂ > 0` of the factor `e^{-¼ δ₂ M₂ R_{n+1}}` of the lemma, the rate of decay
of `thm:background-field` and `prop:linearising`.  That rate depends on `L` and `G` only and is
not formalised; it is carried here, with the numbers of the lemma, so that the statements which
use the lemma (`thm:step-identity`, `prop:boundary-change`) can name it.  The lemma holds with
every smaller rate (`OldTestsConstants.Holds.of_δ₂_le`); `prop:boundary-change` uses a rate
`δ₂' ≤ δ₂` (ledger #513).  The property of the numbers is `OldTestsConstants.Holds` and
`MinimiserConstants.IsOldTestsConstants`, and their existence is
`MinimiserConstants.IsMinimalOrbit.exists_isOldTestsConstants`. -/
structure OldTestsConstants where
  /-- The number `c₈` of the smallness conditions. -/
  c₈ : ℝ
  /-- The number `C₁₂` of the bounds. -/
  C₁₂ : ℝ
  /-- The rate `δ₂` of `thm:background-field`. -/
  δ₂ : ℝ
  c₈_pos : 0 < c₈
  C₁₂_nonneg : 0 ≤ C₁₂
  δ₂_pos : 0 < δ₂

namespace OldTestsConstants

variable (O : OldTestsConstants)

/-- **The factor `C₁₂ e^{-¼ δ₂ M₂ R_j}`** of `lem:old-tests` at the scale `j` of a cube system. -/
def tailBound (C : CubeSystem) (j : ℕ) : ℝ :=
  O.C₁₂ * Real.exp (-(O.δ₂ * C.M₂ * C.R j) / 4)

theorem tailBound_nonneg (C : CubeSystem) (j : ℕ) : 0 ≤ O.tailBound C j :=
  mul_nonneg O.C₁₂_nonneg (Real.exp_pos _).le

/-- The factor `C₁₂ e^{-¼ δ₂ M₂ R_j}` decreases as `M₂ R_j` grows. -/
theorem tailBound_le_tailBound {C C' : CubeSystem} {j j' : ℕ}
    (h : C.M₂ * C.R j ≤ C'.M₂ * C'.R j') : O.tailBound C' j' ≤ O.tailBound C j := by
  have h' : ((C.M₂ * C.R j : ℕ) : ℝ) ≤ (C'.M₂ * C'.R j' : ℕ) := Nat.cast_le.2 h
  push_cast at h'
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) O.C₁₂_nonneg
  rw [mul_assoc, mul_assoc]
  exact div_le_div_of_nonneg_right (neg_le_neg (mul_le_mul_of_nonneg_left h' O.δ₂_pos.le))
    zero_le_four

/-- **The numbers with a smaller rate**: `c₈` and `C₁₂` with the rate `δ` in place of `δ₂`. -/
def withδ₂ (δ : ℝ) (hδ : 0 < δ) : OldTestsConstants :=
  { O with δ₂ := δ, δ₂_pos := hδ }

variable {O}

/-- A smaller rate makes the factor `C₁₂ e^{-¼ δ₂ M₂ R_j}` larger. -/
theorem tailBound_le_withδ₂ {δ : ℝ} {hδ : 0 < δ} (hle : δ ≤ O.δ₂) (C : CubeSystem) (j : ℕ) :
    O.tailBound C j ≤ (O.withδ₂ δ hδ).tailBound C j := by
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) O.C₁₂_nonneg
  have hMR : (0 : ℝ) ≤ C.M₂ * C.R j := by positivity
  rw [mul_assoc, mul_assoc]
  exact div_le_div_of_nonneg_right (neg_le_neg (mul_le_mul_of_nonneg_right hle hMR))
    zero_le_four

end OldTestsConstants

/-! ### The hypotheses of the lemma -/

namespace HistoryTests

variable {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem} (H : HistoryTests C G)
  (O : OldTestsConstants)

/-- **The hypotheses of `lem:old-tests` on the numbers** of the step `n + 1` (with
`OldTestsParams`, the hypotheses "for the parameters" which `thm:step-identity` asks):
`ϑ_n ≤ c₈ ε_n`, `½ ε_n ≤ ε_{n+1} ≤ 2 ε_n ≤ c₈`, `κ_s ≤ ¼`, `R_{n+1} ≥ 50` and
`C₁₂ e^{-¼ δ₂ M₂ R_{n+1}} ε_n ≤ ϑ_n`, with the standing conditions of a system of parameters
(`def:parameters`) which the lemma reads: `M_c ≤ M₂` and the positivity of
`κ_s`, `ε_n` and `ϑ_n`. -/
structure OldTestsNumbers (n : ℕ) : Prop where
  /-- `M_c ≤ M₂` (`def:parameters`). -/
  eMc_le_eM₂ : H.cubeTest.eMc ≤ C.eM₂
  /-- `κ_s > 0` (`def:parameters`). -/
  κs_pos : 0 < H.κs
  κs_le : H.κs ≤ 1 / 4
  /-- `ε_n > 0` (`def:parameters`). -/
  ε_pos : 0 < H.ε n
  /-- `ϑ_n > 0` (`def:parameters`). -/
  ϑ_pos : 0 < H.ϑ n
  ϑ_le : H.ϑ n ≤ ENNReal.ofReal O.c₈ * H.ε n
  /-- `½ ε_n ≤ ε_{n+1}`. -/
  ε_le_two_mul_succ : H.ε n ≤ 2 * H.ε (n + 1)
  ε_succ_le : H.ε (n + 1) ≤ 2 * H.ε n
  two_mul_ε_le : 2 * H.ε n ≤ ENNReal.ofReal O.c₈
  fifty_le_R : 50 ≤ C.R (n + 1)
  /-- `C₁₂ e^{-¼ δ₂ M₂ R_{n+1}} ≤ ϑ_n / ε_n`. -/
  tailBound_mul_le : ENNReal.ofReal (O.tailBound C (n + 1)) * H.ε n ≤ H.ϑ n

variable {H O}

omit [CompactSpace G.carrier] in
/-- Under the hypotheses on the numbers, `ε_{n+1}` is finite. -/
theorem OldTestsNumbers.ε_succ_ne_top {n : ℕ} (h : H.OldTestsNumbers O n) :
    H.ε (n + 1) ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top (h.ε_succ_le.trans h.two_mul_ε_le)

omit [CompactSpace G.carrier] in
/-- Under the hypotheses on the numbers, `ε_n` is finite. -/
theorem OldTestsNumbers.ε_ne_top {n : ℕ} (h : H.OldTestsNumbers O n) : H.ε n ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top (le_mul_of_one_le_left' one_le_two |>.trans
    h.two_mul_ε_le)

omit [CompactSpace G.carrier] in
/-- **The separation `27 < 8 L R_{n+1}` of the step** follows from `R_{n+1} ≥ 50`: it is the
hypothesis under which a step forms a label (`Label.step`), whose sequence of domains has the
separation `27` (Core, `def:label`(ii), and the remark after `def:step-regions`, where `Ω_{n+1}` is
`8 M R_{n+1} a_{n+1}` from `Z_n`). -/
theorem OldTestsNumbers.lt_eight_mul_L_mul_R {n : ℕ} (h : H.OldTestsNumbers O n) :
    27 < 8 * C.L * C.R (n + 1) := by
  have := Nat.mul_le_mul (Nat.mul_le_mul_left 8 C.L_pos) h.fifty_le_R
  omega

omit [CompactSpace G.carrier] in
/-- The hypotheses on the numbers hold with a larger rate `δ₂` if they hold with a smaller one. -/
theorem OldTestsNumbers.of_withδ₂ {n : ℕ} {δ : ℝ} {hδ : 0 < δ} (hle : δ ≤ O.δ₂)
    (h : H.OldTestsNumbers (O.withδ₂ δ hδ) n) : H.OldTestsNumbers O n :=
  { h with
    tailBound_mul_le := (mul_le_mul_left (ENNReal.ofReal_le_ofReal
      (OldTestsConstants.tailBound_le_withδ₂ hle C (n + 1))) _).trans h.tailBound_mul_le }

variable (H)

/-- **The constant `ε' = 2 L² (1 + κ_s) ε̂`** of the regularity in `lem:old-tests`. -/
def newDataConstant (ε : ℝ) : ℝ :=
  2 * C.L ^ 2 * (1 + H.κs) * ε

variable (O)

/-- **The hypotheses of `lem:old-tests`(ii) and (iii) on the parameters** (Core), for the step of a
label `ℓ` of the order `n` with the choice `σ`: a support `W` of the new sequence (for the numbers
`M₁ = L^{eM₁}` and `R₂`) which contains `Ω^∼_{n+1}`, a number `ε̂` with `ε_n ≤ ε̂ ≤ c₈` and
`C₁₂ e^{-¼ δ₂ M₂ R_{n+1}} ε̂ ≤ ϑ_n`, and the mean rule `m` of the axial gauge
(`UsesMeanTransports`).  None of them reads the fields; `lem:step-term` and
`prop:boundary-change` list them among the hypotheses on the parameters.  The regularity is
added by `OldTestsRegular` (of the data of the label, the hypothesis of the lemma) or by
`OldTestsNewRegular` (of the data of the new sequence, which the proof of (iii) uses). -/
structure OldTestsParams {n : ℕ} (ℓ : Label C n) {hk : n < C.k} (σ : ℓ.StepChoice hk)
    (hLR : 27 < 8 * C.L * C.R (n + 1)) {eM₁ : ℕ} {heM₁ : eM₁ ≤ C.mT + C.k} {R₂ : ℕ}
    (W : (ℓ.step σ hLR).toDomainSeq.Support eM₁ heM₁ R₂) (ε : ℝ) : Prop where
  /-- `Ω^∼_{n+1} ⊆ W`. -/
  enlarge_subset : (C.r (n + 1) hk).unionSites (enlarge ↑σ.region) ⊆ W.sites
  /-- `ε_n ≤ ε̂`. -/
  ε_le : H.ε n ≤ ENNReal.ofReal ε
  /-- `ε̂ ≤ c₈`. -/
  le_c₈ : ε ≤ O.c₈
  /-- `C₁₂ e^{-¼ δ₂ M₂ R_{n+1}} ε̂ ≤ ϑ_n`. -/
  tailBound_mul_le : ENNReal.ofReal (O.tailBound C (n + 1) * ε) ≤ H.ϑ n
  /-- The minimisers are in the axial gauge of the mean transports. -/
  usesMeanTransports : H.UsesMeanTransports

/-- **The hypothesis of `lem:old-tests`(ii) and (iii) on the data of the label** of the order `n`,
for the step with the choice `σ` (Core): the hypotheses on the numbers and the support
(`OldTestsParams`), and the data `V` of the label with `V_n` on the layer `n` regular with the
constant `ε' = 2 L² (1 + κ_s) ε̂` (`newDataConstant`) on `W`.  The data are read on the old
sequence, where the regularity reads `V_n` on the bonds with an end in `Ω_n` and the data of the
label on the layers below `n`. -/
structure OldTestsRegular {n : ℕ} (ℓ : Label C n) {hk : n < C.k} (σ : ℓ.StepChoice hk)
    (hLR : 27 < 8 * C.L * C.R (n + 1)) (Vn : GField G (C.cellNum n)) (V : Data G C.toScales)
    {eM₁ : ℕ} {heM₁ : eM₁ ≤ C.mT + C.k} {R₂ : ℕ}
    (W : (ℓ.step σ hLR).toDomainSeq.Support eM₁ heM₁ R₂) (ε : ℝ) : Prop
    extends H.OldTestsParams O ℓ σ hLR W ε where
  /-- The data of the label with `V_n` are regular with the constant `ε'` on `W`. -/
  isRegularData : IsRegularData H.cubeTest.hr ℓ.toDomainSeq W.sites (Function.update V n Vn)
    (H.newDataConstant ε)

/-- **The regularity of the new data, the hypothesis of `lem:old-tests`(iii) which its proof uses**
(Core, the proofs of `lem:old-tests`(iii) and of `lem:step-term`): the hypotheses on the numbers
and the support (`OldTestsParams`), and the data of the new sequence, `V_n` on the layer `n` and
`M(V_n)` on the layer `n + 1` (`Data.afterStep`), regular with the constant `ε'` on `W`.  Under the
hypothesis `OldTestsRegular` this is the first assertion of (ii)
(`OldTestsConstants.Holds.oldTestsNewRegular`); the Core says that the proof of (iii) uses of the
regularity of the old data only this ("the step on the data of that proof"), which in the fibre of
`(V^{out}_n, W)` of `thm:step-identity` is `W ∈ 𝒲`. -/
structure OldTestsNewRegular {n : ℕ} (ℓ : Label C n) {hk : n < C.k} (σ : ℓ.StepChoice hk)
    (hLR : 27 < 8 * C.L * C.R (n + 1)) (Vn : GField G (C.cellNum n)) (V : Data G C.toScales)
    {eM₁ : ℕ} {heM₁ : eM₁ ≤ C.mT + C.k} {R₂ : ℕ}
    (W : (ℓ.step σ hLR).toDomainSeq.Support eM₁ heM₁ R₂) (ε : ℝ) : Prop
    extends H.OldTestsParams O ℓ σ hLR W ε where
  /-- The data of the new sequence are regular with the constant `ε'` on `W`. -/
  isRegularData : IsRegularData H.cubeTest.hr (ℓ.step σ hLR).toDomainSeq W.sites
    (Data.afterStep H.cubeTest.hr n hk V Vn) (H.newDataConstant ε)

variable {H O}

section OldTestsParams

variable {n : ℕ} {ℓ : Label C n} {hk : n < C.k} {σ : ℓ.StepChoice hk}
  {hLR : 27 < 8 * C.L * C.R (n + 1)} {Vn : GField G (C.cellNum n)} {V : Data G C.toScales}
  {eM₁ : ℕ} {heM₁ : eM₁ ≤ C.mT + C.k} {R₂ : ℕ}
  {W : (ℓ.step σ hLR).toDomainSeq.Support eM₁ heM₁ R₂} {ε : ℝ}

omit [CompactSpace G.carrier] in
/-- The number `ε̂` of the hypothesis is positive. -/
theorem OldTestsParams.pos {O' : OldTestsConstants} (hnum : H.OldTestsNumbers O' n)
    (h : H.OldTestsParams O ℓ σ hLR W ε) : 0 < ε :=
  ENNReal.ofReal_pos.1 (hnum.ε_pos.trans_le h.ε_le)

omit [CompactSpace G.carrier] in
/-- The hypotheses hold with a larger rate `δ₂` if they hold with a smaller one. -/
theorem OldTestsParams.of_withδ₂ {δ : ℝ} {hδ : 0 < δ} (hle : δ ≤ O.δ₂)
    (hnum : H.OldTestsNumbers (O.withδ₂ δ hδ) n)
    (h : H.OldTestsParams (O.withδ₂ δ hδ) ℓ σ hLR W ε) : H.OldTestsParams O ℓ σ hLR W ε :=
  { h with
    le_c₈ := h.le_c₈
    tailBound_mul_le := (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (OldTestsConstants.tailBound_le_withδ₂ hle C (n + 1)) (h.pos hnum).le)).trans
      h.tailBound_mul_le }

omit [CompactSpace G.carrier] in
/-- **The hypotheses read a choice through its region and a support through its sites**: they
move between two choices of the step with the same region (such as `σ` and `σ.setR R`), whose
sequences are equal but not definitionally (`Label.toDomainSeq_step_eq_of_region_eq`), and two
supports of them with the same sites (such as the transports `DomainSeq.Support.congr` of one
support). -/
theorem OldTestsParams.of_region_eq {σ' : ℓ.StepChoice hk} (hσ : σ.region = σ'.region)
    {W' : (ℓ.step σ' hLR).toDomainSeq.Support eM₁ heM₁ R₂} (hW : W.sites = W'.sites)
    (h : H.OldTestsParams O ℓ σ hLR W ε) : H.OldTestsParams O ℓ σ' hLR W' ε where
  enlarge_subset := by
    rw [← hW, ← hσ]
    exact h.enlarge_subset
  ε_le := h.ε_le
  le_c₈ := h.le_c₈
  tailBound_mul_le := h.tailBound_mul_le
  usesMeanTransports := h.usesMeanTransports

/-- The hypothesis on the data holds with a larger rate `δ₂` if it holds with a smaller one. -/
theorem OldTestsRegular.of_withδ₂ {δ : ℝ} {hδ : 0 < δ} (hle : δ ≤ O.δ₂)
    (hnum : H.OldTestsNumbers (O.withδ₂ δ hδ) n)
    (h : H.OldTestsRegular (O.withδ₂ δ hδ) ℓ σ hLR Vn V W ε) :
    H.OldTestsRegular O ℓ σ hLR Vn V W ε :=
  ⟨h.toOldTestsParams.of_withδ₂ hle hnum, h.isRegularData⟩

/-- The hypothesis on the data moves between two choices with the same region and two supports with
the same sites (`OldTestsParams.of_region_eq`). -/
theorem OldTestsRegular.of_region_eq {σ' : ℓ.StepChoice hk} (hσ : σ.region = σ'.region)
    {W' : (ℓ.step σ' hLR).toDomainSeq.Support eM₁ heM₁ R₂} (hW : W.sites = W'.sites)
    (h : H.OldTestsRegular O ℓ σ hLR Vn V W ε) : H.OldTestsRegular O ℓ σ' hLR Vn V W' ε :=
  ⟨h.toOldTestsParams.of_region_eq hσ hW, hW ▸ h.isRegularData⟩

/-- The regularity of the new data holds with a larger rate `δ₂` if it holds with a smaller
one. -/
theorem OldTestsNewRegular.of_withδ₂ {δ : ℝ} {hδ : 0 < δ} (hle : δ ≤ O.δ₂)
    (hnum : H.OldTestsNumbers (O.withδ₂ δ hδ) n)
    (h : H.OldTestsNewRegular (O.withδ₂ δ hδ) ℓ σ hLR Vn V W ε) :
    H.OldTestsNewRegular O ℓ σ hLR Vn V W ε :=
  ⟨h.toOldTestsParams.of_withδ₂ hle hnum, h.isRegularData⟩

/-- The regularity of the new data moves between two choices with the same region, whose sequences
are equal (`Label.toDomainSeq_step_eq_of_region_eq`), and two supports with the same sites. -/
theorem OldTestsNewRegular.of_region_eq {σ' : ℓ.StepChoice hk} (hσ : σ.region = σ'.region)
    {W' : (ℓ.step σ' hLR).toDomainSeq.Support eM₁ heM₁ R₂} (hW : W.sites = W'.sites)
    (h : H.OldTestsNewRegular O ℓ σ hLR Vn V W ε) : H.OldTestsNewRegular O ℓ σ' hLR Vn V W' ε where
  toOldTestsParams := h.toOldTestsParams.of_region_eq hσ hW
  isRegularData := by
    rw [← hW, ← Label.toDomainSeq_step_eq_of_region_eq hσ]
    exact h.isRegularData

end OldTestsParams

variable (H)

/-! ### The objects of the conclusion -/

/-- **The minimal configuration `U_{n+1}` of the new sequence of a step** (Core,
`lem:old-tests`(ii), `def:step-setting`(iii)): the axial minimiser on the support `W` for the data
of the new sequence (`Data.afterStep`), at the numbers of the tests, continued off `W` by the datum
`V₀` (`stepBackgroundField`). -/
def stepMinimiser {n : ℕ} (ℓ : Label C n) {hk : n < C.k} (σ : ℓ.StepChoice hk)
    (hLR : 27 < 8 * C.L * C.R (n + 1)) (W : Finset (Site C.size)) (V : Data G C.toScales)
    (Vn : GField G (C.cellNum n)) : GField G C.size :=
  stepBackgroundField H.cubeTest.hr (ℓ.step σ hLR).toDomainSeq W H.cubeTest.hG H.𝔱
    H.cubeTest.a₀v H.cubeTest.a₁v (Data.afterStep H.cubeTest.hr n hk V Vn)

/-- **The field `V^{(n)} = M^n(U_{n+1})` of the new sequence of a step** (Core,
`eq:evaluation-field`, at the data of `lem:old-tests`(ii)): the average of the order `n` of
`stepMinimiser`. -/
def stepEvaluationField {n : ℕ} (ℓ : Label C n) {hk : n < C.k} (σ : ℓ.StepChoice hk)
    (hLR : 27 < 8 * C.L * C.R (n + 1)) (W : Finset (Site C.size)) (V : Data G C.toScales)
    (Vn : GField G (C.cellNum n)) : GField G (C.cellNum n) :=
  evaluationField H.cubeTest.hr (ℓ.step σ hLR).toDomainSeq W H.cubeTest.hG H.𝔱 H.cubeTest.a₀v
    H.cubeTest.a₁v n hk (Data.afterStep H.cubeTest.hr n hk V Vn)

/-- `V^{(n)}` is the average of the order `n` of `U_{n+1}`. -/
theorem stepEvaluationField_eq {n : ℕ} (ℓ : Label C n) {hk : n < C.k} (σ : ℓ.StepChoice hk)
    (hLR : 27 < 8 * C.L * C.R (n + 1)) (W : Finset (Site C.size)) (V : Data G C.toScales)
    (Vn : GField G (C.cellNum n)) :
    H.stepEvaluationField ℓ σ hLR W V Vn =
      fieldAverage C.toScales H.cubeTest.hr n hk.le (H.stepMinimiser ℓ σ hLR W V Vn) :=
  evaluationField_eq_fieldAverage ..

end HistoryTests

/-! ### The statement -/

namespace OldTestsConstants

variable {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem}

/-- **The conclusion of `lem:old-tests` at the numbers `O`** (Core), for the tests `H` of a cube
system, the numbers `M₁ = L^{eM₁}` and `R₂` of the supports and the number `B₃` of
`thm:minimiser`.  For every step `n + 1` of a label `ℓ` of the order `n`, with the choice `σ`, and
every gauge field `V_n` of `T^{(n)}` under the hypotheses on the numbers (`OldTestsNumbers`), at
which the factors of the tests of `def:step-regions`(i) for the cubes of `Ω^{∼2}_{n+1}` do not
vanish:

* (i) if also the factors of the tests of `def:step-regions`(iii) do not vanish
  (`HistoryTests.StepTestsPass`), then `f_□(V_n) ≤ ε_n` for the cubes `□` of `𝗌_n` in
  `Ω^∼_{n+1}` (`plaquetteTest_le`) and `‖V_{n,𝔱}(y, x) - 1‖ < ε_n` for the points `x` of `T^{(n)}`
  whose block of order one has its centre `y` in `Ω^∼_{n+1}` (`transport_lt`);
* (ii) under the hypothesis `OldTestsRegular` on the data of the label, the data of the new
  sequence are regular with the constant `ε'` on `W` (`isRegularData`); if also the tests of the
  step pass, the minimal configuration `U_{n+1}` of the new data has
  `|U_{n+1}(∂p) - 1| ≤ 2 B₃ ε_{n+1} (a₀/a_{n+1})²` on `Ω_{n+1}` (`hasSmallPlaquettes`), and
  `‖V_n(b) V^{(n)}(b)⁻¹ - 1‖ ≤ C₁₂ ε_n` on `𝖻(Ω_{n+1})` (`bondDeviation_le`);
* (iii) under the regularity of the new data (`OldTestsNewRegular`, which (ii) gives under
  `OldTestsRegular`), for a cube `□'` of `𝗌_{n+1}` with
  `□'^{∼4} ⊂ Ω_{n+1}` and `b ∈ (□'^{∼2})^*`,
  `‖V^{(n)}(b) V^{(n)}_{□'}(b)⁻¹ - 1‖ ≤ C₁₂ e^{-¼ δ₂ M₂ R_{n+1}} ε̂`
  (`bondDeviation_cubeReferenceField_le`).

The second claim of (iii) follows (`Holds.deviation_le_two_mul`). -/
structure Holds (O : OldTestsConstants) (H : HistoryTests C G) (eM₁ R₂ : ℕ) (B₃ : ℝ) :
    Prop where
  /-- (i): `f_□(V_n) ≤ ε_n` for the cubes `□` of `𝗌_n` in `Ω^∼_{n+1}`. -/
  plaquetteTest_le : ∀ (n : ℕ) (hk : n < C.k) (ℓ : Label C n) (σ : ℓ.StepChoice hk)
    (Vn : GField G (C.cellNum n)), H.OldTestsNumbers O n → H.StepTestsPass ℓ σ Vn →
    ∀ c ∈ (C.s n hk.le).inner ((C.r (n + 1) hk).unionSites (enlarge ↑σ.region)),
      H.cubeTest.plaquetteTest n hk.le c Vn ≤ H.ε n
  /-- (i): `‖V_{n,𝔱}(y, x) - 1‖ < ε_n` for `y ∈ T^{(n+1)} ∩ Ω^∼_{n+1}` and `x ∈ B^1(y)`. -/
  transport_lt : ∀ (n : ℕ) (hk : n < C.k) (ℓ : Label C n) (σ : ℓ.StepChoice hk)
    (Vn : GField G (C.cellNum n)), H.OldTestsNumbers O n → H.StepTestsPass ℓ σ Vn →
    ∀ z : Site (C.cellNum n),
      (C.cells (n + 1) hk).centre (parent (C.cells n hk.le) (C.cells (n + 1) hk) z) ∈
        (C.r (n + 1) hk).unionSites (enlarge ↑σ.region) →
      (‖((H.𝔱.transport n hk Vn z : GLN) : Mat) - 1‖₊ : ℝ≥0∞) < H.ε n
  /-- (ii), first assertion: the data of the new sequence are regular with the constant `ε'` on
  `W`.  The tests of `def:step-regions`(iii) are not needed. -/
  isRegularData : ∀ (n : ℕ) (hk : n < C.k) (ℓ : Label C n) (σ : ℓ.StepChoice hk)
    (hLR : 27 < 8 * C.L * C.R (n + 1)) (Vn : GField G (C.cellNum n)) (V : Data G C.toScales)
    (heM₁ : eM₁ ≤ C.mT + C.k) (W : (ℓ.step σ hLR).toDomainSeq.Support eM₁ heM₁ R₂) (ε : ℝ),
    H.OldTestsNumbers O n → H.plaquetteTestProduct n hk (ℓ.stepTestRegion σ.region) Vn ≠ 0 →
    H.OldTestsRegular O ℓ σ hLR Vn V W ε →
    IsRegularData H.cubeTest.hr (ℓ.step σ hLR).toDomainSeq W.sites
      (Data.afterStep H.cubeTest.hr n hk V Vn) (H.newDataConstant ε)
  /-- (ii), second assertion: `|U_{n+1}(∂p) - 1| ≤ 2 B₃ ε_{n+1} (a₀/a_{n+1})²` on `Ω_{n+1}`. -/
  hasSmallPlaquettes : ∀ (n : ℕ) (hk : n < C.k) (ℓ : Label C n) (σ : ℓ.StepChoice hk)
    (hLR : 27 < 8 * C.L * C.R (n + 1)) (Vn : GField G (C.cellNum n)) (V : Data G C.toScales)
    (heM₁ : eM₁ ≤ C.mT + C.k) (W : (ℓ.step σ hLR).toDomainSeq.Support eM₁ heM₁ R₂) (ε : ℝ),
    H.OldTestsNumbers O n → H.StepTestsPass ℓ σ Vn → H.OldTestsRegular O ℓ σ hLR Vn V W ε →
    (ℓ.step σ hLR).toDomainSeq.HasSmallPlaquettes (n + 1)
      (H.stepMinimiser ℓ σ hLR W.sites V Vn) (2 * B₃ * (H.ε (n + 1)).toReal)
  /-- (ii), third assertion: `‖V_n(b) V^{(n)}(b)⁻¹ - 1‖ ≤ C₁₂ ε_n` for `b ∈ 𝖻(Ω_{n+1})`. -/
  bondDeviation_le : ∀ (n : ℕ) (hk : n < C.k) (ℓ : Label C n) (σ : ℓ.StepChoice hk)
    (hLR : 27 < 8 * C.L * C.R (n + 1)) (Vn : GField G (C.cellNum n)) (V : Data G C.toScales)
    (heM₁ : eM₁ ≤ C.mT + C.k) (W : (ℓ.step σ hLR).toDomainSeq.Support eM₁ heM₁ R₂) (ε : ℝ),
    H.OldTestsNumbers O n → H.StepTestsPass ℓ σ Vn → H.OldTestsRegular O ℓ σ hLR Vn V W ε →
    ∀ b ∈ C.stepBonds hk σ.region,
      bondDeviation Vn (H.stepEvaluationField ℓ σ hLR W.sites V Vn) b ≤
        ENNReal.ofReal O.C₁₂ * H.ε n
  /-- (iii), first claim: `‖V^{(n)}(b) V^{(n)}_{□'}(b)⁻¹ - 1‖ ≤ C₁₂ e^{-¼ δ₂ M₂ R_{n+1}} ε̂` for
  the cubes `□'` of `𝗌_{n+1}` with `□'^{∼4} ⊂ Ω_{n+1}` and `b ∈ (□'^{∼2})^*`.  The tests of
  `def:step-regions`(iii) are not needed, and of the regularity only that of the new data
  (`OldTestsNewRegular`), as the Core says in the proofs of (iii) and of `lem:step-term`.  The
  tests (i) are needed: the proof takes the cube minimiser `U'` of `eq:old-tests-regular`. -/
  bondDeviation_cubeReferenceField_le : ∀ (n : ℕ) (hk : n < C.k) (ℓ : Label C n)
    (σ : ℓ.StepChoice hk) (hLR : 27 < 8 * C.L * C.R (n + 1)) (Vn : GField G (C.cellNum n))
    (V : Data G C.toScales) (heM₁ : eM₁ ≤ C.mT + C.k)
    (W : (ℓ.step σ hLR).toDomainSeq.Support eM₁ heM₁ R₂) (ε : ℝ),
    H.OldTestsNumbers O n → H.plaquetteTestProduct n hk (ℓ.stepTestRegion σ.region) Vn ≠ 0 →
    H.OldTestsNewRegular O ℓ σ hLR Vn V W ε →
    ∀ c : (C.s (n + 1) hk).Idx,
      cubeSupport C (n + 1) hk c 4 ⊆ (C.r (n + 1) hk).unionSites σ.region →
      ∀ b ∈ deviationBonds n hk c,
        bondDeviation (H.stepEvaluationField ℓ σ hLR W.sites V Vn)
            (H.cubeTest.cubeReferenceField H.𝔱 n hk c
              (stepAverage C.toScales H.cubeTest.hr n hk Vn)) b ≤
          ENNReal.ofReal (O.tailBound C (n + 1) * ε)

end OldTestsConstants

namespace MinimiserConstants

variable {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N] {r : ℝ} {L : ℕ}

/-- **The numbers of `lem:old-tests` for the numbers `K` of `thm:minimiser` and the block size
`M_c = L^{eMc}`** (Core): the conclusion of the lemma (`OldTestsConstants.Holds`) holds at `O` for
the tests of every cube system with the scale factor `L` whose plaquette tests are those of `K`
and `M_c` (`H.cubeTest = K.cubeTestParams hr hG C eMc heMc`: the radius `r_G`, the block size
`M_c` and the numbers `M₁`, `a^v_0`, `a^v_1`, `MinimiserConstants.eq_cubeTestParams_iff`), with
the numbers `M₁`, `R₂` of the supports and `B₃` of `K`.  The numbers are uniform in the cube system
(its `k`, the size of the torus, `M`, `M₂` and `R_j`) and in the numbers `κ_s`, `ε_j`, `ϑ_j` and
the rule `𝔱` of the tests. -/
def IsOldTestsConstants (K : MinimiserConstants G r L) (hr : G.IsLogRadius r) (hG : G.LieInput)
    (eMc : ℕ) (O : OldTestsConstants) : Prop :=
  ∀ (C : CubeSystem) (H : HistoryTests C G), C.L = L → ∀ heMc : eMc ≤ C.mT,
    H.cubeTest = K.cubeTestParams hr hG C eMc heMc → O.Holds H K.eM₁ K.R₂ K.B₃

/-- **`lem:old-tests`** (Core): for a compact connected group `G` and numbers `K` of
`thm:minimiser` at which its conclusion holds (`MinimiserConstants.IsMinimalOrbit`), there are, for
every block size `M_c = L^{eMc}` of the minimal sequences of the cubes beyond a bound, numbers
`c₈ > 0`, `C₁₂ ≥ 0` and the rate `δ₂ > 0` which are those of the lemma
(`MinimiserConstants.IsOldTestsConstants`).  The numbers depend on `G`, `r_G`, `L`, `K` and `M_c`
only.

The numbers `a^v_0`, `a^v_1` of the tests are those of `K`: the "smaller `a^v_1` if necessary" of
`thm:background-field` is absorbed by the choice of `c₈`.  If the proof needs a smaller `a^v_1` in
the tests, the statement must change.

The Core's proof: (i) compares, on `□^{∼2}`, the minimiser of a cube `□` of `𝗌_n` with that of the
cube of `𝗌_{n+1}` containing it (`prop:comparison`, `lem:two-minimisers`), after bounding the
deviation of `V_n` on the central bonds (`lem:central-bond`, `prop:relative-average-order`(vi))
and the plaquettes of `V_n` (`prop:regular-averages`(ii)); the transports are bounded by
`lem:moved-transports`(ii), (iii).  (ii) compares `U_{n+1}` with the minimisers of the cubes of
`Ω_{n+1}` in the same way (`prop:comparison`, `cor:axial-straight`, `cor:moved-plaquette`,
`lem:gauged-bound`), and (iii) is `lem:localised-background`(iii) with `Y = □'^{∼4}`. -/
theorem IsMinimalOrbit.exists_isOldTestsConstants
    [ConnectedSpace G.carrier] {hr : G.IsLogRadius r} {hG : G.LieInput}
    {K : MinimiserConstants G r L} (hK : K.IsMinimalOrbit hr hG) :
    ∃ eMc₀ : ℕ, ∀ eMc : ℕ, eMc₀ ≤ eMc →
      ∃ O : OldTestsConstants, K.IsOldTestsConstants hr hG eMc O := by
  sorry

end MinimiserConstants

/-! ### Consequences -/

namespace OldTestsConstants.Holds

variable {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem} {H : HistoryTests C G}
  {O : OldTestsConstants} {eM₁ R₂ : ℕ} {B₃ : ℝ}

/-- **`lem:old-tests` with a smaller rate**: if the conclusion holds at the numbers `O`, it holds
with the same `c₈` and `C₁₂` and every smaller rate `δ ≤ δ₂`, at which the hypotheses are
stronger and the bound of (iii) is weaker. -/
theorem of_δ₂_le (h : O.Holds H eM₁ R₂ B₃) {δ : ℝ} (hδ : 0 < δ) (hle : δ ≤ O.δ₂) :
    (O.withδ₂ δ hδ).Holds H eM₁ R₂ B₃ where
  plaquetteTest_le n hk ℓ σ Vn hnum := h.plaquetteTest_le n hk ℓ σ Vn (hnum.of_withδ₂ hle)
  transport_lt n hk ℓ σ Vn hnum := h.transport_lt n hk ℓ σ Vn (hnum.of_withδ₂ hle)
  isRegularData n hk ℓ σ hLR Vn V heM₁ W ε hnum hP hreg :=
    h.isRegularData n hk ℓ σ hLR Vn V heM₁ W ε (hnum.of_withδ₂ hle) hP
      (hreg.of_withδ₂ hle hnum)
  hasSmallPlaquettes n hk ℓ σ hLR Vn V heM₁ W ε hnum hT hreg :=
    h.hasSmallPlaquettes n hk ℓ σ hLR Vn V heM₁ W ε (hnum.of_withδ₂ hle) hT
      (hreg.of_withδ₂ hle hnum)
  bondDeviation_le n hk ℓ σ hLR Vn V heM₁ W ε hnum hT hreg :=
    h.bondDeviation_le n hk ℓ σ hLR Vn V heM₁ W ε (hnum.of_withδ₂ hle) hT
      (hreg.of_withδ₂ hle hnum)
  bondDeviation_cubeReferenceField_le n hk ℓ σ hLR Vn V heM₁ W ε hnum hP hreg c hc b hb :=
    (h.bondDeviation_cubeReferenceField_le n hk ℓ σ hLR Vn V heM₁ W ε (hnum.of_withδ₂ hle) hP
      (hreg.of_withδ₂ hle hnum) c hc b hb).trans (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right (tailBound_le_withδ₂ hle C (n + 1)) (hreg.pos hnum).le))

/-- **`lem:old-tests`(ii), first assertion, as the hypothesis of (iii)**: under the hypothesis
`OldTestsRegular` on the data of the label and the tests of `def:step-regions`(i), the data of the
new sequence are regular (`OldTestsNewRegular`). -/
theorem oldTestsNewRegular (h : O.Holds H eM₁ R₂ B₃) {n : ℕ} {hk : n < C.k} {ℓ : Label C n}
    {σ : ℓ.StepChoice hk} {hLR : 27 < 8 * C.L * C.R (n + 1)} {Vn : GField G (C.cellNum n)}
    {V : Data G C.toScales} {heM₁ : eM₁ ≤ C.mT + C.k}
    {W : (ℓ.step σ hLR).toDomainSeq.Support eM₁ heM₁ R₂} {ε : ℝ}
    (hnum : H.OldTestsNumbers O n)
    (hP : H.plaquetteTestProduct n hk (ℓ.stepTestRegion σ.region) Vn ≠ 0)
    (hreg : H.OldTestsRegular O ℓ σ hLR Vn V W ε) : H.OldTestsNewRegular O ℓ σ hLR Vn V W ε :=
  ⟨hreg.toOldTestsParams, h.isRegularData n hk ℓ σ hLR Vn V heM₁ W ε hnum hP hreg⟩

/-- **`lem:old-tests`(i), the factors of `χ_n`**: at the scales `n ≥ 1` the factors
`χ̄(f_□(V_n)/ε_n)` of the test function `χ_n` of the label equal one on the cubes of `𝗌_n` in
`Ω^∼_{n+1}`. -/
theorem softChi_plaquetteTest_eq_one (h : O.Holds H eM₁ R₂ B₃) {n : ℕ} (hn : n ≠ 0)
    {hk : n < C.k} {ℓ : Label C n} {σ : ℓ.StepChoice hk} {Vn : GField G (C.cellNum n)}
    (hnum : H.OldTestsNumbers O n) (hT : H.StepTestsPass ℓ σ Vn) {c : (C.s n hk.le).Idx}
    (hc : c ∈ (C.s n hk.le).inner ((C.r (n + 1) hk).unionSites (enlarge ↑σ.region))) :
    softChi H.κs (H.cubeTest.test n hk.le c Vn / H.ε n) = 1 := by
  have hle := h.plaquetteTest_le n hk ℓ σ Vn hnum hT c hc
  rw [CubeTestParams.plaquetteTest_of_ne_zero _ hn] at hle
  exact softChi_eq_one hnum.κs_pos (ENNReal.div_le_of_le_mul (by rwa [one_mul]))

/-- **`lem:old-tests`(iii), first claim, for the cubes of `𝗌_{n+1}` in `Ω^{∼-1}_{n+1}`**: their
sets `□'^{∼4}` lie in `Ω_{n+1}` (`CubeSystem.cubeSupport_four_subset_unionSites`). -/
theorem bondDeviation_reference_le_of_mem_innerCubes (h : O.Holds H eM₁ R₂ B₃) {n : ℕ}
    {hk : n < C.k} {ℓ : Label C n} {σ : ℓ.StepChoice hk} {hLR : 27 < 8 * C.L * C.R (n + 1)}
    {Vn : GField G (C.cellNum n)} {V : Data G C.toScales} {heM₁ : eM₁ ≤ C.mT + C.k}
    {W : (ℓ.step σ hLR).toDomainSeq.Support eM₁ heM₁ R₂} {ε : ℝ}
    (hnum : H.OldTestsNumbers O n)
    (hP : H.plaquetteTestProduct n hk (ℓ.stepTestRegion σ.region) Vn ≠ 0)
    (hreg : H.OldTestsNewRegular O ℓ σ hLR Vn V W ε) {c : (C.s (n + 1) hk).Idx}
    (hc : c ∈ C.innerCubes hk σ.region)
    {b : Fin 4 × Site (C.cellNum n)} (hb : b ∈ deviationBonds n hk c) :
    bondDeviation (H.stepEvaluationField ℓ σ hLR W.sites V Vn)
        (H.cubeTest.cubeReferenceField H.𝔱 n hk c (stepAverage C.toScales H.cubeTest.hr n hk Vn))
        b ≤
      ENNReal.ofReal (O.tailBound C (n + 1) * ε) :=
  h.bondDeviation_cubeReferenceField_le n hk ℓ σ hLR Vn V heM₁ W ε hnum hP hreg c
    (CubeSystem.cubeSupport_four_subset_unionSites hc) b hb

/-- **`lem:old-tests`(iii), second claim** (Core): for a cube `□'` of `𝗌_{n+1}` in
`Ω^{∼-1}_{n+1}`, if the field `V_n` deviates from `V^{(n)}` by at most `a(b)` at the bonds `b` of
`(□'^{∼2})^*` and the test of the fluctuation `f''_{□'}` of the magnitudes `a` is below `ϑ_n`, then
`f'_{□'}(V_n) ≤ 2 ϑ_n`.  For the field `V_n = e^{i g_n A} V^{(n)}` of the coordinates `A` the
magnitudes `a(b) = g_n ‖A(b)‖` bound the deviation.  Proved from the first claim (with
`C₁₂ e^{-¼ δ₂ M₂ R_{n+1}} ε̂ ≤ ϑ_n`) and the triangle inequality of the deviation
(`CubeTestParams.deviationTest_le_add`); the tests of `def:step-regions`(i) make the plaquette
test of `□'` finite. -/
theorem deviation_le_two_mul (h : O.Holds H eM₁ R₂ B₃) {n : ℕ} {hk : n < C.k} {ℓ : Label C n}
    {σ : ℓ.StepChoice hk} {hLR : 27 < 8 * C.L * C.R (n + 1)} {Vn : GField G (C.cellNum n)}
    {V : Data G C.toScales} {heM₁ : eM₁ ≤ C.mT + C.k}
    {W : (ℓ.step σ hLR).toDomainSeq.Support eM₁ heM₁ R₂} {ε : ℝ}
    (hnum : H.OldTestsNumbers O n)
    (hP : H.plaquetteTestProduct n hk (ℓ.stepTestRegion σ.region) Vn ≠ 0)
    (hreg : H.OldTestsNewRegular O ℓ σ hLR Vn V W ε) {c : (C.s (n + 1) hk).Idx}
    (hc : c ∈ C.innerCubes hk σ.region)
    {a : Fin 4 × Site (C.cellNum n) → ℝ≥0∞}
    (ha : ∀ b ∈ deviationBonds n hk c,
      bondDeviation Vn (H.stepEvaluationField ℓ σ hLR W.sites V Vn) b ≤ a b)
    (hf : fluctuationTest hk a c < H.ϑ n) :
    H.deviation n hk c Vn ≤ 2 * H.ϑ n := by
  -- the plaquette test of `□'` is finite: its factor of the tests of `def:step-regions`(i) is not
  -- zero
  have htest :
      H.cubeTest.test (n + 1) hk c (stepAverage C.toScales H.cubeTest.hr n hk Vn) ≠ ⊤ := by
    intro htop
    refine H.plaquetteTestProduct_ne_zero_iff.1 hP c
      (Label.mem_inner_stepTestRegion_of_mem_innerCubes hc) ?_
    rw [htop, ENNReal.top_div_of_ne_top hnum.ε_succ_ne_top, softChi_top]
  rw [two_mul]
  refine H.cubeTest.deviationTest_le_add (W := H.stepEvaluationField ℓ σ hLR W.sites V Vn) htest
    (fun b hb ↦ ?_) fun b hb ↦ ?_
  · exact ((ha b hb).trans_lt ((fluctuationTest_lt_iff (bot_lt_iff_ne_bot.2
      hnum.ϑ_pos.ne')).1 hf b hb)).le
  · exact (h.bondDeviation_reference_le_of_mem_innerCubes hnum hP hreg hc hb).trans
      hreg.tailBound_mul_le

end OldTestsConstants.Holds

namespace MinimiserConstants.IsOldTestsConstants

variable {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N] {r : ℝ} {L : ℕ}
  {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput} {eMc : ℕ}
  {O : OldTestsConstants}

/-- The numbers of `lem:old-tests` with every smaller rate `δ ≤ δ₂` are numbers of the lemma. -/
theorem of_δ₂_le (hO : K.IsOldTestsConstants hr hG eMc O) {δ : ℝ} (hδ : 0 < δ)
    (hle : δ ≤ O.δ₂) : K.IsOldTestsConstants hr hG eMc (O.withδ₂ δ hδ) :=
  fun C H hL heMc hP ↦ (hO C H hL heMc hP).of_δ₂_le hδ hle

end MinimiserConstants.IsOldTestsConstants

end WilsonLoop

end CoreLean
