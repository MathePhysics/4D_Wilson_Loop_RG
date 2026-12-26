module

public import CoreLean.WilsonLoop.Core.LabelBoundaryRegion
public import CoreLean.WilsonLoop.Core.MeanTransportTests
public import CoreLean.WilsonLoop.Core.Minimiser
public import CoreLean.WilsonLoop.Core.StepBonds
public import CoreLean.WilsonLoop.Core.StepTests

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
  `OldTestsConstants.tailBound`: `C₁₂ e^{-¼ δ₂ M₂ R_j}`; `OldTestsConstants.withδ₂`: the
  numbers with another rate; the order of the numbers (`O' ≤ O`: smaller `c₈` and `δ₂`, larger
  `C₁₂`), at which the hypotheses of the lemma are stronger and its conclusion weaker;
  `OldTestsConstants.atSmall`: the filter of the numbers with a small `c₈` and a large `C₁₂`, at
  any rate.
* `CoreLean.WilsonLoop.HistoryTests.OldTestsNumbers`: the hypotheses of the lemma on the numbers
  (with `OldTestsParams`, the hypotheses "for the parameters" which `thm:step-identity` asks).
* `CoreLean.WilsonLoop.HistoryTests.newDataConstant`: `ε' = 2 L² (1 + κ_s) ε̂`;
  `HistoryTests.OldTestsParams`: the hypotheses of (ii) and (iii) on the support `W`, the number
  `ε̂` and the rule `m`; `HistoryTests.OldTestsRegular`: with them, the hypothesis of the lemma on
  the regularity of the data of the label; `HistoryTests.OldTestsNewRegular`: with them, the
  regularity of the data of the new sequence, which the proof of (iii) uses.
* `CoreLean.WilsonLoop.HistoryTests.LocalisedBackgroundHyp`: the hypotheses of
  `lem:localised-background` at a step, at the numbers of the lemma.
* `CoreLean.WilsonLoop.HistoryTests.stepMinimiser`, `HistoryTests.stepEvaluationField`:
  `U_{n+1}` and `V^{(n)} = M^n(U_{n+1})` for the data of the new sequence (`Data.afterStep`).

The conclusion of the lemma is in two files: its five parts in `Core/OldTestsParts.lean`, and their
conjunction `OldTestsConstants.Holds`, the numbers of the lemma
(`MinimiserConstants.IsOldTestsConstants`) and the consequences in `Core/OldTestsHolds.lean`.

## Main statements

* `CoreLean.WilsonLoop.HistoryTests.OldTestsNumbers.mono` and the `mono` lemmas of the other
  hypotheses: the hypotheses of the lemma are weaker at larger numbers.
* `CoreLean.WilsonLoop.OldTestsConstants.tailBound_le_of_le`: the factor `C₁₂ e^{-¼ δ₂ M₂ R_j}` is
  larger at smaller numbers.
* `CoreLean.WilsonLoop.OldTestsConstants.eventually_mul_c₈_le`, `eventually_le_C₁₂`: "`c₈` is
  taken so small and `C₁₂` so large that the inequalities which are used hold": each such
  inequality holds at all small numbers, whatever the rate (`∀ᶠ O in atSmall, …`).
* `CoreLean.WilsonLoop.OldTestsConstants.atSmallLE`: the small numbers with a rate at most a given
  `δ`, at which the parts of the lemma which read the rate hold; `eventually_atSmallLE_iff`: a
  statement at them is a statement at all small numbers with a rate at most `δ`;
  `atBot_le_atSmallLE`, `exists_δ₂_eq_of_atSmallLE`: statements at them hold at all small numbers
  of the order and at numbers with the rate `δ`.
* `CoreLean.WilsonLoop.OldTestsConstants.tendsto_c₈_atSmall`, `tendsto_C₁₂_atSmall`,
  `tendsto_atSmall_iff`: the filter of small numbers through `c₈` and `C₁₂`.

## Implementation notes

* **The numbers.**  `c₈` and `C₁₂` depend on `L` and `G` only.  In Lean the numbers of
  `thm:minimiser` (`MinimiserConstants`) are chosen for `G`, `r_G` and `L`, and so is the block
  size `M_c = L^{eMc}` of the minimal sequences of the cubes, which the Core defines as the least
  power of `L` with the conditions of `eq:layer-condition` (rates and numbers which are not
  formalised): `IsMinimalOrbit.exists_isOldTestsConstants` gives the numbers for every `eMc`
  beyond a bound.
  The numbers are then uniform in the scales (the cube system `C`, its `k`, the size of the torus
  and the parameters `M`, `M₂`, `R_j`), in the numbers `κ_s`, `ε_j`, `ϑ_j` of the tests and in the
  rule `𝔱 ∈ {ax, m}` (`HistoryTests.UsesAxialOrMeanTransports`).  The rate `δ₂` of
  `thm:background-field` (`prop:linearising`), which enters the hypotheses and (iii), is not
  formalised; it is a third number of `OldTestsConstants`, so that the statements which use the
  lemma can name it; the lemma holds with every smaller rate (`Holds.mono`, `withδ₂_le`).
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

## References

* Core, `lem:old-tests` and its proof, `def:step-regions`, `def:step-setting`,
  `def:cube-minimiser`(ii), `eq:plaquette-test`, `eq:deviation-test`, `eq:evaluation-field`,
  `def:regular-data`, `def:support`, `def:parameters`, `thm:step-identity`,
  `prop:boundary-change`.
-/

@[expose] public section

open Filter (atBot eventually_le_atBot)

open scoped Topology

open Finset

open scoped ENNReal

noncomputable section

namespace CoreLean

namespace WilsonLoop

open Cubes CubeGrid

variable {N : ℕ}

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

/-- **The plaquette test at the scale `0` is at most `t`** exactly when every plaquette of the fine
lattice with its corners in `□^∼` is, read on `T^{(0)}` (`plaquetteTest_zero`). -/
theorem plaquetteTest_zero_le_iff {hj : 0 ≤ C.k} (c : (C.s 0 hj).Idx)
    (V : GField G (C.cellNum 0)) {t : ℝ≥0∞} :
    P.plaquetteTest 0 hj c V ≤ t ↔ ∀ (x : Site C.size) (μ ν : Fin 4), μ < ν →
      plaqCorners x μ ν ⊆ cubeSupport C 0 hj c 1 →
        (plaqDev V (x.cast C.cellNum_zero.symm, μ, ν) : ℝ≥0∞) ≤ t := by
  rw [plaquetteTest_zero, plaqTest, ENNReal.coe_finset_sup, Finset.sup_le_iff]
  refine ⟨fun h x μ ν hμν hx ↦ ?_, fun h ⟨x, μ, ν⟩ hp ↦ ?_⟩
  · have := h (x, μ, ν) (mem_plaquettesIn.2 ⟨hμν, hx⟩)
    rw [plaqDev_cast] at this
    rwa [Site.cast_eq_natCast_val]
  · obtain ⟨hμν, hx⟩ := mem_plaquettesIn.1 hp
    rw [plaqDev_cast]
    dsimp only
    rw [← Site.cast_eq_natCast_val C.cellNum_zero.symm]
    exact h x μ ν hμν hx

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
every smaller rate (`OldTestsConstants.Holds.mono`); `prop:boundary-change` uses a rate
`δ₂' ≤ δ₂` (ledger #513).  The property of the numbers is `OldTestsConstants.Holds` and
`MinimiserConstants.IsOldTestsConstants`, and their existence is
`MinimiserConstants.IsMinimalOrbit.exists_isOldTestsConstants`. -/
@[ext]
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

/-- `C₁₂ e^{-¼ δ₂ M₂ R_j}` as a tail with the rate `δ₂ / 4` at `M₂ R_j`. -/
theorem tailBound_eq_mul_exp_neg_mul (C : CubeSystem) (j : ℕ) :
    O.tailBound C j = O.C₁₂ * Real.exp (-(O.δ₂ / 4 * (C.M₂ * C.R j))) := by
  rw [tailBound]
  congr 2
  ring

theorem tailBound_nonneg (C : CubeSystem) (j : ℕ) : 0 ≤ O.tailBound C j :=
  mul_nonneg O.C₁₂_nonneg (Real.exp_pos _).le

/-- **A faster tail at a larger distance**: `e^{-¼ δ x} C₁₂ ≤ C₁₂ e^{-¼ δ₂ M₂ R_j}` for a rate
`δ ≥ δ₂` and a distance `x ≥ M₂ R_j`. -/
theorem exp_mul_C₁₂_le_tailBound (C : CubeSystem) (j : ℕ) {δ x : ℝ} (hδ : O.δ₂ ≤ δ)
    (hx : (C.M₂ : ℝ) * C.R j ≤ x) : Real.exp (-(1 / 4) * δ * x) * O.C₁₂ ≤ O.tailBound C j := by
  rw [tailBound, mul_comm]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) O.C₁₂_nonneg
  have : O.δ₂ * (C.M₂ * C.R j) ≤ δ * x :=
    mul_le_mul hδ hx (by positivity) (O.δ₂_pos.le.trans hδ)
  linarith

/-- The factor `C₁₂ e^{-¼ δ₂ M₂ R_j}` decreases as `M₂ R_j` grows. -/
theorem tailBound_le_tailBound {C C' : CubeSystem} {j j' : ℕ}
    (h : C.M₂ * C.R j ≤ C'.M₂ * C'.R j') : O.tailBound C' j' ≤ O.tailBound C j := by
  have h' : ((C.M₂ * C.R j : ℕ) : ℝ) ≤ (C'.M₂ * C'.R j' : ℕ) := Nat.cast_le.2 h
  push_cast at h'
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) O.C₁₂_nonneg
  rw [mul_assoc, mul_assoc]
  exact div_le_div_of_nonneg_right (neg_le_neg (mul_le_mul_of_nonneg_left h' O.δ₂_pos.le))
    zero_le_four

/-- **The numbers with another rate**: `c₈` and `C₁₂` with the rate `δ` in place of `δ₂`. -/
def withδ₂ (δ : ℝ) (hδ : 0 < δ) : OldTestsConstants :=
  { O with δ₂ := δ, δ₂_pos := hδ }

@[simp]
theorem withδ₂_δ₂ (δ : ℝ) (hδ : 0 < δ) : (O.withδ₂ δ hδ).δ₂ = δ := rfl

/-- **The order of the numbers of `lem:old-tests`**: `O' ≤ O` if `O'` has a smaller `c₈`, a smaller
rate `δ₂` and a larger `C₁₂`.  The hypotheses of the lemma are then stronger at `O'` and its
conclusion weaker (`HistoryTests.OldTestsNumbers.mono`, `OldTestsConstants.Holds.mono`), so that
numbers of the lemma stay numbers of the lemma when they decrease
(`MinimiserConstants.IsOldTestsConstants.mono`). -/
instance : PartialOrder OldTestsConstants where
  le O' O := O'.c₈ ≤ O.c₈ ∧ O'.δ₂ ≤ O.δ₂ ∧ O.C₁₂ ≤ O'.C₁₂
  le_refl O := ⟨le_rfl, le_rfl, le_rfl⟩
  le_trans _ _ _ h h' := ⟨h.1.trans h'.1, h.2.1.trans h'.2.1, h'.2.2.trans h.2.2⟩
  le_antisymm _ _ h h' :=
    OldTestsConstants.ext (le_antisymm h.1 h'.1) (le_antisymm h'.2.2 h.2.2)
      (le_antisymm h.2.1 h'.2.1)

variable {O}

theorem le_def {O' : OldTestsConstants} : O' ≤ O ↔ O'.c₈ ≤ O.c₈ ∧ O'.δ₂ ≤ O.δ₂ ∧ O.C₁₂ ≤ O'.C₁₂ :=
  Iff.rfl

/-- **The numbers of `lem:old-tests` form a semilattice**: the infimum of `O` and `O'` has the
smaller `c₈`, the smaller rate `δ₂` and the larger `C₁₂`.  A statement which holds at all numbers
below `O` and another which holds at all numbers below `O'` both hold at `O ⊓ O'`: so are the
numbers of the parts of the lemma combined ("`c₈` is taken so small and `C₁₂` so large that the
inequalities which are used hold").  A statement which holds at all small numbers is written
`∀ᶠ O in atBot, …`. -/
instance instSemilatticeInf : SemilatticeInf OldTestsConstants :=
  { (inferInstance : PartialOrder OldTestsConstants) with
    inf := fun O O' ↦
      { c₈ := min O.c₈ O'.c₈
        C₁₂ := max O.C₁₂ O'.C₁₂
        δ₂ := min O.δ₂ O'.δ₂
        c₈_pos := lt_min O.c₈_pos O'.c₈_pos
        C₁₂_nonneg := O.C₁₂_nonneg.trans (le_max_left _ _)
        δ₂_pos := lt_min O.δ₂_pos O'.δ₂_pos }
    inf_le_left := fun _ _ ↦ ⟨min_le_left _ _, min_le_left _ _, le_max_left _ _⟩
    inf_le_right := fun _ _ ↦ ⟨min_le_right _ _, min_le_right _ _, le_max_right _ _⟩
    le_inf := fun _ _ _ h h' ↦ ⟨le_min h.1 h'.1, le_min h.2.1 h'.2.1, max_le h.2.2 h'.2.2⟩ }

/-- There are numbers `c₈ > 0`, `C₁₂ ≥ 0` and `δ₂ > 0`; with the infimum, the filter `atBot` of all
small numbers is then proper (`Filter.atBot_neBot`). -/
instance : Inhabited OldTestsConstants :=
  ⟨{ c₈ := 1, C₁₂ := 0, δ₂ := 1, c₈_pos := one_pos, C₁₂_nonneg := le_rfl, δ₂_pos := one_pos }⟩

@[simp]
theorem inf_c₈ (O O' : OldTestsConstants) : (O ⊓ O').c₈ = min O.c₈ O'.c₈ := rfl

@[simp]
theorem inf_C₁₂ (O O' : OldTestsConstants) : (O ⊓ O').C₁₂ = max O.C₁₂ O'.C₁₂ := rfl

@[simp]
theorem inf_δ₂ (O O' : OldTestsConstants) : (O ⊓ O').δ₂ = min O.δ₂ O'.δ₂ := rfl

/-- The numbers with a smaller rate are smaller. -/
theorem withδ₂_le {δ : ℝ} {hδ : 0 < δ} (hle : δ ≤ O.δ₂) : O.withδ₂ δ hδ ≤ O :=
  ⟨le_rfl, hle, le_rfl⟩

/-! ### The choice of small numbers -/

/-- **Small numbers at any rate** (Core, the proof of `lem:old-tests`: "`c₈` is taken so small and
`C₁₂` so large that the inequalities which are used hold"): the filter of the numbers with a small
`c₈ > 0` and a large `C₁₂`, whatever their rate `δ₂`.  The rate is not chosen in the proof of the
lemma: it is that of `thm:background-field`, and a bound on it is the filter `atSmallLE`. -/
def atSmall : Filter OldTestsConstants :=
  Filter.comap c₈ (𝓝[>] 0) ⊓ Filter.comap C₁₂ Filter.atTop

/-- At small numbers `c₈` tends to `0` from above. -/
theorem tendsto_c₈_atSmall : Filter.Tendsto c₈ atSmall (𝓝[>] 0) :=
  Filter.tendsto_comap.mono_left inf_le_left

/-- At small numbers `C₁₂` tends to infinity. -/
theorem tendsto_C₁₂_atSmall : Filter.Tendsto C₁₂ atSmall Filter.atTop :=
  Filter.tendsto_comap.mono_left inf_le_right

/-- **A map tends to the small numbers** if and only if `c₈` tends to `0` from above and `C₁₂` to
infinity along it. -/
theorem tendsto_atSmall_iff {α : Type*} {l : Filter α} {f : α → OldTestsConstants} :
    Filter.Tendsto f l atSmall ↔
      Filter.Tendsto (c₈ ∘ f) l (𝓝[>] 0) ∧ Filter.Tendsto (C₁₂ ∘ f) l Filter.atTop := by
  simp [atSmall, Filter.tendsto_inf, Filter.tendsto_comap_iff]

/-- **"`c₈` is taken so small that `a c₈ ≤ b`"**, for `b > 0`: this holds at all small numbers.
With `eventually_le_C₁₂` it is how the numbers of the lemma are chosen: each of the finitely many
inequalities which are used holds at all small numbers, and they are combined by
`filter_upwards`. -/
theorem eventually_mul_c₈_le (a : ℝ) {b : ℝ} (hb : 0 < b) :
    ∀ᶠ O : OldTestsConstants in atSmall, a * O.c₈ ≤ b := by
  have ha : 0 < |a| + 1 := by positivity
  filter_upwards [tendsto_c₈_atSmall.eventually (eventually_nhdsWithin_of_eventually_nhds
    (eventually_le_nhds (div_pos hb ha)))] with O hO
  have := (le_div_iff₀' ha).1 hO
  nlinarith [le_abs_self a, O.c₈_pos]

/-- **"`C₁₂` is taken so large that `c ≤ C₁₂`"**: this holds at all small numbers. -/
theorem eventually_le_C₁₂ (c : ℝ) : ∀ᶠ O : OldTestsConstants in atSmall, c ≤ O.C₁₂ :=
  tendsto_C₁₂_atSmall.eventually (Filter.eventually_ge_atTop c)

/-- **All small numbers in the order of the numbers are small numbers**: they have a small `c₈`
and a large `C₁₂` (and a small rate). -/
theorem atBot_le_atSmall : atBot ≤ atSmall := by
  refine Filter.tendsto_id'.1 (tendsto_atSmall_iff.2 ⟨?_, ?_⟩)
  · refine tendsto_nhdsWithin_iff.2 ⟨?_, Filter.Eventually.of_forall fun O ↦ O.c₈_pos⟩
    refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
    filter_upwards [eventually_le_atBot
      { (default : OldTestsConstants) with c₈ := ε / 2, c₈_pos := half_pos hε }] with O hO
    have h₁ : O.c₈ ≤ ε / 2 := hO.1
    rw [Function.comp_apply, id, Real.dist_0_eq_abs, abs_of_pos O.c₈_pos]
    linarith
  · refine Filter.tendsto_atTop.2 fun c ↦ ?_
    filter_upwards [eventually_le_atBot
      { (default : OldTestsConstants) with C₁₂ := max c 0, C₁₂_nonneg := le_max_right _ _ }]
      with O hO
    exact (le_max_left _ _).trans hO.2.2

instance : atSmall.NeBot :=
  Filter.NeBot.mono Filter.atBot_neBot atBot_le_atSmall

/-- **The rate of small numbers can be changed**: the numbers `c₈`, `C₁₂` with the rate `δ` are
small if `c₈` and `C₁₂` are. -/
theorem tendsto_withδ₂_atSmall {δ : ℝ} (hδ : 0 < δ) :
    Filter.Tendsto (fun O : OldTestsConstants ↦ O.withδ₂ δ hδ) atSmall atSmall :=
  tendsto_atSmall_iff.2 ⟨tendsto_c₈_atSmall, tendsto_C₁₂_atSmall⟩

/-- The rate `δ₂` is at most a given positive number at all small numbers in the order of the
numbers. -/
theorem eventually_δ₂_le {δ : ℝ} (hδ : 0 < δ) : ∀ᶠ O : OldTestsConstants in atBot, O.δ₂ ≤ δ := by
  filter_upwards [eventually_le_atBot
    { (default : OldTestsConstants) with δ₂ := δ, δ₂_pos := hδ }] with O hO
  exact hO.2.1

/-! ### Small numbers at a bounded rate -/

/-- **Small numbers with a rate at most `δ`** (Core, the proof of `lem:old-tests`, whose rate is
that of `thm:background-field`): the numbers with a small `c₈ > 0`, a large `C₁₂` and a rate
`δ₂ ≤ δ`.  The parts of the lemma which read the rate hold at all such numbers, for the rate `δ` of
numbers of `prop:comparison`; a statement at them is a statement at all small numbers with the
hypothesis `δ₂ ≤ δ` (`eventually_atSmallLE_iff`). -/
def atSmallLE (δ : ℝ) : Filter OldTestsConstants :=
  atSmall ⊓ Filter.principal {O | O.δ₂ ≤ δ}

/-- A statement holds at all small numbers with a rate at most `δ` if and only if it holds at all
small numbers whose rate is at most `δ`. -/
theorem eventually_atSmallLE_iff {δ : ℝ} {p : OldTestsConstants → Prop} :
    (∀ᶠ O in atSmallLE δ, p O) ↔ ∀ᶠ O in atSmall, O.δ₂ ≤ δ → p O :=
  Filter.eventually_inf_principal

/-- Small numbers with a rate at most `δ` are small numbers. -/
theorem atSmallLE_le_atSmall {δ : ℝ} : atSmallLE δ ≤ atSmall :=
  inf_le_left

/-- At small numbers with a rate at most `δ` the rate is at most `δ`. -/
theorem eventually_δ₂_le_atSmallLE (δ : ℝ) : ∀ᶠ O in atSmallLE δ, O.δ₂ ≤ δ :=
  Filter.mem_inf_of_right (Filter.mem_principal_self _)

/-- Small numbers with a rate at most `δ` have a rate at most every `δ' ≥ δ`. -/
@[gcongr]
theorem atSmallLE_mono {δ δ' : ℝ} (h : δ ≤ δ') : atSmallLE δ ≤ atSmallLE δ' :=
  inf_le_inf_left _ (Filter.principal_mono.2 fun _ hO ↦ le_trans hO h)

/-- The filter of small numbers with a rate at most `δ` is monotone in `δ`. -/
theorem monotone_atSmallLE : Monotone atSmallLE :=
  fun _ _ ↦ atSmallLE_mono

/-- **All small numbers in the order of the numbers have a small `c₈`, a large `C₁₂` and a rate at
most a given `δ > 0`.** -/
theorem atBot_le_atSmallLE {δ : ℝ} (hδ : 0 < δ) : atBot ≤ atSmallLE δ :=
  le_inf atBot_le_atSmall (Filter.le_principal_iff.2 (eventually_δ₂_le hδ))

/-- There are small numbers with a rate at most a given `δ > 0`. -/
theorem atSmallLE_neBot {δ : ℝ} (hδ : 0 < δ) : (atSmallLE δ).NeBot :=
  Filter.NeBot.mono Filter.atBot_neBot (atBot_le_atSmallLE hδ)

/-- **The rate of small numbers can be set**: the numbers `c₈`, `C₁₂` with the rate `δ` are small
numbers with a rate at most `δ' ≥ δ` if `c₈` and `C₁₂` are small. -/
theorem tendsto_withδ₂_atSmallLE {δ δ' : ℝ} (hδ : 0 < δ) (h : δ ≤ δ') :
    Filter.Tendsto (fun O : OldTestsConstants ↦ O.withδ₂ δ hδ) atSmall (atSmallLE δ') :=
  Filter.tendsto_inf.2 ⟨tendsto_withδ₂_atSmall hδ,
    Filter.tendsto_principal.2 (Filter.Eventually.of_forall fun _ ↦ h)⟩

/-- **A statement at all small numbers with a rate at most `δ` holds at numbers with the rate
`δ`.** -/
theorem exists_δ₂_eq_of_atSmallLE {p : OldTestsConstants → Prop} {δ : ℝ} (hδ : 0 < δ)
    (h : ∀ᶠ O in atSmallLE δ, p O) : ∃ O, O.δ₂ = δ ∧ p O :=
  let ⟨O, hO⟩ := ((tendsto_withδ₂_atSmallLE hδ le_rfl).eventually h).exists
  ⟨O.withδ₂ δ hδ, rfl, hO⟩

/-! ### The factor of the tails at smaller numbers -/

/-- **The factor `C₁₂ e^{-¼ δ₂ M₂ R_j}` is larger at smaller numbers.** -/
theorem tailBound_le_of_le {O' : OldTestsConstants} (h : O' ≤ O) (C : CubeSystem) (j : ℕ) :
    O.tailBound C j ≤ O'.tailBound C j := by
  refine mul_le_mul h.2.2 (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le O'.C₁₂_nonneg
  have hMR : (0 : ℝ) ≤ C.M₂ * C.R j := by positivity
  rw [mul_assoc, mul_assoc]
  exact div_le_div_of_nonneg_right (neg_le_neg (mul_le_mul_of_nonneg_right h.2.1 hMR))
    zero_le_four

/-- The bound `C₁₂ e^{-¼ δ₂ M₂ R_j} ε̂` of `lem:old-tests` is larger at smaller numbers (for
`ε̂ < 0` both sides are `0`). -/
theorem ofReal_tailBound_mul_le_of_le {O' : OldTestsConstants} (h : O' ≤ O) (C : CubeSystem)
    (j : ℕ) (ε : ℝ) :
    ENNReal.ofReal (O.tailBound C j * ε) ≤ ENNReal.ofReal (O'.tailBound C j * ε) := by
  rcases le_total 0 ε with hε | hε
  · exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (tailBound_le_of_le h C j) hε)
  · rw [ENNReal.ofReal_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (O.tailBound_nonneg C j) hε)]
    exact zero_le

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
/-- Under the hypotheses on the numbers, `ε_{n+1}` does not vanish: `0 < ε_n ≤ 2 ε_{n+1}`. -/
theorem OldTestsNumbers.ε_succ_ne_zero {n : ℕ} (h : H.OldTestsNumbers O n) :
    H.ε (n + 1) ≠ 0 := by
  intro h0
  have := h.ε_le_two_mul_succ
  rw [h0, mul_zero, nonpos_iff_eq_zero] at this
  exact h.ε_pos.ne' this

omit [CompactSpace G.carrier] in
/-- Under the hypotheses on the numbers, `ε_n` is finite. -/
theorem OldTestsNumbers.ε_ne_top {n : ℕ} (h : H.OldTestsNumbers O n) : H.ε n ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top (le_mul_of_one_le_left' one_le_two |>.trans
    h.two_mul_ε_le)

omit [CompactSpace G.carrier] in
/-- Under the hypotheses on the numbers, `ϑ_n` is finite. -/
theorem OldTestsNumbers.ϑ_ne_top {n : ℕ} (h : H.OldTestsNumbers O n) : H.ϑ n ≠ ⊤ :=
  ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top h.ε_ne_top) h.ϑ_le

omit [CompactSpace G.carrier] in
/-- `ε_n > 0`, in `ℝ`. -/
theorem OldTestsNumbers.toReal_ε_pos {n : ℕ} (h : H.OldTestsNumbers O n) : 0 < (H.ε n).toReal :=
  ENNReal.toReal_pos h.ε_pos.ne' h.ε_ne_top

omit [CompactSpace G.carrier] in
/-- `2 ε_n ≤ c₈`, in `ℝ`. -/
theorem OldTestsNumbers.two_mul_toReal_ε_le {n : ℕ} (h : H.OldTestsNumbers O n) :
    2 * (H.ε n).toReal ≤ O.c₈ := by
  have h := ENNReal.toReal_le_of_le_ofReal O.c₈_pos.le h.two_mul_ε_le
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofNat] at h

omit [CompactSpace G.carrier] in
/-- `ε_{n+1} ≤ 2 ε_n`, in `ℝ`. -/
theorem OldTestsNumbers.toReal_ε_succ_le {n : ℕ} (h : H.OldTestsNumbers O n) :
    (H.ε (n + 1)).toReal ≤ 2 * (H.ε n).toReal := by
  have h := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofNat_ne_top h.ε_ne_top) h.ε_succ_le
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofNat] at h

omit [CompactSpace G.carrier] in
/-- `ϑ_n ≤ c₈ ε_n`, in `ℝ`. -/
theorem OldTestsNumbers.toReal_ϑ_le {n : ℕ} (h : H.OldTestsNumbers O n) :
    (H.ϑ n).toReal ≤ O.c₈ * (H.ε n).toReal := by
  have h' := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top h.ε_ne_top) h.ϑ_le
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal O.c₈_pos.le] at h'

omit [CompactSpace G.carrier] in
/-- **The tail factor is at most `1`** for `c₈ ≤ 1`: `C₁₂ e^{-¼ δ₂ M₂ R_{n+1}} ε_n ≤ ϑ_n ≤ c₈ ε_n`
(`tailBound_mul_le`, `ϑ_le`) and `ε_n > 0`. -/
theorem OldTestsNumbers.tailBound_le_one {n : ℕ} (h : H.OldTestsNumbers O n) (hc₈ : O.c₈ ≤ 1) :
    O.tailBound C (n + 1) ≤ 1 := by
  have hε := h.toReal_ε_pos
  have h₁ := ENNReal.toReal_mono h.ϑ_ne_top h.tailBound_mul_le
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (O.tailBound_nonneg C _)] at h₁
  have h₂ := h.toReal_ϑ_le
  refine le_of_mul_le_mul_right (h₁.trans (h₂.trans ?_)) hε
  rw [one_mul]
  exact mul_le_of_le_one_left hε.le hc₈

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
/-- **The hypotheses on the numbers are weaker at larger numbers**: they hold at `O` if they hold
at numbers `O' ≤ O`, with a smaller `c₈`, a smaller rate `δ₂` and a larger `C₁₂`. -/
theorem OldTestsNumbers.mono {O' : OldTestsConstants} {n : ℕ} (h : H.OldTestsNumbers O' n)
    (hle : O' ≤ O) : H.OldTestsNumbers O n :=
  { h with
    ϑ_le := h.ϑ_le.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal hle.1) _)
    two_mul_ε_le := h.two_mul_ε_le.trans (ENNReal.ofReal_le_ofReal hle.1)
    tailBound_mul_le := (mul_le_mul_left (ENNReal.ofReal_le_ofReal
      (OldTestsConstants.tailBound_le_of_le hle C (n + 1))) _).trans h.tailBound_mul_le }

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
/-- **The hypotheses on the parameters are weaker at larger numbers** (`OldTestsNumbers.mono`). -/
theorem OldTestsParams.mono {O' : OldTestsConstants} (h : H.OldTestsParams O' ℓ σ hLR W ε)
    (hle : O' ≤ O) : H.OldTestsParams O ℓ σ hLR W ε :=
  { h with
    le_c₈ := h.le_c₈.trans hle.1
    tailBound_mul_le :=
      (OldTestsConstants.ofReal_tailBound_mul_le_of_le hle C (n + 1) ε).trans h.tailBound_mul_le }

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

/-- The hypothesis on the data is weaker at larger numbers (`OldTestsParams.mono`). -/
theorem OldTestsRegular.mono {O' : OldTestsConstants}
    (h : H.OldTestsRegular O' ℓ σ hLR Vn V W ε) (hle : O' ≤ O) :
    H.OldTestsRegular O ℓ σ hLR Vn V W ε :=
  ⟨h.toOldTestsParams.mono hle, h.isRegularData⟩

/-- The hypothesis on the data moves between two choices with the same region and two supports with
the same sites (`OldTestsParams.of_region_eq`). -/
theorem OldTestsRegular.of_region_eq {σ' : ℓ.StepChoice hk} (hσ : σ.region = σ'.region)
    {W' : (ℓ.step σ' hLR).toDomainSeq.Support eM₁ heM₁ R₂} (hW : W.sites = W'.sites)
    (h : H.OldTestsRegular O ℓ σ hLR Vn V W ε) : H.OldTestsRegular O ℓ σ' hLR Vn V W' ε :=
  ⟨h.toOldTestsParams.of_region_eq hσ hW, hW ▸ h.isRegularData⟩

/-- The regularity of the new data is weaker at larger numbers (`OldTestsParams.mono`). -/
theorem OldTestsNewRegular.mono {O' : OldTestsConstants}
    (h : H.OldTestsNewRegular O' ℓ σ hLR Vn V W ε) (hle : O' ≤ O) :
    H.OldTestsNewRegular O ℓ σ hLR Vn V W ε :=
  ⟨h.toOldTestsParams.mono hle, h.isRegularData⟩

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

variable (O)

/-- **The hypotheses of `prop:boundary-change` which its proof of (i) reads** (Core), for the
numbers `O` of `lem:old-tests`, at the step of the label `ℓ` with the choice `σ`, the field `V_n`,
the data `V` of the label, the support `W` of the new sequence and the number `ε̂`: the regularity
of the data of the new sequence with the constant `ε' = 2 L² (1 + κ_s) ε̂` on `W`
(`OldTestsNewRegular`), the hypotheses of `lem:old-tests` on the numbers, and `Λ_n ∩ Ω₁^∼ ⊆ W`
(`Label.boundaryHull`), which is `𝖸 ⊆ W` for the region `𝖸 = (Λ_n ∩ Ω₁^∼) \ Λ_{n+1}` of the boundary
field (`Label.boundaryRegion_step_subset_iff`).  The Core asks `Λ_n ⊆ W`; for `n ≥ 1` this is the
same, and for `n = 0` the clause has no content (`Label.boundaryHull_subset_iff`), as
`Ω^∼_{n+1} ⊆ W`: `Λ₀ = 𝕋` cannot lie in a support on which a field `V₀` with large plaquettes is
regular (see `Label.boundaryRegion`).  They read neither the numbers of `prop:boundary-change` nor
the coupling; `BoundaryChangeHyp` extends them. -/
structure LocalisedBackgroundHyp {n : ℕ} (ℓ : Label C n) {hk : n < C.k} (σ : ℓ.StepChoice hk)
    (hLR : 27 < 8 * C.L * C.R (n + 1)) (Vn : GField G (C.cellNum n)) (V : Data G C.toScales)
    {eM₁ : ℕ} {heM₁ : eM₁ ≤ C.mT + C.k} {R₂ : ℕ}
    (W : (ℓ.step σ hLR).toDomainSeq.Support eM₁ heM₁ R₂) (ε : ℝ) : Prop
    extends H.OldTestsNewRegular O ℓ σ hLR Vn V W ε where
  /-- The hypotheses of `lem:old-tests` on the numbers. -/
  numbers : H.OldTestsNumbers O n
  /-- The support contains `Λ_n ∩ Ω₁^∼`, and so the region `𝖸` of the boundary field
  (`LocalisedBackgroundHyp.boundaryRegion_subset`). -/
  boundaryHull_subset : ℓ.boundaryHull hLR σ.region ⊆ W.sites

variable {H O}

section LocalisedBackgroundHyp

variable {n : ℕ} {ℓ : Label C n} {hk : n < C.k} {σ : ℓ.StepChoice hk}
  {hLR : 27 < 8 * C.L * C.R (n + 1)} {Vn : GField G (C.cellNum n)} {V : Data G C.toScales} {eM₁ : ℕ}
  {heM₁ : eM₁ ≤ C.mT + C.k} {R₂ : ℕ} {W : (ℓ.step σ hLR).toDomainSeq.Support eM₁ heM₁ R₂} {ε : ℝ}

/-- **The support contains the region `𝖸 = (Λ_n ∩ Ω₁^∼) \ Λ_{n+1}` of the boundary field** (Core,
the proof of `prop:boundary-change`(i): `lem:localised-background` with `Y = 𝖸`). -/
theorem LocalisedBackgroundHyp.boundaryRegion_subset
    (h : H.LocalisedBackgroundHyp O ℓ σ hLR Vn V W ε) :
    (ℓ.step σ hLR).boundaryRegion n ⊆ W.sites :=
  Label.boundaryRegion_step_subset.trans h.boundaryHull_subset

/-- The hypotheses of `prop:boundary-change` which (i) reads are weaker at larger numbers. -/
theorem LocalisedBackgroundHyp.mono {O' : OldTestsConstants}
    (h : H.LocalisedBackgroundHyp O' ℓ σ hLR Vn V W ε) (hle : O' ≤ O) :
    H.LocalisedBackgroundHyp O ℓ σ hLR Vn V W ε :=
  ⟨h.toOldTestsNewRegular.mono hle, h.numbers.mono hle, h.boundaryHull_subset⟩

end LocalisedBackgroundHyp

end HistoryTests

end WilsonLoop

end CoreLean
