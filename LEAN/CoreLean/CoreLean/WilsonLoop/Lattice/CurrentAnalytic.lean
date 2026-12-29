module

public import CoreLean.CubicCauchy
public import CoreLean.SFAnalyticG

/-!
# The current of an analytic family of configurations is analytic

The curvature `F(U) = a⁻² π Im U(∂p)` and the current `J(U) = D^*_U F(U)` of a configuration
(Core, `Continuum Limit Drafts/BALABAN_CORE.tex`, `def:current`, `eq:current`) are rational
functions of the values of `U` on the bonds and of their inverses: the plaquette variables are
products of these values, `Im W = (W - W⁻¹)/(2i)`, `π` is linear and `D^*_U` is formed with `Ad` of
the values.  Hence along a family `p ↦ U(p)` whose values are analytic in a complex parameter
`p` the curvature and the current are analytic.  The Core uses this through `eq:current-expansion`
(`lem:current-expansion`: the current of `e^{ia₀𝐀}𝐔` is holomorphic in the bond values of `𝐀`),
and [WL] (`Continuum Limit Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex`,
`sec:localisation-expansion`, "The expansion of a word", and `lem:tensor-members`) evaluates the
insertions at the moved configurations `e^{iη𝐇(s, B')}U_{k+1}` *with their current*, analytic in
the parameters `s`.

The file also records that a configuration with values in `G^c`, moved by a form with values in
`𝔤^c`, has its values in `G^c`, and that its current then has its values in `𝔤^c` (the remark
after Core `def:current`), on every lattice and for every `N`.

## Main statements

* `CoreLean.analyticAt_curv`, `CoreLean.analyticAt_current`, `CoreLean.analyticOnNhd_current`: the
  curvature and the current of an analytic family of configurations are analytic, on every
  lattice `Site n` and at every complex spacing `a`.
* `CoreLean.AverageHolo.moveC_mem_complexified`: `e^{iB}U` has its values in `G^c` if `U` does
  and `B` has its values in `𝔤^c`.
* `CoreLean.current_mem_lieC`: the current of a configuration with values in `G^c` has its values
  in `𝔤^c`.

## Implementation notes

* The proof of `analyticAt_current` is upstream's
  `CoreLean.RetainedVariational.complexCurrent_analyticAt_of_links`, which states it on the
  lattice of a `SeqDom` and at its spacing only; that statement is the specialisation
  `analyticAt_current (aC S) hG hU`.
* `current_mem_lieC` is upstream's `CoreLean.current_mem` without its hypothesis `[NeZero N]`,
  which the proof does not use.
* `AverageHolo.moveC U B` is upstream's `CoreLean.expMul 1 B U`
  (`CoreLean.expMul_eq_moveC` in a heavy module, re-proved in place), whose values lie in `G^c` by
  `CoreLean.expMul_mem`.

## References

* Core, `def:current`, `eq:current`, the remark after `def:current`, `lem:current-expansion`.
* [WL], `sec:localisation-expansion`, `lem:tensor-members`.
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

variable {N n : ℕ} [NeZero n] {G : GaugeGroup N} {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℂ E]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-! ### Analyticity -/

section Analytic

variable (a : ℂ) (hG : G.LieInput) {U : E → Config N n} {p₀ : E}

/-- **The curvature of an analytic family of configurations is analytic** (Core, `def:current`(i):
`F(U)_{μν}(x) = a⁻² π Im U(∂p_{μν}(x))`, a rational function of the values of `U`). -/
theorem analyticAt_curv (hU : ∀ μ x, AnalyticAt ℂ (fun p ↦ (U p μ x : Mat)) p₀) :
    AnalyticAt ℂ (fun p ↦ curv a hG (U p)) p₀ := by
  refine analyticAt_pi_iff.2 fun μ ↦ analyticAt_pi_iff.2 fun ν ↦ analyticAt_pi_iff.2 fun x ↦ ?_
  have hp : AnalyticAt ℂ (fun p ↦ (plaq (U p) μ ν x : Mat)) p₀ :=
    RelativeAverage.hol_analyticAt U hU _
  exact (((RelativeAverage.piL hG).analyticAt _).comp
    (SFAnalytic.imW_analyticAt hp)).fun_const_smul

/-- **The current of an analytic family of configurations is analytic** (Core, `def:current`(ii),
`eq:current`: `J(U) = D^*_U F(U)`; the holomorphy in the bond values used in
`lem:current-expansion`), on every lattice and at every complex spacing `a`.  Upstream's
`CoreLean.RetainedVariational.complexCurrent_analyticAt_of_links` is the case of the lattice of a
`SeqDom` at its spacing. -/
theorem analyticAt_current (hU : ∀ μ x, AnalyticAt ℂ (fun p ↦ (U p μ x : Mat)) p₀) :
    AnalyticAt ℂ (fun p ↦ current a hG (U p)) p₀ := by
  have hF := analyticAt_pi_iff.1 (analyticAt_curv a hG hU)
  refine analyticAt_pi_iff.2 fun μ ↦ analyticAt_pi_iff.2 fun x ↦ ?_
  simp only [current, Ds2]
  refine Finset.analyticAt_fun_sum _ fun ν _ ↦ ?_
  by_cases hνμ : ν = μ
  · simpa [hνμ] using analyticAt_const
  simp only [hνμ, ne_eq, not_false_eq_true, ↓reduceIte, Dbw]
  have hFνμ (y : Site n) : AnalyticAt ℂ (fun p ↦ curv a hG (U p) ν μ y) p₀ :=
    analyticAt_pi_iff.1 (analyticAt_pi_iff.1 (hF ν) μ) y
  have hb : AnalyticAt ℂ (fun p ↦ (((U p).val ⟨x, ν, false⟩ : Matˣ) : Mat)) p₀ :=
    RelativeAverage.inv_analyticAt (hU ν (x - unit n ν))
  exact ((SFBounds.Ad_analyticAt hb (hFνμ _)).sub (hFνμ x)).fun_const_smul

/-- **The current of an analytic family of configurations is analytic on a set** where the values
of the configurations are (`analyticAt_current`). -/
theorem analyticOnNhd_current {s : Set E}
    (hU : ∀ μ x, AnalyticOnNhd ℂ (fun p ↦ (U p μ x : Mat)) s) :
    AnalyticOnNhd ℂ (fun p ↦ current a hG (U p)) s :=
  fun p hp ↦ analyticAt_current a hG fun μ x ↦ hU μ x p hp

end Analytic

/-! ### Values in `G^c` and in `𝔤^c` -/

/-- **A configuration with values in `G^c` moved by a form with values in `𝔤^c` has its values in
`G^c`**: `e^{iB(b)}U(b) ∈ G^c` (Core, `def:pair-space`: the configurations `e^{ia₀A'}U`). -/
theorem AverageHolo.moveC_mem_complexified (hG : G.LieInput) {U : Config N n}
    (hU : ∀ μ x, U μ x ∈ G.complexified) {B : Form1 N n} (hB : ∀ μ x, B μ x ∈ G.lieC) (μ : Fin 4)
    (x : Site n) : AverageHolo.moveC U B μ x ∈ G.complexified := by
  have h : AverageHolo.moveC U B = expMul 1 B U := by
    funext ν y
    simp [AverageHolo.moveC, expMul]
  exact h ▸ expMul_mem 1 hG hU hB μ x

/-- **The current of a configuration with values in `G^c` has its values in `𝔤^c`** (Core, the
remark after `def:current`).  Upstream's `CoreLean.current_mem`, without the hypothesis
`N ≠ 0`. -/
theorem current_mem_lieC (a : ℂ) (hG : G.LieInput) {U : Config N n}
    (hU : ∀ μ x, U μ x ∈ G.complexified) (μ : Fin 4) (x : Site n) :
    current a hG U μ x ∈ G.lieC :=
  Ds2_mem a hG hU (fun _ _ _ ↦ (GaugeGroup.lieCSubmodule hG).smul_mem _ (proj_mem hG _)) μ x

end CoreLean
