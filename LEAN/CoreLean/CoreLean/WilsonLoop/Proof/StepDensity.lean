module

public import CoreLean.WilsonLoop.Core.CollectedFamily
public import CoreLean.WilsonLoop.Core.DensityCouplingsScale
public import CoreLean.WilsonLoop.Core.LabelValue
public import CoreLean.WilsonLoop.Core.LocalDensity
public import CoreLean.WilsonLoop.Core.PolarisationConstants
public import CoreLean.WilsonLoop.Core.PolarisationReal
public import CoreLean.WilsonLoop.Core.PreparatoryTests
public import CoreLean.WilsonLoop.Core.StepMoment
public import CoreLean.WilsonLoop.Proof.OperationNumbers
public import CoreLean.WilsonLoop.Proof.RunMarks
public import CoreLean.WilsonLoop.Proof.TermConstants

/-!
# The step and the operation on a density — Core `thm:step-density`, `thm:r-operation`

The Core (`Continuum Limit Drafts/BALABAN_CORE.tex`) builds the densities of the construction by
two operations.  The step (`thm:step-density`) takes a density `ϱ_n` of the order `n` to the
*fresh density* `F_{n+1} T ϱ_n` of the order `n + 1`: the image `T ϱ_n` of `ϱ_n` under the
average, with, in each term, the function under the operation multiplied by
`exp(c_{n+1} A(φ_{n+1}, U_{n+1}))`, where `c_{n+1} = g_n⁻² − g_{n+1}⁻² − β_{n+1} − β^c_{n+1}`
(`eq:coupling-defect`) and `β_{n+1}`, `β^c_{n+1}` are coefficients of the two families of regular
terms `𝐄^{(n+1)}` (`thm:small-field-step`) and `𝐄^{(n+1)}_c` (`thm:collected-step`) which the
step produces.  The operation `𝐑` (`thm:r-operation`) takes the fresh density to a density of the
same order.

Both theorems hold once the *constants of the construction* are chosen (the paragraph after
`def:admissible`: "these numbers can be chosen, in the order in which they are listed, each in a
set which depends on the earlier ones, such that all these statements hold for every `k`, every
torus, and every admissible system of parameters").  This file states them as propositions on the
constants (`RunData.StepDensityHolds`, `RunData.ROperationDensityHolds`), for the run data of the
construction (`RunData`): they are interfaces to the Core's sections "The Step on a Term" and
"The Operation on a Density", and the hypotheses of the induction of `thm:inductive`
(`Proof/HistoryDensityIsDensity.lean`).

## Main definitions

* `DensityConstructionConstants`: the constants of the construction which the statements read.
* `DensityConstants.IsSystemConstants`, `DensityConstants.IsConstructionConstants`: the constants
  of the densities are those of a system of parameters, and those of the constants of the
  construction.
* `DensityConstants.familyCoeff`, `DensityConstants.IsRefCoeff`,
  `DensityCouplings.HasReferenceCoefficients`: the coefficient `β(𝐄)` of a family
  (`def:polarisation`), and coefficients with a reference length (`def:reference-coefficient`).
* `RunData.IsConstructionSetting`: the hypotheses of the two theorems on the group, the system of
  parameters, the torus and the numbers of the run.
* `RunData.IsConstructionSetting.mem_oldComponents_run_iff`: in this setting the operations of
  every run act on the small and old components of the Core, (i)–(v) of `def:treated-components`.
* `Density.IsConstructionDensity`: the hypotheses of `thm:step-density` on `ϱ_n`.
* `DensityConstants.stepFunctional`, `DensityConstants.stepCoeff`, `Density.IsStepFamilies`: the
  step functional of the torus and its coefficient, and the families of regular terms of a step,
  characterised by `eq:step-torus-identity` and `eq:collected-step`; the coefficient of the first
  family is that of the step functional (`Density.IsStepFamilies.familyCoeff_eq`).
* `RunData.IsStepCouplings`: shared data carry the step of `ϱ_n`.
* `RunData.StepDensityHolds`, `RunData.ROperationDensityHolds`: **Core `thm:step-density` and
  `thm:r-operation`(ii)–(v), (vii)**, at given constants of the construction.

## Implementation notes

* **Propositions, not theorems.**  The step statement may fail for the present definition of the
  new terms of a step (`CoreTerm.stepTerm` keeps the action of the old term; ledger #920), so
  neither statement is asserted, and neither is to be discharged by `sorry`.
  They are the statements for the Core's step and operation, to be proved for the constants of the
  construction once these are the Core's.
* **The constants which the statements fix.**  Every constant of the construction which the
  statements read is either in `DensityConstructionConstants` (chosen before the torus and the
  system) or pinned in `RunData.IsConstructionSetting` to the Core's value or condition: the
  numbers of the box (`s = c₉ M^{-10}`, `M₀`, `β = 3/80`; `RunData.HasCoreNumbers`), `a_⋆ ≤ a_∘`
  (`eq:a-star`), the mean transports (ledger #117), the numbers of `thm:minimiser` and of
  `lem:old-tests`, `θ` and `ρ̄` of the collection, `δ̄_j`, the depth and `δ'_j`.  The common radii
  of the boundary and relic terms are those of `thm:step-density`, `θ_i = c_θ g_{i−1} / ε_{i−1}`
  and `𝔡_i = c_h g_{i−1}² / ε_{i−1}`, with `c_θ`, `c_h` of `DensityConstructionConstants`
  (`RunData.IsConstructionSetting.rotationRadius_succ`, `.boundaryFieldRadius_succ`).  Not pinned,
  each a debt: the radii `ρ_i` of the collection (functions of the system, `prop:chain-membership`),
  the width of the operations (the Core takes it from the locality of the fresh density), the factor
  `K_m` beyond `K_m ≥ 1` (ledger #1991), the leastness of the block size `M_c`
  (`eq:layer-condition`), the number `C_* M⁶ C₉` of the coefficients, which is a free number of
  `DensityConstructionConstants`, the log radius `r_G` (any log radius of the group,
  `lem:logarithm`), and the number `c₉` of the box (any admissible one, so that `s = c₉ M^{-10}` is
  pinned only to `0 < s ≤ c_max M^{-10}`).
* **The families of a step are characterised.**  The Core defines `𝐄^{(n+1)}` by `eq:step-family`
  in the torus setting with the trivial data; it is characterised here by its total at the minimal
  configurations, which is the step functional of the torus up to a constant
  (`eq:step-torus-identity`, `torusLevelFunctional`), and so is its coefficient `β(𝐄^{(n+1)})`.
  The second family has the form `eq:collected-step`, `𝐄^{(n+1)}_g + Σ_{m_j = n+1} 𝐄'_j`
  (`CubeSystem.secondFamily`), whose increment `𝖤_c − 𝖤` is not formalised; so the
  characterisation pins `𝐄^{(n+1)}_c` only up to an equal share of any function of the polymers
  (`Density.IsStepFamilies.add_ofPolymer`), and does not determine its coefficient.  The statements
  which read that coefficient take it from the family which the step gives.  Both families are
  real, as in the proof of `thm:inductive` ("Real terms"): the total of the first is the real step
  functional up to a constant, and that of the second is real at the minimal configurations up to
  a constant by a clause of the characterisation (`thm:collected-step`(iii)); so both
  coefficients are real
  (`Density.IsStepFamilies.im_familyCoeff_first`, `Density.IsStepFamilies.im_familyCoeff_second`).
* **The coefficients of the new scale are free.**  The factor `F_{n+1}` compensates exactly the
  term `−(β_{n+1} + β^c_{n+1}) A(φ_{n+1}, U_{n+1})` of the effective action of `F_{n+1} T ϱ_n`, so
  the conclusion of the step holds for all `β_{n+1}`, `β^c_{n+1}`; the Core's requirement that they
  be coefficients with the reference length `ℓ_r` is a hypothesis of the operation and of the next
  step.
* **The spaces are a parameter** `𝒮 ĝ` of the statements, for the spaces of the Core
  (`DensitySpaces.core`, whose sets `𝔓_j` and classes of families are still parameters, ledger
  #89).
* **Not carried**, each a debt: the hypotheses that the measures of `ϱ_n` are free of the
  background up to relic terms and that its `𝐑`-, boundary and relic terms are defined and
  holomorphic on the sets `𝔈_j(X; θρ)` of `prop:chain-membership`; the clauses (i) and (iii)
  (labels, freshness) of the conclusion of the step.  Without them both propositions are stronger
  than the Core's theorems.
* **The step and the operation are ours.**  The step is `Density.step` with the step data of the
  construction (`RunData.stepData`), not the Core's average `T`; the operation is `RunData.next`
  (`Density.rCoreMeanOn` of the integrals over the old fields), which rests on ledger #2520, #2521
  and #2526 and drops the terms without integrals over the old fields (none exist by (i)).
  Its terms are those of `𝐑ϱ` before the exponentiation sums the first class; the conclusions
  `thm:r-operation`(iii), (iv) are about the terms after this sum (`Proof/RunData.lean`,
  implementation notes).

## References

* Core `thm:step-density`, `eq:coupling-defect`, `thm:r-operation`, `def:density`,
  `def:polarisation`, `def:reference-coefficient`, `thm:small-field-step`,
  `eq:step-torus-identity`, `thm:collected-step`, `eq:collected-step`, `def:admissible` and the
  paragraph after it, `sec:labels`, `eq:a-star`, `thm:inductive`.
-/

@[expose] public section

open MeasureTheory Filter

open scoped ENNReal Topology

noncomputable section

namespace CoreLean

namespace WilsonLoop

/-! ### The constants of the construction -/

/-- **The constants of the construction** (Core, the paragraph after `def:admissible`,
`sec:labels`) which the statements on the densities read and which are not those of the system of
parameters: the constants `κ₀`, `E₀`, `ᾱ₀`, `ᾱ₁`, `B₀`, `E^c_0` of the terms (`TermConstants`),
the rate `κ`, the number `b̄` of `thm:step-density` which bounds the change of the couplings, the
number `C_* M⁶ C₉` of the coefficients with a reference length (`def:reference-coefficient`, with
`C_*` of `lem:polarisation-covering` and `C₉` of `prop:polarisation`), the numbers `θ` and
`ρ̄` of the collection (`def:collection`), and the numbers `c_θ`, `c_h` of the common radii of the
boundary and relic terms (`thm:step-density`: "with `c_θ, c_h > 0` fixed in the construction";
its proof: "chosen once after `B₀`, `M`, `κ`, and `A₀`").

The conditions among these constants (`eq:collected-constant`, `κ ≥ κ₃`, …) are not recorded: the
statements which take them are propositions, to be proved for constants chosen with them.  The
other constants of the construction are pinned by `RunData.IsConstructionSetting`, or are a
recorded debt (see the module docstring). -/
structure DensityConstructionConstants where
  /-- The constants of the terms. -/
  terms : TermConstants
  /-- The rate `κ` of the terms. -/
  κ : ℝ
  /-- The number `b̄` of `thm:step-density`: `|g_{j−1}⁻² − g_j⁻²| ≤ b̄`. -/
  bBar : ℝ
  /-- The number `C_* M⁶ C₉` of `def:reference-coefficient`. -/
  refCoeff : ℝ
  /-- The number `θ` of the collection. -/
  θ : ℝ
  /-- The numbers `(ρ̄₀, ρ̄₁, ρ̄₂)` of the collection. -/
  ρbar : ℝ × ℝ × ℝ
  /-- The number `c_θ` of the radii of rotation `θ_i = c_θ g_{i−1} / ε_{i−1}` of
  `thm:step-density`. -/
  cθ : ℝ
  /-- The number `c_h` of the radii of the boundary fields `𝔡_i = c_h g_{i−1}² / ε_{i−1}` of
  `thm:step-density` (not the number `c_h` of `prop:history-regular`). -/
  ch : ℝ

variable {N : ℕ} {C : CubeSystem} {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N]

/-! ### Coefficients with a reference length -/

/-- **The error `C_* M⁶ C₉ E e^{−δ₄ ℓ_r/(4 a_{j+1})}` of a coefficient with the reference length
`ℓ_r`** of a family of the scale `j + 1` with the bound `E` (Core `eq:reference-coefficient`), with
`δ₄ = (4M)⁻¹` (the proof of `lem:polarisation-covering`) and the number `K₉ = C_* M⁶ C₉`; the
reference length is in the units of `a₀`, in which `a_{j+1} = L^{j+1}`. -/
def CubeSystem.refBound (C : CubeSystem) (K₉ Ebound ℓr : ℝ) (j : ℕ) : ℝ :=
  K₉ * Ebound * Real.exp (-(ℓr / (16 * C.M * C.L ^ (j + 1))))

/-- The error of a coefficient is nonnegative for a nonnegative number `K₉` and bound. -/
theorem CubeSystem.refBound_nonneg {K₉ Ebound ℓr : ℝ} {j : ℕ} (hK₀ : 0 ≤ K₉) (hE : 0 ≤ Ebound) :
    0 ≤ C.refBound K₉ Ebound ℓr j := by
  unfold CubeSystem.refBound
  positivity

/-- **The error of a coefficient grows with the number `K₉` and as the reference length
shrinks**, for a nonnegative number `K₉` and bound. -/
theorem CubeSystem.refBound_mono {K₉ K₉' Ebound ℓr ℓr' : ℝ} {j : ℕ} (hK : K₉ ≤ K₉')
    (hℓ : ℓr' ≤ ℓr) (hK₀ : 0 ≤ K₉) (hE : 0 ≤ Ebound) :
    C.refBound K₉ Ebound ℓr j ≤ C.refBound K₉' Ebound ℓr' j := by
  unfold CubeSystem.refBound
  have hpos : 0 < (16 * C.M * C.L ^ (j + 1) : ℝ) := by
    have hL : (0 : ℝ) < C.L := by exact_mod_cast C.toScales.L_pos
    have hM : (0 : ℝ) < C.M := by exact_mod_cast pow_pos C.toScales.L_pos _
    positivity
  have hexp : Real.exp (-(ℓr / (16 * C.M * C.L ^ (j + 1)))) ≤
      Real.exp (-(ℓr' / (16 * C.M * C.L ^ (j + 1)))) :=
    Real.exp_le_exp.2 (neg_le_neg (div_le_div_of_nonneg_right hℓ hpos.le))
  refine (mul_le_mul_of_nonneg_left hexp (mul_nonneg hK₀ hE)).trans ?_
  gcongr

/-- **A number `K₉` whose error bounds a nonnegative number is nonnegative**, for a positive
bound. -/
theorem CubeSystem.nonneg_of_le_refBound {a K₉ Ebound ℓr : ℝ} {j : ℕ}
    (h : a ≤ C.refBound K₉ Ebound ℓr j) (ha : 0 ≤ a) (hE : 0 < Ebound) : 0 ≤ K₉ :=
  nonneg_of_mul_nonneg_left (nonneg_of_mul_nonneg_left (ha.trans h) (Real.exp_pos _)) hE

/-- **A nonnegative number below the error of a coefficient stays below it for a larger number
`K₉` and a shorter reference length**, for a nonnegative bound: either the bound vanishes, and so
does the error, or the number `K₉` is nonnegative (`CubeSystem.refBound_mono`).  This is the form in
which the monotonicity applies to a coefficient (`DensityConstants.IsRefCoeff.mono`), whose number
`K₉` need not be known to be nonnegative. -/
theorem CubeSystem.le_refBound_of_le {a K₉ K₉' Ebound ℓr ℓr' : ℝ} {j : ℕ}
    (h : a ≤ C.refBound K₉ Ebound ℓr j) (ha : 0 ≤ a) (hK : K₉ ≤ K₉') (hℓ : ℓr' ≤ ℓr)
    (hE : 0 ≤ Ebound) : a ≤ C.refBound K₉' Ebound ℓr' j := by
  rcases hE.eq_or_lt with rfl | hE
  · simpa [CubeSystem.refBound] using h
  · exact h.trans (CubeSystem.refBound_mono hK hℓ (C.nonneg_of_le_refBound h ha hE) hE.le)

namespace DensityConstants

/-- **The constants of the densities are those of a system of parameters** `P` (Core,
`def:parameters`, `def:admissible`): the thresholds `ε_j`, `ϑ_j`, the radii `α_{0,j}`, `α_{1,j}`
and the softness `κ_s` of the scales of the system are those of `P`, and the operation of every
order has the depth `N_j` and the thresholds `δ'_j = A₁ ĝ_j (log ĝ_j⁻²)^{p₁}` of the remark after
`def:admissible`, formed with the constants `a` and the reference couplings `ĝ`. -/
structure IsSystemConstants (c : DensityConstants C G) (P : ParameterSystem)
    (a : AdmissibleConstants) (ĝ : ℕ → ℝ) : Prop where
  /-- The thresholds `ε_j` of the system. -/
  ε_eq : ∀ j ≤ C.k, c.ε j = ENNReal.ofReal (P.ε j)
  /-- The thresholds `ϑ_j` of the system. -/
  ϑ_eq : ∀ j ≤ C.k, c.ϑ j = ENNReal.ofReal (P.ϑ j)
  /-- The radii `α_{0,j}` of the system. -/
  α₀_eq : ∀ j ≤ C.k, c.α₀ j = P.α₀ j
  /-- The radii `α_{1,j}` of the system. -/
  α₁_eq : ∀ j ≤ C.k, c.α₁ j = P.α₁ j
  /-- The softness `κ_s` of the system. -/
  κs_eq : c.κs = P.κs
  /-- The depth of the operations (`def:admissible`). -/
  depth_eq : ∀ j, (c.op j).depth = C.depth a ĝ j
  /-- The thresholds `δ'_j` of the operations (`def:admissible`). -/
  δ'_eq : ∀ j, (c.op j).δ' = a.opThreshold ĝ

/-- If the constants of the densities are those of a system of parameters `P`, so are the numbers of
their stages at its couplings, at every order `n ≤ k` (Core, `def:parameters`). -/
theorem IsSystemConstants.hasSystemNumbers {P : ParameterSystem}
    {c : DensityConstants P.toCubeSystem G} {a : AdmissibleConstants} {ĝ : ℕ → ℝ}
    (h : c.IsSystemConstants P a ĝ) {n : ℕ} (hn : n ≤ P.k) :
    (c.stageNumbers P.coupling).HasSystemNumbers n where
  κs_eq := h.κs_eq
  g_eq _ _ := rfl
  ε_eq i hi := h.ε_eq i (hi.trans hn)
  ϑ_eq i hi := h.ϑ_eq i (hi.trans hn)

/-- **The constants of the densities are those of the constants of the construction** `K` at the
reference couplings `ĝ` (Core `sec:labels`, `thm:collected-step`, `def:collection`): the rate
`κ`, the bound `E₀` and the radii `ᾱ₀`, `ᾱ₁` of the regular terms, the bound `B₀` of the boundary
terms, the bounds `ϱ_j = ĝ_j^{κ₀}` of the `𝐑`-terms and `E^c_j = E^c_0 ĝ_j^{κ₀−4}` of the second
family (`TermConstants.Ec`), the numbers `θ`, `ρ̄` of the collection, and the numbers `c_θ`, `c_h`
of the common radii of the boundary and relic terms (`thm:step-density`,
`DensityConstants.rotationRadius`, `DensityConstants.boundaryFieldRadius`).  For the run data of a
family with the bounds of `K.terms` this is
`ParameterConstants.RunFamily.HasTermBounds.isConstructionConstants`. -/
structure IsConstructionConstants (c : DensityConstants C G) (K : DensityConstructionConstants)
    (ĝ : ℕ → ℝ) : Prop where
  /-- The rate `κ`. -/
  κ_eq : c.κ = K.κ
  /-- The bound `E₀`. -/
  E₀_eq : c.E₀ = K.terms.E₀
  /-- The radius `ᾱ₀`. -/
  ᾱ₀_eq : c.ᾱ₀ = K.terms.ᾱ₀
  /-- The radius `ᾱ₁`. -/
  ᾱ₁_eq : c.ᾱ₁ = K.terms.ᾱ₁
  /-- The bound `B₀`. -/
  B₀_eq : c.B₀ = K.terms.B₀
  /-- `ϱ_j = ĝ_j^{κ₀}`. -/
  ϱ_eq : ∀ j ≤ C.k, c.ϱ j = ĝ j ^ K.terms.κ₀
  /-- `E^c_j = E^c_0 ĝ_j^{κ₀−4}`. -/
  Ec_eq : ∀ j ≤ C.k, c.Ec j = K.terms.Ec (ĝ j)
  /-- The number `θ` of the collection. -/
  θ_eq : c.collection.θ = K.θ
  /-- The numbers `ρ̄` of the collection. -/
  ρbar_eq : (c.collection.ρbar₀, c.collection.ρbar₁, c.collection.ρbar₂) = K.ρbar

/-- **The coefficient `β(𝐄)` of a family of regular terms of the scale `j + 1`** (Core
`def:polarisation`, `eq:coefficient`), at the numbers of `c`: the coefficient
`RegularFamily.minimalCoeff` of the total of the family at the minimal configurations
`U_{j+1}(e^{iB})` of the torus sequence, with the numbers of `thm:minimiser` of `c`, the block size
`M_c` of its minimal sequences and the separation `R₂`, at the spacing `a₀`. -/
def familyCoeff (c : DensityConstants C G) {j : ℕ} (hj : j + 1 ≤ C.k)
    (E : RegularFamily N (C.pi (j + 1) hj) (C.cells (j + 1) hj)) : ℂ :=
  haveI : NeZero c.minimiser.R₂ := ⟨c.minimiser.R₂_pos.ne'⟩
  E.minimalCoeff c.hr c.hG C.toScales c.eMc c.heMc c.minimiser.R₂ c.a₀v c.a₁v j hj
    (C.spacing 0 : ℂ)

/-- **`b` is a coefficient of the family `𝐄` of the scale `j + 1` with the reference length `ℓ_r`**
(Core `def:reference-coefficient`, `eq:reference-coefficient`), for a family with the bound `E`:
`|b − β(𝐄)| ≤ C_* M⁶ C₉ E e^{−δ₄ ℓ_r/(4 a_{j+1})}` (`CubeSystem.refBound`), with the number
`K₉ = C_* M⁶ C₉`. -/
def IsRefCoeff (c : DensityConstants C G) (K₉ ℓr : ℝ) {j : ℕ} (hj : j + 1 ≤ C.k)
    (E : RegularFamily N (C.pi (j + 1) hj) (C.cells (j + 1) hj)) (Ebound b : ℝ) : Prop :=
  ‖(b : ℂ) - c.familyCoeff hj E‖ ≤ C.refBound K₉ Ebound ℓr j

/-- **The step functional of the torus** of the scale `n + 1` (Core `eq:step-torus-identity`):
`B ↦ log` of the right side of the identity at the data `e^{iB}` (`torusLevelFunctional`), on the
torus of the cube system with the numbers of `thm:minimiser` of `c`, the block size `M_c` and the
separation `R₂` of its minimal sequences, for the couplings `g` and the coefficients `β` of the
steps `1, …, n` and the cut-offs `1[g_j ‖A(b)‖ < ϑ_j]` of the thresholds `ϑ_j` of `c`
(`ZeroCouplingSetting.stepCutoff`).  The total of the family `𝐄^{(n+1)}` at `U_{n+1}(e^{iB})` is
this function up to a constant. -/
def stepFunctional (c : DensityConstants C G) (g β : ℕ → ℝ) (n : ℕ) (hn : n + 1 ≤ C.k)
    (B : Fin 4 × Site (C.toScales.cellNum (n + 1)) → GaugeGroup.LieSpace c.hG) : ℝ :=
  haveI : NeZero c.minimiser.R₂ := ⟨c.minimiser.R₂_pos.ne'⟩
  torusLevelFunctional c.hr c.hG C.toScales c.eMc c.heMc c.minimiser.R₂ c.a₀v c.a₁v n hn g β
    (ZeroCouplingSetting.stepCutoff fun j ↦ (c.ϑ j).toReal) (GField.expChart B)

/-- **The step functional of the scale `n + 1` reads the couplings `g_0, …, g_n` and the
coefficients `β_1, …, β_n` only**, not `β_0` (`torusLevelFunctional_congr`). -/
theorem stepFunctional_congr (c : DensityConstants C G) {g g' β β' : ℕ → ℝ} {n : ℕ}
    (hn : n + 1 ≤ C.k) (hg : ∀ i ≤ n, g i = g' i) (hβ : ∀ i < n, β (i + 1) = β' (i + 1)) :
    c.stepFunctional g β n hn = c.stepFunctional g' β' n hn := by
  have : NeZero c.minimiser.R₂ := ⟨c.minimiser.R₂_pos.ne'⟩
  funext B
  simp only [stepFunctional]
  rw [torusLevelFunctional_congr _ _ _ _ _ _ _ _ _ _ hg hβ fun _ _ ↦ rfl]

/-- **The coefficient of the step functional** of the scale `n + 1` (Core `def:polarisation`,
`eq:coefficient`): `β` of `B ↦ F_{n+1}(e^{iB})` (`stepFunctional`), with the couplings `g` and the
coefficients `β` of the steps `1, …, n`.  It is the coefficient `β(𝐄^{(n+1)})` of the first family
of the step (`Density.IsStepFamilies.familyCoeff_eq`). -/
def stepCoeff (c : DensityConstants C G) (g β : ℕ → ℝ) (n : ℕ) (hn : n + 1 ≤ C.k) : ℂ :=
  polarisationBeta (d := 2) fun B ↦ (c.stepFunctional g β n hn B : ℂ)

/-- The first-family clause alone determines its coefficient (Core `def:polarisation`,
`eq:step-torus-identity`, [WL] `eq:beta-definition`). The germ may differ by a constant. -/
theorem familyCoeff_eq_stepCoeff_of_torusTotal_eq (c : DensityConstants C G) {n : ℕ}
    {hk : n + 1 ≤ C.k} {E : RegularFamily N (C.pi (n + 1) hk) (C.cells (n + 1) hk)}
    {g β : ℕ → ℝ}
    (h : ∃ a : ℂ, E.torusTotal (C.spacing 0 : ℂ) c.hG
      (torusMovedMinimiser c.hr c.hG C.toScales c.eMc c.heMc c.minimiser.R₂ c.a₀v c.a₁v n hk)
        =ᶠ[𝓝 0] fun B ↦ (c.stepFunctional g β n hk B : ℂ) + a) :
    c.familyCoeff hk E = c.stepCoeff g β n hk := by
  obtain ⟨a, ha⟩ := h
  exact (polarisationBeta_congr (d := 2) ha).trans
    (polarisationBeta_add_const (d := 2) (fun B ↦ (c.stepFunctional g β n hk B : ℂ)) a)

/-- The coefficient of the step functional reads the couplings `g_0, …, g_n` and the coefficients
`β_1, …, β_n` only, not `β_0` (`stepFunctional_congr`). -/
theorem stepCoeff_congr (c : DensityConstants C G) {g g' β β' : ℕ → ℝ} {n : ℕ}
    (hn : n + 1 ≤ C.k) (hg : ∀ i ≤ n, g i = g' i) (hβ : ∀ i < n, β (i + 1) = β' (i + 1)) :
    c.stepCoeff g β n hn = c.stepCoeff g' β' n hn := by
  rw [stepCoeff, stepCoeff, c.stepFunctional_congr hn hg hβ]

/-- **A coefficient with a reference length is one with a larger number and a shorter reference
length**, for a nonnegative bound. -/
theorem IsRefCoeff.mono {c : DensityConstants C G} {K₉ K₉' ℓr ℓr' : ℝ} {j : ℕ}
    {hj : j + 1 ≤ C.k} {E : RegularFamily N (C.pi (j + 1) hj) (C.cells (j + 1) hj)}
    {Ebound b : ℝ} (h : c.IsRefCoeff K₉ ℓr hj E Ebound b) (hK : K₉ ≤ K₉') (hℓ : ℓr' ≤ ℓr)
    (hE : 0 ≤ Ebound) : c.IsRefCoeff K₉' ℓr' hj E Ebound b :=
  CubeSystem.le_refBound_of_le h (norm_nonneg _) hK hℓ hE

/-- **The real part of a real coefficient `β(𝐄)` is a coefficient of `𝐄` with every reference
length** (Core, the remark after `def:reference-coefficient`: "for a real moment, every real number
within … of `β(𝐄)`, the moment itself among them, is a coefficient"), for a nonnegative number `K₉`
and bound: its distance from `β(𝐄)` is `0`. -/
theorem isRefCoeff_re_familyCoeff {c : DensityConstants C G} {K₉ ℓr : ℝ} {j : ℕ}
    {hj : j + 1 ≤ C.k} {E : RegularFamily N (C.pi (j + 1) hj) (C.cells (j + 1) hj)} {Ebound : ℝ}
    (h : (c.familyCoeff hj E).im = 0) (hK₀ : 0 ≤ K₉) (hE : 0 ≤ Ebound) :
    c.IsRefCoeff K₉ ℓr hj E Ebound (c.familyCoeff hj E).re := by
  have : ((c.familyCoeff hj E).re : ℂ) = c.familyCoeff hj E := Complex.ext rfl (by simp [h])
  rw [IsRefCoeff, this, sub_self, norm_zero]
  exact CubeSystem.refBound_nonneg hK₀ hE

end DensityConstants

namespace DensityCouplings

/-- **The coefficients are coefficients of the families with the reference length `ℓ_r`** at the
scales `1 ≤ j ≤ n` (Core `def:reference-coefficient`): `β_j` is a coefficient of the first family
`𝐄^{(j)}` with the bound `E₀`, and `β^c_j` one of the second family `𝐄^{(j)}_c` with the bound
`E^c_j` (`DensityConstants.IsRefCoeff`). -/
structure HasReferenceCoefficients (D : DensityCouplings N C) (c : DensityConstants C G)
    (K₉ ℓr : ℝ) (n : ℕ) : Prop where
  /-- `β_j` is a coefficient of `𝐄^{(j)}`. -/
  β_le : ∀ j (hj : j + 1 ≤ C.k), j + 1 ≤ n →
    c.IsRefCoeff K₉ ℓr hj (D.E (j + 1) hj) c.E₀ (D.β (j + 1))
  /-- `β^c_j` is a coefficient of `𝐄^{(j)}_c` with the bound `E^c_j`. -/
  βc_le : ∀ j (hj : j + 1 ≤ C.k), j + 1 ≤ n →
    c.IsRefCoeff K₉ ℓr hj (D.Ec (j + 1) hj) (c.Ec (j + 1)) (D.βc (j + 1))

/-- Coefficients with a reference length up to the scale `n` are so up to every lower scale. -/
theorem HasReferenceCoefficients.mono {D : DensityCouplings N C} {c : DensityConstants C G}
    {K₉ ℓr : ℝ} {n m : ℕ} (h : D.HasReferenceCoefficients c K₉ ℓr n) (hm : m ≤ n) :
    D.HasReferenceCoefficients c K₉ ℓr m :=
  ⟨fun j hj hjm ↦ h.β_le j hj (hjm.trans hm), fun j hj hjm ↦ h.βc_le j hj (hjm.trans hm)⟩

/-- Coefficients with a reference length up to the scale `n` are so for shared data which agree
with them up to `n`. -/
theorem HasReferenceCoefficients.of_eqUpTo {D D' : DensityCouplings N C} {c : DensityConstants C G}
    {K₉ ℓr : ℝ} {n : ℕ} (h : D.HasReferenceCoefficients c K₉ ℓr n) (hD : D.EqUpTo D' n) :
    D'.HasReferenceCoefficients c K₉ ℓr n :=
  ⟨fun j hj hjn ↦ hD.E_eq _ hj hjn ▸ hD.β_eq _ hjn ▸ h.β_le j hj hjn,
    fun j hj hjn ↦ hD.Ec_eq _ hj hjn ▸ hD.βc_eq _ hjn ▸ h.βc_le j hj hjn⟩

/-- **The coefficients of a new scale extend coefficients with a reference length** (Core
`thm:inductive`, `def:reference-coefficient`): if `D` has coefficients with the reference length
`ℓ_r` up to the scale `n`, and `b`, `bc` are coefficients with `ℓ_r` of the families `E`, `Ec` of
the scale `n + 1`, with the bounds `E₀` and `E^c_{n+1}`, then `D` with these data at the scale
`n + 1` (`DensityCouplings.updateScale`) has coefficients with `ℓ_r` up to the scale `n + 1`. -/
theorem HasReferenceCoefficients.updateScale {D : DensityCouplings N C} {c : DensityConstants C G}
    {K₉ ℓr : ℝ} {n : ℕ} (h : D.HasReferenceCoefficients c K₉ ℓr n) (hk : n + 1 ≤ C.k)
    {E Ec : RegularFamily N (C.pi (n + 1) hk) (C.cells (n + 1) hk)} {b bc : ℝ}
    (hb : c.IsRefCoeff K₉ ℓr hk E c.E₀ b) (hbc : c.IsRefCoeff K₉ ℓr hk Ec (c.Ec (n + 1)) bc) :
    (D.updateScale hk E Ec b bc).HasReferenceCoefficients c K₉ ℓr (n + 1) := by
  have h' := h.of_eqUpTo (D.eqUpTo_updateScale hk E Ec b bc n.lt_succ_self).symm
  refine ⟨fun j hj hjn ↦ ?_, fun j hj hjn ↦ ?_⟩ <;>
    obtain hjn | rfl : j + 1 ≤ n ∨ j = n := by omega
  · exact h'.β_le j hj hjn
  · simpa using hb
  · exact h'.βc_le j hj hjn
  · simpa using hbc

end DensityCouplings

/-! ### The setting of the construction -/

/-- **The torus is large for the construction** (Core `thm:step-density`, `thm:r-operation`), for
the numbers of the operation of the run of a tube: `20 M a_k < ℓ_𝕋` and `516 M R_i a_i ≤ ℓ_𝕋`. -/
theorem ParameterConstants.TubeSetting.IsOperationNumbers.isConstructionTorus {L : ℕ}
    {PC : ParameterConstants L} {S : PC.TubeSetting} {𝔇 : RunData S.cubeSystem G}
    (h : S.IsOperationNumbers 𝔇) : S.cubeSystem.IsConstructionTorus where
  twenty_mul_lt_size := by simpa [mul_assoc, S.cubeSystem_L] using h.twenty_mul_lt_size
  le_size i hi := by simpa [mul_assoc, S.cubeSystem_L] using h.fiveHundredSixteen_mul_le_size i hi

namespace RunData

/-- **The setting of the statements on the densities** (Core `thm:step-density`,
`thm:r-operation`, `thm:inductive`), for the run data `𝔇`, the constants of the construction `K`,
the constants `a` of `def:admissible`, the system of parameters `P` and the reference couplings
`ĝ`: `𝔤` is simple, `P` is a system on the cube system of the run and admissible, `L ≥ 49`, the
torus is large for the construction, and the numbers of the run are the Core's: the constants of
the densities are those of the system and of `K`, the numbers of `thm:minimiser` have its
conclusion and `O` are numbers of `lem:old-tests` for them, the tests use the mean transports
(ledger #117), the numbers of the box are the Core's (`s = c₉ M^{-10}`, `M₀`, `β = 3/80`;
`HasCoreNumbers`), `a_⋆` and the thresholds `δ'_j` are below a number `c_sc` of
`lem:stage-coordinates` (`eq:a-star`), `K_m ≥ 1`, and `δ̄_j` are the constants of
`prop:history-regular`.  What is not pinned is listed in the module docstring. -/
structure IsConstructionSetting (𝔇 : RunData C G) (K : DensityConstructionConstants)
    (a : AdmissibleConstants) (P : ParameterSystem) (ĝ : ℕ → ℝ) : Prop where
  /-- `𝔤` is simple. -/
  isSimple : G.IsSimple
  /-- The system of parameters is one on the cube system `C`. -/
  toCubeSystem_eq : P.toCubeSystem = C
  /-- The system of parameters is admissible. -/
  isAdmissible : P.IsAdmissible a ĝ
  /-- `L ≥ 49`. -/
  fortyNine_le_L : 49 ≤ C.L
  /-- The torus is large for the construction. -/
  isConstructionTorus : C.IsConstructionTorus
  /-- The constants of the densities are those of the system. -/
  isSystemConstants : 𝔇.c.IsSystemConstants P a ĝ
  /-- The constants of the densities are those of the construction. -/
  isConstructionConstants : 𝔇.c.IsConstructionConstants K ĝ
  /-- The radii of rotation and of the boundary fields are those of `thm:step-density`:
  `θ_{i+1} = c_θ g_i / ε_i`, `𝔡_{i+1} = c_h g_i² / ε_i` with the couplings of the system. -/
  hasCouplingRadii : 𝔇.c.HasCouplingRadii K.cθ K.ch P.coupling
  /-- The numbers of `thm:minimiser` have its conclusion. -/
  isMinimalOrbit : 𝔇.c.minimiser.IsMinimalOrbit 𝔇.c.hr 𝔇.c.hG
  /-- `O` are numbers of `lem:old-tests`. -/
  isOldTestsConstants : 𝔇.c.minimiser.IsOldTestsConstants 𝔇.c.hr 𝔇.c.hG 𝔇.c.eMc 𝔇.O
  /-- The tests use the mean transports. -/
  usesMeanTransports : 𝔇.c.historyTests.UsesMeanTransports
  /-- The Core's numbers of the box: `s = c₉ M^{-10}`, `M₀` and `β = 3/80`. -/
  hasCoreNumbers : 𝔇.HasCoreNumbers
  /-- `a_⋆` and the thresholds `δ'_j` are below a number `c_sc` of `lem:stage-coordinates`
  (`eq:a-star`). -/
  exists_isStageConstant : ∃ c₀, 𝔇.c.minimiser.IsStageConstant 𝔇.c.hr 𝔇.c.hG c₀ ∧
    ∀ n ≤ C.k, 𝔇.c.minimiser.IsStageNumbers 𝔇.c.hr 𝔇.c.hG 𝔇.c.eMc c₀
      (𝔇.c.stageNumbers P.coupling) (𝔇.op n) n
  /-- `K_m ≥ 1`. -/
  one_le_Km : 1 ≤ 𝔇.Km
  /-- `δ̄_j` are the constants of `prop:history-regular`. -/
  δ_eq : ∀ j, 𝔇.δ j = a.cascadeThreshold C.L ĝ j

/-- **The orders `h = n - N(n)` of the operations do not decrease** in the setting of the
construction (the remark after Core `def:admissible`; `ParameterSystem.IsAdmissible.depth_le_add`),
at the orders at which some component can be small and old, for `γ ≤ e^{-1/2}` ("`γ` small"). -/
theorem IsConstructionSetting.oldOrder_mono {𝔇 : RunData C G} {K : DensityConstructionConstants}
    {a : AdmissibleConstants} {P : ParameterSystem} {ĝ : ℕ → ℝ}
    (h : 𝔇.IsConstructionSetting K a P ĝ) (hγ : a.γ ≤ Real.exp (-(1 / 2))) {j j' : ℕ}
    (hjj' : j ≤ j') (hj' : j' ≤ C.k) (hj : (𝔇.op j).IsActive C j) :
    (𝔇.op j).oldOrder j ≤ (𝔇.op j').oldOrder j' := by
  have hdepth : ∀ i, (𝔇.op i).depth = C.depth a ĝ i := h.isSystemConstants.depth_eq
  have hle := hj.depth_lt
  have hadm := h.isAdmissible
  obtain rfl := h.toCubeSystem_eq
  have := hadm.depth_le_add hγ hj.isDepthStart hjj' hj'
  rw [← hdepth, ← hdepth] at this
  unfold OperationParams.oldOrder
  omega

/-- **The components on which the operations of a run act are the small and old components of the
Core**, (i)–(v) of `def:treated-components`, in the setting of the construction, for `γ ≤ e^{-1/2}`
("`γ` small") and for the run from any density `ϱ₀` with any coefficients
(`RunData.mem_oldComponents_run_iff`). -/
theorem IsConstructionSetting.mem_oldComponents_run_iff {𝔇 : RunData C G}
    {K : DensityConstructionConstants} {a : AdmissibleConstants} {P : ParameterSystem}
    {ĝ : ℕ → ℝ} (h : 𝔇.IsConstructionSetting K a P ĝ) (hγ : a.γ ≤ Real.exp (-(1 / 2)))
    {ϱ₀ : Density C G 0} (f₀ : ∀ i, (ϱ₀.term i).ComponentForm) (b : ℕ → ℝ) {n : ℕ}
    (hn : n + 1 ≤ C.k) (b' : ℝ)
    (i : (𝔇.fresh (𝔇.runForm f₀ b n (Nat.le_of_succ_le hn)) hn b').Index)
    {X : Finset (C.pi (n + 1) hn).Idx} :
    X ∈ 𝔇.oldComponents (𝔇.runForm f₀ b n (Nat.le_of_succ_le hn)) hn
        (𝔇.runMarks f₀ b n (Nat.le_of_succ_le hn)) b' i ↔
      ((𝔇.fresh (𝔇.runForm f₀ b n (Nat.le_of_succ_le hn)) hn b').term i).label.IsSmallOld
          (𝔇.op (n + 1)).toOperationParams X ∧
        ∀ j (hj : j ≤ C.k), (𝔇.op (n + 1)).oldOrder (n + 1) ≤ j → j < n + 1 →
          ∀ Y ∈ Cubes.touchComponents (C.remainingCubes .historyMark
              (𝔇.freshMarks (𝔇.runForm f₀ b n (Nat.le_of_succ_le hn)) hn
                (𝔇.runMarks f₀ b n (Nat.le_of_succ_le hn)) b' i) j hj),
            ¬(C.r j hj).unionSites Y ⊆ (C.pi (n + 1) hn).unionSites X :=
  𝔇.mem_oldComponents_run_iff f₀ b hn
    (fun _ _ hj hact ↦ h.oldOrder_mono hγ (hj.trans n.le_succ) hn hact) b' i

/-- **The radii of rotation are those of `thm:step-density`** in the setting of the construction:
`θ_{i+1} = c_θ g_i / ε_i` for `i ≤ k`, with the couplings and the thresholds of the system of
parameters and the number `c_θ` of the constants of the construction. -/
theorem IsConstructionSetting.rotationRadius_succ {𝔇 : RunData C G}
    {K : DensityConstructionConstants} {a : AdmissibleConstants} {P : ParameterSystem}
    {ĝ : ℕ → ℝ} (h : 𝔇.IsConstructionSetting K a P ĝ) {i : ℕ} (hi : i ≤ C.k) :
    𝔇.c.rotationRadius (i + 1) = K.cθ * P.coupling i / P.ε i := by
  have hε := h.isSystemConstants.ε_eq i hi
  obtain rfl := h.toCubeSystem_eq
  rw [h.hasCouplingRadii.rotationRadius_succ, hε, ENNReal.toReal_ofReal (P.ε_pos i hi).le]

/-- **The radii of the boundary fields are those of `thm:step-density`** in the setting of the
construction: `𝔡_{i+1} = c_h g_i² / ε_i` for `i ≤ k`, with the couplings and the thresholds of the
system of parameters and the number `c_h` of the constants of the construction. -/
theorem IsConstructionSetting.boundaryFieldRadius_succ {𝔇 : RunData C G}
    {K : DensityConstructionConstants} {a : AdmissibleConstants} {P : ParameterSystem}
    {ĝ : ℕ → ℝ} (h : 𝔇.IsConstructionSetting K a P ĝ) {i : ℕ} (hi : i ≤ C.k) :
    𝔇.c.boundaryFieldRadius (i + 1) = K.ch * P.coupling i ^ 2 / P.ε i := by
  have hε := h.isSystemConstants.ε_eq i hi
  obtain rfl := h.toCubeSystem_eq
  rw [h.hasCouplingRadii.boundaryFieldRadius_succ, hε, ENNReal.toReal_ofReal (P.ε_pos i hi).le]

end RunData

/-! ### The step on a density -/

namespace Density

variable {n : ℕ}

/-- **The hypotheses of `thm:step-density` on the density `ϱ_n`**, read with the shared data `D₀`:
`ϱ_n` with `D₀` is a density of the order `n` with the constants `c` and the spaces `S`, whose
coefficients are coefficients of their families with the reference length `ℓ_r`
(`def:reference-coefficient`), whose boundary terms are countable and whose labels have confined
relic regions; the couplings of `ϱ_n` and of `D₀` are those of the system `P`, and they change by
at most `b̄` from a scale to the next.  The terms of `ϱ_n` do not read the shared data; the step
reads the couplings of `ϱ_n` itself (the stage numbers of the operation).

Not carried (a recorded debt): that the measures of `ϱ_n` are free of the background up to relic
terms, and that its `𝐑`-, boundary and relic terms are defined and holomorphic on the sets
`𝔈_j(X; θρ)` of `prop:chain-membership`. -/
structure IsConstructionDensity (c : DensityConstants C G) (S : DensitySpaces N C)
    (K : DensityConstructionConstants) (P : ParameterSystem) (ℓr : ℝ) (D₀ : DensityCouplings N C)
    (ϱ : Density C G n) : Prop where
  /-- `ϱ_n` with the shared data `D₀` is a density of the order `n`. -/
  isDensity : (ϱ.withCouplings D₀).IsDensity c S
  /-- The coefficients are coefficients of their families with the reference length `ℓ_r`. -/
  hasReferenceCoefficients : D₀.HasReferenceCoefficients c K.refCoeff ℓr n
  /-- The boundary terms are countable. -/
  hasCountableBoundaryTerms : ϱ.HasCountableBoundaryTerms
  /-- The labels have confined relic regions. -/
  confinedRelics : ∀ i, (ϱ.term i).label.ConfinedRelics
  /-- The couplings of `ϱ_n` are those of the system. -/
  couplings_coupling_eq : ϱ.couplings.coupling = P.coupling
  /-- The couplings of `D₀` are those of the system. -/
  coupling_eq : D₀.coupling = P.coupling
  /-- `|g_{j−1}⁻² − g_j⁻²| ≤ b̄` for `1 ≤ j ≤ n`. -/
  abs_sub_le : ∀ j, 1 ≤ j → j ≤ n →
    |P.coupling (j - 1) ^ (-2 : ℤ) - P.coupling j ^ (-2 : ℤ)| ≤ K.bBar

/-- **The families of regular terms of the step of `ϱ_n`** (Core `thm:step-density`: "let
`𝐄^{(n+1)}` be the family of `thm:small-field-step` for the regular terms of `ϱ_n`, let
`𝐄^{(n+1)}_c` be the family of `thm:collected-step` for the terms of `ϱ_n`"), with the constants
`c` and the shared data `D₀` of `ϱ_n`:

* the total of `𝐄^{(n+1)}` at the minimal configurations `U_{n+1}(e^{iB})` is, near `B = 0`, the
  step functional of the torus with the couplings and the coefficients `β_1, …, β_n` of `D₀`, up
  to a constant (`thm:small-field-step`(iii), `eq:step-torus-identity`); so the coefficient
  `β(𝐄^{(n+1)})` is that of the step functional;
* `𝐄^{(n+1)}_c` has the form `eq:collected-step`: an increment of the fluctuation integral,
  divided equally among the points, plus the collected families of the `𝐑`-terms of the scales
  `j` with `m_j = n + 1`, for the radii of the collection of `c` and the families of `𝐑`-terms of
  every term of `ϱ_n` (the Core takes them the same for all labels);
* `𝐄^{(n+1)}_c` is real up to a constant: its total `s(B)` at the minimal configurations
  `U_{n+1}(e^{iB})` has `s(B) − s(0)` real for the real `B` near `0` (`thm:collected-step`(iii),
  "Reality"; the remark after `def:polarisation`).  The pairs of the minimal configurations of
  small real data are real pairs in the domains of the terms (`lem:minimal-sums`(i), (ii)), and
  the proof of `thm:inductive` ("Real terms") takes the real version
  `F_r(q) = ½(F(q) + conj F(q̄))` of every new term, which is real at the real pairs; so the
  hypotheses of `thm:collected-step`(iii) hold at every order.  Hence `β(𝐄^{(n+1)}_c)` is real
  (`im_familyCoeff_second`), as the remark after `def:reference-coefficient` needs for its real part
  to be a coefficient (`isRefCoeff_re_second`).

The Core defines `𝐄^{(n+1)}` by `eq:step-family` and the increment `𝖤_c − 𝖤` of
`eq:collected-step` from the fluctuation integral with the potentials of the second families;
neither is formalised, so the families are characterised by these identities. -/
structure IsStepFamilies (c : DensityConstants C G) (ϱ : Density C G n)
    (D₀ : DensityCouplings N C) (hk : n < C.k)
    (E Ec : RegularFamily N (C.pi (n + 1) hk) (C.cells (n + 1) hk)) : Prop where
  /-- `eq:step-torus-identity`: the total of `𝐄^{(n+1)}` is the step functional up to a
  constant. -/
  torusTotal_eq : ∃ a : ℂ,
    (haveI : NeZero c.minimiser.R₂ := ⟨c.minimiser.R₂_pos.ne'⟩
     E.torusTotal (C.spacing 0 : ℂ) c.hG
      (torusMovedMinimiser c.hr c.hG C.toScales c.eMc c.heMc c.minimiser.R₂ c.a₀v c.a₁v n hk))
      =ᶠ[𝓝 0] fun B ↦ (c.stepFunctional D₀.coupling D₀.β n hk B : ℂ) + a
  /-- `eq:collected-step`: `𝐄^{(n+1)}_c` is the second family of the step. -/
  secondFamily_eq : ∀ i, ∃ inc, Ec = CubeSystem.secondFamily c.collection (ϱ.term i).action.R hk inc
  /-- `thm:collected-step`(iii), with the proof of `thm:inductive` ("Real terms"): the total of
  `𝐄^{(n+1)}_c` at the minimal configurations of real data near `0` is real up to a constant. -/
  secondTotal_real : ∃ a : ℂ, ∀ᶠ B in 𝓝 0,
    (haveI : NeZero c.minimiser.R₂ := ⟨c.minimiser.R₂_pos.ne'⟩
     Ec.torusTotal (C.spacing 0 : ℂ) c.hG
      (torusMovedMinimiser c.hr c.hG C.toScales c.eMc c.heMc c.minimiser.R₂ c.a₀v c.a₁v n hk)
      B - a).im = 0

namespace IsStepFamilies

variable {c : DensityConstants C G} {ϱ : Density C G n} {D₀ D₁ : DensityCouplings N C}
  {hk : n < C.k} {E Ec : RegularFamily N (C.pi (n + 1) hk) (C.cells (n + 1) hk)}

/-- **The coefficient of the first family of the step is that of the step functional**
(Core `def:polarisation`, `eq:step-torus-identity`): the polarisation reads the germ of the total
at `0`, and does not see the constant. -/
theorem familyCoeff_eq (h : ϱ.IsStepFamilies c D₀ hk E Ec) :
    c.familyCoeff hk E = c.stepCoeff D₀.coupling D₀.β n hk :=
  c.familyCoeff_eq_stepCoeff_of_torusTotal_eq h.torusTotal_eq

/-- **A number is a coefficient of the first family of the step exactly when it is close to the
coefficient of the step functional** (`familyCoeff_eq`). -/
theorem isRefCoeff_iff (h : ϱ.IsStepFamilies c D₀ hk E Ec) {K₉ ℓr Ebound b : ℝ} :
    c.IsRefCoeff K₉ ℓr hk E Ebound b ↔
      ‖(b : ℂ) - c.stepCoeff D₀.coupling D₀.β n hk‖ ≤ C.refBound K₉ Ebound ℓr n := by
  rw [DensityConstants.IsRefCoeff, h.familyCoeff_eq]

/-- **The coefficient of the first family of the step is real**: it is the coefficient of the real
step functional (`familyCoeff_eq`, `im_polarisationBeta_ofReal`). -/
theorem im_familyCoeff_first (h : ϱ.IsStepFamilies c D₀ hk E Ec) : (c.familyCoeff hk E).im = 0 := by
  rw [h.familyCoeff_eq, DensityConstants.stepCoeff]
  exact im_polarisationBeta_ofReal _

/-- **The coefficient of the second family of the step is real** (Core, the proof of
`thm:inductive`, "Real terms": "Theorems `small-field-step`(iv) and `collected-step`(iii) now give
real moments"): its total at the minimal configurations is real near `0` up to a constant
(`secondTotal_real`), which the coefficient does not see (`polarisationBeta_add_const`,
`im_polarisationBeta_eq_zero`). -/
theorem im_familyCoeff_second (h : ϱ.IsStepFamilies c D₀ hk E Ec) :
    (c.familyCoeff hk Ec).im = 0 := by
  obtain ⟨a, ha⟩ := h.secondTotal_real
  rw [DensityConstants.familyCoeff, RegularFamily.minimalCoeff, RegularFamily.torusMoment,
    ← polarisationBeta_add_const _ (-a)]
  exact im_polarisationBeta_eq_zero (ha.mono fun B hB ↦ by rwa [← sub_eq_add_neg])

/-- **The real part of the coefficient of the second family of the step is a coefficient of it with
every reference length** (Core, the remark after `def:reference-coefficient`), for a nonnegative
number `K₉` and bound. -/
theorem isRefCoeff_re_second (h : ϱ.IsStepFamilies c D₀ hk E Ec) {K₉ ℓr Ebound : ℝ}
    (hK₀ : 0 ≤ K₉) (hE : 0 ≤ Ebound) :
    c.IsRefCoeff K₉ ℓr hk Ec Ebound (c.familyCoeff hk Ec).re :=
  DensityConstants.isRefCoeff_re_familyCoeff h.im_familyCoeff_second hK₀ hE

/-- **The families of the step of `ϱ_n` are so for all shared data which agree up to the scale
`n`**: the characterisation reads the couplings and the coefficients `β_1, …, β_n` only. -/
theorem of_eqUpTo (h : ϱ.IsStepFamilies c D₀ hk E Ec) (hD : D₀.EqUpTo D₁ n) :
    ϱ.IsStepFamilies c D₁ hk E Ec where
  torusTotal_eq := by
    rw [← c.stepFunctional_congr hk (fun i _ ↦ congrFun hD.coupling_eq i)
      fun i hi ↦ hD.β_eq (i + 1) hi]
    exact h.torusTotal_eq
  secondFamily_eq := h.secondFamily_eq
  secondTotal_real := h.secondTotal_real

/-- **The characterisation does not pin the increment of the second family**: an equal share of
any real function of the polymers can be added to `𝐄^{(n+1)}_c`.  So the coefficient of the second
family is not determined by `IsStepFamilies`, and a statement about it must be about the family
which the step gives, not about every family with this characterisation. -/
theorem add_ofPolymer (h : ϱ.IsStepFamilies c D₀ hk E Ec)
    (F : (X : Finset (C.pi (n + 1) hk).Idx) → PairOn N ((C.pi (n + 1) hk).unionSites X) → ℂ)
    (hF : ∀ X q, (F X q).im = 0) :
    ϱ.IsStepFamilies c D₀ hk E (Ec + RegularFamily.ofPolymer _ F) where
  torusTotal_eq := h.torusTotal_eq
  secondTotal_real := by
    obtain ⟨a, ha⟩ := h.secondTotal_real
    refine ⟨a, ha.mono fun B hB ↦ ?_⟩
    rw [RegularFamily.torusTotal_add, Pi.add_apply, add_sub_right_comm, Complex.add_im, hB,
      zero_add]
    simp [RegularFamily.torusTotal, RegularFamily.sumIn, Complex.im_sum, hF]
  secondFamily_eq i := by
    obtain ⟨inc, hinc⟩ := h.secondFamily_eq i
    refine ⟨inc + F, ?_⟩
    rw [hinc, CubeSystem.secondFamily, CubeSystem.secondFamily, RegularFamily.ofPolymer_add]
    abel

end IsStepFamilies

end Density

namespace RunData

variable {n : ℕ} (𝔇 : RunData C G)

/-- **The shared data `D` carry the step of `ϱ_n`** (Core `thm:step-density`(ii)): for the step data
of the run (`RunData.stepData`, with the component forms `f` of the terms of `ϱ_n`) the fresh
density `F_{n+1} T ϱ_n` with the coefficient `c_{n+1}` of `D`
(`DensityCouplings.couplingDefect`, `RunData.fresh`) is, with the shared data `D`, a density of the
order `n + 1` with the constants of the run and the spaces `S`, whose boundary terms are
countable.  Where the run has no step data the fresh density has no terms, and the condition is
that the families of `D` of the scales `1 ≤ j ≤ n + 1` are in their classes. -/
structure IsStepCouplings (S : DensitySpaces N C) {ϱ : Density C G n}
    (f : ∀ i, (ϱ.term i).ComponentForm) (hk : n < C.k) (D : DensityCouplings N C) : Prop where
  /-- `F_{n+1} T ϱ_n` with the shared data `D` is a density of the order `n + 1`. -/
  isDensity_fresh : ((𝔇.fresh f hk (D.couplingDefect n)).withCouplings D).IsDensity 𝔇.c S
  /-- The boundary terms of `F_{n+1} T ϱ_n` are countable. -/
  hasCountableBoundaryTerms_fresh : (𝔇.fresh f hk (D.couplingDefect n)).HasCountableBoundaryTerms

/-- The families of shared data which carry a step are in their classes up to the new scale. -/
theorem IsStepCouplings.isRegularUpTo {S : DensitySpaces N C} {ϱ : Density C G n}
    {f : ∀ i, (ϱ.term i).ComponentForm} {hk : n < C.k} {D : DensityCouplings N C}
    (h : 𝔇.IsStepCouplings S f hk D) : D.IsRegularUpTo 𝔇.c S (n + 1) :=
  h.isDensity_fresh.isRegularUpTo

/-- **Shared data which carry the step of `ϱ_n` carry it with all shared data which agree with them
up to the scale `n + 1`**: the coefficient `c_{n+1}` of the factor reads the data up to the scale
`n + 1` only (`DensityCouplings.EqUpTo.couplingDefect_eq`), and so does the density predicate of
the order `n + 1` (`Density.IsDensity.withCouplings_of_eqUpTo`). -/
theorem IsStepCouplings.of_eqUpTo {𝔇 : RunData C G} {S : DensitySpaces N C} {ϱ : Density C G n}
    {f : ∀ i, (ϱ.term i).ComponentForm} {hk : n < C.k} {D D' : DensityCouplings N C}
    (h : 𝔇.IsStepCouplings S f hk D) (hD : D.EqUpTo D' (n + 1)) :
    𝔇.IsStepCouplings S f hk D' where
  isDensity_fresh := hD.couplingDefect_eq ▸ h.isDensity_fresh.withCouplings_of_eqUpTo hD
  hasCountableBoundaryTerms_fresh := hD.couplingDefect_eq ▸ h.hasCountableBoundaryTerms_fresh

variable (G C) in
/-- **The step on a density** (Core `thm:step-density`), at the constants of the construction `K`,
the constants `a` of `def:admissible` and the spaces `𝒮 ĝ`.  In the setting of the construction
(`IsConstructionSetting`), for every reference length `32 M a_k ≤ ℓ_r ≤ ℓ_𝕋` and every density
`ϱ_n` of the order `n < k` with the hypotheses of the theorem (`IsConstructionDensity`, with the
shared data `D₀`), whose terms have the component forms `f`, there are families `𝐄^{(n+1)}`,
`𝐄^{(n+1)}_c` of the step (`Density.IsStepFamilies`) such that all shared data which agree with `D₀`
up to the scale `n` and have these families at the scale `n + 1`, with any coefficients
`β_{n+1}`, `β^c_{n+1}`, carry the step of `ϱ_n` (`IsStepCouplings`): `F_{n+1} T ϱ_n` with the factor
of `c_{n+1} = g_n⁻² − g_{n+1}⁻² − β_{n+1} − β^c_{n+1}` is a density of the order `n + 1` with the
same constants, whose boundary terms are countable.

The number `b̄` is a constant of the construction (`K.bBar`), chosen before the system of
parameters, the torus and the densities.  This is a proposition, not a theorem: it may fail for the
present step term (ledger #920; see the module docstring).

**The radii** (`thm:step-density`: "take `θ_i = c_θ g_{i−1} / ε_{i−1}` and
`𝔡_i = c_h g_{i−1}² / ε_{i−1}` in `def:density`(v)"; (iii): the boundary terms at scale `n + 1`
are defined "with the same radii through scale `n` and the additional radii `θ_{n+1}`,
`𝔡_{n+1}`").  The boundary and relic terms of `ϱ_n` and of `F_{n+1} T ϱ_n` have the common radii of
the constants `𝔇.c` (`CoreTerm.IsDensityTerm.boundary`, `.relic`, `DensityConstants.boundaryRadii`),
which in the setting of the construction are these (`IsConstructionSetting.rotationRadius_succ`,
`.boundaryFieldRadius_succ`).  The two densities share the constants, so the new terms keep the
old radii and add `θ_{n+1}`, `𝔡_{n+1}`.  The conclusion asks that the new radii
`θ_{n+1} = c_θ g_n / ε_n` and `𝔡_{n+1} = c_h g_n² / ε_n` lie in `(0, 1]`
(`BoundaryRadii.IsValid`, a part of `BoundaryFamily.IsBoundaryShape`), so the proposition fails,
whatever the step term, unless `c_θ` and `c_h` are positive and small: the Core fixes them small
in the construction (the proof of `thm:step-density`), and this smallness is an obligation of the
constants `K` with which the construction is shown to exist.

**The weight has no locality** (`CoreTerm.weight`, ledger): the densities `ϱ_n` over which the
proposition ranges may have weights which read the inner field `V_n`, and for those the new term
of the step (`CoreTerm.stepTerm`, whose weight is the tests of the step and which keeps the old
weight inside the inner integral) cannot satisfy `IsDensityTerm.integrand_eq`, whatever its
exponent.  So the proposition is false for a reason independent of ledger #920, until a locality
predicate on the weight (under which it is the Core's product over the components) restricts the
densities. -/
def StepDensityHolds (K : DensityConstructionConstants) (a : AdmissibleConstants)
    (𝒮 : (ℕ → ℝ) → DensitySpaces N C) : Prop :=
  ∀ ⦃𝔇 : RunData C G⦄ ⦃P : ParameterSystem⦄ ⦃ĝ : ℕ → ℝ⦄, 𝔇.IsConstructionSetting K a P ĝ →
  ∀ ⦃ℓr : ℝ⦄, 32 * (C.M : ℝ) * C.L ^ C.k ≤ ℓr → ℓr ≤ C.size →
  ∀ ⦃n : ℕ⦄ (hk : n < C.k) ⦃ϱ : Density C G n⦄ (f : ∀ i, (ϱ.term i).ComponentForm)
    ⦃D₀ : DensityCouplings N C⦄, ϱ.IsConstructionDensity 𝔇.c (𝒮 ĝ) K P ℓr D₀ →
    ∃ E Ec : RegularFamily N (C.pi (n + 1) hk) (C.cells (n + 1) hk),
      ϱ.IsStepFamilies 𝔇.c D₀ hk E Ec ∧
      ∀ D : DensityCouplings N C, D.EqUpTo D₀ n → D.E (n + 1) hk = E → D.Ec (n + 1) hk = Ec →
        𝔇.IsStepCouplings (𝒮 ĝ) f hk D

/-! ### The operation on a density -/

variable (G C) in
/-- **The operation on a density** (Core `thm:r-operation`(ii)–(v), (vii)), at the constants of
the construction `K`, the constants `a` of `def:admissible` and the spaces `𝒮 ĝ`.  In the setting of
the construction (`IsConstructionSetting`), for every reference length `32 M a_k ≤ ℓ_r ≤ ℓ_𝕋`,
every density `ϱ_n` of the order `n < k` of a run from `ϱ₀` with the couplings of the system
(`RunData.run`, with any coefficients `b` of the factors) which has the hypotheses of
`thm:step-density` (`IsConstructionDensity`, with the shared data `D₀`), and all shared data `D`
which agree with `D₀` up to the scale `n`, whose coefficients are coefficients with the reference
length `ℓ_r` up to the scale `n + 1` and which carry the step of `ϱ_n` (`IsStepCouplings`, with the
component forms of the run): where the run has step data, the next density `𝐑 F_{n+1} T ϱ_n`
(`RunData.next`: the operation of the order `n + 1` on the small and old components of the terms of
the fresh density, with the stage numbers of the couplings, the smallness `s` of the box measures
and the transport rule of the run) is, with the shared data `D`, a density of the order `n + 1` with
the same constants and spaces, whose boundary terms are countable.

The theorem of the Core is about "the fresh density of order `n` of the construction".  The
construction enters through the condition (iv) of `def:treated-components`: it speaks of the
earlier operations, which the run records in the marks of its terms (`RunData.runMarks`) and which a
density alone does not determine.

**The number `γ`.**  The Core has "for `γ` small".  This is not a premise here: the constants `a`,
with `a.γ`, are an argument, and the statement is asked for the given ones.  The condition
`a.γ ≤ e^{-1/2}` enters in one place, where our operation is compared with the Core's: under it the
components on which the operation of the run acts are exactly the small and old components (i)–(v)
of the Core (`RunData.IsConstructionSetting.mem_oldComponents_run_iff`, by
`ParameterSystem.IsAdmissible.depth_le_add`).  Without it the operation still reads the condition
(iv) from the marks, but that this is the Core's condition is not proved.

**The terms are not summed over the first class.**  The conclusion `Density.IsDensity` is asked at
every order for the terms of `RunData.next`, one for each set `𝒳₁` of components of the first class,
and from the second operation on `ϱ_n` is such a density too.  The Core's proof (of
`thm:r-operation`(iii), (iv), jointly with `thm:inductive`) is for the density in which the terms
with components of the first class are summed into those with `𝒳₁ = ∅`; it does not give the present
statement where the operation treats a component (see the module docstring and `Proof/RunData.lean`,
implementation notes).

This is a proposition, not a theorem: the operation is ours (ledger #2520, #2521, #2526), and the
hypotheses on `ϱ_n` which are not carried make it stronger than the Core's theorem (see the module
docstring).

**The weight has no locality** (`CoreTerm.weight`, ledger): the densities over which the
proposition ranges may have weights which read the inner field `V_n`; the step terms of the fresh
density do not carry the old weight in theirs (`CoreTerm.stepTermWeight`), and the operation puts
the weight `1` (`ROperationData.rCoreTerm`).  Until a locality predicate on the weight restricts the
densities, the proposition is false for that reason alone. -/
def ROperationDensityHolds (K : DensityConstructionConstants) (a : AdmissibleConstants)
    (𝒮 : (ℕ → ℝ) → DensitySpaces N C) : Prop :=
  ∀ ⦃𝔇 : RunData C G⦄ ⦃P : ParameterSystem⦄ ⦃ĝ : ℕ → ℝ⦄, 𝔇.IsConstructionSetting K a P ĝ →
  ∀ ⦃ℓr : ℝ⦄, 32 * (C.M : ℝ) * C.L ^ C.k ≤ ℓr → ℓr ≤ C.size →
  ∀ ⦃n : ℕ⦄ (hk : n < C.k) (b : ℕ → ℝ) ⦃D₀ : DensityCouplings N C⦄,
    (𝔇.run (Density.initialForm P.coupling) b n hk.le).IsConstructionDensity
      𝔇.c (𝒮 ĝ) K P ℓr D₀ →
  ∀ ⦃D : DensityCouplings N C⦄, D.EqUpTo D₀ n →
    D.HasReferenceCoefficients 𝔇.c K.refCoeff ℓr (n + 1) →
    𝔇.IsStepCouplings (𝒮 ĝ) (𝔇.runForm (Density.initialForm P.coupling) b n hk.le) hk D →
  ∀ σ, 𝔇.stepData (𝔇.runForm (Density.initialForm P.coupling) b n hk.le) hk = some σ →
    ((𝔇.next (𝔇.runForm (Density.initialForm P.coupling) b n hk.le) hk
        (𝔇.runMarks (Density.initialForm P.coupling) b n hk.le)
        (D.couplingDefect n)).withCouplings D).IsDensity 𝔇.c (𝒮 ĝ) ∧
      (𝔇.next (𝔇.runForm (Density.initialForm P.coupling) b n hk.le) hk
        (𝔇.runMarks (Density.initialForm P.coupling) b n hk.le)
        (D.couplingDefect n)).HasCountableBoundaryTerms

end RunData

end WilsonLoop

end CoreLean
