module

public import CoreLean.WilsonLoop.Core.Collection
public import CoreLean.WilsonLoop.Core.LabelBoundaryField
public import CoreLean.WilsonLoop.Core.Minimiser

/-!
# The numbers of a density — `def:density`, with the common radii of `thm:step-density`

The Core (`Continuum Limit Drafts/BALABAN_CORE.tex`) defines the densities of the order `n` for
given numbers (`def:density`): those of the system of parameters (`def:parameters`), of the
minimisers (`thm:minimiser`), of the test functions (`def:soft-test`) and of the families of terms
(`def:regular-terms`, `def:other-terms`, `def:collection`).  This file holds them, as one
structure, with the numbers of the tests and of the boundary fields which are formed from them.

## Main definitions

* `CoreLean.WilsonLoop.DensityConstants`: the numbers of a density.
* `DensityConstants.cubeTest`, `DensityConstants.boundaryParams`, `DensityConstants.historyTests`,
  `DensityConstants.historyNumbers`: the numbers of the plaquette tests, of the boundary fields
  and of the tests of the histories.
* `DensityConstants.rotationRadius`, `DensityConstants.fieldRadius`,
  `DensityConstants.boundaryRadii`: the common radii `θ_i = c_θ g_{i-1} / ε_{i-1}` and
  `𝔡_i = c_h g_{i-1}² / ε_{i-1}` of the boundary and relic terms (`def:density`(v),
  `thm:step-density`), for the couplings `g_j` of the system of parameters.

## Implementation notes

* **The radii are formed with the couplings.**  The Core's radii `θ_i`, `𝔡_i` are constants of a
  density for a given system of parameters, and `thm:step-density` takes them proportional to
  `g_{i-1}` and `g_{i-1}²`.  The couplings are shared data of a density, and the numbers of a run
  are those of all the histories of a tube, whose couplings differ; so the radii cannot be numbers
  of `DensityConstants`, and are functions of the couplings with the numbers `c_θ`, `c_h`.  The
  radii of `thm:step-density` are the only ones the Core uses (the proof of `thm:inductive`).
* **The radii of a scale do not depend on the order of the density**: `θ_i` and `𝔡_i` read the
  coupling `g_{i-1}` and the threshold `ε_{i-1}` only (`DensityConstants.rotationRadius_congr`).
  So the terms which a step creates at the scale `n + 1` have the radii of the scales `i ≤ n` of
  the old terms and the additional radii `θ_{n+1}`, `𝔡_{n+1}` (`thm:step-density`(iii)).

## References

* Core `def:density`, `def:parameters`, `def:other-terms`(ii), `thm:step-density` and its proof
  ("The constants which are chosen after the block sizes"), `thm:inductive`.
-/

@[expose] public section

open scoped ENNReal

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ} (C : CubeSystem) (G : GaugeGroup N) [CompactSpace G.carrier] [NeZero N]

/-- **The numbers of a density** (Core, `def:density`, `def:parameters`, `def:soft-test`,
`thm:minimiser`) (the fine spacing is that of the lattices, `a₀ = C.spacing 0`): a log radius
`r_G` of the gauge group (`hr`, Core
`lem:logarithm`(ii)) and the closure of `𝔤` under sums and `i[·, ·]` (`hG`, Core
`lem:lie-algebra`); the numbers `M₁ = L^{eM₁}`, `R₂`, `a^v_0`, `a^v_1`, `B₃` of `thm:minimiser`
(`MinimiserConstants`), at which the backgrounds are minimal and the plaquette tests are formed;
the exponent of the block size `M_c = L^{eMc}` of the minimal sequences of the cubes, with
`eMc ≤ m_𝕋` (`heMc`); the softness `κ_s` and the thresholds `ε_j` of the test functions, the
numbers `ϑ_j` and the transport rule `𝔱` of the deviation tests of the histories; and the
constants of the families of terms: the rate `κ`, the bound `E₀` and the radii `ᾱ₀`, `ᾱ₁` of the
regular terms, the bounds `E^c_j` of the regular terms on the pairs of the constructions, the
radii `α_{0,j}`, `α_{1,j}` of the system of parameters, the bounds `ϱ_j` of the `𝐑`-terms, the
bound `B₀` of the boundary terms and the numbers `c_θ`, `c_h` of the radii of rotation and of the
boundary fields of the boundary and relic terms (`def:density`(v), `thm:step-density`); and the
radii `ρ`, the number `θ` and the numbers `ρ̄` of `def:collection`, which fix the depths `D_j` of
the collection (`CollectionRadii`).  The numbers `ρ̄`, `ᾱ^c_0`, `ᾱ^c_1` enter also through the sets
`𝔓_j` of `DensitySpaces`.

**The common radii.**  The Core counts among the constants of a density two sequences of radii
`θ_i`, `𝔡_i ∈ (0, 1]`, which all its boundary and relic terms use (`def:density`(v)), and takes
`θ_i = c_θ g_{i-1} / ε_{i-1}` and `𝔡_i = c_h g_{i-1}² / ε_{i-1}` in the step, in the operation
and in `thm:inductive` (`thm:step-density`; the proof of `thm:inductive`: "We fix the radii of
`thm:step-density` throughout").  These radii depend on the couplings `g_j` of the system of
parameters, which are not among the numbers of this structure: they are shared data of a density
(`DensityCouplings.coupling`), and the numbers of a run are the same for all the histories of a
tube.  So the structure holds `c_θ` and `c_h`, and the radii are formed from them with the
couplings (`DensityConstants.rotationRadius`, `DensityConstants.fieldRadius`): a density here has
the radii of `thm:step-density`, not two free sequences.

As in the Core ("here they are independent data, and the relations which the theorems need are
stated where they are used", after `def:parameters`), the relations among the numbers are not
recorded here: neither the bounds on `ᾱ₀`, `ᾱ₁` nor any positivity (`κ_s ∈ (0, 1]`, `ε_j > 0`),
besides the relations which `MinimiserConstants` carries and two standing conditions of the Core
on the block sizes, which fix the objects of the density: `M ≥ L² M_c` (`eq:block-size`) and
`M_c ≥ L (R₂ + 1) M₁` (the first condition of `eq:layer-condition`).  Under them the boundary fields
`h_i` of a term (`IsDensityTerm.boundaryField_eq`) are formed with sequences localised to sets
which reach the boundaries of the new domains (`Label.distGE_step_Ω_sdiff_boundarySeq`), as the
Core's are. -/
structure DensityConstants where
  /-- The log radius `r_G` of the gauge group. -/
  r : ℝ
  /-- `r_G` is a log radius of the group (Core, `lem:logarithm`(ii)). -/
  hr : G.IsLogRadius r
  /-- `𝔤` is closed under sums and `i[·, ·]` (Core, `lem:lie-algebra`). -/
  hG : G.LieInput
  /-- The numbers of `thm:minimiser`. -/
  minimiser : MinimiserConstants G r C.L
  /-- The exponent of the block size `M_c = L^{eMc}` of the minimal sequences of the cubes. -/
  eMc : ℕ
  /-- `eMc ≤ m_𝕋`, the bound on the block exponent of a sequence of domains. -/
  heMc : eMc ≤ C.mT
  /-- `M ≥ L² M_c` for the block size `M = L^{eM}` of the labels (Core, `eq:block-size`), so that
  the sequences of a label localised to a set are sequences of domains with the block size `M_c`
  (`def:localised-sequence`, the boundary fields of `def:boundary-field`). -/
  eMc_add_two_le : eMc + 2 ≤ C.eM
  /-- `M_c ≥ L (R₂ + 1) M₁` (Core, the first condition of `eq:layer-condition`, which defines `M_c`
  as the least power of `L` with it and the other conditions there). -/
  L_mul_R₂_add_one_mul_M₁_le : C.L * (minimiser.R₂ + 1) * minimiser.M₁ ≤ C.L ^ eMc
  /-- The softness `κ_s` of the test functions. -/
  κs : ℝ
  /-- The thresholds `ε_j` of the plaquette tests. -/
  ε : ℕ → ℝ≥0∞
  /-- The numbers `ϑ_j`: `2 ϑ_j` is the threshold of the deviation tests of the step `j + 1`
  (Core, `def:step-regions`(iii)). -/
  ϑ : ℕ → ℝ≥0∞
  /-- The transport rule of the axial gauge in which the minimisers of the deviation tests are
  taken (Core, `eq:deviation-test`; the Core takes the mean transports, ledger #117). -/
  𝔱 : TransportRule G C.toScales
  /-- The rate `κ`. -/
  κ : ℝ
  /-- The bound `E₀` of the regular terms. -/
  E₀ : ℝ
  /-- The radius `ᾱ₀` of the regular terms. -/
  ᾱ₀ : ℝ
  /-- The radius `ᾱ₁` of the regular terms. -/
  ᾱ₁ : ℝ
  /-- The bounds `E^c_j` of the regular terms on the pairs of the constructions. -/
  Ec : ℕ → ℝ
  /-- The radii `α_{0,j}` of the system of parameters. -/
  α₀ : ℕ → ℝ
  /-- The radii `α_{1,j}` of the system of parameters. -/
  α₁ : ℕ → ℝ
  /-- The bounds `ϱ_j` of the `𝐑`-terms. -/
  ϱ : ℕ → ℝ
  /-- The bound `B₀` of the boundary terms. -/
  B₀ : ℝ
  /-- The number `c_θ` of the radii of rotation `θ_i = c_θ g_{i-1} / ε_{i-1}` of the boundary and
  relic terms (Core, `thm:step-density`, `def:density`(v)). -/
  cθ : ℝ
  /-- The number `c_h` of the radii of the boundary fields `𝔡_i = c_h g_{i-1}² / ε_{i-1}` of the
  boundary and relic terms (Core, `thm:step-density`, `def:density`(v); not the number `c_h` of
  Core `prop:history-regular`). -/
  ch : ℝ
  /-- The radii `ρ`, the number `θ` and the numbers `ρ̄` of the collection (Core,
  `def:collection`). -/
  collection : CollectionRadii
  /-- The data of the operation `𝐑` of each order (Core, the beginning of `sec:treated-regions`),
  whose boxes and number `M₀` the histories read at the relic regions (`def:history`(iii)(c)). -/
  op : ℕ → ROperationParams
  /-- The number `s` of the critical sets of the backgrounds `V^r_Λ` of the boxes (Core,
  `def:box-background`(iii); the Core's `c₉ M^{-10}`, `prop:box-general`). -/
  boxSmallness : ℝ

namespace DensityConstants

variable {C G} (c : DensityConstants C G)

/-- The number `a^v_0` of `thm:minimiser`: the backgrounds are minimal in `𝔘(a^v_0)`. -/
abbrev a₀v : ℝ := c.minimiser.a₀v

/-- The number `a^v_1` of `thm:minimiser`. -/
abbrev a₁v : ℝ := c.minimiser.a₁v

/-- `M_c ≥ L R₂ M₁`, from `M_c ≥ L (R₂ + 1) M₁` (`eq:layer-condition`). -/
theorem L_mul_R₂_mul_M₁_le : C.L * c.minimiser.R₂ * c.minimiser.M₁ ≤ C.L ^ c.eMc :=
  (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.le_succ _))).trans
    c.L_mul_R₂_add_one_mul_M₁_le

/-- `M_c ≥ R₂ M₁`, from `M_c ≥ L (R₂ + 1) M₁` (`eq:layer-condition`). -/
theorem R₂_mul_M₁_le : c.minimiser.R₂ * c.minimiser.M₁ ≤ C.L ^ c.eMc :=
  (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ C.L_pos)).trans c.L_mul_R₂_mul_M₁_le

/-- `M₁ ≤ M_c`, from `M_c ≥ L (R₂ + 1) M₁` (`eq:layer-condition`). -/
theorem M₁_le : c.minimiser.M₁ ≤ C.L ^ c.eMc :=
  (Nat.le_mul_of_pos_left _ (Nat.mul_pos C.L_pos c.minimiser.R₂_pos)).trans c.L_mul_R₂_mul_M₁_le

/-- The numbers of the plaquette tests of a density: those of `thm:minimiser` and the block size
`M_c` of the minimal sequences of the cubes. -/
@[simps]
def cubeTest : CubeTestParams C G where
  r := c.r
  hr := c.hr
  hG := c.hG
  eMc := c.eMc
  heMc := c.heMc
  M₁ := c.minimiser.M₁
  a₀v := c.a₀v
  a₁v := c.a₁v

/-- The numbers of the plaquette tests of a density are those of its numbers of
`thm:minimiser`. -/
theorem cubeTest_eq_cubeTestParams :
    c.cubeTest = c.minimiser.cubeTestParams c.hr c.hG C c.eMc c.heMc :=
  rfl

/-- The numbers of the boundary fields of the terms (`def:boundary-field`, `def:other-terms`(ii)):
those of the plaquette tests, the transport rule `𝔱`, and the conditions `M ≥ L² M_c` and
`M₁ ≤ M_c` (`eMc_add_two_le`, `M₁_le`). -/
@[simps toCubeTestParams 𝔱]
def boundaryParams : BoundaryParams C G where
  toCubeTestParams := c.cubeTest
  𝔱 := c.𝔱
  eMc_add_two_le := c.eMc_add_two_le
  M₁_le := c.M₁_le

/-- The numbers and functions of the tests which the histories of the terms record (Core,
`def:history`). -/
@[simps]
def historyTests : HistoryTests C G where
  cubeTest := c.cubeTest
  κs := c.κs
  ε := c.ε
  ϑ := c.ϑ
  𝔱 := c.𝔱

/-- The numbers of all the tests which the histories of the terms record (Core, `def:history`):
those of the steps (`historyTests`), the data of the operations and the number `s` of the
backgrounds of the boxes, which the relic regions read (`def:history`(iii)(c)). -/
@[simps toHistoryTests op boxSmallness]
def historyNumbers : HistoryNumbers C G where
  toHistoryTests := c.historyTests
  op := c.op
  boxSmallness := c.boxSmallness

/-! ### The common radii of the boundary and relic terms -/

/-- **The radius of rotation `θ_i = c_θ g_{i-1} / ε_{i-1}`** of the boundary and relic terms of a
density, `i ≥ 1` (Core, `def:density`(v), `thm:step-density`), for the couplings `g_j` of the
system of parameters. -/
def rotationRadius (g : ℕ → ℝ) (i : ℕ) : ℝ :=
  c.cθ * g (i - 1) / (c.ε (i - 1)).toReal

/-- **The radius of the boundary fields `𝔡_i = c_h g_{i-1}² / ε_{i-1}`** of the boundary and relic
terms of a density, `i ≥ 1` (Core, `def:density`(v), `thm:step-density`), for the couplings `g_j`
of the system of parameters. -/
def fieldRadius (g : ℕ → ℝ) (i : ℕ) : ℝ :=
  c.ch * g (i - 1) ^ 2 / (c.ε (i - 1)).toReal

/-- `θ_{i+1} = c_θ g_i / ε_i`. -/
theorem rotationRadius_succ (g : ℕ → ℝ) (i : ℕ) :
    c.rotationRadius g (i + 1) = c.cθ * g i / (c.ε i).toReal :=
  rfl

/-- `𝔡_{i+1} = c_h g_i² / ε_i`. -/
theorem fieldRadius_succ (g : ℕ → ℝ) (i : ℕ) :
    c.fieldRadius g (i + 1) = c.ch * g i ^ 2 / (c.ε i).toReal :=
  rfl

/-- The radius of rotation `θ_i` reads the coupling `g_{i-1}` only. -/
theorem rotationRadius_congr {g g' : ℕ → ℝ} {i : ℕ} (h : g (i - 1) = g' (i - 1)) :
    c.rotationRadius g i = c.rotationRadius g' i := by
  rw [rotationRadius, rotationRadius, h]

/-- The radius of the boundary fields `𝔡_i` reads the coupling `g_{i-1}` only. -/
theorem fieldRadius_congr {g g' : ℕ → ℝ} {i : ℕ} (h : g (i - 1) = g' (i - 1)) :
    c.fieldRadius g i = c.fieldRadius g' i := by
  rw [fieldRadius, fieldRadius, h]

/-- `θ_i > 0` for `c_θ > 0`, a positive coupling `g_{i-1}` and a positive finite threshold
`ε_{i-1}`. -/
theorem rotationRadius_pos {g : ℕ → ℝ} {i : ℕ} (hc : 0 < c.cθ) (hg : 0 < g (i - 1))
    (hε : 0 < (c.ε (i - 1)).toReal) : 0 < c.rotationRadius g i :=
  div_pos (mul_pos hc hg) hε

/-- `𝔡_i > 0` for `c_h > 0`, a positive coupling `g_{i-1}` and a positive finite threshold
`ε_{i-1}`. -/
theorem fieldRadius_pos {g : ℕ → ℝ} {i : ℕ} (hc : 0 < c.ch) (hg : 0 < g (i - 1))
    (hε : 0 < (c.ε (i - 1)).toReal) : 0 < c.fieldRadius g i :=
  div_pos (mul_pos hc (pow_pos hg 2)) hε

/-- **The numbers of the families of boundary terms and of the relic terms of a density** (Core,
`def:density`(v): "all boundary and relic terms at scale `j` use the same radii `θ_i`, `𝔡_i` for
`1 ≤ i ≤ j`, with their respective margins"): the common radii of rotation and of the boundary
fields, for the couplings `g_j` of the system of parameters, with a margin `λ`. -/
@[simps]
def boundaryRadii (g : ℕ → ℝ) (margin : ℝ) : BoundaryRadii where
  rotation := c.rotationRadius g
  margin := margin
  field := c.fieldRadius g

end DensityConstants

end WilsonLoop

end CoreLean
