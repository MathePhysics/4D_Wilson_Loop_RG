module

public import CoreLean.WilsonLoop.Core.BoxPairTrivial
public import CoreLean.WilsonLoop.Core.ChainLink
public import CoreLean.WilsonLoop.Core.ComplexMove
public import CoreLean.WilsonLoop.Core.DomainSites
public import CoreLean.WilsonLoop.Core.ReferenceFieldLemmas

/-!
# The minimiser along a change of the data: the statement

Core (`Continuum Limit Drafts/BALABAN_CORE.tex`), `sec:chain-estimates`: `lem:collar-flow`
compares the minimiser of a localised sequence at the data `e^{iE}M^i(e^{ia₀𝒜}W₀)` with the
configuration `W₀`.  It rests on `lem:complex-minimisers`, whose formalisation belongs to another
part of the project.  This file has its **statement** as a named proposition, with the constants
named, and the notions which it needs.  It is a hypothesis of the propositions on the
configurations of the chain (`prop:first-configuration`, `prop:second-configuration`).

## Main definitions

* `DomainSeq.minimiserAt`, `DomainSeq.IsMinimiserAtDefined`: the function `U_{Y'}(𝖣)` of
  `eq:localised-minimiser`, and that it is defined at `𝖣`.
* `LocalisedSetting.unitNormOn`, `dataNorm`, `holderUnitNorm`: the suprema `n^∂_𝐇`
  (`eq:boundary-norm`), `e_E` (`eq:flow-sources`) and `n^β_𝒜` (`eq:flow-holder-sources`).
* `LocalisedSetting.IsReferenceCentre`: the regular data `𝖵_U` of a reference field with their
  minimal configuration.
* `FlowBase`, `FlowArgument`: the data `(W₀, 𝐒₀, g₀)` and `(𝒜, E)` of `lem:collar-flow`, with their
  hypotheses `LocalisedSetting.IsFlowArgument`.
* `LocalisedSetting.IsCollarFlow`, `IsCollarFlowMap`, `HasCollarFlow`: the conclusions of the lemma
  for one field `𝔶` and transformation `g`; for `𝔶` and `g` as functions of the data; and the lemma
  in one setting.
* `LocalisedSetting.IsRefinement`: the refinements of the given sequence, (G1) and (G2).
* **`MinimiserConstants.IsCollarFlowConstants`, `MinimiserConstants.CollarFlow`:
  `lem:collar-flow`.**

## Implementation notes

* **The centre.**  The Core forms `U_{Y'}(𝖣)` at the minimal configuration `U₀` for the averages
  `𝖵_U` of the reference field, which it continues to a neighbourhood of `Y'`.  Here the data and a
  continuation of `U₀` are a `MinimiserCentre`, and the statements hold for all of them
  (`IsReferenceCentre`), as those of `HasSupportBackgroundField`.  The radius of the polydisc is at
  least a fixed number.  Equalities of configurations are on the bonds of `Y'`.
* **`𝔶` and `g` are functions of `(W₀, 𝐒₀, g₀, 𝒜, E)`**, so that the holomorphy is a statement on
  the composition with a holomorphic family.
* **Suprema on blocks** are written with an arbitrary upper bound `m` in their place.
* **Points of `𝐁'`.**  A function on `𝐁'` is a function on the sites read at the points
  `bc x`, the point of `𝐁'` in whose block `x` lies.  The first and the second end of a bond `b` of
  a layer are the centres of the cells `b.2` and `b.2 + e_μ`.

## References

* Core `sec:chain-estimates`, `eq:localised-minimiser`, `lem:collar-flow`, `eq:flow-sources`,
  `eq:flow`, `eq:flow-holder-sources`, `eq:flow-closeness`, the paragraph of (G1) and (G2),
  `eq:boundary-norm`.
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open SequenceIndex Blocks Transports LatticePaths SmallFieldBlocks

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-! ### The minimiser of a localised sequence at complex data -/

namespace DomainSeq

variable {S : Scales} {e e' : ℕ} {he : e ≤ S.mT} {he' : e' ≤ S.mT} {R R' : ℕ} [NeZero R']
  {G : GaugeGroup N}

/-- **The minimiser `U^{ax}_{Y'}(𝖣)`** (Core, `eq:localised-minimiser` and `def:chain-pair`(ii)) of
the sequence `D'` on the support `Y'`, at the centre `Z`; the data are read on the bonds of the
layers with both ends in `Y'`.  At the centre of a reference field it is the Core's `U_{Y'}(𝖣)`
(`LocalisedSetting.IsReferenceCentre`). -/
def minimiserAt [NeZero N] (D' : DomainSeq S e' he' R') (hG : G.LieInput)
    (Y' : Finset (Site S.size)) (Z : MinimiserCentre G S) (V : ComplexData N S) : Config N S.size :=
  D'.complexAxialMinimiser hG Y' Z.data Z.field Z.radius Z.bound
    ((ComplexData.piecewise (fun i hi ↦ S.bondsWithin i hi Y') V Z.data.toComplex).toLayer D')

/-- **`U^{ax}_{Y'}(𝖣)` is defined** (Core, `def:chain-pair`: "the functions which enter it are
defined at their arguments"). -/
def IsMinimiserAtDefined [NeZero N] (D' : DomainSeq S e' he' R') (hG : G.LieInput)
    (Y' : Finset (Site S.size)) (a₀v : ℝ) (Z : MinimiserCentre G S) (V : ComplexData N S) : Prop :=
  D'.IsComplexAxialMinimiserDefined hG Y' a₀v Z.data Z.field Z.radius Z.bound
    ((ComplexData.piecewise (fun i hi ↦ S.bondsWithin i hi Y') V Z.data.toComplex).toLayer D')

variable [NeZero N] {D' : DomainSeq S e' he' R'} {hG : G.LieInput} {Y' : Finset (Site S.size)}
  {Z : MinimiserCentre G S} {V V' : ComplexData N S} {a₀v : ℝ}

/-- The configuration of a link is the minimiser at the data of the link. -/
theorem linkMinimiser_eq_minimiserAt [NeZero R] (D : DomainSeq S e he R) (H : Form1 N S.size)
    (U : Config N S.size) :
    D.linkMinimiser D' hG Y' Z V H U = D'.minimiserAt hG Y' Z (D.linkData V H U) :=
  rfl

omit [NeZero N] in
/-- The data of a minimiser are read on the bonds of the layers with both ends in `Y'`. -/
theorem toLayer_piecewise_bondsWithin_congr
    (h : ∀ i hi, ∀ b ∈ D'.layerBonds i hi, b ∈ S.bondsWithin i hi Y' →
      V i b.1 b.2 = V' i b.1 b.2) (W : ComplexData N S) :
    (ComplexData.piecewise (fun i hi ↦ S.bondsWithin i hi Y') V W).toLayer D' =
      (ComplexData.piecewise (fun i hi ↦ S.bondsWithin i hi Y') V' W).toLayer D' :=
  ComplexData.toLayer_eq_toLayer_iff.2 fun i hi b hb ↦ by
    by_cases hbY : b ∈ S.bondsWithin i hi Y'
    · rw [ComplexData.piecewise_apply_of_mem hi hbY, ComplexData.piecewise_apply_of_mem hi hbY]
      exact h i hi b hb hbY
    · rw [ComplexData.piecewise_apply_of_notMem hi hbY,
        ComplexData.piecewise_apply_of_notMem hi hbY]

theorem minimiserAt_congr (h : ∀ i hi, ∀ b ∈ D'.layerBonds i hi, b ∈ S.bondsWithin i hi Y' →
    V i b.1 b.2 = V' i b.1 b.2) : D'.minimiserAt hG Y' Z V = D'.minimiserAt hG Y' Z V' := by
  rw [minimiserAt, toLayer_piecewise_bondsWithin_congr h, minimiserAt]

theorem isMinimiserAtDefined_congr (h : ∀ i hi, ∀ b ∈ D'.layerBonds i hi,
      b ∈ S.bondsWithin i hi Y' → V i b.1 b.2 = V' i b.1 b.2) :
    D'.IsMinimiserAtDefined hG Y' a₀v Z V ↔ D'.IsMinimiserAtDefined hG Y' a₀v Z V' := by
  rw [IsMinimiserAtDefined, toLayer_piecewise_bondsWithin_congr h, IsMinimiserAtDefined]

end DomainSeq

/-- **The numbers of the theory on which the constants of `sec:chain-estimates` depend**, besides
those of the sequences: they are fixed by `L` and `G` in the Core. -/
structure FlowNumbers where
  /-- `a^v_0` of `thm:minimiser`. -/
  a₀v : ℝ
  /-- `a^v_1` of `thm:minimiser`. -/
  a₁v : ℝ
  /-- The radius `C_dε_c` of the polydisc on which `U_{Y'}` is formed. -/
  radius : ℝ
  /-- The bound `B₆` of `thm:background-field`(ii). -/
  bound : ℝ
  /-- The rate `δ_⋆` of `def:minimal-sequence`. -/
  rate : ℝ
  /-- The Hölder exponent `β_d` of `def:regular-pairs`(v). -/
  βd : ℝ

/-! ### The norms -/

namespace LocalisedSetting

variable {S : Scales} {e e' : ℕ} {he : e ≤ S.mT} {he' : e' ≤ S.mT} {R R' : ℕ} [NeZero R']
  (𝔖 : LocalisedSetting he R he' R')

/-- **`sup_{y ∈ T} e^{-δ d'(x, y)} N(c; y)`**, the supremum of `eq:unit-norms` over a set `T` of
sites.  For `T = Y'^+` it is `n_c(x)` (`unitNormOn_plusSites`), and for `T = S_∂` it is `n^∂_c(x)`
(Core, `eq:boundary-norm`). -/
def unitNormOn (T : Finset (Site S.size)) (δ : ℝ) (U : Config N S.size) (c : Form1 N S.size)
    (x : Site S.size) : ℝ :=
  sSup ((fun y ↦ Real.exp (-δ * 𝔖.D'.siteDist x y) * unitNorm U c (𝔖.D.spacingAt y) y) ''
    {y | y ∈ T})

/-- **`e_E(x) = sup_{c'} e^{-δ d'(x, c'_-)} ‖E(c')‖`** (Core, `eq:flow-sources`), the supremum over
the bonds of the layers of the localised sequence with both ends in `Y'`.  The rate is `δ_⋆` there
and `½δ_⋆` in the number `e'_E` of `eq:flow-holder-sources`. -/
def dataNorm (δ : ℝ) (E : LayerValues Mat S) (x : Site S.size) : ℝ :=
  sSup {t | ∃ i, ∃ hi : i ≤ S.k, ∃ b ∈ 𝔖.D'.layerBonds i hi, b ∈ S.bondsWithin i hi 𝔖.Y ∧
    t = Real.exp (-δ * 𝔖.D'.siteDist x ((S.cells i hi).centre b.2)) * ‖E i b.1 b.2‖}

/-- **`n^β_𝒜(x) = sup_y e^{-½δ d'(x, y)} (N(𝒜; y) + [𝒜]_β(y))`** (Core,
`eq:flow-holder-sources`), the supremum over `Y'^+`. -/
def holderUnitNorm (δ β : ℝ) (U : Config N S.size) (c : Form1 N S.size) (x : Site S.size) : ℝ :=
  sSup ((fun y ↦ Real.exp (-(δ / 2) * 𝔖.D'.siteDist x y) *
    (unitNorm U c (𝔖.D.spacingAt y) y + 𝔖.unitHolder β U c y)) '' {y | y ∈ 𝔖.plusSites})

/-- **The first and the third condition of `eq:base` at `x'`, formed with the unit and the spacing
of the site `x`** (Core, `eq:base` and `lem:collar-flow`(i)), for the field `c`, with the constant
`τ`. -/
def IsFormBoundAt (βd : ℝ) (U : Config N S.size) (c : Form1 N S.size) (x x' : Site S.size)
    (τ : ℝ) : Prop :=
  unitNorm U c (𝔖.D.spacingAt x) x' ≤ τ ∧ ∀ z ∈ 𝔖.X, ∀ γ, IsShortest x' z γ →
    d1 x' z ≤ S.L ^ 𝔖.D'.toDomSeq.sc x →
      𝔖.D.spacingAt x * 𝔖.D'.spacingAt x * gradIncrement U c x' z γ ≤
        τ * ((d1 x' z : ℝ) / S.L ^ 𝔖.D'.toDomSeq.sc x) ^ ((1 + βd) / 2)

section Norms

variable {𝔖} {δ r : ℝ} {U : Config N S.size} {c : Form1 N S.size} {x : Site S.size}
  {T : Finset (Site S.size)} {E : LayerValues (Matrix (Fin N) (Fin N) ℂ) S}

theorem unitNormOn_plusSites : 𝔖.unitNormOn 𝔖.plusSites δ U c x = 𝔖.weightedUnitNorm δ U c x :=
  rfl

theorem unitNormOn_nonneg : 0 ≤ 𝔖.unitNormOn T δ U c x :=
  Real.sSup_nonneg <| by
    rintro _ ⟨y, -, rfl⟩
    exact mul_nonneg (Real.exp_nonneg _) (unitNorm_nonneg (𝔖.D.spacingAt_pos y).le)

theorem unitNormOn_le_iff (hr : 0 ≤ r) : 𝔖.unitNormOn T δ U c x ≤ r ↔
    ∀ y ∈ T, Real.exp (-δ * 𝔖.D'.siteDist x y) * unitNorm U c (𝔖.D.spacingAt y) y ≤ r :=
  ⟨fun h y hy ↦ (le_csSup (T.finite_toSet.image _).bddAbove
    (Set.mem_image_of_mem _ (show y ∈ {y | y ∈ T} from hy))).trans h,
    fun h ↦ Real.sSup_le (by rintro _ ⟨y, hy, rfl⟩; exact h y hy) hr⟩

theorem dataNorm_nonneg : 0 ≤ 𝔖.dataNorm δ E x :=
  Real.sSup_nonneg <| by
    rintro _ ⟨i, hi, b, -, -, rfl⟩
    positivity

/-- `e_E(x) ≤ r` iff every term of the supremum is at most `r`. -/
theorem dataNorm_le_iff (hr : 0 ≤ r) : 𝔖.dataNorm δ E x ≤ r ↔
    ∀ i hi, ∀ b ∈ 𝔖.D'.layerBonds i hi, b ∈ S.bondsWithin i hi 𝔖.Y →
      Real.exp (-δ * 𝔖.D'.siteDist x ((S.cells i hi).centre b.2)) * ‖E i b.1 b.2‖ ≤ r := by
  refine ⟨fun h i hi b hb hbY ↦ le_trans (le_csSup ?_ ?_) h, fun h ↦
    Real.sSup_le (by rintro _ ⟨i, hi, b, hb, hbY, rfl⟩; exact h i hi b hb hbY) hr⟩
  · refine (Set.finite_range fun p : (i : Fin (S.k + 1)) × (Fin 4 × Site (S.cellNum i)) ↦
      Real.exp (-δ * 𝔖.D'.siteDist x ((S.cells p.1 (Fin.is_le p.1)).centre p.2.2)) *
        ‖E p.1 p.2.1 p.2.2‖).bddAbove.mono ?_
    rintro _ ⟨i, hi, b, -, -, rfl⟩
    exact ⟨⟨⟨i, Nat.lt_succ_of_le hi⟩, b⟩, rfl⟩
  · exact ⟨i, hi, b, hb, hbY, rfl⟩

theorem unitNormOn_zero : 𝔖.unitNormOn T δ U 0 x = 0 :=
  ((unitNormOn_le_iff le_rfl).2 fun y _ ↦ by simp).antisymm unitNormOn_nonneg

theorem dataNorm_zero : 𝔖.dataNorm δ (fun _ _ _ ↦ (0 : Mat)) x = 0 :=
  ((dataNorm_le_iff le_rfl).2 fun i hi b _ _ ↦ by simp).antisymm dataNorm_nonneg

end Norms

end LocalisedSetting

/-! ### The data of `lem:collar-flow` -/

/-- **A base with its form and its transformation** (Core, `lem:collar-flow`): `W₀ = e^{ia₀𝐒₀}U` and
`g₀`, with `W₀ = U_{Y'}(𝖵_{W₀})^{g₀}`. -/
@[ext]
structure FlowBase (N : ℕ) (S : Scales) where
  /-- The configuration `W₀`. -/
  config : Config N S.size
  /-- The form `𝐒₀`. -/
  form : Form1 N S.size
  /-- The transformation `g₀`. -/
  gauge : Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- **The data of `lem:collar-flow`** (Core): a base, the `1`-form `𝒜` and the function `E` on the
bonds of the layers. -/
@[ext]
structure FlowArgument (N : ℕ) (S : Scales) extends FlowBase N S where
  /-- The form `𝒜`. -/
  move : Form1 N S.size
  /-- The function `E`. -/
  exponent : LayerValues (Matrix (Fin N) (Fin N) ℂ) S

/-- **The data `𝖣₁(c) = e^{iE(c)}M^i(e^{ia₀𝒜}W₀)(c)`** (Core, `lem:collar-flow`). -/
def FlowArgument.data {S : Scales} (I : FlowArgument N S) : ComplexData N S := fun i μ y ↦
  expU (Complex.I • I.exponent i μ y) *
    S.complexAverages (expMul (S.spacing 0 : ℂ) I.move I.config) i μ y

namespace LocalisedSetting

section Flow

variable [NeZero N] {S : Scales} {e e' : ℕ} {he : e ≤ S.mT} {he' : e' ≤ S.mT} {R R' : ℕ}
  [NeZero R'] {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ}
  (𝔖 : LocalisedSetting he R he' R') (hr : G.IsLogRadius r) (hG : G.LieInput) (ν : FlowNumbers)

/-- **The centre of a reference field** `U` (Core, before `eq:localised-minimiser`): its data are
the averages `𝖵_U` on the bonds of the layers in `Y'`, its field continues their minimal
configuration in the axial gauge, and it is a base of the background field on a polydisc whose
radius is at least the given one. -/
structure IsReferenceCentre (U : SupportField G 𝔖.X) (Z : MinimiserCentre G S) : Prop extends
    𝔖.D'.IsRegularCentre hr hG 𝔖.Y ν.a₀v ν.a₁v Z where
  /-- The data are the averages of `U`. -/
  data_eq : ∀ i hi, ∀ b ∈ 𝔖.D'.layerBonds i hi, b ∈ S.bondsWithin i hi 𝔖.Y →
    Z.data i b.1 b.2 = Data.averages hr (U.extend 1) i b.1 b.2
  radius_le : ν.radius ≤ Z.radius
  bound_eq : Z.bound = ν.bound

/-- **The hypotheses of `lem:collar-flow` on the base** (Core): `W₀ = e^{ia₀𝐒₀}U` is a base with the
constant `τ₀`, `U_{Y'}(𝖵_{W₀})` is defined and `W₀ = U_{Y'}(𝖵_{W₀})^{g₀}`, with a complex gauge
transformation `g₀` which is trivial on `𝐁'` and satisfies `‖Ad_{g₀(x)}^{±1}‖ ≤ 2`. -/
structure IsFlowBase (U : SupportField G 𝔖.X) (Z : MinimiserCentre G S) (τ₀ : ℝ)
    (B : FlowBase N S) : Prop where
  isBaseRep : IsBaseRep 𝔖 hG ν.βd τ₀ (U.extend 1).toConfig B.form B.config
  isDefined : 𝔖.D'.IsMinimiserAtDefined hG 𝔖.Y ν.a₀v Z (S.complexAverages B.config)
  eq_gauge : EqOnBondsIn 𝔖.Y B.config
    ((𝔖.D'.minimiserAt hG 𝔖.Y Z (S.complexAverages B.config)).gauge B.gauge)
  gauge_mem : ∀ x ∈ 𝔖.Y, B.gauge x ∈ G.complexified
  gauge_bc : ∀ x ∈ 𝔖.Y, B.gauge (bc 𝔖.D'.toDomSeq x) = 1
  norm_Ad_le : ∀ x ∈ 𝔖.Y, ∀ X : Mat, ‖Ad (B.gauge x) X‖ ≤ 2 * ‖X‖ ∧ ‖Ad (B.gauge x)⁻¹ X‖ ≤ 2 * ‖X‖

/-- **The hypotheses of `lem:collar-flow` on `𝒜` and `E`** (Core, `eq:flow-sources`): they have
their values in `𝔤^c`, `E` vanishes on every bond at one of whose ends the spacing is less than
`L⁻¹` times the unit, and `n_𝒜(x) + e_E(x) ≤ ϑ`. -/
structure IsFlowSource (δ ϑ : ℝ) (U : SupportField G 𝔖.X) (A : Form1 N S.size)
    (E : LayerValues Mat S) : Prop where
  move_mem : ∀ b ∈ bondsIn 𝔖.X, A b.1 b.2 ∈ G.lieC
  exponent_mem : ∀ i hi, ∀ b ∈ 𝔖.D'.layerBonds i hi, b ∈ S.bondsWithin i hi 𝔖.Y →
    E i b.1 b.2 ∈ G.lieC
  exponent_eq_zero : ∀ i hi, ∀ b ∈ 𝔖.D'.layerBonds i hi, b ∈ S.bondsWithin i hi 𝔖.Y →
    (∃ y, (y = b.2 ∨ y = b.2 + unit _ b.1) ∧ 𝔖.D'.spacingAt ((S.cells i hi).centre y) <
      (S.L : ℝ)⁻¹ * 𝔖.D.spacingAt ((S.cells i hi).centre y)) → E i b.1 b.2 = 0
  norm_le : ∀ x ∈ 𝔖.Y,
    𝔖.weightedUnitNorm δ (U.extend 1).toConfig A x + 𝔖.dataNorm δ E x ≤ ϑ

/-- **The hypotheses of `lem:collar-flow` on its data** (Core), with the bound `ϑ` for the constants
`τ₀` and `sup (n_𝒜 + e_E)`. -/
structure IsFlowArgument (ϑ : ℝ) (U : SupportField G 𝔖.X) (Z : MinimiserCentre G S) (τ₀ : ℝ)
    (I : FlowArgument N S) : Prop where
  isFlowBase : 𝔖.IsFlowBase hG ν U Z τ₀ I.toFlowBase
  isFlowSource : 𝔖.IsFlowSource ν.rate ϑ U I.move I.exponent
  le : τ₀ ≤ ϑ

/-- **The conclusions of `lem:collar-flow` for a field `𝔶` and a transformation `g`** (Core,
`eq:flow`, `eq:flow-closeness`), at the data `I`, with `n̄ = n_𝒜 + e_E`, the constant `t` of the
reference field and the constant `τ₀` of the base. -/
structure IsCollarFlow (Cfl cg : ℝ) (Cβ : ℝ → ℝ) (U : SupportField G 𝔖.X) (Z : MinimiserCentre G S)
    (t τ₀ : ℝ) (I : FlowArgument N S) (y : Form1 N S.size) (g : Site S.size → GLN) : Prop where
  /-- (i): `U_{Y'}(𝖣₁)` is defined. -/
  isDefined : 𝔖.D'.IsMinimiserAtDefined hG 𝔖.Y ν.a₀v Z I.data
  form_mem : ∀ b ∈ bondsIn 𝔖.X, y b.1 b.2 ∈ G.lieC
  gauge_mem : ∀ x ∈ 𝔖.Y, g x ∈ G.complexified
  /-- (i): `U_{Y'}(𝖣₁)^g = e^{ia₀𝔶}W₀`. -/
  eq_expMul : EqOnBondsIn 𝔖.Y ((𝔖.D'.minimiserAt hG 𝔖.Y Z I.data).gauge g)
    (expMul (S.spacing 0 : ℂ) y I.config)
  /-- (i), the first and the second bound of `eq:flow`. -/
  isFormBoundAt : ∀ x ∈ 𝔖.Y, 𝔖.IsFormBoundAt ν.βd (U.extend 1).toConfig y x x
    (Cfl * (𝔖.weightedUnitNorm ν.rate (U.extend 1).toConfig I.move x +
      𝔖.dataNorm ν.rate I.exponent x))
  /-- (i): `g = θg₀`, where `θ` has the third bound of `eq:flow` at every site of a block. -/
  norm_gauge_sub_one_le : ∀ x ∈ 𝔖.Y, ∀ m : ℝ,
    (∀ z ∈ 𝔖.Y, bc 𝔖.D'.toDomSeq z = bc 𝔖.D'.toDomSeq x →
      𝔖.weightedUnitNorm ν.rate (U.extend 1).toConfig I.move z +
        𝔖.dataNorm ν.rate I.exponent z ≤ m) →
    ‖((g x * (I.gauge x)⁻¹ : GLN) : Mat) - 1‖ ≤ cg * (𝔖.D'.spacingAt (bc 𝔖.D'.toDomSeq x) /
      𝔖.D.spacingAt (bc 𝔖.D'.toDomSeq x)) * m
  norm_Ad_le : ∀ x ∈ 𝔖.Y, ∀ X : Mat, ‖Ad (g x) X‖ ≤ 4 * ‖X‖ ∧ ‖Ad (g x)⁻¹ X‖ ≤ 4 * ‖X‖
  gauge_eq_one : ∀ x ∈ 𝔖.Y, x ∉ 𝔖.D'.Ω 1 → g x = 1
  /-- `𝔶 = 𝒜` on the bonds of `Y'` with no end in `Ω'₁` and on those of `Y'^∼` not in `Y'`. -/
  form_eq : ∀ b ∈ bondsIn 𝔖.X,
    (b ∈ bondsIn 𝔖.Y → b.2 ∉ 𝔖.D'.Ω 1 ∧ b.2 + unit _ b.1 ∉ 𝔖.D'.Ω 1) →
      y b.1 b.2 = I.move b.1 b.2
  /-- (i): `e^{ia₀𝔶}W₀` is a base, `e^{ia₀𝐒}U`; the first and the third condition of `eq:base` hold
  with the constant `(1 + C_fl s)τ₀ + C_fl s`, and in the local form at each site. -/
  exists_form : ∃ A : Form1 N S.size, (∀ b ∈ bondsIn 𝔖.X, A b.1 b.2 ∈ G.lieC) ∧
    EqOnBondsIn 𝔖.X (expMul (S.spacing 0 : ℂ) y I.config)
      (expMul (S.spacing 0 : ℂ) A (U.extend 1).toConfig) ∧
    (∀ s, (∀ x ∈ 𝔖.Y, 𝔖.weightedUnitNorm ν.rate (U.extend 1).toConfig I.move x +
        𝔖.dataNorm ν.rate I.exponent x ≤ s) →
      ∀ x ∈ 𝔖.Y, 𝔖.IsFormBoundAt ν.βd (U.extend 1).toConfig A x x
        ((1 + Cfl * s) * τ₀ + Cfl * s)) ∧
    ∀ x ∈ 𝔖.Y, ∀ τ ≤ τ₀, (∀ x' ∈ 𝔖.Y, d1 x' x ≤ S.L ^ 𝔖.D'.toDomSeq.sc x →
        𝔖.IsFormBoundAt ν.βd (U.extend 1).toConfig I.form x x' τ) →
      𝔖.IsFormBoundAt ν.βd (U.extend 1).toConfig A x x
        ((1 + Cfl * (𝔖.weightedUnitNorm ν.rate (U.extend 1).toConfig I.move x +
          𝔖.dataNorm ν.rate I.exponent x)) * τ +
          Cfl * (𝔖.weightedUnitNorm ν.rate (U.extend 1).toConfig I.move x +
            𝔖.dataNorm ν.rate I.exponent x))
  /-- (i): the second condition of `eq:base` with the constant `C_fl (t + τ'₀ + s)`, where
  `N(𝐒₀; x) ≤ τ'₀`. -/
  current_le : ∀ s, (∀ x ∈ 𝔖.Y, 𝔖.weightedUnitNorm ν.rate (U.extend 1).toConfig I.move x +
      𝔖.dataNorm ν.rate I.exponent x ≤ s) →
    ∀ τ ≤ τ₀, (∀ x ∈ 𝔖.Y, unitNorm (U.extend 1).toConfig I.form (𝔖.D.spacingAt x) x ≤ τ) →
    ∀ x ∈ 𝔖.Y, 𝔖.D'.spacingAt x ^ 3 * ‖fun μ ↦ current (S.spacing 0 : ℂ) hG
      (expMul (S.spacing 0 : ℂ) y I.config) μ x‖ ≤ Cfl * (t + τ + s)
  /-- (ii), the first bound of `eq:flow-closeness`. -/
  unitNorm_sub_le : ∀ β : ℝ, 0 < β → β ≤ ν.βd → ∀ x ∈ 𝔖.Y,
    unitNorm (U.extend 1).toConfig (y - I.move) (𝔖.D.spacingAt x) x ≤
      Cβ β * (𝔖.D'.spacingAt x / 𝔖.D.spacingAt x) ^ β *
        (𝔖.holderUnitNorm ν.rate β (U.extend 1).toConfig I.move x +
          𝔖.dataNorm (ν.rate / 2) I.exponent x)
  /-- (ii), the second bound of `eq:flow-closeness`. -/
  unitHolder_le : ∀ β : ℝ, 0 < β → β ≤ ν.βd → ∀ x ∈ 𝔖.Y, ∀ m : ℝ,
    (∀ x' ∈ 𝔖.Y, d1 x' x ≤ S.L ^ 𝔖.D.toDomSeq.sc x →
      𝔖.holderUnitNorm ν.rate β (U.extend 1).toConfig I.move x' +
        𝔖.dataNorm (ν.rate / 2) I.exponent x' ≤ m) →
    𝔖.unitHolder β (U.extend 1).toConfig y x ≤ Cβ β * m

/-- **A family of configurations, of forms and of functions on the layers is holomorphic at a
parameter**: `W₀`, `𝒜` and `E` of `lem:collar-flow` (Core), on the bonds where they are read. -/
structure IsHolomorphicAt {𝓔 : Type} [NormedAddCommGroup 𝓔] [NormedSpace ℂ 𝓔]
    (I : 𝓔 → FlowArgument N S) (p : 𝓔) : Prop where
  config : ∀ b ∈ bondsIn 𝔖.X, AnalyticAt ℂ (fun q ↦ ((I q).config b.1 b.2 : Mat)) p
  move : ∀ b ∈ bondsIn 𝔖.X, AnalyticAt ℂ (fun q ↦ (I q).move b.1 b.2) p
  exponent : ∀ i hi, ∀ b ∈ 𝔖.D'.layerBonds i hi, b ∈ S.bondsWithin i hi 𝔖.Y →
    AnalyticAt ℂ (fun q ↦ (I q).exponent i b.1 b.2) p

/-- **The field and the transformation of `lem:collar-flow` as functions of the data** (Core), with
all its conclusions: `IsCollarFlow` at every admissible argument, the holomorphy, and the values in
`G` and `𝔤`. -/
structure IsCollarFlowMap (ϑ Cfl cg : ℝ) (Cβ : ℝ → ℝ) (U : SupportField G 𝔖.X)
    (Z : MinimiserCentre G S) (t : ℝ) (y : FlowArgument N S → Form1 N S.size)
    (g : FlowArgument N S → Site S.size → GLN) : Prop where
  isCollarFlow : ∀ τ₀ I, 𝔖.IsFlowArgument hG ν ϑ U Z τ₀ I →
    𝔖.IsCollarFlow hG ν Cfl cg Cβ U Z t τ₀ I (y I) (g I)
  /-- `𝔶` and `g` are holomorphic in the parameters on which `W₀`, `𝒜` and `E` depend
  holomorphically. -/
  holomorphic : ∀ (𝓔 : Type) [NormedAddCommGroup 𝓔] [NormedSpace ℂ 𝓔]
    (I : 𝓔 → FlowArgument N S) (p : 𝓔),
    (∀ᶠ q in nhds p, ∃ τ₀, 𝔖.IsFlowArgument hG ν ϑ U Z τ₀ (I q)) → 𝔖.IsHolomorphicAt I p →
    (∀ b ∈ bondsIn 𝔖.X, AnalyticAt ℂ (fun q ↦ y (I q) b.1 b.2) p) ∧
      ∀ x ∈ 𝔖.Y, AnalyticAt ℂ (fun q ↦ (g (I q) x : Mat)) p
  /-- For a gauge field `W₀`, `g₀` with values in `G` and `𝒜`, `E` with values in `𝔤`, the values
  of `g` are in `G` and those of `𝔶` in `𝔤`. -/
  real : ∀ τ₀ I, 𝔖.IsFlowArgument hG ν ϑ U Z τ₀ I →
    (∀ b ∈ bondsIn 𝔖.X, I.config b.1 b.2 ∈ G.carrier) → (∀ x ∈ 𝔖.Y, I.gauge x ∈ G.carrier) →
    (∀ b ∈ bondsIn 𝔖.X, I.move b.1 b.2 ∈ G.lie) →
    (∀ i hi, ∀ b ∈ 𝔖.D'.layerBonds i hi, b ∈ S.bondsWithin i hi 𝔖.Y →
      I.exponent i b.1 b.2 ∈ G.lie) →
    (∀ x ∈ 𝔖.Y, g I x ∈ G.carrier) ∧ ∀ b ∈ bondsIn 𝔖.X, y I b.1 b.2 ∈ G.lie

/-- **`lem:collar-flow` in one setting** (Core), with the numbers `ϑ_col`, `C_fl`, `c_g` and
`C_fl(β)`: for every reference field `U` with a constant `t ≤ ϑ_col`, at every centre of `U`. -/
def HasCollarFlow (ϑ Cfl cg : ℝ) (Cβ : ℝ → ℝ) : Prop :=
  ∀ t ≤ ϑ, ∀ U : SupportField G 𝔖.X, IsReferenceField 𝔖 hG t U →
    ∀ Z : MinimiserCentre G S, 𝔖.IsReferenceCentre hr hG ν U Z →
    ∃ y g, 𝔖.IsCollarFlowMap hG ν ϑ Cfl cg Cβ U Z t y g

/-! #### The trivial field -/

variable {𝔖 hr hG ν}

/-- **The trivial centre is the centre of the trivial reference field** (Core, before
`eq:localised-minimiser`), where `thm:minimiser` holds on the support (`MinimalOrbit`) and the
trivial configuration is a base of the background field, as under `thm:background-field`
(`HasSupportMovedMinimiser.isSupportBackgroundBase_one`). -/
theorem isReferenceCentre_one {B₃ : ℝ} {Z : MinimiserCentre G S} (hd : Z.data = 1)
    (hf : Z.field = 1) (hR : 2 * S.L ≤ R' * S.L ^ e') (hY : 𝔖.D'.HasCollar 𝔖.Y)
    (H : MinimalOrbit hr 𝔖.D' 𝔖.Y hG ν.a₀v ν.a₁v B₃) (ha₀ : 0 ≤ ν.a₀v) (ha₁ : 0 ≤ ν.a₁v)
    (hbase : 𝔖.D'.IsSupportBackgroundBase hG 𝔖.Y ν.a₀v 1 1 Z.radius Z.bound)
    (hρ : ν.radius ≤ Z.radius) (hB : Z.bound = ν.bound) :
    𝔖.IsReferenceCentre hr hG ν 1 Z where
  isRegularData := hd ▸ (isRegularData_one hr 𝔖.D' 𝔖.Y).mono ha₁
  restrict_field := by
    rw [hd, hf, axialMinimiser_one hR (hY.containsLayerBlocks hR) hY.containsΩOneBonds H ha₀ ha₁
      (TransportRule.mean_transportsOne hr hG)]
    rfl
  isBase := by rwa [hd, hf]
  data_eq i hi b _ _ := by
    rw [hd, SupportField.extend_one_one, Data.averages_one]
  radius_le := hρ
  bound_eq := hB

/-- **The trivial configuration satisfies the hypotheses of `lem:collar-flow`** (Core), with
`𝐒₀ = 0`, `g₀ = 1`, `𝒜 = 0` and `E = 0`, at the trivial centre and with every constant
`0 ≤ τ₀ ≤ ϑ`. -/
theorem isFlowArgument_one {Z : MinimiserCentre G S} (hd : Z.data = 1) (hf : Z.field = 1)
    (hR : 2 * S.L ≤ R' * S.L ^ e') (hY : 𝔖.D'.HasCollar 𝔖.Y)
    (hbase : 𝔖.D'.IsSupportBackgroundBase hG 𝔖.Y ν.a₀v 1 1 Z.radius Z.bound)
    (hρ : 0 ≤ Z.radius) {τ₀ ϑ : ℝ} (hτ₀ : 0 ≤ τ₀) (hϑ : τ₀ ≤ ϑ) :
    𝔖.IsFlowArgument hG ν ϑ 1 Z τ₀ ⟨⟨1, 0, 1⟩, 0, fun _ _ _ ↦ 0⟩ := by
  have hdata : (ComplexData.piecewise (fun i hi ↦ S.bondsWithin i hi 𝔖.Y)
      (S.complexAverages (1 : Config N S.size)) Z.data.toComplex).toLayer 𝔖.D' =
        (1 : Data G S).toLayer 𝔖.D' := by
    rw [hd, Scales.complexAverages_one, ← ComplexData.toLayer_toComplex,
      show (1 : Data G S).toComplex = 1 from rfl, ComplexData.piecewise_self]
  refine ⟨⟨?_, ?_, ?_, fun _ _ ↦ one_mem _, fun _ _ ↦ rfl, fun x _ X ↦ ?_⟩, ⟨?_, ?_, ?_, ?_⟩, hϑ⟩
  · rw [SupportField.toConfig_extend_one_one]
    exact .zero hτ₀ fun x _ ↦ by simpa [current_one, ← Pi.zero_def] using hτ₀
  · obtain ⟨c, hc, H⟩ := DomainSeq.exists_isComplexAxialMinimiserDefined hG S.L
    rw [DomainSeq.IsMinimiserAtDefined, hdata, hd, hf]
    refine H rfl 𝔖.D' hR 𝔖.Y hY _ _ _ 1 1 hbase 0 le_rfl hc.le ?_ _ (fun c ↦ ?_) ?_ ?_
    · exact one_mem_regularFields le_rfl
    · simp
    · rw [layerRows_self]
      exact ⟨fun _ ↦ (G.lieCSubmodule hG).zero_mem, by simpa using hρ⟩
    · rw [layerRows_self, norm_zero, mul_zero]
      exact hc.le
  · intro b _
    rw [DomainSeq.minimiserAt, hdata, hd, DomainSeq.complexAxialMinimiser_self, hf]
    simp [Config.gauge]
  · constructor <;> simp [Ad] <;> nlinarith [norm_nonneg X]
  · exact fun _ _ ↦ (G.lieCSubmodule hG).zero_mem
  · exact fun _ _ _ _ _ ↦ (G.lieCSubmodule hG).zero_mem
  · exact fun _ _ _ _ _ _ ↦ rfl
  · intro x _
    rw [← unitNormOn_plusSites, unitNormOn_zero, dataNorm_zero, add_zero]
    exact hτ₀.trans hϑ

end Flow

end LocalisedSetting

/-! ### The refinements of the given sequence -/

section Refinements

variable {S : Scales} {e e' : ℕ} {he : e ≤ S.mT} {he' : e' ≤ S.mT} {R R' : ℕ}

/-- **A refinement of the given sequence on `Y'`** (Core, the paragraph of (G1) and (G2)), for a
domain `Y°` of the grid `g` (`π_n` in the Core), whose enlargement `Y°^∼` carries the fields.  The
block size `M_c = L^{e'}` and the separation of the refinement are those of the type of `𝔖.D'`, and
`M₁` is the distance of the first domain of a minimal sequence from the complement.  In (G1) the
cube of the points `p` with `|p - x|_∞ ≤ ¼σ` consists of the sites `z` with `4|z - x|_∞ ≤ σ`. -/
structure LocalisedSetting.IsRefinement (𝔖 : LocalisedSetting he R he' R') (M₁ n : ℕ)
    (g : CubeGrid S.size) (Y₀ : Finset (Site S.size)) : Prop where
  /-- The given sequence is `{Ω_i}_{i ≤ n}`. -/
  Ω_succ : 𝔖.D.Ω (n + 1) = ∅
  mem_domainSites : Y₀ ∈ g.domainSites
  Y_subset : 𝔖.Y ⊆ Y₀
  Ω_subset_minimalΩ : ∀ i, 𝔖.D'.Ω i ⊆ minimalΩ S e' M₁ Y₀ n i
  /-- (G1). -/
  exists_grid : ∀ x ∈ 𝔖.Y, 𝔖.D'.spacingAt x < 𝔖.D.spacingAt x / S.L →
    ∃ gσ : CubeGrid S.size, S.L ^ 𝔖.D.toDomSeq.sc x ≤ 2 * gσ.side ∧
      ∃ T, gσ.IsUnion T ∧ ∀ z, 4 * dinf z x ≤ gσ.side → (z ∈ 𝔖.Y ↔ z ∈ T)
  /-- (G2). -/
  X_eq : 𝔖.X = g.enlargeSites 1 Y₀

end Refinements

/-! ### `lem:collar-flow` -/

section CollarFlow

variable [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} {L : ℕ}
  (K : MinimiserConstants G r L) (hr : G.IsLogRadius r) (hG : G.LieInput)

/-- The numbers `a^v_0`, `a^v_1` of `thm:minimiser`, with the other numbers of `FlowNumbers`. -/
@[simps]
def MinimiserConstants.flowNumbers (ρ B₆ δ βd : ℝ) : FlowNumbers where
  a₀v := K.a₀v
  a₁v := K.a₁v
  radius := ρ
  bound := B₆
  rate := δ
  βd := βd

/-- **The numbers `ϑ_col`, `C_fl`, `c_g` and `C_fl(β)` of `lem:collar-flow`** (Core, the minimiser
along a change of the data), for the transport rule `m`, the numbers `K` of `thm:minimiser`, the
block size `M_c = L^{eMc}` of the localised sequences, and the numbers `ν`.  The given sequence
`{Ω_i}_{i ≤ n}`, `1 ≤ n ≤ k`, has a block size `L^e ≥ M_c` and a separation `R ≥ 27`.  The setting
is

* that of the text (`localised`): `Y'` is a connected union of cubes of `π_n` or of the grid of side
  `(M/L)a_n`, and the fields are given on `Y'^∼`, for the same grid.  Its side is `L^{eg}a_n` with
  `L^{eg} ≥ L M_c`, since `M ≥ L² M_c`; every such grid is the finer grid of a block size `M`;
* or a refinement on `Y' ⊆ Y°` for a domain `Y°` of `𝐃_n` (`refinement`), with a support as in
  `def:support` ("Lemmata […] hold for a refinement as they do for the sequence localised to a
  domain"). -/
structure MinimiserConstants.IsCollarFlowConstants (eMc : ℕ) (ν : FlowNumbers) (ϑ Cfl cg : ℝ)
    (Cβ : ℝ → ℝ) : Prop where
  pos : 0 < ϑ
  nonneg : 0 ≤ Cfl
  localised : ∀ {S : Scales}, S.L = L → ∀ {e R : ℕ} {he : e ≤ S.mT} (D : DomainSeq S e he R)
    (heMc : eMc ≤ S.mT) (heMc_le : eMc ≤ e) (hR : 27 ≤ R) (n : ℕ) (hn : n ≤ S.k), 1 ≤ n →
    ∀ (hD : D.Ω (n + 1) = ∅) (eg : ℕ) (heg : eg + n ≤ S.mT + S.k), eMc + 1 ≤ eg →
    ∀ (hg : 2 * S.L ^ n ≤ (S.grid (eg + n) heg).side),
    ∀ Y ∈ (S.grid (eg + n) heg).domainSites,
    (D.localisedSetting eMc K.M₁ Y heMc heMc_le hR n hn hD (S.grid (eg + n) heg) hg).HasCollarFlow
      hr hG ν ϑ Cfl cg Cβ
  refinement : ∀ {S : Scales}, S.L = L → ∀ {e R : ℕ} {he : e ≤ S.mT} {heMc : eMc ≤ S.mT}
    (𝔖 : LocalisedSetting he R heMc 27), eMc ≤ e → 27 ≤ R → ∀ n ≤ S.k, 1 ≤ n →
    ∀ (eM : ℕ) (heM : eM + n ≤ S.mT + S.k), eMc + 2 ≤ eM → ∀ Y₀,
    𝔖.IsRefinement K.M₁ n (S.grid (eM + n) heM) Y₀ →
    (∃ heM₁, 𝔖.IsSupport K.eM₁ heM₁ K.R₂) →
    𝔖.HasCollarFlow hr hG ν ϑ Cfl cg Cβ

/-- **`lem:collar-flow`** (Core, the minimiser along a change of the data), as a proposition: there
are `ϑ_col > 0`, `C_fl`, `c_g` and, for `0 < β ≤ β_d`, a number `C_fl(β)` with the conclusions of
the lemma.  They depend on the numbers `K`, `eMc` and `ν` only, which `L` and `G` fix in the
Core. -/
def MinimiserConstants.CollarFlow (eMc : ℕ) (ν : FlowNumbers) : Prop :=
  ∃ (ϑ Cfl cg : ℝ) (Cβ : ℝ → ℝ), K.IsCollarFlowConstants hr hG eMc ν ϑ Cfl cg Cβ

end CollarFlow

end CoreLean.WilsonLoop
