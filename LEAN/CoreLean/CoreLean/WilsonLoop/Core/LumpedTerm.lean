module

public import CoreLean.WilsonLoop.Core.AttachedNumbers
public import CoreLean.WilsonLoop.Core.LabelDataOrdersSum
public import CoreLean.WilsonLoop.Core.TermsInSet
public import CoreLean.WilsonLoop.Core.WilsonPartRealBound

/-!
# The lumped term of a component at a real pair

Core (`BALABAN_CORE.tex`), `def:left-behind`: the lumped term `𝖥_X` of a component `X` which the operation treats is the sum of the terms (K0)–(K7) with index domains in the body `𝖻_X`. This file defines it at a pair with values in `G`,
as a function of the configurations of the chain of the body.

* `Label.readingSet`: the reading set `X'_♮` of a boundary term.
* `TermAction.boundaryPartIn`, `TermAction.relicPartIn`: the boundary terms whose reading sets lie in a set, and the relic terms of the relic regions in a set.
* `Label.bodyOuterSites`, `Label.AreSmallOld.bodyOuterAction`: the terms of the action outside the inner part.
* `Label.IsSmallOld.stageGaugeLog`: the gauge fixings of the stages with their normalisations.
* `CoreTerm.lumpedValue`: the lumped term.

## Implementation notes

* **The weights and the Jacobians.** The Core integrates over the coordinates of the stages, so that the weights (K5) and the Jacobians of (K6) are in the exponent. Here the measure of the new term keeps the density of the old one in the old fields
  (`IsOperationWeights.second`), which contains both, and the lumped term does not contain them. At the background of the term the two integrands agree.
* **The constants of (K6) and (K7).** The constants `L^{3d}` of the outer central bonds belong to the numbers of the term (`CoreTerm.stepNumber`), and the constant of the box to those of its relic region.
* **The cubes outside the inner part.** The Core forms the pieces of the term of the action of a cube `Δ` with the set `Δ^∼`, and those with nonempty triples inside the body belong to `𝖥_X`. Here the cubes with `Δ^∼ ⊆ 𝖻_X` are read with the body, as the
  function of the third configuration on `𝖻_X` in the last paragraph of `def:wilson-part`; every piece with a nonempty triple leaves the body then. The value at the parameters one is `bodyOuterAction`.
* **The reading set.** That of the Core adds the layer of cubes only at the anchors and at the bonds with a boundary field. Here it is added at every cube of the support.
* **The relic terms.** The reading set of the relic term of a region `(X_r, m)` lies in the body `𝖻_X` if and only if `X_r ⊆ X`, because the relic regions are far from the other components. The second condition is the definition here.
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks Cubes CubeGrid Label

variable {N : ℕ} {C : CubeSystem} {n : ℕ}

namespace Label

/-- **The reading set `X'_♮`** of a term of the scale `j` with the domain `X` and the support `S` (Core, `def:term-pieces`): the set in `π_n` of the domain, and the cubes of `π_n` which meet the support with one layer of cubes. -/
def readingSet (ℓ : Label C n) {j : ℕ} (hj : j ≤ n) (X : Finset (C.pi j (hj.trans ℓ.ord_le)).Idx) (S : Finset (Site C.size)) : Finset (Site C.size) :=
  C.scaleSet hj ℓ.ord_le X ∪ (C.pi n ℓ.ord_le).enlargeSites 1 S

/-- **The cubes of the body outside the inner part** (Core, `def:left-behind`(K4)): the sites of the cubes `Δ` of `π_n` with `Δ^∼ ⊆ 𝖻_X` which do not lie in `X^{∼1}`. -/
def bodyOuterSites (ℓ : Label C n) (X : Finset (C.pi n ℓ.ord_le).Idx) : Finset (Site C.size) :=
  (C.pi n ℓ.ord_le).unionSites (univ.filter fun q => (C.pi n ℓ.ord_le).unionSites (enlarge {q}) ⊆ ℓ.bodyDomain X 0 ∧ Disjoint ((C.pi n ℓ.ord_le).unionSites {q}) (ℓ.componentNbhd X 1))

end Label

namespace TermAction

variable {P : Type*} (T : TermAction N C P) {ℓ : Label C n} {G : GaugeGroup N} (a : ℂ) (hG : G.LieInput) (Y : Finset (Site C.size))

variable (ℓ) in
/-- **The boundary terms which count in `Y`** (Core, `def:left-behind`(K1), (K2)): those with their reading sets in `Y`, at the rotation `1`. -/
def boundaryPartIn (U : Config N C.size) (F : ScaleForms N C.size) (p : P) (h : ScaleForms N C.size) : ℂ :=
  ∑ j : Fin n, ∑ X ∈ ℓ.boundaryDomains j with ℓ.readingSet j.2 X ((T.B (j + 1) (ℓ.succ_le_k j)).support X) ⊆ Y,
    T.B (j + 1) (ℓ.succ_le_k j) X (PairOn.ofCurrent a hG _ U) F p 1 fun i ↦ h (i + 1)

variable (ℓ) in
/-- **The relic terms of the relic regions in `Y`** (Core, `def:left-behind`(K2)), at the rotation `1`. -/
def relicPartIn (U : Config N C.size) (F : ScaleForms N C.size) (p : P) (h : ScaleForms N C.size) : ℂ :=
  ∑ r ∈ ℓ.relics.attach with r.1.2 ⊆ Y,
    (T.relic r.1 (ℓ.relic_scale_le_k r.2)).term {(T.relic r.1 (ℓ.relic_scale_le_k r.2)).cube} (PairOn.ofCurrent a hG _ U) F p 1 fun i ↦ h (i + 1)

end TermAction

namespace Label

variable {G : GaugeGroup N} [NeZero N] [CompactSpace G.carrier] {ℓ : Label C n} {P : ROperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx}

/-- **The gauge fixings of the stages in `X`** (Core, `def:left-behind`(K6)): `-∑_m (g_j⁻² 𝐆(𝖯_j, V^{(m)}_j) + (L⁴ - 1) #𝖯_j log z_j)`, `j = h + m`, at the data `V` of the last stage and the scaled coordinates `B`, with the thresholds `ε` of the normalisations. -/
def IsSmallOld.stageGaugeLog (hX : ℓ.IsSmallOld P.toOperationParams X) (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G) (Z : ℓ.RealCentre P.toOperationParams X 𝔫.cubeTest.hG) (B : ℓ.StageCoordinates P.toOperationParams X 𝔫.cubeTest.hG)
    (ε : ℕ → ℝ) (V : ComplexData N C.toScales) : ℂ :=
  -∑ m : Fin P.depth, (hX.pairStageGaugeAction hL 𝔫 Z B V m +
    (((C.L ^ 4 - 1) * #(ℓ.stageGaugePoints P.toOperationParams X (P.oldOrder n + m) (hX.isActive.oldOrder_add_lt m.2)) : ℕ) * Real.log (gaugeNormalisation G (𝔫.g (P.oldOrder n + m)) (ε (P.oldOrder n + m))) : ℝ))

/-- **The action of the body outside the inner part** (Core, `def:left-behind`(K4)): `-A(g''⁻² χ, c₁) + g_n⁻² A(χ, c₃^full)`, `χ` the indicator of `bodyOuterSites`. -/
def AreSmallOld.bodyOuterAction {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} (h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳) (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G) (R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)) (s : ℝ)
    (X : Finset (C.pi n ℓ.ord_le).Idx) (φ : ℕ → Site C.size → ℝ) (𝒵 : ℓ.BodyCentre P.toOperationParams G 𝔫.cubeTest.hG) (U : Config N C.size) (f : Finset (C.pi n ℓ.ord_le).Idx → ComponentFields C n P.toOperationParams G)
    (H₁ H₂ H₃ : Form1 N C.size) : ℂ :=
  -plaquetteAction (fun p ↦ invCouplingSq 𝔫.g φ n p.1 * (ℓ.bodyOuterSites X : Set (Site C.size)).indicator 1 p.1) (h𝒳.bodyConfig hL 𝔫 R s X 𝒵 U f H₁ H₂ H₃) +
    ((𝔫.g n ^ 2)⁻¹ : ℝ) * plaquetteAction (fun p ↦ (ℓ.bodyOuterSites X : Set (Site C.size)).indicator 1 p.1) (h𝒳.fullConfig hL 𝔫 X 𝒵 U)

end Label

namespace CoreTerm

variable {G : GaugeGroup N} [NeZero N] [CompactSpace G.carrier] (t : CoreTerm C G n) (D : DensityCouplings N C) (c : DensityConstants C G)

/-- **The terms of the effective action of a term which count in the body `Y` of a component with the sites `X`** (Core, `def:left-behind`(K1), (K2)), at a gauge field `U` with its boundary fields, the fluctuation fields `F`, and the pending variables `p`. -/
def termsIn (Y X : Finset (Site C.size)) (U : GField G C.size) (F : ScaleForms N C.size) (p : t.Pending) : ℂ :=
  t.action.regularPartIn D t.label (C.spacing 0) c.hG Y U.toConfig + t.action.rPartIn t.label (C.spacing 0) c.hG Y U.toConfig +
    t.action.boundaryPartIn t.label (C.spacing 0) c.hG Y U.toConfig F p (t.formation.boundaryFields c.boundaryParams U) +
      t.action.relicPartIn t.label (C.spacing 0) c.hG X U.toConfig F p (t.formation.boundaryFields c.boundaryParams U)

variable {P' : Type*} (T' : TermAction N C P') (ℓ' : Label C n) (g : ℕ → ℝ) (op : ℕ → ROperationParams) (γr : ℝ) {𝒳 : Finset (Finset (C.pi n t.label.ord_le).Idx)}
  (h𝒳 : t.label.AreSmallOld (op n).toOperationParams 𝒳) (hL : 28 ≤ C.L) (R : Finset (C.pi n t.label.ord_le).Idx → SignedPerm (Fin 4)) (s : ℝ) {X : Finset (C.pi n t.label.ord_le).Idx} (hX : X ∈ 𝒳)
  (𝒵 : t.label.BodyCentre (op n).toOperationParams G (c.stageNumbers g).cubeTest.hG)

/-- **The lumped term `𝖥_X` of a component at a real pair** (Core, `def:left-behind`), for the gauge field `U` of the pair, the fields `f` of the component, the forms `H₁`, `H₂`, `H₃` of the chain of the body, and the third configuration `c₁` of this chain. The new
label is `ℓ'` with the action `T'`; `F` and `p` are the fluctuation fields and the pending variables of the old term, `W` is the data of the last stage, and `V` the averages of the order `n` of the pair. The summands are the numbers (K0), the terms (K1)–(K3), the
Wilson part and the action outside the inner part (K4), the gauge fixings of (K6), and the remainder of the denominator (K7). -/
def lumpedValue (U c₁ : GField G C.size) (f : Finset (C.pi n t.label.ord_le).Idx → ComponentFields C n (op n).toOperationParams G) (H₁ H₂ H₃ : Form1 N C.size) (F : ScaleForms N C.size) (p : t.Pending) (W : ComplexData N C.toScales)
    (V : GField G (C.cellNum n)) : ℂ :=
  (t.attachedNumbers c g op γr ((C.pi n t.label.ord_le).unionSites X) : ℝ) +
    (t.termsIn D c (t.label.bodyDomain X 0) ((C.pi n t.label.ord_le).unionSites X) c₁ F p -
      (T'.regularPartIn D ℓ' (C.spacing 0) c.hG (t.label.bodyDomain X 0) U.toConfig + T'.rPartIn ℓ' (C.spacing 0) c.hG (t.label.bodyDomain X 0) U.toConfig)) +
    (h𝒳.wilsonPart hL (c.stageNumbers g) R s X t.action.cutoff 𝒵 U.toConfig f H₁ H₂ H₃ + h𝒳.bodyOuterAction hL (c.stageNumbers g) R s X t.action.cutoff 𝒵 U.toConfig f H₁ H₂ H₃) +
    (h𝒳 X hX).stageGaugeLog hL (c.stageNumbers g) (𝒵.label X) (𝒵.label X).coord (fun j ↦ (c.historyTests.ε j).toReal) W +
    (t.label.boxRemainder (op n) X (c.stageNumbers g) (R X) s c.hG V : ℝ)

end CoreTerm

end CoreLean.WilsonLoop

end
