module

public import CoreLean.WilsonLoop.Core.BoxDenominatorDefs
public import CoreLean.WilsonLoop.Core.LumpedTerm
public import CoreLean.WilsonLoop.Core.ROperationNewTerm
public import CoreLean.WilsonLoop.Core.ReadsTerms
public import CoreLean.WilsonLoop.Core.WilsonBodyOuterAtConstructionPairs

/-!
# The relic term of a component which the operation treats

Core (`BALABAN_CORE.tex`), `thm:r-operation`(v), `def:left-behind`: a component `X` of the second class leaves the relic region `(X, n)` and its lumped term `𝖥_X` as the relic term of this region. The domain of `𝖥_X` consists of the pairs over which the
configurations of the chains lie in the domains of the terms (`prop:chain-membership`(iii)). At the real pairs these conditions are collected here.

* `LumpedNumbers`: the numbers which the conditions depend on; they are chosen with the constants of the construction.
* `StepFrame.IsLumpedAt`: the conditions on the configurations of the chain of the body at a real pair with the gauge field `U`.
* `DensityTerm.ComponentForm.ROperationData.IsLumped`: at every real argument of its domain, at the fields of the history set, the relic term of a treated component is the lumped term at such configurations.

The fields `B'` and `B_j` of the component enter `StepFrame.IsLumpedAt` through their bounds only. The density `𝐑ϱ` determines the values of the new terms by the integral of `StepFrame.IsOperationOf`; the clause here says what the relic term consists of.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks Cubes CubeGrid Label

/-- **The numbers of the lumped terms** (Core, `def:left-behind`, `lem:component-hypotheses`), which depend on the constants of the construction other than `γ`. -/
structure LumpedNumbers where
  /-- The smallness of the critical set of the boxes, `c₉ M⁻¹⁰` of `prop:free-data`. -/
  smallness : ℝ
  /-- The numbers `c₉`, `B₈` of `prop:free-data`. -/
  c₉ : ℝ
  B₈ : ℝ
  /-- The numbers of `thm:background-field`. -/
  Kd : BackgroundFieldNumbers
  /-- The plaquettes of the averages of a pair are at most `εf α_{0,n}` (`lem:component-hypotheses`(i)). -/
  εf : ℝ
  /-- The configurations at which the terms are read are regular with the constant `α` (`prop:lower-scale-chain`). -/
  α : ℝ
  /-- The factor and the rates of the bound of the action outside the inner part (`prop:lumped-real`, `ω'_T`). -/
  A : ℝ
  δ₂ : ℝ
  δ₅ : ℝ

/-- The numbers stand for the smallness of the boxes, which is the only one that the measures of the operation depend on. -/
instance : Coe LumpedNumbers ℝ := ⟨LumpedNumbers.smallness⟩

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem} {n : ℕ}

/-- **The configurations of the chain of the body of a component at a real pair** (Core, `def:left-behind`, `def:chain-pair`, `lem:component-hypotheses`(i), (ii)), for the gauge field `U` of the pair: with the centres `𝒵`, the fields `φ` of the components, the forms `H₁`, `H₂`, `H₃` of the
chain, its third configuration `c₁`, the data `W` of the last stage, and the averages `V` of the pair, the fields of `X` are real and small, the hypotheses of `lem:wilson-tail` hold, and the configurations lie in the domains of the terms of the old and of the new label. -/
structure StepFrame.IsLumpedAt (Φ : StepFrame C G) (ν : LumpedNumbers) (op : ℕ → ROperationParams) (hL : 28 ≤ C.L) (t : CoreTerm C G n) (R : Finset (C.pi n t.label.ord_le).Idx → SignedPerm (Fin 4)) {𝒳 : Finset (Finset (C.pi n t.label.ord_le).Idx)}
    (h𝒳 : t.label.AreSmallOld (op n).toOperationParams 𝒳) {X : Finset (C.pi n t.label.ord_le).Idx} (hX : X ∈ 𝒳) {P' : Type*} (T' : TermAction N C P') (ℓ' : Label C n) (x : t.Field) (U : GField G C.size) (𝒵 : t.label.BodyCentre (op n).toOperationParams G (Φ.c.stageNumbers Φ.s.g).cubeTest.hG)
    (c₁ : GField G C.size) (φ : Finset (C.pi n t.label.ord_le).Idx → ComponentFields C n (op n).toOperationParams G) (H₁ H₂ H₃ : Form1 N C.size) (W : Data G C.toScales) (V : GField G (C.cellNum n)) : Prop where
  /-- The field of the label is that of the old term. -/
  old_eq : (φ X).old = t.data x
  /-- The test function `χ_{h,1/2}` of the old region does not vanish at this field (`def:box-fluctuation`(v)). -/
  old_tested : t.label.boxHalfFactorAt (op n) X (Φ.c.stageNumbers Φ.s.g) (φ X).old ≠ 0
  /-- `V` are the averages of the pair on the bonds outside the box. -/
  average_eq : ∀ b ∈ C.outerBonds n t.label.ord_le ((C.pi n t.label.ord_le).unionSites X) (t.label.treatedBox (op n).toOperationParams X), C.complexAverages U.toConfig n b.1 b.2 = V b.1 b.2
  /-- The fields of the component are real and small. -/
  isRealFields : (h𝒳 X hX).IsRealFields hL (Φ.c.stageNumbers Φ.s.g) (ν.εf * Φ.s.α₀ n) V (φ X).old (φ X).box (𝒵.label X).coord
  /-- `W` are the data of the last stage. -/
  data_eq : W.toComplex = (h𝒳 X hX).lastStageDataAt hL (Φ.c.stageNumbers Φ.s.g) Φ.c.minimiser ν.Kd ν.c₉ ν.B₈ (ν.εf * Φ.s.α₀ n) (R X) V V.toConfig (φ X).box (φ X).old.toComplex
  /-- The data and the configuration of the label are real and regular. -/
  isRealLabelAt : h𝒳.IsRealLabelAt hL (Φ.c.stageNumbers Φ.s.g) R ν.smallness hX 𝒵 φ U.toConfig (2 * (op n).aStar) V W
  /-- `c₁` is the third configuration of the chain. -/
  body_eq : EqOnBondsIn (t.label.bodyDomain X 0) (h𝒳.bodyConfig hL (Φ.c.stageNumbers Φ.s.g) R ν.smallness X 𝒵 U.toConfig φ H₁ H₂ H₃) c₁.toConfig
  /-- The hypotheses of `lem:wilson-tail`. -/
  tail : h𝒳.HasWilsonTailAt hL (Φ.c.stageNumbers Φ.s.g) R ν.smallness X 𝒵 U φ H₁ H₂ H₃ 0 (2 * (C.L : ℝ) ^ 2 * Φ.c.minimiser.B₃ * (op n).aStar)
  /-- The action outside the inner part is small. -/
  outer : h𝒳.HasWilsonBodyOuterBound hL (Φ.c.stageNumbers Φ.s.g) R ν.smallness X 𝒵 U.toConfig φ H₁ H₂ H₃ ν.A ν.δ₂ ν.δ₅ (op n).aStar (2 * (C.L : ℝ) ^ 2 * Φ.c.minimiser.B₃ * (op n).aStar)
  /-- The gauge fixing functions of the stages are formed at fields with values in `G`, near `1` inside the blocks. -/
  stage_mem : ∀ m : Fin (op n).depth, ∀ μ y, (h𝒳 X hX).pairLabelData hL (Φ.c.stageNumbers Φ.s.g) (𝒵.label X) W.toComplex (𝒵.label X).coord.toForms m ((op n).oldOrder n + m) μ y ∈ G.carrier
  norm_stage_sub_one_le : ∀ m : Fin (op n).depth, ∀ z ∈ t.label.stageGaugeSites (op n).toOperationParams X ((op n).oldOrder n + m) ((h𝒳 X hX).isActive.oldOrder_add_lt m.2),
    ∀ b ∈ bondsIn (C.blockPts (((h𝒳 X hX).isActive.oldOrder_add_lt m.2).trans_le t.label.ord_le) (CubeGrid.parent (C.cells _ (((h𝒳 X hX).isActive.oldOrder_add_lt m.2).trans_le t.label.ord_le).le) (C.cells _ (((h𝒳 X hX).isActive.oldOrder_add_lt m.2).trans_le t.label.ord_le)) z)),
      ‖((h𝒳 X hX).pairLabelData hL (Φ.c.stageNumbers Φ.s.g) (𝒵.label X) W.toComplex (𝒵.label X).coord.toForms m ((op n).oldOrder n + m) b.1 b.2 : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ blockTransportRadius C.L / 4
  /-- The tests of the box do not vanish. -/
  isBoxTested : t.label.IsBoxTested (op n) X (Φ.c.stageNumbers Φ.s.g) V
  /-- The terms of the old label are read at `c₁`, those of the new label at the pair. -/
  readsOld : Φ.ReadsTermsIn t.label t.action (t.label.bodyDomain X 0) ν.α c₁
  readsNew : Φ.ReadsTermsIn ℓ' T' (t.label.bodyDomain X 0) ν.α U
  boundary : ∀ j : Fin n, ∀ Y ∈ t.label.boundaryDomains j, t.label.readingSet j.2 Y ((t.bFamily j).support Y) ⊆ t.label.bodyDomain X 0 →
    (PairOn.ofCurrent (C.spacing 0) Φ.c.hG _ c₁.toConfig, 1, fun i : Fin (j + 1) ↦ t.formation.boundaryFields Φ.c.boundaryParams c₁ (i + 1)) ∈ (t.bFamily j).domain Y (t.fluct x) (t.pending x)
  relic : ∀ r (hr : r ∈ t.label.relics), r.2 ⊆ (C.pi n t.label.ord_le).unionSites X →
    (PairOn.ofCurrent (C.spacing 0) Φ.c.hG _ c₁.toConfig, 1, fun i : Fin r.1 ↦ t.formation.boundaryFields Φ.c.boundaryParams c₁ (i + 1)) ∈ t.relicArguments Φ.Sp r hr (t.fluct x) (t.pending x)

namespace DensityTerm.ComponentForm.ROperationData

variable {t : CoreTerm C G n} {f : t.ComponentForm} {op : ℕ → ROperationParams} (D : f.ROperationData (op n)) (hL : 28 ≤ C.L) {ρ : t.label.RChoice}

/-- **The relic terms of the components of the second class are their lumped terms** (Core, `thm:r-operation`(v), `def:left-behind`), for the action `𝒜` and the history set `S` of the new term, the couplings `D₀` of the density, and the number `γr` of the numbers `e(i, □)`: at the fields `y ∈ S`, at every real
argument `q` of the domain of the relic term of `(X, n)` at the rotation `1`, the term is the lumped term at a gauge field `U` with the values of `q`, at configurations which satisfy `StepFrame.IsLumpedAt`. -/
def IsLumped (Φ : StepFrame C G) (ν : LumpedNumbers) (γr : ℝ) (D₀ : DensityCouplings N C) (r : Finset (C.pi n t.label.ord_le).Idx → SignedPerm (Fin 4)) (𝒜 : TermAction N C (RPending f (op n) ρ)) (S : Set (f.RSpace (op n) hL ρ)) : Prop :=
  ∀ (h𝒳 : t.label.AreSmallOld (op n).toOperationParams ρ.treated) (X : Finset (C.pi n t.label.ord_le).Idx) (hX : X ∈ ρ.treated), ∀ y ∈ S,
    let B := 𝒜.relic (n, (C.pi n t.label.ord_le).unionSites X) t.label.ord_le
    ∀ q ∈ B.term.domain {B.cube} (t.fluct (D.basePoint y)) (D.rPending hL y), q.2.1 = 1 → BoundaryFamily.IsRealArg G q.1 (t.fluct (D.basePoint y)) q.2.1 q.2.2 →
      ∃ (U : GField G C.size) (𝒵 : t.label.BodyCentre (op n).toOperationParams G (Φ.c.stageNumbers Φ.s.g).cubeTest.hG) (c₁ : GField G C.size) (φ : Finset (C.pi n t.label.ord_le).Idx → ComponentFields C n (op n).toOperationParams G) (H₁ H₂ H₃ : Form1 N C.size) (W : Data G C.toScales)
        (V : GField G (C.cellNum n)), (∀ b, q.1.U b = U b.1.1 b.1.2) ∧
        Φ.IsLumpedAt ν op hL t r h𝒳 hX 𝒜 (t.label.rLabel ρ (C.lt_L_mul_R_of_le_L hL n)) (D.basePoint y) U 𝒵 c₁ φ H₁ H₂ H₃ W V ∧
        B.term {B.cube} q.1 (t.fluct (D.basePoint y)) (D.rPending hL y) q.2.1 q.2.2 =
          t.lumpedValue D₀ Φ.c 𝒜 (t.label.rLabel ρ (C.lt_L_mul_R_of_le_L hL n)) Φ.s.g op γr h𝒳 hL r ν.smallness hX 𝒵 U c₁ φ H₁ H₂ H₃ (t.fluct (D.basePoint y)) (t.pending (D.basePoint y)) W.toComplex V

end DensityTerm.ComponentForm.ROperationData

end CoreLean.WilsonLoop

end
