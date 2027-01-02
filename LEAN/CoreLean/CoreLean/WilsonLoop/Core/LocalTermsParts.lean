module

public import CoreLean.WilsonLoop.Core.AssignedTerm
public import CoreLean.WilsonLoop.Core.OperationNewAction

/-!
# The parts of the statements on the terms which the treated components leave behind

Core, `prop:r-local-terms`. The statements (i)–(v) are those on the action of the new label (`StepFrame.IsNewAction`), on the lumped terms (`StepFrame.LumpedPart`), on the functions of the other domains (`StepFrame.AssignedRest`), and the identity of the
exponents (`StepFrame.OperationTerms.HasSum`).
-/

@[expose] public section

open Finset MeasureTheory

open scoped Classical ENNReal NNReal Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages MultiscaleAverages WalkFamilies WalkLocal RetainedUnit PairConcrete

open Cubes CubeGrid CoreTerm DensityTerm.ComponentForm HistoryTests Label

namespace StepFrame

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem} {n : ℕ}
  (Φ : StepFrame C G) (hL : 28 ≤ C.L) (op : ℕ → ROperationParams) (ν : LumpedNumbers) (γr : ℝ) (D₀ : DensityCouplings N C)
  {t : FormedTerm C G n} (r : Finset (C.pi n t.1.label.ord_le).Idx → SignedPerm (Fin 4)) {ρ : t.1.label.RChoice}

/-- **The sum of the terms at the new background** (Core, `prop:r-local-terms`(i)), the clause `sum_eq` of `OperationTerms.IsLocal`. -/
def OperationTerms.HasSum (𝒯 : OperationTerms t (op n) ρ) : Prop :=
  ∀ x V, Φ.IsOperationPoint hL op ν t r ρ x V → let U := Φ.operationBackground hL t ρ x V; let F := t.1.fluct x; let p := operationPending t (op n) ρ x V; let h := fun i : Fin n ↦ Φ.operationBoundaryFields hL t ρ U (i + 1)
    ((∏ X ∈ ρ.treated, t.1.label.boxDensity (op n) X (Φ.c.stageNumbers Φ.s.g) (r X) ν.smallness V * t.1.operationGaugeFactor (op n) hL (Φ.c.stageNumbers Φ.s.g) X (r X) ν.smallness x : ℝ) : ℂ) *
        Complex.exp (t.1.exponent Φ.c D₀ x - Φ.newExponent hL D₀ t ρ 𝒯.action U F (t.1.pending x)) =
      ((∏ X ∈ ρ.treated, t.1.label.boxDensityCutoff (op n) X (Φ.c.stageNumbers Φ.s.g) (r X) ν.smallness V * t.1.operationTestFactor (op n) hL (Φ.c.stageNumbers Φ.s.g) X (r X) ν.smallness x : ℝ) : ℂ) *
        Complex.exp (∑ X : ρ.treated, ((t.1.label.boxGaussianLog (op n) X.1 (Φ.c.stageNumbers Φ.s.g) (r X.1) Φ.c.hG : ℂ) + (𝒯.lumped X).term {(𝒯.lumped X).cube} (PairOn.ofCurrent (C.spacing 0) Φ.c.hG _ U.toConfig) F p 1 h) +
          ∑ Y ∈ restDomains ρ, 𝒯.rest Y (PairOn.ofCurrent (C.spacing 0) Φ.c.hG _ U.toConfig) F p 1 h)

/-- **The clauses on the lumped terms** in `OperationTerms.IsLocal` (Core, `prop:r-local-terms`(i), (ii), (iv), (v)). -/
structure LumpedPart (𝒯 : OperationTerms t (op n) ρ) (h𝒳 : t.1.label.AreSmallOld (op n).toOperationParams ρ.treated) (hn : n ≤ Φ.D₀.toSeqDom.k) : Prop where
  /-- (i) The new background lies in the domains of the lumped terms. -/
  lumped_mem : ∀ x V, Φ.IsOperationPoint hL op ν t r ρ x V → ∀ X : ρ.treated, let U := Φ.operationBackground hL t ρ x V
    (PairOn.ofCurrent (C.spacing 0) Φ.c.hG _ U.toConfig, 1, fun i : Fin n ↦ Φ.operationBoundaryFields hL t ρ U (i + 1)) ∈ (𝒯.lumped X).term.domain {(𝒯.lumped X).cube} (t.1.fluct x) (operationPending t (op n) ρ x V)
  /-- (iv) The lumped term at the real arguments. -/
  lumped_eq : ∀ x V, Φ.IsOperationPoint hL op ν t r ρ x V → ∀ X : ρ.treated, ∀ q ∈ (𝒯.lumped X).term.domain {(𝒯.lumped X).cube} (t.1.fluct x) (operationPending t (op n) ρ x V), q.2.1 = 1 → BoundaryFamily.IsRealArg G q.1 (t.1.fluct x) q.2.1 q.2.2 →
    ∃ (U : GField G C.size) (𝒵 : t.1.label.BodyCentre (op n).toOperationParams G (Φ.c.stageNumbers Φ.s.g).cubeTest.hG) (c₁ : GField G C.size) (φ : Finset (C.pi n t.1.label.ord_le).Idx → ComponentFields C n (op n).toOperationParams G) (H₁ H₂ H₃ : Form1 N C.size)
      (W : Data G C.toScales) (V' : GField G (C.cellNum n)), (∀ b, q.1.U b = U b.1.1 b.1.2) ∧ Φ.IsLumpedAt ν op hL t.1 r h𝒳 X.2 𝒯.action (operationLabel hL t ρ) x U 𝒵 c₁ φ H₁ H₂ H₃ W V' ∧
      (𝒯.lumped X).term {(𝒯.lumped X).cube} q.1 (t.1.fluct x) (operationPending t (op n) ρ x V) q.2.1 q.2.2 =
        t.1.lumpedValue D₀ Φ.c 𝒯.action (operationLabel hL t ρ) Φ.s.g op γr h𝒳 hL r ν.smallness X.2 𝒵 U c₁ φ H₁ H₂ H₃ (t.1.fluct x) (t.1.pending x) W.toComplex V'
  /-- (ii), (v) The lumped term has the properties of a relic term of the region `(X, n)`, except the class of its families, which is in `lumped_variesBy`. -/
  lumped_cube : ∀ X : ρ.treated, C.IsMarkedCube n t.1.label.ord_le ((C.pi n t.1.label.ord_le).unionSites X.1) (𝒯.lumped X).cube
  lumped_shape : ∀ X : ρ.treated, (𝒯.lumped X).term.IsBoundaryShape G {{(𝒯.lumped X).cube}} (fun Y ↦ Φ.Sp.layerPairsIn n (operationLabel hL t ρ).Ω (fun i ↦ Φ.c.fR * Φ.c.α₀ i) (fun i ↦ Φ.c.fR * Φ.c.α₁ i) (operationLabel hL t ρ).support ((𝒯.lumped X).term.support Y))
    ((operationLabel hL t ρ).rotationLayers n t.1.label.ord_le) (Φ.radii (7 / 8)) (lumpedGeometry hL t ρ X.1) (t.1.formation.operation ρ (C.lt_L_mul_R_of_le_L hL n)).boundaryBonds
    fun _ ↦ Φ.rotationsNear n {(n, (C.pi n t.1.label.ord_le).unionSites X.1)} (7 / 8)
  lumped_admissible : ∀ (X : ρ.treated) F p, ∀ q ∈ (𝒯.lumped X).term.domain {(𝒯.lumped X).cube} F p, q.2.1 ∈ Φ.rotationsNear n {(n, (C.pi n t.1.label.ord_le).unionSites X.1)} (7 / 8)
  lumped_open : ∀ X : ρ.treated, (𝒯.lumped X).term.HasOpenDomains G {{(𝒯.lumped X).cube}} ((operationLabel hL t ρ).rotationLayers n t.1.label.ord_le) (Φ.radii (7 / 8)) (lumpedGeometry hL t ρ X.1)
    (t.1.formation.operation ρ (C.lt_L_mul_R_of_le_L hL n)).boundaryBonds fun _ ↦ Φ.rotationsNear n {(n, (C.pi n t.1.label.ord_le).unionSites X.1)} (7 / 8)
  lumped_real : ∀ X : ρ.treated, (𝒯.lumped X).term.IsRealAt G {(𝒯.lumped X).cube}
  lumped_bddAbove : ∀ X : ρ.treated, ∃ M : ℝ, ∀ F p, ∀ q ∈ (𝒯.lumped X).term.domain {(𝒯.lumped X).cube} F p, BoundaryFamily.IsRealArg G q.1 F q.2.1 q.2.2 → ((𝒯.lumped X).term {(𝒯.lumped X).cube} q.1 F p q.2.1 q.2.2).re ≤ M
  lumped_readsOn : ∀ X : ρ.treated, (𝒯.lumped X).term.ReadsOn {{(𝒯.lumped X).cube}} (operationLabel hL t ρ).support
  lumped_rotated : ∀ X : ρ.treated, (𝒯.lumped X).term.ReadsRotatedFields G {{(𝒯.lumped X).cube}} fun _ ↦ C.relicAnchors (n, (C.pi n t.1.label.ord_le).unionSites X.1)
  /-- (v) Two values along a family of the constructions differ by at most `B₀ 𝒩_X`. -/
  lumped_variesBy : ∀ X : ρ.treated, (𝒯.lumped X).term.VariesBy {(𝒯.lumped X).cube} (Φ.Sp.relicFamiliesIn n (operationLabel hL t ρ).support ((𝒯.lumped X).term.support {(𝒯.lumped X).cube})) (Φ.c.B₀ * Φ.Sp.relicNumber (n, (C.pi n t.1.label.ord_le).unionSites X.1))
  /-- (v) The lumped term is defined at the moved pairs, with the rotations. -/
  lumped_defined : ∀ X : ρ.treated, Φ.ContainsMovedPairs hn (operationLabel hL t ρ) (t.1.formation.operation ρ (C.lt_L_mul_R_of_le_L hL n)) (lumpedGeometry hL t ρ X.1) (𝒯.lumped X).term {(𝒯.lumped X).cube} {(n, (C.pi n t.1.label.ord_le).unionSites X.1)} (7 / 8)

variable {Φ hL op ν γr D₀ r}

/-- **The statements of `prop:r-local-terms` from their parts.** -/
theorem OperationTerms.isLocal_of_parts {𝒯 : OperationTerms t (op n) ρ} {h𝒳 : t.1.label.AreSmallOld (op n).toOperationParams ρ.treated} {hn : n ≤ Φ.D₀.toSeqDom.k} {α κ' : ℝ} (h₁ : Φ.IsNewAction hL op γr t ρ 𝒯.action)
    (h₂ : Φ.LumpedPart hL op ν γr D₀ r 𝒯 h𝒳 hn) (h₃ : Φ.AssignedRest hL op ν r 𝒯 hn α κ') (h₄ : 𝒯.HasSum Φ hL op ν D₀ r) : 𝒯.IsLocal Φ hL op ν γr D₀ r h𝒳 hn α κ' where
  isNewAction := h₁
  sum_eq := h₄
  lumped_mem := h₂.lumped_mem
  lumped_eq := h₂.lumped_eq
  lumped_cube := h₂.lumped_cube
  lumped_shape := h₂.lumped_shape
  lumped_admissible := h₂.lumped_admissible
  lumped_open := h₂.lumped_open
  lumped_real := h₂.lumped_real
  lumped_bddAbove := h₂.lumped_bddAbove
  lumped_readsOn := h₂.lumped_readsOn
  lumped_rotated := h₂.lumped_rotated
  lumped_variesBy := h₂.lumped_variesBy
  lumped_defined := h₂.lumped_defined
  rest_mem := h₃.rest_mem
  rest_isBounded := h₃.rest_isBounded
  rest_width := h₃.rest_width
  rest_admissible := h₃.rest_admissible
  rest_open := h₃.rest_open
  rest_real := h₃.rest_real
  rest_readsOn := h₃.rest_readsOn
  rest_rotated := h₃.rest_rotated
  rest_defined := h₃.rest_defined

end StepFrame

end CoreLean.WilsonLoop

end
