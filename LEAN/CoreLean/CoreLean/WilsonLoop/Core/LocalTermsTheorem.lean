module

public import CoreLean.WilsonLoop.Core.ConstructionCredit

/-!
# The terms which the treated components leave behind

Core (`BALABAN_CORE.tex`), `prop:r-local-terms`, `cor:assigned-terms`, with the parts of `def:left-behind`, `cor:left-behind-pairs`, `prop:lumped-real`, `lem:lumped-oscillation`, `prop:lumped-rotations` which the proof of
`thm:r-operation` uses.

* `StepFrame.IsOperationPoint`: the fields `(x, V)` of a part of the operation: a field `x` of the old term and the new field `V`, at which no test vanishes.
* `StepFrame.OperationTerms`: the data: the kept action, the lumped terms `𝖥_X`, and the functions `𝖥°(Y)`.
* `StepFrame.IsNewAction`: the action of the terms of the new label.
* `StepFrame.OperationTerms.IsLocal`: the statements (i)–(v).
* `StepFrame.OperationTerms.AgreeIn`: the terms of two choices agree in a set.
* `StepFrame.Run.HasLocalTerms`: these statements for every term of a fresh density, every orientation, and every choice of the treated components.
* `exists_localTerms`: the proposition. Its proof is open.

## What is stated

* **(i)** `sum_eq`. The factors of the boxes and of the stages times the exponential of the old exponent minus the new one are the products of the tests times the exponential of the sum of the terms. This is the form in which the operation uses the
  identity. The numbers `𝖪_X` are in the constant of the new action (`IsNewAction.const_eq`), the constants of the box densities (`Label.boxGaussianLog`) are written separately.
* **(ii), (iii)** `rest_*`. The functions are those of `cor:assigned-terms`: the pieces of the terms with index domains in no body, collected on connected unions `Y` of cubes of `π_n`. The bounds of the pieces and their counts enter the operation
  only through the bound of these functions.
* **(iv)** `lumped_eq`: at the real arguments the lumped term is `CoreTerm.lumpedValue` at configurations with the properties `StepFrame.IsLumpedAt`, from which its real part is bounded (`exp_re_lumpedValue_le`).
* **Locality**: `OperationTerms.AgreeIn`, for two terms and two choices. The statement (iv) of `cor:assigned-terms` on the isometries, and the covariance under gauge transformations which move the fields of the components as well, are not part of the
  proposition and are not stated here.
* **(v)** `lumped_shape`, `lumped_variesBy`, `lumped_defined`, and `mass_le`, the bound of the integral of a component by the relative factor of its old region, before the bound `eq:large-field-factor` is used, as in `lem:operation-seeds`(iii).
-/

@[expose] public section

open Finset MeasureTheory

open scoped Classical ENNReal NNReal Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages MultiscaleAverages WalkFamilies WalkLocal RetainedUnit PairConcrete

open Cubes CubeGrid CoreTerm DensityTerm.ComponentForm HistoryTests Label

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem} {n : ℕ}

namespace StepFrame

/-- **The pending variables of the terms which an operation leaves behind**: those of the old term, and the fields of the treated components. -/
abbrev OperationPending (t : FormedTerm C G n) (P : ROperationParams) (ρ : t.1.label.RChoice) : Type := t.1.Pending × ∀ X : ρ.treated, t.2.RField P ρ X.1

/-- The pending variables at the field `x` of the old term and the new field `V`. -/
def operationPending (t : FormedTerm C G n) (P : ROperationParams) (ρ : t.1.label.RChoice) (x : t.1.Field) (V : GField G (C.cellNum n)) : OperationPending t P ρ :=
  (t.1.pending x, fun X => ((t.2.split x).2 ⟨X.1, ρ.treated_subset X.2⟩, fun b => V b.1.1 b.1.2))

/-- The new label of the operation. -/
abbrev operationLabel (hL : 28 ≤ C.L) (t : FormedTerm C G n) (ρ : t.1.label.RChoice) : Label C n := t.1.label.rLabel ρ (C.lt_L_mul_R_of_le_L hL n)

variable (Φ : StepFrame C G) (hL : 28 ≤ C.L) (op : ℕ → ROperationParams) (ν : LumpedNumbers) (γr : ℝ) (D₀ : DensityCouplings N C) (t : FormedTerm C G n) (r : Finset (C.pi n t.1.label.ord_le).Idx → SignedPerm (Fin 4)) (ρ : t.1.label.RChoice)

/-- **The new background** at the fields `(x, V)`: that of the new label at the new data, on the torus. -/
def operationBackground (x : t.1.Field) (V : GField G (C.cellNum n)) : GField G C.size :=
  (operationLabel hL t ρ).backgroundField Φ.c.cubeTest Φ.c.historyTests.𝔱 (ρ.newData (t.1.data x) V)

/-- The boundary fields of the new label at a gauge field. -/
def operationBoundaryFields (U : GField G C.size) : ScaleForms N C.size :=
  (t.1.formation.operation ρ (C.lt_L_mul_R_of_le_L hL n)).boundaryFields Φ.c.boundaryParams U

/-- **The fields of a part of the operation** (Core, `def:r-operation`, `lem:r-integrals`): a field `x` of the old term in its history set, and the new field `V`, equal to the old one on the bonds with no end in a box and to `1` on the trees of the boxes, at which
neither the test function of the old term, nor the tests of the stages, nor the cut-offs of the boxes, nor the tests of the components of the first class vanish. -/
structure IsOperationPoint (x : t.1.Field) (V : GField G (C.cellNum n)) : Prop where
  mem_history : x ∈ t.1.history
  testFunction_ne_zero : t.1.testFunction Φ.c x ≠ 0
  stageTest_ne_zero : ∀ X ∈ ρ.treated, t.1.operationTestFactor (op n) hL (Φ.c.stageNumbers Φ.s.g) X (r X) ν.smallness x ≠ 0
  boxCutoff_ne_zero : ∀ X ∈ ρ.treated, t.1.label.boxDensityCutoff (op n) X (Φ.c.stageNumbers Φ.s.g) (r X) ν.smallness V ≠ 0
  eq_toBlock : ∀ b : Fin 4 × Site (C.cellNum n), (∀ X ∈ ρ.treated, b ∉ t.1.label.treatedBoxBonds (op n) X) → V b.1 b.2 = t.1.toBlock x b.1 b.2
  eq_one : ∀ X ∈ ρ.treated, ∀ b ∈ t.1.label.boxGaugeTreeAt (op n) X (r X), V b.1 b.2 = 1
  firstClass : ∀ X ∈ ρ.first, t.1.label.componentTest X Φ.c.historyTests V ≠ 0

/-- **The action of the terms of the new label** (Core, `thm:r-operation`(ii), `def:left-behind`, the set `𝒯_new`), before the new terms of the scale `n` are added: the families of `𝐑`-terms are the old ones, the boundary terms are those whose supports meet
no treated component, and the relic terms of the regions which stay are the old ones. The constant contains the numbers `𝖪_X` of (K0). -/
structure IsNewAction (𝒜 : TermAction N C t.1.Pending) : Prop where
  cutoff : (operationLabel hL t ρ).AreCutoffs 𝒜.cutoff
  cutoff_eq : ∀ Y ∈ t.1.label.largeComponents, Y ∉ ρ.treated → ∀ j ≤ n, ∀ x ∈ (C.pi n t.1.label.ord_le).unionSites Y, 𝒜.cutoff j x = t.1.action.cutoff j x
  R_eq : ∀ j hj, 𝒜.R j hj = t.1.action.R j hj
  collection : 𝒜.IsCollection (operationLabel hL t ρ) Φ.c.collection
  boundary : ∀ j : Fin n, ∀ X ∈ (operationLabel hL t ρ).boundaryDomains j,
    if Disjoint ((t.1.bFamily j).support X) ρ.region then X ∈ t.1.label.boundaryDomains j ∧ ∀ p, (𝒜.B (j + 1) (t.1.label.succ_le_k j)).SameTermAt (t.1.bFamily j) X X p p
    else (𝒜.B (j + 1) (t.1.label.succ_le_k j)).VanishesAt X
  relic_eq : ∀ q hq, ¬ q.2 ⊆ ρ.region → 𝒜.relic q hq = t.1.action.relic q hq
  const_eq : 𝒜.const = t.1.action.const + ∑ X ∈ ρ.treated, t.1.attachedNumbers Φ.c Φ.s.g op γr ((C.pi n t.1.label.ord_le).unionSites X)

/-- **The exponent of the new term without the new terms of the scale `n`**, at the gauge field `U`: the action of the new label, and the relic terms of the regions which stay. -/
def newExponent (𝒜 : TermAction N C t.1.Pending) (U : GField G C.size) (F : ScaleForms N C.size) (p : t.1.Pending) : ℂ :=
  𝒜.eval D₀ (operationLabel hL t ρ) (C.spacing 0) Φ.c.hG U.toConfig F p (Φ.operationBoundaryFields hL t ρ U) +
    ∑ q ∈ t.1.label.relics.attach with ¬ q.1.2 ⊆ ρ.region, (t.1.relicTerm q.1 q.2).term {(t.1.relicTerm q.1 q.2).cube} (PairOn.ofCurrent (C.spacing 0) Φ.c.hG _ U.toConfig) F p 1 fun i ↦ Φ.operationBoundaryFields hL t ρ U (i + 1)

/-! ### The sets of the terms -/

/-- The treated components `X` for which `Y` meets `X^∼`, the enlargement by one layer of cubes of `𝗋_n`. -/
def nearTreated {t : FormedTerm C G n} (ρ : t.1.label.RChoice) (Y : Finset (C.pi n t.1.label.ord_le).Idx) : Finset (Finset (C.pi n t.1.label.ord_le).Idx) :=
  ρ.treated.filter fun X ↦ ¬ Disjoint ((C.pi n t.1.label.ord_le).unionSites Y) (t.1.label.componentNbhd X 1)

/-- **The domains of the functions `𝖥°(Y)`** (Core, `cor:assigned-terms`(ii)): the connected unions of cubes of `π_n` which meet the set `X^∼` of a treated component. -/
def restDomains {t : FormedTerm C G n} (ρ : t.1.label.RChoice) : Finset (Finset (C.pi n t.1.label.ord_le).Idx) :=
  (Cubes.domains (C.pi n t.1.label.ord_le).num).filter fun Y ↦ (nearTreated ρ Y).Nonempty

/-- **The set on which `𝖥°(Y)` reads the pair** (Core, `cor:assigned-terms`(ii)): the support of a boundary term of the old label, and the bodies `𝖻_X^{∼3}` of the treated components near `Y`. -/
def restGeometry {t : FormedTerm C G n} (ρ : t.1.label.RChoice) : BoundaryGeometry (C.pi n t.1.label.ord_le) :=
  { t.1.label.boundaryGeometry n t.1.label.ord_le with
    support := fun w k Y ↦ t.1.label.boundarySupport n t.1.label.ord_le w k Y ∪ (nearTreated ρ Y).biUnion fun X ↦ t.1.label.bodyDomain X 3 }

/-- **The set on which the lumped term of `X` reads the pair**: that of a relic term of the new label for a component of the second class, and the body `𝖻_X^{∼3}` for one of the first class, which is no region of the new label. -/
def lumpedGeometry (X : Finset (C.pi n t.1.label.ord_le).Idx) : BoundaryGeometry (C.pi n t.1.label.ord_le) :=
  if X ∈ ρ.first then { t.1.label.boundaryGeometry n t.1.label.ord_le with support := fun _ _ _ ↦ t.1.label.bodyDomain X 3 } else (operationLabel hL t ρ).boundaryGeometry n t.1.label.ord_le

/-- **The regions at whose anchors the rotation of `𝖥°(Y)` is bounded** (Core, `eq:anchor-rotation`): the relic regions near `Y` which stay, and the treated components near `Y`. -/
def restRegions {t : FormedTerm C G n} (ρ : t.1.label.RChoice) (Y : Finset (C.pi n t.1.label.ord_le).Idx) : Finset (ℕ × Finset (Site C.size)) :=
  (t.1.label.nearRelics n ((C.pi n t.1.label.ord_le).unionSites (Cubes.enlargeIter 3 Y))).filter (¬ ·.2 ⊆ ρ.region) ∪ (nearTreated ρ Y).image fun X ↦ (n, (C.pi n t.1.label.ord_le).unionSites X)

/-- The rotations of a term of the scale `n` which are close to `1` at the anchors of the regions `𝒬`, with the margin `lam`. -/
def rotationsNear (n : ℕ) (𝒬 : Finset (ℕ × Finset (Site C.size))) (lam : ℝ) : Set (Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ) :=
  {s | ∀ q ∈ 𝒬, ∀ y ∈ C.relicAnchors q, AnchorBound (s y) (lam * (C.anchorConst * Φ.c.collection.ρ₂ q.1) * 2⁻¹ ^ (n - q.1))}

/-- The radii of the terms of the frame, with the margin `lam`. -/
def radii (lam : ℝ) : BoundaryRadii := ⟨Φ.c.rotationRadius, lam, Φ.c.boundaryFieldRadius⟩

/-- **A term of the scale `n` of the label `ℓ` is defined at the moved pairs of the constructions** (Core, `cor:left-behind-pairs`, `def:other-terms`), as `CoreTerm.IsDefinedAt` for the terms of a density: at the pairs on its support with the domains of the label
which arise by a move and are joined to real pairs, which have the room near the anchors of the regions `𝒬`, and whose gauge field is regular near the support, at every rotation near `1` at these anchors and at every boundary field. -/
def ContainsMovedPairs {Par : Type*} (hn : n ≤ Φ.D₀.toSeqDom.k) (ℓ : Label C n) (f : ℓ.Formation) (geo : BoundaryGeometry (C.pi n ℓ.ord_le)) (B : BoundaryFamily N (C.pi n ℓ.ord_le) n Par) (X : Finset (C.pi n ℓ.ord_le).Idx)
    (𝒬 : Finset (ℕ × Finset (Site C.size))) (lam : ℝ) : Prop :=
  let Zs := C.toScales.toTorus (B.support X ∩ ℓ.support)
  ∀ fl ∈ f.fluctClass G Φ.s Φ.K₁ Φ.K₂, (∀ l μ x, fl l μ x ∈ G.lie) → ∀ (p : Par) (n' : ℕ), n ≤ n' → ∀ (P : PairData Φ.D₀.toSeqDom N) (Ω : ℕ → Set (Tor (ellT Φ.D₀.toSeqDom.L Φ.D₀.toSeqDom.mT))), (∀ l ≤ n, Ω l = C.toScales.toTorus (ℓ.Ω l)) →
    ∀ 𝔄 : Form1 N (SequenceAverages.N0 Φ.D₀.toSeqDom), PairData.IsJoined Φ.Q₀ Φ.ρ Φ.roots .strict (P.move Φ.c.hG n Ω Zs 𝔄 0) →
      (P.move Φ.c.hG n Ω Zs 𝔄 0).HasRoom Φ.Q₀ Φ.ρ n' (Φ.ρ.θ * Φ.ρ.β / 8) {z | ∃ q ∈ 𝒬, z ∈ anchorSites Φ.D₀ Φ.Da q} →
      (∀ q ∈ 𝒬, AnchorMove Φ.D₀.toSeqDom q.1 Zs (anchorSites Φ.D₀ Φ.Da q) P.U 𝔄 (Φ.θmv q.1 * 4⁻¹ ^ (n' - q.1))) →
      IsRegularIn Φ.c.hG Φ.D₀.toSeqDom Φ.τr n Ω (RetainedSmallField.extSet Φ.D₀.toSeqDom (C.toScales.toTorus (B.support X)) (24 * ((Φ.D₀.toSeqDom.L : ℝ) ^ Φ.D₀.toSeqDom.mM * sp Φ.D₀.toSeqDom.L Φ.D₀.toSeqDom.k n)) ∩
        latSupport Φ.D₀.toSeqDom (Site.cast Φ.D₀.size_eq_N0 '' (ℓ.supportPlus : Set (Site C.size)))) P.U →
      ∀ (q : PairOn N (B.support X)), (∀ b, q.U b = (P.move Φ.c.hG n Ω Zs 𝔄 0).Ub b.1.1 (b.1.2.cast Φ.D₀.size_eq_N0)) → (∀ b, q.J b = (P.move Φ.c.hG n Ω Zs 𝔄 0).J b.1.1 (b.1.2.cast Φ.D₀.size_eq_N0)) →
        ∀ (s : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ) (h : Fin n → Form1 N C.size), IsRotation G (ℓ.rotationLayers n ℓ.ord_le) (Φ.radii lam) n (B.support X) s → s ∈ Φ.rotationsNear n 𝒬 lam →
          IsBoundaryField G (Φ.radii lam) n (geo.boundaryBondsIn f.boundaryBonds (B.support X)) h → (q, s, h) ∈ B.domain X fl p

/-! ### The terms -/

/-- **The data of the terms which the treated components leave behind** (Core, `def:left-behind`, `cor:assigned-terms`): the action of the new label, the lumped terms `𝖥_X`, and the functions `𝖥°(Y)`. -/
structure OperationTerms (t : FormedTerm C G n) (P : ROperationParams) (ρ : t.1.label.RChoice) where
  /-- The action of the terms of the new label. -/
  action : TermAction N C t.1.Pending
  /-- The lumped term `𝖥_X` of a treated component, read at its marked cube. -/
  lumped : ρ.treated → RelicTerm N C (OperationPending t P ρ) n t.1.label.ord_le
  /-- The functions `𝖥°(Y)`. -/
  rest : BoundaryFamily N (C.pi n t.1.label.ord_le) n (OperationPending t P ρ)

variable {t ρ}

/-- **The statements of `prop:r-local-terms`** for the terms `𝒯`, with the bound `α e^{-κ' d_n(Y)}` of the functions `𝖥°(Y)`. -/
structure OperationTerms.IsLocal (𝒯 : OperationTerms t (op n) ρ) (h𝒳 : t.1.label.AreSmallOld (op n).toOperationParams ρ.treated) (hn : n ≤ Φ.D₀.toSeqDom.k) (α κ' : ℝ) : Prop where
  isNewAction : Φ.IsNewAction hL op γr t ρ 𝒯.action
  /-- (i) The new background lies in the domains of the terms. -/
  lumped_mem : ∀ x V, Φ.IsOperationPoint hL op ν t r ρ x V → ∀ X : ρ.treated, let U := Φ.operationBackground hL t ρ x V
    (PairOn.ofCurrent (C.spacing 0) Φ.c.hG _ U.toConfig, 1, fun i : Fin n ↦ Φ.operationBoundaryFields hL t ρ U (i + 1)) ∈ (𝒯.lumped X).term.domain {(𝒯.lumped X).cube} (t.1.fluct x) (operationPending t (op n) ρ x V)
  rest_mem : ∀ x V, Φ.IsOperationPoint hL op ν t r ρ x V → ∀ Y ∈ restDomains ρ, let U := Φ.operationBackground hL t ρ x V
    (PairOn.ofCurrent (C.spacing 0) Φ.c.hG _ U.toConfig, 1, fun i : Fin n ↦ Φ.operationBoundaryFields hL t ρ U (i + 1)) ∈ 𝒯.rest.domain Y (t.1.fluct x) (operationPending t (op n) ρ x V)
  /-- (i) The sum of the terms at the new background. -/
  sum_eq : ∀ x V, Φ.IsOperationPoint hL op ν t r ρ x V → let U := Φ.operationBackground hL t ρ x V; let F := t.1.fluct x; let p := operationPending t (op n) ρ x V; let h := fun i : Fin n ↦ Φ.operationBoundaryFields hL t ρ U (i + 1)
    ((∏ X ∈ ρ.treated, t.1.label.boxDensity (op n) X (Φ.c.stageNumbers Φ.s.g) (r X) ν.smallness V * t.1.operationGaugeFactor (op n) hL (Φ.c.stageNumbers Φ.s.g) X (r X) ν.smallness x : ℝ) : ℂ) *
        Complex.exp (t.1.exponent Φ.c D₀ x - Φ.newExponent hL D₀ t ρ 𝒯.action U F (t.1.pending x)) =
      ((∏ X ∈ ρ.treated, t.1.label.boxDensityCutoff (op n) X (Φ.c.stageNumbers Φ.s.g) (r X) ν.smallness V * t.1.operationTestFactor (op n) hL (Φ.c.stageNumbers Φ.s.g) X (r X) ν.smallness x : ℝ) : ℂ) *
        Complex.exp (∑ X : ρ.treated, ((t.1.label.boxGaussianLog (op n) X.1 (Φ.c.stageNumbers Φ.s.g) (r X.1) Φ.c.hG : ℂ) + (𝒯.lumped X).term {(𝒯.lumped X).cube} (PairOn.ofCurrent (C.spacing 0) Φ.c.hG _ U.toConfig) F p 1 h) +
          ∑ Y ∈ restDomains ρ, 𝒯.rest Y (PairOn.ofCurrent (C.spacing 0) Φ.c.hG _ U.toConfig) F p 1 h)
  /-- (ii), (iii) The functions `𝖥°(Y)` have the properties of boundary terms of the new label, on their sets, and the bound. -/
  rest_isBounded : 𝒯.rest.IsBounded G (restDomains ρ) (fun Y ↦ Φ.Sp.layerPairsIn n (operationLabel hL t ρ).Ω (fun i ↦ Φ.c.fR * Φ.c.α₀ i) (fun i ↦ Φ.c.fR * Φ.c.α₁ i) (operationLabel hL t ρ).support (𝒯.rest.support Y))
    ((operationLabel hL t ρ).rotationLayers n t.1.label.ord_le) (Φ.radii (7 / 8)) (restGeometry ρ) (t.1.formation.operation ρ (C.lt_L_mul_R_of_le_L hL n)).boundaryBonds (fun Y ↦ Φ.rotationsNear n (restRegions ρ Y) (7 / 8)) α κ'
  rest_width : 𝒯.rest.width = 3
  rest_admissible : ∀ Y ∈ restDomains ρ, ∀ F p, ∀ q ∈ 𝒯.rest.domain Y F p, q.2.1 ∈ Φ.rotationsNear n (restRegions ρ Y) (7 / 8)
  rest_open : 𝒯.rest.HasOpenDomains G (restDomains ρ) ((operationLabel hL t ρ).rotationLayers n t.1.label.ord_le) (Φ.radii (7 / 8)) (restGeometry ρ) (t.1.formation.operation ρ (C.lt_L_mul_R_of_le_L hL n)).boundaryBonds
    fun Y ↦ Φ.rotationsNear n (restRegions ρ Y) (7 / 8)
  rest_real : 𝒯.rest.IsRealOnReal G
  rest_readsOn : 𝒯.rest.ReadsOn (restDomains ρ) (operationLabel hL t ρ).support
  rest_rotated : 𝒯.rest.ReadsRotatedFields G (restDomains ρ) fun Y ↦ (restRegions ρ Y).biUnion C.relicAnchors
  rest_defined : ∀ Y ∈ restDomains ρ, Φ.ContainsMovedPairs hn (operationLabel hL t ρ) (t.1.formation.operation ρ (C.lt_L_mul_R_of_le_L hL n)) (restGeometry ρ) 𝒯.rest Y (restRegions ρ Y) (7 / 8)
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

/-! ### Locality -/

/-- **The terms which two choices of treated components leave behind agree in `K`** (Core, `prop:r-local-terms`(ii), `cor:assigned-terms`(ii), as `lem:operation-seeds`(iv), (v) uses them): the components in `K` of the region of large fields of the first term are
components of the second, with the same measures on the same fields; and at fields which correspond at these components, with the same new field at the treated ones, the lumped terms and the functions `𝖥°(Y)` of the first with support in `K` are those of the second. For
one term and one choice this says that the terms depend on the fields of the components in their supports only. -/
def OperationTerms.AgreeIn {hn : n ≤ C.k} {t t' : FormedTerm C G n} {P : ROperationParams} {ρ : t.1.label.RChoice} {ρ' : t'.1.label.RChoice} (𝒯 : OperationTerms t P ρ) (𝒯' : OperationTerms t' P ρ') (K : Finset (C.r n hn).Idx) : Prop :=
  ∃ s : ∀ X ∈ t.1.label.largeComponents, (C.pi n hn).unionSites X ⊆ (C.r n hn).unionSites K → t.2.SameOn t'.2 X,
    ∀ x ∈ t.1.history, ∀ x' ∈ t'.1.history, ∀ V V' : GField G (C.cellNum n), (∀ X hX hXK, (t'.2.split x').2 ⟨X, (s X hX hXK).mem'⟩ = (s X hX hXK).equiv ((t.2.split x).2 ⟨X, hX⟩)) →
      (∀ X ∈ ρ.treated, (C.pi n hn).unionSites X ⊆ (C.r n hn).unionSites K → ∀ b ∈ ρ.fieldBonds P X, V b.1 b.2 = V' b.1 b.2) →
        (∀ Y ∈ restDomains ρ, 𝒯.rest.support Y ⊆ (C.r n hn).unionSites K → Y ∈ restDomains ρ' ∧ 𝒯.rest.SameTermAt 𝒯'.rest Y Y (operationPending t P ρ x V) (operationPending t' P ρ' x' V')) ∧
        ∀ (X : Finset (C.pi n hn).Idx) (hX : X ∈ ρ.treated) (hX' : X ∈ ρ'.treated), (𝒯.lumped ⟨X, hX⟩).term.support {(𝒯.lumped ⟨X, hX⟩).cube} ⊆ (C.r n hn).unionSites K → (𝒯'.lumped ⟨X, hX'⟩).cube = (𝒯.lumped ⟨X, hX⟩).cube ∧
          (𝒯.lumped ⟨X, hX⟩).term.SameTermAt (𝒯'.lumped ⟨X, hX'⟩).term {(𝒯.lumped ⟨X, hX⟩).cube} {(𝒯'.lumped ⟨X, hX'⟩).cube} (operationPending t P ρ x V) (operationPending t' P ρ' x' V')

/-! ### The integral of a component -/

/-- The fields `(x, V)` with the fields `ψ` of the component `X` in the place of theirs. -/
def replaceField (P : ROperationParams) (X : t.1.label.largeComponents) (x : t.1.Field) (V : GField G (C.cellNum n)) (ψ : t.2.RField P ρ X.1) : t.1.Field × GField G (C.cellNum n) :=
  (t.2.replace X x ψ.1, fun μ z ↦ if h : (μ, z) ∈ ρ.fieldBonds P X.1 then ψ.2 ⟨(μ, z), h⟩ else if (μ, z) ∈ t.1.label.regionBonds X.1 then t.1.toBlock (t.2.replace X x ψ.1) μ z else V μ z)

/-- **The arguments at which the operation reads the lumped term**, at the rotation `1`: the real ones of its domain, and those on a family of its class which contains a real one, as in `CoreTerm.relicArguments`. -/
def OperationTerms.lumpedArguments (𝒯 : OperationTerms t (op n) ρ) (X : ρ.treated) (F : ScaleForms N C.size) (p : OperationPending t (op n) ρ) :
    Set (PairOn N ((𝒯.lumped X).term.support {(𝒯.lumped X).cube}) × (Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ) × (Fin n → Form1 N C.size)) :=
  let B := (𝒯.lumped X).term
  let Y := {(𝒯.lumped X).cube}
  {q | q ∈ B.domain Y F p ∧ q.2.1 = 1 ∧ (BoundaryFamily.IsRealArg G q.1 F q.2.1 q.2.2 ∨
    ∃ φ ∈ Φ.Sp.relicFamiliesIn n (operationLabel hL t ρ).support (B.support Y), φ.IsHolomorphic (B.tripleEmbedding Y) ∧ Set.MapsTo φ.toFun φ.domain (B.domain Y F p) ∧
      (∃ s ∈ φ.domain, φ.toFun s = q) ∧ ∃ s ∈ φ.domain, (φ.toFun s).2.1 = 1 ∧ BoundaryFamily.IsRealArg G (φ.toFun s).1 F (φ.toFun s).2.1 (φ.toFun s).2.2)}

/-- **The function under the integral `𝐓'_n(X)`** (Core, `eq:component-operation`) at the fields `ψ` of `X`: the density of the measure of the old fields, the cut-offs of the box and the tests of the stages, and the supremum of `|e^{𝖥_X}|` over the arguments. -/
def OperationTerms.integrand (𝒯 : OperationTerms t (op n) ρ) (X : ρ.treated) (x : t.1.Field) (V : GField G (C.cellNum n)) (ψ : t.2.RField (op n) ρ X.1) : ℝ≥0∞ :=
  let y := replaceField (t := t) (ρ := ρ) (op n) ⟨X.1, ρ.treated_subset X.2⟩ x V ψ
  if Φ.IsOperationPoint hL op ν t r ρ y.1 y.2 then
    t.2.weight X.1 (t.1.toBlock y.1) ψ.1 * ENNReal.ofReal (t.1.label.boxDensityCutoff (op n) X.1 (Φ.c.stageNumbers Φ.s.g) (r X) ν.smallness y.2 * t.1.operationTestFactor (op n) hL (Φ.c.stageNumbers Φ.s.g) X.1 (r X) ν.smallness y.1) *
      ⨆ q ∈ 𝒯.lumpedArguments Φ hL op X (t.1.fluct y.1) (operationPending t (op n) ρ y.1 y.2),
        ENNReal.ofReal (Real.exp ((𝒯.lumped X).term {(𝒯.lumped X).cube} q.1 (t.1.fluct y.1) (operationPending t (op n) ρ y.1 y.2) q.2.1 q.2.2).re)
  else 0

/-- **The integral of a component is at most `M`** (Core, `prop:r-local-terms`(v)), at fixed values of `V` on the bonds of `X` with no end in its box, which are Haar distributed: the function under the integral has a measurable majorant whose integral against every
function `q` of these values is at most `M` times the integral of `q`. -/
def OperationTerms.MassLe (𝒯 : OperationTerms t (op n) ρ) (X : ρ.treated) (M : ℝ≥0∞) : Prop :=
  ∀ (x : t.1.Field) (V : GField G (C.cellNum n)), ∃ H : t.2.RField (op n) ρ X.1 → ℝ≥0∞, Measurable H ∧ (∀ ψ, 𝒯.integrand Φ hL op ν r X x V ψ ≤ H ψ) ∧
    ∀ q : ({b // b ∈ ρ.fieldBonds (op n) X.1 ∧ b ∉ t.1.label.treatedBoxBonds (op n) X.1} → G.carrier) → ℝ≥0∞, Measurable q →
      ∫⁻ ψ, q (fun b ↦ ψ.2 ⟨b.1, b.2.1⟩) * H ψ ∂t.2.refMeasure (op n) ρ r X.1 ≤ M * ∫⁻ v, q v ∂Measure.pi fun _ ↦ haar G

/-! ### The proposition -/

/-- A choice of the operation at the term `i` of a density: the orientations, and the treated components with those of the first class. -/
abbrev _root_.CoreLean.WilsonLoop.IndexedDensity.Choice {hn : n ≤ C.k} (ϱ : IndexedDensity C G n hn) (P : ROperationParams) (i : ϱ.density.Index) : Type :=
  (ϱ.density.term i).label.Orientations (ϱ.oldComponents P i) × (ϱ.density.term i).label.SmallOldChoice P.toOperationParams (ϱ.oldComponents P i)

/-- **The conclusion of `prop:r-local-terms`** for the fresh density `ϱ` of the order `n + 1` after a sequence of densities: every term, with every choice of the treated components among those on which the operation may act and every orientation, has terms with the
statements (i)–(v). The terms of two choices agree in `K` if the indices of the terms and the choices agree in `K^{∼c}`, `c` the width of the density. The integral of a treated component `X` is at most the relative factor of the old region `Z_h ∩ X` in the term of the
order `h` from which the term is formed, times `exp(C (N + 1) ℓ^e)`, `N` the depth of the operation. -/
def Run.HasLocalTerms {Φ : StepFrame C G} {op : ℕ → ROperationParams} {hL : 28 ≤ C.L} {ν : LumpedNumbers} {K : StepConsts G} {hk : n < C.k} (𝓡 : Φ.Run op hL ν K n hk.le) (heM₁ : Φ.c.minimiser.eM₁ ≤ C.mT + C.k) (E₁ β' CM e α κ' : ℝ)
    (ϱ : IndexedDensity C G (n + 1) hk) : Prop :=
  ∃ (hn : n + 1 ≤ Φ.D₀.toSeqDom.k) (𝒯 : ∀ (i : ϱ.density.Index) (p : ϱ.Choice (op (n + 1)) i), OperationTerms (ϱ.formed i) (op (n + 1)) p.2.choice),
    (∀ i p, (𝒯 i p).IsLocal Φ hL op ν K.𝔫.F.γr ϱ.density.couplings p.1.extend p.2.treatsSmallOld hn α κ') ∧
    (∀ i p i' p' (Q : Finset (C.r (n + 1) hk).Idx), C.AgreeOn ((C.r (n + 1) hk).unionSites (Cubes.enlargeIter (op (n + 1)).width Q)) (ϱ.index i) (ϱ.index i') →
      (∀ X, (C.pi (n + 1) hk).unionSites X ⊆ (C.r (n + 1) hk).unionSites (Cubes.enlargeIter (op (n + 1)).width Q) →
        (X ∈ p.2.choice.treated ↔ X ∈ p'.2.choice.treated) ∧ (X ∈ p.2.choice.first ↔ X ∈ p'.2.choice.first) ∧ (X ∈ p.2.choice.treated → p.1.extend X = p'.1.extend X)) → (𝒯 i p).AgreeIn (hn := hk) (𝒯 i' p') Q) ∧
    ∀ i p (l : ∀ j (hj : j ≤ n), (𝓡.after j hj).density.Index), 𝓡.IsLineage l → Φ.IsStepChild K (Φ.stepFactor ϱ) (l n le_rfl) i → ∀ X : p.2.choice.treated,
      ∃ hh : (op (n + 1)).oldOrder (n + 1) ≤ n, ∃ Y : ((𝓡.after _ hh).density.term (l _ hh)).label.largeComponents,
        (C.pi _ (hh.trans hk.le)).unionSites Y.1 = (ϱ.density.term i).label.Z ((op (n + 1)).oldOrder (n + 1)) ∩ (C.pi (n + 1) hk).unionSites X.1 ∧
        (𝒯 i p).MassLe Φ hL op ν p.1.extend X (Φ.factor op K heM₁ E₁ β' ((𝓡.after _ hh).formed (l _ hh)) Y * ENNReal.ofReal (Real.exp (CM * ((op (n + 1)).depth + 1) * logInv (Φ.s.ĝ (n + 1)) ^ e)))

end StepFrame

variable {N : ℕ} [NeZero N]

/-- **The terms which a treated component leaves behind** (Core, `prop:r-local-terms`, `cor:assigned-terms`), with the constants of `exists_construction`: there are one frame and one choice of the numbers of the operations such that every sequence of densities of the
construction has a fresh density of the next order, and every such fresh density has the terms (i)–(v), with the rate `κ' = κ + κ_loss + 1`, `κ_loss = κ₂ + κ_c + 2⁹ + 1`, and with a bound `α` which is as small as we like if `γ` is small.

The proof is open. -/
theorem exists_localTerms (G : GaugeGroup N) [CompactSpace G.carrier] [ConnectedSpace G.carrier] (hG : G.LieInput) (hsimple : G.IsSimple) {L : ℕ} (hL : 49 ≤ L) (hLo : Odd L) :
    ∃ (r : ℝ) (hr : G.IsLogRadius r) (Kₘ : MinimiserConstants G r L) (eMc : ℕ), Kₘ.IsMinimalOrbit hr hG ∧
    ∃ κ₁ : ℝ, ∀ κ κ₀ : ℝ, κ₁ ≤ κ → 8 < κ₀ → ∃ e₀ : ℕ, ∀ e : ℕ, e₀ ≤ e → ∃ (e₂ : ℕ) (cA β M₀ aStar : ℝ) (s₀ : LumpedNumbers), 0 < cA ∧
    ∀ (D : ThresholdData), 1 / 2 < D.p₀ → D.p₀ + 2 < D.q₀ → D.p₀ + D.r * Real.log 4 / Real.log L + 1 < D.q₀ → D.q₁ = D.q₀ → D.A₁ ≤ cA * D.A₀ → D.p₁ < D.p₀ → 18 * D.r + 1 < 2 * D.p₁ → ∀ b β' : ℝ, 0 ≤ b → 0 < β' →
    ∃ E₀c cθ ch E₁₀ : ℝ, 0 < E₀c ∧ 0 < cθ ∧ 0 < ch ∧ 0 ≤ E₁₀ ∧ ∀ E₁ : ℝ, E₁₀ ≤ E₁ → ∃ CM : ℝ, 0 ≤ CM ∧ ∀ α : ℝ, 0 < α → ∃ γ₅ : ℝ, 0 < γ₅ ∧ ∀ (γ : ℝ) (hγ : 0 < γ), γ ≤ γ₅ →
    ∀ (C : CubeSystem) (s : StepNumbers), s.IsAdmissible { D with γ := γ, γ_pos := hγ } C → C.L = L → C.eM = e → C.eM₂ = e₂ → 20 * C.M * C.L ^ C.k < C.size →
      (∀ i ≤ C.k, 516 * C.M * C.R i * C.L ^ i ≤ C.size) → s.κs ≤ 1 / 4 → (∀ j, 1 ≤ j → j ≤ C.k → |(s.g (j - 1) ^ 2)⁻¹ - (s.g j ^ 2)⁻¹| ≤ b) →
    ∃ (Φ : StepFrame C G) (op : ℕ → ROperationParams) (h28 : 28 ≤ C.L) (K : StepConsts G) (heM₁ : Φ.c.minimiser.eM₁ ≤ C.mT + C.k), Φ.IsFor s κ κ₀ E₀c cθ ch ∧ Φ.c.HasMinimiser Kₘ eMc ∧ Φ.IsOperationNumbers op { D with γ := γ, γ_pos := hγ } β M₀ aStar ∧
      (∀ q, Φ.Sp.relicNumber q = relicCount C s.ĝ q.1) ∧ Nonempty (Φ.Run op h28 s₀ K 0 C.k.zero_le) ∧
      (∀ n (hk : n < C.k) (𝓡 : Φ.Run op h28 s₀ K n hk.le), ∃ ϱ, 𝓡.IsNext hk ϱ) ∧
      ∀ n (hk : n < C.k) (𝓡 : Φ.Run op h28 s₀ K n hk.le) (ϱ : IndexedDensity C G (n + 1) hk), 𝓡.IsNext hk ϱ → 𝓡.HasLocalTerms heM₁ E₁ β' CM (4 * D.r + 2) α (κ + (PolymerGrid.kappa2 + kappaC + 2 ^ 9 + 1) + 1) ϱ := by
  sorry

end CoreLean.WilsonLoop

end
