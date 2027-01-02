module

public import CoreLean.WilsonLoop.Core.OldOperationMarks
public import CoreLean.WilsonLoop.Core.OperationIndex
public import CoreLean.WilsonLoop.Core.RegionFields
public import CoreLean.WilsonLoop.Core.GammaLower
public import CoreLean.WilsonLoop.Core.LumpedRelic
public import CoreLean.WilsonLoop.Core.ROperationMean
public import CoreLean.WilsonLoop.Core.ROperationNewTerm
public import CoreLean.WilsonLoop.Core.StepLocality
public import CoreLean.WilsonLoop.Core.StepSymmetric
public import CoreLean.WilsonLoop.Core.StepTermWeight
public import CoreLean.WilsonLoop.Core.TorusNewTerms

/-!
# The densities of the construction

Core (`BALABAN_CORE.tex`), `thm:r-operation`, `thm:inductive`, `def:local-density`, `lem:step-gluing`, `lem:operation-gluing`. The operation is applied to the fresh density of the construction, and its
proof uses the densities of all earlier orders: a small and old component of the order `n` is a component of the order `n - N` whose factor is small. So the hypothesis is a sequence of densities, each formed
from the one before it by a step and an operation, with the index of every term.

* `IndexedDensity`: a density with its families of `𝐑`-terms, the component forms of its terms, and the index of each term.
* `StepFrame.StepTermData`, `StepFrame.IsStepTermOf`: a term is the new term of a step at the regions `(Ω_{n+1}, 𝖱, Λ_{n+1})`, with the weights of the construction.
* `StepFrame.IsStepOf`: a density is formed from another one by a step. The index of a new term is that of the old one with the marks of the regions.
* `IndexedDensity.oldComponents`: the small and old components with the condition (iv) of `def:treated-components`.
* `StepFrame.IsOperationTermOf`: a term is the new term of an operation, for a choice without a first class.
* `StepFrame.IsOperationOf`: a density is formed from another one by an operation. The components of the first class leave no marks, and a new term has the sum of the integrals of the parts of the operation with
  its index.
-/

@[expose] public section

open Finset MeasureTheory

open scoped Classical ENNReal NNReal

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom MultiscaleAverages WalkFamilies WalkLocal RetainedUnit

open Cubes CubeGrid CoreTerm DensityTerm.ComponentForm HistoryTests

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem}

/-- **A density of the construction**: a density of the order `n` with the families of its `𝐑`-terms, the component forms of its terms, and the indices of its terms (Core, `def:local-density`). -/
structure IndexedDensity (C : CubeSystem) (G : GaugeGroup N) [CompactSpace G.carrier] (n : ℕ) (hn : n ≤ C.k) where
  /-- The density. -/
  density : Density C G n
  /-- The families of the `𝐑`-terms. -/
  rTerms : ∀ j (hj : j ≤ C.k), RTermFamily N (C.pi j hj)
  /-- The component forms of the terms. -/
  form : ∀ i, (density.term i).ComponentForm
  /-- The index of a term. -/
  index : density.Index → C.HistorySlot n hn → Density.HistoryMark
  injective_index : Function.Injective index

/-- A term with its component form. -/
abbrev FormedTerm (C : CubeSystem) (G : GaugeGroup N) [CompactSpace G.carrier] (n : ℕ) : Type 1 := Σ t : CoreTerm C G n, t.ComponentForm

namespace IndexedDensity

variable {n : ℕ} {hn : n ≤ C.k} (ϱ : IndexedDensity C G n hn)

/-- The indexing of the terms by histories, with the marks of the steps and of the operations. -/
@[simps]
def indexing : ϱ.density.HistoryIndexing hn Density.HistoryMark where
  trivialMark := .trivial
  index := ϱ.index
  injective_index := ϱ.injective_index

/-- A term with its component form. -/
def formed (i : ϱ.density.Index) : FormedTerm C G n := ⟨ϱ.density.term i, ϱ.form i⟩

/-- **The components on which the operation may act** (Core, `def:treated-components`): the small and old components in which the operations of the orders `n - N ≤ j < n` have left no mark. -/
def oldComponents (P : ROperationParams) : ϱ.density.ComponentSets := fun i =>
  ((ϱ.density.term i).smallOldComponents P).filter fun X => C.HasNoRemainingMarks (hn := hn) Density.OperationMarks.historyMark P.toOperationParams X (ϱ.index i)

end IndexedDensity

namespace StepFrame

variable (Φ : StepFrame C G)

/-! ### The step -/

section Step

variable {n : ℕ} (hk : n < C.k)

/-- The frame with the reference sequence of the step to the order `n + 1`. -/
abbrev atStep : StepFrame C G := Φ.withSeq (.torus C.toScales C.eM C.eM_le_mT Φ.R₁ (n + 1) hk)

/-- **The data of a new term of a step** (Core, `lem:step-term`), for the term `t` and the regions `p`, in a setting with the constants `K`: the setting of the step, the data of the Gaussian weights of the outer variable,
and the function under the operation, the action, and the history set of the new term. -/
structure StepTermData (K : StepConsts G) (D : DensityCouplings N C) (t : FormedTerm C G n) (p : t.1.label.StepTermIndex hk) where
  𝒲 : StepWorld (Φ.atStep hk)
  consts_eq : 𝒲.consts = K
  T : Φ.c.historyTests.StepIdentitySetting 𝒲.O Φ.c.minimiser Φ.c.hr Φ.c.hG Φ.c.eMc t.1.label hk
  /-- The threshold `ϑ_n / K_m` of the tests of the fluctuation, with `K₁ = 1 / K_m`. -/
  t' : ℝ≥0∞
  threshold_eq : t' = ENNReal.ofReal (Φ.K₁ * Φ.s.ϑ n)
  isRegionStep : IsRegionStep 𝒲 D t.2 T t' p.region p.R p.newΛ
  /-- The constant of the regular data of the step is at most that of the layer `n`. -/
  data_le : Φ.c.historyTests.newDataConstant T.ε ≤ Φ.δd n
  hj : n + 1 ≤ (refStep T p.region p.R p.newΛ).seqDom.k
  hmw : 𝒲.𝔫.mw ≤ (oldSeq (refStep T p.region p.R p.newΛ).seqDom n).mM
  hC : RetainedBaseCells (oldSeq (refStep T p.region p.R p.newΛ).seqDom n) 𝒲.𝔫.mw
  isWide : Fact ((refStep T p.region p.R p.newΛ).seqDom.IsWide (refStep T p.region p.R p.newΛ).seqDom.collarDomain)
  A₀ : ActStep (refStep T p.region p.R p.newΛ).P.hG 𝒲.𝔫.rM 𝒲.𝔫.F hj hmw hC (refStep T p.region p.R p.newΛ).seqDom.collarDomain 𝒲.𝔫.γ 𝒲.𝔫.CD
  γr_nonneg : 0 ≤ 𝒲.𝔫.F.γr
  innerSet_subset : (refStep T p.region p.R p.newΛ).innerSet p.newΛ ⊆ bStarO (refStep T p.region p.R p.newΛ).seqDom n
  /-- The width `m` of the neighbourhoods `𝒳_Ω^{[m]}` of the weights of the components (Core, `def:component-weight`(iv)). -/
  m : ℕ
  one_le_m : 1 ≤ m
  two_mul_m_le : 2 * (m + 2) ≤ C.R (n + 1)
  M_le : (C.L + 9) * C.M₂ ≤ C.M
  F : t.1.stepTermField Φ.c t.2 T p.region p.R p.newΛ → ℂ
  measurable_F : Measurable F
  𝒜 : TermAction N C t.1.Pending
  S : Set (t.1.stepTermField Φ.c t.2 T p.region p.R p.newΛ)
  measurableSet_S : MeasurableSet S
  /-- The action of the new term is that of the old one with a cut-off function, `𝐑`-terms, boundary terms, and a constant of the order `n + 1`. -/
  action_eq : ∃ φ Rn Bn e, (stepLabel T p.region p.R p.newΛ).IsCutoff (n + 1) hk φ ∧
    𝒜 = t.1.action.extend (stepLabel T p.region p.R p.newΛ) Φ.c.collection φ Rn Bn e
  /-- The fields of the old components of a field of the history set are those of a field of the old history set. -/
  history_old : ∀ y ∈ S, ∃ x ∈ t.1.history, (t.2.split x).2 = stepTermFibre y

namespace StepTermData

variable {Φ hk} {K : StepConsts G} {D : DensityCouplings N C} {t : FormedTerm C G n} {p : t.1.label.StepTermIndex hk} (d : Φ.StepTermData hk K D t p)

/-- **The densities of the components of the new term**: those of the operation of the step with the Gaussian weights of the outer variable (`stepLocalWeights`). -/
def weights : StepWeights (f := t.2) d.T (Ω := p.region) (R := p.R) (Λ := p.newΛ) :=
  haveI := d.isWide
  (stepLocalWeights d.A₀ d.γr_nonneg d.innerSet_subset d.m (WalkFamilies.gammaGap Φ.c.hG d.𝒲.R₀ d.𝒲.𝔫.rM) d.M_le d.isRegionStep.newΛ_eq d.isRegionStep.stateLocal d.t').toStepWeights d.isRegionStep.newΛ_eq

/-- The new term, multiplied by the factor of `a`, with its component form. -/
def formed (a : ℝ) : FormedTerm C G (n + 1) :=
  ⟨(stepNewTerm d.isRegionStep.newΛ_eq d.weights d.F d.measurable_F d.𝒜 d.S d.measurableSet_S).mulFactor a, (stepNewForm d.isRegionStep.newΛ_eq).mulFactor a⟩

end StepTermData

/-- **A term is the new term of a step** (Core, `lem:step-term`): the new term of the regions `p` of the term `t`, multiplied by the factor of `a`, in a setting with the constants `K`. -/
def IsStepTermOf (K : StepConsts G) (D : DensityCouplings N C) (a : ℝ) (t : FormedTerm C G n) (p : t.1.label.StepTermIndex hk) (u : FormedTerm C G (n + 1)) : Prop :=
  ∃ d : Φ.StepTermData hk K D t p, u = d.formed a

/-- **A density is formed from another one by a step** (Core, `thm:step-density`, `lem:step-gluing`), the measure `F_{n+1} T ϱ_n`: its terms belong to different pairs of an old term and regions of a step, they are
the new terms of these pairs, every pair has a new term, their indices are the old ones with the marks of the regions, and the integral of a function of the average against an old term is the sum of the integrals against its new terms without
the factor `F_{n+1}`. -/
structure IsStepOf (K : StepConsts G) (a : ℝ) (ϱ : IndexedDensity C G n hk.le) (ϱ' : IndexedDensity C G (n + 1) hk) : Prop where
  exists_index : ∃ π : ϱ'.density.Index → Σ i, (ϱ.density.term i).label.StepTermIndex hk, (∀ i', Φ.IsStepTermOf hk K ϱ.density.couplings a (ϱ.formed (π i').1) (π i').2 (ϱ'.formed i')) ∧
    (∀ i', ϱ'.index i' = ϱ.indexing.stepIndex Density.StepMarks.historyMark (π i').1 (π i').2) ∧ Function.Surjective π ∧
    ∀ i (F : GField G (C.cellNum (n + 1)) → ℝ), Measurable F → (∃ b, ∀ V, |F V| ≤ b) →
      (ϱ.density.term i).complexIntegral (fun V ↦ (F (stepAverage C.toScales Φ.c.hr n hk V) : ℂ)) =
        ∑ᶠ i' ∈ {i' | (π i').1 = i}, ((ϱ'.density.term i').mulFactor (-a)).complexIntegral fun V ↦ (F V : ℂ)
  /-- The families of the lower scales are the old ones. -/
  rTerms_eq : ∀ j hj, j ≤ n → ϱ'.rTerms j hj = ϱ.rTerms j hj

end Step

/-! ### The operation -/

section Operation

variable {n : ℕ} {hn : n ≤ C.k}

/-- **A term is the new term of an operation** (Core, `thm:r-operation`(i), (v)), for the orientations `r` and a choice `ρ` without a first class: a new term with the densities of the operation, which keeps the
functions `φ_j` and the relic terms of the untreated components, whose history set lies over the old one, and whose relic terms of the components of the second class are their lumped terms (`IsLumped`), with the numbers `ν` and the couplings `D₀` of the density. -/
def IsOperationTermOf (hL : 28 ≤ C.L) (K : StepConsts G) (op : ℕ → ROperationParams) (ν : LumpedNumbers) (D₀ : DensityCouplings N C) (t : FormedTerm C G n) (r : Finset (C.pi n t.1.label.ord_le).Idx → SignedPerm (Fin 4)) (ρ : t.1.label.RChoice) (u : FormedTerm C G n) : Prop :=
  ∃ (D : t.2.ROperationData (op n)) (w : t.2.RWeights (op n) ρ) (F : t.2.RSpace (op n) hL ρ → ℂ) (hF : Measurable F) (𝒜 : TermAction N C (ROperationData.RPending t.2 (op n) ρ)) (S : Set (t.2.RSpace (op n) hL ρ)) (hS : MeasurableSet S),
    D.IsOperationWeights hL r (Φ.c.stageNumbers Φ.s.g) ν w ∧ D.IsKept hL 𝒜 S ∧ D.IsLumped hL Φ ν K.𝔫.F.γr D₀ r 𝒜 S ∧ u = ⟨D.rNewTerm hL r Φ.c w F hF 𝒜 S hS, D.rNewForm hL r Φ.c w F hF 𝒜 S hS⟩

/-- **The index of a part of the operation** (Core, `lem:operation-gluing`, the proof of `thm:r-operation`(iii), (iv)): that of the old term with the marks of the operation, and the trivial marks in the components of the
first class. The orientation is recorded for the components of the second class only. -/
def operationIndex (ϱ : IndexedDensity C G n hn) (P : ROperationParams)
    (p : Σ i, (ϱ.density.term i).label.Orientations (ϱ.oldComponents P i) × (ϱ.density.term i).label.SmallOldChoice P.toOperationParams (ϱ.oldComponents P i)) (q : C.HistorySlot n hn) : Density.HistoryMark :=
  if ∃ X ∈ p.2.2.choice.first, q.sites ⊆ (C.pi n hn).unionSites X then .trivial
  else (ϱ.density.term p.1).label.operationIndex Density.OperationMarks.historyMark (ϱ.index p.1)
    (fun X => if X.1 ∈ p.2.2.choice.treated \ p.2.2.choice.first then p.2.1 X else 1, p.2.2) q

/-- **A density is formed from another one by an operation** (Core, `thm:r-operation`(i), `def:r-operation`(iv), `eq:r-exponentiation`), with the parameters `op` and the numbers `ν` of the lumped terms. Every term is the
new term of a part of the operation without a first class with its index, every index of a part is the index of a term, and the integral against a term is the sum of the integrals against the parts with its
index. -/
structure IsOperationOf (hL : 28 ≤ C.L) (K : StepConsts G) (op : ℕ → ROperationParams) (ν : LumpedNumbers) (ϱ ϱ' : IndexedDensity C G n hn) : Prop where
  exists_part : ∀ i', ∃ p, p.2.2.choice.first = ∅ ∧ ϱ'.index i' = operationIndex ϱ (op n) p ∧ Φ.IsOperationTermOf hL K op ν ϱ.density.couplings (ϱ.formed p.1) p.2.1.extend p.2.2.choice (ϱ'.formed i')
  exists_term : ∀ p, ∃ i', ϱ'.index i' = operationIndex ϱ (op n) p
  integral_eq : ∀ i' (F : GField G (C.cellNum n) → ℝ), Measurable F → (∃ b, ∀ V, |F V| ≤ b) → (ϱ'.density.term i').complexIntegral (fun V ↦ (F V : ℂ)) =
    ∑ᶠ p ∈ {p | operationIndex ϱ (op n) p = ϱ'.index i'}, ((ϱ.density.rOperationMean (op n) (ϱ.oldComponents (op n)) hL (Φ.c.stageNumbers Φ.s.g) ν Φ.c Φ.c.historyTests.𝔱).term p).complexIntegral fun V ↦ (F V : ℂ)
  /-- (ii) The regular families and the coefficients are the old ones. -/
  couplings_eq : ϱ'.density.couplings = ϱ.density.couplings
  /-- (ii) The families of the lower scales are the old ones. -/
  rTerms_eq : ∀ j hj, j < n → ϱ'.rTerms j hj = ϱ.rTerms j hj

end Operation

end StepFrame

end CoreLean.WilsonLoop

end
