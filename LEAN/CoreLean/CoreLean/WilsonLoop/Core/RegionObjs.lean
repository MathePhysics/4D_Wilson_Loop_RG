module

public import CoreLean.WilsonLoop.Core.RegionNums
public import CoreLean.WilsonLoop.Core.StepDensityGaps
public import CoreLean.WilsonLoop.Core.StepGoodField

@[expose] public section

/-!
# The objects of the step in a region

Core, the proof of `lem:step-term` (`BALABAN_CORE.tex`): the step of a density term with the regions `Ω`, `R`, `Λ`, at all fields at which the weights do not vanish.

* `CoreTerm.goodFields`: these fields.
* `RegionBase`: the walks and the regions, which do not depend on the fields; `RegionBase.IsGood`: the conditions on the domain of the old terms.
* `RegionObjs`: the geometry, the couplings, and the backgrounds of the fields; `RegionObjs.Inner`: the objects of the inner integral; `RegionObjs.IsGoodInner`: the conditions on them.
* `RegionObjs.polymer`: the numbers `P(X)`; `RegionObjs.innerExp`: the exponent of the inner integral.
-/

open Set Filter MeasureTheory

open scoped Classical Matrix Matrix.Norms.L2Operator Topology ENNReal NNReal

noncomputable section

namespace CoreLean.WilsonLoop

open RetainedUnit Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge RetainedVariational MultiscaleAverages
  LatticePaths RelativeAverage WalkLocal PairConcrete WalkFamilies WalkBridge RetainedSmallField SequenceOperators BlockFormDirichlet BlockFormDirichlet.LayerBump
open Cubes CubeGrid Blocks
open DensityTerm.ComponentForm HistoryTests CoreTerm

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem}

section Notation

set_option quotPrecheck false in
set_option hygiene false in
local notation "S₀" => refStep T Ω R Λ
set_option quotPrecheck false in
set_option hygiene false in
local notation "ℓn" => stepLabel T Ω R Λ
set_option quotPrecheck false in
set_option hygiene false in
local notation "eN" => (stepLabel T Ω R Λ).toDomainSeq.size_eq_N0
set_option quotPrecheck false in
set_option hygiene false in
local notation "kR" => C.R (n + 1) / 8 + 1
set_option quotPrecheck false in
set_option hygiene false in
local notation "Sbn" => (t.formation.step hk (.ofCascade Ω R Λ) T.hLR).boundaryBonds


variable {Φ : StepFrame C G} {𝒲 : StepWorld Φ} {n : ℕ} {hk : n < C.k} {Rf : ∀ j (hj : j ≤ C.k), RTermFamily N (C.pi j hj)} {D : DensityCouplings N C} {t : CoreTerm C G n} {f : t.ComponentForm}
  {T : Φ.c.historyTests.StepIdentitySetting 𝒲.O Φ.c.minimiser Φ.c.hr Φ.c.hG Φ.c.eMc t.label hk}
  {t' : ℝ≥0∞} {Ω : t.label.newRegions hk} {R : Finset (C.s (n + 1) hk).Idx} {Λ : Finset (C.r (n + 1) hk).Idx}

set_option quotPrecheck false in
set_option hygiene false in
local notation "𝒮" => fun y : goodFields f hT Ω R Λ t' Q => fieldStep hT y.1

variable (f) in
/-- The fields of `Q` at which the weights of the new term, its test function, and the density of the old term do not vanish. -/
def goodFields (hT : T.HasReferenceFamilies) (Ω : t.label.newRegions hk) (R : Finset (C.s (n + 1) hk).Idx) (Λ : Finset (C.r (n + 1) hk).Idx) (t' : ℝ≥0∞) (Q : Set (t.stepTermField Φ.c f T Ω R Λ)) :
    Set (t.stepTermField Φ.c f T Ω R Λ) :=
  {y | y ∈ Q ∧ y ∈ t.stepTermSupport Φ.c f T hT Ω R Λ ∧ Φ.c.historyTests.regionTest (n + 1) hk ((C.r (n + 1) hk).unionSites Ω) (t.stepTermToBlock Φ.c f T Ω R Λ y) ≠ 0 ∧
    f.totalWeight (stepTermFibre y) (stepTermOutField y) ≠ 0 ∧
    (fieldStep hT y).outerTests Λ (Φ.c.historyTests.ϑ n) t' (t.label.regionInnerCubes Ω \ R) R (Φ.c.historyTests.stepRadius 𝒲.O n) (stepTermAout y) ≠ 0 ∧
    (T.componentFibre hT f (stepTermFibre y)).zetaTestWeight (.ofCascade Ω R Λ) (stepTermW y) (stepTermVout y) (stepInnerFluct hT y 0) ≠ 0}

/-- **The numbers, the walks, and the regions of a step in a region**, which do not depend on the fields. -/
structure RegionBase {T : Φ.c.historyTests.StepIdentitySetting 𝒲.O Φ.c.minimiser Φ.c.hr Φ.c.hG Φ.c.eMc t.label hk} {hn₀ : n ≤ Φ.D₀.toSeqDom.k} (ht : Φ.IsStepTerm hn₀ Rf D t)
    (Ω : t.label.newRegions hk) (R : Finset (C.s (n + 1) hk).Idx) (Λ : Finset (C.r (n + 1) hk).Idx) [ConnectedSpace G.carrier] [Fact ((refStep T Ω R Λ).seqDom.IsWide (refStep T Ω R Λ).seqDom.collarDomain)] (b : ℝ) where
  u : RegionNums
  nums : u.IsGood 𝒲 hk b
  hj : n + 1 ≤ (S₀).seqDom.k
  hmw : 𝒲.𝔫.mw ≤ (oldSeq (S₀).seqDom n).mM
  hC : RetainedBaseCells (oldSeq (S₀).seqDom n) 𝒲.𝔫.mw
  A : ActStep (S₀).P.hG 𝒲.𝔫.rM 𝒲.𝔫.F hj hmw hC (S₀).seqDom.collarDomain 𝒲.𝔫.γ 𝒲.𝔫.CD
  innerSet_subset : (S₀).innerSet Λ ⊆ bStarO (S₀).seqDom n
  hΩ : DistGE (8 * (C.M * C.R (n + 1) * C.L ^ (n + 1))) ((ℓn).toDomainSeq.Ω (n + 1)) (t.label.Z n)
  lam : FinerIdx (S := (S₀).seqDom) (Nat.le_of_succ_le hj) ⊕ {r // r ∈ t.label.relics} → ℝ
  Ωb : ℕ → Finset (Site (SequenceAverages.N0 (S₀).seqDom))
  /-- The arguments at which the families are read, for every domain. -/
  𝒜r : Finset (C.pi (n + 1) hk).Idx → Set (RepArgs N (SequenceAverages.N0 (S₀).seqDom) (n + 1))
  /-- The regions of the inner integral. -/
  Λ₀ : Finset (scaleGrid (S₀).seqDom (n + 1)).Idx
  Λ' : Finset (scaleGrid (S₀).seqDom (n + 1)).Idx
  gset_Λ₀ : gset (S₀).seqDom (n + 1) Λ₀ = stepO (S₀).seqDom n
  mem_Λ' : ∀ z : Site C.size, C.toScales.emb z ∈ gset (S₀).seqDom (n + 1) Λ' ↔ z ∈ (C.r (n + 1) hk).unionSites Λ
  Λ'_subset : Λ' ⊆ Λ₀

namespace RegionBase

variable {hn₀ : n ≤ Φ.D₀.toSeqDom.k} {ht : Φ.IsStepTerm hn₀ Rf D t} [ConnectedSpace G.carrier] [Fact ((refStep T Ω R Λ).seqDom.IsWide (refStep T Ω R Λ).seqDom.collarDomain)] {b : ℝ} (ba : RegionBase (T := T) ht Ω R Λ b)

include ba in
theorem fifteen_le : 15 ≤ C.L := by have h := 𝒲.L49; have h' := 𝒲.L_eq; omega

include ba in
theorem eleven_le : 11 ≤ C.R (n + 1) := (by norm_num : 11 ≤ 24).trans (𝒲.R24 (n + 1) hk)

include ba in
theorem γr_nonneg : 0 ≤ 𝒲.𝔫.F.γr := ba.nums.γr_nonneg

/-- The walk sequence of the region. -/
abbrev walk := walkSeq (S₀).seqDom n 𝒲.𝔫.mw ba.hmw ba.hC

/-- The domain of the old terms in the arguments of `P(X)`. -/
def oldDom (𝒜r : Set (RepArgs N (SequenceAverages.N0 (S₀).seqDom) (n + 1))) (X : Finset (C.pi (n + 1) hk).Idx) :
    ScaleForms N (SequenceAverages.N0 (S₀).seqDom) → t.Pending → Set (RepArgs N (SequenceAverages.N0 (S₀).seqDom) (n + 1)) :=
  (S₀).oldTermsDomain (hj := ba.hj) (S₀).P.hG ht.isTerm ba.fifteen_le ba.eleven_le ba.hΩ ba.lam ba.Ωb X ba.u.c₀ ba.u.t₀ 𝒲.F.β ba.u.ts
    (nearFactor (S₀).seqDom n 𝒲.F (4 * Label.reach C n)) ba.u.Kb 𝒜r

/-- The number of the bound of `P(X)`. -/
def bP : ℝ := Real.exp (2 * Φ.c.κ) * stepE₀ 𝒲.𝔫.F (Module.finrank ℝ (JacReal.VR Φ.c.hG)) C.L C.eM Φ.c.κ + 6 * ba.u.β

/-- **The conditions on the domain of the old terms.** -/
structure IsGood : Prop where
  /-- The boundary terms and the relic terms have the shape of the class, each with one of the two margins. -/
  shape : ∀ i ∈ TermAction.bdSet t.label (ℓn).toDomainSeq (Nat.le_of_succ_le ba.hj),
    (t.oldTerm Φ.c (ℓn).toDomainSeq (Nat.le_of_succ_le ba.hj) (ba.lam i) ba.Ωb i).B.HasShapeAt G (t.oldTerm Φ.c (ℓn).toDomainSeq (Nat.le_of_succ_le ba.hj) (ba.lam i) ba.Ωb i).X ba.Ωb ⟨Φ.c.rotationRadius, ba.lam i, Φ.c.boundaryFieldRadius⟩ (t.oldTerm Φ.c (ℓn).toDomainSeq (Nat.le_of_succ_le ba.hj) (ba.lam i) ba.Ωb i).geo
      (t.oldTerm Φ.c (ℓn).toDomainSeq (Nat.le_of_succ_le ba.hj) (ba.lam i) ba.Ωb i).Sd (t.oldTerm Φ.c (ℓn).toDomainSeq (Nat.le_of_succ_le ba.hj) (ba.lam i) ba.Ωb i).ad (t.oldTerm Φ.c (ℓn).toDomainSeq (Nat.le_of_succ_le ba.hj) (ba.lam i) ba.Ωb i).An
  /-- The conditions of the old terms are free of the pending variables without a relic region, and they hold at the joined pairs. -/
  pending_free : ∀ X, (ℓn).bdRelics (Fin.last n) X = ∅ → ∀ F p p', ba.oldDom (ba.𝒜r X) X F p = ba.oldDom (ba.𝒜r X) X F p'
  good : ∀ {X : Finset (C.pi (n + 1) hk).Idx} {fl : ScaleForms N (SequenceAverages.N0 (S₀).seqDom)}, fl ∈ Φ.fluct (t.formation.step hk (.ofCascade Ω R Λ) T.hLR) → (∀ l μ x, fl l μ x ∈ G.lie) →
      ∀ {p : t.Pending} {P : PairData Φ.D₀.toSeqDom N} {F : BaseForms N Φ.D₀.toSeqDom}, JoinedToReal G (formedSet Φ.Q₀ Φ.ρ Φ.roots .large) (P, F) → P.IsSeparated → P.j = n + 1 →
      (∀ l ≤ n + 1, P.Ω l = (S₀).seqDom.Ω l) → P.X = C.toScales.toTorus ((S₀).termSet kR X) → IsRegularIn Φ.c.hG (S₀).seqDom Φ.τr P.j P.Ω ((S₀).newMargin kR X) P.U →
    ∀ {Rb : Fin (n + 1) → Set (Fin 4 × Site (SequenceAverages.N0 (S₀).seqDom))} {Sb : ℕ → Set (Fin 4 × Site (SequenceAverages.N0 (S₀).seqDom))}
      {ad : Set (Site (SequenceAverages.N0 (S₀).seqDom) → (Matrix (Fin N) (Fin N) ℂ)ˣ)},
    (∀ (l : Fin (n + 1)) μ (x : Site C.size), (μ, x) ∈ t.formation.boundaryBonds (l + 1) →
      (∃ A ∈ (ℓn).boundaryFieldReach (n + 1) hk 0 kR X, x ∈ A ∧ x + C.L ^ (l : ℕ) • unit _ μ ∈ A) → (μ, x.cast eN) ∈ Rb l) →
    (∀ l, Rb l ⊆ Sb (l + 1)) →
    (∀ q ∈ ad, (fun x : Site C.size => q (x.cast eN)) ∈ (ℓn).anchorRotations N (n + 1) ((C.pi (n + 1) hk).unionSites (enlargeIter 0 X)) fun m => 1 * (C.anchorConst * Φ.c.collection.ρ₂ m) * 2⁻¹ ^ (n + 1 - m)) →
    IsGoodAt (S := (S₀).seqDom) (R' := Φ.D₀.toSeqDom.R) (hR' := Φ.D₀.toSeqDom.one_le_R) (Ω' := Φ.D₀.toSeqDom.Ω) (h0 := Φ.D₀.toSeqDom.Ω_zero) (h1 := Φ.D₀.toSeqDom.Ω_succ) (h2 := Φ.D₀.toSeqDom.Ω_top)
      (h3 := Φ.D₀.toSeqDom.cubes) (h4 := Φ.D₀.toSeqDom.sep) Φ.Q₀ (ba.oldDom (ba.𝒜r X) X fl p) ((S₀).termSites kR X) (S₀).labelSites Rb ((S₀).fieldZone kR X) ((S₀).formZone kR X) ba.u.t₀ ba.u.ν₁ ba.u.γ₀
      (fun l => ((ℓn).rotationLayers (n + 1) hk l).image (Site.cast eN)) ⟨Φ.c.rotationRadius, 1, Φ.c.boundaryFieldRadius⟩ Sb ad P F
  /-- The domains do not read the boundary fields. -/
  last : ∀ X (x : RepArgs N (SequenceAverages.N0 (S₀).seqDom) (n + 1)) h', x ∈ ba.𝒜r X → { x with h := h' } ∈ ba.𝒜r X
  /-- The bounds of the outer variable. -/
  outer : ∀ fl ∈ Φ.fluct (t.formation.step hk (.ofCascade Ω R Λ) T.hLR), (∀ l μ x, fl l μ x ∈ G.lie) →
    StepOuter G (Φ.s.g n) (Φ.K₁ * (Φ.s.ϑ n / Φ.s.g n)) (Φ.K₂ * (Φ.s.ϑ n / Φ.s.g n)) (Fin.last n) ((S₀).outerRecs Λ ba.hmw ba.hC (Fin.last n)) ((S₀).nearRecs Λ ba.hmw ba.hC) (cutForms (n + 1) fl)
  /-- The pairs on the sets inside `Λ_{n+1}` lie in the spaces of the new regular terms, and in the class of the second family with a neighbourhood. -/
  read : ∀ X ∈ (ℓn).boundaryDomains (Fin.last n), ∀ hXY : (C.pi (n + 1) hk).unionSites X ⊆ (ℓn).boundarySupport (n + 1) hk 0 kR X, (C.pi (n + 1) hk).unionSites X ⊆ (ℓn).Λ (n + 1) →
    ∀ F p (s : BdArgs N C.size (n + 1) ((ℓn).boundarySupport (n + 1) hk 0 kR X)), BdArgs.cast eN (rfl : (S₀).termSites kR X = _) s ∈
      stepSet Φ.c.hG (S₀).seqDom (S₀).labelSites ((S₀).fieldZone kR X) ((S₀).formZone kR X) Φ.Q₀.βd ba.u.t₀ (2 * ba.u.ν₁ + ba.u.ε) (ba.u.γ₀ + ba.u.ε) ba.u.θ ((S₀).outerRecs Λ ba.hmw ba.hC)
        (fun l => 2 * Φ.c.boundaryFieldRadius (l + 1)) (Φ.s.g n) (Φ.K₁ * (Φ.s.ϑ n / Φ.s.g n)) (Φ.K₂ * (Φ.s.ϑ n / Φ.s.g n)) (Fin.last n) ((S₀).nearRecs Λ ba.hmw ba.hC) univ
        ((S₀).newDomain Φ.Pd kR (fun i => Φ.c.fR * Φ.c.α₀ i) (fun i => Φ.c.fR * Φ.c.α₁ i) (fun X => ba.oldDom (ba.𝒜r X) X) X) F p →
      s.1.restrict hXY ∈ Φ.Sp.regularPairs Φ.c (n + 1) hk X ∩ innerPairs G (torusOver Φ.D₀ hk (Φ.openOver Rf (n + 1))) X

end RegionBase

/-- **The objects of a step in a region**: the walks, the geometry of the step for every field, the old terms and the couplings, the inner region with its step, and the inner systems. -/
structure RegionObjs {T : Φ.c.historyTests.StepIdentitySetting 𝒲.O Φ.c.minimiser Φ.c.hr Φ.c.hG Φ.c.eMc t.label hk} {hn₀ : n ≤ Φ.D₀.toSeqDom.k} {ht : Φ.IsStepTerm hn₀ Rf D t}
    {Ω : t.label.newRegions hk} {R : Finset (C.s (n + 1) hk).Idx} {Λ : Finset (C.r (n + 1) hk).Idx} [ConnectedSpace G.carrier] [Fact ((refStep T Ω R Λ).seqDom.IsWide (refStep T Ω R Λ).seqDom.collarDomain)] {b : ℝ} (ba : RegionBase (T := T) ht Ω R Λ b) (hT : T.HasReferenceFamilies) (t' : ℝ≥0∞) (Q : Set (t.stepTermField Φ.c f T Ω R Λ)) (ω₀ : goodFields f hT Ω R Λ t' Q) where
  /-- The geometry for every field. -/
  hst : ∀ y : goodFields f hT Ω R Λ t' Q, (fieldStep hT y.1).W.IsStepSupport Φ.c.historyTests.cubeTest.hr (fieldStep hT ω₀.1).P.hG
      Φ.c.historyTests.cubeTest.a₀v Φ.c.historyTests.cubeTest.a₁v 𝒲.B₃ 𝒲.εBF 𝒲.cloc (Data.afterStep Φ.c.historyTests.cubeTest.hr n hk (fieldStep hT y.1).V (fieldStep hT y.1).Vn)
      (Φ.c.historyTests.newDataConstant T.ε) n 𝒲.ν.mc 𝒲.ν.mw 𝒲.ν.RW (fieldStep hT ω₀.1).seqDom.collarDomain
  Qp : PairSetting (fieldStep hT ω₀.1).P.hG (fieldStep hT ω₀.1).seqDom
  Qp_βd : Qp.βd = Φ.Q₀.βd
  Qp_Br : Qp.Br = Φ.Q₀.Br
  hQp : Qp.HasNumbers 𝒲.P₀ 𝒲.ν Φ.c.κ
  /-- The old terms and the couplings. -/
  OD : OldTermData (fieldStep hT ω₀.1).seqDom n
  hNt : IsLeast {m : ℕ | ((C.L : ℝ) ^ m)⁻¹ ≤ Φ.c.ᾱ₀} OD.Nt
  /-- The old terms are those of the label. -/
  OD_eq : OD = t.label.oldTermData ht.nested (.ofCascade Ω R Λ) T.hLR ht.isTerm.cutoff OD.Nt
  𝒞 : StepCouplings Φ.ref ((hst ω₀).toStepGeometry 𝒲.L_eq Qp hQp OD hNt) Φ.c.ᾱ₀ Φ.c.ᾱ₁ 𝒲.E₁
  𝒞_g : 𝒞.g = Φ.s.g n
  𝒞_β : ∀ j, 1 ≤ j → j ≤ n → 𝒞.β j = D.β j + D.βc j
  𝒞_T : ∀ j, 1 ≤ j → j ≤ n → (𝒞.T j).E = regularTermFamily (ℓn).toDomainSeq (fun j hj =>
      (D.E j hj + D.Ec j hj)) j
  /-- The arguments of the old regular terms are those of the step on the torus. -/
  𝒞_arg : ∀ j, 1 ≤ j → j ≤ n → (fun X => (𝒞.T j).dom.arg X) =
    moveArgs Qp j (min Φ.c.ᾱ₀ Φ.c.ᾱ₁) (pairClass Qp (min Φ.c.ᾱ₀ Φ.c.ᾱ₁) (Φ.collected Rf : ℕ → RealPairSets (fieldStep hT ω₀.1).seqDom N) j)
  /-- The background of every field as data of the geometry of the field `ω₀`. -/
  Dy : ∀ _ : goodFields f hT Ω R Λ t' Q, StepData (fieldStep hT ω₀.1).P.hG (fieldStep hT ω₀.1).seqDom Φ.c.historyTests.cubeTest.a₀v Φ.c.historyTests.cubeTest.a₁v 𝒲.B₃ 𝒲.εBF
      ((hst ω₀).toStepGeometry 𝒲.L_eq Qp hQp OD hNt).W
  /-- The background on the support, which is trivial outside it. -/
  Dy_U : ∀ y, (Dy y).U = Config.cast eN (fieldStep hT y.1).supportBackground.toConfig
  small : ∀ y, 𝒲.B₃ * (Dy y).ε₁ ≤ 𝒲.cloc
  geo_eq : ∀ y, (hst y).toStepGeometry 𝒲.L_eq Qp hQp OD hNt = ((hst ω₀).toStepGeometry 𝒲.L_eq Qp hQp OD hNt).withBg (Dy y) (small y)
  /-- The backgrounds are arguments of the old terms, and the classes of the arguments of `P(X)` are read by them. -/
  args : ∀ y, BgArgs OD 𝒞.T (Dy y).U
  reads : ∀ (X : Finset (C.pi (n + 1) hk).Idx) (Y : Finset (scaleGrid (S₀).seqDom n).Idx), coarseSet (S₀).seqDom ba.hj Y ⊆ (X : Finset (stepGrid (S₀).seqDom ba.hj).Idx) →
    ReadsClass ((hst ω₀).toStepGeometry 𝒲.L_eq Qp hQp OD hNt) 𝒞.T (gset (S₀).seqDom n Y) (ba.𝒜r X)
  /-- The operators of the walks of `V₀`. -/
  O : StepObjs (fieldStep hT ω₀.1).P.hG 𝒲.𝔫.rM 𝒲.F (S := ((hst ω₀).toStepGeometry 𝒲.L_eq Qp hQp OD hNt).S) ba.hj ba.hmw ba.hC ((hst ω₀).toStepGeometry 𝒲.L_eq Qp hQp OD hNt).ΩD
      ((hst ω₀).toStepGeometry 𝒲.L_eq Qp hQp OD hNt).Q ((hst ω₀).toStepGeometry 𝒲.L_eq Qp hQp OD hNt).D.U 𝒲.𝔫.γ ba.u.Bv ba.u.κp ba.u.c₁₂ ba.u.C₁₉ ba.u.a₃ ba.u.a₅ ba.u.αb ba.u.C₁₇

namespace RegionObjs

variable {hT : T.HasReferenceFamilies} {hn₀ : n ≤ Φ.D₀.toSeqDom.k} {ht : Φ.IsStepTerm hn₀ Rf D t} {Q : Set (t.stepTermField Φ.c f T Ω R Λ)} {ω₀ : goodFields f hT Ω R Λ t' Q}
  [ConnectedSpace G.carrier] [Fact ((refStep T Ω R Λ).seqDom.IsWide (refStep T Ω R Λ).seqDom.collarDomain)] {b : ℝ} {ba : RegionBase (T := T) ht Ω R Λ b} (o : RegionObjs ba hT t' Q ω₀)

/-- The geometry of the step of a field. -/
abbrev geo (y : goodFields f hT Ω R Λ t' Q) := (o.hst y).toStepGeometry 𝒲.L_eq o.Qp o.hQp o.OD o.hNt

/-- The outer field of a field of the new term. -/
def Ao (y : goodFields f hT Ω R Λ t' Q) : Fd N (S₀).seqDom n :=
  WalkFamilies.ActStep.formOf (S := (S₀).seqDom) (S₀).size_eq ((Label.StepChoice.ofCascade (ℓ := t.label) Ω R Λ).outerBonds Λ) ((fieldStep hT y.1).outerField Λ (stepTermAout y.1))

/-- The fluctuation fields and the boundary fields of a field of the new term, on the lattice of the step. -/
def Fl (y : goodFields f hT Ω R Λ t' Q) : ScaleForms N (SequenceAverages.N0 (S₀).seqDom) := fun l => Form1.cast eN (cutForms (n + 1) (t.stepFluct Φ.c f T Ω R Λ y.1) l)

def hb (y : goodFields f hT Ω R Λ t' Q) : Fin (n + 1) → Form1 N (SequenceAverages.N0 (S₀).seqDom) := fun i =>
  Form1.cast eN ((t.formation.step hk (.ofCascade Ω R Λ) T.hLR).boundaryFields Φ.c.boundaryParams (fieldStep hT y.1).background (i + 1))

/-- The potentials of the localised action at the background of a field. -/
def Vb (y : goodFields f hT Ω R Λ t' Q) : Finset (scaleGrid (S₀).seqDom n).Idx → Fd N (S₀).seqDom n → ℂ :=
  bgPotential (𝒲.potO hk) ((o.geo ω₀).withBg (o.Dy y) (o.small y)) (o.𝒞.withBg (o.Dy y) (o.small y))

/-- **The potentials of the weights are those of the cut and of the uncut walks, and are holomorphic in the outer field** (Core, the last clause of `thm:step-density`(iii)): `vR y` and `vW y` are the
potentials of `ℜ` and of `𝔚` at the background of the field `y` and at its outer field, for quadruples `Ψ y` and transformations `u y` of the uncut walks, and the terms are holomorphic along every
holomorphic family of outer fields and outer variables. -/
def IsWeightForms (vR vW : goodFields f hT Ω R Λ t' Q → Finset ba.A.cubes.Idx → ℂ) : Prop :=
  ∃ (Ψ : goodFields f hT Ω R Λ t' Q → ba.A.outerI ((S₀).innerSet Λ) → Quad ba.walk N)
    (u : goodFields f hT Ω R Λ t' Q → ba.A.outerI ((S₀).innerSet Λ) → Site (SequenceAverages.N0 ba.walk) → (Matrix (Fin N) (Fin N) ℂ)ˣ),
    (∀ y, vR y = fun Y' => ba.A.cutPot ((S₀).innerSet Λ) ((S₀).bondComp Λ) ((S₀).compRegion ba.u.m) Y' ⟨(o.Dy y).U, 0, 0, _root_.CoreLean.current (aC ba.walk) (S₀).P.hG (o.Dy y).U⟩ (outerDataAt 𝒮 ω₀ ba.A (fun y => stepTermAout y.1) y) +
      ba.A.uncutPot ((S₀).innerSet Λ) ((S₀).bondComp Λ) ((S₀).compRegion ba.u.m) Y' ⟨(o.Dy y).U, 0, 0, _root_.CoreLean.current (aC ba.walk) (S₀).P.hG (o.Dy y).U⟩ (Ψ y) (u y) (outerDataAt 𝒮 ω₀ ba.A (fun y => stepTermAout y.1) y)) ∧
    (∀ y, vW y = fun Y' => ba.A.changePot ((S₀).innerSet Λ) ((S₀).bondComp Λ) ((S₀).compRegion ba.u.m) Y' (Ψ y) (u y) (outerVarAt 𝒮 ω₀ ba.A (fun y => stepTermAout y.1) y)
      (outerDataAt 𝒮 ω₀ ba.A (fun y => stepTermAout y.1) y - outerVarAt 𝒮 ω₀ ba.A (fun y => stepTermAout y.1) y)) ∧
    ∀ X : Finset (C.pi (n + 1) hk).Idx, IsConn X → ∀ y, ∀ Y' ∈ domains ba.A.cubes.num, CubeGrid.activityCentre ba.A.cubes (stepGrid (S₀).seqDom ba.hj) Y' = X →
      IsWeightHolo 𝒮 ω₀ ba.A ((S₀).innerSet Λ) ((S₀).bondComp Λ) ((S₀).compRegion ba.u.m) (o.Dy y).U (Ψ y) (u y) Y'

/-- The objects of the inner integral for every field. -/
structure Inner where
  O : ∀ y : goodFields f hT Ω R Λ t' Q, StepObjs (fieldStep hT ω₀.1).P.hG 𝒲.𝔫.rM 𝒲.F (S := (o.geo ω₀).S) ba.hj ba.hmw ba.hC (o.geo ω₀).ΩD (o.geo ω₀).Q (o.Dy y).U
    𝒲.𝔫.γ ba.u.Bv ba.u.κp ba.u.c₁₂ ba.u.C₁₉ ba.u.a₃ ba.u.a₅ ba.u.αb ba.u.C₁₇
  𝓛 : goodFields f hT Ω R Λ t' Q → Set (RepCoords (S₀).P.hG (SequenceAverages.N0 ba.walk) (n + 1))
  w : goodFields f hT Ω R Λ t' Q → RepCoords (S₀).P.hG (SequenceAverages.N0 ba.walk) (n + 1) → QuadCoord (S₀).P.hG (S := ba.walk)
  fd : goodFields f hT Ω R Λ t' Q → RepCoords (S₀).P.hG (SequenceAverages.N0 ba.walk) (n + 1) → LBond ba.walk → Matrix (Fin N) (Fin N) ℂ
  l : goodFields f hT Ω R Λ t' Q → RepCoords (S₀).P.hG (SequenceAverages.N0 ba.walk) (n + 1)
  t_pos : 0 < Φ.s.ϑ n / Φ.s.g n
  /-- The step on the inner region. -/
  inner : IsInner (S₀).seqDom n (gset (S₀).seqDom (n + 1) ba.Λ')
  𝒞' : ∀ y, StepCouplings Φ.ref ((o.geo y).onRegion (gset (S₀).seqDom (n + 1) ba.Λ') inner) Φ.c.ᾱ₀ Φ.c.ᾱ₁ 𝒲.E₁
  X : ∀ y, FluctStep (𝒲.𝔫.withThreshold (5 / 3 * Φ.s.ϑ n)) ((o.geo y).onRegion (gset (S₀).seqDom (n + 1) ba.Λ') inner) (𝒞' y)
  /-- The potentials of the weights. -/
  vR : goodFields f hT Ω R Λ t' Q → Finset ba.A.cubes.Idx → ℂ
  vW : goodFields f hT Ω R Λ t' Q → Finset ba.A.cubes.Idx → ℂ

/-- The other potentials of the exponent at the background of a field. -/
def Vr (i : o.Inner) (y : goodFields f hT Ω R Λ t' Q) : Finset (scaleGrid (S₀).seqDom n).Idx → Fd N (S₀).seqDom n → ℂ :=
  (fieldStep hT ω₀.1).densityRest (hj := ba.hj) (hmw' := ba.hmw) (hC := ba.hC) (o.hst ω₀) 𝒲.L_eq o.Qp o.hQp o.OD o.hNt o.𝒞 ht.isTerm ba.fifteen_le ba.eleven_le ba.hΩ ba.lam ba.Ωb (i.O y) (Fl y)
    (t.pending (t.stepTermBase Φ.c f T Ω R Λ y.1)) (hb y)

variable (i : o.Inner)

/-- The threshold `𝗍 = ϑ_n/g_n` of the inner integral. -/
local notation "𝗍" => Φ.s.ϑ n / Φ.s.g n

/-- **The potentials of the inner systems.** -/
def IsInnerPot (y : goodFields f hT Ω R Λ t' Q) : Prop :=
  IsPot G ba.Λ' ((S₀).innerSet Λ) (i.𝓛 y) Φ.c.κ 𝒲.E₁
    ((outerPotentialConst (𝒲.𝔫.withThreshold ((8 / 3 + 2 * Φ.K₂) * Φ.s.ϑ n)) ((C.L : ℝ) ^ C.eM) (5 / 3 * 𝗍) ba.u.y₀ + (𝒲.𝔫.C₁₀ * 𝒲.E₁ * ((8 / 3 + 2 * Φ.K₂) * Φ.s.ϑ n) * ((𝒲.R₀.L : ℝ) ^ C.eM) ^ 𝒲.𝔫.q + ba.u.τ) / 𝒲.E₁) +
      𝒲.𝔫.F.tailEps ba.walk 𝒲.𝔫.CD (((S₀).seqDom.L : ℝ) ^ (S₀).seqDom.mM) Φ.c.κ ba.u.rr 𝗍 (2 * Φ.K₂ * 𝗍 + 1)) (5 / 3 * 𝗍)
    (ba.A.innerV ((S₀).innerSet Λ) ba.u.rr Finset.univ (o.Dy y).U (i.w y) (i.fd y) fun Y _ B => o.Vb y Y (B + Ao y) + o.Vr i y Y (B + Ao y))

/-- **The numbers `P(X)` of a region.** -/
def polymer (hP : ∀ y, o.IsInnerPot i y) (y : goodFields f hT Ω R Λ t' Q) (X : Finset (C.pi (n + 1) hk).Idx) : ℂ :=
  (fieldStep hT y.1).stepPolymer Λ ba.A
    (fun X => ba.A.innerE ((S₀).innerSet Λ) ba.u.rr Finset.univ (o.Dy y).U (i.w y) (i.fd y) i.t_pos (hP y) (i.l y) (X : Finset (stepGrid (S₀).seqDom ba.hj).Idx))
    (fun X => (i.X y).detPolymer 𝒲.Br_eq X) ba.Λ₀ ba.Λ' (fun Y => o.Vb y Y (Ao y)) (fun Y => o.Vr i y Y (Ao y))
    (fun Y => ba.A.tailOuterPot ((S₀).innerSet Λ) ba.u.rr Y ⟨(o.Dy y).U, 0, 0, _root_.CoreLean.current (aC ba.walk) (S₀).P.hG (o.Dy y).U⟩
      (ba.A.dataOf (S₀).size_eq ((Label.StepChoice.ofCascade (ℓ := t.label) Ω R Λ).outerBonds Λ) ((fieldStep hT y.1).outerField Λ (stepTermAout y.1))))
    (i.vR y) (i.vW y) (stepTermAout y.1) X

/-- **A family of numbers at the fields is a part of a boundary term** over the arguments of `P(X)`, with a bound. -/
def IsPart (X : Finset (C.pi (n + 1) hk).Idx) (v : goodFields f hT Ω R Λ t' Q → ℂ) (B : ℝ) : Prop :=
  HasPart G (S₀).labelSites ((S₀).readRecs Sbn kR X) (((ℓn).bdRelics (Fin.last n) X).biUnion C.relicAnchors |>.image (Site.cast eN))
    (stepSet Φ.c.hG (S₀).seqDom (Y := (S₀).termSites kR X) (S₀).labelSites ((S₀).fieldZone kR X) ((S₀).formZone kR X) Φ.Q₀.βd ba.u.t₀ (2 * ba.u.ν₁ + ba.u.ε) (ba.u.γ₀ + ba.u.ε) ba.u.θ ((S₀).outerRecs Λ ba.hmw ba.hC)
      (fun l => 2 * Φ.c.boundaryFieldRadius (l + 1)) (Φ.s.g n) (Φ.K₁ * 𝗍) (Φ.K₂ * 𝗍) (Fin.last n) ((S₀).nearRecs Λ ba.hmw ba.hC) univ
      (boundedArgs Φ.c.hG (S₀).seqDom ((S₀).fieldZone kR X) ((S₀).formZone kR X) Φ.Q₀.βd ba.u.t₀ (2 * ba.u.ν₁ + ba.u.ε) (ba.u.γ₀ + ba.u.ε) ba.u.θ ((S₀).outerRecs Λ ba.hmw ba.hC)
        (fun l => 2 * Φ.c.boundaryFieldRadius (l + 1)) (Φ.s.g n) (Φ.K₁ * 𝗍) (Φ.K₂ * 𝗍) (Fin.last n) ((S₀).nearRecs Λ ba.hmw ba.hC) (ba.oldDom (ba.𝒜r X) X)))
    (Fl (Q := Q) (hT := hT)) (fun y => t.pending (t.stepTermBase Φ.c f T Ω R Λ y.1))
    (fun y => (PairOn.ofCurrent (aC (S₀).seqDom) Φ.c.hG ((S₀).termSites kR X) (o.Dy y).U, 1, hb y)) ((ℓn).bdRelics (Fin.last n) X = ∅) v B

/-- The exponent of the inner integral of a field. -/
def innerExp (hP : ∀ y, o.IsInnerPot i y) (y : goodFields f hT Ω R Λ t' Q) : ℂ :=
  Real.log ((fieldStep hT y.1).centralFactorIn Λ) + Real.log (∫ Z, Real.exp (-(fieldStep hT y.1).innerGaussForm Λ Z / 2)) +
    ((∑ Y ∈ Finset.univ.filter (fun Y => Meets ba.Λ₀ Y ∧ Disjoint (gset (S₀).seqDom n Y) (gset (S₀).seqDom (n + 1) ba.Λ')), o.Vb y Y (Ao y) +
        ∑ Y ∈ (domains (scaleCells (S₀).seqDom n)).filter (fun Y => Disjoint (gset (S₀).seqDom n Y) (gset (S₀).seqDom (n + 1) ba.Λ')), o.Vr i y Y (Ao y)) +
      (∑ Y, ba.A.tailOuterPot ((S₀).innerSet Λ) ba.u.rr Y ⟨(o.Dy y).U, 0, 0, _root_.CoreLean.current (aC ba.walk) (S₀).P.hG (o.Dy y).U⟩
          (ba.A.dataOf (S₀).size_eq ((Label.StepChoice.ofCascade (ℓ := t.label) Ω R Λ).outerBonds Λ) ((fieldStep hT y.1).outerField Λ (stepTermAout y.1))) +
        ∑ X ∈ Finset.univ.filter fun X => (scaleGrid (S₀).seqDom (n + 1)).Conn X,
          ba.A.innerE ((S₀).innerSet Λ) ba.u.rr Finset.univ (o.Dy y).U (i.w y) (i.fd y) i.t_pos (hP y) (i.l y) X))

/-- **The conditions on the objects of the inner integral.** -/
structure IsGoodInner : Prop where
  /-- The couplings and the cut-offs of the steps on the inner region are those of the density. -/
  g_eq : ∀ y, (i.𝒞' y).g = Φ.s.g n
  β_eq : ∀ y j, 1 ≤ j → j ≤ n → (i.𝒞' y).β j = D.β j + D.βc j
  T_eq : ∀ y j, (i.𝒞' y).T j = o.𝒞.T j
  cut : ∀ y b s, (i.X y).cut.χ b s = if s < Φ.s.ϑ n then 1 else 0
  /-- The coordinate settings of the steps are those of the unit lattice at the reference configuration. -/
  coordinate : ∀ y, ∃ τ : CoordSetting G (r0 (hS (fieldStep hT y.1).seqDom) (avgHoloRadius Φ.c.r (fieldStep hT y.1).seqDom.L)) (hS (fieldStep hT y.1).seqDom) (fieldStep hT y.1).seqDom.mT
      (fieldStep hT y.1).seqDom.k n, τ.Vref = (i.X y).avg ∧ (∀ c, c ∈ τ.cset ↔ c ∈ cO (fieldStep hT y.1).seqDom n) ∧
    IsCoordinateLink ((t.label.stepSeq T.hLR Ω).cellNum_eq_nn hk) ((t.label.stepSeq T.hLR Ω).nn_toSeqDom_eq_L_mul_cellNum hk) τ (t.label.stepCoordinateSets T.hLR Ω)
      (fieldStep hT y.1).stepReference.toConfig
  link : ∀ y, IsFormLink (S₀).P.hG (S₀).size_eq (S₀).seqDom.collarDomain (fieldStep hT y.1).unitForms (o.Dy y).U (_root_.CoreLean.current (aC ba.walk) (S₀).P.hG (o.Dy y).U) (i.X y).σ
  /-- The inner systems, at the point of the background and of the outer field. -/
  sys : ∀ y, ba.A.IsInnerSystem ((S₀).innerSet Λ) ba.u.rr Finset.univ (i.𝓛 y) ba.u.CA 𝗍 (2 * Φ.K₂ * 𝗍 + 1) ba.u.η (o.Dy y).U (i.w y) (i.fd y)
  l_mem : ∀ y, i.l y ∈ i.𝓛 y
  pt_l : ∀ y, @WalkFamilies.pt N G (S₀).P.hG ba.walk (o.Dy y).U (i.w y (i.l y)) = ⟨(o.Dy y).U, 0, 0, _root_.CoreLean.current (aC ba.walk) (S₀).P.hG (o.Dy y).U⟩
  fd_l : ∀ y, i.fd y (i.l y) = ba.A.dataOf (S₀).size_eq ((Label.StepChoice.ofCascade (ℓ := t.label) Ω R Λ).outerBonds Λ) ((fieldStep hT y.1).outerField Λ (stepTermAout y.1))
  /-- The properties of the background quadruple for the bonds of every set of the step. -/
  bg : ∀ y, ∀ Sb ⊆ bStarO (S₀).seqDom n, ba.A.Bg Sb ⟨(o.Dy y).U, 0, 0, _root_.CoreLean.current (aC ba.walk) (S₀).P.hG (o.Dy y).U⟩ (i.X y).σ
  /-- The terms of the weights are the sums of their potentials. -/
  weightR : ∀ y : goodFields f hT Ω R Λ t' Q, ((weightRemainder (unitComp T Ω R Λ) ((fieldStep hT y.1).totalOuterForm Λ) (compQuad ba.A ba.γr_nonneg ba.innerSet_subset ba.u.m (t.stepTermToBlock Φ.c f T Ω R Λ y.1) (stepTermFibre y.1) (stepTermVout y.1))
      ((fieldStep hT y.1).change ((fieldStep hT y.1).outerVariable Λ (stepTermAout y.1))) : ℝ) : ℂ) = ∑ X ∈ domains (C.pi (n + 1) hk).num, ba.A.remainderTerm (stepGrid (S₀).seqDom ba.hj) (i.vR y) X
  weightW : ∀ y : goodFields f hT Ω R Λ t' Q, ((weightChange (unitComp T Ω R Λ) (compQuad ba.A ba.γr_nonneg ba.innerSet_subset ba.u.m (t.stepTermToBlock Φ.c f T Ω R Λ y.1) (stepTermFibre y.1) (stepTermVout y.1))
      ((fieldStep hT y.1).outerVariable Λ (stepTermAout y.1)) ((fieldStep hT y.1).change ((fieldStep hT y.1).outerVariable Λ (stepTermAout y.1))) : ℝ) : ℂ) =
        ∑ X ∈ domains (C.pi (n + 1) hk).num, ba.A.remainderTerm (stepGrid (S₀).seqDom ba.hj) (i.vW y) X
  /-- The terms of the weights are parts, and their potentials vanish at the sets which do not read the outer field. -/
  partR : ∀ X ∈ (ℓn).boundaryDomains (Fin.last n), o.IsPart X (fun y => ba.A.remainderTerm (stepGrid (S₀).seqDom ba.hj) (i.vR y) X) (ba.u.β * Real.exp (-(23 / 20 * Φ.c.κ * (C.pi (n + 1) hk).linSize X)))
  partW : ∀ X ∈ (ℓn).boundaryDomains (Fin.last n), o.IsPart X (fun y => ba.A.remainderTerm (stepGrid (S₀).seqDom ba.hj) (i.vW y) X) (ba.u.β * Real.exp (-(23 / 20 * Φ.c.κ * (C.pi (n + 1) hk).linSize X)))
  forms : o.IsWeightForms i.vR i.vW
  zero : ∀ y (Y : Finset ba.A.cubes.Idx), IsConn Y → (∀ (B : (Label.StepChoice.ofCascade (ℓ := t.label) Ω R Λ).outerBonds Λ → GaugeGroup.LieSpace (S₀).P.hG) (c : LBond ba.walk),
    WalkFamilies.cm c ∈ cubeSet ba.A.cubes Y → ba.A.dataOf (S₀).size_eq ((Label.StepChoice.ofCascade (ℓ := t.label) Ω R Λ).outerBonds Λ) B c = 0) → i.vR y Y = 0 ∧ i.vW y Y = 0

end RegionObjs

/-- The potentials of the localised action in the two forms of the geometry. -/
theorem bgPotential_congr {𝔫 : FluctNums} {k mM : ℕ} {R₀ : SeqDom} {hG : G.LieInput} {P₀ : DerivedConstants hG R₀.L} {ν : SettingNumbers} {κ mm aV0 aV1 B₃ εBF cloc α₀ α₁ E₀ : ℝ} {ρ : RefNumbers}
    (𝒱 : LAPots 𝔫 hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM ρ α₀ α₁ E₀) {𝒢 𝒢' : StepGeometry hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM} (e : 𝒢 = 𝒢') (𝒞 : StepCouplings ρ 𝒢' α₀ α₁ E₀) :
    HEq (bgPotential 𝒱 𝒢 (cast (congrArg (fun 𝒢 => StepCouplings ρ 𝒢 α₀ α₁ E₀) e.symm) 𝒞)) (bgPotential 𝒱 𝒢' 𝒞) := by
  subst e
  rfl

end Notation

end CoreLean.WilsonLoop

end
