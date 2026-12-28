module

public import CoreLean.WilsonLoop.Core.RegionWeightSums

@[expose] public section

/-!
# The Inner Objects of a Region Exist

* `RegionObjs.exists_isGoodInner`: **the objects of the inner integral of a region exist** with all their conditions: the operators, the steps on the inner region, the inner systems at the backgrounds,
  and the potentials of the weights.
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
  {t' : ℝ≥0∞} {Ω : t.label.newRegions hk} {R : Finset (C.s (n + 1) hk).Idx} {Λ : Finset (C.r (n + 1) hk).Idx} {hn₀ : n ≤ Φ.D₀.toSeqDom.k}


variable [ConnectedSpace G.carrier] [Fact ((refStep T Ω R Λ).seqDom.IsWide (refStep T Ω R Λ).seqDom.collarDomain)] {b : ℝ}

namespace RegionObjs

variable {h : IsRegionStep 𝒲 D f T t' Ω R Λ} {ht : Φ.IsStepTerm hn₀ Rf D t} {Q : Set (t.stepTermField Φ.c f T Ω R Λ)} {ω₀ : goodFields f h.split.reference Ω R Λ t' Q}
  {ba : RegionBase (T := T) ht Ω R Λ b} (o : RegionObjs ba h.split.reference t' Q ω₀)

/-- **The objects of the inner integral of a region exist.** -/
theorem exists_isGoodInner (hQ : ∀ y ∈ Q, ∀ᵐ Ain, (y, Ain) ∉ badInner f h.split.reference Ω R Λ) (hba : ba.IsGood) (hon : RegionObjsNums 𝒲) (hin : RegionInnerNums 𝒲) (hw : RegionWeightNums 𝒲 n ba.u) :
    ∃ i : o.Inner, o.IsGoodInner i := by
  have hu := ba.nums
  have inner := ba.isInner h
  choose 𝒞' X x1 x2 x3 x4 x5 x6 x7 using o.exists_fluctStep (h := h) hin inner
  obtain ⟨vR, vW, w1, w2, w3, w4, w6, w5⟩ := o.exists_weightPots (h := h) hQ hba hw (σs := fun y => (X y).σ) x6 x7
  have hWp : IsWalkSupport (S₀).seqDom n 𝒲.𝔫.mw 𝒲.F.RW (S₀).seqDom.collarDomain (ℓn).toDomainSeq.toSeqDom.pairSupport := DomainSeq.Support.isWalkSupport_pairSupport (D := (ℓn).toDomainSeq) hk.le hu.block_walk
  have hWs : IsWalkSupport (S₀).seqDom n 𝒲.𝔫.mw 𝒲.F.RW (S₀).seqDom.collarDomain (Site.cast eN '' ((fieldStep h.split.reference ω₀.1).W.sites : Set (Site C.size))) :=
    ⟨fun x v hv hx => DomainSeq.Support.pairSupport_subset (o.hst ω₀).near (hWp.near_domain x v hv hx), fun j h1 h2 x v hv hx => DomainSeq.Support.pairSupport_subset (o.hst ω₀).near (hWp.near_layer j h1 h2 x v hv hx)⟩
  have hO := fun y => hu.exists_objs hon ((o.geo ω₀).withBg (o.Dy y) (o.small y)) rfl rfl hk ba.hmw ba.hC (collarDomain_grid (S₀).seqDom n 𝒲.𝔫.mw hu.mw_lt.le _) hWs
  have hbd : ∀ X ∈ (ℓn).boundaryDomains (Fin.last n), IsConn X := fun X hX => Cubes.mem_domains.1 (Finset.mem_filter.1 hX).1
  exact ⟨{
    O := fun y => (hO y).some
    𝓛 := fun _ => univ
    w := fun y _ => bgW (S₀).P.hG (T := ba.walk) (o.Dy y).U
    fd := fun y _ => ba.A.dataOf (S₀).size_eq ((Label.StepChoice.ofCascade (ℓ := t.label) Ω R Λ).outerBonds Λ) ((fieldStep h.split.reference y.1).outerField Λ (stepTermAout y.1))
    l := fun _ => 0
    t_pos := hu.parts.E_pos
    inner := inner
    𝒞' := 𝒞'
    X := X
    vR := vR
    vW := vW },
    { g_eq := x1
      β_eq := x2
      T_eq := x3
      cut := x4
      coordinate := x5
      link := x6
      sys := fun y => o.isInnerSystem (h := h) hQ hba hin y (x7 y _ ba.innerSet_subset)
      l_mem := fun _ => mem_univ _
      pt_l := fun y => pt_bgW (T := ba.walk) (S₀).P.hG (o.Dy y).U_G
      fd_l := fun _ => rfl
      bg := x7
      weightR := w1
      weightW := w2
      partR := fun X hX => w3 X (hbd X hX)
      partW := fun X hX => w4 X (hbd X hX)
      forms := w6
      zero := fun y Y _ hY => w5 y Y hY }⟩

end RegionObjs

end Notation

end CoreLean.WilsonLoop

end
