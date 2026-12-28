module

public import CoreLean.WilsonLoop.Core.RegionFields
public import CoreLean.WilsonLoop.Core.StepBackgroundPair
public import CoreLean.WilsonLoop.Core.DensityStepBackgrounds
public import CoreLean.WilsonLoop.Core.DensityStepTerms

@[expose] public section

/-!
# The bound of the numbers `P(X)` of a region

Core, `prop:boundary-potentials`, for the fields of the new term in a region: the numbers `P(X)` are parts of a boundary term over the arguments of the new label, with the constant
`e^{2κ}E₀^{new} + 6β` and the rate `(9/8)κ`.

* `RegionObjs.stepBg_of`, `RegionObjs.stepBg`: the backgrounds of the good fields are arguments of the new terms with the bounds of the step.
* `RegionObjs.stepParts`: the potentials of the step at these arguments.
* `RegionObjs.part`: **the bound.**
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

namespace RegionObjs

variable {h : IsRegionStep 𝒲 D f T t' Ω R Λ} {hn₀ : n ≤ Φ.D₀.toSeqDom.k} {ht : Φ.IsStepTerm hn₀ Rf D t} {Q : Set (t.stepTermField Φ.c f T Ω R Λ)} {ω₀ : goodFields f h.split.reference Ω R Λ t' Q}
  [ConnectedSpace G.carrier] [Fact ((refStep T Ω R Λ).seqDom.IsWide (refStep T Ω R Λ).seqDom.collarDomain)] {b : ℝ} {ba : RegionBase (T := T) ht Ω R Λ b} (o : RegionObjs ba h.split.reference t' Q ω₀)

local notation "𝗍" => Φ.s.ϑ n / Φ.s.g n

/-- **The backgrounds of the good fields are arguments of the new terms** with the bounds of the step, and the conditions of the old terms hold near them; for all
positive numbers `θ'` and `ε` of the room. -/
theorem stepBg_of (hQ : ∀ y ∈ Q, ∀ᵐ Ain, (y, Ain) ∉ badInner f h.split.reference Ω R Λ) (hba : ba.IsGood) (X : Finset (C.pi (n + 1) hk).Idx) {θ' ε : ℝ} (hθ' : 0 < θ')
    (hε : 0 < ε) :
    StepBg Φ.c.hG (S₀).seqDom ((S₀).fieldZone kR X) ((S₀).formZone kR X) Φ.Q₀.βd ba.u.t₀ (2 * ba.u.ν₁ + ε) (ba.u.γ₀ + ε) θ' ((S₀).outerRecs Λ ba.hmw ba.hC)
      (fun l => 2 * Φ.c.boundaryFieldRadius (l + 1)) (Φ.s.g n) (Φ.K₁ * 𝗍) (Φ.K₂ * 𝗍) (Fin.last n) ((S₀).nearRecs Λ ba.hmw ba.hC)
      (boundedArgs Φ.c.hG (S₀).seqDom ((S₀).fieldZone kR X) ((S₀).formZone kR X) Φ.Q₀.βd ba.u.t₀ (2 * ba.u.ν₁ + ε) (ba.u.γ₀ + ε) θ' ((S₀).outerRecs Λ ba.hmw ba.hC)
        (fun l => 2 * Φ.c.boundaryFieldRadius (l + 1)) (Φ.s.g n) (Φ.K₁ * 𝗍) (Φ.K₂ * 𝗍) (Fin.last n) ((S₀).nearRecs Λ ba.hmw ba.hC) (ba.oldDom (ba.𝒜r X) X))
      (Fl (Q := Q) (hT := h.split.reference)) (fun y => t.pending (t.stepTermBase Φ.c f T Ω R Λ y.1)) (fun y => (o.Dy y).U) hb := by
  have hu := ba.nums
  have hrb : BoundaryRadii.IsValid ⟨Φ.c.rotationRadius, 1, Φ.c.boundaryFieldRadius⟩ (n + 1) :=
    ⟨fun i h1 hi => 𝒲.pn.rotation_mem i h1 (hi.trans hk), Or.inr rfl, fun i h1 hi => 𝒲.pn.field_mem i h1 (hi.trans hk)⟩
  have hb1 := fun y => h.boundaryFields_lt hQ y ht
  have hδ : 2 * Φ.c.boundaryFieldRadius (n + 1) ≤ 1 / 32 := hu.parts.δ_lt.le
  have k := HistoryTests.BoundaryChangeStep.stepBg_ofBackgrounds (S := fieldStep h.split.reference ω₀.1) (D₀ := Φ.D₀) (X := X) (k := kR) (hG := Φ.c.hG) (Q := Φ.Q₀) (ρ := Φ.ρ) (𝓡 := Φ.roots) (τ := Φ.τr)
    (𝔉 := Φ.fluct (t.formation.step hk (.ofCascade Ω R Λ) T.hLR)) (Λ := Λ) (hmw := ba.hmw) (hC := ba.hC) (θ' := θ') (t₀ := ba.u.t₀) (ν₁ := ba.u.ν₁) (γ₀ := ba.u.γ₀) (ε := ε) (g := Φ.s.g n)
    (φ₁ := Φ.K₁ * 𝗍) (φ₂ := Φ.K₂ * 𝗍) (Nb := (S₀).nearRecs Λ ba.hmw ba.hC) (𝒟₀ := fun X => ba.oldDom (ba.𝒜r X) X) ba.hj (by have := 𝒲.L49; have := 𝒲.L_eq; omega) 𝒲.classes.complex 𝒲.classes.valid 𝒲.three_mul_L_le
    (fun fl hl => Label.Formation.mem_fluctClass_congr (t.formation.step hk (.ofCascade Ω R Λ) T.hLR) (fun i hi => (congrArg (Form1.cast Φ.D₀.size_eq_N0.symm) (cutForms_of_le hi)).symm) hl)
    hθ' hε hu.τr_le hu.ρ₁_le hu.ρ₀_le hu.t₀_le hrb hδ hba.outer (@hba.good)
    (Ωs := goodFields f h.split.reference Ω R Λ t' Q) (F := fun y => t.stepFluct Φ.c f T Ω R Λ y.1) (p := fun y => t.pending (t.stepTermBase Φ.c f T Ω R Λ y.1))
    (U := fun y => (fieldStep h.split.reference y.1).supportBackground.toConfig)
    (hb := fun y i => (t.formation.step hk (.ofCascade Ω R Λ) T.hLR).boundaryFields Φ.c.boundaryParams (fieldStep h.split.reference y.1).background (i + 1))
    (fun y => h.fluct_mem_lie hQ y ht) (fun y => h.fluct_mem hQ y ht) (fun y μ x => ((fieldStep h.split.reference y.1).supportBackground μ x).2) (fun y i μ x => (hb1 y _ μ x).1)
    (fun y i μ x _ => ⟨G.lie_subset_lieC (hb1 y _ μ x).1, ((hb1 y (i + 1) μ x).2 (Nat.succ_pos _) (Nat.succ_le_of_lt (i.2.trans_le hk))).trans_le (div_le_div_of_nonneg_right
      (le_mul_of_one_le_right (𝒲.pn.field_mem (i + 1) (Nat.succ_pos _) ((Nat.succ_le_of_lt i.2).trans hk)).1.le (le_add_of_nonneg_right (by positivity))) zero_le_two)⟩)
    (fun y l μ x hx => Label.Formation.boundaryFields_eq_zero_of_notMem _ _ hx)
    (fun y => strict_of_isLayerCritical 𝒲 (h.isLayerCritical_supportBackground hQ y ht))
    (fun y => ⟨(isRegularIn_of_isLayerCritical 𝒲 (h.isLayerCritical_supportBackground hQ y ht)).plaq, (isRegularIn_of_isLayerCritical 𝒲 (h.isLayerCritical_supportBackground hQ y ht)).current⟩)
  rw [show (fun y => (o.Dy y).U) = fun y => Config.cast eN (fieldStep h.split.reference y.1).supportBackground.toConfig from funext o.Dy_U]
  exact k

/-- **The backgrounds of the good fields are arguments of the new terms** with the numbers of the region. -/
theorem stepBg (hQ : ∀ y ∈ Q, ∀ᵐ Ain, (y, Ain) ∉ badInner f h.split.reference Ω R Λ) (hba : ba.IsGood) (X : Finset (C.pi (n + 1) hk).Idx) :
    StepBg Φ.c.hG (S₀).seqDom ((S₀).fieldZone kR X) ((S₀).formZone kR X) Φ.Q₀.βd ba.u.t₀ (2 * ba.u.ν₁ + ba.u.ε) (ba.u.γ₀ + ba.u.ε) ba.u.θ ((S₀).outerRecs Λ ba.hmw ba.hC)
      (fun l => 2 * Φ.c.boundaryFieldRadius (l + 1)) (Φ.s.g n) (Φ.K₁ * 𝗍) (Φ.K₂ * 𝗍) (Fin.last n) ((S₀).nearRecs Λ ba.hmw ba.hC)
      (boundedArgs Φ.c.hG (S₀).seqDom ((S₀).fieldZone kR X) ((S₀).formZone kR X) Φ.Q₀.βd ba.u.t₀ (2 * ba.u.ν₁ + ba.u.ε) (ba.u.γ₀ + ba.u.ε) ba.u.θ ((S₀).outerRecs Λ ba.hmw ba.hC)
        (fun l => 2 * Φ.c.boundaryFieldRadius (l + 1)) (Φ.s.g n) (Φ.K₁ * 𝗍) (Φ.K₂ * 𝗍) (Fin.last n) ((S₀).nearRecs Λ ba.hmw ba.hC) (ba.oldDom (ba.𝒜r X) X))
      (Fl (Q := Q) (hT := h.split.reference)) (fun y => t.pending (t.stepTermBase Φ.c f T Ω R Λ y.1)) (fun y => (o.Dy y).U) hb :=
  o.stepBg_of (h := h) hQ hba X ba.nums.parts.θ_pos ba.nums.ε_pos

/-- **The potentials of the step at the arguments of the new terms** (`stepParts`), with the bound `τ` of the old terms; and the same with a free outer field of at most the size `y₀`
(`RepArgs.freeOuterFd`). -/
theorem stepParts (hba : ba.IsGood) (hcb : ∀ j < n, |(D.coupling j ^ 2)⁻¹ - (D.coupling (j + 1) ^ 2)⁻¹| ≤ b) (X : Finset (C.pi (n + 1) hk).Idx) :
    StepParts (𝒲.𝔫.withThreshold ((8 / 3 + 2 * Φ.K₂) * Φ.s.ϑ n)) o.𝒞 o.O ba.Λ₀ (fun Y => coarseSet (S₀).seqDom ba.hj Y ⊆ (X : Finset (stepGrid (S₀).seqDom ba.hj).Idx))
      (fun Fl Y x => x.cutOuterFd Φ.c.hG ba.hmw ba.hC o.𝒞.g (Φ.c.historyTests.ϑ n).toReal {b | b ∈ (fieldStep h.split.reference ω₀.1).castBonds (fieldStep h.split.reference ω₀.1).boundaryBonds}
        ((fieldStep h.split.reference ω₀.1).castBonds (C.fluctTestBonds hk (Label.StepChoice.ofCascade (ℓ := t.label) Ω R Λ).region))
        (WalkFamilies.bondsOf (S := (S₀).seqDom) (S₀).size_eq ((Label.StepChoice.ofCascade (ℓ := t.label) Ω R Λ).outerBonds Λ))
        (WalkFamilies.S₀ (S₀).seqDom n (bStarO (S₀).seqDom n) Y) (Fin.last n) Fl)
      (t.action.rIdx t.label (ℓn).toDomainSeq (Nat.le_of_succ_le ba.hj)) (fun i => (t.action.rFam (ℓn).toDomainSeq (Nat.le_of_succ_le ba.hj) i).onPairs i.2) ht.isTerm.rIdx_reads
      (fun x => nearWeight ((ℓn).toDomainSeq.Ω 1) (couplingWeight D.coupling t.action.cutoff n) (x.cast (ℓn).toDomainSeq.size_eq_N0.symm))
      (TermAction.bdSet t.label (ℓn).toDomainSeq (Nat.le_of_succ_le ba.hj))
      ((fieldStep h.split.reference ω₀.1).oldBoundaryTerm (hj := ba.hj) Φ.c.hG ht.isTerm ba.fifteen_le ba.eleven_le ba.hΩ ba.lam ba.Ωb) ((S₀).innerSet Λ)
      ((S₀).termSites kR X) ((S₀).termSites kR X ∩ (S₀).labelSites) ((S₀).readRecs Sbn kR X) (((ℓn).bdRelics (Fin.last n) X).biUnion C.relicAnchors |>.image (Site.cast eN))
      (boundedArgs Φ.c.hG (S₀).seqDom ((S₀).fieldZone kR X) ((S₀).formZone kR X) Φ.Q₀.βd ba.u.t₀ (2 * ba.u.ν₁ + ba.u.ε) (ba.u.γ₀ + ba.u.ε) ba.u.θ ((S₀).outerRecs Λ ba.hmw ba.hC)
        (fun l => 2 * Φ.c.boundaryFieldRadius (l + 1)) o.𝒞.g (Φ.K₁ * 𝗍) (Φ.K₂ * 𝗍) (Fin.last n) ((S₀).nearRecs Λ ba.hmw ba.hC) (ba.oldDom (ba.𝒜r X) X))
      ba.u.t₀ (2 * ba.u.ν₁ + ba.u.ε) (ba.u.γ₀ + ba.u.ε) (5 / 3 * 𝗍) ba.u.y₀ ba.u.τ ∧
    StepParts (𝒲.𝔫.withThreshold ((8 / 3 + 2 * Φ.K₂) * Φ.s.ϑ n)) o.𝒞 o.O ba.Λ₀ (fun Y => coarseSet (S₀).seqDom ba.hj Y ⊆ (X : Finset (stepGrid (S₀).seqDom ba.hj).Idx))
      (fun _ Y x => x.freeOuterFd ba.hmw ba.hC (WalkFamilies.bondsOf (S := (S₀).seqDom) (S₀).size_eq ((Label.StepChoice.ofCascade (ℓ := t.label) Ω R Λ).outerBonds Λ))
        (WalkFamilies.S₀ (S₀).seqDom n (bStarO (S₀).seqDom n) Y) (Fin.last n))
      (t.action.rIdx t.label (ℓn).toDomainSeq (Nat.le_of_succ_le ba.hj)) (fun i => (t.action.rFam (ℓn).toDomainSeq (Nat.le_of_succ_le ba.hj) i).onPairs i.2) ht.isTerm.rIdx_reads
      (fun x => nearWeight ((ℓn).toDomainSeq.Ω 1) (couplingWeight D.coupling t.action.cutoff n) (x.cast (ℓn).toDomainSeq.size_eq_N0.symm))
      (TermAction.bdSet t.label (ℓn).toDomainSeq (Nat.le_of_succ_le ba.hj))
      ((fieldStep h.split.reference ω₀.1).oldBoundaryTerm (hj := ba.hj) Φ.c.hG ht.isTerm ba.fifteen_le ba.eleven_le ba.hΩ ba.lam ba.Ωb) ((S₀).innerSet Λ)
      ((S₀).termSites kR X) ((S₀).termSites kR X ∩ (S₀).labelSites) (fun _ => Set.univ) (((ℓn).bdRelics (Fin.last n) X).biUnion C.relicAnchors |>.image (Site.cast eN))
      (fun Fl p => freeArgs Φ.c.hG (S₀).seqDom ba.hmw ba.hC ((S₀).fieldZone kR X) ((S₀).formZone kR X) Φ.Q₀.βd ba.u.t₀ (2 * ba.u.ν₁ + ba.u.ε) (ba.u.γ₀ + ba.u.ε) ba.u.y₀
        (WalkFamilies.bondsOf (S := (S₀).seqDom) (S₀).size_eq ((Label.StepChoice.ofCascade (ℓ := t.label) Ω R Λ).outerBonds Λ)) (Fin.last n) (ba.oldDom (ba.𝒜r X) X Fl p))
      ba.u.t₀ (2 * ba.u.ν₁ + ba.u.ε) (ba.u.γ₀ + ba.u.ε) (5 / 3 * 𝗍) ba.u.y₀ ba.u.τ := by
  have hu := ba.nums
  have hP := hu.parts
  have hsz := hu.sizes (S₀).seqDom rfl rfl ba.hj (le_refl 27) 𝒲.wide (hu.size_ge (S₀).seqDom rfl rfl rfl rfl) ba.hmw ba.hC
  have hbd : o.Qp.βd = 𝒲.F.β := o.Qp_βd.trans hu.F_β.symm
  have hMS : MoveSeq (hS 𝒲.R₀) (oldSeq (S₀).seqDom n) := by
    have hL : 49 ≤ C.L := 𝒲.L_eq ▸ 𝒲.L49
    have h1 : 1 ≤ C.L ^ C.eM := Nat.one_le_pow _ _ C.L_pos
    refine ⟨congrArg (fun m => (m - 1) / 2) 𝒲.L_eq, (by omega : 11 ≤ C.L), ?_, le_trans (mul_le_mul_of_nonneg_right (by norm_num) (Nat.cast_nonneg _)) 𝒲.three_mul_L_le⟩
    show 2 ≤ C.mT
    by_contra hm
    have h2 : C.mT ≤ 1 := by omega
    have h4 : C.L ^ C.mT ≤ C.L := (Nat.pow_le_pow_right C.L_pos h2).trans_eq (pow_one _)
    have h5 : C.L ≤ C.L ^ C.eM := Nat.le_self_pow (Nat.ne_zero_of_lt hu.mw_lt) _
    have h6 := 𝒲.wide
    omega
  have hRo : ∀ (l : Fin (n + 1)) (μ : Fin 4) (x : Site C.size), (μ, x) ∈ t.formation.boundaryBonds (l + 1) →
      (∃ A ∈ (ℓn).boundaryFieldReach (n + 1) hk 0 kR X, x ∈ A ∧ x + C.L ^ (l : ℕ) • unit _ μ ∈ A) → (μ, x.cast eN) ∈ (S₀).readRecs Sbn kR X l := fun l μ x hb hA =>
    BoundaryChangeStep.mem_readRecs_of_old (S := S₀) l μ x hb hA
  have hAn : ∀ q ∈ (ℓn).nearRelics (n + 1) ((C.pi (n + 1) hk).unionSites X), ∀ y ∈ C.relicAnchors q, y ∈ (ℓn).boundarySupport (n + 1) hk 0 kR X → y ∈ t.label.support →
      y.cast eN ∈ (((ℓn).bdRelics (Fin.last n) X).biUnion C.relicAnchors).image (Site.cast eN) := fun q hq y hy _ _ =>
    Finset.mem_image_of_mem _ (Finset.mem_biUnion.2 ⟨q, hq, hy⟩)
  have k := hu.stepParts hu.admissible 𝒲.L_eq rfl (o.hst ω₀) 𝒲.L_eq o.Qp o.hQp o.OD o.hNt (𝔫 := 𝒲.𝔫.withThreshold ((8 / 3 + 2 * Φ.K₂) * Φ.s.ϑ n)) (𝒞 := o.𝒞) (O := o.O) (Λ := Λ) (Λ₀ := ba.Λ₀) (Sb := (S₀).innerSet Λ)
    (Tc := (fieldStep h.split.reference ω₀.1).castBonds (C.fluctTestBonds hk (Label.StepChoice.ofCascade (ℓ := t.label) Ω R Λ).region))
    (Bw := WalkFamilies.bondsOf (S := (S₀).seqDom) (S₀).size_eq ((Label.StepChoice.ofCascade (ℓ := t.label) Ω R Λ).outerBonds Λ))
    (Bo := (S₀).outerRecs Λ ba.hmw ba.hC) (Rb := (S₀).readRecs Sbn kR X) (An := ((ℓn).bdRelics (Fin.last n) X).biUnion C.relicAnchors |>.image (Site.cast eN))
    (Nb := (S₀).nearRecs Λ ba.hmw ba.hC) (δ := fun l => 2 * Φ.c.boundaryFieldRadius (l + 1)) (t₀ := ba.u.t₀) (n' := 2 * ba.u.ν₁ + ba.u.ε) (γ₀ := ba.u.γ₀ + ba.u.ε) (θ := ba.u.θ) (φ₁ := Φ.K₁ * 𝗍) (φ₂ := Φ.K₂ * 𝗍)
    (ϑ := (Φ.c.historyTests.ϑ n).toReal) (E := 𝗍) (X := X) (𝒜r := ba.𝒜r X) (o.reads X) ht.isTerm ht.countable (hL := ba.fifteen_le) (hRn := ba.eleven_le) (hΩ := ba.hΩ) (lam := ba.lam) (Ωb := ba.Ωb) hba.shape
    hRo hAn h.Λ_sub_choice h.newΛ_eq (Sbb := Sbn)
    (Label.Formation.boundaryBonds_step_self t.formation hk (.ofCascade Ω R Λ) T.hLR) subset_rfl ba.innerSet_subset (fun b hb => ⟨rfl, b, hb, rfl⟩) hu.M_ge (fun i hi => 𝒲.R24 i (hi.trans hk)) hu.block_walk hu.exp_parts 𝒲.wide hsz hMS hu.mw_ge
    (hu.omega_le _ rfl rfl le_rfl) le_rfl hu.κ_ge hu.κp_ge hbd.symm.le (hbd.trans hu.F_β ▸ hu.βd_lt) rfl hu.ϱ_le hu.depth_le hu.coll₀ hu.coll₁ hu.coll₂ hcb (hu.zeta _ rfl rfl ba.hj) (αm := ba.u.t₀) hu.moveConst Φ.c.hr hu.c₀_le hu.c₀_log
    o.𝒞_g rfl hP.δ_pos.le hP.δ_lt.le (mul_nonneg hu.K₂_pos.le hP.E_pos.le) hP.θ_pos.le (hu.y₀_eq ▸ hP.y_le) le_rfl hP.t₀_pos.le hP.n'_pos.le hP.γ₀_pos.le hP.sum_le hu.ts_ge hu.Kb_nonneg hu.Kb_le
  have hy : (1 + ba.u.θ) * (Φ.K₂ * 𝗍 + 5 * (o.𝒞.g⁻¹ * (2 * Φ.c.boundaryFieldRadius (((Fin.last n : Fin (n + 1)) : ℕ) + 1)))) = ba.u.y₀ := by
    rw [o.𝒞_g]
    exact hu.y₀_eq.symm
  rw [o.Qp_βd, hy] at k
  exact k

/-- The configurations of two equal geometries. -/
theorem _root_.CoreLean.WilsonLoop.stepGeometry_U_heq {k n mM : ℕ} {R₀ : SeqDom} {hG : G.LieInput} {P₀ : DerivedConstants hG R₀.L} {ν : SettingNumbers} {κ mm aV0 aV1 B₃ εBF cloc : ℝ}
    {𝒢 𝒢' : StepGeometry hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM} (e : 𝒢 = 𝒢') : HEq 𝒢.D.U 𝒢'.D.U := by
  subst e
  rfl

variable (i : o.Inner)

/-- **The numbers `P(X)` are parts of a boundary term**, with the bound of `prop:boundary-potentials`. -/
theorem part (hQ : ∀ y ∈ Q, ∀ᵐ Ain, (y, Ain) ∉ badInner f h.split.reference Ω R Λ) (hba : ba.IsGood) (hcb : ∀ j < n, |(D.coupling j ^ 2)⁻¹ - (D.coupling (j + 1) ^ 2)⁻¹| ≤ b) (hP : ∀ y, o.IsInnerPot i y)
    (hi : o.IsGoodInner i) {X : Finset (C.pi (n + 1) hk).Idx} (hX : X ∈ (ℓn).boundaryDomains (Fin.last n)) :
    o.IsPart X (fun y => o.polymer i hP y X)
      ((Real.exp (2 * Φ.c.κ) * stepE₀ 𝒲.𝔫.F (Module.finrank ℝ (JacReal.VR Φ.c.hG)) C.L C.eM Φ.c.κ + 6 * ba.u.β) * Real.exp (-(9 / 8 * Φ.c.κ * (C.pi (n + 1) hk).linSize X))) := by
  have hu := ba.nums
  have hR₀ : 28 ≤ 𝒲.R₀.L := (by norm_num : 28 ≤ 49).trans 𝒲.L49
  have hg : o.𝒞.g = Φ.s.g n := o.𝒞_g
  have hϑ : (Φ.c.historyTests.ϑ n).toReal = Φ.s.ϑ n := by rw [hu.ϑ_eq, ENNReal.toReal_ofReal ((div_pos_iff_of_pos_right (𝒲.split n hk).hyp.g_pos).1 hu.parts.E_pos).le]
  have hbr : 0 < Φ.c.boundaryFieldRadius (n + 1) := (𝒲.pn.field_mem (n + 1) (Nat.succ_pos n) hk).1
  have hbr2 : Φ.c.boundaryFieldRadius (n + 1) / 2 ≤ 2 * Φ.c.boundaryFieldRadius (n + 1) := by linarith only [hbr]
  have kb := o.stepBg (h := h) hQ hba X
  have kP := (o.stepParts (h := h) hba hcb X).1
  have hL : 49 ≤ C.L := 𝒲.L_eq ▸ 𝒲.L49
  have hM2 : 2 * C.L ≤ C.L ^ C.eM := by
    have h1 : 1 ≤ C.L ^ 𝒲.ν.mc := Nat.one_le_pow _ _ C.L_pos
    have h2 := Nat.mul_le_mul_left (2 * (27 + C.L)) h1
    have h3 := 𝒲.block_le
    omega
  have h3L : 3 * C.L ≤ C.L ^ 𝒲.𝔫.mw := by
    have h1 : C.L * C.L ≤ C.L ^ 𝒲.𝔫.mw := by rw [← pow_two]; exact Nat.pow_le_pow_right C.L_pos (le_trans (by norm_num) hu.mw_ge)
    exact (Nat.mul_le_mul_right C.L (le_trans (by norm_num) hL)).trans h1
  have hlev : ∀ l, 4 * hS (S₀).seqDom + 4 ≤ nn (hS (S₀).seqDom) (S₀).seqDom.mT (S₀).seqDom.k l := fun l => by
    have h1 : 2 * hS (S₀).seqDom + 1 = C.L := (SequenceAverages.L_eq (S₀).seqDom).symm
    have h2 : C.L ^ C.mT ≤ C.L ^ ((S₀).seqDom.mT + ((S₀).seqDom.k - l)) := Nat.pow_le_pow_right C.L_pos (Nat.le_add_right _ _)
    have h3 := 𝒲.wide
    unfold nn
    rw [h1]
    omega
  have k := HasPart.densityPolymer_step (hk := hk) (S := fun y : goodFields f h.split.reference Ω R Λ t' Q => fieldStep h.split.reference y.1) (ω₀ := ω₀)
    (hLR := 𝒲.L_eq) (P₀ := 𝒲.P₀) (ν := 𝒲.ν) (κ := Φ.c.κ) (𝔫 := 𝒲.𝔫) (F := 𝒲.F) (X := X) (h := ht.isTerm) (Λ := Λ) (hj := ba.hj) (hmw' := ba.hmw) (hC := ba.hC) (A := ba.A) (A' := fun y => stepTermAout y.1)
    (pa := fun y => t.pending (t.stepTermBase Φ.c f T Ω R Λ y.1)) (K₁ := Φ.K₁) (K₂ := Φ.K₂) (Fl := Fl) (hb := hb)
    (Fo := fun y => cutForms (n + 1) (t.stepFluct Φ.c f T Ω R Λ y.1)) (Ho := fun y => (t.formation.step hk (.ofCascade Ω R Λ) T.hLR).boundaryFields Φ.c.boundaryParams (fieldStep h.split.reference y.1).background)
    (vR := i.vR) (vW := i.vW) (Pr := RepCoords (S₀).P.hG (SequenceAverages.N0 ba.walk) (n + 1))
    (𝓛 := i.𝓛) (w₂ := i.w) (f₂ := i.fd) (l := i.l) (hinΛ := i.inner) (𝒞' := i.𝒞') (𝒬 := univ) (τs := fun y => (hi.coordinate y).choose)
    (hFl := rfl) (hHb := rfl) (hstF := o.hst) (Q := o.Qp) (hQ := o.hQp) (OD := o.OD) (hNt := o.hNt) (ρr := Φ.ref) (α₀ := Φ.c.ᾱ₀) (α₁ := Φ.c.ᾱ₁) (E₀ := 𝒲.E₁) (εf := (8 / 3 + 2 * Φ.K₂) * Φ.s.ϑ n) (εf' := 5 / 3 * Φ.s.ϑ n) (Λ₀ := ba.Λ₀) (Λ' := ba.Λ')
    (Br := Φ.Q₀.Br) (hBr := 𝒲.Br_eq) (βd := Φ.Q₀.βd) (αm := ba.u.t₀) (βF := 𝒲.F.β) (ts := ba.u.ts) (Ef := nearFactor (S₀).seqDom n 𝒲.F (4 * Label.reach C n)) (t₀ := ba.u.t₀) (n' := 2 * ba.u.ν₁ + ba.u.ε) (γ₀ := ba.u.γ₀ + ba.u.ε) (θ := ba.u.θ) (E := 𝗍) (y := ba.u.y₀) (τ := ba.u.τ) (rr := ba.u.rr) (R := ba.u.Rr) (c₀ := ba.u.c₀)
    (cA := ba.u.cA) (CA := ba.u.CA) (Cr := ba.u.Cr) (cR := ba.u.cR) (Crr := ba.u.Crr) (Kj := ba.u.Kj) (c₂ := ba.u.c₂) (β := ba.u.β) (η := ba.u.η) (ε' := ba.u.ε') (T₂' := 2 * Φ.K₂ * 𝗍 + 1) (η' := ba.u.η) (Kb := ba.u.Kb) (Dd := ba.u.Dd) (tt := ba.u.tt) (m := ba.u.m) (𝒜r := ba.𝒜r X)
    (Bv := ba.u.Bv) (κp := ba.u.κp) (c₁₂ := ba.u.c₁₂) (C₁₉ := ba.u.C₁₉) (a₃ := ba.u.a₃) (a₅ := ba.u.a₅) (αb := ba.u.αb) (C₁₇ := ba.u.C₁₇) (γ' := 𝒲.𝔫.γ) (Bv' := ba.u.Bv) (κp' := ba.u.κp) (c₁₂' := ba.u.c₁₂) (C₁₉' := ba.u.C₁₉) (αb' := ba.u.αb) (C₁₇' := ba.u.C₁₇)
    (D := o.Dy) (Sb := (t.formation.step hk (.ofCascade Ω R Λ) T.hLR).boundaryBonds) (free := (ℓn).bdRelics (Fin.last n) X = ∅)
    (An := ((ℓn).bdRelics (Fin.last n) X).biUnion C.relicAnchors |>.image (Site.cast eN)) (ϑ := Φ.s.ϑ n) (δ := fun l => 2 * Φ.c.boundaryFieldRadius (l + 1))
    (hR₀ := hR₀) (𝒱 := 𝒲.potO hk) (𝒞 := o.𝒞) (lam := ba.lam) (Ωb := ba.Ωb) (O := o.O) (O' := i.O) (Xf := i.X)
    (hL := ba.fifteen_le) (hRn := ba.eleven_le) (hΩ := ba.hΩ) (hD := o.small) (hP := kP) (hle := 𝒲.classes.complex) (hE₁ := hu.E₁_ge) (hC₁₀ := hu.C₁₀_pos) (hΛ₀ := ba.gset_Λ₀) (hΛ := ba.Λ'_subset) (hSb := ba.innerSet_subset) (htI := i.t_pos) (hε₂ := hu.τ_nonneg) (hfree := fun h0 => h0) (hgS := (fun y => (h.g_eq : (fieldStep h.split.reference y.1).g = Φ.s.g n).trans hg.symm)) (h3L := h3L) (hR8 := (by norm_num : 8 ≤ 27)) (hlev := hlev) (hargs := o.args) (hiS := (HistoryTests.BoundaryChangeStep.innerSet_eq (S := S₀) ba.mem_Λ')) (Pn := (by rw [hg]; exact hu.parts)) (hΛc := h.Λ_sub_choice) (hΛ1 := h.Λ_sub_shrink) (hnew := h.newΛ_eq) (hrt := (hu.diam_le _ rfl rfl)) (htt1 := hu.tt_ge) (htt := hu.tt_le) (hm := (Nat.le_mul_of_pos_left _ (by norm_num)).trans hu.m_le) (hg' := (Nat.add_le_add C.eM_le_mT hk.le)) (hMw := hu.block_act) (hL49 := 𝒲.L_eq ▸ 𝒲.L49) (hM2 := hM2) (hSbn := Label.Formation.boundaryBonds_step_self t.formation hk (.ofCascade Ω R Λ) T.hLR) (hDd := hu.Dd_le) (hκ := hu.κ_kappaL) (hDd' := hu.Dd_ge) (hrr := hu.rr_ge) (hb' := (by rw [hg]; exact kb)) (hGc := G.isClosed_mats) (hRX := hu.RX_ge) (hκM := hu.κM) (h₂ := hi.sys) (hP₂ := hP) (hl := hi.l_mem) (hq := hi.pt_l) (hf := (fun y => (hi.fd_l y).trans (ba.A.dataOf_extendFluct (S₀).size_eq _ _).symm)) (hA := rfl) (hU := (funext fun y => eq_of_heq (stepGeometry_U_heq (o.geo_eq y)))) (hX := Cubes.mem_domains.1 (Finset.mem_filter.1 hX).1) (hcG' := hu.cGam'_pos) (hcG := hu.cGam'_le) (hcE := hu.cGam_le) (hcu := hu.cE_le) (hc48 := hu.ccube_le) (hcJ := hu.cGam_jac) (hγF := hu.γ_pos) (hβF := hu.β_pos) (hβd := hu.β_le) (hβ1 := hu.βd_lt) (hMT := 𝒲.wide) (hm₁ := hu.exp_adm) (hFo := (fun y => (cutForms_of_le le_rfl).trans (stepFluct_self y.1))) (hHo := (fun y => Label.Formation.boundaryFields_step_self t.formation hk (.ofCascade Ω R Λ) T.hLR (fieldStep h.split.reference y.1).background)) (hmem := (fun y => h.covariant_mem hQ y ht)) (hg0 := (by rw [hg]; exact (𝒲.split n hk).hyp.g_pos)) (hA64 := (fun y v => by rw [hg]; exact (h.outer_le y v).1)) (hAK := (fun y v => (h.outer_le y v).2)) (hbf := (fun y b => ((h.boundaryField_lt hQ y ht b).le.trans hbr2))) (hy := (by rw [hg]; exact hu.y₀_eq)) (hK₂ := hu.K₂_pos) (hϑ := hϑ.symm) (hrM := 𝒲.rM_eq) (hlev8 := (hu.levels _ rfl rfl rfl)) (hVref := (fun y => (hi.coordinate y).choose_spec.1)) (hcs := (fun y => (hi.coordinate y).choose_spec.2.1)) (hlink := (fun y => (hi.coordinate y).choose_spec.2.2)) (h₅ := (by rw [hg]; exact hi.partR X hX)) (h₆ := (by rw [hg]; exact hi.partW X hX)) (hKj := hu.Kj_ge) (hγr := ba.γr_nonneg)
  rw [hg] at k
  exact k

end RegionObjs

end Notation

end CoreLean.WilsonLoop

end
