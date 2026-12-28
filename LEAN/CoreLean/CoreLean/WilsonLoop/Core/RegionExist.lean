module

public import CoreLean.WilsonLoop.Core.RegionClassRead
public import CoreLean.WilsonLoop.Core.RegionFields

@[expose] public section

/-!
# The base of a region exists

Core, the proof of `lem:step-term` (`BALABAN_CORE.tex`): the walks and the regions of a step in a region, and the domain of the old terms in the arguments of `P(X)`.

* `HistoryTests.BoundaryChangeStep.stepOuter_of_outerBound`: the fields of the class `𝔉` have the bounds of the outer variable at the bonds which the arguments read.
* `regionArgs`: the arguments at which the families are read.
* `RegionBase.ofNums`: the base of a region; `RegionBase.exists_isGood`: it satisfies the conditions on the domain of the old terms.
-/

open Set Filter MeasureTheory

open scoped Classical Matrix Matrix.Norms.L2Operator Topology ENNReal NNReal

noncomputable section

namespace CoreLean.WilsonLoop

open RetainedUnit Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge RetainedVariational MultiscaleAverages
  LatticePaths RelativeAverage WalkLocal PairConcrete WalkFamilies WalkBridge RetainedSmallField SequenceOperators BlockFormDirichlet BlockFormDirichlet.LayerBump
open Cubes CubeGrid Blocks
open DensityTerm.ComponentForm HistoryTests CoreTerm
open WalkFamilies.ActStep

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem}

namespace HistoryTests.BoundaryChangeStep

variable {H : HistoryTests C G} {n : ℕ} {hk : n < C.k} {eM₁ R₂ : ℕ} {ℓ : Label C n} {σ : ℓ.StepChoice hk} {S : H.BoundaryChangeStep eM₁ R₂ σ}
  {Λ : Finset (C.r (n + 1) hk).Idx} {mw : ℕ} {hmw : mw ≤ (oldSeq S.seqDom n).mM} {hC : RetainedBaseCells (oldSeq S.seqDom n) mw}

/-- The site of the fine lattice at which the arguments carry the fluctuation field of a bond of the lattice of the scale `n`. -/
theorem fineRec_cast (y : Site (nn (hS S.seqDom) S.seqDom.mT S.seqDom.k n)) :
    (SFCov.ups (hS S.seqDom) S.seqDom.mT S.seqDom.k n y).cast (ℓ.step σ S.hLR).toDomainSeq.size_eq_N0.symm =
      (C.cells n hk.le).centre (y.cast ((ℓ.step σ S.hLR).toDomainSeq.cellNum_eq_nn hk.le).symm) := by
  obtain ⟨y, rfl⟩ := Site.cast_surjective ((ℓ.step σ S.hLR).toDomainSeq.cellNum_eq_nn hk.le) y
  refine Eq.trans ?_ (congrArg (C.cells n hk.le).centre (Site.cast_cast_symm ((ℓ.step σ S.hLR).toDomainSeq.cellNum_eq_nn hk.le).symm y)).symm
  exact Scales.emb_injective (((ℓ.step σ S.hLR).toDomainSeq.ef_eq_emb _).symm.trans ((ef_ups (S := S.seqDom) hk.le _).trans ((ℓ.step σ S.hLR).toDomainSeq.levelPoint_cast hk.le y)))

/-- **The fields of the class `𝔉` have the bounds of the outer variable of the step** at the bonds which the arguments read. -/
theorem stepOuter_of_outerBound (hΛ : σ.newΛ = Λ) {g φ₁ φ₂ : ℝ} {fl : ScaleForms N (SequenceAverages.N0 S.seqDom)}
    (h : σ.OuterBound G g φ₁ φ₂ (Form1.cast (ℓ.step σ S.hLR).toDomainSeq.size_eq_N0.symm (fl (n + 1)))) :
    StepOuter G g φ₁ φ₂ (Fin.last n) (S.outerRecs Λ hmw hC (Fin.last n)) (S.nearRecs Λ hmw hC) (cutForms (n + 1) fl) := by
  subst hΛ
  have key : ∀ b ∈ bondsOf (S := S.seqDom) S.size_eq (σ.outerBonds σ.newΛ),
      fl (n + 1) (fineRec hmw hC b).1 (fineRec hmw hC b).2 ∈ G.lie ∧ g * ‖fl (n + 1) (fineRec hmw hC b).1 (fineRec hmw hC b).2‖ < 1 / 64 ∧ ‖fl (n + 1) (fineRec hmw hC b).1 (fineRec hmw hC b).2‖ ≤ φ₂ ∧
        ((b.1, b.2.cast ((ℓ.step σ S.hLR).toDomainSeq.cellNum_eq_nn hk.le).symm) ∈ C.bondsAtBoundary hk σ.region σ.newΛ → ‖fl (n + 1) (fineRec hmw hC b).1 (fineRec hmw hC b).2‖ ≤ φ₁) := by
    rintro ⟨μ, y⟩ hb
    have e : C.unitBond n hk (μ, y.cast ((ℓ.step σ S.hLR).toDomainSeq.cellNum_eq_nn hk.le).symm) = (μ, y.cast S.size_eq) := by
      rw [Scales.unitBond_apply, Site.cast_cast]
    have h1 := h (μ, y.cast ((ℓ.step σ S.hLR).toDomainSeq.cellNum_eq_nn hk.le).symm) (e.symm ▸ hb)
    have e2 : Form1.cast (ℓ.step σ S.hLR).toDomainSeq.size_eq_N0.symm (fl (n + 1)) μ ((C.cells n hk.le).centre (y.cast ((ℓ.step σ S.hLR).toDomainSeq.cellNum_eq_nn hk.le).symm)) =
        fl (n + 1) μ (SFCov.ups (hS S.seqDom) S.seqDom.mT S.seqDom.k n y) := by
      rw [← fineRec_cast]
      exact Form1.cast_apply_cast _ (fl (n + 1)) μ _
    exact ⟨Set.mem_of_eq_of_mem e2.symm h1.1, (congrArg (fun M => g * ‖M‖) e2).symm.trans_lt h1.2.1, (congrArg norm e2).symm.trans_le h1.2.2.1, fun hbd => (congrArg norm e2).symm.trans_le (h1.2.2.2 hbd)⟩
  refine StepOuter.congr (F := fl) ⟨?_, ?_, ?_, ?_⟩ (cutForms_of_le le_rfl).symm
  · rintro _ ⟨-, b, hb, rfl⟩
    exact (key b hb).1
  · rintro _ ⟨-, b, hb, rfl⟩
    exact (key b hb).2.1
  · rintro _ ⟨-, b, hb, rfl⟩
    exact (key b hb).2.2.1
  · rintro _ ⟨b, hb, hbd, rfl⟩
    exact (key b hb).2.2.2 hbd

end HistoryTests.BoundaryChangeStep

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

variable {Φ : StepFrame C G} {𝒲 : StepWorld Φ} {n : ℕ} {hk : n < C.k} {Rf : ∀ j (hj : j ≤ C.k), RTermFamily N (C.pi j hj)} {D : DensityCouplings N C} {t : CoreTerm C G n} {f : t.ComponentForm}
  {T : Φ.c.historyTests.StepIdentitySetting 𝒲.O Φ.c.minimiser Φ.c.hr Φ.c.hG Φ.c.eMc t.label hk}
  {t' : ℝ≥0∞} {Ω : t.label.newRegions hk} {R : Finset (C.s (n + 1) hk).Idx} {Λ : Finset (C.r (n + 1) hk).Idx} {hn₀ : n ≤ Φ.D₀.toSeqDom.k}

variable (T Ω R Λ) in
/-- **The arguments at which the families are read**: the pairs on the domains of the old terms lie in the classes of their scales, moved, and the pair on `X ⊆ Λ_{n+1}` in the class of the new scale. -/
def regionArgs (ht : Φ.IsStepTerm hn₀ Rf D t) (Nt : ℕ) (X : Finset (C.pi (n + 1) hk).Idx) : Set (RepArgs N (SequenceAverages.N0 (S₀).seqDom) (n + 1)) :=
  (S₀).classArgs (show n + 1 ≤ (S₀).seqDom.k from hk) (t.label.oldTermData ht.nested (.ofCascade Ω R Λ) T.hLR ht.isTerm.cutoff Nt)
      (fun j => (moveArgs Φ.Q₀ j (min Φ.c.ᾱ₀ Φ.c.ᾱ₁) (pairClass Φ.Q₀ (min Φ.c.ᾱ₀ Φ.c.ᾱ₁) (Φ.collected Rf) j) : RealPairSets Φ.D₀.toSeqDom N)) X ∩
    (S₀).lastClassArgs X (pairClass Φ.Q₀ (min Φ.c.ᾱ₀ Φ.c.ᾱ₁) (Φ.collected Rf) (n + 1) : RealPairSets Φ.D₀.toSeqDom N)

namespace RegionBase

/-- The set of a union of cubes of the grid of the regions, in the grid of the scale `n + 1`. -/
theorem gset_refine (A : Finset (C.r (n + 1) hk).Idx) : gset (S₀).seqDom (n + 1) (refine (C.pi (n + 1) hk) (C.r (n + 1) hk) A : Finset (C.pi (n + 1) hk).Idx) = C.toScales.toTorus ((C.r (n + 1) hk).unionSites A) :=
  (gset_eq_toTorus (ℓn).toDomainSeq hk _).trans (congrArg C.toScales.toTorus (unionSites_refine (C.pi_side_dvd_r hk) A))

theorem mem_gset_refine (A : Finset (C.r (n + 1) hk).Idx) (z : Site C.size) :
    C.toScales.emb z ∈ gset (S₀).seqDom (n + 1) (refine (C.pi (n + 1) hk) (C.r (n + 1) hk) A : Finset (C.pi (n + 1) hk).Idx) ↔ z ∈ (C.r (n + 1) hk).unionSites A := by
  rw [gset_refine]
  exact Scales.emb_mem_toTorus

theorem isWide {b : ℝ} {u : RegionNums} [ConnectedSpace G.carrier] (hu : u.IsGood 𝒲 hk b) : (S₀).seqDom.IsWide (S₀).seqDom.collarDomain :=
  (DomainSeq.Support.collarDomain_conditions (D := (ℓn).toDomainSeq) (n := n) hk.le hu.block_walk fun _ _ hy hxy => (ℓn).mem_support_of_dinf_le (Nat.succ_pos n) hy hxy).1

variable [ConnectedSpace G.carrier] [Fact ((refStep T Ω R Λ).seqDom.IsWide (refStep T Ω R Λ).seqDom.collarDomain)] {b : ℝ} {u : RegionNums}

/-- **The base of a region** for given margins of the old terms. -/
def ofNums (h : IsRegionStep 𝒲 D f T t' Ω R Λ) (ht : Φ.IsStepTerm hn₀ Rf D t) (hu : u.IsGood 𝒲 hk b) (Nt : ℕ) (lam : FinerIdx (S := (S₀).seqDom) (show n ≤ (S₀).seqDom.k from hk.le) ⊕ {r // r ∈ t.label.relics} → ℝ) :
    RegionBase (T := T) ht Ω R Λ b where
  u := u
  nums := hu
  hj := hk
  hmw := hu.mw_lt.le
  hC := retained_base_cells (S := oldSeq (S₀).seqDom n) hu.mw_lt.le
  A := hu.act (S₀).seqDom rfl rfl hk 𝒲.wide le_rfl ((congrArg C.toScales.toTorus ((ℓn).Ω_of_lt (n + 2) (Nat.lt_succ_self _))).trans Scales.toTorus_empty) hu.mw_lt.le _ _
    fun hM hR => collarDomain_grid (S₀).seqDom n 𝒲.𝔫.mw hu.mw_lt.le _ hM hR
  innerSet_subset := fun b hb =>
    ((Set.ext_iff.1 (HistoryTests.BoundaryChangeStep.innerSet_eq (S := S₀) (Λ := Λ) (Λ' := (refine (C.pi (n + 1) hk) (C.r (n + 1) hk) Λ : Finset (C.pi (n + 1) hk).Idx)) fun z => mem_gset_refine (T := T) Λ z) b).1 hb).1
  hΩ := by
    rw [show (ℓn).toDomainSeq.Ω (n + 1) = (C.r (n + 1) hk).unionSites Ω from t.label.step_Ω_succ (.ofCascade Ω R Λ) T.hLR]
    exact (Label.distGE_Z_of_mem_newRegions Ω.2).mono (by ring_nf; exact le_rfl) Subset.rfl Subset.rfl
  lam := lam
  Ωb := fun l => ((ℓn).rotationLayers (n + 1) hk l).image (Site.cast eN)
  𝒜r := regionArgs T Ω R Λ ht Nt
  Λ₀ := (refine (C.pi (n + 1) hk) (C.r (n + 1) hk) Ω : Finset (C.pi (n + 1) hk).Idx)
  Λ' := (refine (C.pi (n + 1) hk) (C.r (n + 1) hk) Λ : Finset (C.pi (n + 1) hk).Idx)
  gset_Λ₀ := (gset_refine (T := T) (R := R) (Λ := Λ) Ω.1).trans
    (congrArg C.toScales.toTorus (t.label.step_Ω_succ (.ofCascade Ω R Λ) T.hLR).symm)
  mem_Λ' := fun z => mem_gset_refine (T := T) Λ z
  Λ'_subset := refine_mono (h.Λ_sub_shrink.trans (shrink_subset 1 _))

/-- **The base of a region satisfies the conditions on the domain of the old terms**, for suitable margins. -/
theorem exists_isGood (h : IsRegionStep 𝒲 D f T t' Ω R Λ) (ht : Φ.IsStepTerm hn₀ Rf D t) (hu : u.IsGood 𝒲 hk b) (hRf : ∀ j (hj : j ≤ C.k), 1 ≤ j → j ≤ n → Φ.IsRFamily hj (Rf j hj)) (Nt : ℕ) :
    ∃ lam, (ofNums h ht hu Nt lam).IsGood := by
  have hL : 49 ≤ C.L := 𝒲.L_eq ▸ 𝒲.L49
  have hM1 : 1 ≤ C.eM := (Nat.succ_le_of_lt (Nat.zero_lt_of_lt hu.mw_lt))
  have hMS : MoveSeq (hS 𝒲.R₀) (oldSeq (S₀).seqDom n) := by
    have h1 : 1 ≤ C.L ^ C.eM := Nat.one_le_pow _ _ C.L_pos
    refine ⟨congrArg (fun m => (m - 1) / 2) 𝒲.L_eq, (by omega : 11 ≤ C.L), ?_, le_trans (mul_le_mul_of_nonneg_right (by norm_num) (Nat.cast_nonneg _)) 𝒲.three_mul_L_le⟩
    show 2 ≤ C.mT
    by_contra hm
    have h2 : C.mT ≤ 1 := by omega
    have h4 : C.L ^ C.mT ≤ C.L := (Nat.pow_le_pow_right C.L_pos h2).trans_eq (pow_one _)
    have h5 : C.L ≤ C.L ^ C.eM := Nat.le_self_pow (Nat.ne_zero_of_lt hu.mw_lt) _
    have h6 := 𝒲.wide
    omega
  have hO : OpenClassData Φ.Q₀ Φ.ρ Φ.r₀ Φ.r₁ Φ.cD Φ.roots Φ.roots (Φ.collected Rf) (n + 1) Φ.c.ᾱ₀ Φ.c.ᾱ₁ :=
    𝒲.classes.openClassData hk fun j hj h1 h2 => hRf j hj h1 (Nat.lt_succ_iff.1 h2)
  have hN₁ : 4 * (C.L ^ (n + 1) + 2) < SequenceAverages.N0 (S₀).seqDom := (𝒲.classes.numbers (n + 1) hk).torus
  have hN₀ : 4 * (C.L ^ n + 2) < SequenceAverages.N0 (S₀).seqDom := (𝒲.classes.numbers n hk.le).torus
  have hΩb : ∀ l ≤ n + 1, ∀ x : Site C.size, x.cast eN ∈ ((ℓn).rotationLayers (n + 1) hk l).image (Site.cast eN) ↔ x ∈ (ℓn).toDomainSeq.Ω l := fun l hl x => by
    have h1 : (ℓn).rotationLayers (n + 1) hk l = (ℓn).Ω l := ite_eq_left hl
    constructor
    · intro hx
      obtain ⟨z, hz, hzx⟩ := Finset.mem_image.1 hx
      rw [h1] at hz
      have h2 : z = x := by
        have h3 := congrArg (Site.cast (eN).symm) hzx
        rwa [Site.cast_cast_symm, Site.cast_cast_symm] at h3
      exact h2 ▸ hz
    · exact fun hx => Finset.mem_image_of_mem _ (h1.symm ▸ hx)
  have hΩeq : ∀ j ≤ n, ∀ l ≤ j, (S₀).seqDom.Ω l = C.toScales.toTorus (t.label.Ω l) := fun j hj l hl =>
    congrArg C.toScales.toTorus (Label.step_Ω_of_ne (.ofCascade Ω R Λ) T.hLR (by omega))
  have hgA : ∀ j ≤ n, ∀ A ⊆ t.label.support, ∀ U : Config N (SequenceAverages.N0 (S₀).seqDom), (∀ μ x, U μ x ∈ G.carrier) → IsRegularIn Φ.c.hG (S₀).seqDom Φ.τr j (S₀).seqDom.Ω
        (extSet (S₀).seqDom (C.toScales.toTorus A) (24 * (((S₀).seqDom.L : ℝ) ^ (S₀).seqDom.mM * sp (S₀).seqDom.L (S₀).seqDom.k j)) ∩
          latSupport (S₀).seqDom (Site.cast eN '' (t.label.supportPlus : Set (Site C.size)))) U →
        LayerGauges (S₀).seqDom G Φ.Q₀.Br (S₀).seqDom.Ω j (C.toScales.toTorus A) (fun l => Φ.ρ.θ * Φ.ρ.ρ₀ l) U := fun j hj A hA U hU hr => by
    have h := 𝒲.pn.gauges t.label hj (hj.trans hk.le) A (Ω := (S₀).seqDom.Ω) (hΩeq j hj) hU ⟨hr.plaq, hr.current⟩
    rw [Finset.inter_eq_left.2 hA] at h
    exact ⟨h.box_class, h.box_top⟩
  have hR24 : ∀ j ≤ n + 1, 24 ≤ C.R j := fun j hj => 𝒲.R24 j (hj.trans hk)
  obtain ⟨lam, hlam, hgood⟩ := HistoryTests.BoundaryChangeStep.exists_isGoodAt_oldTermsDomain (S := S₀) (hj := hk) (D₀ := Φ.D₀) (hn₀ := hn₀) ht.isTerm (by omega) hu.M_ge hu.M₂_le hM1
    (hL := by omega) (hR := (by norm_num : 11 ≤ 24).trans (𝒲.R24 (n + 1) hk)) (hΩ := (ofNums h ht hu Nt fun _ => 1).hΩ) (Q := Φ.Q₀) (ρ := Φ.ρ) (𝓡 := Φ.roots) (𝔉 := Φ.fluct t.formation) (τ := Φ.τr) (θmv := Φ.θmv) (Da := Φ.Da)
    ht.defined (ht.evalFamilies (ℓn).toDomainSeq hk.le fun l hl => Label.step_Ω_of_ne (.ofCascade Ω R Λ) T.hLR (by omega)) 𝒲.classes.complex
    (Ωb := fun l => ((ℓn).rotationLayers (n + 1) hk l).image (Site.cast eN)) hΩb (hu.move (S₀).seqDom rfl) hu.Da_le hu.moveConst hMS (by omega) 𝒲.classes.valid hu.tsm_le hu.radii_valid hu.τr_le hu.ρ₁_le hu.ρ₀_le hu.ν₁_lt
    hu.parts.t₀_pos.le hu.t₀_move hu.ν₁_move hMS.RM_le
    (fun i U hU hr => by
      have hi : ((t.action.bdIdx t.label (ℓn).toDomainSeq hk.le i).1 : ℕ) ≤ n := Nat.lt_succ_iff.1 (t.action.bdIdx t.label (ℓn).toDomainSeq hk.le i).1.2
      have h := 𝒲.pn.gauges t.label hi (hi.trans hk.le) (t.oldSupport (ℓn).toDomainSeq hk.le i) (Ω := (S₀).seqDom.Ω) (hΩeq _ hi) hU ⟨hr.plaq, hr.current⟩
      exact ⟨h.box_class, h.box_top⟩)
    (fun j hj => hR24 j (hj.trans (Nat.le_succ n))) ht.rTerms_defined
    (fun i U hir hU hr => by
      have hi : (i.1 : ℕ) ≤ n := Nat.lt_succ_iff.1 i.1.2
      exact (CoreTerm.dom_eq_toTorus i).symm ▸ hgA i.1 hi _ (CoreTerm.rSites_subset_support hir (hR24 i.1 (hi.trans (Nat.le_succ n)))) U hU hr)
    hu.ts_nonneg hu.ts_lt (Kb := u.Kb) (fun r hr => hu.Kb_gt r (t.label.relic_scale r hr).2)
  refine ⟨lam, ⟨fun i hi => (hlam i hi).2, fun X hX F p p' => HistoryTests.BoundaryChangeStep.oldTermsDomain_pending ht.isTerm hX F p p', ?_,
    fun X x h' hx => ⟨fun j X' z k1 k2 hb hl => hx.1 j X' z k1 k2 ⟨hb.U_mem, hb.K_mem, hb.ψ_mem, hb.skew, hb.r_mem⟩ hl, fun k hb hl => hx.2 k ⟨hb.U_mem, hb.K_mem, hb.ψ_mem, hb.skew, hb.r_mem⟩ hl⟩, ?_, ?_⟩⟩
  · -- the joined pairs
    intro X fl hfl hfl' p P F hP hsep hPj hPΩ hPX hreg Rb Sb ad hRb hRS had
    have k1 := HistoryTests.BoundaryChangeStep.isGoodAt_classArgs (S := S₀) (hj := hk) (OD := t.label.oldTermData ht.nested (.ofCascade Ω R Λ) T.hLR ht.isTerm.cutoff Nt) (X := X)
      (𝒪 := fun j => (moveArgs Φ.Q₀ j (min Φ.c.ᾱ₀ Φ.c.ᾱ₁) (pairClass Φ.Q₀ (min Φ.c.ᾱ₀ Φ.c.ᾱ₁) (Φ.collected Rf) j) : RealPairSets Φ.D₀.toSeqDom N)) (D₀ := Φ.D₀) 𝒲.classes.le_L
      (fun j hj => hR24 j (hj.trans (Nat.le_succ n))) 𝒲.classes.complex (r₀ := Φ.r₀) (r₁ := Φ.r₁) (cJ := Φ.cD) (𝓡₀ := Φ.roots) 𝒲.classes.valid (fun i hi => 𝒲.classes.third₀ i (hi.trans hk.le)) (fun i hi => 𝒲.classes.third₁ i (hi.trans hk.le)) (fun _ _ _ => rfl)
      (fun j _ hj => by
        have hc := (hO.isPairClass j (hj.trans (Nat.le_succ n))).moveArgs (Q := Φ.Q₀) (m := j) (h := min Φ.c.ᾱ₀ Φ.c.ᾱ₁) 𝒲.classes.complex (𝒲.classes.numbers j (hj.trans hk.le)).scale (𝒲.classes.numbers j (hj.trans hk.le)).torus
        exact ⟨hc.nhds, hc.gauge, hc.interior⟩)
      (fun j _ hj X' P' hP' => hO.base_mem (hj.trans (Nat.le_succ n)) hP') hgA hP hsep hPj hPΩ hPX hreg (t₀ := u.t₀) (ν₁ := u.ν₁) (γ₀ := u.γ₀) (Yt := (S₀).fieldZone kR X) (Ys := (S₀).formZone kR X) (Rb := Rb)
      (Ωb := fun l => ((ℓn).rotationLayers (n + 1) hk l).image (Site.cast eN)) (rb := ⟨Φ.c.rotationRadius, 1, Φ.c.boundaryFieldRadius⟩) (Sb := Sb) (ad := ad)
    have hc := hO.isPairClass (n + 1) le_rfl
    have k2 := HistoryTests.BoundaryChangeStep.isGoodAt_lastClass (S := S₀) (X := X) (𝒪 := (pairClass Φ.Q₀ (min Φ.c.ᾱ₀ Φ.c.ᾱ₁) (Φ.collected Rf) (n + 1) : RealPairSets Φ.D₀.toSeqDom N)) (D₀ := Φ.D₀) 𝒲.classes.le_L
      hR24 𝒲.classes.complex (r₀ := Φ.r₀) (r₁ := Φ.r₁) (cJ := Φ.cD) (𝓡₀ := Φ.roots) 𝒲.classes.valid (fun i hi => by linarith only [𝒲.classes.third₀ i (hi.trans hk), 𝒲.classes.valid.ρ₀_nonneg i])
      (fun i hi => by linarith only [𝒲.classes.third₁ i (hi.trans hk), 𝒲.classes.valid.ρ₁_nonneg i]) ⟨hc.nhds, hc.gauge, hc.interior⟩ (fun X' p hp => hO.mem_of_joined (n + 1) le_rfl X' p hp) hP hsep hPj hPΩ hPX
      (t₀ := u.t₀) (ν₁ := u.ν₁) (γ₀ := u.γ₀) (Yt := (S₀).fieldZone kR X) (Ys := (S₀).formZone kR X) (Rb := Rb)
      (Ωb := fun l => ((ℓn).rotationLayers (n + 1) hk l).image (Site.cast eN)) (rb := ⟨Φ.c.rotationRadius, 1, Φ.c.boundaryFieldRadius⟩) (Sb := Sb) (ad := ad)
    have k := hgood (X := X) hfl.1 hfl' (p := p) hP hsep hPj hPΩ hPX hreg (An := Finset.univ) hRb (fun _ _ _ _ _ _ => Finset.mem_univ _) hRS had le_rfl (IsGoodAt.inter (S := (S₀).seqDom) (R' := Φ.D₀.toSeqDom.R) (hR' := Φ.D₀.toSeqDom.one_le_R)
      (Ω' := Φ.D₀.toSeqDom.Ω) (h0 := Φ.D₀.toSeqDom.Ω_zero) (h1 := Φ.D₀.toSeqDom.Ω_succ) (h2 := Φ.D₀.toSeqDom.Ω_top) (h3 := Φ.D₀.toSeqDom.cubes) (h4 := Φ.D₀.toSeqDom.sep) k1 k2)
    rw [← hu.F_β] at k
    exact k
  · -- the outer variable
    intro fl hfl _
    exact HistoryTests.BoundaryChangeStep.stepOuter_of_outerBound (S := S₀) h.newΛ_eq hfl.2
  · -- the pairs which are read
    intro X hX hXY hXΛ F p s hs
    have hsn := 𝒲.numbers.P_eq
    have h2 : Φ.Q₀.P.ϱ ≤ Φ.Q₀.layer.ϱb := by
      rw [hsn.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, 𝒲.numbers.layer_eq]
      exact 𝒲.ϱ_le
    have h3 : 2 * (27 + C.L) * C.L ^ Φ.Q₀.mc ≤ C.L ^ C.eM := by
      rw [𝒲.numbers.mc_eq]
      exact 𝒲.block_le
    have hc := hO.isPairClass (n + 1) le_rfl
    have k := hu.reads Φ.Pd Φ.D₀ (S := S₀) 𝒲.L_eq rfl hsn h2 h3 hN₁ Φ.c.hr 𝒲.pair_exp hu.parts.t₀_pos hu.parts.n'_pos hu.parts.γ₀_pos.le hu.read_le hXY hXΛ (𝒪 := pairClass Φ.Q₀ (min Φ.c.ᾱ₀ Φ.c.ᾱ₁) (Φ.collected Rf) (n + 1))
      (𝔒 := Φ.openOver Rf (n + 1)) hc (fun p hp hA => ⟨hp, hA⟩) (by intro x hx; exact hx.1.2.2 hXΛ) hs
    exact ⟨Set.mem_of_mem_of_subset k.1 (𝒲.regularPairs_eq (n + 1) hk (Nat.le_add_left 1 n) X).ge, k.2⟩

end RegionBase

end Notation

end CoreLean.WilsonLoop

end
