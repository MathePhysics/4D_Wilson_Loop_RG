module

public import CoreLean.WilsonLoop.Core.RegionInner
public import CoreLean.WilsonLoop.Core.RegionObjsExist
public import CoreLean.WilsonLoop.Core.StepInnerRegion

@[expose] public section

/-!
# The Steps on the Inner Region

* `RegionInnerNums`: the condition on the constants for the background quadruple.
* `RegionBase.isInner`: the inner region.
* `RegionObjs.exists_fluctStep`: the step of a field on the inner region, with the settings of its bonds.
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

/-- **The background quadruple of a step is good for the walks of the activities** (`step_bg`), at the constant `c_loc` of the backgrounds: a condition on the constants. -/
structure RegionInnerNums (𝒲 : StepWorld Φ) : Prop where
  bg : ∀ (S : SeqDom) (n : ℕ), S.L = C.L → S.mM = C.eM → ∀ hj : n + 1 ≤ S.k, 10 * S.L ^ S.mM < S.L ^ S.mT → 27 ≤ S.R → S.Ω (n + 2) = ∅ →
    ∀ (hmw : 𝒲.𝔫.mw ≤ (oldSeq S n).mM) (hC : RetainedBaseCells (oldSeq S n) 𝒲.𝔫.mw) {ΩD : Set (Tor (ellT S.L S.mT))} [Fact (S.IsWide ΩD)]
      (A : ActStep Φ.c.hG 𝒲.𝔫.rM 𝒲.𝔫.F hj hmw hC ΩD 𝒲.𝔫.γ 𝒲.𝔫.CD) {W : Set (Site (SequenceAverages.N0 S))}, IsWalkSupport S n 𝒲.𝔫.mw 𝒲.𝔫.F.RW ΩD W →
    ∀ U : Config N (SequenceAverages.N0 S), RegularOn S Φ.c.hG W U 𝒲.cloc → (∀ i x, ¬(x ∈ W ∧ x + unit _ i ∈ W) → U i x = 1) →
      (∀ (W : Finset (scaleGrid S (n + 1)).Idx) (CA : ℝ), A.AdmT W CA U (bgW Φ.c.hG (T := walkSeq S n 𝒲.𝔫.mw hmw hC) U)) ∧
        ∀ σ : CoordSetting G (r0 (hS S) 𝒲.𝔫.rM) (hS S) S.mT S.k n, σ.Vref = averaged S U n → (∀ c, c ∈ σ.cset ↔ c ∈ cO S n) → (∀ b, b ∈ σ.bset ↔ b ∈ bOext S n) → ∀ Sb ⊆ bStarO S n,
          σ.IsReal ∧ A.Bg Sb (WalkFamilies.pt (T := walkSeq S n 𝒲.𝔫.mw hmw hC) Φ.c.hG U (bgW Φ.c.hG (T := walkSeq S n 𝒲.𝔫.mw hmw hC) U)) σ

variable [ConnectedSpace G.carrier] [Fact ((refStep T Ω R Λ).seqDom.IsWide (refStep T Ω R Λ).seqDom.collarDomain)] {b : ℝ}

/-- **The inner region of a base** lies in `Ω_{n+1}` with its margin. -/
theorem RegionBase.isInner {ht : Φ.IsStepTerm hn₀ Rf D t} (ba : RegionBase (T := T) ht Ω R Λ b) (h : IsRegionStep 𝒲 D f T t' Ω R Λ) : IsInner (S₀).seqDom n (gset (S₀).seqDom (n + 1) ba.Λ') :=
  (ℓn).toDomainSeq.isInner_of_shrink (t.label.step_Ω_succ (.ofCascade Ω R Λ) T.hLR) h.Λ_sub_shrink (𝒲.R24 (n + 1) hk) ((gset_eq_toTorus (ℓn).toDomainSeq hk ba.Λ').trans (congrArg C.toScales.toTorus (Finset.ext fun z =>
    ((Set.ext_iff.1 (gset_eq_toTorus (ℓn).toDomainSeq hk ba.Λ') _).trans Scales.emb_mem_toTorus).symm.trans (ba.mem_Λ' z))))

namespace RegionObjs

variable {h : IsRegionStep 𝒲 D f T t' Ω R Λ} {ht : Φ.IsStepTerm hn₀ Rf D t} {Q : Set (t.stepTermField Φ.c f T Ω R Λ)} {ω₀ : goodFields f h.split.reference Ω R Λ t' Q}
  {ba : RegionBase (T := T) ht Ω R Λ b} (o : RegionObjs ba h.split.reference t' Q ω₀)

/-- **The background quadruple of a field for the walks of the activities.** -/
theorem background_good (hin : RegionInnerNums 𝒲) (y : goodFields f h.split.reference Ω R Λ t' Q) :
    (∀ (W : Finset (scaleGrid (S₀).seqDom (n + 1)).Idx) (CA : ℝ), ba.A.AdmT W CA (o.Dy y).U (bgW (S₀).P.hG (T := ba.walk) (o.Dy y).U)) ∧
      ∀ σ : CoordSetting G (r0 (hS (S₀).seqDom) 𝒲.𝔫.rM) (hS (S₀).seqDom) (S₀).seqDom.mT (S₀).seqDom.k n, σ.Vref = averaged (S₀).seqDom (o.Dy y).U n → (∀ c, c ∈ σ.cset ↔ c ∈ cO (S₀).seqDom n) →
        (∀ b, b ∈ σ.bset ↔ b ∈ bOext (S₀).seqDom n) → ∀ Sb ⊆ bStarO (S₀).seqDom n, σ.IsReal ∧ ba.A.Bg Sb ⟨(o.Dy y).U, 0, 0, _root_.CoreLean.current (aC ba.walk) (S₀).P.hG (o.Dy y).U⟩ σ := by
  have hWp : IsWalkSupport (S₀).seqDom n 𝒲.𝔫.mw 𝒲.𝔫.F.RW (S₀).seqDom.collarDomain (ℓn).toDomainSeq.toSeqDom.pairSupport := DomainSeq.Support.isWalkSupport_pairSupport (D := (ℓn).toDomainSeq) hk.le ba.nums.block_act
  have hWs : IsWalkSupport (S₀).seqDom n 𝒲.𝔫.mw 𝒲.𝔫.F.RW (S₀).seqDom.collarDomain (Site.cast eN '' ((fieldStep h.split.reference ω₀.1).W.sites : Set (Site C.size))) :=
    ⟨fun x v hv hx => DomainSeq.Support.pairSupport_subset (o.hst ω₀).near (hWp.near_domain x v hv hx), fun j h1 h2 x v hv hx => DomainSeq.Support.pairSupport_subset (o.hst ω₀).near (hWp.near_layer j h1 h2 x v hv hx)⟩
  have hU : ∀ μ x, (o.Dy y).U μ x ∈ G.carrier := (o.Dy y).U_G
  have k := hin.bg (S₀).seqDom n rfl rfl ba.hj 𝒲.wide le_rfl ((o.geo ω₀).step.empty _ (Nat.lt_succ_self _)) ba.hmw ba.hC ba.A hWs (o.Dy y).U
    ⟨hU, ((o.geo ω₀).withBg (o.Dy y) (o.small y)).field_bounds⟩ (o.Dy y).U_outside
  refine ⟨k.1, fun σ h1 h2 h3 Sb hSb => ?_⟩
  have k2 := k.2 σ h1 h2 h3 Sb hSb
  rw [pt_bgW (T := ba.walk) (S₀).P.hG hU] at k2
  exact k2

/-- **The step of a field on the inner region**, with the cut-off at the threshold `ϑ_n`, the settings of its bonds, and the background quadruple. -/
theorem exists_fluctStep (hin : RegionInnerNums 𝒲) (inner : IsInner (S₀).seqDom n (gset (S₀).seqDom (n + 1) ba.Λ')) (y : goodFields f h.split.reference Ω R Λ t' Q) :
    ∃ (𝒞' : StepCouplings Φ.ref ((o.geo y).onRegion (gset (S₀).seqDom (n + 1) ba.Λ') inner) Φ.c.ᾱ₀ Φ.c.ᾱ₁ 𝒲.E₁)
      (X : FluctStep (𝒲.𝔫.withThreshold (5 / 3 * Φ.s.ϑ n)) ((o.geo y).onRegion (gset (S₀).seqDom (n + 1) ba.Λ') inner) 𝒞'),
      𝒞'.g = Φ.s.g n ∧ (∀ j, 1 ≤ j → j ≤ n → 𝒞'.β j = D.β j + D.βc j) ∧ (∀ j, 𝒞'.T j = o.𝒞.T j) ∧ (∀ b s, X.cut.χ b s = if s < Φ.s.ϑ n then 1 else 0) ∧
        (∃ τ : CoordSetting G (r0 (hS (fieldStep h.split.reference y.1).seqDom) (avgHoloRadius Φ.c.r (fieldStep h.split.reference y.1).seqDom.L)) (hS (fieldStep h.split.reference y.1).seqDom)
            (fieldStep h.split.reference y.1).seqDom.mT (fieldStep h.split.reference y.1).seqDom.k n, τ.Vref = X.avg ∧ (∀ c, c ∈ τ.cset ↔ c ∈ cO (fieldStep h.split.reference y.1).seqDom n) ∧
          IsCoordinateLink ((t.label.stepSeq T.hLR Ω).cellNum_eq_nn hk) ((t.label.stepSeq T.hLR Ω).nn_toSeqDom_eq_L_mul_cellNum hk) τ (t.label.stepCoordinateSets T.hLR Ω)
            (fieldStep h.split.reference y.1).stepReference.toConfig) ∧
        IsFormLink (S₀).P.hG (S₀).size_eq (S₀).seqDom.collarDomain (fieldStep h.split.reference y.1).unitForms (o.Dy y).U (_root_.CoreLean.current (aC ba.walk) (S₀).P.hG (o.Dy y).U) X.σ ∧
        ∀ Sb ⊆ bStarO (S₀).seqDom n, ba.A.Bg Sb ⟨(o.Dy y).U, 0, 0, _root_.CoreLean.current (aC ba.walk) (S₀).P.hG (o.Dy y).U⟩ X.σ := by
  have hϑ : 0 < Φ.s.ϑ n := by linarith only [𝒲.thr_pos n hk]
  have hκ : 0 ≤ Φ.c.κ := 𝒲.κ_nonneg
  have hL : (𝒲.R₀.L : ℝ) = C.L := congrArg Nat.cast 𝒲.L_eq.symm
  let 𝒞' : StepCouplings Φ.ref ((o.geo y).onRegion (gset (S₀).seqDom (n + 1) ba.Λ') inner) Φ.c.ᾱ₀ Φ.c.ᾱ₁ 𝒲.E₁ := ⟨o.𝒞.g, o.𝒞.g_pos, o.𝒞.T, o.𝒞.β, o.𝒞.ℓr, o.𝒞.ℓr_ge, o.𝒞.ref⟩
  let cut : StepCut (Bd (S₀).seqDom n) (5 / 3 * Φ.s.ϑ n) :=
    { χ := fun _ s => if s < Φ.s.ϑ n then 1 else 0
      meas := fun _ => Measurable.ite measurableSet_Iio measurable_const measurable_const
      nonneg := fun _ s => by split_ifs <;> norm_num
      le_one := fun _ s => by split_ifs <;> norm_num
      one := fun _ s _ hs => ite_eq_left (by linarith only [hs, hϑ])
      zero := fun _ s hs => ite_eq_right (not_lt.2 (by linarith only [hs, hϑ])) }
  have hU₀ : (o.geo y).D.U = (o.Dy y).U := eq_of_heq (stepGeometry_U_heq (o.geo_eq y))
  have h1 : c11n 𝒲.𝔫.cA 𝒲.E₁ Φ.c.κ 𝒲.R₀.L ((𝒲.R₀.L : ℝ) ^ C.eM) 𝒲.𝔫.C₁₀ 𝒲.𝔫.q * (5 / 3 * Φ.s.ϑ n) ≤ PolymerGrid.c7 * Real.exp (-3 * (11 / 10 * Φ.c.κ)) := by
    rw [hL]
    have h2 := 𝒲.thr_c11 n hk
    have hc : 0 < PolymerGrid.c7 := PolymerGrid.c7_pos
    have h3 : PolymerGrid.c7 * Real.exp (-3 * (5 / 4 * Φ.c.κ)) ≤ PolymerGrid.c7 * Real.exp (-3 * (11 / 10 * Φ.c.κ)) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith only [hκ])) hc.le
    have h4 : 0 < PolymerGrid.c7 * Real.exp (-3 * (5 / 4 * Φ.c.κ)) := mul_pos hc (Real.exp_pos _)
    linarith only [h2, h3, h4]
  have h2 : Real.exp (-(5 / 3 * Φ.s.ϑ n / 𝒞'.g) ^ (2 : ℕ) / c11n 𝒲.𝔫.cA 𝒲.E₁ Φ.c.κ 𝒲.R₀.L ((𝒲.R₀.L : ℝ) ^ C.eM) 𝒲.𝔫.C₁₀ 𝒲.𝔫.q) ≤ 5 / 3 * Φ.s.ϑ n := by
    have hg : 𝒞'.g = Φ.s.g n := o.𝒞_g
    rw [hL, hg]
    exact 𝒲.thr_exp n hk
  have hargs : BgArgs o.OD o.𝒞.T (o.geo y).D.U := hU₀.symm ▸ o.args y
  obtain ⟨X, hX⟩ := (𝒲.steps n (5 / 3 * Φ.s.ϑ n) (𝒲.thr_pos n hk) (𝒲.thr_le n hk)).1 ((o.geo y).onRegion (gset (S₀).seqDom (n + 1) ba.Λ') inner) 𝒞' hargs inner rfl cut h1 h2
  obtain ⟨s1, s2, s3⟩ := X.bg.st
  have hV : X.σ.Vref = averaged (S₀).seqDom (o.Dy y).U n := s1.trans (congrArg (fun U => averaged (S₀).seqDom U n) ((congrArg Quad.U (pt_bgW (T := walkSeq (S₀).seqDom n 𝒲.𝔫.mw X.hmw X.hC) (S₀).P.hG (o.geo y).D.U_G)).trans hU₀))
  have hw : stepTermW y.1 ∈ (T.componentFibre h.split.reference f (stepTermFibre y.1)).regularSet Ω (stepTermVout y.1) := y.2.2.1.1
  obtain ⟨k1, τ, t1, t2, t3⟩ := (fieldStep h.split.reference y.1).exists_links T.minimiserSetting h.le_a₁v ((T.componentFibre h.split.reference f (stepTermFibre y.1)).isCoordinateStep_fibreStep hw)
    (T.oldTestsParams (.ofCascade Ω R Λ)).usesMeanTransports (o.hst y) (o.Dy_U y) 𝒲.rM_eq X.σ hV s2 fun b hb => (s3 b).2 (Or.inl hb)
  rw [show (fieldStep h.split.reference y.1).ΩD = (S₀).seqDom.collarDomain from h.domain] at k1
  exact ⟨𝒞', X, o.𝒞_g, o.𝒞_β, fun _ => rfl, fun b s => congrFun (congrFun (congrArg StepCut.χ hX) b) s, ⟨τ, t1.trans (congrArg (fun U => averaged (S₀).seqDom U n) hU₀.symm), t2, t3⟩, k1,
    fun Sb hSb => ((o.background_good (h := h) hin y).2 X.σ hV s2 s3 Sb hSb).2⟩

variable (hQ : ∀ y ∈ Q, ∀ᵐ Ain, (y, Ain) ∉ badInner f h.split.reference Ω R Λ) (hba : ba.IsGood)

include hQ hba in
/-- **The background and the outer field of a field form an inner system**, constant in its parameters: the mean is real, and its bound is that of `prop:inner-pairs`. -/
theorem isInnerSystem {Pr : Type*} [NormedAddCommGroup Pr] [NormedSpace ℂ Pr] (hin : RegionInnerNums 𝒲) (y : goodFields f h.split.reference Ω R Λ t' Q)
    {σ : CoordSetting G (r0 (hS (S₀).seqDom) 𝒲.𝔫.rM) (hS (S₀).seqDom) (S₀).seqDom.mT (S₀).seqDom.k n}
    (hσ : ba.A.Bg ((S₀).innerSet Λ) ⟨(o.Dy y).U, 0, 0, _root_.CoreLean.current (aC ba.walk) (S₀).P.hG (o.Dy y).U⟩ σ) :
    ba.A.IsInnerSystem ((S₀).innerSet Λ) ba.u.rr Finset.univ (univ : Set Pr) ba.u.CA (Φ.s.ϑ n / Φ.s.g n) (2 * Φ.K₂ * (Φ.s.ϑ n / Φ.s.g n) + 1) ba.u.η (o.Dy y).U
      (fun _ => bgW (S₀).P.hG (T := ba.walk) (o.Dy y).U)
      (fun _ => ba.A.dataOf (S₀).size_eq ((Label.StepChoice.ofCascade (ℓ := t.label) Ω R Λ).outerBonds Λ) ((fieldStep h.split.reference y.1).outerField Λ (stepTermAout y.1))) := by
  have hu := ba.nums
  have hg : (fieldStep h.split.reference y.1).g = Φ.s.g n := h.g_eq
  have hg0 : 0 ≤ (Φ.s.g n)⁻¹ := (inv_pos.2 (𝒲.split n hk).hyp.g_pos).le
  have hbr : 0 < Φ.c.boundaryFieldRadius (n + 1) := (𝒲.pn.field_mem (n + 1) (Nat.succ_pos n) hk).1
  obtain ⟨I, -, -⟩ := hu.parts.inner (S := (S₀).seqDom) (T := ba.walk) (Dd := ba.u.Dd) (rr := ba.u.rr) rfl rfl rfl rfl hu.Dd_ge hu.rr_ge
  have hU : ∀ μ x, (o.Dy y).U μ x ∈ G.carrier := (o.Dy y).U_G
  have hpt : @WalkFamilies.pt N G (S₀).P.hG ba.walk (o.Dy y).U (bgW (S₀).P.hG (T := ba.walk) (o.Dy y).U) = ⟨(o.Dy y).U, 0, 0, _root_.CoreLean.current (aC ba.walk) (S₀).P.hG (o.Dy y).U⟩ :=
    pt_bgW (T := ba.walk) (S₀).P.hG hU
  have hOA := o.outerArgs (h := h) hQ y
  have kb := o.stepBg (h := h) hQ hba Finset.univ
  obtain ⟨fo, hfo⟩ : ∃ fo, fo = ba.A.dataOf (S₀).size_eq ((Label.StepChoice.ofCascade (ℓ := t.label) Ω R Λ).outerBonds Λ) ((fieldStep h.split.reference y.1).outerField Λ (stepTermAout y.1)) := ⟨_, rfl⟩
  have hlie : ∀ c, fo c ∈ G.lie := by
    rw [hfo]
    exact ((mem_realOn (S₀).P.hG).1 (ba.A.dataOf_mem (S₀).size_eq _)).2
  -- the values of the outer field
  obtain ⟨φb, hφb⟩ : ∃ φb, φb = 5 * ((Φ.s.g n)⁻¹ * (2 * Φ.c.boundaryFieldRadius (n + 1))) := ⟨_, rfl⟩
  have hφb0 : 0 ≤ φb := by rw [hφb]; exact mul_nonneg (by norm_num) (mul_nonneg hg0 (by linarith only [hbr]))
  have hval : ∀ (b' : Bd (S₀).seqDom n) (hb' : b' ∈ bondsOf (S := (S₀).seqDom) (S₀).size_eq ((Label.StepChoice.ofCascade (ℓ := t.label) Ω R Λ).outerBonds Λ)) (c' : LBond ba.walk), WalkFamilies.ActStep.key (S₀).seqDom n b' = c'.1 →
      ‖fo c'‖ ≤ ‖Fl y ((Fin.last n : Fin (n + 1)) + 1) b'.1 (fineRec ba.hmw ba.hC b').2‖ + φb ∧ ‖fo c'‖ ≤ Φ.K₂ * (Φ.s.ϑ n / Φ.s.g n) + φb := fun b' hb' c' hc' => by
    have e1 : fo c' = GaugeGroup.LieSpace.val ((fieldStep h.split.reference y.1).outerField Λ (stepTermAout y.1) ⟨_, hb'⟩) := by
      rw [hfo]
      refine ba.A.dataOf_of_key (S₀).size_eq _ (Eq.trans (congrArg (WalkFamilies.ActStep.key (S₀).seqDom n) ?_) hc')
      exact Prod.ext rfl (Site.cast_symm_cast _ _)
    have k1 := hOA.norm_outerField_le b' hb'
    have k2 : 5 * ((fieldStep h.split.reference y.1).g⁻¹ * ‖GaugeGroup.LieSpace.val ((fieldStep h.split.reference y.1).boundaryFieldAt b')‖) ≤ φb := by
      rw [hg, hφb]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ((h.boundaryField_lt hQ y ht _).le.trans (by linarith only [hbr])) hg0) (by norm_num)
    rw [e1]
    refine ⟨k1.trans (add_le_add (congrArg norm (hOA.fluct b' hb')).ge k2), k1.trans (add_le_add (h.outer_le y _).2 k2)⟩
  have hθ : ∀ s : ℝ, 0 ≤ s → s ≤ (1 + ba.u.θ) * s := fun s hs => le_mul_of_one_le_left hs (by linarith only [I.θ_nonneg])
  have hφ₁0 : 0 ≤ Φ.K₁ * (Φ.s.ϑ n / Φ.s.g n) + φb := add_nonneg I.φ₁_nonneg hφb0
  have hφ₂0 : 0 ≤ Φ.K₂ * (Φ.s.ϑ n / Φ.s.g n) + φb := add_nonneg I.φ₂_nonneg hφb0
  have hone : 0 ≤ 1 + ba.u.θ := by linarith only [I.θ_nonneg]
  have hsupp : ∀ c' ∈ ulpS (S₀).seqDom 𝒲.𝔫.mw ba.hmw ba.hC (bStarO (S₀).seqDom n \ (S₀).innerSet Λ), ∃ b', ∃ _ : b' ∈ bondsOf (S := (S₀).seqDom) (S₀).size_eq ((Label.StepChoice.ofCascade (ℓ := t.label) Ω R Λ).outerBonds Λ),
      WalkFamilies.ActStep.key (S₀).seqDom n b' = c'.1 := by
    rintro c' ⟨b', hb', e⟩
    have h1 := HistoryTests.BoundaryChangeStep.bondsOf_outerBonds (S := S₀) (Λ := Λ)
    exact ⟨b', (Set.ext_iff.1 h1 b').2 hb', e⟩
  have hadm := hσ.good.1
  rw [← hfo]
  refine ⟨isOpen_univ, hU, analyticOnNhd_const, analyticOnNhd_const, fun _ _ c => (GaugeGroup.mem_lie_iff.1 (hlie c)).1, fun _ _ c => ?_, fun _ _ => (o.background_good (h := h) hin y).1 _ _, fun _ _ b₀ _ c _ => ?_, fun _ _ b₀ hb₀ c hc => ?_, fun _ _ b₀ _ c _ => ?_⟩
  · by_cases hc : ∃ u : ((Label.StepChoice.ofCascade (ℓ := t.label) Ω R Λ).outerBonds Λ), WalkFamilies.ActStep.key (S₀).seqDom n (u.1.1, u.1.2.cast (S₀).size_eq.symm) = c.1
    · obtain ⟨u, hu'⟩ := hc
      have hb' : ((u.1.1, u.1.2.cast (S₀).size_eq.symm) : Bd (S₀).seqDom n) ∈ bondsOf (S := (S₀).seqDom) (S₀).size_eq ((Label.StepChoice.ofCascade (ℓ := t.label) Ω R Λ).outerBonds Λ) := by
        change (u.1.1, (u.1.2.cast (S₀).size_eq.symm).cast (S₀).size_eq) ∈ ((Label.StepChoice.ofCascade (ℓ := t.label) Ω R Λ).outerBonds Λ)
        rw [Site.cast_cast_symm]
        exact u.2
      exact ((hval _ hb' c hu').2.trans (hθ _ hφ₂0)).trans (by rw [hφb]; exact I.outer.le)
    · rw [hfo, ba.A.dataOf_of_forall_ne (S₀).size_eq _ (not_exists.1 hc), norm_zero]
      have := I.φ₂_nonneg
      linarith only [this]
  · rw [hpt]
    exact hadm.mono (Set.subset_univ _)
  · rw [hpt]
    refine (ba.A.norm_localMean_le ba.γr_nonneg ba.innerSet_subset (D := ba.u.Dd) (mul_nonneg hone hφ₁0) (mul_nonneg hone hφ₂0) (fun c' hc' hd => ?_) (fun c' hc' => ?_) (hadm.mono (Set.subset_univ _))).trans (by rw [hφb]; exact I.mean.le)
    · obtain ⟨b', hb', e⟩ := hsupp c' hc'
      exact ((hval b' hb' c' e).1.trans (add_le_add_left ((kb.outer y).near _ (HistoryTests.BoundaryChangeStep.mem_nearRecs_of_dF_lt hu.Dd_le hb₀.1.1 hc hb' e hd)) _)).trans (hθ _ hφ₁0)
    · obtain ⟨b', hb', e⟩ := hsupp c' hc'
      exact (hval b' hb' c' e).2.trans (hθ _ hφ₂0)
  · rw [hpt]
    have k := ((mem_realOn (S₀).P.hG).1 (ba.A.localMean_realOn hσ ba.γr_nonneg ba.innerSet_subset (r := ba.u.rr) hlie)).2 c
    rw [(GaugeGroup.mem_lie_iff.1 k).2, sub_self, norm_zero]
    exact mul_nonneg (by norm_num) I.η_nonneg

end RegionObjs

end Notation

end CoreLean.WilsonLoop

end
