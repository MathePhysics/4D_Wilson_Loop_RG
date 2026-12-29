module

public import CoreLean.WilsonLoop.Core.RegionWeightSums

/-!
# The lower bound of the weights at a good field

At a good field of a region the background of the step is regular on the support of the step, so the
form of the unit lattice is at least `γ₀` there (`IsGammaGap.background_lower`), and with it the
weight of each component of `Z_{n+1}` is at least `½γ₀ ∑_b |A(b)|²` (`CoreTerm.WeightLowerHolds`).

## Main definitions

* `CoreLean.WilsonLoop.StepWorld.gap`: the number `γ₀` of the constructions of a step.

## Main statements

* `CoreLean.WilsonLoop.RegionObjs.weight_lower`: the lower bound at a good field.

## References

* Core, `lem:component-weight`(i).
-/

@[expose] public section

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

variable {Φ : StepFrame C G} {𝒲 : StepWorld Φ} {n : ℕ} {hk : n < C.k} {Rf : ∀ j (hj : j ≤ C.k), RTermFamily N (C.pi j hj)} {D : DensityCouplings N C} {t : CoreTerm C G n} {f : t.ComponentForm}
  {T : Φ.c.historyTests.StepIdentitySetting 𝒲.O Φ.c.minimiser Φ.c.hr Φ.c.hG Φ.c.eMc t.label hk}
  {t' : ℝ≥0∞} {Ω : t.label.newRegions hk} {R : Finset (C.s (n + 1) hk).Idx} {Λ : Finset (C.r (n + 1) hk).Idx} {hn₀ : n ≤ Φ.D₀.toSeqDom.k}

/-- **The lower bound `γ₀` of the form of the unit lattice** for the constructions of a step. -/
def StepWorld.gap (𝒲 : StepWorld Φ) : ℝ := gammaGap Φ.c.hG 𝒲.R₀ 𝒲.𝔫.rM

theorem StepWorld.gap_pos (𝒲 : StepWorld Φ) : 0 < 𝒲.gap := gammaGap_pos _ _ _

variable [ConnectedSpace G.carrier] [Fact ((refStep T Ω R Λ).seqDom.IsWide (refStep T Ω R Λ).seqDom.collarDomain)] {b : ℝ}

namespace RegionObjs

variable {h : IsRegionStep 𝒲 D f T t' Ω R Λ} {ht : Φ.IsStepTerm hn₀ Rf D t} {Q : Set (t.stepTermField Φ.c f T Ω R Λ)} {ω₀ : goodFields f h.split.reference Ω R Λ t' Q}
  {ba : RegionBase (T := T) ht Ω R Λ b} (o : RegionObjs ba h.split.reference t' Q ω₀)

/-- **The form of the unit lattice is at least `γ₀` at the background of a good field.** -/
theorem gamma_lower (hw : RegionWeightNums 𝒲 n ba.u) (y : goodFields f h.split.reference Ω R Λ t' Q)
    {σ : CoordSetting G (r0 (hS (S₀).seqDom) 𝒲.𝔫.rM) (hS (S₀).seqDom) (S₀).seqDom.mT (S₀).seqDom.k n}
    (hσ : ba.A.Bg (bStarO (S₀).seqDom n) ⟨(o.Dy y).U, 0, 0, _root_.CoreLean.current (aC ba.walk) (S₀).P.hG (o.Dy y).U⟩ σ)
    {μ : LBond ba.walk → Matrix (Fin N) (Fin N) ℂ} (hμ : μ ∈ realOn (S₀).P.hG (ulpS (S₀).seqDom 𝒲.𝔫.mw ba.hmw ba.hC (bStarO (S₀).seqDom n))) :
    𝒲.gap * ∑ c, hs2 (μ c) ≤
      formB (GB (S₀).P.hG (S₀).seqDom.collarDomain ⟨(o.Dy y).U, 0, 0, _root_.CoreLean.current (aC ba.walk) (S₀).P.hG (o.Dy y).U⟩ σ (bStarO (S₀).seqDom n) μ) μ := by
  obtain ⟨Mc, M₁, a₉, H, h1, h2, h3, h4⟩ := hw.gap
  have hWp : IsWalkSupport (S₀).seqDom n 𝒲.𝔫.mw 𝒲.𝔫.F.RW (S₀).seqDom.collarDomain (ℓn).toDomainSeq.toSeqDom.pairSupport := DomainSeq.Support.isWalkSupport_pairSupport (D := (ℓn).toDomainSeq) hk.le ba.nums.block_act
  have hWs : IsWalkSupport (S₀).seqDom n 𝒲.𝔫.mw 𝒲.𝔫.F.RW (S₀).seqDom.collarDomain (Site.cast eN '' ((fieldStep h.split.reference ω₀.1).W.sites : Set (Site C.size))) :=
    ⟨fun x v hv hx => DomainSeq.Support.pairSupport_subset (o.hst ω₀).near (hWp.near_domain x v hv hx), fun j h1 h2 x v hv hx => DomainSeq.Support.pairSupport_subset (o.hst ω₀).near (hWp.near_layer j h1 h2 x v hv hx)⟩
  have hU : ∀ μ x, (o.Dy y).U μ x ∈ G.carrier := (o.Dy y).U_G
  have k := H.background_lower (hG := (S₀).P.hG) (S := (S₀).seqDom) (n := n) 𝒲.L_eq (hj := ba.hj) le_rfl ((o.geo ω₀).step.empty _ (Nat.lt_succ_self _)) h2 h1 (hmw := ba.hmw) (hC := ba.hC) ba.A hWs h4
    ⟨hU, ((o.geo ω₀).withBg (o.Dy y) (o.small y)).field_bounds⟩ (o.Dy y).U_outside h3 Φ.c.hr.pos (fun W hW hW' => Φ.c.hr.smul_logM_mem_lie hW hW')
    (𝒲.rM_eq.trans (congrArg (fun q : ℕ => Φ.c.r / (16 * (q : ℝ))) (SequenceAverages.L_eq (S := (S₀).seqDom)))).le hσ.st.1 hσ.st.2.1 hσ.st.2.2 hμ
  rw [pt_bgW (T := ba.walk) (S₀).P.hG hU] at k
  exact k

variable (hQ : ∀ y ∈ Q, ∀ᵐ Ain, (y, Ain) ∉ badInner f h.split.reference Ω R Λ)

include hQ in
/-- **The weight of a component at a good field is at least `½γ₀ ∑_b |A(b)|²`** (Core, `lem:component-weight`(i)). -/
theorem weight_lower (hw : RegionWeightNums 𝒲 n ba.u) (y : goodFields f h.split.reference Ω R Λ t' Q)
    {σ : CoordSetting G (r0 (hS (S₀).seqDom) 𝒲.𝔫.rM) (hS (S₀).seqDom) (S₀).seqDom.mT (S₀).seqDom.k n}
    (hσ : ∀ Sb ⊆ bStarO (S₀).seqDom n, ba.A.Bg Sb ⟨(o.Dy y).U, 0, 0, _root_.CoreLean.current (aC ba.walk) (S₀).P.hG (o.Dy y).U⟩ σ)
    (A : (Label.StepChoice.ofCascade (ℓ := t.label) Ω R Λ).outerBonds Λ → GaugeGroup.LieSpace Φ.c.historyTests.cubeTest.hG) (X : Finset (C.pi (n + 1) (ℓn).ord_le).Idx) :
    1 / 2 * 𝒲.gap * outerMass T Ω R Λ X A ≤
      compWeightForm ba.A ba.γr_nonneg ba.innerSet_subset ba.u.m X (t.stepTermToBlock Φ.c f T Ω R Λ y.1) (stepTermFibre y.1) (stepTermVout y.1) A := by
  have hu := ba.nums
  have hL49 : 49 ≤ C.L := by rw [𝒲.L_eq]; exact 𝒲.L49
  obtain ⟨c5', B2', m₁, c₀, C₀, -, H, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9⟩ := hw.hold
  have hcurr : 0 ≤ min (1 / (48 * Real.sqrt N)) (min (𝒲.𝔫.F.cGam' / (8 * (C.L : ℝ) ^ 4)) (𝒲.𝔫.γ / (64 * (C.L : ℝ) ^ 6 * (1 + 2560 * N)))) :=
    le_min (by positivity) (le_min (div_nonneg hu.cGam'_pos.le (by positivity)) (div_nonneg hu.γ_pos.le (by positivity)))
  have hmT : 2 ≤ C.mT := by
    by_contra h1
    have h4 : C.L ^ C.mT ≤ C.L := (Nat.pow_le_pow_right C.L_pos (by omega)).trans_eq (pow_one _)
    have h5 := 𝒲.wide
    have h6 : C.L ≤ C.L ^ C.eM := Nat.le_self_pow (by have := hu.mw_lt; omega) _
    omega
  have h1 : 10 * (S₀).seqDom.L ^ (S₀).seqDom.mM < (S₀).seqDom.L ^ (S₀).seqDom.mT := 𝒲.wide
  have k := H.lower (T := T) (Ω := Ω) (R := R) (Λ := Λ) hmT n0 h1 (hj := ba.hj) (hmw := ba.hmw) (hC := ba.hC) ba.A n1 hu.cGam'_pos hu.cGam'_le hu.cGam_le hu.cE_le hu.ccube_le
    hu.γ_pos hu.β_pos (hu.β_le.trans_lt hu.βd_lt) (α := ba.u.t₀) hu.parts.t₀_pos n2 n3 n4 n5 n6 n7 ba.γr_nonneg ba.innerSet_subset h.split.reference (φ := stepTermFibre y.1) (v := stepTermVout y.1) (w := stepTermW y.1) y.2.2.1.1
    (B := 𝒲.B) 𝒲.fieldClose (hyp_fieldStep (h := h) y) (Fb := (fieldStep h.split.reference y.1).supportBackground) (fun μ x hx hx' => (fieldStep h.split.reference y.1).supportBackground_apply hx hx') h.newΛ_eq h.Λ_sub_shrink (m := ba.u.m) hu.m_le
    (o.regular_outerRegion (h := h) hQ hw y) (o.isAxialGauge_supportBackground (h := h) y) (σ := σ)
    (by have k := hσ _ ba.innerSet_subset; rw [o.Dy_U y] at k; exact k) (by have k := hσ _ subset_rfl; rw [o.Dy_U y] at k; exact k) 𝒲.gap_pos.le
    (fun μ hμ => by have k := o.gamma_lower (h := h) hw y (hσ _ subset_rfl) hμ; rw [o.Dy_U y] at k; exact k) hu.q_le hu.q_le_m le_rfl
    (ActNums.gapCondition 𝒲.L_eq rfl (stayCost_nonneg n9 hu.parts.t₀_pos.le hcurr) hu.q_ge hw.cut n8) A X
  exact k

end RegionObjs

end Notation

end CoreLean.WilsonLoop

end

end
