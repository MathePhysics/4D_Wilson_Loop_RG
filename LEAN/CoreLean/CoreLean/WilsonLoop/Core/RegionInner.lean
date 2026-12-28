module

public import CoreLean.WilsonLoop.Core.RegionPart
public import CoreLean.WilsonLoop.Core.StepInnerValueOfPot

@[expose] public section

/-!
# The potentials of the inner integral of a region

* `RegionObjs.outerArgs`, `RegionObjs.outerField_mem`: the outer field of a good field, with its bound `y₀`.
* `RegionObjs.isPot_background`: the form and the bounds of the potentials of the exponent at the background of a good field, for two pairs of constants.
* `RegionObjs.isInnerPot`: the potentials with the terms of the tail are data of the inner integral.
* `RegionObjs.shiftBd`: the bound of the shifted potentials.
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

variable (hQ : ∀ y ∈ Q, ∀ᵐ Ain, (y, Ain) ∉ badInner f h.split.reference Ω R Λ) (y : goodFields f h.split.reference Ω R Λ t' Q)

include hQ o in
/-- The outer variable and the boundary field of a good field are the arguments of its outer field. -/
theorem outerArgs : (fieldStep h.split.reference y.1).OuterArgs Λ ba.hmw ba.hC (Fin.last n) (Fl y) (hb y) (stepTermAout y.1) := by
  have hg : (fieldStep h.split.reference y.1).g = Φ.s.g n := h.g_eq
  have hu := ba.nums
  have hbr : 0 < Φ.c.boundaryFieldRadius (n + 1) := (𝒲.pn.field_mem (n + 1) (Nat.succ_pos n) hk).1
  exact (fieldStep h.split.reference y.1).outerArgs_of (stepTermAout y.1) (F := cutForms (n + 1) (t.stepFluct Φ.c f T Ω R Λ y.1))
    (hf := (t.formation.step hk (.ofCascade Ω R Λ) T.hLR).boundaryFields Φ.c.boundaryParams (fieldStep h.split.reference y.1).background) (i := Fin.last n)
    ((cutForms_of_le le_rfl).trans (stepFluct_self y.1)) (Label.Formation.boundaryFields_step_self t.formation hk (.ofCascade Ω R Λ) T.hLR (fieldStep h.split.reference y.1).background)
    (h.covariant_mem hQ y ht) (hg.symm ▸ (𝒲.split n hk).hyp.g_pos) (fun u => hg.symm ▸ (h.outer_le y u).1)
    fun b => ((h.boundaryField_lt hQ y ht b).trans (by linarith only [hbr])).trans hu.parts.δ_lt

include hQ o in
/-- **The outer field of a good field** is a real field on the outer bonds below the threshold `y₀`. -/
theorem outerField_mem : Ao y ∈ SmallFd G (bStarO (S₀).seqDom n \ (S₀).innerSet Λ) ba.u.y₀ := by
  have hg : (fieldStep h.split.reference y.1).g = Φ.s.g n := h.g_eq
  have hu := ba.nums
  have hg0 := (𝒲.split n hk).hyp.g_pos
  have hbr : 0 < Φ.c.boundaryFieldRadius (n + 1) := (𝒲.pn.field_mem (n + 1) (Nat.succ_pos n) hk).1
  refine (o.outerArgs (h := h) hQ y).outerField_mem_smallFd (fun u => (h.outer_le y u).2) (fun b => (h.boundaryField_lt hQ y ht b).le) hu.parts.y_pos ?_
  have h1 : 0 < Φ.K₂ * 𝗍 := mul_pos hu.K₂_pos hu.parts.E_pos
  have h2 : 0 < (Φ.s.g n)⁻¹ * Φ.c.boundaryFieldRadius (n + 1) := mul_pos (inv_pos.2 hg0) hbr
  have h3 : 0 < ba.u.θ * (Φ.K₂ * 𝗍 + 10 * ((Φ.s.g n)⁻¹ * Φ.c.boundaryFieldRadius (n + 1))) := mul_pos hu.parts.θ_pos (by linarith only [h1, h2])
  rw [hu.y₀_eq, hg]
  linarith only [h2, h3]

variable (i : o.Inner) (hba : ba.IsGood) (hcb : ∀ j < n, |(D.coupling j ^ 2)⁻¹ - (D.coupling (j + 1) ^ 2)⁻¹| ≤ b)

include hQ hba hcb in
/-- **The potentials of the exponent at the background of a good field** have the form and the bounds of the data of the inner integral. -/
theorem isPot_background {Pr : Type*} [NormedAddCommGroup Pr] [NormedSpace ℂ Pr] (𝓛 : Set Pr) {E₁ ε : ℝ} (hE₁ : 1 ≤ E₁)
    (hε : 𝒲.𝔫.C₁₀ * ((8 / 3 + 2 * Φ.K₂) * Φ.s.ϑ n) * ((C.L : ℝ) ^ C.eM) ^ 𝒲.𝔫.q ≤ ε)
    (hEε : 𝒲.E₁ * outerPotentialConst (𝒲.𝔫.withThreshold ((8 / 3 + 2 * Φ.K₂) * Φ.s.ϑ n)) ((C.L : ℝ) ^ C.eM) (5 / 3 * 𝗍) ba.u.y₀ ≤ E₁ * ε) :
    IsPot G ba.Λ' ((S₀).innerSet Λ) 𝓛 Φ.c.κ E₁ (ε + (𝒲.𝔫.C₁₀ * 𝒲.E₁ * ((8 / 3 + 2 * Φ.K₂) * Φ.s.ϑ n) * ((𝒲.R₀.L : ℝ) ^ C.eM) ^ 𝒲.𝔫.q + ba.u.τ) / E₁) (5 / 3 * 𝗍)
      fun Y _ B => o.Vb y Y (B + Ao y) + o.Vr i y Y (B + Ao y) := by
  have hu := ba.nums
  have hg : o.𝒞.g = Φ.s.g n := o.𝒞_g
  have hL : 49 ≤ C.L := 𝒲.L_eq ▸ 𝒲.L49
  have hiS := HistoryTests.BoundaryChangeStep.innerSet_eq (S := S₀) ba.mem_Λ'
  have kb := o.stepBg (h := h) hQ hba Finset.univ
  have kP := (o.stepParts (h := h) hba hcb Finset.univ).1
  have hM1 : 1 ≤ C.eM := Nat.one_le_iff_ne_zero.2 (Nat.ne_zero_of_lt hu.mw_lt)
  have hM6 : (6 : ℝ) ≤ (C.L : ℝ) ^ C.eM := by
    have h1 : C.L ≤ C.L ^ C.eM := Nat.le_self_pow (Nat.ne_zero_of_lt hu.mw_lt) _
    exact_mod_cast (by omega : 6 ≤ C.L ^ C.eM)
  have h3L : 3 * C.L ≤ C.L ^ 𝒲.𝔫.mw := by
    have h1 : C.L * C.L ≤ C.L ^ 𝒲.𝔫.mw := by rw [← pow_two]; exact Nat.pow_le_pow_right C.L_pos (le_trans (by norm_num) hu.mw_ge)
    exact (Nat.mul_le_mul_right C.L (le_trans (by norm_num) hL)).trans h1
  have hlev : ∀ l, 4 * hS (S₀).seqDom + 4 ≤ nn (hS (S₀).seqDom) (S₀).seqDom.mT (S₀).seqDom.k l := fun l => by
    have h1 : 2 * hS (S₀).seqDom + 1 = C.L := (SequenceAverages.L_eq (S₀).seqDom).symm
    have h2 : C.L ^ C.mT ≤ C.L ^ ((S₀).seqDom.mT + ((S₀).seqDom.k - l)) := Nat.pow_le_pow_right C.L_pos (Nat.le_add_right _ _)
    have h3 := 𝒲.wide
    have h4 : C.L ≤ C.L ^ C.eM := Nat.le_self_pow (Nat.ne_zero_of_lt hu.mw_lt) _
    unfold nn
    rw [h1]
    omega
  have hAo := o.outerField_mem (h := h) hQ y
  rw [hiS] at hAo
  -- an open set of arguments near the background
  obtain ⟨O₁, hO₁, hO₁o, hz⟩ := eventually_nhds_iff.1 (kb.rep y).near
  have hκ1 : 1 ≤ Φ.c.κ := le_trans (by unfold kappaL; norm_num) hu.κ_kappaL
  have k := HistoryTests.BoundaryChangeStep.densityPot_isPot (S := fieldStep h.split.reference ω₀.1) (𝒱 := 𝒲.potO hk) kP 𝒲.classes.complex hM1 hκ1 hu.E₁_ge hu.parts.t₀_pos hu.parts.n'_pos hu.parts.γ₀_pos hu.parts.cly hu.C₁₀_pos
    hu.parts.εf_pos ba.gset_Λ₀ hM6 ba.Λ'_subset ba.innerSet_subset (mul_pos (by norm_num) i.t_pos) hu.parts.y_pos hu.τ_nonneg (Fl y) (t.pending (t.stepTermBase Φ.c f T Ω R Λ y.1)) (kb.rep y).base hO₁o (by rw [hg]; exact hO₁)
    hE₁ hε hEε
  refine k.of_point hz 𝓛 fun Y hY B hB => ?_
  have hm : WalkFamilies.Meets ba.Λ₀ Y := ⟨hY.1, hY.2.mono (Set.inter_subset_inter_right _ ((gset_subset_iff ba.hj).2 ba.Λ'_subset))⟩
  have hB' : B ∈ SmallFd G (WalkFamilies.S₀ (S₀).seqDom n (innerBonds ((o.hst ω₀).toStepGeometry 𝒲.L_eq o.Qp o.hQp o.OD o.hNt) ba.Λ') Y) (5 / 3 * 𝗍) := by
    rw [hiS] at hB
    exact hB
  have e := HistoryTests.BoundaryChangeStep.densityPot_ofBackground (S := fieldStep h.split.reference ω₀.1) (S' := fieldStep h.split.reference y.1) (o.hst ω₀) 𝒲.L_eq o.Qp o.hQp o.OD o.hNt (𝒲.potO hk) o.𝒞 o.O Λ ba.Λ₀ Finset.univ ht.isTerm ba.fifteen_le ba.eleven_le ba.hΩ ba.lam ba.Ωb
    (o.small y) (i.O y) (Λ' := ba.Λ') (Y := Y) (B := B) (Fl := Fl y) (p := t.pending (t.stepTermBase Φ.c f T Ω R Λ y.1)) (o.outerArgs (h := h) hQ y) ((h.g_eq : (fieldStep h.split.reference y.1).g = Φ.s.g n).trans hg.symm) h3L
    (by norm_num : 8 ≤ 27) hlev (o.args y) ba.gset_Λ₀ (Finset.subset_univ _) hu.parts.εf_pos (tin := 5 / 3 * 𝗍) (by rw [hg]; exact hu.parts.in_le) (by rw [hg]; exact hu.parts.out_le) hAo hB'
  rw [RepArgs.ofCoords_coords (kb.rep y).forms.1 (kb.rep y).forms.2 (kb.rep y).field_mem]
  exact e.trans (congrArg₂ (fun a b : ℂ => a + b) (ite_eq_left hm) rfl)

include hQ hba hcb in
/-- **The potentials with the terms of the tail are data of the inner integral**, for every good field. -/
theorem isInnerPot (hi : o.IsGoodInner i) : o.IsInnerPot i y := by
  have hu := ba.nums
  have hκ1 : kappaL ≤ Φ.c.κ := hu.κ_kappaL
  have hκM := hu.κM
  have h15 : (32768 : ℝ) ≤ Φ.c.κ := le_trans (by unfold kappaL; norm_num) hκ1
  obtain ⟨I, -, -⟩ := hu.parts.inner (S := (S₀).seqDom) (T := ba.walk) (Dd := ba.u.Dd) (rr := ba.u.rr) rfl rfl rfl rfl hu.Dd_ge hu.rr_ge
  exact (hi.sys y).isPot ba.γr_nonneg ba.innerSet_subset I.CA_ge
    (o.isPot_background (h := h) hQ y i hba hcb (i.𝓛 y) hu.E₁_ge (by unfold outerPotentialConst; exact le_mul_of_one_le_right (mul_nonneg (mul_nonneg hu.C₁₀_pos.le hu.parts.εf_pos.le) (by positivity)) (le_add_of_nonneg_right (mul_nonneg (mul_nonneg (by positivity) hu.parts.y_pos.le) (add_nonneg (mul_nonneg (by norm_num) i.t_pos.le) hu.parts.y_pos.le)))) le_rfl)
    (by linarith only [h15]) (le_trans (by linarith only [h15]) hκM) hu.E₁_ge i.t_pos.le (by have := mul_pos hu.K₂_pos hu.parts.E_pos; linarith only [this])

include hQ hba hcb in
/-- **The bound of the shifted potentials** (`FluctData.ShiftBd`): the form has a smaller constant than the remainder. -/
theorem shiftBd (hi : o.IsGoodInner i) (hP : o.IsInnerPot i y) {μ : Fd N (S₀).seqDom n} (h1 : ∀ ν x, μ ν x ∈ G.lie) (h2 : ∀ ν x, ‖μ ν x‖ ≤ 1 / 3 * 𝗍) :
    (potData i.t_pos hP).ShiftBd μ ba.u.ε' := by
  have hu := ba.nums
  have hκM := hu.κM
  have h15 : (32768 : ℝ) ≤ Φ.c.κ := le_trans (by unfold kappaL; norm_num) hu.κ_kappaL
  have hM6 : (6 : ℝ) ≤ (C.L : ℝ) ^ C.eM := by
    have h1 : C.L ≤ C.L ^ C.eM := Nat.le_self_pow (Nat.ne_zero_of_lt hu.mw_lt) _
    have h2 : 49 ≤ C.L := 𝒲.L_eq ▸ 𝒲.L49
    exact_mod_cast (by omega : 6 ≤ C.L ^ C.eM)
  have hT : 0 ≤ 2 * Φ.K₂ * 𝗍 + 1 := by have := mul_pos hu.K₂_pos hu.parts.E_pos; linarith only [this]
  obtain ⟨I, ⟨E₁, k1, k2, k3, k4, k5⟩, -⟩ := hu.parts.inner (S := (S₀).seqDom) (T := ba.walk) (Dd := ba.u.Dd) (rr := ba.u.rr) rfl rfl rfl rfl hu.Dd_ge hu.rr_ge
  have hL : (𝒲.R₀.L : ℝ) = C.L := by rw [𝒲.L_eq]
  have hpot := (hi.sys y).isPot ba.γr_nonneg ba.innerSet_subset I.CA_ge (o.isPot_background (h := h) hQ y i hba hcb (i.𝓛 y) k1 le_rfl k2) (by linarith only [h15]) (le_trans (by linarith only [h15]) hκM) k1 i.t_pos.le hT
  rw [hL] at hpot
  exact FluctData.shiftBd_of_isPot Φ.c.hG _ hpot (Nat.le_of_succ_le ba.hj) hM6 (by linarith only [h15])
    (add_nonneg k3 (ba.A.tailEps_nonneg ba.γr_nonneg ba.innerSet_subset (by positivity) i.t_pos.le hT)) k4 k5 h1 h2

end RegionObjs

end Notation

end CoreLean.WilsonLoop

end
