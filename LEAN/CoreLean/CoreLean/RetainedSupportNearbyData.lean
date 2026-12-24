module

public import CoreLean.RetainedNearbyCriticalDataChart
public import CoreLean.RetainedSupportSetting
public import CoreLean.CubeGaugeArith

@[expose] public section

/-! The real nearby-data chart reads only the rows of a supported reference. -/

namespace CoreLean.RetainedVariational

open Lattices SeqDom SequenceAverages SequenceIndex MultiscaleAverages RetainedGauge WalkLocal
  LatticePaths LatticeKappa PairConcrete BlockFormDirichlet LayerBump RelativeAverage SFBounds
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine[" S "]" => Site (SequenceAverages.N0 S)
local notation "Cfg[" S "]" => Config N (SequenceAverages.N0 S)
local notation "Torus[" S "]" => Tor (ellT (SeqDom.L S) (SeqDom.mT S))

private theorem support_nearby_row (S : SeqDom) (V V₀ : LBond S → Matˣ) (c : LBond S)
    {δ rG : ℝ} (hδ : 0 ≤ δ) (hrG : rG ≤ 1 / 4) (hV : V c ∈ G.carrier) (hV₀ : V₀ c ∈ G.carrier)
    (hData : ‖((V c * (V₀ c)⁻¹ : Matˣ) : Mat) - 1‖ ≤ δ)
    (hSmall : (96 * Real.pi * S.L + 1) * δ ≤ rG)
    (hFactors : ∀ side : Bool,
      let p := if side then S.bend c.scale c.val.2.1 c.val.2.2 else c.val.2.1
      constraintFactor S .mean V V₀ c.scale p ∈ G.carrier ∧
      ‖(constraintFactor S .mean V V₀ c.scale p : Mat) - 1‖ ≤ 48 * Real.pi * S.L * δ ∧
      principalConstraintFactor S V₀ V c.scale p = constraintFactor S .mean V V₀ c.scale p)
    (hLog : ∀ W : Matˣ, W ∈ G.carrier → ∀ r : ℝ, ‖(W : Mat) - 1‖ ≤ r → r ≤ rG →
      (1 / Complex.I) • LogM (W : Mat) ∈ G.lie ∧ ‖(1 / Complex.I) • LogM (W : Mat)‖ ≤ Real.pi / 2 * r) :
    spectrum ℂ (constraintQuotientWithFactor S (principalConstraintFactor S V₀) V V₀ c : Mat) ⊆ Complex.slitPlane ∧
    ‖(c.ac : ℂ) • principalConstraintField S V V₀ c‖ ≤ 480 * (S.L : ℝ) * δ ∧
    principalConstraintField S V V₀ c = constraintField S .mean V V₀ c ∧
    expU (LogM (constraintDataQuotient S V V₀ c : Mat)) = constraintDataQuotient S V V₀ c ∧
    constraintField S .mean V V₀ c ∈ G.lie := by
  classical
  let p := c.val.2.1
  let q := S.bend c.scale p c.val.2.2
  let Q := constraintDataQuotient S V V₀ c
  obtain ⟨hp, hpNorm, hpEq⟩ := hFactors false
  obtain ⟨hq, hqNorm, hqEq⟩ := hFactors true
  have hBoundFactors (y : Torus[S]) (hy : y ∈ ({p, q} : Finset (Torus[S]))) :
      constraintFactor S .mean V V₀ c.scale y ∈ G.carrier ∧
      ‖(constraintFactor S .mean V V₀ c.scale y : Mat) - 1‖ ≤ 48 * Real.pi * S.L * δ := by
    have hy' : y = p ∨ y = q := by simpa only [Finset.mem_insert, Finset.mem_singleton] using hy
    rcases hy' with rfl | rfl
    · exact ⟨hp, hpNorm⟩
    · exact ⟨hq, hqNorm⟩
  obtain ⟨hNear, hNorm⟩ := constraintField_bound_of_endpointFactors S G V V₀ c hδ hV hV₀ hData hBoundFactors
    hSmall (fun W hW r h₁ h₂ => (hLog W hW r h₁ h₂).2)
  have hNear' : ‖(Q : Mat) - 1‖ < 1 := hNear.trans_lt (hrG.trans_lt (by norm_num))
  have hEqQ : constraintQuotientWithFactor S (principalConstraintFactor S V₀) V V₀ c = Q := by
    unfold constraintQuotientWithFactor Q constraintDataQuotient
    exact congrArg₂ (fun u v => u⁻¹ * V c * v * (V₀ c)⁻¹) hpEq hqEq
  have hPrincipal := principalConstraintField_eq_on_chart S V V₀ c hpEq hqEq hNear'
  have hQReal : Q ∈ G.carrier := G.carrier.mul_mem
    (G.carrier.mul_mem (G.carrier.mul_mem (G.carrier.inv_mem hp) hV) hq) (G.carrier.inv_mem hV₀)
  have hSlit := Logarithm.principalLog_domain_of_norm_lt_one hNear'
  refine ⟨hEqQ.symm ▸ hSlit, hPrincipal.symm ▸ hNorm, hPrincipal, ?_, ?_⟩
  · apply Units.ext
    rw [expU_val, ← Logarithm.principalLog_eq_LogM hNear']
    exact Logarithm.exp_principalLog hSlit
  · have hLie := (hLog Q hQReal rG hNear le_rfl).1
    have hScale : (((c.ac⁻¹ : ℝ) : ℂ) * (1 / Complex.I)) = (Complex.I * (c.ac : ℂ))⁻¹ := by
      rw [Complex.ofReal_inv, one_div, mul_inv_rev]
    have h := G.smul_mem_lie hLie c.ac⁻¹
    rw [smul_smul, hScale] at h
    exact h

/-- Small physical row ratios at a real reference yield the actual
principal constraint, its real series value and its weighted layer bound. -/
theorem retained_nearby_critical_chart_of_row_plaquettes (G : GaugeGroup N) (hGc : IsClosed G.mats)
    (h : ℕ) (hh : 1 ≤ h) :
    ∃ cRef cData : ℝ, 0 < cRef ∧ 0 < cData ∧
    ∀ S : SeqDom, hS S = h → (∀ l, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l) →
    2 * S.L ≤ S.R * S.L ^ S.mM → ∀ (U : Cfg[S]) (V : LBond S → Matˣ) (α δ : ℝ),
    0 ≤ α → α ≤ cRef → 0 ≤ δ → δ ≤ cData → IsGField G U → LayerConstraintRowPlaquettes S U α →
    (∀ c, V c ∈ G.carrier) →
    (∀ c, ‖((layerData S U c * (V c)⁻¹ : Matˣ) : Mat) - 1‖ ≤ δ) →
    let V₀ := layerData S U
    (∀ c, ‖((V c * (V₀ c)⁻¹ : Matˣ) : Mat) - 1‖ ≤ δ) ∧
    RetainedNearbyConstraintDefined S V V₀ ∧
    nearbyCriticalLayerNorm S (principalConstraintField S V V₀) ≤ 480 * (S.L : ℝ) * δ ∧
    principalConstraintField S V V₀ = constraintField S .mean V V₀ ∧
    (∀ c, expU (LogM (constraintDataQuotient S V V₀ c : Mat)) = constraintDataQuotient S V V₀ c) ∧
    ∀ c, constraintField S .mean V V₀ c ∈ G.lie := by
  obtain ⟨c, rG, hc, _, hrG, hLog, hFactors⟩ := retained_layerConstraintFactors_of_row_plaquettes G hGc h hh
  let cData := min (c / 2) (1 / 2)
  refine ⟨c, cData, hc, lt_min (half_pos hc) (by norm_num), ?_⟩
  intro S hS hSize hRM U V α δ hα hαc hδ hδc hU hP hV hRev V₀
  have hδHalf : δ ≤ 1 / 2 := hδc.trans (min_le_right _ _)
  have hδ₂ : 2 * δ ≤ c := by linarith only [hδc.trans (min_le_left (c / 2) (1 / 2))]
  have hCoarse (b : LBond S) : ‖((V b * (V₀ b)⁻¹ : Matˣ) : Mat) - 1‖ ≤ 2 * δ := by
    let Q := V₀ b * (V b)⁻¹
    have hNear : ‖(Q : Mat) - 1‖ ≤ 1 / 2 := (hRev b).trans hδHalf
    have hb := (CubeGaugeArith.norm_inv_sub_one_le (Q : Mat) hNear).2.2
    rw [Ring.inverse_unit] at hb
    rw [show V b * (V₀ b)⁻¹ = Q⁻¹ from by simp only [Q, _root_.mul_inv_rev, inv_inv]]
    exact hb.trans (mul_le_mul_of_nonneg_left (hRev b) (by norm_num))
  obtain ⟨_, hCoarseFactors⟩ := hFactors S hS hSize hRM U V α (2 * δ) hα hαc (by positivity)
    hδ₂ hU hP hV (fun b _ _ => hCoarse b)
  have hV₀ (b : LBond S) : V₀ b ∈ G.carrier := (hCoarseFactors b).1
  have hForward (b : LBond S) : ‖((V b * (V₀ b)⁻¹ : Matˣ) : Mat) - 1‖ ≤ δ := by
    let Q := V b * (V₀ b)⁻¹
    have hUQ : IsU Q := G.unitary _ (G.carrier.mul_mem (hV b) (G.carrier.inv_mem (hV₀ b)))
    rw [← norm_inv_sub_one' hUQ, show Q⁻¹ = V₀ b * (V b)⁻¹ from by simp only [Q, _root_.mul_inv_rev, inv_inv]]
    exact hRev b
  obtain ⟨hSmall, hExact⟩ := hFactors S hS hSize hRM U V α δ hα hαc hδ (by linarith) hU hP hV (fun b _ _ => hForward b)
  have hAt (b : LBond S) := support_nearby_row S V V₀ b hδ hrG (hV b) (hV₀ b) (hForward b) hSmall (hExact b).2 hLog
  refine ⟨hForward, fun b => (hAt b).1, ?_, funext fun b => (hAt b).2.2.1,
    fun b => (hAt b).2.2.2.1, fun b => (hAt b).2.2.2.2⟩
  unfold nearbyCriticalLayerNorm
  apply Real.sSup_le _ (by positivity)
  rintro z ⟨b, rfl⟩
  have hb := (hAt b).2.1
  rwa [norm_smul, Complex.norm_real, Real.norm_of_nonneg b.ac_pos.le] at hb

/-- A supported regular reference supplies every positive-row plaquette
of the constraint chart. No exterior regularity enters this assertion. -/
theorem retained_support_nearby_chart_row_plaquettes (hG : G.LieInput) (S : SeqDom)
    (W : Set (Fine[S])) (hW : SupportCollar S W) (hRM : 2 * S.L ≤ S.R * S.L ^ S.mM)
    (U : Cfg[S]) (α : ℝ) (hReg : RetainedBaseFieldBounds hG W U α) : LayerConstraintRowPlaquettes S U α := by
  intro c hc i k x _ hP
  have hRow := support_positive_row S hW hRM c hc
  have hAt (z : Fine[S]) (hz : z ∈ (S.ef ⁻¹' S.Ω (c.scale - 1)) ∩ Xc S c.scale (initialFine S c) c.val.2.2) :
      z ∈ W ∩ S.toDomSeq.Ω (c.scale - 1) :=
    ⟨support_row_inside S hW hRM c hRow hz.2, S.mem_toDomSeq_Ω.mpr hz.1⟩
  exact (hReg (c.scale - 1) ((Nat.sub_le _ _).trans c.property.1)).1 i k x
    ⟨hAt _ hP.1, hAt _ hP.2.1, hAt _ hP.2.2.1, hAt _ hP.2.2.2⟩

/-- The data read from a small supported field are group-valued, including
the scale-zero rows of an arbitrary group-valued continuation. -/
theorem retained_support_layerData_mem (hG : G.LieInput) (hGc : IsClosed G.mats)
    (L : ℕ) (hL : 3 ≤ L) :
    ∃ c : ℝ, 0 < c ∧ ∀ S : SeqDom, S.L = L →
      (∀ j < S.k, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k j) →
      2 * S.L ≤ S.R * S.L ^ S.mM → ∀ W : Set (Fine[S]), SupportCollar S W →
      ∀ (U : Cfg[S]) (α : ℝ), 0 ≤ α → (S.L : ℝ)^2 * α ≤ c →
      IsGField G U → RetainedBaseFieldBounds hG W U α →
      ∀ b : LBond S, layerData S U b ∈ G.carrier := by
  let h := (L - 1) / 2
  have hh : 1 ≤ h := by dsimp only [h]; omega
  obtain ⟨c,hc,hChart⟩ := retained_layerConstraintChart_of_positive_row_plaquettes G hGc h hh
  refine ⟨c,hc,?_⟩
  intro S hSL hSize hRM W hW U α hα hαc hU hReg b
  let t := c / (2 * (S.L : ℝ))
  have hLpos : 0 < (S.L : ℝ) := by exact_mod_cast S.Lpos
  have ht : 0 < t := div_pos hc (by positivity)
  have hLt : (S.L : ℝ) * t ≤ c := by
    have he : (S.L : ℝ) * t = c / 2 := by
      dsimp only [t]
      field_simp
    rw [he]
    exact half_le_self hc.le
  have hS : hS S = h := by simp only [hS,hSL,h]
  have hRow := retained_support_nearby_chart_row_plaquettes hG S W hW hRM U α hReg
  obtain ⟨basePoint,hPoint,hLevels⟩ := hChart S hS hSize hRM U α t hα hαc hU ht.le hLt 0
    (fun i x => by simpa only [Pi.zero_apply,norm_zero,mul_zero] using ht) b (hRow b)
  exact layerData_mem_of_chart S G hGc U hU b basePoint _ _ _ hPoint hLevels

end

end CoreLean.RetainedVariational
