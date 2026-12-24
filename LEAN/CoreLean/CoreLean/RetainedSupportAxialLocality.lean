module

public import CoreLean.RetainedSupportOrbit

@[expose] public section

/-! The common axial gauge for supported fields and their continuations. -/

namespace CoreLean.RetainedVariational

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators RetainedGauge
  RetainedAxialRepresentative RetainedAdmissiblePair MultiscaleAverages
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {S : SeqDom}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Cfg" => Config N (SequenceAverages.N0 S)

/-- The axial gauge of a field relative to its base reads only bonds of
the support, since each positive determining block lies inside it. -/
theorem retained_support_axial_congr (W : Set Fine) (hW : SupportCollar S W)
    (hRM : 2 * S.L ≤ S.R * S.L ^ S.mM) (U U' V V' : Cfg)
    (hU : restrictSupport S W U = restrictSupport S W U')
    (hV : restrictSupport S W V = restrictSupport S W V')
    (hAx : InAxialGauge S .mean U V) : InAxialGauge S .mean U' V' := by
  intro p j hj z hz x
  have hLocal {F F' : Cfg} (hF : restrictSupport S W F = restrictSupport S W F') :
      AgreesOnDeterminingBlock S p 0 F F' := by
    intro i y hy _
    have hb : y ∈ bondsOf W i := by
      by_contra hn
      have hZero := (support_off_bond_determining_zero S hW hRM i y hn).1
      have hp := determiningBlockOfFine_eq S y p hy
      rw [hp] at hZero
      omega
    exact congrFun hF ⟨(i, y), hb⟩
  have hSize (k : ℕ) (hk : k < p.val.1) : 4 * hS S + 2 ≤ nn (hS S) S.mT S.k k :=
    (by omega : 4 * hS S + 2 ≤ 4 * hS S + 4).trans
      (RetainedInteriorAveragesStep.level_size S (hk.trans_le p.property.1))
  have hBase := averaged_transport_congr_on_determining_block S .mean p hSize (hLocal hU) hj z hz x
  have hMoved := averaged_transport_congr_on_determining_block S .mean p hSize (hLocal hV) hj z hz x
  exact hMoved.symm.trans ((hAx p j hj z hz x).trans hBase)

/-- The supported orbit has at most one real minimiser in a prescribed
axial gauge, including when the fields are presented by continuations. -/
theorem RetainedSupportedMinimalOrbitAt.axial_minimum_unique {hG : G.LieInput}
    (W : Set Fine) (hW : SupportCollar S W)
    (hRM : 2 * S.L ≤ S.R * S.L ^ S.mM) {V : LBond S → Matˣ} {aV0 α : ℝ}
    (hOrbit : RetainedSupportedMinimalOrbitAt hG S W V aV0 α)
    (U₀ U₁ U₂ : Cfg) (hChart₀ : AxialTransportData G S .mean U₀)
    (hChart₁ : AxialTransportData G S .mean (supportedConfigValue S W (restrictSupport S W U₁)))
    (h₁ : SupportedMinimalField S hG W aV0 V (restrictSupport S W U₁))
    (h₂ : SupportedMinimalField S hG W aV0 V (restrictSupport S W U₂))
    (hAx₁ : InAxialGauge S .mean U₀ U₁) (hAx₂ : InAxialGauge S .mean U₀ U₂) :
    restrictSupport S W U₁ = restrictSupport S W U₂ := by
  let X₁ := restrictSupport S W U₁
  let X₂ := restrictSupport S W U₂
  obtain ⟨X, _, _, hRep, hCrit⟩ := hOrbit
  obtain ⟨u₁, hu₁, hFix₁, he₁⟩ := (hRep X₁).mp ⟨h₁.1, h₁.2.1, hCrit X₁ h₁⟩
  obtain ⟨u₂, hu₂, hFix₂, he₂⟩ := (hRep X₂).mp ⟨h₂.1, h₂.2.1, hCrit X₂ h₂⟩
  let u (x : Fine) := u₂ x * (u₁ x)⁻¹
  have hu (x : Fine) : u x ∈ G.carrier := G.carrier.mul_mem (hu₂ x) (G.carrier.inv_mem (hu₁ x))
  have hFix : FixesDetermining S u := by
    intro p
    simp only [u, hFix₂ p, hFix₁ p, inv_one, mul_one]
  have hEq : gaugeSupportedConfig S W u X₁ = X₂ := by
    funext b
    rw [he₁, he₂]
    let F := supportedConfigValue S W X
    change ((supportedConfigValue S W (restrictSupport S W (F.gauge u₁))).gauge u) b.val.1 b.val.2 =
      (F.gauge u₂) b.val.1 b.val.2
    simp only [Config.gauge]
    rw [show supportedConfigValue S W (restrictSupport S W (F.gauge u₁)) b.val.1 b.val.2 =
      (F.gauge u₁) b.val.1 b.val.2 from support_config_value_on S W _ _ _ b.property]
    simp only [Config.gauge, u, mul_inv_rev, inv_inv]
    group
  have hAx₁' := retained_support_axial_congr W hW hRM U₀ U₀ U₁ (supportedConfigValue S W X₁)
    rfl (support_config_restrict S W X₁).symm hAx₁
  have hAx₂' := retained_support_axial_congr W hW hRM U₀ U₀ U₂ (supportedConfigValue S W X₂)
    rfl (support_config_restrict S W X₂).symm hAx₂
  exact (retained_support_axial_unique S W hW hRM U₀ X₁ X₂ u hu hFix hEq
    hChart₀ hChart₁ hAx₁' hAx₂').symm

end

end CoreLean.RetainedVariational
