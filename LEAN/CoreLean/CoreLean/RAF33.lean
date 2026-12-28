module

public import CoreLean.RAF32
public import CoreLean.SupportedOrbit

@[expose] public section

/-! # `prop:action-fluctuation`, RAF33: the minimal configurations for the moved data, on a support

Proof of `prop:action-fluctuation`, *the minimiser*: by the orbit clause of `thm:minimiser` on the support, a minimal
configuration for the data `V_o` and a critical configuration of the same fibre which is regular with `a^v_0` are gauge
transforms of each other on the support, so that they have the same action there (`lem:action`(ii)).
* `supported_orbit_of_critical`. -/

namespace CoreLean
namespace RetainedUnit

open Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge RetainedVariational
open MultiscaleAverages LatticePaths WalkLocal BlockFormDirichlet PairConcrete
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ}
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- The restriction of a gauge transform is the gauge transform of the restriction. -/
private theorem gauge_restrict (S : SeqDom) (W : Set (Site (SequenceAverages.N0 S)))
    (F : Config N (SequenceAverages.N0 S)) (u : Site (SequenceAverages.N0 S) → GLN) :
    gaugeSupportedConfig S W u (restrictSupport S W F) = restrictSupport S W (F.gauge u) := by
  funext b
  simp only [gaugeSupportedConfig, restrictSupport, Config.gauge]
  rw [support_config_value_on S W F _ _ b.property]

/-- The principal admissible transformation of an old sequence does not depend on the block size. -/
theorem principalAdmissibleTransformation_reblock (S : SeqDom) (n m : ℕ) (hm : m ≤ S.mM) (hC : RetainedBaseCells S m) (t : TransportRule)
    (U₀ W : Config N (SequenceAverages.N0 S)) :
    principalAdmissibleTransformation (oldSeq (retainedBaseReblock S m hm hC) n) t U₀ W =
      principalAdmissibleTransformation (oldSeq S n) t U₀ W := by
  funext x
  have h : determiningBlockOfFine (oldSeq (retainedBaseReblock S m hm hC) n) x = determiningBlockOfFine (oldSeq S n) x :=
    determiningBlockOfFine_eq (oldSeq (retainedBaseReblock S m hm hC) n) x _ (mem_determiningBlockOfFine (oldSeq S n) x)
  change admissibleBlockRepresentativeWith (oldSeq (retainedBaseReblock S m hm hC) n) t
    (fun V : GLN => Logarithm.principalLog (V : Mat)) U₀ W
    (determiningBlockOfFine (oldSeq (retainedBaseReblock S m hm hC) n) x) 0 x = _
  rw [h]
  -- the factors of the levels, by induction
  have hF : ∀ j, admissibleFactorDataWith (oldSeq (retainedBaseReblock S m hm hC) n) t
      (fun V : GLN => Logarithm.principalLog (V : Mat)) U₀ W j =
        admissibleFactorDataWith (oldSeq S n) t (fun V : GLN => Logarithm.principalLog (V : Mat)) U₀ W j := by
    intro j
    induction j with
    | zero => rfl
    | succ j ih =>
      exact congrArg (fun q : Config N (nn (hS S) S.mT S.k j) × (Site (nn (hS S) S.mT S.k j) → GLN) =>
        ((Mcfg (hS S) S.mT S.k (fun _ => True) (fun V : GLN => LogM (V : Mat)) j q.1).gauge
            (fun y => (admissibleStepFactorWith (oldSeq S n) t (fun V : GLN => Logarithm.principalLog (V : Mat)) U₀ j q.1 y)⁻¹),
          fun y => q.2 (up (hS S) S.mT S.k j y) *
            admissibleStepFactorWith (oldSeq S n) t (fun V : GLN => Logarithm.principalLog (V : Mat)) U₀ j q.1 y)) ih
  unfold admissibleBlockRepresentativeWith
  rw [hF]
  rfl

/-- **A minimal configuration on the support is a gauge transform of the critical configuration `F^u` of the same fibre**;
it has the action of `F` on the support, is critical there, and is regular with `B₃ε`. -/
theorem supported_orbit_of_critical [NeZero N] {G : GaugeGroup N} {hG : G.LieInput}
    (hComplex : G.carrier ≤ G.complexified) {S : SeqDom} {Wt : Set (Tor (ellT S.L S.mT))}
    {aV0 B₃ ε : ℝ} {V : LBond S → GLN}
    (hO : RetainedSupportedMinimalOrbitAt hG S (S.ef ⁻¹' Wt) V aV0 (B₃ * ε))
    (hW : SupportCollar S (S.ef ⁻¹' Wt)) (hRM : 2 * S.L ≤ S.R * S.L ^ S.mM)
    {F : Config N (SequenceAverages.N0 S)} (hF : LatticeKappa.IsGField G F)
    (hFr : RetainedBaseFieldBounds (S := S) hG (S.ef ⁻¹' Wt) F aV0)
    {u : Site (SequenceAverages.N0 S) → GLN} (hu : ∀ x, u x ∈ G.carrier) (hData : layerData S (F.gauge u) = V)
    (hFc : SupportedCriticalField S hG (S.ef ⁻¹' Wt) (gaugeSupportedConfig S (S.ef ⁻¹' Wt) u
      (restrictSupport S (S.ef ⁻¹' Wt) F)))
    {U₀ : Config N (SequenceAverages.N0 S)}
    (hAx : ∀ X : Config N (SequenceAverages.N0 S), InAxialGauge S .mean U₀ X →
      (∃ v : Site (SequenceAverages.N0 S) → GLN, (∀ x, v x ∈ G.carrier) ∧ RetainedAxialRepresentative.FixesDetermining S v ∧
        gaugeSupportedConfig S (S.ef ⁻¹' Wt) v (restrictSupport S (S.ef ⁻¹' Wt) (F.gauge u)) =
          restrictSupport S (S.ef ⁻¹' Wt) X) →
      restrictSupport S (S.ef ⁻¹' Wt) X = restrictSupport S (S.ef ⁻¹' Wt) (F.gauge u))
    {Un : Config N (SequenceAverages.N0 S)}
    (hUn : SupportedMinimalField S hG (S.ef ⁻¹' Wt) aV0 V (restrictSupport S (S.ef ⁻¹' Wt) Un)) :
    actionOn S (S.ef ⁻¹' Wt) Un = actionOn S (S.ef ⁻¹' Wt) F ∧
    (∃ w : Site (SequenceAverages.N0 S) → GLN, (∀ x, w x ∈ G.carrier) ∧ (InAxialGauge S .mean U₀ Un → w = u) ∧
      restrictSupport S (S.ef ⁻¹' Wt) Un = restrictSupport S (S.ef ⁻¹' Wt) (F.gauge w)) ∧
    SupportedCriticalField S hG (S.ef ⁻¹' Wt) (restrictSupport S (S.ef ⁻¹' Wt) Un) ∧
    SupportedRegularField S hG (S.ef ⁻¹' Wt) (restrictSupport S (S.ef ⁻¹' Wt) Un) (B₃ * ε) := by
  obtain ⟨U₁, hR₁, -, hiff, hMC⟩ := hO
  have hUnc := hMC _ hUn
  obtain ⟨u₂, hu₂, hD₂, e₂⟩ := (hiff _).1 ⟨hUn.1, hUn.2.1, hUnc⟩
  -- the critical configuration `F^u` lies in the fibre and in the regular set
  have hXG : LatticeKappa.IsGField G (F.gauge u) := fun μ x =>
    G.carrier.mul_mem (G.carrier.mul_mem (hu _) (hF μ x)) (G.carrier.inv_mem (hu _))
  have hXr : SupportedRegularField S hG (S.ef ⁻¹' Wt) (restrictSupport S (S.ef ⁻¹' Wt) (F.gauge u)) aV0 :=
    retained_supported_regular_of_base_bounds hG S _ _ hXG
      (retained_plaquette_gauge_neighbourhood hG hComplex _ F u hu hFr)
  have hXf : restrictSupport S (S.ef ⁻¹' Wt) (F.gauge u) ∈ SupportedDataFibre S (S.ef ⁻¹' Wt) V := fun c hc =>
    (supportSetting_restricted_data S _ hW hRM (F.gauge u) c hc).trans (congrFun hData c)
  rw [gauge_restrict] at hFc
  obtain ⟨u₁, hu₁, hD₁, e₁⟩ := (hiff _).1 ⟨hXf, hXr, hFc⟩
  -- the minimal configuration as a gauge transform of `F`
  have e : restrictSupport S (S.ef ⁻¹' Wt) Un = restrictSupport S (S.ef ⁻¹' Wt) (F.gauge (u₂ * u₁⁻¹ * u)) := by
    rw [e₂, ← gauge_restrict, ← gaugeSupportedConfig_gaugeSupportedConfig, gauge_restrict S _ F u, e₁,
      gaugeSupportedConfig_gaugeSupportedConfig, inv_mul_cancel_right]
  have hw : ∃ w : Site (SequenceAverages.N0 S) → GLN, (∀ x, w x ∈ G.carrier) ∧ (InAxialGauge S .mean U₀ Un → w = u) ∧
      restrictSupport S (S.ef ⁻¹' Wt) Un = restrictSupport S (S.ef ⁻¹' Wt) (F.gauge w) := by
    by_cases hA : InAxialGauge S .mean U₀ Un
    · refine ⟨u, hu, fun _ => rfl, hAx Un hA ⟨u₂ * u₁⁻¹, fun x => G.carrier.mul_mem (hu₂ x) (G.carrier.inv_mem (hu₁ x)),
        fun p => ?_, ?_⟩⟩
      · rw [Pi.mul_apply, Pi.inv_apply, hD₂ p, hD₁ p, inv_one, one_mul]
      · rw [e₂, e₁, gaugeSupportedConfig_gaugeSupportedConfig, inv_mul_cancel_right]
    · exact ⟨_, fun x => G.carrier.mul_mem (G.carrier.mul_mem (hu₂ x) (G.carrier.inv_mem (hu₁ x))) (hu x),
        fun h => absurd h hA, e⟩
  refine ⟨?_, hw, hUnc, ?_⟩
  · rw [actionOn_congr S e, actionOn_gauge]
  · have hU₁G := supportedConfigValue_isGField S G _ U₁ hR₁.1
    have h := retained_supported_regular_of_base_bounds hG S (S.ef ⁻¹' Wt) ((supportedConfigValue S _ U₁).gauge u₂)
      (fun μ x => G.carrier.mul_mem (G.carrier.mul_mem (hu₂ _) (hU₁G μ x)) (G.carrier.inv_mem (hu₂ _)))
      (retained_plaquette_gauge_neighbourhood hG hComplex _ _ u₂ hu₂ hR₁.2)
    rwa [← gauge_restrict, support_config_restrict, ← e₂] at h

end

end RetainedUnit
end CoreLean
