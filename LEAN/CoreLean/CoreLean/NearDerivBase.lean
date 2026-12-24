module

public import CoreLean.NearRemainderProof

@[expose] public section

/-! # `prop:near-derivatives`: the objects of a union of cubes

BALABAN_CORE.tex (`7b1bc7ee4571`), `prop:near-derivatives` (l. 8476–8487): for a union `Z` of cubes of `π_n` and
`j ⩽ n`, the minimal sequence of `Z` of the order `j` (`derivedSeq`, reblocked to `M₁`: `zoneT`), its inner domain
`zoneΩ`, the trivial configuration `zoneOne` with its data `zoneV0`, a chart of `thm:background-field`(iii) at the
trivial pair (`ZoneChart`, the fields of `NearChart` with `□₀` replaced by `Z`), the field `𝓗(B'')` (`zoneH`) and the
configuration `e^{ia₀𝓗(B'')}` (`zoneE`). For `Z = □₀` these are the objects of `def:near-data` (`NearChart.toZone`).
* `zoneT`, `zoneΩ`, `zoneOne`, `zoneV0`, `ZoneChart`, `zoneH`, `zoneE`, `NearChart.toZone`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceOperators LatticePaths PairConcrete RetainedVariational StepCubes
  WalkLocal SequenceIndex RetainedGauge MultiscaleAverages BlockFormDirichlet

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

variable (S : SeqDom) {hG : G.LieInput}

/-- The minimal sequence of `Z` of the order `j`, reblocked to `M₁`. -/
abbrev zoneT (Q : PairSetting hG S) (Z : Set (Tor (ellT S.L S.mT))) (j : ℕ) (hj : j ≤ S.k) : SeqDom :=
  derivedReblock S hG Q.P Q.mc j hj Q.mc_le Q.m₁_le (Z)

/-- Its inner domain. -/
abbrev zoneΩ (Q : PairSetting hG S) (Z : Set (Tor (ellT S.L S.mT))) (j : ℕ) (hj : j ≤ S.k) :
    Set (Tor (ellT S.L S.mT)) :=
  retainedSupportInner (derivedSeq S hG Q.P Q.mc j hj Q.mc_le (Z)) Q.P.m₁ Q.P.R₁ (Z)

/-- The trivial configuration on the bonds of `Z`, in the units of `T_j`. -/
def zoneOne (Q : PairSetting hG S) (Z : Set (Tor (ellT S.L S.mT))) (j : ℕ) (hj : j ≤ S.k) :
    SupportedConfig (zoneT S Q Z j hj) (SeqDom.ef (zoneT S Q Z j hj) ⁻¹' Z) N :=
  restrictSupport (zoneT S Q Z j hj) (SeqDom.ef (zoneT S Q Z j hj) ⁻¹' Z) (fun _ _ => 1)

/-- The data of the trivial configuration. -/
abbrev zoneV0 (Q : PairSetting hG S) (Z : Set (Tor (ellT S.L S.mT))) (j : ℕ) (hj : j ≤ S.k) :
    LBond (zoneT S Q Z j hj) → Matˣ :=
  supportData hG (derivedSeq S hG Q.P Q.mc j hj Q.mc_le (Z)) Q.P Q.m₁_le (Z)
    (zoneOne S Q Z j hj)

/-- **A chart of `thm:background-field`(iii)** for the minimal sequence of `Z` of the order `j`, at the trivial
pair, with the constant `ε = a^v_1'/C'_d` (`cubeEps`). -/
structure ZoneChart (Q : PairSetting hG S) (Z : Set (Tor (ellT S.L S.mT))) (j : ℕ) (hj : j ≤ S.k) where
  hΩ : (zoneT S Q Z j hj).IsWide (zoneΩ S Q Z j hj)
  D : Form1 N (SequenceAverages.N0 (zoneT S Q Z j hj)) →
    retainedLayerBonds (zoneT S Q Z j hj) (zoneΩ S Q Z j hj) → Mat
  F₀ : lieForms (n := SequenceAverages.N0 (zoneT S Q Z j hj)) hG → Form1 N (SequenceAverages.N0 (zoneT S Q Z j hj))
  move : RetainedSupportMovedMinimiserAt (S := zoneT S Q Z j hj) hG
    (SeqDom.ef (zoneT S Q Z j hj) ⁻¹' Z) (zoneΩ S Q Z j hj) hΩ
    (supportedConfigValue (zoneT S Q Z j hj) (SeqDom.ef (zoneT S Q Z j hj) ⁻¹' Z)
      (zoneOne S Q Z j hj))
    (zoneV0 S Q Z j hj) D F₀ (Q.P.C_d * cubeEps S Q) Q.P.aV0 Q.P.Cmm
  inner : RetainedSupportedInnerBackgroundAt (S := zoneT S Q Z j hj) hG (zoneΩ S Q Z j hj)
    (supportedConfigValue (zoneT S Q Z j hj) (SeqDom.ef (zoneT S Q Z j hj) ⁻¹' Z)
      (zoneOne S Q Z j hj))
    (zoneV0 S Q Z j hj) D F₀ (Q.P.C_d * cubeEps S Q) Q.P.δ Q.P.βb Q.P.B₆ Q.P.B₆'
  cont : RetainedSupportMovedBackgroundContinuationAt (S := zoneT S Q Z j hj) hG
    (SeqDom.ef (zoneT S Q Z j hj) ⁻¹' Z) (zoneΩ S Q Z j hj) hΩ
    (supportedConfigValue (zoneT S Q Z j hj) (SeqDom.ef (zoneT S Q Z j hj) ⁻¹' Z)
      (zoneOne S Q Z j hj))
    (zoneV0 S Q Z j hj) D F₀ (cubeEps S Q) Q.P.aV0 Q.P.C_d Q.P.C_d'
  cov : RetainedSupportInnerCovariance hG (zoneT S Q Z j hj) (zoneΩ S Q Z j hj)
    (supportedConfigValue (zoneT S Q Z j hj) (SeqDom.ef (zoneT S Q Z j hj) ⁻¹' Z)
      (zoneOne S Q Z j hj))
    (zoneV0 S Q Z j hj) D F₀ (Q.P.C_d * cubeEps S Q)

variable {S}

/-- **`𝓗(B'')`**, the field of the chart at the data `B''`. -/
def zoneH {Q : PairSetting hG S} {Z : Set (Tor (ellT S.L S.mT))} {j : ℕ} {hj : j ≤ S.k}
    (c : ZoneChart S Q Z j hj) (B : LBond (zoneT S Q Z j hj) → Mat) :
    Form1 N (SequenceAverages.N0 (zoneT S Q Z j hj)) :=
  retainedSupportMovedForm hG (SeqDom.ef (zoneT S Q Z j hj) ⁻¹' Z) (zoneΩ S Q Z j hj) c.hΩ
    (supportedConfigValue (zoneT S Q Z j hj) (SeqDom.ef (zoneT S Q Z j hj) ⁻¹' Z)
      (zoneOne S Q Z j hj))
    (zoneV0 S Q Z j hj) c.D c.F₀ B

/-- **`e^{ia₀𝓗(B'')}`.** -/
def zoneE {Q : PairSetting hG S} {Z : Set (Tor (ellT S.L S.mT))} {j : ℕ} {hj : j ≤ S.k}
    (c : ZoneChart S Q Z j hj) (B : LBond (zoneT S Q Z j hj) → Mat) : Config N (SequenceAverages.N0 S) :=
  AverageHolo.moveC (supportedConfigValue (zoneT S Q Z j hj) (SeqDom.ef (zoneT S Q Z j hj) ⁻¹' Z)
    (zoneOne S Q Z j hj)) (aC (zoneT S Q Z j hj) • zoneH c B)


/-- A chart of `□₀` is a chart of `Z = □₀`. -/
def NearChart.toZone {Q : PairSetting hG S} {n : ℕ} {k : Fin 4 → Fin (stepQ S n)} {j : ℕ} {hj : j ≤ S.k}
    (c : NearChart S Q n k j hj) : ZoneChart S Q (cube0 S n k) j hj :=
  ⟨c.hΩ, c.D, c.F₀, c.move, c.inner, c.cont, c.cov⟩

theorem NearChart.zoneE_toZone {Q : PairSetting hG S} {n : ℕ} {k : Fin 4 → Fin (stepQ S n)} {j : ℕ}
    {hj : j ≤ S.k} (c : NearChart S Q n k j hj) (B : LBond (nearT S Q n k j hj) → Mat) :
    zoneE (S := S) c.toZone B = nearE (S := S) c B := rfl

end RetainedSmallField
end CoreLean

end
