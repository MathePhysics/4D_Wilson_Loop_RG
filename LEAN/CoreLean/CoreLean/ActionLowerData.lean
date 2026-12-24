module

public import CoreLean.ActionZoneAxial
public import CoreLean.ZoneSelf
public import CoreLean.ZoneIso

@[expose] public section

/-! # The data of the configuration of the chart as relative averages

BALABAN_CORE.tex (`7b1bc7ee4571`), proof of `lem:action-coefficient`(i), the lower bound: "we differentiate
`M^j(e^{ia₀Y(tB)}) = e^{itB}` at `t = 0`".

The configuration `C(B) = E(B)^{u(B)}` of the chart is in the axial gauge of `id` and has the data `e^{iB}`
(`RetainedSupportMovedMinimiserAt`). Near `id` it is the moved trivial configuration `e^{iB₀}` with
`B₀ = i⁻¹Log C(B)`; its transports are trivial below the level `j` (`zone_axial_trans`), so its averages are the
exponentials of the relative averages and `B^{(j)}(B₀)(c) = i⁻¹Log e^{iB(c)}` at every bond `c` of the layer
(`zone_lower_data`; `Bseq_eq_log`).
* `zoneC`, `zoneC_eq_moveC`, `zone_lower_data`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex MultiscaleAverages RelativeAverage RetainedGauge PairConcrete
  SequenceOperators LatticePaths RetainedVariational WalkLocal

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

variable (S : SeqDom) {hG : G.LieInput} (Q : PairSetting hG S) {j : ℕ} (hj : j ≤ S.k)

/-- The configuration `C(B) = E(B)^{u(B)}` of the chart. -/
def zoneC (c : ZoneChart S Q univ j hj) (B : LBond (zoneT S Q univ j hj) → Mat) :
    Config N (SequenceAverages.N0 (zoneT S Q univ j hj)) :=
  (zoneEc c B).gauge (zoneU S Q hj c B)

/-- Its logarithm `B₀ = i⁻¹Log C(B)`. -/
def zoneB0 (c : ZoneChart S Q univ j hj) (B : LBond (zoneT S Q univ j hj) → Mat) :
    Form1 N (SequenceAverages.N0 (zoneT S Q univ j hj)) :=
  fun μ x => (1 / Complex.I) • LogM ((zoneC S Q hj c B μ x : Matˣ) : Mat)

lemma zoneC_eq_moveC (c : ZoneChart S Q univ j hj) (B : LBond (zoneT S Q univ j hj) → Mat)
    (hC : ∀ μ x, ‖((zoneC S Q hj c B μ x : Matˣ) : Mat) - 1‖ < 1) :
    zoneC S Q hj c B = AverageHolo.moveC oneC (zoneB0 S Q hj c B) := by
  funext μ x
  ext1
  simp only [AverageHolo.moveC, zoneB0, oneC, mul_one, expU_val, smul_smul, one_div,
    mul_inv_cancel₀ Complex.I_ne_zero, one_smul]
  rw [exp_LogM (hC μ x)]

lemma zone_bond_scale (cb : LBond (zoneT S Q univ j hj)) : cb.val.1 = j := by
  have := congrArg (fun c : LBond (zoneT S Q univ j hj) => c.val.1) (eq_zoneBond S Q hj cb)
  exact this

/-- **The relative averages of the logarithm of the configuration of the chart** (see the module documentation). -/
theorem zone_lower_data (c : ZoneChart S Q univ j hj) (hj1 : 1 ≤ j) {B : LBond (zoneT S Q univ j hj) → Mat}
    (hBr : ‖B‖ < Q.P.C_d * cubeEps S Q) (hBl : ∀ cb, B cb ∈ G.lieC)
    (hC : ∀ μ x, ‖((zoneC S Q hj c B μ x : Matˣ) : Mat) - 1‖ < 1)
    (hM : ∀ l < j, ∀ (κ : Fin 4)
      (z : Site (nn (hS (zoneT S Q univ j hj)) (zoneT S Q univ j hj).mT (zoneT S Q univ j hj).k (l + 1))),
      ‖((Mpow (hS (zoneT S Q univ j hj)) (zoneT S Q univ j hj).mT (zoneT S Q univ j hj).k (fun _ => True)
        (fun W => LogM (W : Mat)) (zoneC S Q hj c B) (l + 1) κ z : Matˣ) : Mat) - 1‖ < 1)
    (cb : LBond (zoneT S Q univ j hj)) :
    Bseq (hS (zoneT S Q univ j hj)) (zoneT S Q univ j hj).mT (zoneT S Q univ j hj).k (fun _ => True)
        (fun W => LogM (W : Mat)) oneC (zoneB0 S Q hj c B) cb.val.1 cb.val.2.2
        (crd (zoneT S Q univ j hj) cb.val.1 cb.val.2.1) =
      (1 / Complex.I) • LogM (NormedSpace.exp (Complex.I • B cb)) := by
  obtain ⟨-, -, hAll⟩ := c.move
  have hB := hAll B hBr hBl
  have hAx := hB.2.2.2.2.2.2.1
  have hdata := hB.2.2.2.2.2.2.2.1
  have hAx0 : InAxialGauge (zoneT S Q univ j hj) .mean
      (supportedConfigValue (zoneT S Q univ j hj) ((zoneT S Q univ j hj).ef ⁻¹' univ) (zoneOne S Q univ j hj))
      ((zoneEc c B).gauge (zoneU S Q hj c B)) := hAx
  erw [zoneOne_value S Q univ hj] at hAx0
  have hAx' : InAxialGauge (zoneT S Q univ j hj) .mean oneC (zoneC S Q hj c B) := hAx0
  have hmv := zoneC_eq_moveC S Q hj c B hC
  have hax := zone_axial_trans S Q hj (zoneC S Q hj c B) hAx'
  rw [hmv] at hax hM
  have hsc := zone_bond_scale S Q hj cb
  obtain ⟨l, hl⟩ : ∃ l, j = l + 1 := ⟨j - 1, by omega⟩
  have hlog := ActionAxial.Bseq_eq_log (hS (zoneT S Q univ j hj)) (zoneT S Q univ j hj).mT (zoneT S Q univ j hj).k
    (zoneB0 S Q hj c B) j hj hax hM l (by omega) cb.val.2.2
  rw [← hmv] at hlog
  have key : ∀ i (hi : i = l + 1) (y : Tor (ellT S.L S.mT)),
      Bseq (hS (zoneT S Q univ j hj)) (zoneT S Q univ j hj).mT (zoneT S Q univ j hj).k (fun _ => True)
        (fun W => LogM (W : Mat)) oneC (zoneB0 S Q hj c B) i cb.val.2.2 (crd (zoneT S Q univ j hj) i y) =
      (1 / Complex.I) • LogM ((Mpow (hS (zoneT S Q univ j hj)) (zoneT S Q univ j hj).mT (zoneT S Q univ j hj).k
        (fun _ => True) (fun W => LogM (W : Mat)) (zoneC S Q hj c B) i cb.val.2.2
        (crd (zoneT S Q univ j hj) i y) : Matˣ) : Mat) := by
    intro i hi y; subst hi; exact hlog _
  rw [key cb.val.1 (hsc.trans hl) cb.val.2.1]
  -- the average at the layer is the datum
  have hd := hdata cb (retainedLayerBonds_univ _ cb)
  have hdat : layerData (zoneT S Q univ j hj) (zoneC S Q hj c B) cb = expU (Complex.I • B cb) := by
    refine hd.trans ?_
    simp [retainedBackgroundMovedData, zoneV0_one]
  have h2 : ((layerData (zoneT S Q univ j hj) (zoneC S Q hj c B) cb : Matˣ) : Mat) =
      ((Mpow (hS (zoneT S Q univ j hj)) (zoneT S Q univ j hj).mT (zoneT S Q univ j hj).k (fun _ => True)
        (fun W => LogM (W : Mat)) (zoneC S Q hj c B) cb.val.1 cb.val.2.2
        (crd (zoneT S Q univ j hj) cb.val.1 cb.val.2.1) : Matˣ) : Mat) := rfl
  rw [← h2, hdat, expU_val]

end RetainedSmallField
end CoreLean

end
