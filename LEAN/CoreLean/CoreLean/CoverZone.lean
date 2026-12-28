module

public import CoreLean.ZoneIso
public import CoreLean.CoverPull
public import CoreLean.CoverSetting
public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
public import Mathlib.MeasureTheory.Integral.TorusIntegral

@[expose] public section

/-! # The sequences of the polarisation on a covering torus

BALABAN_CORE.tex (`7b1bc7ee4571`), proof of `lem:polarisation-covering`: "The configuration `U_j(e^{iB}) ∘ p` has the
data `e^{iB ∘ p}`, since an average at a bond depends on the field in the blocks of the ends of the bond only
(Lemma `lem:average`(ii)), so that the averages commute with `p`".

For a covering `S'` of `S` (`IsCover`) the periods of the sites of every level divide each other (`coverDvd`), the side
of `𝕋'` is a multiple of that of `𝕋` (`coverMul`), and the covering map sends the points of the level `j` of `𝕋'` to
those of `𝕋` (`levelPoint_cover`). The bonds of the layer `T^{(j)}` of the polarisation on `𝕋'` cover those on `𝕋`
(`coverBond`), and the data of a pulled-back configuration are the pulled-back data (`layerData_pullC`,
`critical_regular_averaging_periodic_pullback`).
* `coverDvd`, `coverMul`, `levelPoint_cover`, `coverBond`, `coverBond_zoneBond`, `layerData_zoneBond`,
  `layerData_pullC`. -/

open Set

noncomputable section

namespace CoreLean
namespace Cover

open Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge MultiscaleAverages RetainedVariational
  RetainedSmallField

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

variable {S S' : SeqDom} {d : ℕ}

lemma coverDvd (hc : IsCover S S' d) (j : ℕ) : nn (hS S) S.mT S.k j ∣ nn (hS S') S'.mT S'.k j := by
  have e : hS S' = hS S := by unfold hS; rw [hc.hL]
  rw [e, hc.hk, hc.hmT]
  exact nn_dvd (Nat.le_add_right _ _) j

lemma coverMul (hc : IsCover S S' d) : ellT S'.L S'.mT ∈ AddSubgroup.zmultiples (ellT S.L S.mT) := by
  refine ⟨((S.L ^ d : ℕ) : ℤ), ?_⟩
  show ((S.L ^ d : ℕ) : ℤ) • ellT S.L S.mT = ellT S'.L S'.mT
  rw [hc.hL, hc.hmT, zsmul_eq_mul]
  unfold ellT
  push_cast
  ring

/-- **The covering map on the points of the level `j`.** -/
lemma levelPoint_cover (hc : IsCover S S' d) {j : ℕ} (y : Site (nn (hS S') S'.mT S'.k j)) :
    torCovT (coverMul hc) (levelPoint S' j y) =
      levelPoint S j (criticalRegularPeriodReduction (coverDvd hc j) y) := by
  obtain ⟨L', h1, h2, k', mT', h3, mM', h4, R', h5, Ω', h6, h7, h8, h9, h10⟩ := S'
  obtain ⟨hL, hk, hmM, hmT⟩ := hc
  simp only at hL hk hmT
  subst hL hk hmT
  unfold levelPoint
  exact torCovT_emb S.Lpos (by
    show nn (hS S) S.mT S.k j = 2 * S.L ^ (S.mT + (S.k - j))
    simp only [nn, ← SequenceAverages.L_eq]) _ _ y

local notation "logUnit" => fun W : (Matrix (Fin N) (Fin N) ℂ)ˣ => LogM (W : Matrix (Fin N) (Fin N) ℂ)

variable {hG : G.LieInput} (Q : PairSetting hG S) (Q' : PairSetting hG S') {j : ℕ} (hj : j ≤ S.k) (hj' : j ≤ S'.k)

/-- **The covering of the bonds of the layer**: `⟨y', y' + e_κ⟩ ↦ ⟨py', py' + e_κ⟩`. -/
def coverBond (hc : IsCover S S' d) (c' : LBond (zoneT S' Q' univ j hj')) : LBond (zoneT S Q univ j hj) :=
  zoneBond S Q hj (criticalRegularPeriodReduction (coverDvd hc j) (crd S' j c'.1.2.1)) c'.1.2.2

lemma coverBond_zoneBond (hc : IsCover S S' d) (y : Site (nn (hS S') S'.mT S'.k j)) (κ : Fin 4) :
    coverBond Q Q' hj hj' hc (zoneBond S' Q' hj' y κ) =
      zoneBond S Q hj (criticalRegularPeriodReduction (coverDvd hc j) y) κ := by
  unfold coverBond
  show zoneBond S Q hj (criticalRegularPeriodReduction (coverDvd hc j) (crd S' j (levelPoint S' j y))) κ = _
  rw [RetainedInteriorStraddling.levelCoordinates S' hj']

/-- The data at a bond of the layer are the average of the level `j` at the site of the bond. -/
lemma layerData_zoneBond (U : Config N (SequenceAverages.N0 S)) (y : Site (nn (hS S) S.mT S.k j)) (κ : Fin 4) :
    layerData (zoneT S Q univ j hj) U (zoneBond S Q hj y κ) = Mpow (hS S) S.mT S.k (fun _ => True) logUnit U j κ y := by
  show Mpow (hS S) S.mT S.k (fun _ => True) logUnit U j κ (crd S j (levelPoint S j y)) = _
  rw [RetainedInteriorStraddling.levelCoordinates S hj]

/-- **The data of the pull-back are the pulled-back data.** -/
lemma layerData_pullC (hc : IsCover S S' d) (U : Config N (SequenceAverages.N0 S))
    (y : Site (nn (hS S') S'.mT S'.k j)) (κ : Fin 4) :
    layerData (zoneT S' Q' univ j hj') (pullC (coverDvd hc 0) U) (zoneBond S' Q' hj' y κ) =
      layerData (zoneT S Q univ j hj) U (zoneBond S Q hj (criticalRegularPeriodReduction (coverDvd hc j) y) κ) := by
  rw [layerData_zoneBond Q hj]
  show Mpow (hS S') S'.mT S'.k (fun _ => True) logUnit (pullC (coverDvd hc 0) U) j κ
    (crd S' j (levelPoint S' j y)) = _
  rw [RetainedInteriorStraddling.levelCoordinates S' hj']
  obtain ⟨L', h1, h2, k', mT', h3, mM', h4, R', h5, Ω', h6, h7, h8, h9, h10⟩ := S'
  obtain ⟨hL, hk, hmM, hmT⟩ := hc
  simp only at hL hk hmT
  subst hL hk hmT
  exact ((critical_regular_averaging_periodic_pullback (hS S) (Nat.le_add_right S.mT d) S.k U 0 j hj κ y).1).symm

end Cover
end CoreLean

end
