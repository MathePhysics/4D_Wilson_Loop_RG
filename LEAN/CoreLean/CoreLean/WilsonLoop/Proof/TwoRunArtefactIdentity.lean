module

public import CoreLean.PhiBox
public import CoreLean.WilsonLoop.Core.ArtefactIncrementSums
public import CoreLean.WilsonLoop.Core.TwoRunFields
import CoreLean.WilsonLoop.Core.ArtefactIncrementBound
import CoreLean.WilsonLoop.Core.ParameterFieldLipschitz
import CoreLean.WilsonLoop.Core.TwoRunOperatorDefects
import CoreLean.WilsonLoop.Lattice.WeightedActionActionW

/-!
# The weighted actions of two runs and the increment of the artefact

In the proof of Supplement `prop:two-run-remainder`(ii) the change of the weighted action of run A
at the averaged field `Y(𝓗^B)`, minus that of run B at `𝓗^B`, is the increment of the localised
blocking artefact from `U^B` to `e^{ia₋₁𝓗^B}U^B`. The identity holds for every weight supported
near `Z^B(σ)`.

## Main statements

* `DirectAction.phiBox_eq_weightedPlaquetteSum`: the change of a weighted action as a weighted sum
  over the plaquettes.
* `SeqDom.IsLocalShift.phiBox_sub_eq_artefact_increment`: the identity for any configuration and
  form with the moved-average identity on the boundary of each supported coarse plaquette.
* `TwoRunStep.mem_enlargement_zB_of_dist`: the enlargement of `Z^B(σ)` contains the closed ball
  of radius `4La_n` around each of its points.
* `TwoRunStep.mem_enlargement_zB_of_dinf_le`: the sites within `8a₀` of a site at the distance at
  most `a_n / 2` from `Z^B(σ)` lie in this enlargement.
* `TwoRunStep.mem_enlargement_of_dinf_le_of_near_zB`, `TwoRunStep.mem_Y_of_dinf_le_of_near_zB`:
  the sites within `8a₀` of the support of the weight lie in this enlargement, and those within
  `4a₀` in `Y`.
* `TwoRunStep.phiBox_sub_eq_artefact_increment`: the identity at `𝓗^B` and `Y(𝓗^B)`, given the
  moved-average identity at the bonds whose box lies in `Y`.
* `TwoRunStep.HasCloseFields.phiBox_sub_eq_artefact_increment`: the same from `HasCloseFields`.

## Implementation notes

The weight is an arbitrary real function with support within `a_n / 2` of `Z^B(σ)`. It may vanish
identically, and no bound or regularity of it is used. Of the conclusions of
`prop:two-run-parameter-fields` only the moved-average identity is assumed in the main theorem. It
is used at the four bonds of each supported plaquette of run A.

## References

* Supplement `def:two-run-step`, `lem:moved-average`(i), `eq:moved-average-field`,
  `prop:two-run-parameter-fields`, `eq:localised-artefact`, `lem:artefact-increment`,
  `prop:two-run-remainder`(ii).
-/

public section

noncomputable section

namespace CoreLean

open Lattices SeqDom SequenceAverages MultiscaleAverages LatticePaths RegularAverages WilsonLoop
  RetainedUnit

/-! ### The identity for a local shift -/

/-- The change `Φ(X) = A(w, e^{iηX}U) - A(w, U)` of the weighted action is the weighted sum of the
changes of the plaquette terms (Supplement `lem:artefact-increment`). -/
theorem DirectAction.phiBox_eq_weightedPlaquetteSum {N n : ℕ} [NeZero n] (w : Site n → ℝ)
    (U : Config N n) (η : ℝ) (X : Form1 N n) :
    phiBox w U η X = weightedPlaquetteSum w (actionTerm (expMul (η : ℂ) X U) - actionTerm U) := by
  simp only [phiBox, actionW_eq_weightedAction, weightedPlaquetteSum_sub,
    weightedPlaquetteSum_actionTerm]

/-- **The change of the two weighted actions is the increment of the artefact** (Supplement
`prop:two-run-remainder`(ii), `eq:localised-artefact`), for arbitrary weights `w'` and `w` of the
coarse and the fine lattice. The identity of `lem:moved-average`(i) is assumed at the four bonds
of each coarse plaquette whose first corner has a nonzero weight. -/
theorem Lattices.SeqDom.IsLocalShift.phiBox_sub_eq_artefact_increment {N : ℕ}
    {G : GaugeGroup N} {A : SeqDom} (sh : A.IsLocalShift)
    {U : Config N (SequenceAverages.N0 sh.fine)} {X : Form1 N (SequenceAverages.N0 sh.fine)}
    {t C₂ C₃ : ℝ} (w' : Site (SequenceAverages.N0 A) → ℝ)
    (w : Site (SequenceAverages.N0 sh.fine) → ℝ)
    (H : ∀ y : Site (nn (hS A) A.mT (A.k + 1) 1),
      w' (y.cast (nn_succ_succ (hS A) A.mT A.k 0)) ≠ 0 → ∀ μ ν : Fin 4, μ < ν →
      ∀ κ z, PlaqBond μ ν y κ z →
        MovedAverageAt (h := hS A) (m := A.mT) (k := A.k) G U (a0 sh.fine) t X κ z C₂ C₃) :
    DirectAction.phiBox w' (sh.averageMap U) (a0 A)
        (firstMovedField (h := hS A) (m := A.mT) (k := A.k) U (a0 sh.fine) X) -
      DirectAction.phiBox w U (a0 sh.fine) X =
    (weightedAction w' (sh.averageMap (expMul (a0 sh.fine : ℂ) X U)) -
        weightedAction w (expMul (a0 sh.fine : ℂ) X U)) -
      (weightedAction w' (sh.averageMap U) - weightedAction w U) := by
  have ha : ((2 * hS A + 1 : ℕ) : ℝ) * a0 sh.fine = a0 A := by
    rw [← L_eq A]
    exact IsLocalShift.L_mul_a0_fine
  have h := artefact_increment_eq (h := hS A) (m := A.mT) (k := A.k) (V := U) (ξ := X) w' w
    fun y hy μ ν hμν ↦
      have hb := H y hy μ ν hμν
      ⟨hb _ _ (plaqBond_1 μ ν y), hb _ _ (plaqBond_2 μ ν y), hb _ _ (plaqBond_3 μ ν y),
        hb _ _ (plaqBond_4 μ ν y)⟩
  rw [ha] at h
  exact (congrArg₂ (· - ·) (DirectAction.phiBox_eq_weightedPlaquetteSum ..)
    (DirectAction.phiBox_eq_weightedPlaquetteSum ..)).trans h.symm

namespace WilsonLoop.TwoRunStep

open WalkFamilies WalkLocal SequenceIndex

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {hG : G.LieInput} {ν : TwoRunNumbers}
  {T : TwoRunStep hG ν} {Yc : Set (Tor (ellT T.A.L T.A.mT))}
  {σ : Finset (Tor (ellT T.A.L T.A.mT))} {s : Tor (ellT T.A.L T.A.mT) → ℂ}
  {w : Site (SequenceAverages.N0 T.shift.fine) → ℝ}

/-! ### The neighbourhood of the support of the weight -/

/-- **The enlargement of `Z^B(σ)` contains the balls of radius `4La_n`** around the points of
`Z^B(σ)` (Supplement `def:two-run-step`): all sites of run B have the scale `n + 1`, and the next
spacing is `La_n`. -/
theorem mem_enlargement_zB_of_dist {x z : Tor (ellT T.A.L T.A.mT)} (hz : z ∈ T.zB Yc σ)
    (h : dist x z ≤ 4 * (T.A.L * T.spacing)) :
    x ∈ retainedTripleSetEnlargement (S := T.shift.fine) (T.zB Yc σ) := by
  refine ⟨z, hz, h.trans_eq ?_⟩
  obtain ⟨q, -, -, y, -, rfl⟩ := hz
  rw [scale_ef, T.isFullB.sc_eq]
  exact congrArg (4 * ·) ((T.A.sp_shift (T.n + 1)).trans (sp_succ ..)).symm

/-- **The sites near `Z^B(σ)` have their neighbourhood in its enlargement** (Supplement
`def:two-run-step`, for `lem:artefact-increment`): if `p` is at the distance at most `a_n / 2` from
a point of `Z^B(σ)`, every site within `8a₀` of `p` lies in the enlargement. -/
theorem mem_enlargement_zB_of_dinf_le {z : Tor (ellT T.A.L T.A.mT)} (hz : z ∈ T.zB Yc σ)
    {p x : Site (SequenceAverages.N0 T.shift.fine)}
    (hpz : dist (T.shift.fine.ef p) z ≤ T.spacing / 2) (hx : Blocks.dinf x p ≤ 8 * T.A.L) :
    T.shift.fine.ef x ∈ retainedTripleSetEnlargement (S := T.shift.fine) (T.zB Yc σ) := by
  refine mem_enlargement_zB_of_dist hz ?_
  have hxp : dist (T.shift.fine.ef x) (T.shift.fine.ef p) ≤ 8 * a0 T.A := by
    rw [dist_ef_eq, ← IsLocalShift.L_mul_a0_fine (s := T.shift), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hx) (a0_pos _).le
  have ha : a0 T.A ≤ T.spacing := T.A.sp_zero ▸ T.A.sp_mono (Nat.zero_le T.n)
  have hL : (12 : ℝ) ≤ T.A.L := by exact_mod_cast T.twelve_le_L
  have ht := T.spacing_pos
  calc dist (T.shift.fine.ef x) z ≤ 8 * a0 T.A + T.spacing / 2 :=
        (dist_triangle _ _ _).trans (add_le_add hxp hpz)
    _ ≤ 4 * (T.A.L * T.spacing) := by nlinarith

/-- **The neighbourhood of the support lies in the enlargement of `Z^B(σ)`** (Supplement
`lem:artefact-increment`, for `prop:two-run-remainder`(ii)): if the weight is supported within
`a_n / 2` of `Z^B(σ)`, every site within `8a₀` of its support lies in the enlargement. -/
theorem mem_enlargement_of_dinf_le_of_near_zB
    (hw : ∀ p, w p ≠ 0 → ∃ z ∈ T.zB Yc σ, dist (T.shift.fine.ef p) z ≤ T.spacing / 2)
    {p x : Site (SequenceAverages.N0 T.shift.fine)} (hp : w p ≠ 0)
    (hx : Blocks.dinf x p ≤ 8 * T.A.L) :
    T.shift.fine.ef x ∈ retainedTripleSetEnlargement (S := T.shift.fine) (T.zB Yc σ) := by
  obtain ⟨z, hz, hpz⟩ := hw p hp
  exact mem_enlargement_zB_of_dinf_le hz hpz hx

/-- **The neighbourhood of the support lies in `Y`** (Supplement `lem:artefact-increment`, for
`prop:two-run-remainder`(ii)): if the weight is supported within `a_n / 2` of `Z^B(σ)`, every site
within `4a₀` of its support lies in the set `Y` of the step. -/
theorem mem_Y_of_dinf_le_of_near_zB (hs : T.IsParameter Yc σ s)
    (hw : ∀ p, w p ≠ 0 → ∃ z ∈ T.zB Yc σ, dist (T.shift.fine.ef p) z ≤ T.spacing / 2)
    (p : Site (SequenceAverages.N0 T.shift.fine)) (hp : w p ≠ 0)
    (x : Site (SequenceAverages.N0 T.shift.fine)) (hx : Blocks.dinf x p ≤ 4 * T.A.L) :
    T.shift.fine.ef x ∈ T.Y :=
  hs.mem_of_mem_enlargement (mem_enlargement_of_dinf_le_of_near_zB hw hp (hx.trans (by omega)))

/-! ### The identity at the parameter fields -/

/-- **The two weighted actions at the parameter fields** (Supplement `prop:two-run-remainder`(ii)):
for a weight supported within `a_n / 2` of `Z^B(σ)`, the change of the action of run A at
`Y(𝓗^B)` with the weight at the block centres, minus the change of the action of run B at `𝓗^B`,
is the artefact `eq:localised-artefact` of `e^{ia₋₁𝓗^B}U^B` minus that of `U^B`. The average of the
moved configuration at the bonds whose box lies in `Y` is assumed here (expected from
`lem:moved-average` at `𝓗^B`, in `prop:two-run-parameter-fields`). -/
theorem phiBox_sub_eq_artefact_increment
    {𝔟 : LBond T.shift.fine → Matrix (Fin N) (Fin N) ℂ} {C₂ C₃ : ℝ}
    (H : ∀ (μ : Fin 4) (y : Site (nn (hS T.A) T.A.mT (T.A.k + 1) 1)),
      boxR (up (hS T.A) T.A.mT (T.A.k + 1) 0 y) (loD (hS T.A)) (hiD (hS T.A) μ μ) ⊆
          T.shift.fine.ef ⁻¹' T.Y →
        MovedAverageAt (h := hS T.A) (m := T.A.mT) (k := T.A.k) G T.quadB.U (a0 T.shift.fine)
          T.spacing (T.fieldB Yc σ s 𝔟) μ y C₂ C₃)
    (hs : T.IsParameter Yc σ s)
    (hw : ∀ p, w p ≠ 0 → ∃ z ∈ T.zB Yc σ, dist (T.shift.fine.ef p) z ≤ T.spacing / 2) :
    DirectAction.phiBox (w ∘ (firstGrid (hS T.A) T.A.mT T.A.k).centre) T.quadA.U (a0 T.A)
        (T.averagedField Yc σ s 𝔟) -
      DirectAction.phiBox w T.quadB.U (a0 T.shift.fine) (T.fieldB Yc σ s 𝔟) =
    (weightedAction (w ∘ (firstGrid (hS T.A) T.A.mT T.A.k).centre)
          (T.shift.averageMap (expMul (a0 T.shift.fine : ℂ) (T.fieldB Yc σ s 𝔟) T.quadB.U)) -
        weightedAction w (expMul (a0 T.shift.fine : ℂ) (T.fieldB Yc σ s 𝔟) T.quadB.U)) -
      (weightedAction (w ∘ (firstGrid (hS T.A) T.A.mT T.A.k).centre) T.quadA.U -
        weightedAction w T.quadB.U) := by
  refine T.shift.phiBox_sub_eq_artefact_increment _ w fun y hy μ ν hμν κ z hz ↦
    H κ z fun x hx ↦ ?_
  -- The boxes of the four bonds lie within `2L` of the first corner.
  have hd := dinf_le_of_plaqBond_boxR (Nat.succ_pos T.A.k) hμν.ne hz hx
  rw [← L_eq T.A] at hd
  exact mem_Y_of_dinf_le_of_near_zB hs hw _ hy x (hd.trans (by omega))

/-- **The two weighted actions at close parameter fields** (Supplement
`prop:two-run-remainder`(ii)): `TwoRunStep.phiBox_sub_eq_artefact_increment` with the average of the
moved configuration from `HasCloseFields`, which is assumed here (expected from
`prop:two-run-parameter-fields`). -/
theorem HasCloseFields.phiBox_sub_eq_artefact_increment
    {𝔟 : LBond T.shift.fine → Matrix (Fin N) (Fin N) ℂ} {C : ℝ}
    (h : T.HasCloseFields Yc σ s 𝔟 C) (hs : T.IsParameter Yc σ s)
    (hw : ∀ p, w p ≠ 0 → ∃ z ∈ T.zB Yc σ, dist (T.shift.fine.ef p) z ≤ T.spacing / 2) :
    DirectAction.phiBox (w ∘ (firstGrid (hS T.A) T.A.mT T.A.k).centre) T.quadA.U (a0 T.A)
        (T.averagedField Yc σ s 𝔟) -
      DirectAction.phiBox w T.quadB.U (a0 T.shift.fine) (T.fieldB Yc σ s 𝔟) =
    (weightedAction (w ∘ (firstGrid (hS T.A) T.A.mT T.A.k).centre)
          (T.shift.averageMap (expMul (a0 T.shift.fine : ℂ) (T.fieldB Yc σ s 𝔟) T.quadB.U)) -
        weightedAction w (expMul (a0 T.shift.fine : ℂ) (T.fieldB Yc σ s 𝔟) T.quadB.U)) -
      (weightedAction (w ∘ (firstGrid (hS T.A) T.A.mT T.A.k).centre) T.quadA.U -
        weightedAction w T.quadB.U) :=
  TwoRunStep.phiBox_sub_eq_artefact_increment h.average hs hw

end WilsonLoop.TwoRunStep

end CoreLean
