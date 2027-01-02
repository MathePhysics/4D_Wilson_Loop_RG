module

public import CoreLean.WilsonLoop.Core.RegularAverageSource
public import CoreLean.WilsonLoop.Core.TransportCorrectionDifference
import CoreLean.WilsonLoop.Core.ChangeOfBaseDefectSplit
import CoreLean.WilsonLoop.Core.ChangeOfBaseLocalAverages
import CoreLean.WilsonLoop.Core.StraightLiftLocalBounds

/-!
# The fine transport correction in a patch gauge

## Main statements

* `transportCorrection_congr_of_eqOnBondsIn` localises the correction to interior bonds.
* `straightLiftT_transportCorrection_congr` localises its transposed lift to one box.
* `straightLiftT_transportCorrection_gauge_of_near` allows arbitrary extensions of the
  transformed configuration and form outside the box.
* `exists_lift_correction_gauge` gives the comparison at all sites of a patch of run A
  with a smallness threshold depending only on the matrix size and the block size.

## Implementation notes

The transpose reads sites within `9h + 3` of the block centre. Two further steps suffice for
both covariant divergences of the curvature, still inside the box of radius `5L` where the
transformed links must be small. The original configuration can be arbitrary off this box.

## References

Supplement `lem:moved-image` (the patches and their gauge, the local products),
`lem:form-lift`(iv), `eq:pull-back`, `def:regular-families`.
Core `def:differences`, `eq:current-covariance`.
-/

public section

open scoped Matrix.Norms.L2Operator

namespace CoreLean

open Blocks LatticeKappa LatticePaths MultiscaleAverages WilsonLoop

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

namespace WilsonLoop

/-- On an interior bond the transport correction in Supplement `lem:moved-image` depends
only on the configuration and form on the bonds of the set (Core `def:differences`). -/
theorem transportCorrection_congr_of_eqOnBondsIn {n : ℕ} [NeZero n] (a : ℂ) (hG : G.LieInput)
    {X : Finset (Site n)} {U V : Config N n} {Z ξ : Form1 N n}
    (hU : EqOnBondsIn X U V) (hZ : EqOnBondsIn X Z ξ) {b : Fin 4 × Site n}
    (hb : b ∈ innerBondsIn X) :
    transportCorrection a hG U Z b.1 b.2 = transportCorrection a hG V ξ b.1 b.2 := by
  have hW := hU.expMul_of_eqOnBondsIn a hZ
  simp only [transportCorrection, Pi.sub_apply]
  refine congrArg₂ (· - ·) (current_congr_of_eqOnBondsIn a hG hW hb) ?_
  refine (Ds2_congr a hU _ hb).trans (SecondEntryForms.Ds2_congr_K a V ?_ hb)
  intro x μ ν hx
  rw [curv, curv, plaq_congr_of_bondsIn hW hx]

end WilsonLoop

namespace MultiscaleAverages

variable {h m k j : ℕ}

local notation "Fine" => nn h m k j
local notation "Coarse" => nn h m k (j + 1)

/-- The transposed lift of the correction reads the configuration and form only within
`9h + 5` fine steps of the block centre (Supplement `lem:form-lift`(iv), `lem:moved-image`).
This locality requires no smallness. -/
theorem straightLiftT_transportCorrection_congr (hj : j < k) (hn : 4 * h + 4 ≤ Fine)
    (a : ℂ) (hG : G.LieInput) {U V : Config N Fine} {Z ξ : Form1 N Fine} (y : Site Coarse)
    (hU : EqOnBondsIn (siteBox (up h m k j y) (9 * h + 5)) U V)
    (hZ : EqOnBondsIn (siteBox (up h m k j y) (9 * h + 5)) Z ξ) (μ : Fin 4) :
    straightLiftT U hj ⊤ (transportCorrection a hG U Z) μ y =
      straightLiftT V hj ⊤ (transportCorrection a hG V ξ) μ y := by
  have hsub := siteBox_mono (up h m k j y) (show 9 * h + 3 ≤ 9 * h + 5 by omega)
  rw [straightLiftT_congr_config_of_dinf hj hn y (hU.mono hsub) μ]
  refine straightLiftT_congr_form hj V y ?_ μ
  intro κ z hz
  have hint : (κ, z) ∈ innerBondsIn (siteBox (up h m k j y) (9 * h + 5)) := by
    refine mem_innerBondsIn_of_dinf_le (fun w hw ↦ mem_siteBox.2 ?_) κ
    exact (dinf_triangle w z _).trans (by omega)
  exact transportCorrection_congr_of_eqOnBondsIn a hG hU hZ hint

/-- In the patch gauge of Supplement `lem:moved-image`, the transposed lift of the correction
transforms by the gauge at the block centre. Only the transformed links in the box of radius
`5L` are required to be unitary and near the identity (Supplement `lem:form-lift`(iv)). -/
theorem straightLiftT_transportCorrection_gauge_of_near (hj : j < k) (hn : 4 * h + 4 ≤ Fine)
    (a : ℂ) (hG : G.LieInput) {U V : Config N Fine} {Z ξ : Form1 N Fine}
    {u : Site Fine → Matˣ} (hu : ∀ z, u z ∈ G.carrier) (y : Site Coarse)
    {r : ℝ} (hr : 0 ≤ r) (hs : 4096 * Real.sqrt N * (2 * h + 1) ^ 2 * (4 * r) ≤ 1)
    (hU : EqOnBondsIn (siteBox (up h m k j y) (5 * (2 * h + 1))) (U.gauge u) V)
    (hZ : EqOnBondsIn (siteBox (up h m k j y) (5 * (2 * h + 1))) (AdF1 u Z) ξ)
    (hV : ∀ b ∈ bondsIn (siteBox (up h m k j y) (5 * (2 * h + 1))),
      IsU (V b.1 b.2) ∧ ‖(V b.1 b.2 : Mat) - 1‖ ≤ r) (μ : Fin 4) :
    straightLiftT V hj ⊤ (transportCorrection a hG V ξ) μ y =
      Ad (u (up h m k j y)) (straightLiftT U hj ⊤ (transportCorrection a hG U Z) μ y) := by
  have hsub := siteBox_mono (up h m k j y) (show 9 * h + 5 ≤ 5 * (2 * h + 1) by omega)
  rw [← straightLiftT_transportCorrection_congr hj hn a hG y (hU.mono hsub) (hZ.mono hsub) μ,
    transportCorrection_gauge a hG U Z hu]
  refine straightLiftT_gauge_of_near hj hn (fun z ↦ G.unitary _ (hu z)) y hr hs ?_ _ μ
  intro b hb
  rw [hU b hb]
  exact hV b hb

end MultiscaleAverages

open Lattices SequenceAverages PairConcrete

namespace Lattices.SeqDom.IsLocalShift

local notation "Fine" => SequenceAverages.N0

/-- **The fine correction in the patch gauge** of Supplement `lem:moved-image`.
The transposed torus lift of `qᴮ` transforms at each first end in `Y` by the gauge at
its block centre (Supplement `eq:pull-back`, Core `eq:current-covariance`). The patch gauge,
extensions `V, ξ` and near-trivial estimates are assumed here, as in the local products
of `lem:moved-image`. Only the link estimate is needed for this covariance. -/
theorem exists_lift_correction_gauge (hG : G.LieInput)
    (L : ℕ) (hL : 28 ≤ L) :
    ∃ c > (0 : ℝ), ∀ {A : SeqDom} (s : A.IsLocalShift), A.L = L →
      ∀ {j : ℕ} {Y : Finset (Site (Fine A))} {U V : Config N (Fine s.fine)}
        {Z ξ : Form1 N (Fine s.fine)} {r : ℝ}, 1 ≤ j → j ≤ A.k → 0 ≤ r → r ≤ c →
      IsGField G V → (∀ μ z, ξ μ z ∈ G.lie) →
      ∀ u : Site (Fine s.fine) → G.carrier,
      EqOnBondsIn (siteNbhd (s.blockCentres Y) (5 * A.L + 3)) (U.gauge (fun x ↦ u x)) V →
      EqOnBondsIn (siteNbhd (s.blockCentres Y) (5 * A.L + 3)) (AdF1 (fun x ↦ u x) Z) ξ →
      IsNearTrivialOn V ξ (a0 s.fine) (sp A.L A.k j) r
        (siteNbhd (s.blockCentres Y) (5 * A.L + 1)) →
      ∀ x ∈ Y, ∀ μ,
        s.torusLiftT V (transportCorrection (aC s.fine) hG V ξ) μ x =
          Ad (u (s.fineBase x)) (s.torusLiftT U (transportCorrection (aC s.fine) hG U Z) μ x) := by
  refine ⟨1 / (1 + 16384 * Real.sqrt N * (L : ℝ) ^ 2), by positivity, ?_⟩
  intro A s hAL j Y U V Z ξ r _ _ hr hrc hV _ u hU hZ hnear x hx μ
  have hL' : L = 2 * hS A + 1 := hAL.symm.trans (L_eq A)
  have hn : 4 * hS A + 4 ≤ nn (hS A) A.mT (A.k + 1) 0 :=
    four_mul_add_four_le_nn (by omega) A.one_le_mT A.k.succ_pos
  have hs : 4096 * Real.sqrt N * (2 * hS A + 1) ^ 2 * (4 * r) ≤ 1 := by
    rw [show (L : ℝ) = 2 * hS A + 1 by exact_mod_cast hL'] at hrc
    have hb := (le_div_iff₀ (by positivity)).mp hrc
    linarith only [hr, hb]
  have hbox : siteBox (s.fineBase x) (5 * (2 * hS A + 1)) ⊆
      siteNbhd (s.blockCentres Y) (5 * A.L + 1) := by
    intro z hz
    refine mem_siteNbhd.2 ⟨_, mem_blockCentres.2 ⟨x, hx, rfl⟩, ?_⟩
    exact (mem_siteBox.1 hz).trans (by omega)
  have hratio : a0 s.fine / sp A.L A.k j ≤ 1 :=
    (div_le_one (Lattices.sp_pos A.Lpos j)).2 (s.a0_fine_le_sp j)
  obtain ⟨y, rfl⟩ := Site.cast_surjective (nn_succ_succ (hS A) A.mT A.k 0) x
  rw [s.fineBase_cast] at hbox
  have hsub := hbox.trans (siteNbhd_mono Finset.Subset.rfl
    (show 5 * A.L + 1 ≤ 5 * A.L + 3 by omega))
  rw [s.torusLiftT_apply_cast, s.torusLiftT_apply_cast, s.fineBase_cast]
  refine straightLiftT_transportCorrection_gauge_of_near (k := A.k + 1) A.k.succ_pos hn
    (aC s.fine) hG (u := fun z ↦ u z) (fun z ↦ (u z).property) y hr hs
    (hU.mono hsub) (hZ.mono hsub) ?_ μ
  intro b hb
  exact ⟨G.unitary _ (hV _ _), (hnear.link_le _ _ (hbox (mem_bondsIn.1 hb).1)).trans
    (mul_le_of_le_one_right hr hratio)⟩

end Lattices.SeqDom.IsLocalShift

end CoreLean
