module

public import CoreLean.UnitLatticeIIIProof
public import CoreLean.WalkLocalTransports
public import CoreLean.WalkSmall
import CoreLean.StepPartsReal
import CoreLean.WilsonLoop.Core.BlockBoxes
import CoreLean.WilsonLoop.Core.ComplexAverageUnitary

/-!
# Unitary transports in block averages

## Main statements

* `WB_mem_unitaryGroup` propagates unitarity through a regular block average.
* `Wf_mem_unitary_of_eqOn` only needs agreement on the block with a regular unitary field.
* `SmallOn.exists_exp_chart` retains the original gauge group and both smallness bounds.
* `SmallOn.smallWith_of_le` gives the joint bounds of `SmallWith` for every larger gauge group.
* `SmallOn.exists_unitary_chart` gives the local chart and smallness for the unitary group.

## Implementation notes and references

For Supplement `prop:scalar-defect` we use Core `lem:block-average-transports` at zero
complex perturbation. The construction reads the field only on the block at each step.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

namespace CoreLean

open Lattices SequenceAverages MultiscaleAverages WalkLocalTransports RelativeAverage
  AxialStraightLattice BoxGeometry RegularAverages BlockPaths LatticePaths SFBounds Blocks
  RetainedUnit RetainedGauge SmallFieldBlocks SmallFieldDecay RetainedSmallField AxialReference

variable {N h m k n : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "logM" => fun W : (Matrix (Fin N) (Fin N) ℂ)ˣ ↦ LogM (W : Mat)

namespace RelativeAverage

/-- Unitarity through the successive block means of Core `lem:block-average-transports`.
Regularity of one outgoing bond suffices, since each child has an outgoing bond in its box. -/
theorem WB_mem_unitaryGroup {U : Config N (nn h m k 0)} (hh : 1 ≤ h)
    (hn : ∀ l, 4 * h + 4 ≤ nn h m k l)
    (hu : ∀ μ z, (U μ z : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ)
    (c : Fin 4 → ℤ) (hk : n ≤ k) (μ : Fin 4) :
    ∀ l ≤ n, ∀ x, BoxGeometry.Lat (Lz h) l x →
      SFCov.QGood1 h m k U l μ (img h (LevelsBridge.baseOf h m k c n l) l x) →
      ∀ p, (WB h (nn h m k) (LevelsBridge.baseOf h m k c n)
        (Mpow h m k (fun _ ↦ True) logM U) l x p : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ := by
  intro l
  induction l with
  | zero => intros; exact one_mem _
  | succ l ih =>
    intro hl x hx hg p
    let b := LevelsBridge.baseOf h m k c n
    let y := img h (b (l + 1)) (l + 1) x
    let V := Mpow h m k (fun _ ↦ True) logM U l
    have hlk : l < k := by omega
    have hup : up h m k l y = img h (b l) l x :=
      LevelsBridge.up_img h m k b l hlk (LevelsBridge.base_up h m k c n l hl hlk) x hx
    obtain ⟨hg, -, -, hr⟩ := hg
    rw [WB, Units.val_mul]
    apply mul_mem
    · let z := up h m k l y
      have hloc := fun ν w (hw : AxialReference.Bm z h w)
          (hw' : AxialReference.Bm z h (w + unit _ ν)) ↦
        SFAnalytic.boxCfg_eq h V z μ ν w (.inl hw) (.inl hw')
      have hn' : 4 * h + 2 ≤ nn h m k l := by have := hn l; omega
      rw [← hup, trans_local hn' hloc]
      refine trans_unitary (G := unitaryGauge) ?_ ((goodAt_local hn' hloc).mp hg) _
      intro ν w
      change (SFAnalytic.boxCfg h V z μ ν w : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ
      unfold SFAnalytic.boxCfg
      split_ifs with hw
      · exact WilsonLoop.Mpow_mem_unitaryGroup hu (fun i _ ↦ hn i) l hlk.le ν w (hr ν w hw)
      · exact one_mem _
    · refine ih (by omega) _ (lat_add_smul (AxialStraightLattice.lat_le hx) _) ?_ _
      rw [← img_add _ (AxialStraightLattice.lat_le hx), ← hup]
      apply hr
      exact ⟨by simpa using line_mem_box hlk y μ (p 0) (t := 0) (by omega),
        by simpa using line_mem_box hlk y μ (p 0) (t := 1) (by omega)⟩

end RelativeAverage

namespace SFBounds

/-- Supplement `prop:scalar-defect`. The block transports are unitary if the field agrees
on the block with a unitary field regular at a bond from its centre. -/
theorem Wf_mem_unitary_of_eqOn [NeZero N] (S : SeqDom) (U V : Config N (SequenceAverages.N0 S))
    (hn : ∀ l, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l)
    (hu : ∀ μ z, (V μ z : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ)
    {y : Site (SequenceAverages.N0 S)} (hy : y ∈ detB S.toDomSeq)
    (he : ∀ μ z, dinf z y ≤ S.L ^ S.toDomSeq.sc y →
      dinf (z + unit _ μ) y ≤ S.L ^ S.toDomSeq.sc y → U μ z = V μ z)
    (hg : SFCov.QGood1 (hS S) S.mT S.k V (S.toDomSeq.sc y) 0
      (crd S (S.toDomSeq.sc y) (S.ef y))) (x : Site (SequenceAverages.N0 S)) :
    (Wf S U y x : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ := by
  obtain ⟨hlat, hk, -⟩ := detB_facts S hy
  rw [Wf, dite_eq_left hlat]
  rw [crd_ef S hk hlat] at hg
  have h := WB_mem_unitaryGroup (one_le_hS S S.three_le_L) hn hu (c0Of S hlat)
    hk 0 _ le_rfl 0 (fun _ ↦ dvd_zero _)
  have heq : qt (hS S) (S.toDomSeq.sc y) 0 = 0 := by ext; simp [qt]
  simp only [img, heq, ofs_zero] at h
  have htr (p) : (retainedAverageTransport (hS S) S.mT S.k (S.toDomSeq.sc y)
      (c0Of S hlat) U p : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ := by
    rw [retainedAverageTransport_congr_on_block _ _ _ _ hk _ hn U V (fun μ z hz hz' ↦
      he μ z (dinf_of_mem_block S hlat hz) (dinf_of_mem_block S hlat hz'))]
    exact h hg p
  exact htr _

end SFBounds

namespace WalkLocal

/-- Core `def:walk-cubes`(iv) at zero complex perturbation. One gauge in `G` gives a
real chart on all bonds of `Q`, with the separate bounds of `SmallOn` for the form and its
first differences in fine lattice units. -/
theorem SmallOn.exists_exp_chart {G : GaugeGroup N} {S : SeqDom} {j : ℕ}
    {Q : Set (Site (SequenceAverages.N0 S))} {U : Config N (SequenceAverages.N0 S)} {α : ℝ}
    (hs : SmallOn G S j Q U α 0) :
    ∃ (u : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ)
      (A : Form1 N (SequenceAverages.N0 S)),
      (∀ x, u x ∈ G.carrier) ∧ (∀ μ x, A μ x ∈ G.lie) ∧
      (∀ μ x, x ∈ Q → x + unit _ μ ∈ Q → U.gauge u μ x = expU (Complex.I • A μ x)) ∧
      (∀ μ x, x ∈ Q → x + unit _ μ ∈ Q → (S.L : ℝ) ^ j * ‖A μ x‖ ≤ α) ∧
      ∀ μ ν x, PlaqIn Q μ ν x →
        ((S.L : ℝ) ^ j) ^ 2 * ‖A ν (x + unit _ μ) - A ν x‖ ≤ α := by
  obtain ⟨U₀, B, A, u, hu, hA, -, hU, hV, hb, hd⟩ := hs
  have hL : 0 < (S.L : ℝ) ^ j := by have := S.Lpos; positivity
  have hv (μ z) (hz : z ∈ Q) (hz' : z + unit _ μ ∈ Q) :
      U.gauge u μ z = expU (Complex.I • A μ z) := by
    have hB : B μ z = 0 := norm_le_zero_iff.mp
      (nonpos_of_mul_nonpos_right (hb μ z hz hz').2 hL)
    rw [← hV μ z hz hz']
    simp only [Config.gauge, hU μ z hz hz', hB, smul_zero, expU_zero, one_mul]
  refine ⟨u, A, hu, hA, hv, fun μ z hz hz' ↦ (hb μ z hz hz').1, ?_⟩
  rintro μ ν x ⟨hx, hμ, hν, hμν⟩
  exact (hd μ ν x hx hν hμ hμν).1

/-- At zero complex perturbation, smallness in Core `def:walk-cubes`(iv) gives the joint bounds
of Core `lem:unit-local-field`, for `G` and for every larger gauge group. The separate bounds of
`SmallOn` cost a factor two in the joint bound. -/
theorem SmallOn.smallWith_of_le {G G' : GaugeGroup N} (hG : G.carrier ≤ G'.carrier) {S : SeqDom}
    {j : ℕ} {Q : Set (Site (SequenceAverages.N0 S))} {U : Config N (SequenceAverages.N0 S)}
    {α : ℝ} (hs : SmallOn G S j Q U α 0) : SmallWith G' S j Q U 0 (2 * α) 0 := by
  obtain ⟨u, A, hu, hA, hv, hb, hd⟩ := hs.exists_exp_chart
  have hL : 0 < (S.L : ℝ) ^ j := by have := S.Lpos; positivity
  refine ⟨A, u, fun x ↦ hG (hu x), fun μ z ↦ ⟨(hA μ z).1, fun t ↦ hG ((hA μ z).2 t)⟩,
    fun _ _ ↦ ⟨0, G'.zero_mem_lie, 0, G'.zero_mem_lie, by simp⟩, hv, ?_, ?_⟩
  · intro μ z hz hz'
    have h := hb μ z hz hz'
    exact ⟨h.trans (by linarith [mul_nonneg hL.le (norm_nonneg (A μ z))]), by simp⟩
  · intro μ κ ν z hz hμ hν hκ hκν
    rw [two_mul]
    exact ⟨add_le_add (hb μ z hz hμ) (hd κ ν z ⟨hz, hκ, hν, hκν⟩), by simp [Ad]⟩

/-- At zero complex perturbation, cube smallness gives a unitary exponential chart and
the joint bounds of Core `lem:unit-local-field` (`SmallOn.smallWith_of_le`). -/
theorem SmallOn.exists_unitary_chart {G : GaugeGroup N} {S : SeqDom} {j : ℕ}
    {Q : Set (Site (SequenceAverages.N0 S))} {U : Config N (SequenceAverages.N0 S)} {α : ℝ}
    (hs : SmallOn G S j Q U α 0) :
    SmallWith unitaryGauge S j Q U 0 (2 * α) 0 ∧
    ∃ (u : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ)
      (A : Form1 N (SequenceAverages.N0 S)),
      (∀ x, (u x : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ) ∧
      ∀ μ z, z ∈ Q → z + unit _ μ ∈ Q →
        (U.gauge u μ z : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ ∧
        U.gauge u μ z = expU (Complex.I • A μ z) ∧ ‖A μ z‖ ≤ α / S.L ^ j := by
  obtain ⟨u, A, hu, hA, hv, hb, -⟩ := hs.exists_exp_chart
  have hL : 0 < (S.L : ℝ) ^ j := by have := S.Lpos; positivity
  refine ⟨hs.smallWith_of_le G.unitary, u, A, fun x ↦ G.unitary _ (hu x), fun μ z hz hz' ↦ ?_⟩
  rw [hv μ z hz hz']
  exact ⟨expU_unitary (hA μ z).1, rfl, (le_div_iff₀ hL).2
      ((mul_comm _ _).trans_le (hb μ z hz hz'))⟩

end WalkLocal

end CoreLean
