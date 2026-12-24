module

public import CoreLean.BGA4
public import CoreLean.RetainedBasePairSetting

@[expose] public section

/-! # `lem:background-admissible`, BGA5: a cover box on a finer grid

A box of the cells of the side `wp` (`w`, `p` odd) is the box of the cells of the side `w` with `p` times as many cells
along each side: with `w = 2b + 1` and `p = 2a + 1`, `(wp)/2 = 2ab + a + b`, so the first cell `f` becomes `pf - a`.
The cubes of the wide class of the walk sequence are boxes of the grid of the side `L^{m_w + j}`; the gauge of
`prop:landau-variants` is on the boxes of the grid of the side `L^{m₁ + j}`, `m₁ ≤ m_w`.
* `CoverGridBox.refine`, `fineSites_refine`. -/

noncomputable section

namespace CoreLean
namespace RetainedGauge

/-- The box `B` on the grid of a side `p` times smaller. -/
def CoverGridBox.refine (B : CoverGridBox) (p : ℕ) (hp : 0 < p) : CoverGridBox where
  firstCell μ := (p : ℤ) * B.firstCell μ - ((p / 2 : ℕ) : ℤ)
  cells μ := B.cells μ * p
  cells_pos μ := Nat.mul_pos (B.cells_pos μ) hp

/-- **The refined box has the same sites.** -/
theorem fineSites_refine (B : CoverGridBox) {w p : ℕ} (hw : Odd w) (hpo : Odd p) (margin : ℕ) :
    (B.refine p hpo.pos).fineSites w margin = B.fineSites (w * p) margin := by
  obtain ⟨b, rfl⟩ := hw
  obtain ⟨a, rfl⟩ := hpo
  have hwp : (2 * b + 1) * (2 * a + 1) / 2 = 2 * a * b + a + b := by
    rw [show (2 * b + 1) * (2 * a + 1) = 2 * (2 * a * b + a + b) + 1 by ring]
    omega
  have hb : (2 * b + 1) / 2 = b := by omega
  have ha : (2 * a + 1) / 2 = a := by omega
  ext x
  simp only [CoverGridBox.fineSites, CoverGridBox.refine, Set.mem_ofPred_eq]
  refine forall_congr' fun μ => ?_
  rw [hwp, hb, ha]
  push_cast
  constructor
  · rintro ⟨h1, h2⟩
    constructor
    · nlinarith [h1]
    · nlinarith [h2]
  · rintro ⟨h1, h2⟩
    constructor
    · nlinarith [h1]
    · nlinarith [h2]

end RetainedGauge
end CoreLean

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkLocal LatticePaths PairConcrete RetainedUnit RetainedGauge

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

omit [NeZero N] in
/-- A field regular for the new sequence is regular for the walk sequence, whose domains are those of the new
sequence up to `n` and empty above. -/
theorem regularField_walkSeq {G : GaugeGroup N} (hG : G.LieInput) (S : SeqDom) (n mw : ℕ)
    (hmw : mw ≤ (oldSeq S n).mM) (hC : RetainedBaseCells (oldSeq S n) mw) {U : Config N (SequenceAverages.N0 S)}
    {α : ℝ} (hreg : RegularField S hG U α) : RegularField (walkSeq S n mw hmw hC) hG U α := by
  refine ⟨hreg.1, fun j hj => ⟨fun μ ν x hμν hP => ?_, fun μ x hx hx' => ?_⟩⟩
  · by_cases hjn : j ≤ n
    · have e : (walkSeq S n mw hmw hC).Ω j = S.Ω j := by rw [walkSeq_Ω, oldSeq_Ω_le S hjn]
      rw [e] at hP
      exact (hreg.2 j hj).1 μ ν x hμν hP
    · exfalso
      have e : (walkSeq S n mw hmw hC).Ω j = ∅ := by rw [walkSeq_Ω, oldSeq_Ω_gt S (by omega)]; rfl
      have := hP.1
      simp only [Set.mem_preimage, e] at this
      exact this
  · by_cases hjn : j ≤ n
    · have e : (walkSeq S n mw hmw hC).Ω j = S.Ω j := by rw [walkSeq_Ω, oldSeq_Ω_le S hjn]
      rw [e] at hx hx'
      exact (hreg.2 j hj).2 μ x hx hx'
    · exfalso
      have e : (walkSeq S n mw hmw hC).Ω j = ∅ := by rw [walkSeq_Ω, oldSeq_Ω_gt S (by omega)]; rfl
      rw [e] at hx
      exact hx

omit [NeZero N] in
/-- A regular field satisfies the field bounds of the base setting on the whole lattice. -/
theorem baseFieldBounds_of_regular {G : GaugeGroup N} (hG : G.LieInput) (S : SeqDom)
    {U : Config N (SequenceAverages.N0 S)} {α : ℝ} (hα : 0 ≤ α) (hreg : RegularField S hG U α) :
    RetainedBaseFieldBounds (S := S) hG Set.univ U α := by
  intro j hj
  refine ⟨fun μ ν x hP => ?_, fun μ x hx hx' _ => ?_⟩
  · by_cases hμν : μ = ν
    · subst hμν
      rw [LatticePaths.plaq_self, Units.val_one, sub_self, CoreLean.SupportCont.hs_zero]
      have := Lattices.sp_pos S.Lpos (k := S.k) j
      positivity
    exact (hreg.2 j hj).1 μ ν x hμν ⟨hP.1.2, hP.2.1.2, hP.2.2.1.2, hP.2.2.2.2⟩
  · exact (hreg.2 j hj).2 μ x hx.2 hx'.2

end WalkFamilies
end CoreLean
