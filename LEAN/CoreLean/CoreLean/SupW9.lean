module

public import CoreLean.SupW8
public import CoreLean.LocalUnitsAverages
public import CoreLean.WalkTA6e

@[expose] public section

/-! # A family of walk terms into sources followed by the average `Q'`

BALABAN_CORE.tex, l. 9917 (proof of `lem:sup-walks`, the averages): "the values of the terms vanish outside the support of
the function `h` of their first cube … `‖(Q'g)(y)‖ ≤ 2‖g‖_{∞,Δ(y)}` … the value of `Q'g` at `y` depending on `g` on `Δ(y)`
…; and `Q'` … at these points [is] formed from the configuration on the blocks concerned, holomorphically and
covariantly". For a family whose walks have radius `0` at their first cube and whose terms vanish, at every configuration,
on the blocks of the points of `𝐁` outside `□̃⁴` of the first cube, the terms followed by `Q'` form a family into data
with the constant and the numbers doubled (`family_Qd_left`), given at the admissible quadruples the doubling of the
transports and the cone conditions at the points of `𝐁` in `□̃⁴` of the first cube. The value of `Q'` at a point of `𝐁`
is the mean of the transported values over its block (`Qd_val`), so that it vanishes where its argument vanishes on the
block (`Qd_zero_of_blk`), reads the configuration on the sites near the point (`Qd_congr_near`), and is holomorphic
(`Qd_holo_near`) and covariant (`Qd_cov_near`) under the cone conditions. -/

namespace CoreLean.WalkFamilies

open Lattices SeqDom SequenceAverages WalkBridge WalkLocal PartitionUnity SFBounds SmallFieldDecay SmallFieldBlocks
open scoped Matrix.Norms.L2Operator

variable {N : ℕ} [NeZero N] {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}

local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

omit [NeZero N] in
/-- `□̃⁹` of the first cube of a walk of radius `0` there lies in `X(ω)`. -/
lemma enl_first_sub_X {ΩD : Set (Tor (ellT S.L S.mT))} {hD : GridDirichlet S hM hR ΩD} {RW : ℕ} (ω : RWalk hD RW)
    (h0 : ω.first.2 = 0) : enl ω.first.1 9 ⊆ ω.X := by
  intro x hx
  simp only [RWalk.X, Set.mem_iUnion]
  refine ⟨ω.first, List.head_mem ω.ne, ?_⟩
  rw [h0]
  exact hx

omit [NeZero N] in
/-- `□̃⁹` of the last cube of a walk of radius `0` there lies in `X(ω)`. -/
lemma enl_last_sub_X {ΩD : Set (Tor (ellT S.L S.mT))} {hD : GridDirichlet S hM hR ΩD} {RW : ℕ} (ω : RWalk hD RW)
    (h0 : ω.last.2 = 0) : enl ω.last.1 9 ⊆ ω.X := by
  intro x hx
  simp only [RWalk.X, Set.mem_iUnion]
  refine ⟨ω.last, List.getLast_mem ω.ne, ?_⟩
  rw [h0]
  exact hx

omit [NeZero N] in
/-- The first cube of a walk lies in `𝒟`. -/
lemma first_inD {ΩD : Set (Tor (ellT S.L S.mT))} {hD : GridDirichlet S hM hR ΩD} {RW : ℕ} (ω : RWalk hD RW) :
    (toDomainsDirichlet S hM hR hD).InD ω.first.1 :=
  (ω.mem _ (List.head_mem ω.ne)).1

omit [NeZero N] in
/-- The last cube of a walk lies in `𝒟`. -/
lemma last_inD {ΩD : Set (Tor (ellT S.L S.mT))} {hD : GridDirichlet S hM hR ΩD} {RW : ℕ} (ω : RWalk hD RW) :
    (toDomainsDirichlet S hM hR hD).InD ω.last.1 :=
  (ω.mem _ (List.getLast_mem ω.ne)).1

omit [NeZero N] in
/-- **`Q'g` vanishes at a point of `𝐁` where `g` vanishes on its block.** -/
lemma Qd_zero_of_blk (U : Config N (SequenceAverages.N0 S)) (g : Fine → Mat) {y : Fine} (hy : y ∈ detB S.toDomSeq)
    (h : ∀ x ∈ Blk S.toDomSeq (S.toDomSeq.sc y) y, g x = 0) : Qd S U g y = 0 := by
  rw [Qd_val U g hy, SmallFieldDecay.avgW_blk S.toDomSeq _ hy]
  refine (congrArg _ (Finset.sum_eq_zero fun x hx => ?_)).trans (smul_zero _)
  rw [h x hx]
  simp [Ad]

/-- **`Q'g` reads the configuration near the points of `𝐁` of a set `X`** off which `g` vanishes on the blocks. -/
lemma Qd_congr_near (hnn : ∀ l, 4 * hS S + 4 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l)
    {U U' : Config N (SequenceAverages.N0 S)} (g : Fine → Mat) {X Y : Set Fine}
    (hUU : ∀ μ x, x ∈ Y → x + unit _ μ ∈ Y → U μ x = U' μ x)
    (hvan : ∀ y : Bp S, y.1 ∉ X → ∀ x ∈ blockOf y, g x = 0)
    (hXY : ∀ y ∈ detB S.toDomSeq, y ∈ X → ∀ z, Blocks.dinf z y ≤ S.L ^ S.toDomSeq.sc y → z ∈ Y) :
    Qd S U g = Qd S U' g := by
  funext y
  by_cases hy : y ∈ detB S.toDomSeq
  · by_cases hyX : y ∈ X
    · rw [Qd_val U _ hy, Qd_val U' _ hy]
      simp only [SmallFieldDecay.avgW, Wf_congr_near hnn hUU hy (hXY y hy hyX)]
    · rw [Qd_zero_of_blk U g hy (hvan ⟨y, hy⟩ hyX), Qd_zero_of_blk U' g hy (hvan ⟨y, hy⟩ hyX)]
  · rw [Qd_off U _ hy, Qd_off U' _ hy]

/-- **`w ↦ Q'(𝐔_w)g_w` is holomorphic** where the configurations and the arguments are, given the cone conditions at the
points of `𝐁` of a set `X` off which the arguments vanish on the blocks. -/
lemma Qd_holo_near (hnn : ∀ l, 4 * hS S + 4 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l)
    {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W] (Uw : W → Config N (SequenceAverages.N0 S))
    (hU : ∀ μ z, AnalyticAt ℂ (fun w => ((Uw w μ z : GLN) : Mat)) 0) (g : W → Fine → Mat)
    (hg : ∀ z, AnalyticAt ℂ (fun w => g w z) 0) {X : Set Fine}
    (hvan : ∀ w (y : Bp S), y.1 ∉ X → ∀ x ∈ blockOf y, g w x = 0)
    (hQ : ∀ y (hy : y ∈ detB S.toDomSeq), y ∈ X →
      SFCov.QGood1 (hS S) S.mT S.k (Uw 0) (S.toDomSeq.sc y) 0 (crd S (S.toDomSeq.sc y) (S.ef y))) :
    AnalyticAt ℂ (fun w => Qd S (Uw w) (g w)) 0 := by
  refine analyticAt_pi_iff.2 fun y => ?_
  by_cases hy : y ∈ detB S.toDomSeq
  · by_cases hyX : y ∈ X
    · have e : ∀ w, Qd S (Uw w) (g w) y =
          SequenceOperators.Qpseq S (fun _ => True) (fun W => LogM (W : Mat)) (Uw w) (g w) (SFBounds.toBP S y hy) :=
        fun w => dif_pos hy
      simp only [e]
      exact SFCov.Qpseq_analyticAt_cone S Uw hU (fun l _ => hnn l) g hg _ 0 (hQ y hy hyX)
    · have e : ∀ w, Qd S (Uw w) (g w) y = 0 := fun w => Qd_zero_of_blk _ _ hy (hvan w ⟨y, hy⟩ hyX)
      simp only [e]
      exact analyticAt_const
  · have e : ∀ w, Qd S (Uw w) (g w) y = 0 := fun w => Qd_off _ _ hy
    simp only [e]
    exact analyticAt_const

/-- **`Q'` is covariant** at the points of `𝐁` of a set `X` off which the argument vanishes on the blocks, given the cone
conditions there at `𝐔` and at `𝐔^u`. -/
lemma Qd_cov_near (hnn : ∀ l, 4 * hS S + 4 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l)
    (U : Config N (SequenceAverages.N0 S)) (u : Fine → GLN) (g : Fine → Mat) {X : Set Fine}
    (hvan : ∀ y : Bp S, y.1 ∉ X → ∀ x ∈ blockOf y, g x = 0)
    (hQ : ∀ y (hy : y ∈ detB S.toDomSeq), y ∈ X →
      SFCov.QGood1 (hS S) S.mT S.k U (S.toDomSeq.sc y) 0 (crd S (S.toDomSeq.sc y) (S.ef y)))
    (hQ' : ∀ y (hy : y ∈ detB S.toDomSeq), y ∈ X →
      SFCov.QGood1 (hS S) S.mT S.k (U.gauge u) (S.toDomSeq.sc y) 0 (crd S (S.toDomSeq.sc y) (S.ef y))) :
    Qd S (U.gauge u) (fun x => Ad (u x) (g x)) = fun y => Ad (u y) (Qd S U g y) := by
  funext y
  have hn2 : ∀ l, 4 * hS S + 2 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l := fun l => le_trans (by omega) (hnn l)
  by_cases hy : y ∈ detB S.toDomSeq
  · by_cases hyX : y ∈ X
    · show SFBounds.extB S (SequenceOperators.Qpseq S (fun _ => True) (fun W => LogM (W : Mat)) (U.gauge u)
          (fun x => Ad (u x) (g x))) y =
        Ad (u y) (SFBounds.extB S (SequenceOperators.Qpseq S (fun _ => True) (fun W => LogM (W : Mat)) U g) y)
      rw [SFBounds.extB, SFBounds.extB, dif_pos hy, dif_pos hy,
        SFCov.Qpseq_gauge_chart S U u _ _ (SFCov.QChart_of_QGood1 _ _ _ hn2 U _ _ _ (hQ y hy hyX))
          (SFCov.QChart_of_QGood1 _ _ _ hn2 (U.gauge u) _ _ _ (hQ' y hy hyX)), uB_toBP u hy]
    · have h0 : ∀ x ∈ Blk S.toDomSeq (S.toDomSeq.sc y) y, (fun x => Ad (u x) (g x)) x = 0 := fun x hx => by
        simp only [hvan ⟨y, hy⟩ hyX x hx]
        simp [Ad]
      rw [Qd_zero_of_blk _ _ hy h0, Qd_zero_of_blk _ _ hy (hvan ⟨y, hy⟩ hyX)]
      simp [Ad]
  · rw [Qd_off _ _ hy, Qd_off _ _ hy]
    simp [Ad]

end CoreLean.WalkFamilies
