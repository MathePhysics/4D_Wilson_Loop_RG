module

public import CoreLean.SupW9

@[expose] public section

/-! # A family of walk terms into sources followed by `Q'` is a family into data

BALABAN_CORE.tex, l. 9913, 9917: the terms followed on the left by `Q'`, as maps into data, form a family with the
constant and the numbers multiplied by `2` (`family_Qd_left`). The bound is `‖(Q'g)(y)‖ ≤ 2‖g‖_{∞,Δ(y)}` at the points
of `𝐁` in `□̃⁴` of the first cube (`avgW_norm_le`, `nrmB_le_sourceKind`), the support condition is the vanishing of the
terms on the blocks of the other points (`Qd_zero_of_blk`), and the locality, the holomorphy and the covariance are those
of the terms and of `Q'` near the first cube (`Qd_congr_near`, `Qd_holo_near`, `Qd_cov_near`, with `near_facts`). -/

namespace CoreLean.WalkFamilies

open Lattices SeqDom SequenceAverages WalkBridge WalkLocal PartitionUnity SFBounds SmallFieldDecay SmallFieldBlocks
open scoped Matrix.Norms.L2Operator

variable {N : ℕ} [NeZero N] {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}

local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

variable {ΩD : Set (Tor (ellT S.L S.mT))} {hD : GridDirichlet S hM hR ΩD} {RW : ℕ}

/-- The bonds of a moved configuration along `w ↦ v + φw` are analytic in `w`. -/
lemma move_line_val_analyticAt (U : Config N (SequenceAverages.N0 S))
    (v : Form1 N (SequenceAverages.N0 S) × Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) ×
      Form1 N (SequenceAverages.N0 S))
    {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W]
    (φ : W →L[ℂ] (Form1 N (SequenceAverages.N0 S) × Form2 N (SequenceAverages.N0 S) ×
      Form0 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S))) (μ : Fin 4) (z : Fine) :
    AnalyticAt ℂ (fun w => (((Quad.move U (v + φ w)).U μ z : GLN) : Mat)) 0 := by
  have h2 : AnalyticAt ℂ (fun w : W => v + φ w) 0 := analyticAt_const.add (φ.analyticAt 0)
  exact (move_val_analyticAt U v μ z).comp_of_eq h2 (by simp)

open Classical in
/-- **The terms of a family into sources followed by `Q'` form a family into data**, with the constant and the numbers
doubled, for walks of radius `0` at their first cube and terms vanishing on the blocks of the points of `𝐁` outside
`□̃⁴` of the first cube, given the doubling of the transports and the cone conditions at the points of `𝐁` in `□̃⁴` of the
first cube at the admissible quadruples. -/
theorem family_Qd_left {G : GaugeGroup N} {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℂ E₁]
    [FiniteDimensional ℂ E₁] {κ₁ : ObjKind (S := S) E₁} {𝔔 : DomFamily (S := S) (hM := hM) (hR := hR) (N := N)}
    {B : ℝ} {p : ℤ} {δ : ℝ} {I : Type*} {ω : I → RWalk hD RW} {b : I → ℝ}
    {K : I → Quad S N → E₁ →L[ℂ] (Fine → Mat)}
    (hF : IsWalkFamily G κ₁ sourceKind 𝔔 B p δ ω b K)
    (hnn : ∀ l, 4 * hS S + 4 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l)
    (hr0 : ∀ ι, (ω ι).first.2 = 0)
    (hvan : ∀ ι Φ f (y : Bp S), y.1 ∉ enl (ω ι).first.1 4 → ∀ x ∈ blockOf y, K ι Φ f x = 0)
    (hW2 : ∀ ι Φ, Admissible hD RW 𝔔 (ω ι).X Φ → ∀ y ∈ detB S.toDomSeq, y ∈ enl (ω ι).first.1 4 →
      ∀ x (Z : Mat), ‖Ad (Wf S Φ.U y x) Z‖ ≤ 2 * ‖Z‖)
    (hQG : ∀ ι Φ, Admissible hD RW 𝔔 (ω ι).X Φ → ∀ y (hy : y ∈ detB S.toDomSeq), y ∈ enl (ω ι).first.1 4 →
      SFCov.QGood1 (hS S) S.mT S.k Φ.U (S.toDomSeq.sc y) 0 (crd S (S.toDomSeq.sc y) (S.ef y))) :
    IsWalkFamily G κ₁ pointDataKind 𝔔 (2 * B) p δ ω (fun ι => 2 * b ι)
      (fun ι Φ => (LinearMap.toContinuousLinearMap (Qd S Φ.U)).comp (K ι Φ)) := by
  have hXY : ∀ ι, ∀ y ∈ detB S.toDomSeq, y ∈ enl (ω ι).first.1 4 →
      ∀ z, Blocks.dinf z y ≤ S.L ^ S.toDomSeq.sc y → z ∈ enl (ω ι).first.1 9 :=
    fun ι y hy hy4 => (near_facts hD (first_inD (ω ι)) hy hy4).2.1
  refine ⟨fun ι => by have := hF.b_nonneg ι; linarith, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- reads_last
    intro ι Φ hΦ f
    exact congrArg (Qd S Φ.U) (hF.reads_last ι Φ hΦ f)
  · -- vanishes_first
    intro ι Φ _ f y hy
    have hy' : y.1 ∉ enl (ω ι).first.1 4 := by simpa [hr0 ι] using hy
    show ‖Qd S Φ.U (K ι Φ f) y.1‖ = 0
    rw [Qd_zero_of_blk _ _ y.2 (hvan ι Φ f y hy'), norm_zero]
  · -- bound
    intro ι Φ hΦ f y hy
    have hy' : y.1 ∈ enl (ω ι).first.1 4 := by simpa [hr0 ι] using hy
    show ‖Qd S Φ.U (K ι Φ f) y.1‖ ≤ _
    rw [Qd_val _ _ y.2]
    have h1 := avgW_norm_le S (Wf S Φ.U) y (fun x _ Z => hW2 ι Φ hΦ y.1 y.2 hy' x Z) (K ι Φ f)
    have h2 := nrmB_le_sourceKind Φ.U (K ι Φ f) y
    have h3 := hF.bound ι Φ hΦ f y hy
    calc _ ≤ 2 * (b ι * vectorBlockSpacing S y.1 ^ p *
          ∑ y' ∈ Finset.univ.filter (fun y' : Bp S => y'.1 ∈ enl (ω ι).last.1 ((ω ι).last.2 + 4)),
            Real.exp (-(δ * (ω ι).dist y.1 y'.1)) * κ₁.blk Φ.U f y') := by linarith
      _ = _ := by ring
  · -- local_quad
    intro ι Φ Φ' h
    rw [hF.local_quad ι Φ Φ' h]
    refine ContinuousLinearMap.ext fun f => ?_
    show Qd S Φ.U (K ι Φ' f) = Qd S Φ'.U (K ι Φ' f)
    exact Qd_congr_near hnn (K ι Φ' f)
      (fun μ x hx hx' => (h.2.1 μ x (enl_first_sub_X (ω ι) (hr0 ι) hx) (enl_first_sub_X (ω ι) (hr0 ι) hx')).1)
      (hvan ι Φ' f) (hXY ι)
  · -- holo
    intro ι U v W _ _ φ hφ hadm
    have hK := hF.holo ι U v φ hφ hadm
    have e0 : (Quad.move U (v + φ 0)) = Quad.move U v := by rw [map_zero, add_zero]
    refine (WalkLocal.triple_linear_family_analyticAt
      (F := fun w => (Qd S (Quad.move U (v + φ w)).U).comp (K ι (Quad.move U (v + φ w))).toLinearMap)
      fun f => ?_).congr (Filter.Eventually.of_forall fun w => ?_)
    · refine Qd_holo_near hnn (fun w => (Quad.move U (v + φ w)).U) (move_line_val_analyticAt U v φ)
        (fun w => K ι (Quad.move U (v + φ w)) f)
        (fun z => analyticAt_pi_iff.1 (SFAnalytic.clm_apply_analyticAt hK analyticAt_const) z)
        (fun w => hvan ι _ f) fun y hy hy4 => ?_
      rw [e0]
      exact hQG ι _ hadm y hy hy4
    · rfl
  · -- covariant
    intro ι Φ u hu hΦ hΦu f
    show Qd S (Φ.U.gauge u) (K ι (Φ.gauge u) (κ₁.act u f)) = fun y => Ad (u y) (Qd S Φ.U (K ι Φ f) y)
    rw [hF.covariant ι Φ u hu hΦ hΦu f]
    exact Qd_cov_near hnn Φ.U u (K ι Φ f) (hvan ι Φ f) (hQG ι Φ hΦ) (hQG ι (Φ.gauge u) hΦu)
  · -- majorant
    intro q r s hs
    rw [← Finset.mul_sum]
    linarith [hF.majorant q r s hs]

end CoreLean.WalkFamilies
