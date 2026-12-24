module

public import CoreLean.SupW11

@[expose] public section

/-! # A family of walk terms from sources preceded by `Q'^*` is a family from data

BALABAN_CORE.tex, l. 9913, 9917: the terms followed on the right by `Q'^*`, as maps from data, form a family with the
constant and the numbers multiplied by `2` (`family_Qsd_right`). The terms read their argument at the sites whose block
centres lie in `□̃⁴` of the last cube (the hypothesis `hread`), where `Q'^*` is the inverse transport at the block centre:
its supremum on a block is at most twice the datum there (`Qsd_blk_le`), and it is local, holomorphic and covariant there
(`Qsd_congr_at`, `Qsd_holo_at`, `Qsd_cov_at`, with `near_facts`). -/

namespace CoreLean.WalkFamilies

open Lattices SeqDom SequenceAverages WalkBridge WalkLocal PartitionUnity SFBounds SmallFieldDecay SmallFieldBlocks
open scoped Matrix.Norms.L2Operator

variable {N : ℕ} [NeZero N] {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}

local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

variable {ΩD : Set (Tor (ellT S.L S.mT))} {hD : GridDirichlet S hM hR ΩD} {RW : ℕ}

open Classical in
/-- **The terms of a family from sources preceded by `Q'^*` form a family from data**, with the constant and the numbers
doubled, for walks of radius `0` at their last cube and terms reading their argument at the sites whose block centres lie
in `□̃⁴` of the last cube, given the doubling of the inverse transports and the cone conditions at the points of `𝐁` in
`□̃⁴` of the last cube at the admissible quadruples. -/
theorem family_Qsd_right {G : GaugeGroup N} {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℂ E₂]
    [FiniteDimensional ℂ E₂] {κ₂ : ObjKind (S := S) E₂} {𝔔 : DomFamily (S := S) (hM := hM) (hR := hR) (N := N)}
    {B : ℝ} {p : ℤ} {δ : ℝ} {I : Type*} {ω : I → RWalk hD RW} {b : I → ℝ}
    {K : I → Quad S N → (Fine → Mat) →L[ℂ] E₂}
    (hF : IsWalkFamily G sourceKind κ₂ 𝔔 B p δ ω b K)
    (hnn : ∀ l, 4 * hS S + 4 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l)
    (hr0 : ∀ ι, (ω ι).last.2 = 0)
    (hread : ∀ ι Φ (g g' : Fine → Mat), (∀ x, bc S.toDomSeq x ∈ enl (ω ι).last.1 4 → g x = g' x) →
      K ι Φ g = K ι Φ g')
    (hW2 : ∀ ι Φ, Admissible hD RW 𝔔 (ω ι).X Φ → ∀ y ∈ detB S.toDomSeq, y ∈ enl (ω ι).last.1 4 →
      ∀ x (Z : Mat), ‖Ad (Wf S Φ.U y x)⁻¹ Z‖ ≤ 2 * ‖Z‖)
    (hQG : ∀ ι Φ, Admissible hD RW 𝔔 (ω ι).X Φ → ∀ y (hy : y ∈ detB S.toDomSeq), y ∈ enl (ω ι).last.1 4 →
      SFCov.QGood1 (hS S) S.mT S.k Φ.U (S.toDomSeq.sc y) 0 (crd S (S.toDomSeq.sc y) (S.ef y))) :
    IsWalkFamily G pointDataKind κ₂ 𝔔 (2 * B) p δ ω (fun ι => 2 * b ι)
      (fun ι Φ => (K ι Φ).comp (LinearMap.toContinuousLinearMap (Qsd S Φ.U))) := by
  have hXY : ∀ ι (x : Fine), bc S.toDomSeq x ∈ enl (ω ι).last.1 4 →
      ∀ z, Blocks.dinf z (bc S.toDomSeq x) ≤ S.L ^ S.toDomSeq.sc (bc S.toDomSeq x) → z ∈ enl (ω ι).last.1 9 :=
    fun ι x hx => (near_facts hD (last_inD (ω ι)) (SFBounds.bc_mem_detB S x) hx).2.1
  refine ⟨fun ι => by have := hF.b_nonneg ι; linarith, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- reads_last
    intro ι Φ _ μ
    show K ι Φ (Qsd S Φ.U μ) = K ι Φ (Qsd S Φ.U (pointDataKind.rest (enl (ω ι).last.1 ((ω ι).last.2 + 4)) μ))
    refine hread ι Φ _ _ fun x hx => ?_
    have hx' : bc S.toDomSeq x ∈ enl (ω ι).last.1 ((ω ι).last.2 + 4) := by simpa [hr0 ι] using hx
    rw [Qsd_val, Qsd_val]
    show _ = Ad _ (if bc S.toDomSeq x ∈ enl (ω ι).last.1 ((ω ι).last.2 + 4) then μ (bc S.toDomSeq x) else 0)
    rw [if_pos hx']
  · -- vanishes_first
    intro ι Φ hΦ μ y hy
    exact hF.vanishes_first ι Φ hΦ _ y hy
  · -- bound
    intro ι Φ hΦ μ y hy
    have h := hF.bound ι Φ hΦ (Qsd S Φ.U μ) y hy
    have hs : 0 ≤ b ι * vectorBlockSpacing S y.1 ^ p :=
      mul_nonneg (hF.b_nonneg ι) (zpow_nonneg (vectorBlockSpacing_pos S y.1).le p)
    have hsum : ∑ y' ∈ Finset.univ.filter (fun y' : Bp S => y'.1 ∈ enl (ω ι).last.1 ((ω ι).last.2 + 4)),
          Real.exp (-(δ * (ω ι).dist y.1 y'.1)) * (sourceKind (N := N) (S := S)).blk Φ.U (Qsd S Φ.U μ) y' ≤
        2 * ∑ y' ∈ Finset.univ.filter (fun y' : Bp S => y'.1 ∈ enl (ω ι).last.1 ((ω ι).last.2 + 4)),
          Real.exp (-(δ * (ω ι).dist y.1 y'.1)) * (pointDataKind (N := N) (S := S)).blk Φ.U μ y' := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun y' hy' => ?_
      have hy4 : y'.1 ∈ enl (ω ι).last.1 4 := by simpa [hr0 ι] using (Finset.mem_filter.1 hy').2
      have := Qsd_blk_le Φ.U μ y' (hW2 ι Φ hΦ y'.1 y'.2 hy4)
      have he := (Real.exp_pos (-(δ * (ω ι).dist y.1 y'.1))).le
      show _ ≤ 2 * (Real.exp (-(δ * (ω ι).dist y.1 y'.1)) * ‖μ y'.1‖)
      nlinarith
    show κ₂.blk Φ.U (K ι Φ (Qsd S Φ.U μ)) y ≤ _
    calc _ ≤ b ι * vectorBlockSpacing S y.1 ^ p * (2 *
          ∑ y' ∈ Finset.univ.filter (fun y' : Bp S => y'.1 ∈ enl (ω ι).last.1 ((ω ι).last.2 + 4)),
            Real.exp (-(δ * (ω ι).dist y.1 y'.1)) * (pointDataKind (N := N) (S := S)).blk Φ.U μ y') :=
          h.trans (mul_le_mul_of_nonneg_left hsum hs)
      _ = _ := by ring
  · -- local_quad
    intro ι Φ Φ' h
    rw [hF.local_quad ι Φ Φ' h]
    refine ContinuousLinearMap.ext fun μ => ?_
    show K ι Φ' (Qsd S Φ.U μ) = K ι Φ' (Qsd S Φ'.U μ)
    exact hread ι Φ' _ _ fun x hx => Qsd_congr_at hnn μ
      (fun ν z hz hz' => (h.2.1 ν z (enl_last_sub_X (ω ι) (hr0 ι) hz) (enl_last_sub_X (ω ι) (hr0 ι) hz')).1) x
      (hXY ι x hx)
  · -- holo
    intro ι U v W _ _ φ hφ hadm
    have hK := hF.holo ι U v φ hφ hadm
    have e0 : (Quad.move U (v + φ 0)) = Quad.move U v := by rw [map_zero, add_zero]
    refine (WalkLocal.triple_linear_family_analyticAt
      (F := fun w => (K ι (Quad.move U (v + φ w))).toLinearMap.comp (Qsd S (Quad.move U (v + φ w)).U))
      fun μ => ?_).congr (Filter.Eventually.of_forall fun w => ?_)
    · let g : W → Fine → Mat := fun w x =>
        if bc S.toDomSeq x ∈ enl (ω ι).last.1 4 then Qsd S (Quad.move U (v + φ w)).U μ x else 0
      have e : (fun w => K ι (Quad.move U (v + φ w)) (Qsd S (Quad.move U (v + φ w)).U μ)) =
          fun w => K ι (Quad.move U (v + φ w)) (g w) :=
        funext fun w => hread ι _ _ _ fun x hx => by simp only [g, if_pos hx]
      show AnalyticAt ℂ (fun w => K ι (Quad.move U (v + φ w)) (Qsd S (Quad.move U (v + φ w)).U μ)) 0
      rw [e]
      refine SFAnalytic.clm_apply_analyticAt hK (analyticAt_pi_iff.2 fun x => ?_)
      by_cases hx : bc S.toDomSeq x ∈ enl (ω ι).last.1 4
      · simp only [g, if_pos hx]
        refine Qsd_holo_at hnn (fun w => (Quad.move U (v + φ w)).U) (move_line_val_analyticAt U v φ) μ x ?_
        rw [e0]
        exact hQG ι _ hadm _ (SFBounds.bc_mem_detB S x) hx
      · simp only [g, if_neg hx]
        exact analyticAt_const
    · rfl
  · -- covariant
    intro ι Φ u hu hΦ hΦu μ
    show K ι (Φ.gauge u) (Qsd S (Φ.U.gauge u) (pointDataKind.act u μ)) = κ₂.act u (K ι Φ (Qsd S Φ.U μ))
    have e : K ι (Φ.gauge u) (Qsd S (Φ.U.gauge u) (pointDataKind.act u μ)) =
        K ι (Φ.gauge u) ((sourceKind (N := N) (S := S)).act u (Qsd S Φ.U μ)) :=
      hread ι _ _ _ fun x hx => Qsd_cov_at hnn Φ.U u μ x (hQG ι Φ hΦ _ (SFBounds.bc_mem_detB S x) hx)
        (hQG ι (Φ.gauge u) hΦu _ (SFBounds.bc_mem_detB S x) hx)
    rw [e]
    exact hF.covariant ι Φ u hu hΦ hΦu _
  · -- majorant
    intro q r s hs
    rw [← Finset.mul_sum]
    linarith [hF.majorant q r s hs]

end CoreLean.WalkFamilies
