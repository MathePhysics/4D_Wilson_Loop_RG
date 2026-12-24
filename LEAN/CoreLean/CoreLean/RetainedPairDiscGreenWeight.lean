module

public import CoreLean.RetainedPairDiscApplications

@[expose] public section

/-! The two equivalent weighted formulations needed for the pair kernels. -/
namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceAverages SequenceOperators PairConcrete SmallFieldBlocks SFBounds
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {S : SeqDom} {N : ℕ} [NeZero N]
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "logM" => fun v : Matˣ => LogM (v : Mat)
set_option quotPrecheck false in
local notation "block[" y "]" => Blk S.toDomSeq (S.toDomSeq.sc (y : Bp S).1) y.1

omit [NeZero N] in
/-- The determining-block formulation of the global bound is equivalent
to multiplying the fine values by the physical layer-average weight. -/
theorem retained_pair_disc_weighted_value_iff {ι : Type*}
    (w : Bp S → ℝ) (σ : ℝ) (f : ι → Fine → Mat) (M : ℝ) :
    RetainedWeightedValueBound w σ f M ↔ ∀ i x, retainedAverageFineWeight S w σ x * ‖f i x‖ ≤ M := by
  have hEquiv (i : ι) (x : Fine) (y : Bp S) (hx : x ∈ block[y]) :
      retainedAverageFineWeight S w σ x * ‖f i x‖ ≤ M ↔
        w y * ‖f i x‖ ≤ (a0 S * aB S y)^σ * M := by
    have hCenter : bc S.toDomSeq x = y.1 := bc_of_mem_blk S.toDomSeq y.2 hx
    have hc : (⟨bc S.toDomSeq x, bc_mem_detB S x⟩ : Bp S) = y := Subtype.ext hCenter
    have hScale : S.toDomSeq.sc x = S.toDomSeq.sc y.1 := (sc_bc S.toDomSeq x).symm.trans (congrArg S.toDomSeq.sc hCenter)
    let a := a0 S * aB S y
    have ha : 0 < a := mul_pos (a0_pos S) (aB_pos S y)
    have hSp : vectorBlockSpacing S x = a := by unfold vectorBlockSpacing a aB; rw [hScale]
    have hWeight : retainedAverageFineWeight S w σ x * ‖f i x‖ = (w y * ‖f i x‖) / a^σ := by
      unfold retainedAverageFineWeight
      rw [hc, hSp, Real.rpow_neg ha.le]
      ring
    rw [hWeight, div_le_iff₀ (Real.rpow_pos_of_pos ha _), mul_comm M]
  constructor
  · intro h i x
    let y : Bp S := ⟨bc S.toDomSeq x, bc_mem_detB S x⟩
    have hx : x ∈ block[y] := mem_blk_bc S x
    exact (hEquiv i x y hx).2 (h y i x hx)
  · intro h y i x hx
    exact (hEquiv i x y hx).1 (h i x)

/-- Feed the actual global vector response into the weighted
average-entry and Schur inequalities at the same exponent. -/
theorem retained_pair_disc_weighted_green {G : GaugeGroup N} (hG : G.LieInput)
    {ΩD : Set (Tor (ellT S.L S.mT))} {V : Config N (SequenceAverages.N0 S)} {r B : ℝ}
    (hB : 0 ≤ B) (h : RetainedGlobalGreenClaims hG ΩD V r B) :
    RetainedAverageGreenBound S r (GsD S hG (fun _ => True) logM V 1 (S.ef ⁻¹' ΩD) (aC_ne S)) B := by
  refine ⟨hB, fun w hw f M hM hIn => ?_⟩
  have hValue : RetainedWeightedValueBound w (-3) f M :=
    (retained_pair_disc_weighted_value_iff w (-3) f M).2 hIn
  have hOut := (h.vector w hw (-3) (by norm_num) f M hM hValue).1
  have he : (-3 : ℝ) + 2 = -1 := by norm_num
  rw [he] at hOut
  exact (retained_pair_disc_weighted_value_iff w (-1) _ (B * M)).1 hOut

end

end CoreLean.WalkLocal
