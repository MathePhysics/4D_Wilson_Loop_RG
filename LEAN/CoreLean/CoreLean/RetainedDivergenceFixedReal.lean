module

public import CoreLean.RetainedDivergenceFixedFieldNorm
public import Mathlib.Topology.MetricSpace.Contracting

@[expose] public section

/-! Reality of a physical fixed point on the invariant real ball. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceAverages Metric
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "Lie[" hG "]" => lieForms (n := SequenceAverages.N0 S) hG

/-- A closed real invariant ball contains the unique fixed field of the
physical map. This uses the physical order-star norm for the contraction. -/
theorem retainedDivergence_fixed_real (hG : G.LieInput) (hGc : IsClosed G.mats)
    (V : Cfg) {a : ℝ} (ha : 0 ≤ a) (φ : Lie[hG] → Forms) (W : Forms)
    (hW : RetainedDivergenceFixedOnBall hG V a φ W)
    (hReal : ∀ A : Lie[hG], landauFieldNorm V (fun _ => 1) A.val ≤ a →
      (∀ i x, A.val i x ∈ G.lie) → ∀ i x, φ A i x ∈ G.lie) :
    ∀ i x, W i x ∈ G.lie := by
  let T := retainedDivergenceFixedFieldEquiv hG V
  let X := ↥(retainedDivergenceFixedFieldGraph hG V).range
  let A (x : X) := T.symm x
  let K : Set X := Metric.closedBall 0 a ∩ {x | ∀ i z, (A x).val i z ∈ G.lie}
  have hTv (x : X) : landauFieldNorm V (fun _ => 1) (A x).val = ‖x‖ := by
    rw [← retainedDivergenceFixedFieldEquiv_norm hG V (A x)]
    exact congrArg norm (T.apply_symm_apply x)
  have hK : IsClosed K := by
    refine isClosed_closedBall.inter ?_
    let Y : Set X := ⋂ i : Fin 4, ⋂ x : Site (SequenceAverages.N0 S),
      (fun z => (A z).val i x) ⁻¹' G.lie
    have he : {x : X | ∀ i z, (A x).val i z ∈ G.lie} = Y := by ext; simp [Y]
    rw [he]
    refine isClosed_iInter fun i => isClosed_iInter fun x => (G.isClosed_lie hGc).preimage ?_
    exact (continuous_apply x).comp ((continuous_apply i).comp (continuous_subtype_val.comp T.symm.continuous))
  letI : CompleteSpace K := hK.completeSpace_coe
  have h0 : (0 : X) ∈ K := by
    refine ⟨mem_closedBall_self ha,fun i x => ?_⟩
    change ((T.symm (0 : X)).val i x) ∈ G.lie
    rw [map_zero]
    exact G.zero_mem_lie
  obtain ⟨hM,hLip,_,_,hU,_⟩ := hW
  have hNorm (x : K) : landauFieldNorm V (fun _ => 1) (A x.val).val ≤ a := by
    rw [hTv]
    exact mem_closedBall_zero_iff.1 x.property.1
  let f (x : K) : Lie[hG] := ⟨φ (A x.val),(hM _ (hNorm x)).1⟩
  let F (x : K) : K := ⟨T (f x),⟨mem_closedBall_zero_iff.2
    ((retainedDivergenceFixedFieldEquiv_norm hG V (f x)).trans_le (hM _ (hNorm x)).2),
    fun i z => by
      change (T.symm (T (f x))).val i z ∈ G.lie
      rw [T.symm_apply_apply]
      exact hReal (A x.val) (hNorm x) x.property.2 i z⟩⟩
  have hL : ContractingWith (1 / 2 : NNReal) F := by
    refine ⟨by norm_num,LipschitzWith.of_dist_le_mul fun x y => ?_⟩
    change dist (F x).val (F y).val ≤ (↑(1 / 2 : NNReal) : ℝ) * dist x.val y.val
    rw [dist_eq_norm,dist_eq_norm]
    change ‖T (f x) - T (f y)‖ ≤ (↑(1 / 2 : NNReal) : ℝ) * ‖x.val - y.val‖
    rw [← map_sub T,retainedDivergenceFixedFieldEquiv_norm,← hTv]
    rw [show A (x.val - y.val) = A x.val - A y.val from map_sub T.symm _ _]
    exact hLip _ _ (hNorm x) (hNorm y)
  obtain ⟨z,hz⟩ := hL.exists_fixedPoint (⟨0,h0⟩ : K) (edist_ne_top _ _)
  have hz₀ : T (f z) = z.val := congrArg Subtype.val hz.1
  have hAf : f z = A z.val := T.injective (hz₀.trans (T.apply_symm_apply z.val).symm)
  have he : φ (A z.val) = (A z.val).val := congrArg Subtype.val hAf
  have hEq := hU (A z.val) (hNorm z) he
  rw [← hEq]
  exact z.property.2

end

end CoreLean.WalkLocal
