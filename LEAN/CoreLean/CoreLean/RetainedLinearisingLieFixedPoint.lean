module

public import CoreLean.RetainedLinearisingPair

@[expose] public section

/-! The bounded linearising fixed point lies in the complex Lie space. -/

namespace CoreLean.Linearising.Data

noncomputable section

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]

/-- The bounded contraction solution stays in any invariant closed subset
that contains zero. -/
theorem fix_mem_of_closed (P : Data X Y) {K : Set Y} (hK : IsClosed K) (h₀ : (0 : Y) ∈ K)
    {A : X} (hA : ‖A‖ ≤ P.a₃)
    (hMap : ∀ z ∈ K, ‖z‖ ≤ P.a₃ → P.C (A - P.H z) ∈ K) : P.fix A ∈ K := by
  let S := Metric.closedBall (0 : Y) P.a₃ ∩ K
  haveI : CompleteSpace S := (Metric.isClosed_closedBall.inter hK).completeSpace_coe
  haveI : Nonempty S := ⟨⟨0, ⟨Metric.mem_closedBall_self P.a₃_pos.le,h₀⟩⟩⟩
  let f : S → S := fun z => ⟨P.C (A - P.H z),
    ⟨mem_closedBall_zero_iff.mpr (P.maps_ball hA (mem_closedBall_zero_iff.mp z.2.1)),
      hMap z z.2.2 (mem_closedBall_zero_iff.mp z.2.1)⟩⟩
  have hf : ContractingWith (1 / 2 : NNReal) f := by
    refine ⟨by norm_num,LipschitzWith.of_dist_le_mul fun z w => ?_⟩
    simp only [Subtype.dist_eq, dist_eq_norm, f]
    simpa using P.contraction hA (mem_closedBall_zero_iff.mp z.2.1) (mem_closedBall_zero_iff.mp w.2.1)
  let z := ContractingWith.fixedPoint f hf
  have hz := congrArg Subtype.val (ContractingWith.fixedPoint_isFixedPt hf)
  have hEq : (z : Y) = P.C (A - P.H z) := hz.symm
  have hBound := P.fix_spec hA
  have h := P.linearising_unique hA hBound.1 (mem_closedBall_zero_iff.mp z.2.1) hBound.2.1 hEq
  exact h.symm ▸ z.2.2

end

end CoreLean.Linearising.Data

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceAverages SequenceIndex PairConcrete SmallFieldBlocks SFBounds BlockFormDirichlet
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "Torus" => Tor (ellT S.L S.mT)
local notation "Rows[" ΩD "]" => (retainedLayerBonds S ΩD → Mat)
local notation "V[" A "]" => landauValueNorm (fun _ => 1) (-1) A

/-- Apply the invariant closed-set argument in the same scaled coordinates
as the retained linearising pair. -/
theorem retainedLinearisingFixedPoint_mem_lie (hG : G.LieInput) (ΩD : Set Torus) {U : Cfg}
    (H : Rows[ΩD] →ₗ[ℂ] Forms) {B θ δ c₄ η C₂ C₃ C_Q C_K : ℝ}
    (hB : 0 ≤ B) (hθ : 0 ≤ θ) (hθδ : θ ≤ δ / 8) (hc₄ : 0 < c₄) (hC₂ : 0 ≤ C₂) (hC₃ : 0 ≤ C₃)
    (hH : RetainedLinearisingHBound ΩD U H B θ)
    (hR : RetainedConstraintRemainderAt ΩD U δ c₄ η C₂ C₃ C_Q C_K)
    (hHLie : ∀ ν i x, H ν i x ∈ G.lieC)
    (hRLie : ∀ A : Forms, (∀ i x, A i x ∈ G.lieC) → (S.L : ℝ) * V[A] ≤ c₄ →
      ∀ c, retainedConstraintRemainder ΩD U A c ∈ G.lieC) :
    let P := retainedLinearisingData ΩD H hB hθ hθδ hc₄ hC₂ hC₃ hH hR
    ∀ A : Forms, (∀ i x, A i x ∈ G.lieC) → V[A] ≤ P.a₃ →
      ∀ c, retainedLinearisingFixedPoint ΩD P A c ∈ G.lieC := by
  intro P A hA hNorm
  let X := retainedLinearisingFineScale (N := N) S
  let Y := retainedLinearisingLayerScale (N := N) ΩD
  let K : Set Rows[ΩD] := {z | ∀ c, Y.symm z c ∈ G.lieC}
  have hK : IsClosed K := by
    have hLie : IsClosed (GaugeGroup.lieCSubmodule hG : Set Mat) := Submodule.closed_of_finiteDimensional _
    have hEq : K = ⋂ c : retainedLayerBonds S ΩD, (fun z : Rows[ΩD] => Y.symm z c) ⁻¹' G.lieC := by
      ext z; simp [K]
    rw [hEq]
    exact isClosed_iInter fun c => hLie.preimage
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : retainedLayerBonds S ΩD => Mat) c).continuous.comp Y.symm.continuous)
  have hK₀ : (0 : Rows[ΩD]) ∈ K := by
    intro c
    rw [map_zero]
    exact (GaugeGroup.lieCSubmodule hG).zero_mem
  have hA' : ‖X A‖ ≤ P.a₃ := (retainedLinearisingFineScale_norm A).trans_le hNorm
  have hM (z : Rows[ΩD]) (hz : z ∈ K) (hZ : ‖z‖ ≤ P.a₃) : P.C (X A - P.H z) ∈ K := by
    let W := A - H (Y.symm z)
    have hWd : X W = X A - P.H z := by
      change X (A - H (Y.symm z)) = X A - X (H (Y.symm z))
      exact map_sub X A (H (Y.symm z))
    have hW : (S.L : ℝ) * V[W] ≤ c₄ := by
      have h := (P.norm_arg_le hA' hZ).trans P.cond₁
      rw [← hWd, show ‖X W‖ = V[W] from retainedLinearisingFineScale_norm W] at h
      change V[W] ≤ c₄ / (2 * (S.L : ℝ)) at h
      have hL : 0 < (S.L : ℝ) := by exact_mod_cast S.Lpos
      have h := (le_div_iff₀ (by positivity : 0 < 2 * (S.L : ℝ))).1 h
      linarith only [h,hc₄]
    have hWL (i : Fin 4) (x : Site (SequenceAverages.N0 S)) : W i x ∈ G.lieC :=
      (GaugeGroup.lieCSubmodule hG).sub_mem (hA i x) (hHLie (Y.symm z) i x)
    intro c
    rw [← hWd]
    change Y.symm (Y (retainedConstraintRemainder ΩD U (X.symm (X W)))) c ∈ G.lieC
    rw [X.symm_apply_apply, Y.symm_apply_apply]
    exact hRLie W hWL hW c
  have hFix := P.fix_mem_of_closed hK hK₀ hA' hM
  intro c
  change Y.symm (P.extendedFix (X A)) c ∈ G.lieC
  rw [P.extendedFix_eq hA']
  exact hFix c

end

end CoreLean.WalkLocal
