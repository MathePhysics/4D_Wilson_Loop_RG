module

public import CoreLean.RetainedDivergenceFixedInputBounds
public import CoreLean.RetainedLinearisingAt

@[expose] public section

/-! The physical linearising transformation with the divergence minimiser budget. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceIndex SequenceAverages PairConcrete SmallFieldBlocks SFBounds
  BlockFormDirichlet
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Scalars" => Form0 N (SequenceAverages.N0 S)
local notation "Tensors" => Form2 N (SequenceAverages.N0 S)
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "Torus" => Tor (ellT S.L S.mT)
local notation "Rows[" ΩD "]" => (retainedLayerBonds S ΩD → Mat)
local notation "V[" A "]" => landauValueNorm (fun _ => 1) (-1) A
local notation "LogU" => (fun W : Matˣ => LogM (W : Mat))

/-- The weighted divergence minimiser bound is exactly the input for
the physical linearising chart at half the layer decay rate. -/
theorem retainedDivergence_linearising_lift_from_operators (hG : G.LieInput) (ΩD : Set Torus)
    (U : Cfg) (X : Forms) (K : Tensors) (ψ : Scalars) (p : Forms)
    {δ Bg θ Bd κ γb CT α₁ β γ CQ : ℝ} (hθ : 0 ≤ θ)
    (hOps : RetainedDivergenceOperatorsAt hG ΩD U X K ψ p δ Bg θ Bd κ γb CT α₁ β γ CQ) :
    let V := AverageHolo.moveC U (truncD S (S.ef ⁻¹' ΩD) X)
    let J := landauDivergenceCurrent V K ψ p
    let H := retainedLinearisingHpi hG ΩD V J
    RetainedLinearisingHBound ΩD V H (max 1 Bd) (θ / 2) ∧
    ∀ ν, retainedDivergenceFixedResponse V β (H ν) ≤
      max 1 Bd * retainedLinearisingLayerNorm ΩD (fun _ => 1) ν := by
  intro V J H
  have hLift (w : Bp S → ℝ) (hw : landauWeightOfRate (θ / 2) w) (ν : Rows[ΩD]) :
      retainedDivergenceOperatorResponseNorm V w β (H ν) ≤
        max 1 Bd * retainedLinearisingLayerNorm ΩD w ν := by
    let m := retainedLinearisingLayerNorm ΩD w ν
    have hm : 0 ≤ m := retainedLinearisingLayerNorm_nonneg ΩD w (fun y => (hw.1 y).le) ν
    have hRow : RetainedPairLayerBound ΩD w (-1) ν m :=
      (retainedLinearisingLayerNorm_le ΩD w ν hm).1 le_rfl
    have h := hOps.2.2.1 (dirichletHpi hG ΩD V J) (by exact List.mem_cons.2 (Or.inl rfl)) w (θ / 2)
      (div_nonneg hθ (by norm_num)) le_rfl hw ν m hm hRow
    have hu : H ν = dirichletHpi hG ΩD V J (extendLayerData S ν) := by
      unfold H retainedLinearisingHpi
      rw [LinearMap.comp_apply,retainedLayerExtendL_eq]
    rw [hu]
    exact h.trans (mul_le_mul_of_nonneg_right (le_max_right 1 Bd) hm)
  refine ⟨?_,fun ν => hLift _ (retainedLinearisingWeight_one _ (by positivity)) ν⟩
  intro w hw ν
  have hzero : 0 ≤ retainedDivergenceOperatorGradientNorm V w β (H ν) := by
    let y : Bp S := ⟨bc S.toDomSeq 0,bc_mem_detB S 0⟩
    exact solution_holder_local_norm_nonneg V w hw.1 β (-2) _ y
  exact (le_add_of_nonneg_right hzero).trans (hLift w hw ν)

/-- At a divergence entry the retained linearising map is the actual
fixed point for Hπ with the divergence operator constant. -/
theorem retainedDivergence_linearising_at (hG : G.LieInput) (ΩD : Set Torus)
    (U : Cfg) (X : Forms) (K : Tensors) (ψ : Scalars) (p : Forms)
    {δ Bg θ Bd κ γb CT α₁ β γ CQ r r₃ C₂ C₃ C_Q C_Q' : ℝ}
    (hθ : 0 < θ) (hθδ : θ / 2 ≤ δ / 8) (hr : 0 < r) (hC₂ : 0 ≤ C₂) (hC₃ : 0 ≤ C₃)
    (hOps : RetainedDivergenceOperatorsAt hG ΩD U X K ψ p δ Bg θ Bd κ γb CT α₁ β γ CQ) :
    let V := AverageHolo.moveC U (truncD S (S.ef ⁻¹' ΩD) X)
    let J := landauDivergenceCurrent V K ψ p
    let H := retainedLinearisingHpi hG ΩD V J
    let B := max 1 Bd
    ∀ (hR : RetainedConstraintRemainderAt ΩD V δ r r₃ C₂ C₃ C_Q C_Q'),
    (∀ A : Forms, (∀ i x, A i x ∈ G.lieC) → (S.L : ℝ) * V[A] ≤ r →
      ∀ c, retainedConstraintRemainder ΩD V A c ∈ G.lieC) →
    (∀ A : Forms, (∀ i x, A i x ∈ G.lieC) → ∀ c : retainedLayerBonds S ΩD,
      Qseq S (fun _ => True) LogU V A c.val ∈ G.lieC) →
    let κ := (C₂ + 1) * (S.L : ℝ)^2
    let κ' := (C₃ + 1) * (S.L : ℝ) * retainedAverageWeightLoss S δ
    let a₃ := retainedLinearisingRadius S.L r κ κ' B
    let C₅ := (1 + κ') * (1 + B) * (2 * κ + 18 * κ' + 72 * S.L / r)
    ∃ D, RetainedLinearisingAt hG ΩD U X J a₃ (θ / 2) C₅ D ∧
      RetainedLinearisingPairAt ΩD V H B (θ / 2) r κ κ' D := by
  intro V J H B hR hLie hQ κ κ' a₃ C₅
  have hB : 1 ≤ B := le_max_left _ _
  have hθ' : 0 < θ / 2 := by positivity
  have hH := (retainedDivergence_linearising_lift_from_operators hG ΩD U X K ψ p hθ.le hOps).1
  have hLayer := hOps.1.1.2.1.2.1.unit
  have hInv := retainedLinearisingHpi_rightInverse hG ΩD V J hQ hLayer
  let P := retainedLinearisingData ΩD H (zero_le_one.trans hB) hθ'.le hθδ hr hC₂ hC₃ hH hR
  let D := retainedLinearisingFixedPoint ΩD P
  refine ⟨D,?_,?_⟩
  · exact retainedLinearisingAt_of_Hpi hG ΩD U X J hB hθ' hθδ le_rfl hr hC₂ hC₃ hH hR hLie hInv
  · exact retainedLinearisingPairAt_fixedPoint ΩD H hB hθ' hθδ hr hC₂ hC₃ hH hR

end

end CoreLean.WalkLocal
