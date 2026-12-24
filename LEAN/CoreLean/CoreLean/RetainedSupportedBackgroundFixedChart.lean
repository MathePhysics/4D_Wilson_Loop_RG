module

public import CoreLean.RetainedSupportedTripleSolution
public import CoreLean.RetainedDivergenceFixedPointStatement

@[expose] public section

/-! The physical point-24 chart at a supported real reference pair. -/

namespace CoreLean.RetainedVariational

open Lattices SeqDom SequenceIndex SequenceAverages SequenceOperators
  RetainedGauge WalkLocal PairConcrete BlockFormDirichlet SFBounds
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "Torus" => Tor (ellT S.L S.mT)
local notation "Rows[" Ω "]" => (retainedLayerBonds S Ω → Mat)
local notation "Lie[" hG "]" => lieForms (n := SequenceAverages.N0 S) hG
local notation "Pair" => (Forms × Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) × Forms)

/-- The two branches used in the supported theorem come from the same
physical point-24 chart. -/
structure RetainedSupportedBackgroundFixedChart (hG : G.LieInput) (ΩD : Set Torus) (U : Cfg)
    (B θ c₄ κ κ' a₄ : ℝ) (D : Forms → Rows[ΩD]) (F₀ : Lie[hG] → Forms) : Prop where
  linearising : RetainedLinearisingPairAt ΩD U
    (retainedLinearisingHpi hG ΩD U (current (aC S) hG U)) B θ c₄ κ κ' D
  physical : RetainedLinearisingAt hG ΩD U 0 (current (aC S) hG U)
    (retainedLinearisingRadius S.L c₄ κ κ' B) θ
    ((1+κ')*(1+B)*(2*κ+18*κ'+72*S.L/c₄)) D
  fixed : ∀ A : Lie[hG], landauFieldNorm U (fun _ => 1) A.val ≤ a₄ →
    RetainedDivergenceFixedOnBall hG U a₄
      (retainedDivergenceFixedMapZero hG ΩD U (current (aC S) hG U) D A) (F₀ A)
  analytic : ∀ ν : Rows[ΩD], (∀ c, ν c ∈ G.lieC) →
    B*retainedLinearisingLayerNorm ΩD (fun _ => 1) ν ≤ a₄ → AnalyticAt ℂ
      (retainedDivergenceFixedSolution hG ΩD U (current (aC S) hG U) D F₀
        (dirichletH0 hG ΩD U ∘ₗ retainedLayerExtendL ΩD)) ν

/-- Analyticity of the first reconstruction on the same physical row chart. -/
def RetainedSupportedFirstSolutionAnalyticAt (hG : G.LieInput) (Ω : Set Torus) (U : Cfg)
    (D : Forms → Rows[Ω]) (F₁ : Lie[hG] → Forms) (B a₄ : ℝ) : Prop :=
  let J := current (aC S) hG U
  ∀ b : Rows[Ω], (∀ c, b c ∈ G.lieC) →
    B*retainedLinearisingLayerNorm Ω (fun _ => 1) b ≤ a₄ → AnalyticAt ℂ
      (retainedDivergenceFixedSolution hG Ω U J D F₁
        (dirichletH1 hG Ω U J ∘ₗ retainedLayerExtendL Ω)) b

/-- Extract the actual regional chart at zero move and current-only source. -/
theorem retained_supported_background_fixed_chart (hG : G.LieInput) (ΩD : Set Torus) (U : Cfg)
    {β γ B θ c₄ κ κ' a₃' a₄ C₄ C₆ : ℝ}
    (hγ : γ ≤ a₄/C₆)
    (hFixed : RetainedDivergenceFixedPointsAt hG ΩD U 0 0 0 (current (aC S) hG U)
      β γ B θ c₄ κ κ' a₃' a₄ C₄ C₆) :
    ∃ D F₀, RetainedSupportedBackgroundFixedChart hG ΩD U B θ c₄ κ κ' a₄ D F₀ := by
  let J := current (aC S) hG U
  have hMove : AverageHolo.moveC U (truncD S (S.ef ⁻¹' ΩD) (0 : Forms)) = U := by
    have hTrunc : truncD S (S.ef ⁻¹' ΩD) (0 : Forms) = 0 := by
      funext i x
      unfold truncD
      split <;> rfl
    rw [hTrunc,RelativeAverage.moveC_zero]
  have hSource (V : Cfg) : landauDivergenceCurrent V 0 0 J = J := by
    funext i x
    simp [landauDivergenceCurrent,Ds2,Dbw,Dfw,Ad,D0]
  unfold RetainedDivergenceFixedPointsAt at hFixed
  dsimp only at hFixed
  obtain ⟨DQ,hLin,hPhysical,_,s₀,s₁,_,hF⟩ := hFixed
  obtain ⟨FQ,_,hBalls,hRec⟩ := hF hγ
  rw [hSource,hMove] at hLin hBalls hRec
  rw [hSource] at hPhysical
  let q₀ : Pair := (0,0,0,J)
  let D (A : Forms) := DQ (q₀,A)
  let F₀ (A : Lie[hG]) := FQ (q₀,A)
  refine ⟨D,F₀,hLin,hPhysical,fun A hA => (hBalls A hA).1,?_⟩
  intro ν hν hνn
  have h := (hRec ν hν hνn).1
  have hIncl : AnalyticAt ℂ (fun ν : Rows[ΩD] => (q₀,ν)) ν := analyticAt_const.prod analyticAt_id
  have hSlice := h.comp hIncl
  let V := AverageHolo.moveC U (truncD S (S.ef ⁻¹' ΩD) (0 : Forms))
  let J' := landauDivergenceCurrent V 0 0 J
  change AnalyticAt ℂ (retainedDivergenceFixedSolution hG ΩD V J' D F₀
    (dirichletH0 hG ΩD V ∘ₗ retainedLayerExtendL ΩD)) ν at hSlice
  have hV : V = U := hMove
  have hJ : J' = J := hSource V
  rw [hV,hJ] at hSlice
  exact hSlice

/-- The physical linearising branch supplies the full uniqueness
interface needed to identify the supported point-26 solution. -/
theorem RetainedSupportedBackgroundFixedChart.linearising_chart (hG : G.LieInput) (ΩD : Set Torus)
    (U : Cfg) {B θ c₄ κ κ' a₄ : ℝ} {D : Forms → Rows[ΩD]} {F₀ : Lie[hG] → Forms}
    (d : RetainedSupportedBackgroundFixedChart hG ΩD U B θ c₄ κ κ' a₄ D F₀) :
    let a₃ := retainedLinearisingRadius S.L c₄ κ κ' B
    let H := retainedLinearisingHpi hG ΩD U (current (aC S) hG U)
    ∀ A : retainedTripleFineSpace hG ΩD, landauValueNorm (fun _ => 1) (-1) A.val ≤ a₃ →
      AnalyticAt ℂ D A.val ∧ (∀ c, D A.val c ∈ G.lieC) ∧
      retainedLinearisingLayerNorm ΩD (fun _ => 1) (D A.val) ≤ a₃ ∧
      D A.val = retainedConstraintRemainder ΩD U (A.val-H (D A.val)) ∧
      ∀ ν : Rows[ΩD], (∀ c, ν c ∈ G.lieC) → retainedLinearisingLayerNorm ΩD (fun _ => 1) ν ≤ a₃ →
        ν = retainedConstraintRemainder ΩD U (A.val-H ν) → ν = D A.val := by
  intro a₃ H A hA
  have hMove : AverageHolo.moveC U (truncD S (S.ef ⁻¹' ΩD) (0 : Forms)) = U := by
    have hTrunc : truncD S (S.ef ⁻¹' ΩD) (0 : Forms) = 0 := by
      funext i x
      unfold truncD
      split <;> rfl
    rw [hTrunc,RelativeAverage.moveC_zero]
  have hP := d.physical
  unfold RetainedLinearisingAt at hP
  dsimp only at hP
  rw [hMove] at hP
  have hLie := (hP.1 A.val (retainedTripleFineSpace_mem_lie hG ΩD A) hA).2.2.2.1
  obtain ⟨hD,hEq⟩ := d.linearising.solves A.val hA
  obtain ⟨u,_,hU⟩ := d.linearising.fixed A.val hA
  exact ⟨d.linearising.analytic A.val hA,hLie,hD,hEq,fun ν _ hν hνeq =>
    (hU ν ⟨hν,hνeq⟩).trans (hU (D A.val) ⟨hD,hEq⟩).symm⟩

end

end CoreLean.RetainedVariational
