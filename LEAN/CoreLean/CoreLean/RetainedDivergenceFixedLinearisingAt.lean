module

public import CoreLean.RetainedDivergenceLinearisingChart
public import CoreLean.RetainedDivergenceFixedLinearising

@[expose] public section

/-! The first clause of the divergence fixed-point proposition. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceIndex SequenceAverages SequenceOperators PairConcrete SmallFieldBlocks SFBounds
  BlockFormDirichlet CompressedInverse Filter Topology
open scoped Classical Matrix.Norms.L2Operator Topology

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] [FiniteDimensional ℂ E]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Scalars" => Form0 N (SequenceAverages.N0 S)
local notation "Tensors" => Form2 N (SequenceAverages.N0 S)
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "Torus" => Tor (ellT S.L S.mT)
local notation "Rows[" ΩD "]" => (retainedLayerBonds S ΩD → Mat)
local notation "Lie[" hG "]" => lieForms (n := SequenceAverages.N0 S) hG
local notation "V[" A "]" => landauValueNorm (fun _ => 1) (-1) A

private theorem analyticAt_clm_family {A B : Type} [NormedAddCommGroup A] [NormedSpace ℂ A]
    [FiniteDimensional ℂ A] [NormedAddCommGroup B] [NormedSpace ℂ B]
    {H : E → A →L[ℂ] B} {q₀ : E} (hH : ∀ x, AnalyticAt ℂ (fun q => H q x) q₀) :
    AnalyticAt ℂ H q₀ := by
  let b := Module.finBasis ℂ A
  let L i := ContinuousLinearMap.smulRightL ℂ A B (LinearMap.toContinuousLinearMap (b.coord i))
  have he (q : E) : H q = ∑ i, L i (H q (b i)) := by
    ext x
    simp only [ContinuousLinearMap.coe_sum',Finset.sum_apply]
    calc
      H q x = H q (∑ i, b.repr x i • b i) := congrArg (H q) (b.sum_repr x).symm
      _ = ∑ i, L i (H q (b i)) x := by simp only [map_sum,map_smul]; rfl
  have ha : AnalyticAt ℂ (fun q => ∑ i, L i (H q (b i))) q₀ :=
    Finset.analyticAt_fun_sum _ fun i _ => ((L i).analyticAt _).fun_comp (hH (b i))
  exact ha.congr (Filter.Eventually.of_forall fun q => (he q).symm)
/-- The actual moving Hπ linearising map satisfies the preimage
identity and the base quantitative conclusions with the same radius. -/
theorem retainedDivergence_fixed_linearising_first (hG : G.LieInput) (ΩD : Set Torus)
    (U : Cfg) (X : Forms) (K : Tensors) (ψ : Scalars) (p : Forms)
    {δ Bg θ Bd κRef γb CT α₁ β γ CQ r r₃ C₂ C₃ C_Q C_Q' : ℝ}
    (hθ : 0 < θ) (hθδ : θ / 2 ≤ δ / 8) (hr : 0 < r) (hC₂ : 0 ≤ C₂) (hC₃ : 0 ≤ C₃)
    (hOps : RetainedDivergenceOperatorsAt hG ΩD U X K ψ p δ Bg θ Bd κRef γb CT α₁ β γ CQ) :
    let E := Forms × Tensors × Scalars × Forms
    let q₀ : E := (X,K,ψ,p)
    let V (q : E) := AverageHolo.moveC U (truncD S (S.ef ⁻¹' ΩD) q.1)
    let J (q : E) := landauDivergenceCurrent (V q) q.2.1 q.2.2.1 q.2.2.2
    let H (q : E) := retainedLinearisingHpi hG ΩD (V q) (J q)
    let B := max 1 Bd
    let κ := (C₂ + 1) * (S.L : ℝ)^2
    let κ' := (C₃ + 1) * (S.L : ℝ) * retainedAverageWeightLoss S δ
    let a₃ := retainedLinearisingRadius S.L r κ κ' B
    let C₅ := (1 + κ') * (1 + B) * (2 * κ + 18 * κ' + 72 * S.L / r)
    RetainedConstraintRemainderAt ΩD (V q₀) δ r r₃ C₂ C₃ C_Q C_Q' →
    (∀ A : Forms, (∀ i x, A i x ∈ G.lieC) → (S.L : ℝ) * V[A] ≤ r →
      ∀ c, retainedConstraintRemainder ΩD (V q₀) A c ∈ G.lieC) →
    (∀ A : Forms, piF1 hG (S.ef ⁻¹' ΩD) A = A →
      ∀ c : retainedLayerBonds S ΩD, Qseq S (fun _ => True) (fun W => LogM (W : Mat)) (V q₀) A c.val ∈ G.lieC) →
    (∀ A : Forms, (S.L : ℝ) * V[A] ≤ r →
      AnalyticAt ℂ (fun z : E × Forms => retainedConstraintRemainder ΩD (V z.1) z.2) (q₀,A)) →
    ∃ D : E × Forms → Rows[ΩD],
      RetainedLinearisingPairAt ΩD (V q₀) (H q₀) B (θ / 2) r κ κ' (fun A => D (q₀,A)) ∧
      RetainedLinearisingAt hG ΩD U X (J q₀) a₃ (θ / 2) C₅ (fun A => D (q₀,A)) ∧
      (∀ A : Forms, V[A] ≤ a₃ →
        AnalyticAt ℂ D (q₀,A) ∧
        ∀ᶠ z in 𝓝 (q₀,A), D z = retainedConstraintRemainder ΩD (V z.1) (z.2 - H z.1 (D z))) ∧
      (∀ A : Lie[hG], V[A.val] ≤ a₃ → (∀ c, D (q₀,A.val) c ∈ G.lieC) ∧
        retainedLinearisingConstraint ΩD (V q₀) (A.val - H q₀ (D (q₀,A.val))) =
          retainedLinearisingAverage ΩD (V q₀) A.val) := by
  intro E q₀ V J H B κ κ' a₃ C₅ hR hLie hQ hRA
  have hB : 1 ≤ B := le_max_left _ _
  have hθ' : 0 < θ / 2 := div_pos hθ (by norm_num)
  let HH (q : E) : Rows[ΩD] →L[ℂ] Forms := LinearMap.toContinuousLinearMap (H q)
  have hH (ν : Rows[ΩD]) : AnalyticAt ℂ (fun q => H q ν) q₀ := by
    change AnalyticAt ℂ (fun q => dirichletHpi hG ΩD (V q) (J q) (retainedLayerExtendL ΩD ν)) q₀
    rw [retainedLayerExtendL_eq ΩD ν]
    exact (hOps.1.2.2 ν).1
  have hHH : AnalyticAt ℂ HH q₀ := analyticAt_clm_family (H := HH) hH
  have hHB := (retainedDivergence_linearising_lift_from_operators hG ΩD U X K ψ p hθ.le hOps).1
  have hLayer := hOps.1.1.2.1.2.1.unit
  have hInv (ν : Rows[ΩD]) (hν : ∀ c, ν c ∈ G.lieC) :
      retainedLinearisingAverage ΩD (V q₀) (H q₀ ν) = ν := by
    let d := retainedFunctionalData ΩD (V q₀) (J q₀)
    funext c
    change Qseq S (fun _ => True) (fun W => LogM (W : Mat)) (V q₀)
      (dirichletHpi hG ΩD (V q₀) (J q₀) (retainedLayerExtendL ΩD ν)) c.val = ν c
    rw [retainedLayerExtendL_eq ΩD ν]
    exact retained_landau_layer_rightInverse hG ΩD (V q₀) (dirichletGpi S hG d) hLayer
      (P_cinv (piF1_idem hG _)) hQ ν hν c
  obtain ⟨D,hBase,hJoint⟩ := retainedDivergence_linearising_of_moving_chart ΩD V HH q₀ hB hθ'.le
    hθδ hr hC₂ hC₃ hHB hR hHH hRA
  have hSlice := funext hBase
  have hLinear := retainedLinearisingAt_of_Hpi hG ΩD U X (J q₀) hB hθ' hθδ le_rfl hr hC₂ hC₃ hHB hR hLie hInv
  refine ⟨D,?_,?_,hJoint,?_⟩
  · rw [hSlice]
    exact retainedLinearisingPairAt_fixedPoint ΩD (H q₀) hB hθ' hθδ hr hC₂ hC₃ hHB hR
  · rw [hSlice]
    exact hLinear
  intro A hA
  rw [hBase]
  exact ⟨(hLinear.1 A.val A.property hA).2.2.2.1,(hLinear.2.2.1 A.val A.property hA).1⟩

end

end CoreLean.WalkLocal
