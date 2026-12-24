module

public import CoreLean.RetainedDivergenceFixedReconstructionAnalytic
public import CoreLean.RetainedDivergenceFixedLinearising

@[expose] public section

/-! Quantitative reconstruction at either physical lift. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceIndex SequenceAverages SequenceOperators BlockFormDirichlet
  PairConcrete SmallFieldBlocks SFBounds
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "Torus" => Tor (ellT S.L S.mT)
local notation "Rows[" ΩD "]" => (retainedLayerBonds S ΩD → Mat)
local notation "Lie[" hG "]" => lieForms (n := SequenceAverages.N0 S) hG
local notation "valNorm[" A "]" => landauValueNorm (fun _ => 1) (-1) A

/-- Once the fixed fields are constructed, the same physical estimate
applies to reconstruction with either H₀ or H₁. -/
theorem retainedDivergence_reconstruction_at (hG : G.LieInput) (ΩD : Set Torus)
    (V : E → Cfg) (J : E → Forms) (D : E × Forms → Rows[ΩD]) (F : E × Lie[hG] → Forms)
    (H : E → Rows[ΩD] →ₗ[ℂ] Forms) (q₀ : E)
    {β γ a a₃ κ BH C : ℝ} (hγ : 0 ≤ γ) (ha : 0 ≤ a) (hκ : 0 ≤ κ) (hBH : 0 ≤ BH) (hC : 0 ≤ C)
    (ha₃ : 2 * a ≤ a₃)
    (hH : ∀ μ, AnalyticAt ℂ (fun q => H q μ) q₀)
    (hHπ : ∀ μ, AnalyticAt ℂ (fun q => retainedLinearisingHpi hG ΩD (V q) (J q) μ) q₀)
    (hD : ∀ A : Forms, valNorm[A] ≤ a₃ → AnalyticAt ℂ D (q₀,A))
    (hDval : ∀ A : Forms, valNorm[A] ≤ a₃ →
      retainedLinearisingLayerNorm ΩD (fun _ => 1) (D (q₀,A)) ≤ 2 * κ * valNorm[A]^2) :
    let nb := retainedLinearisingLayerNorm ΩD (fun _ => 1)
    let n := landauFieldNorm (V q₀) (fun _ => 1)
    let nr := retainedDivergenceFixedResponse (V q₀) β
    (∀ μ, H q₀ μ ∈ lieForms hG) →
    (∀ μ, nr (H q₀ μ) ≤ BH * nb μ) →
    (∀ μ, nr (retainedLinearisingHpi hG ΩD (V q₀) (J q₀) μ) ≤ BH * nb μ) →
    (∀ A : Lie[hG], n A.val ≤ a →
      n (F (q₀,A)) ≤ a ∧ AnalyticAt ℂ F (q₀,A) ∧ nr (F (q₀,A)) ≤ C * (γ + n A.val^2)) →
    ∀ ν : Rows[ΩD], BH * nb ν ≤ a →
      let T (q : E × Rows[ΩD]) :=
        retainedDivergenceFixedSolution hG ΩD (V q.1) (J q.1) (fun A => D (q.1,A))
          (fun B => F (q.1,B)) (H q.1) q.2
      AnalyticAt ℂ T (q₀,ν) ∧
      nr (T (q₀,ν)) ≤ (1 + 4 * κ * BH * a) * (C + (C * a + 1) * BH) * (γ + nb ν) := by
  intro nb n nr hHL hLift hLiftπ hF ν hν T
  let B : Lie[hG] := ⟨H q₀ ν,hHL ν⟩
  let A := F (q₀,B)
  let W := A + B.val
  have hPB : retainedLieProjection hG (H q₀ ν) = B := retainedLieProjection_self hG B
  have hB : n B.val ≤ a :=
    ((retainedDivergenceFixedResponse_field_le (V q₀) β B.val).trans (hLift ν)).trans hν
  obtain ⟨hA,hFA,hAb⟩ := hF B hB
  have hW : valNorm[W] ≤ a₃ := by
    have h := landauFieldNorm_add_le (V q₀) (fun _ => 1) (fun _ => zero_le_one) A B.val
    have hN : n W ≤ a₃ := h.trans ((add_le_add hA hB).trans ((two_mul a).ge.trans ha₃))
    exact (le_max_left _ _).trans hN
  have hDA : AnalyticAt ℂ D (q₀,F (q₀,retainedLieProjection hG (H q₀ ν)) + H q₀ ν) := by
    rw [hPB]
    exact hD W hW
  have hF' : AnalyticAt ℂ F (q₀,retainedLieProjection hG (H q₀ ν)) := by
    rw [hPB]
    exact hFA
  have hnν : 0 ≤ nb ν := retainedLinearisingLayerNorm_nonneg ΩD _ (fun _ => zero_le_one) ν
  refine ⟨retainedDivergence_reconstruction_analytic hG ΩD V J D F H q₀ ν hH hHπ hF' hDA,?_⟩
  change nr (F (q₀,retainedLieProjection hG (H q₀ ν)) + H q₀ ν -
    retainedLinearisingHpi hG ΩD (V q₀) (J q₀) (D (q₀,F (q₀,retainedLieProjection hG (H q₀ ν)) + H q₀ ν))) ≤ _
  rw [hPB]
  exact retainedDivergence_reconstruction_bound hG ΩD (V q₀) (J q₀) (fun A => D (q₀,A))
    A B.val hγ ha hκ hBH hC hnν hA hB hAb (hLift ν) (hDval W hW) hLiftπ

end

end CoreLean.WalkLocal
