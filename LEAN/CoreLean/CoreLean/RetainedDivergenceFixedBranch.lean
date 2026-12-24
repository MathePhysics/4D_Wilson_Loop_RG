module

public import CoreLean.RetainedDivergenceFixedMapsAnalytic
public import CoreLean.RetainedDivergenceFixedActual

@[expose] public section

/-! Identify the analytic chart selections with the two physical fixed points. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceAverages PairConcrete Filter Topology
open scoped Classical Matrix.Norms.L2Operator Topology

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] [FiniteDimensional ℂ E]
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "Lie[" hG "]" => lieForms (n := SequenceAverages.N0 S) hG

/-- On the physical ball the analytic branch agrees with the unique
bounded solution and keeps its estimate. -/
theorem retainedDivergence_fixed_branch_analytic (hG : G.LieInput) (V : Cfg) (q₀ : E)
    (φ : E × Lie[hG] → Forms) (F : Module.End ℂ Forms) (P : Forms) (Nf : Lie[hG] → Forms)
    (B W : Lie[hG]) {a C : ℝ}
    (ha : 0 < a) (hC : 0 ≤ C) (hCap : 16 * C * a ≤ 1)
    (hF : ∀ A, F A ∈ lieForms hG)
    (hP : landauFieldNorm V (fun _ => 1) (F P) ≤ a / 4)
    (hB : landauFieldNorm V (fun _ => 1) B.val ≤ a)
    (hEq : ∀ A : Lie[hG], φ (q₀,A) = F P - F (Nf (A + B)))
    (hA : ∀ A : Lie[hG], landauFieldNorm V (fun _ => 1) A.val ≤ a → AnalyticAt ℂ φ (q₀,A))
    (hN : ∀ A : Lie[hG], landauFieldNorm V (fun _ => 1) A.val ≤ 4 * a → AnalyticAt ℂ Nf A)
    (hQ : ∀ A : Lie[hG], landauFieldNorm V (fun _ => 1) A.val ≤ 4 * a →
      landauFieldNorm V (fun _ => 1) (F (Nf A)) ≤ C * landauFieldNorm V (fun _ => 1) A.val^2)
    (hFix : RetainedDivergenceFixedOnBall hG V a (fun A => φ (q₀,A)) W.val)
    (hφ : ∀ z, φ z ∈ lieForms hG) :
    let Φ (z : E × Lie[hG]) := retainedLieProjection hG (φ z)
    let f (q : E) : Forms := (retainedDivergenceChartFixed hG V Φ a q).val
    f q₀ = W.val ∧ AnalyticAt ℂ f q₀ ∧
      ∀ᶠ q in 𝓝 q₀, φ (q,retainedLieProjection hG (f q)) = f q := by
  intro Φ f
  let N (A : Lie[hG]) := retainedLieProjection hG (F (Nf A))
  let W₀ : Lie[hG] := ⟨F P,hF P⟩
  have hEqF (A : Lie[hG]) : (N A).val = F (Nf A) :=
    congrArg Subtype.val (retainedLieProjection_self hG ⟨F (Nf A),hF _⟩)
  have hEqΦ (z : E × Lie[hG]) : (Φ z).val = φ z :=
    congrArg Subtype.val (retainedLieProjection_self hG ⟨φ z,hφ z⟩)
  have hΦ (A : Lie[hG]) : Φ (q₀,A) = W₀ - N (A + B) := by
    apply Subtype.ext
    change (Φ (q₀,A)).val = W₀.val - (N (A + B)).val
    rw [hEqΦ,hEqF,hEq]
  have hΦa (A : Lie[hG]) (h : landauFieldNorm V (fun _ => 1) A.val ≤ a) :
      AnalyticAt ℂ Φ (q₀,A) :=
    ((retainedLieProjection hG).analyticAt _).fun_comp (hA A h)
  let FL : Forms →L[ℂ] Forms := LinearMap.toContinuousLinearMap (F : Forms →ₗ[ℂ] Forms)
  have hNa (A : Lie[hG]) (h : landauFieldNorm V (fun _ => 1) A.val ≤ 4 * a) :
      AnalyticAt ℂ N A :=
    ((retainedLieProjection hG).analyticAt _).fun_comp ((FL.analyticAt _).fun_comp (hN A h))
  have hNq (A : Lie[hG]) (h : landauFieldNorm V (fun _ => 1) A.val ≤ 4 * a) :
      landauFieldNorm V (fun _ => 1) (N A).val ≤ C * landauFieldNorm V (fun _ => 1) A.val^2 := by
    rw [hEqF]
    exact hQ A h
  have hA₀ := retainedDivergence_chart_fixed_agrees hG V q₀ a Φ (fun A => φ (q₀,A)) W
    (fun A => hEqΦ (q₀,A)) hFix
  obtain ⟨hA₁,hA₂⟩ := retainedDivergence_chart_fixed_analytic hG V Φ q₀ W₀ B N ha hC hCap hP hB hΦ hΦa hNa hNq
  refine ⟨hA₀,((lieForms hG).subtypeL.analyticAt _).fun_comp hA₁,?_⟩
  filter_upwards [hA₂] with q hq
  let y := retainedDivergenceChartFixed hG V Φ a q
  change φ (q,retainedLieProjection hG y.val) = y.val
  rw [retainedLieProjection_self hG y,← hEqΦ (q,y)]
  exact congrArg Subtype.val hq

end

end CoreLean.WalkLocal
