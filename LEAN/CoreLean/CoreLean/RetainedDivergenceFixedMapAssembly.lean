module

public import CoreLean.RetainedDivergenceFixedBranch

@[expose] public section

/-! The analytic fixed-point conclusion for a physical Green and forcing. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceAverages Filter Topology
open scoped Classical Matrix.Norms.L2Operator Topology

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] [FiniteDimensional ℂ E]
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "Lie[" hG "]" => lieForms (n := SequenceAverages.N0 S) hG

/-- Insert the physical forcing and nonlinear response in the analytic
contraction. Both choices of Green operator use this same proof. -/
theorem retainedDivergence_fixed_map_assembly (hG : G.LieInput) (V : Cfg) (q₀ : E)
    (F Δ : E → Module.End ℂ Forms) (J : E → Forms) (Nf : E × Lie[hG] → Forms)
    {β γ a C C_F : ℝ} (hγ : 0 ≤ γ) (ha : 0 < a) (hC : 0 ≤ C) (hCF : 0 ≤ C_F)
    (hCap : 16 * C * a ≤ 1) (hSmall : C_F * γ ≤ a / 4)
    (hF : ∀ q A, F q A ∈ lieForms hG)
    (hFA : ∀ W : Forms, AnalyticAt ℂ (fun q => F q W) q₀)
    (hΔ : ∀ W : Forms, AnalyticAt ℂ (fun q => Δ q W) q₀) (hJ : AnalyticAt ℂ J q₀) :
    let n := landauFieldNorm V (fun _ => 1)
    let nr := retainedDivergenceFixedResponse V β
    (∀ A : Lie[hG], n A.val ≤ 4 * a → AnalyticAt ℂ Nf (q₀,A)) →
    (∀ A : Lie[hG], n A.val ≤ 4 * a → nr (F q₀ (Nf (q₀,A))) ≤ C * n A.val^2) →
    (∀ B : Lie[hG], n B.val ≤ a → nr (F q₀ (Δ q₀ B.val - J q₀)) ≤ C_F * γ) →
    let φ (z : (E × Lie[hG]) × Lie[hG]) :=
      -F z.1.1 (J z.1.1) + F z.1.1 (Δ z.1.1 z.1.2.val) - F z.1.1 (Nf (z.1.1,z.2 + z.1.2))
    ∃ W : E × Lie[hG] → Forms,
      ∀ B : Lie[hG], n B.val ≤ a →
        RetainedDivergenceFixedOnBall hG V a (fun A => φ ((q₀,B),A)) (W (q₀,B)) ∧
        AnalyticAt ℂ W (q₀,B) ∧
        (∀ᶠ q in 𝓝 (q₀,B), φ (q,retainedLieProjection hG (W q)) = W q) ∧
        nr (W (q₀,B)) ≤ (C_F + 2 * C * (2 * a * (C_F + C) + 1)) * (γ + n B.val^2) := by
  intro n nr hN hQ hP φ
  let Φ (z : (E × Lie[hG]) × Lie[hG]) := retainedLieProjection hG (φ z)
  let W (q : E × Lie[hG]) := (retainedDivergenceChartFixed hG V Φ a q).val
  have hφ (z : (E × Lie[hG]) × Lie[hG]) : φ z ∈ lieForms hG :=
    (lieForms hG).sub_mem ((lieForms hG).add_mem ((lieForms hG).neg_mem (hF _ _)) (hF _ _)) (hF _ _)
  have hΦ (z : (E × Lie[hG]) × Lie[hG]) : (Φ z).val = φ z :=
    congrArg Subtype.val (retainedLieProjection_self hG ⟨φ z,hφ z⟩)
  refine ⟨W,?_⟩
  intro B hB
  let f (A : Lie[hG]) := Nf (q₀,A)
  let P := Δ q₀ B.val - J q₀
  have hf (A : Lie[hG]) (hA : n A.val ≤ 4 * a) : AnalyticAt ℂ f A := by
    have hIt : AnalyticAt ℂ (fun A : Lie[hG] => (q₀,A)) A := analyticAt_const.prod analyticAt_id
    exact (hN A hA).fun_comp (f := fun A : Lie[hG] => (q₀,A)) hIt
  have hQ' (A : Lie[hG]) (h : n A.val ≤ 4 * a) :
      n (F q₀ (f A)) ≤ C * n A.val^2 :=
    (retainedDivergenceFixedResponse_field_le V β _).trans (hQ A h)
  have hEq (A : Lie[hG]) : φ ((q₀,B),A) = F q₀ P - F q₀ (f (A + B)) := by
    change -F q₀ (J q₀) + F q₀ (Δ q₀ B.val) - F q₀ (f (A + B)) = _
    rw [show P = Δ q₀ B.val - J q₀ from rfl,map_sub]
    abel
  obtain ⟨w,hw,hwb⟩ := retainedDivergence_fixed_green_map hG V (F q₀) (hF q₀) f P B
    hγ ha hC hCF hCap hf hQ (hP B hB) hSmall hB
  have hw' : RetainedDivergenceFixedOnBall hG V a (fun A => φ ((q₀,B),A)) w.val := by
    simp only [hEq]
    exact hw
  have hφA (A : Lie[hG]) (hA : n A.val ≤ a) : AnalyticAt ℂ φ ((q₀,B),A) := by
    have hb : n (A + B).val ≤ 4 * a := by
      have h := landauFieldNorm_add_le V (fun _ => 1) (fun _ => zero_le_one) A.val B.val
      exact h.trans (by linarith only [hA,hB,ha])
    have h := retainedDivergence_fixed_map_analytic hG q₀ A B F Δ J Nf hFA hΔ hJ (hN _ hb)
    exact (((lieForms hG).subtypeL.analyticAt _).fun_comp h).congr (Filter.Eventually.of_forall hΦ)
  have hPF : n (F q₀ P) ≤ a / 4 :=
    ((retainedDivergenceFixedResponse_field_le V β _).trans (hP B hB)).trans hSmall
  obtain ⟨he,hWA,hW⟩ := retainedDivergence_fixed_branch_analytic hG V (q₀,B) φ (F q₀) P f B w
    ha hC hCap (hF q₀) hPF hB hEq hφA hf hQ' hw' hφ
  change W (q₀,B) = w.val at he
  exact ⟨by rw [he]; exact hw',hWA,hW,by rw [he]; exact hwb⟩

end

end CoreLean.WalkLocal
