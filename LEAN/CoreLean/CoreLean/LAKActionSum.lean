module

public import CoreLean.LAKBounds
public import CoreLean.NearActionAnalytic

@[expose] public section

/-! # The constituents of the second kind sum to the change of the action

BALABAN_CORE.tex, proof of `prop:localised-action`(i): "If `τ = (j, z)` is treated directly, Lemma `lem:direct-division`
for the function `F ≔ −β_jA(φ_jh^{(j)}_z, ·)` of the configuration on `X'`, a polynomial in its entries which is
invariant under the gauge transformations, gives the same identity with the constituents of the second kind."

`KAction_division`: with `G(𝐀) ≔ A(w, e^{ia₀𝐀}U₁)` (holomorphic in `𝐀`, `analyticAt_actionW_expMul`), `D^a_□(t)` is the
derivative of `G` at `t𝓗` in the direction `ζ_□𝓗` (`Da_eq_fderiv`); since `Σ_□ζ_□ = 1` the sum over `□` is the derivative
in the direction `𝓗`, that is the derivative of `t ↦ G(t𝓗)`, and its integral over `[0, 1]` is `G(𝓗) − G(0)`. The
action is invariant under the gauge transformations (`actionW_gauge`), so that
`Σ_□𝖪_{(τ,□)} = −β_j(A(w, U_n) − A(w, U₁))` for `U_n = (e^{ia₀𝓗}U₁)^u`. -/

open Set Filter Topology
open scoped Matrix.Norms.L2Operator Interval

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete StepCubes

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **The constituents of the second kind of a term sum to the change of its action** (see the module
documentation). -/
theorem KAction_division {S : SeqDom} {n : ℕ} (β : ℝ) (φ : Site (SequenceAverages.N0 S) → ℝ) (j : ℕ)
    (z : Site (SequenceAverages.N0 S)) (U₁ : Config N (SequenceAverages.N0 S)) (H : Form1 N (SequenceAverages.N0 S))
    (hζ : ∀ y, ∑ i : GIdx S n, zetaSite i y = 1)
    {Un : Config N (SequenceAverages.N0 S)}
    (hUn : ∃ u : Site (SequenceAverages.N0 S) → Matˣ, Un = (expMul (aC S) H U₁).gauge u) :
    ∑ i : GIdx S n, KAction β φ j z i U₁ H =
      -(β : ℂ) * (actionW (fun x => φ x * hBase S.L j z x) Un - actionW (fun x => φ x * hBase S.L j z x) U₁) := by
  classical
  set wt : Site (SequenceAverages.N0 S) → ℝ := fun x => φ x * hBase S.L j z x with hwt
  set G : Form1 N (SequenceAverages.N0 S) → ℂ := fun A => actionW wt (expMul (aC S) A U₁) with hGd
  have hGan : ∀ A, AnalyticAt ℂ G A := fun A => analyticAt_actionW_expMul (aC S) wt U₁ A
  -- `D^a_□(t) = ∂G(t𝓗)(ζ_□𝓗)`, and the sum over `□`
  have hDa : ∀ (i : GIdx S n) (t : ℂ), DirectAction.Da (a0 S) wt U₁ H (zetaSite i) t =
      fderiv ℂ G (t • H) (fun μ y => ((zetaSite i y : ℝ) : ℂ) • H μ y) := fun i t => by
    rw [DirectAction.Da_eq_fderiv]
    have e : DirectAction.zform t 0 (zetaSite i) H = t • H := by
      funext μ y; simp [DirectAction.zform]
    rw [e]
  have hsum : ∀ t : ℂ, ∑ i : GIdx S n, DirectAction.Da (a0 S) wt U₁ H (zetaSite i) t = fderiv ℂ G (t • H) H :=
    fun t => by
      simp only [hDa]
      rw [← map_sum]
      congr 1
      funext μ y
      simp only [Finset.sum_apply]
      rw [← Finset.sum_smul, ← Complex.ofReal_sum, hζ y, Complex.ofReal_one, one_smul]
  -- the derivative of `t ↦ G(t𝓗)`
  have hF : ∀ s : ℂ, HasDerivAt (fun s : ℂ => G (s • H)) (fderiv ℂ G (s • H) H) s := fun s => by
    have hl : HasDerivAt (fun s : ℂ => s • H) H s := by simpa using (hasDerivAt_id s).smul_const H
    exact (hGan (s • H)).differentiableAt.hasFDerivAt.comp_hasDerivAt s hl
  have hcont : Continuous fun t : ℝ => fderiv ℂ G ((t : ℂ) • H) H := by
    have hc : Continuous fun s : ℂ => fderiv ℂ G (s • H) H := by
      have hG' : AnalyticOnNhd ℂ G Set.univ := fun A _ => hGan A
      have hfd := (hG'.fderiv).continuousOn.comp_continuous
        (continuous_id.smul (continuous_const : Continuous fun _ : ℂ => H)) (fun s => Set.mem_univ _)
      exact (ContinuousLinearMap.apply ℂ _ H).continuous.comp hfd
    exact hc.comp Complex.continuous_ofReal
  have hFTC : ∫ t in (0 : ℝ)..1, fderiv ℂ G ((t : ℂ) • H) H = G H - G 0 := by
    have := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t : ℝ => G ((t : ℂ) • H))
      (fun t _ => (hF (t : ℂ)).comp_ofReal) (hcont.intervalIntegrable 0 1)
    simpa using this
  -- the action of the moved configuration
  have hG0 : G 0 = actionW wt U₁ := by
    show actionW wt (expMul (aC S) 0 U₁) = _
    congr 1
    funext μ x
    simp [expMul]
  obtain ⟨u, rfl⟩ := hUn
  rw [actionW_gauge]
  unfold KAction
  rw [← Finset.mul_sum]
  congr 1
  rw [← intervalIntegral.integral_finsetSum fun i _ => ?_]
  · have e : (fun t : ℝ => ∑ i : GIdx S n, DirectAction.Da (a0 S) (fun x => φ x * hBase S.L j z x) U₁ H
        (zetaSite i) (t : ℂ)) = fun t : ℝ => fderiv ℂ G ((t : ℂ) • H) H := funext fun t => hsum (t : ℂ)
    rw [e, hFTC, hG0]
  · have hci : Continuous fun t : ℝ => DirectAction.Da (a0 S) wt U₁ H (zetaSite i) (t : ℂ) := by
      simp only [hDa]
      have hG' : AnalyticOnNhd ℂ G Set.univ := fun A _ => hGan A
      have hfd := (hG'.fderiv).continuousOn.comp_continuous
        ((Complex.continuous_ofReal).smul (continuous_const : Continuous fun _ : ℝ => H)) (fun s => Set.mem_univ _)
      exact (ContinuousLinearMap.apply ℂ _ (fun μ y => ((zetaSite i y : ℝ) : ℂ) • H μ y)).continuous.comp hfd
    exact hci.intervalIntegrable 0 1

end RetainedSmallField
end CoreLean
