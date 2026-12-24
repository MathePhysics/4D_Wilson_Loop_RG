module

public import CoreLean.LALocality

@[expose] public section

/-! # The functions of the constituents of the second kind read the configuration on `X'`

`𝖪_𝔠 = −β_j∫₀¹𝖣^a(t) dt` reads the moved configuration `e^{ia₀(t + τζ)𝓗}U` at the bonds starting in `X' = cubeX`, the
weight `φ_jh^{(j)}_z` vanishing at the other plaquettes (`KAction_congr`). The moved configuration at such a bond is
`e^{…}U(b)`, so two configurations which agree at the bonds starting in `X'` give the same function
(`KAction_congr_U`): the function of a constituent of the second kind at a pair depends on the restriction of the pair
to a set containing `X'` only.
* `KAction_congr_U`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete MultiscaleAverages

variable {N : ℕ} [NeZero N]

/-- **`𝖪_𝔠` of the second kind reads the configuration at the bonds starting in `X'`** (see the module
documentation). -/
theorem KAction_congr_U {S : SeqDom} {n : ℕ} (β : ℝ) (φ : Site (SequenceAverages.N0 S) → ℝ) (j : ℕ)
    (z : Site (SequenceAverages.N0 S)) (i : GIdx S n) {U U' : Config N (SequenceAverages.N0 S)}
    (hUU : ∀ μ y, y ∈ DirectAction.cubeX S.L j z → U μ y = U' μ y) (H : Form1 N (SequenceAverages.N0 S)) :
    KAction β φ j z i U H = KAction β φ j z i U' H := by
  unfold KAction DirectAction.Da
  refine congrArg (fun r : ℂ => -(β : ℂ) * r) (intervalIntegral.integral_congr fun t _ => ?_)
  have hV : ∀ τ : ℂ, ∀ ρ y, y ∈ DirectAction.cubeX S.L j z →
      expMul ((a0 S : ℝ) : ℂ) (DirectAction.zform (t : ℂ) τ (zetaSite i) H) U ρ y =
        expMul ((a0 S : ℝ) : ℂ) (DirectAction.zform (t : ℂ) τ (zetaSite i) H) U' ρ y := fun τ ρ y hy => by
    simp only [expMul, hUU ρ y hy]
  have hf : (fun τ : ℂ => actionW (fun x => φ x * hBase S.L j z x)
      (expMul ((a0 S : ℝ) : ℂ) (DirectAction.zform (t : ℂ) τ (zetaSite i) H) U)) =
      fun τ : ℂ => actionW (fun x => φ x * hBase S.L j z x)
        (expMul ((a0 S : ℝ) : ℂ) (DirectAction.zform (t : ℂ) τ (zetaSite i) H) U') := by
    funext τ
    unfold actionW
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => ?_
    by_cases hx : hBase S.L j z x = 0
    · simp [hx]
    · have h0 := corner_mem_cubeX S.Lpos hx (d := 0) fun κ => by rw [Pi.zero_apply, Blocks.cd_zero]; omega
      rw [add_zero] at h0
      have hμ := corner_mem_cubeX S.Lpos hx (DirectAction.cd_unit_le' μ)
      have hν := corner_mem_cubeX S.Lpos hx (DirectAction.cd_unit_le' ν)
      simp only [actionTerm, plaq_eq, hV τ μ x h0, hV τ ν x h0, hV τ ν _ hμ, hV τ μ _ hν]
  rw [hf]

end RetainedSmallField
end CoreLean
