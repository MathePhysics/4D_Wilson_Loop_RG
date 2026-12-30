module

public import CoreLean.WilsonLoop.Core.SecondClassDensitySmall
public import CoreLean.WilsonLoop.Proof.DensityTermsInBody

/-!
# The bound of the terms of the densities of the construction

Core (`BALABAN_CORE.tex`), `lem:component-cost`, "The terms of the label": the densities of the construction have the property `StepFrame.HasTermsBound`, the hypothesis of `lem:second-class-factor` in `Core.SecondClassSmall`, for every number `E₁` which is at least a number `B(β')` of the construction.

* `StepFrame.IsStepDensity.exists_hasTermsBound`: the statement.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators _root_.CoreLean.RetainedGauge _root_.CoreLean.RetainedVariational PairConcrete RetainedSmallField RetainedUnit WalkFamilies
  _root_.CoreLean.Blocks Cubes CubeGrid Label _root_.CoreLean.GaugeGroup

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] [ConnectedSpace G.carrier]

/-- **The densities of the construction have the bound of the terms** (Core, `lem:component-cost`; the remark after `prop:lower-scale-chain`: `E₁` is at least a number of the construction). The numbers `ᾱ`, `τ`, and `B` depend on the constants of the construction, not on the cube system or the density. -/
theorem StepFrame.IsStepDensity.exists_hasTermsBound (hsimple : G.IsSimple) (R₀ : SeqDom) (hL : 49 ≤ R₀.L) {h : ℕ} (hLh : R₀.L = 2 * h + 1) (hh : 1 ≤ h) :
    ∃ Mc : ℕ, ∀ {P₀ : DerivedConstants G.lieInput_of_compactSpace R₀.L}, P₀.Good → PairGridGood G G.lieInput_of_compactSpace G.isClosed_mats G.isConnected_carrier h hh P₀ → ∃ m₀ : ℕ,
    ∀ {βd : ℝ}, βd ≤ P₀.βb → ∀ (Br : ℝ) (mc eM : ℕ), Mc ≤ R₀.L ^ mc → m₀ ≤ eM →
    ∀ {ᾱ₀ ᾱ₁ κ E₀ : ℝ}, 0 < ᾱ₀ → 0 < ᾱ₁ → polarisationKappa ≤ κ → kappaC + 1 ≤ κ → 0 < E₀ → ∀ (ref : RefNumbers), ((R₀.L : ℝ) ^ eM)⁻¹ ≤ ref.δ₆ → ∀ CJ cρ cr : ℝ, 0 < CJ → 0 < cρ → cρ ≤ 1 → 0 < cr →
    ∃ (ᾱ τ : ℝ) (B : ℝ → ℝ), 0 < ᾱ ∧ 0 < τ ∧ (∀ β', 0 ≤ B β') ∧
      ∀ C : CubeSystem, C.L = R₀.L → C.eM = eM → ∀ Φ : StepFrame C G, Φ.HasClass → Φ.c.minimiser.IsMinimalOrbit Φ.c.hr Φ.c.hG → Φ.Pd.HasNumbers P₀ βd Br mc →
        Φ.Q₀.P.ϱ ≤ Φ.Q₀.layer.ϱb → 2 * (27 + C.L) * C.L ^ Φ.Q₀.mc ≤ C.L ^ C.eM → 27 ≤ Φ.R₁ → Φ.c.κ = κ → Φ.c.ᾱ₀ = ᾱ₀ → Φ.c.ᾱ₁ = ᾱ₁ → Φ.c.E₀ = E₀ → Φ.ref = ref → Φ.ρ.CJ = CJ → Φ.ρ.c = cρ →
        (∀ i, 0 < Φ.ρ.ρ₀ i) → Monotone Φ.ρ.ρ₀ → (∀ j (hj : j ≤ C.k), 1 ≤ j → ∀ F, Φ.Sp.regularPairs Φ.c j hj F = pairSpace Φ.Pd j ((C.pi j hj).unionSites F) Φ.c.ᾱ₀ Φ.c.ᾱ₁ Φ.c.ᾱ₀) →
        32 * (C.M : ℝ) ≤ Φ.ℓr → Φ.ℓr ≤ ellT C.L C.mT →
      ∀ {n : ℕ} {Rf : ∀ j (hj : j ≤ C.k), RTermFamily N (C.pi j hj)} {ϱ : Density C G n}, Φ.IsStepDensity Rf ϱ → (∀ i ≤ n, 24 ≤ C.R i) → (∀ i ≤ n, Φ.D₀.toSeqDom.Ω i = Set.univ) →
        (∀ i ≤ n, 0 < Φ.ρ.ρ₁ i ∧ Φ.ρ.ρ₁ i ≤ τ ∧ Φ.ρ.ρ₁ i ≤ τ * Φ.c.ᾱ₀ ∧ Φ.ρ.ρ₁ i ≤ Φ.c.ᾱ₁ ∧ Φ.ρ.ρ₀ i ≤ CJ * Φ.c.ᾱ₀ ∧ cr * Φ.s.ĝ i ≤ Φ.ρ.ρ₀ i ∧ 0 < Φ.s.ĝ i ∧ Φ.s.ĝ i ≤ 1 ∧ 0 < Φ.c.Ec i) →
        (∀ i ≤ n, 0 ≤ Φ.c.ϱ i) → ∀ β' ∈ Set.Ioc 0 βd, ∀ E₁ α : ℝ, B β' ≤ E₁ → α ≤ ᾱ → Φ.HasTermsBound α E₁ β' ϱ := by
  obtain ⟨Mc, H⟩ := StepFrame.IsStepDensity.exists_norm_termsIn_le (G := G) hsimple R₀ hL hLh hh
  refine ⟨Mc, fun {P₀} hP₀ hpg => ?_⟩
  obtain ⟨m₀, H⟩ := H hP₀ hpg
  refine ⟨m₀, fun {βd} hβd Br mc eM hMc hm {ᾱ₀ ᾱ₁ κ E₀} hᾱ₀ hᾱ₁ hκ hκ1 hE₀ ref href CJ cρ cr hCJ hcρ hcρ1 hcr => ?_⟩
  obtain ⟨ᾱ, τ, B, hᾱ, hτ, hB, H⟩ := H hβd Br mc eM hMc hm hᾱ₀ hᾱ₁ hκ hκ1 hE₀ ref href CJ cρ cr hCJ hcρ hcρ1 hcr
  refine ⟨ᾱ, τ, B, hᾱ, hτ, hB, ?_⟩
  intro C hCL hCe Φ hcl hK hPn hϱ hM hR₁ hΦκ hΦ₀ hΦ₁ hΦE hΦr hΦJ hΦc h0 hmono hreg hℓ₁ hℓ₂ n Rf ϱ hϱd hR hΩ hrad hϱ0 β' hβ' E₁ α hE hα ℓ hs Y U hU
  have hL1 : (1 : ℝ) < C.L := by
    rw [hCL]
    exact_mod_cast (by omega : 1 < R₀.L)
  refine (H C hCL hCe Φ hcl hK hPn hϱ hM hR₁ hΦκ hΦ₀ hΦ₁ hΦE hΦr hΦJ hΦc h0 hmono hreg hℓ₁ hℓ₂ hϱd hR hΩ hrad ℓ hs { hU with regular := hU.regular.mono hα } β' hβ').trans (sum_le_sum fun i _ => ?_)
  have h1 : 0 ≤ 1 / (1 - (C.L : ℝ) ^ (-β')) := (one_div_pos.2 (sub_pos.2 (Real.rpow_lt_one_of_one_lt_of_neg hL1 (neg_lt_zero.2 hβ'.1)))).le
  have h2 : 0 ≤ ∑ l ∈ Icc 1 ((i : ℕ) + 1), (Φ.s.ĝ l ^ 2)⁻¹ * (Φ.c.Ec l + Φ.c.ϱ l) := sum_nonneg fun l hl => by
    have hl := (mem_Icc.1 hl).2.trans i.2
    obtain ⟨-, -, -, -, -, -, -, -, h3⟩ := hrad l hl
    exact mul_nonneg (by positivity) (add_nonneg h3.le (hϱ0 l hl))
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hE (add_nonneg h1 h2)) (Nat.cast_nonneg _)

end CoreLean.WilsonLoop

end
