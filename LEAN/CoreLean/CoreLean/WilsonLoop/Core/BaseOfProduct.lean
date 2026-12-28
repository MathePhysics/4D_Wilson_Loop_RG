module

public import CoreLean.WilsonLoop.Core.ConstructionPairs
public import CoreLean.WilsonLoop.Core.MovedPairConfig

/-!
# The base of a pair which is formed over another one

Core (`Continuum Limit Drafts/BALABAN_CORE.tex`) `def:evaluation-pairs`: in the formations (iii)–(v)
the configuration of the new pair is `e^{ia₀𝐀}𝐔`, and its field of the move is `𝔄'` with
`e^{ia₀𝔄'} = e^{ia₀𝐀}e^{ia₀𝔄}`.  So its base `e^{-ia₀𝔄'}e^{ia₀𝐀}𝐔 = e^{-ia₀𝔄}𝐔` is that of the pair
over which it is formed, and the condition (E4) of the current of the base, which the kinds (iv) and
(v) ask, passes from the pair to the new one. This is the first step in the proof of
`lem:base-current`(iii), “the pair has the base of `P'`”.

## Main statements

* `PairOn.eqOnBondsIn_base`: the bases agree on the bonds of `X`.
* `HasBaseCurrentConditions.of_isMoveFieldProduct`: (E4) for the current of the base of the new
  pair.
* `isMoveFieldProduct_movedForm`: the field of the move exists for small fields.

## References

* Core `def:evaluation-pairs`, `lem:base-current`.
-/

@[expose] public section

open Finset Complex

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open LatticePaths

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **The base is unchanged by a formation** (Core `def:evaluation-pairs`): for
`𝐔' = e^{ia𝐀}𝐔` and `e^{ia𝔄'} = e^{ia𝐀}e^{ia𝔄}` on the bonds of `X`, the configurations
`e^{-ia𝔄'}𝐔'` and `e^{-ia𝔄}𝐔` agree there. -/
theorem PairOn.eqOnBondsIn_base {n : ℕ} [NeZero n] {X : Finset (Site n)} {a : ℂ}
    {q q' : PairOn N X} {A 𝔄 𝔄' : Form1 N n}
    (hU : ∀ b, q'.U b = expU ((I * a) • A b.1.1 b.1.2) * q.U b)
    (h𝔄 : IsMoveFieldProduct a X A 𝔄 𝔄') : EqOnBondsIn X (q'.base a 𝔄') (q.base a 𝔄) := by
  intro b hb
  simp only [base, expMul, Pi.neg_apply, smul_neg, toConfig_of_mem _ hb, hU]
  rw [← expU_inv, ← expU_inv, h𝔄 b hb]
  group

section Pair

variable [NeZero N] {C : CubeSystem} {G : GaugeGroup N} {P : PairSpaceParams N C G}
  {Ω : ℕ → Finset (Site C.size)} {bd : LayerBounds} {j : ℕ} {X : Finset (Site C.size)}
  {q q' : PairOn N X} {U : SupportField G X} {A 𝔄 𝔄' : Form1 N C.size}

/-- (E4) reads the second entry at the interior bonds only. -/
theorem HasLayerDivergenceConditions.congr {J J' : bondsIn X → Matrix (Fin N) (Fin N) ℂ}
    (h : HasLayerDivergenceConditions P Ω bd j U J)
    (hJ : ∀ b : bondsIn X, b.1 ∈ innerBondsIn X → J' b = J b) :
    HasLayerDivergenceConditions P Ω bd j U J' :=
  let ⟨F, hF, hs⟩ := h
  ⟨F, { hF with eq := fun b hb ↦ (hJ ⟨b, _⟩ hb).trans (hF.eq b hb) }, hs⟩

/-- **(E4) of the current of the base passes to a pair which is formed over the pair** at the same
scale and on the same domain. This is the first step in the proof of Core
`lem:base-current`(iii), “the pair has the base of `P'`”. -/
theorem HasBaseCurrentConditions.of_isMoveFieldProduct
    (h : HasBaseCurrentConditions P Ω bd j q U 𝔄)
    (hU : ∀ b, q'.U b = expU ((I * C.spacing 0) • A b.1.1 b.1.2) * q.U b)
    (h𝔄 : IsMoveFieldProduct (C.spacing 0) X A 𝔄 𝔄') :
    HasBaseCurrentConditions P Ω bd j q' U 𝔄' :=
  HasLayerDivergenceConditions.congr (P := P) (U := U) h fun _ hb ↦
    current_congr_of_eqOnBondsIn _ _ (PairOn.eqOnBondsIn_base hU h𝔄) hb

end Pair

/-- **The field of the move of a formation exists for small fields**: `𝔄' = movedForm a 𝐀 𝔄` if
`a‖𝐀‖, a‖𝔄‖ ≤ 1/32` on the bonds of `X` and both have their values in `𝔤^c`. -/
theorem isMoveFieldProduct_movedForm [NeZero N] {n : ℕ} [NeZero n] {G : GaugeGroup N}
    (hG : G.LieInput) {a : ℝ} (ha : 0 < a) {X : Finset (Site n)} {A 𝔄 : Form1 N n}
    (hA : ∀ b ∈ bondsIn X, a * ‖A b.1 b.2‖ ≤ 1 / 32)
    (h𝔄 : ∀ b ∈ bondsIn X, a * ‖𝔄 b.1 b.2‖ ≤ 1 / 32) (hAC : ∀ b ∈ bondsIn X, A b.1 b.2 ∈ G.lieC)
    (h𝔄C : ∀ b ∈ bondsIn X, 𝔄 b.1 b.2 ∈ G.lieC) :
    IsMoveFieldProduct a X A 𝔄 (movedForm a A 𝔄) := fun b hb ↦
  (RetainedSmallField.psi_bond hG ha (hA b hb) (h𝔄 b hb) (hAC b hb) (h𝔄C b hb)).1

end CoreLean.WilsonLoop
