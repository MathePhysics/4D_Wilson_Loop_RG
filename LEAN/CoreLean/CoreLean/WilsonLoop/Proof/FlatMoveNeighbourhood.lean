module

import CoreLean.WilsonLoop.Core.CurrentLinearPart
public import CoreLean.WilsonLoop.Core.SpaceStability
public import CoreLean.WilsonLoop.Proof.StepNeighbourhood

/-!
# Small moves about a real centre — [WL] `eq:space-of-step`

## Main statements

* `IsPairSpaceRep.isStepNbhdRep` passes from the closed bounds of Core `def:pair-space` to
  the open neighbourhood of the same real part when the three radii have strict margins.
* `PairOn.move_ofCurrent_univ` identifies both entries of a move with zero scalar field
  on the whole torus.
* `mem_stepNbhd_of_shift_of_real_rep` puts the moved configuration with its current in
  the neighbourhood about the original centre on every restriction.

## Implementation notes

For [WL] `lem:word-expansion` on a term without large-field regions we assume a real
representative with gauges on boxes, small plaquettes and a small current in divergence
form. We apply Core `prop:space-stability`(i) before restricting, since
`eq:current-expansion` identifies the second entry on interior bonds. The enlarged
divergence bound itself witnesses the strict size condition.

## References

* [WL] `eq:space-of-step`, `eq:expansion-condition`, `lem:word-expansion`.
* Core `def:pair-space`, `eq:shift-domain`, `eq:moved-pair`, `prop:space-stability`(i).
-/

public section

open Finset

namespace CoreLean.WilsonLoop

section

variable {N : ℕ} {G : GaugeGroup N} {C : CubeSystem} {k : ℕ}

/-- A representative satisfying Core `def:pair-space`(i)–(iii) with strict room in the
plaquette, form and divergence bounds satisfies [WL] `eq:space-of-step` with the same
logarithm, about its real part extended by the identity. -/
theorem IsPairSpaceRep.isStepNbhdRep {X : Finset (Site C.size)} {q : PairOn N X}
    {V : SupportField G X} {A' : Form1 N C.size} {βd Br α₀ α₁ γ cF a : ℝ}
    (h : IsPairSpaceRep C G βd Br k α₀ α₁ γ q V A')
    (h₀ : α₀ < cF * a) (h₁ : α₁ < a) (hγ : 0 ≤ γ) (hγa : γ < a) :
    IsStepNbhdRep G C.toScales βd cF k a (V.extend 1).toConfig q A' where
  eq b := by rw [SupportField.toConfig_extend_of_mem V b.2, h.eq]
  form_mem := h.form_mem
  form_lt b hb := (h.form_le b hb).trans_lt h₁
  grad_lt x μ ν hp := (h.grad_le x μ ν hp).trans_lt h₁
  plaq_lt x μ ν hμν hp :=
    (h.plaq_pair_le x μ ν hμν hp).trans_lt <| mul_lt_mul_of_pos_right h₀
      (sq_pos_of_pos (div_pos (C.spacing_pos 0) (C.spacing_pos k)))
  J_mem := h.J_mem
  size := ⟨γ, hγ, hγa, h.size⟩

/-- On the torus every bond is interior, so the move of a configuration with its current
by `A` and `ψ' = 0` has the actual current of the moved configuration (Core
`eq:moved-pair`, [WL] `lem:word-expansion`). -/
theorem PairOn.move_ofCurrent_univ {n : ℕ} [NeZero n] (a : ℂ) (hG : G.LieInput)
    (A : Form1 N n) (U : Config N n) :
    (PairOn.ofCurrent a hG univ U).move a hG A 0 =
      PairOn.ofCurrent a hG univ (expMul a A U) := by
  ext b : 2
  · exact PairOn.move_ofCurrent_U A U b
  · exact PairOn.move_ofCurrent_J A U b (mem_innerBondsIn_univ b.1)

end

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]
  [ConnectedSpace G.carrier] {C : CubeSystem} (Q : PairSpaceParams N C G)
  {k : ℕ} (U : GField G C.size)

/-- The real-centre case of the domain estimate for [WL] `lem:word-expansion`.
The small real representative at scale `k` is assumed here (expected from Core
`prop:membership-background` and `prop:chain-membership`). We also assume a radius
`a ≤ c₁₃` (expected from `eq:step-radius` at small coupling), a shift in the complexified
Lie algebra of size `ρ` (expected from `eq:localised-h-size`) and the consequence
`(C₂₂ / cF) ρ ≤ a / 2` of
`eq:expansion-condition`. Then the moved pair satisfies `eq:space-of-step` about `U` on
every restriction. This treats the term without large-field regions. -/
theorem mem_stepNbhd_of_shift_of_real_rep (cF a δ ρ : ℝ) (A : Form1 N C.size)
    (hk : k ≤ C.k) (hcF : 0 < cF) (hcF₁ : cF ≤ 1) (ha : 0 < a)
    (ha₁₃ : a ≤ spaceStabilityC13 N) (hδ : 0 ≤ δ) (hδa : δ ≤ cF * a / 4)
    (hρ : 0 ≤ ρ) (hρa : spaceStabilityC22 N / cF * ρ ≤ a / 2)
    (hU : IsPairSpaceRep C G Q.βd Q.Br k δ 0 δ
      (PairOn.ofCurrent (C.spacing 0) Q.setting.hG univ U.toConfig)
      (SupportField.restrict univ U) 0)
    (hA : ∀ μ x, A μ x ∈ G.lieC)
    (hs : IsShiftOfSize C.toScales U.toConfig univ k Q.βd ρ A 0)
    (X : Finset (Site C.size)) :
    PairOn.ofCurrent (C.spacing 0) Q.setting.hG X (expMul (C.spacing 0) A U.toConfig) ∈
      stepNbhd G C.toScales Q.βd cF k a U.toConfig X := by
  -- Keep a strict margin even at equality in the expansion condition.
  have hca : cF * a ≤ a := mul_le_of_le_one_left ha.le hcF₁
  have hcost : spaceStabilityC22 N * ρ ≤ cF * a / 2 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hcF] at hρa
    linarith only [hρa]
  have hsmall : 2 * ρ < a := by
    have hten := mul_le_mul_of_nonneg_right (ten_le_spaceStabilityC22 (N := N)) hρ
    linarith only [hten, hcost, hca, ha]
  have hmargin : δ + spaceStabilityC22 N * ρ < cF * a := by
    linarith only [hδa, hcost, mul_pos hcF ha]
  have hδc : δ + 0 ≤ spaceStabilityC13 N := by linarith only [hδa, hca, ha, ha₁₃]
  have hρc : ρ ≤ spaceStabilityC13 N := by linarith only [hsmall, hρ, ha₁₃]
  -- Apply stability with real part U and zero initial logarithm on the whole torus.
  have hs' : IsShiftOfSize C.toScales ((SupportField.restrict univ U).extend 1).toConfig
      univ k Q.βd ρ A 0 := by
    rwa [SupportField.extend_restrict_univ]
  obtain ⟨A', hm⟩ := hU.exists_move Q (ψ := 0) hk hδ le_rfl hδc hρc hA
    (fun _ ↦ GaugeGroup.lie_subset_lieC G.zero_mem_lie) hs'
  have hsize := add_nonneg hδ (mul_nonneg (spaceStabilityC22_pos (N := N)).le hρ)
  have hrep := hm.isStepNbhdRep hmargin (by rwa [zero_add]) hsize (hmargin.trans_le hca)
  rw [SupportField.extend_restrict_univ, PairOn.move_ofCurrent_univ] at hrep
  -- Restrict only after identifying the current on every bond.
  have hmem := PairOn.restrict_mem_stepNbhd (mem_stepNbhd.mpr ⟨A', hrep⟩) (subset_univ X)
  rwa [PairOn.restrict_ofCurrent] at hmem

end CoreLean.WilsonLoop
