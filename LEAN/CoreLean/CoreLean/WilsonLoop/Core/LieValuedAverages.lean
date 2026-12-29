module

public import CoreLean.BlockFormWideTorusPositivity
public import CoreLean.RetainedBaseFieldBounds
public import CoreLean.RetainedLandauOperatorsLayerWide
public import CoreLean.RetainedUnitLinearisingStep
public import CoreLean.WilsonLoop.GaugeGroup.Logarithm

/-!
# The linearised averages at a regular base preserve the Lie algebra

At a gauge field the averages of the forms with values in `𝔤` have values in `𝔤`, where the averages
are defined (Core, `def:operators`(i), `prop:relative-average`(i); `Continuum Limit
Drafts/BALABAN_CORE.tex`).  Upstream proves this for fields with small plaquettes, below a threshold
which its theorems choose.  This file states it at a fixed constant for the fields with the bounds
`eq:base-setting` on a support, so that a theorem at fixed numbers can take it as a hypothesis, next
to `HasPairData` (`Core/PairData.lean`).

## Main definitions

* `CoreLean.WilsonLoop.HasLieValuedAverages hG L c`: the linearised averages at a gauge field with
  the bounds `eq:base-setting` for a constant `α₀ ≤ c` on a support preserve the forms with values
  in `𝔤`.

## Main statements

* `CoreLean.WilsonLoop.exists_hasLieValuedAverages`: it holds for some `c > 0`, for `L ≥ 3`.

## References

* Core, `def:operators`(i), `prop:relative-average`(i), `eq:base-setting`.
-/

@[expose] public section

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SequenceAverages SequenceIndex WalkLocal

variable {N : ℕ} {G : GaugeGroup N}

/-- **The linearised averages at a regular base preserve the forms with values in `𝔤`** (Core,
`def:operators`(i)), at a fixed constant `c`: for every sequence of domains with the scale factor
`L` and `RM ≥ 4L`, every wide Dirichlet domain `Ω` and every gauge field `U` with the bounds
`eq:base-setting` on `Ω` for a constant `α₀ ≤ c`, `Q(U)A` has values in `𝔤` if `A` has. -/
def HasLieValuedAverages (hG : G.LieInput) (L : ℕ) (c : ℝ) : Prop :=
  ∀ (S : SeqDom), S.L = L → 4 * S.L ≤ S.R * S.L ^ S.mM →
    ∀ (Ω : Set (Tor (ellT S.L S.mT))), S.IsWide Ω →
    ∀ (U : Config N (SequenceAverages.N0 S)), (∀ i x, U i x ∈ G.carrier) →
    ∀ α₀, 0 ≤ α₀ → α₀ ≤ c → RetainedBaseFieldBounds (S := S) hG (S.ef ⁻¹' Ω) U α₀ →
    ∀ A : Form1 N (SequenceAverages.N0 S), (∀ i x, A i x ∈ G.lie) → ∀ b,
      Qseq S (fun _ ↦ True) (fun W : (Matrix (Fin N) (Fin N) ℂ)ˣ ↦
        LogM (W : Matrix (Fin N) (Fin N) ℂ)) U A b ∈ G.lie

/-- `HasLieValuedAverages` holds for the smaller constants. -/
theorem HasLieValuedAverages.mono {hG : G.LieInput} {L : ℕ} {c c' : ℝ}
    (h : HasLieValuedAverages hG L c) (hc : c' ≤ c) : HasLieValuedAverages hG L c' :=
  fun S hSL hRM Ω hΩ U hU α₀ hα₀ hα₀c ↦ h S hSL hRM Ω hΩ U hU α₀ hα₀ (hα₀c.trans hc)

/-- **The linearised averages at a regular base preserve the forms with values in `𝔤`**, for
`L ≥ 3` and a constant `c > 0` which depends on `L` and `G` only
(upstream's `Qseq_mem_lie_of_plaquettes_uniform_on_active`). -/
theorem exists_hasLieValuedAverages [NeZero N] [CompactSpace G.carrier] (hG : G.LieInput) {L : ℕ}
    (hL : 3 ≤ L) : ∃ c > 0, HasLieValuedAverages hG L c := by
  obtain ⟨c, hc, h⟩ :=
    BlockFormDirichlet.LayerBump.Qseq_mem_lie_of_plaquettes_uniform_on_active G G.isClosed_mats hG
      L hL
  refine ⟨c, hc, fun S hSL hRM Ω hΩ U hU α₀ hα₀ hα₀c hb A hA b ↦
    h S hSL hRM (fun _ hl ↦ RetainedUnit.four_h_le_nn S hl) U hU hα₀ hα₀c (S.ef ⁻¹' Ω)
      (BlockFormDirichlet.rowBox_subset_wide
        (retained_landau_wide_domain_conditions Ω hΩ).1 hRM) (fun j hj ↦ ?_) A hA b⟩
  rw [Set.inter_comm]
  exact (hb j hj).1

end CoreLean.WilsonLoop
