module

public import CoreLean.DomainPair1
public import CoreLean.DomainPair3

@[expose] public section

/-! # `lem:domain-pair`: the derived minimiser of `Y` is `(𝐔^Y)^{w_B}`

BALABAN_CORE.tex (`959793639893`), after `def:domain-pair`: "By `eq:derived-minimiser` and `eq:moved-minimiser`,
`U_{n+1,Y}(𝐔; U) = (𝐔^Y)^{w_B}` and `U_{n+1,Y}(U; U) = U₀`, so that the condition (iv) of Definition `def:pair-space`
bounds …".

The derived minimiser `U_{n+1,Y}(𝐔; U)` is the configuration of the chart of `derivedSeq` chosen in its definition
(`derivedMinimiserOn_of_chart`); a chart of the minimal sequence of `Y` in the form of `lem:layer-pair` (the localised
sequence of `univSeq S n`) gives one (`supportChart_transport` along `localisedSeq_univ`, `SupportChart.toDerived`), and
the chosen chart gives back a chart `c` of the localised sequence with `c.critical.gauge c.wB` its configuration.
* `derivedMinimiser_localised`. -/

open Set

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete
  RetainedVariational RetainedGauge MultiscaleAverages Logarithm BlockFormDirichlet BlockPaths WalkLocal

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

/-- **The derived minimiser of `Y` is `𝐔^Y` transformed by `w_B`** for a chart of the localised sequence (see the module
documentation). -/
theorem derivedMinimiser_localised {hG : G.LieInput} (S : SeqDom) (Q : PairSetting hG S) (n : ℕ) (hn : n + 1 ≤ S.k)
    (hmc : Q.mc ≤ S.mM) (h27 : 27 ≤ S.R) (Y : Set (Tor (ellT S.L S.mT))) (Ux Vx : Config N (SequenceAverages.N0 S))
    (hne : Nonempty (SupportChart hG (localisedSeq (univSeq S n hn) Q.P.m₁ Q.mc (n + 1) Y hn hmc h27) Q.P Q.m₁_le Y
      (restrictSupport (retainedBaseReblock (localisedSeq (univSeq S n hn) Q.P.m₁ Q.mc (n + 1) Y hn hmc h27) Q.P.m₁
        Q.m₁_le (retained_base_cells (S := localisedSeq (univSeq S n hn) Q.P.m₁ Q.mc (n + 1) Y hn hmc h27) Q.m₁_le))
        (SeqDom.ef (retainedBaseReblock (localisedSeq (univSeq S n hn) Q.P.m₁ Q.mc (n + 1) Y hn hmc h27) Q.P.m₁
        Q.m₁_le (retained_base_cells (S := localisedSeq (univSeq S n hn) Q.P.m₁ Q.mc (n + 1) Y hn hmc h27) Q.m₁_le))
          ⁻¹' Y) Ux)
      (restrictSupport (retainedBaseReblock (localisedSeq (univSeq S n hn) Q.P.m₁ Q.mc (n + 1) Y hn hmc h27) Q.P.m₁
        Q.m₁_le (retained_base_cells (S := localisedSeq (univSeq S n hn) Q.P.m₁ Q.mc (n + 1) Y hn hmc h27) Q.m₁_le))
        (SeqDom.ef (retainedBaseReblock (localisedSeq (univSeq S n hn) Q.P.m₁ Q.mc (n + 1) Y hn hmc h27) Q.P.m₁
        Q.m₁_le (retained_base_cells (S := localisedSeq (univSeq S n hn) Q.P.m₁ Q.mc (n + 1) Y hn hmc h27) Q.m₁_le))
          ⁻¹' Y) Vx))) :
    ∃ c : SupportChart hG (localisedSeq (univSeq S n hn) Q.P.m₁ Q.mc (n + 1) Y hn hmc h27) Q.P Q.m₁_le Y
      (restrictSupport (retainedBaseReblock (localisedSeq (univSeq S n hn) Q.P.m₁ Q.mc (n + 1) Y hn hmc h27) Q.P.m₁
        Q.m₁_le (retained_base_cells (S := localisedSeq (univSeq S n hn) Q.P.m₁ Q.mc (n + 1) Y hn hmc h27) Q.m₁_le))
        (SeqDom.ef (retainedBaseReblock (localisedSeq (univSeq S n hn) Q.P.m₁ Q.mc (n + 1) Y hn hmc h27) Q.P.m₁
        Q.m₁_le (retained_base_cells (S := localisedSeq (univSeq S n hn) Q.P.m₁ Q.mc (n + 1) Y hn hmc h27) Q.m₁_le))
          ⁻¹' Y) Ux)
      (restrictSupport (retainedBaseReblock (localisedSeq (univSeq S n hn) Q.P.m₁ Q.mc (n + 1) Y hn hmc h27) Q.P.m₁
        Q.m₁_le (retained_base_cells (S := localisedSeq (univSeq S n hn) Q.P.m₁ Q.mc (n + 1) Y hn hmc h27) Q.m₁_le))
        (SeqDom.ef (retainedBaseReblock (localisedSeq (univSeq S n hn) Q.P.m₁ Q.mc (n + 1) Y hn hmc h27) Q.P.m₁
        Q.m₁_le (retained_base_cells (S := localisedSeq (univSeq S n hn) Q.P.m₁ Q.mc (n + 1) Y hn hmc h27) Q.m₁_le))
          ⁻¹' Y) Vx),
      derivedMinimiser S hG Q.P Q.mc (n + 1) hn Q.mc_le Q.m₁_le Y Ux Vx = c.critical.gauge c.wB := by
  classical
  have hS := localisedSeq_univ S n hn Q.P.m₁ Q.mc Y hmc h27
  obtain ⟨c₀⟩ := hne
  -- a derived chart
  obtain ⟨c₁, -⟩ := supportChart_transport (hG := hG) hS (P₁ := Q.P) (P₂ := Q.P) HEq.rfl (Y₁ := Y) (Y₂ := Y) HEq.rfl
    (hm₂ := Q.m₁_le) (restrict_heq hS HEq.rfl HEq.rfl HEq.rfl) (restrict_heq hS HEq.rfl HEq.rfl HEq.rfl) c₀
  -- the chart chosen by the derived minimiser
  obtain ⟨d, hd⟩ := derivedMinimiserOn_of_chart S hG Q.P Q.mc (n + 1) hn Q.mc_le Q.m₁_le Y c₁.toDerived
  -- back to the localised sequence
  have hS' := hS.symm
  obtain ⟨c, hc⟩ := supportChart_transport (hG := hG) hS' (P₁ := Q.P) (P₂ := Q.P) HEq.rfl (Y₁ := Y) (Y₂ := Y) HEq.rfl
    (hm₂ := Q.m₁_le) (restrict_heq hS' HEq.rfl HEq.rfl HEq.rfl) (restrict_heq hS' HEq.rfl HEq.rfl HEq.rfl) d.toSupport
  obtain ⟨h1, h2, -⟩ := chart_heq_critical hS' HEq.rfl HEq.rfl (restrict_heq hS' HEq.rfl HEq.rfl HEq.rfl)
    (restrict_heq hS' HEq.rfl HEq.rfl HEq.rfl) d.toSupport c hc
  refine ⟨c, ?_⟩
  show derivedMinimiserOn S hG Q.P Q.mc (n + 1) hn Q.mc_le Q.m₁_le Y _ _ = _
  rw [hd, eq_of_heq h1, eq_of_heq h2]
  rfl

end RetainedSmallField
end CoreLean

end
