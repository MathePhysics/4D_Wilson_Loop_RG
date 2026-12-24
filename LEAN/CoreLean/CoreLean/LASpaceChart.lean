module

public import CoreLean.DomainPair8
public import CoreLean.LAPairDef

@[expose] public section

/-! # A chart of the restriction of a representative in the sequence localised to `Y`

BALABAN_CORE.tex, proof of `prop:localised-action`(ii) and `lem:domain-pair`(i): a representative of the space of `Z`
restricted to `Y` has a chart of `lem:layer-pair` in the minimal sequence of `Y`, the sequence of `univSeq S n`
localised to `Y` (`domainPair_i_ii_v`). For `Y ⊂ Ω_{n+1}` this sequence is the sequence of `S` localised to `Y`
(`localisedSeq_of_subset`), and a chart of one is a chart of the other (`supportChart_transport`, `restrict_heq`)
(`spaceChart_of_univ`). With the representative, the gauges of the boxes, the forms of the second entry, and a chart,
the datum `SpaceChoice` exists (`spaceChoice_of_parts`).
* `spaceChart_of_univ`, `spaceChoice_of_parts`. -/

open Set
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedUnit

open Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge RetainedVariational MultiscaleAverages
  LatticePaths RelativeAverage AxialReference WalkLocal BlockFormDirichlet PairConcrete RemainderLocal BlockPaths
  AverageHolo ParamExp WalkFamilies WalkBridge RetainedSmallField

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **A chart in the minimal sequence of `Y` is a chart in the sequence of `S` localised to `Y`**, for `Y ⊂ Ω_{n+1}`. -/
theorem spaceChart_of_univ {hG : G.LieInput} {S : SeqDom} {n : ℕ} (Q : RetainedSmallField.PairSetting hG S)
    (hn : n < S.k) (hmc : Q.mc ≤ S.mM) (hRS : 27 ≤ S.R) {Yt : Set (Tor (ellT S.L S.mT))} (hYΩ : Yt ⊆ S.Ω (n + 1))
    (Ux Vx : Config N (SequenceAverages.N0 S))
    (hne : Nonempty (RetainedSmallField.SupportChart hG (localisedSeq (univSeq S n hn) Q.P.m₁ Q.mc (n + 1) Yt hn hmc hRS)
      Q.P Q.m₁_le Yt
      (restrictSupport (retainedBaseReblock (localisedSeq (univSeq S n hn) Q.P.m₁ Q.mc (n + 1) Yt hn hmc hRS) Q.P.m₁
          Q.m₁_le (retained_base_cells (S := localisedSeq (univSeq S n hn) Q.P.m₁ Q.mc (n + 1) Yt hn hmc hRS) Q.m₁_le))
        (SeqDom.ef (retainedBaseReblock (localisedSeq (univSeq S n hn) Q.P.m₁ Q.mc (n + 1) Yt hn hmc hRS) Q.P.m₁
          Q.m₁_le (retained_base_cells (S := localisedSeq (univSeq S n hn) Q.P.m₁ Q.mc (n + 1) Yt hn hmc hRS)
            Q.m₁_le)) ⁻¹' Yt) Ux)
      (restrictSupport (retainedBaseReblock (localisedSeq (univSeq S n hn) Q.P.m₁ Q.mc (n + 1) Yt hn hmc hRS) Q.P.m₁
          Q.m₁_le (retained_base_cells (S := localisedSeq (univSeq S n hn) Q.P.m₁ Q.mc (n + 1) Yt hn hmc hRS) Q.m₁_le))
        (SeqDom.ef (retainedBaseReblock (localisedSeq (univSeq S n hn) Q.P.m₁ Q.mc (n + 1) Yt hn hmc hRS) Q.P.m₁
          Q.m₁_le (retained_base_cells (S := localisedSeq (univSeq S n hn) Q.P.m₁ Q.mc (n + 1) Yt hn hmc hRS)
            Q.m₁_le)) ⁻¹' Yt) Vx))) :
    Nonempty (RetainedSmallField.SupportChart hG (localisedSeq S Q.P.m₁ Q.mc (n + 1) Yt hn hmc hRS) Q.P Q.m₁_le Yt
      (restrictSupport (retainedBaseReblock (localisedSeq S Q.P.m₁ Q.mc (n + 1) Yt hn hmc hRS) Q.P.m₁ Q.m₁_le
          (retained_base_cells (S := localisedSeq S Q.P.m₁ Q.mc (n + 1) Yt hn hmc hRS) Q.m₁_le))
        (SeqDom.ef (retainedBaseReblock (localisedSeq S Q.P.m₁ Q.mc (n + 1) Yt hn hmc hRS) Q.P.m₁ Q.m₁_le
          (retained_base_cells (S := localisedSeq S Q.P.m₁ Q.mc (n + 1) Yt hn hmc hRS) Q.m₁_le)) ⁻¹' Yt) Ux)
      (restrictSupport (retainedBaseReblock (localisedSeq S Q.P.m₁ Q.mc (n + 1) Yt hn hmc hRS) Q.P.m₁ Q.m₁_le
          (retained_base_cells (S := localisedSeq S Q.P.m₁ Q.mc (n + 1) Yt hn hmc hRS) Q.m₁_le))
        (SeqDom.ef (retainedBaseReblock (localisedSeq S Q.P.m₁ Q.mc (n + 1) Yt hn hmc hRS) Q.P.m₁ Q.m₁_le
          (retained_base_cells (S := localisedSeq S Q.P.m₁ Q.mc (n + 1) Yt hn hmc hRS) Q.m₁_le)) ⁻¹' Yt) Vx)) := by
  obtain ⟨c⟩ := hne
  have hS := (localisedSeq_of_subset S n hn Q.P.m₁ Q.mc Yt hmc hRS hYΩ).symm
  obtain ⟨c', -⟩ := supportChart_transport (hG := hG) hS (P₁ := Q.P) (P₂ := Q.P) HEq.rfl (Y₁ := Yt) (Y₂ := Yt) HEq.rfl
    (restrict_heq (hG := hG) hS (P₁ := Q.P) (P₂ := Q.P) HEq.rfl (Y₁ := Yt) (Y₂ := Yt) HEq.rfl HEq.rfl)
    (restrict_heq (hG := hG) hS (P₁ := Q.P) (P₂ := Q.P) HEq.rfl (Y₁ := Yt) (Y₂ := Yt) HEq.rfl HEq.rfl) c
  exact ⟨c'⟩

/-- **The datum `SpaceChoice` from its parts**, the chart in the minimal sequence of `Y ⊂ Ω_{n+1}`. -/
theorem spaceChoice_of_parts {hG : G.LieInput} {S : SeqDom} {n : ℕ} (Q : RetainedSmallField.PairSetting hG S)
    (hn : n < S.k) (hmc : Q.mc ≤ S.mM) (hRS : 27 ≤ S.R) {Yt : Set (Tor (ellT S.L S.mT))} (hYΩ : Yt ⊆ S.Ω (n + 1))
    {Z : Set (Tor (ellT S.L S.mT))} (q : RetainedSmallField.PairOn (N := N) S Z) (α₀ α₁ : ℝ)
    (Ux : SupportedConfig S (RetainedSmallField.fineSet S Z) N) (A'X : RetainedSmallField.XBonds S Z → Mat)
    (rep : RetainedSmallField.PairSpaceRep Q (n + 1) Z α₀ α₁ α₀ q Ux A'X)
    (boxesG : ∀ B : CoverGridBox, RetainedSmallField.PairBox S Z (n + 1) B →
      WalkFamilies.BoxGaugeG G S (supportedConfigValue S (RetainedSmallField.fineSet S Z) Ux) (n + 1) B
        (RetainedSmallField.boxSide S (n + 1) B / sp S.L S.k (n + 1) * Q.Br * α₀))
    (K : Form2 N (SequenceAverages.N0 S)) (ψ : Form0 N (SequenceAverages.N0 S)) (p : Form1 N (SequenceAverages.N0 S))
    (div : RetainedSmallField.DivergenceFormsOn S hG Q.βd Z
      (supportedConfigValue S (RetainedSmallField.fineSet S Z) Ux) (n + 1) α₀ (RetainedSmallField.formValue S Z q.2) K ψ p)
    (skew : ∀ μ ν x, K ν μ x = -K μ ν x)
    (hne : Nonempty (RetainedSmallField.SupportChart hG (localisedSeq (univSeq S n hn) Q.P.m₁ Q.mc (n + 1) Yt hn hmc hRS)
      Q.P Q.m₁_le Yt
      (restrictSupport (retainedBaseReblock (localisedSeq (univSeq S n hn) Q.P.m₁ Q.mc (n + 1) Yt hn hmc hRS) Q.P.m₁
          Q.m₁_le (retained_base_cells (S := localisedSeq (univSeq S n hn) Q.P.m₁ Q.mc (n + 1) Yt hn hmc hRS) Q.m₁_le))
        (SeqDom.ef (retainedBaseReblock (localisedSeq (univSeq S n hn) Q.P.m₁ Q.mc (n + 1) Yt hn hmc hRS) Q.P.m₁
          Q.m₁_le (retained_base_cells (S := localisedSeq (univSeq S n hn) Q.P.m₁ Q.mc (n + 1) Yt hn hmc hRS)
            Q.m₁_le)) ⁻¹' Yt) (supportedConfigValue S (RetainedSmallField.fineSet S Z) Ux))
      (restrictSupport (retainedBaseReblock (localisedSeq (univSeq S n hn) Q.P.m₁ Q.mc (n + 1) Yt hn hmc hRS) Q.P.m₁
          Q.m₁_le (retained_base_cells (S := localisedSeq (univSeq S n hn) Q.P.m₁ Q.mc (n + 1) Yt hn hmc hRS) Q.m₁_le))
        (SeqDom.ef (retainedBaseReblock (localisedSeq (univSeq S n hn) Q.P.m₁ Q.mc (n + 1) Yt hn hmc hRS) Q.P.m₁
          Q.m₁_le (retained_base_cells (S := localisedSeq (univSeq S n hn) Q.P.m₁ Q.mc (n + 1) Yt hn hmc hRS)
            Q.m₁_le)) ⁻¹' Yt) (RetainedSmallField.pairConfig S q)))) :
    Nonempty (SpaceChoice hG S n Q hn hmc hRS Yt q α₀ α₁) := by
  obtain ⟨d⟩ := spaceChart_of_univ Q hn hmc hRS hYΩ _ _ hne
  exact ⟨⟨Ux, A'X, rep, boxesG, K, ψ, p, div, skew, d⟩⟩

end RetainedUnit
end CoreLean
