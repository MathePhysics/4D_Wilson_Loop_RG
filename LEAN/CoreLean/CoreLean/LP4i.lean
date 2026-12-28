module

public import CoreLean.RetainedVariationalSupportedGeometry
public import Mathlib.Tactic.Monotonicity.Lemmas
public import CoreLean.RetainedBondProjection
public import CoreLean.WilsonLoop.Core.RetainedSupportUniv
public import CoreLean.P3B8
public import HaarChartDensity
public import HaarChartDensity.ChangeOfVariables
public import Mathlib.Algebra.Order.Archimedean.Real.Hom
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.RingTheory.Etale.Weakly
public import Mathlib.RingTheory.PicardGroup
public import Mathlib.Topology.Algebra.Star.Unitary

@[expose] public section

/-! # `lem:layer-pair`(iv), LP4i: regularity of a configuration from that of its restriction

`RetainedBaseFieldBounds` reads a configuration only at the plaquettes with their corners in the support and at the
bonds whose six plaquettes lie in it; so a configuration whose restriction to the support is regular with `α` satisfies
the bounds with every `β ≥ α`.
* `plaq_restrict_eq'`, `baseBounds_of_restrict`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete
  RetainedVariational RetainedGauge MultiscaleAverages Logarithm BlockFormDirichlet BlockPaths WalkLocal

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

theorem plaq_restrict_eq' (T : SeqDom) (W : Set (Site (SequenceAverages.N0 T))) (C : Config N (SequenceAverages.N0 T))
    {μ ν : Fin 4} {x : Site (SequenceAverages.N0 T)} (hP : PlaqIn W μ ν x) :
    plaq (supportedConfigValue T W (restrictSupport T W C)) μ ν x = plaq C μ ν x := by
  obtain ⟨h0, hμ, hν, hμν⟩ := hP
  have hνμ : x + unit _ ν + unit _ μ ∈ W := by rwa [add_right_comm]
  exact SmallPlaquettes.plaq_congr _ _ μ ν x (support_config_value_on T W C μ x ⟨h0, hμ⟩)
    (support_config_value_on T W C ν _ ⟨hμ, hμν⟩) (support_config_value_on T W C μ _ ⟨hν, hνμ⟩)
    (support_config_value_on T W C ν x ⟨h0, hν⟩)

/-- **The bounds of a configuration from the regularity of its restriction.** -/
theorem baseBounds_of_restrict {hG : G.LieInput} (T : SeqDom) (W : Set (Site (SequenceAverages.N0 T)))
    (C : Config N (SequenceAverages.N0 T)) {α β : ℝ} (hαβ : α ≤ β)
    (hreg : SupportedRegularField T hG W (restrictSupport T W C) α) :
    RetainedBaseFieldBounds (S := T) hG W C β := by
  intro j hj
  obtain ⟨hPl, hJ⟩ := hreg.2 j hj
  have hsp := Lattices.sp_pos T.Lpos (k := T.k) j
  refine ⟨fun μ ν x hP => ?_, fun μ x hx hx' hSix => ?_⟩
  · have hPW : PlaqIn W μ ν x := ⟨hP.1.1, hP.2.1.1, hP.2.2.1.1, hP.2.2.2.1⟩
    have h := hPl μ ν x hP
    rw [plaq_restrict_eq' T W C hPW] at h
    exact h.trans (mul_le_mul_of_nonneg_right hαβ (sq_nonneg _))
  · have hagree : SupportCont.Six (SupportCont.BondsAgree (supportedConfigValue T W (restrictSupport T W C)) C) μ x := by
      intro ν hν
      have bonds : ∀ y, PlaqIn W ν μ y → SupportCont.BondsAgree (supportedConfigValue T W (restrictSupport T W C))
          C ν μ y := by
        intro y hy
        obtain ⟨h0, hν', hμ', hνμ⟩ := hy
        have hμν : y + unit _ μ + unit _ ν ∈ W := by rwa [add_right_comm]
        exact ⟨support_config_value_on T W C ν y ⟨h0, hν'⟩, support_config_value_on T W C μ _ ⟨hν', hνμ⟩,
          support_config_value_on T W C ν _ ⟨hμ', hμν⟩, support_config_value_on T W C μ y ⟨h0, hμ'⟩⟩
      exact ⟨bonds x (hSix ν hν).1, bonds (x - unit _ ν) (hSix ν hν).2⟩
    have h := hJ μ x hx hx' hSix
    rw [SupportCont.current_local _ hG _ _ μ x hagree] at h
    exact h.trans (div_le_div_of_nonneg_right hαβ (by positivity))

end RetainedSmallField
end CoreLean

end
