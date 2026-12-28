module

public import CoreLean.GridGoodExists
public import CoreLean.WilsonLoop.Core.DerivedIndependence

@[expose] public section

/-!
# The constants of the derived configurations for which the spaces of pairs are independent of the sequence

The spaces of pairs over a sequence of domains and over the torus agree if the radius `a^{v'}₁` of the moved data of `def:derived-minimiser` is small against numbers which depend on `G` and `L`
only (`DomainSeq.exists_derivedBounds_of`, `exists_hasDerivedChart_of_hypotheses`). These numbers come before the constants `P₀`, so that the condition is one on `P₀`.

* `PairGridGood`: the condition on the constants.
* `exists_pairGridGood`: there are constants which satisfy it and the conditions `GridGood` of the grid maps.
-/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages RetainedSmallField RetainedUnit GridMaps GridMaps.WGrid

variable {N : ℕ} [NeZero N]

/-- **The condition on the constants `P₀`** under which the spaces of pairs do not depend on the sequence of domains. -/
structure PairGridGood (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats) (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (h : ℕ) (hh : 1 ≤ h) {L : ℕ}
    (P₀ : DerivedConstants hG L) : Prop where
  bounds : GridCond (DomainSeq.exists_derivedBounds_of G hG hGc hconn h hh).choose (DomainSeq.exists_derivedBounds_of G hG hGc hconn h hh).choose_spec.choose
    (DomainSeq.exists_derivedBounds_of G hG hGc hconn h hh).choose_spec.choose_spec.choose P₀
  chart : GridCond (exists_hasDerivedChart_of_hypotheses G hG hGc hconn h hh).choose 1 1 P₀

/-- **Constants of the derived configurations with all conditions of the grids exist.** -/
theorem exists_pairGridGood (R : SeqDom) (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats) (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (h : ℕ) (hh : 1 ≤ h) (mMin : ℕ)
    {C_d C_d' : ℝ} (hC_d : 1 ≤ C_d) (hC_d' : 0 < C_d') {βb : ℝ} (hβb : 0 < βb) (hβb' : βb < 1) :
    ∃ P : DerivedConstants hG R.L, P.C_d = C_d ∧ P.C_d' = C_d' ∧ P.βb = βb ∧ mMin ≤ P.m₁ ∧ P.Good ∧ GridGood G hG hGc hconn h hh P ∧ PairGridGood G hG hGc hconn h hh P := by
  obtain ⟨P, h1, h2, h3, h4, hP, hg⟩ := exists_gridGood R G hG hGc hconn h hh mMin hC_d hC_d' hβb hβb'
  have ha : 0 < P.aV1 := hP.2.2.2.2.1
  have s1 := (critical_transported G hG hGc hconn h hh).choose_spec.choose_spec.choose_spec
  have s2 := (cube_inputs_transported G hG hGc hconn h hh).choose_spec.choose_spec.choose_spec
  have s3 := (derivedBoundsA_map_S G hG hGc hconn h hh).choose_spec.choose_spec.choose_spec
  have s4 := (DomainSeq.exists_derivedBounds_of G hG hGc hconn h hh).choose_spec.choose_spec.choose_spec
  have s5 := (exists_hasDerivedChart_of_hypotheses G hG hGc hconn h hh).choose_spec
  obtain ⟨a₁, p1, H1⟩ := exists_gridCond P ha (C := LAc.ch3_2 (critical_transported G hG hGc hconn h hh)) s1.1 s1.2.2.1
  obtain ⟨a₂, p2, H2⟩ := exists_gridCond P ha (C := (cubeC G hG hGc hconn h hh).2.1) s2.1 s2.2.2.1
  obtain ⟨a₃, p3, H3⟩ := exists_gridCond P ha (C := LAc.ch3_2 (derivedBoundsA_map_S G hG hGc hconn h hh)) s3.1 s3.2.2.1
  obtain ⟨a₄, p4, H4⟩ := exists_gridCond P ha (C := (DomainSeq.exists_derivedBounds_of G hG hGc hconn h hh).choose_spec.choose) s4.1 s4.2.2.1
  obtain ⟨a₅, p5, H5⟩ := exists_gridCond P ha (C := 1) s5.1 one_pos
  obtain ⟨a, ha0, k0, k1, k2, k3, k4, k5⟩ : ∃ a : ℝ, 0 < a ∧ a ≤ P.aV1' ∧ a ≤ a₁ ∧ a ≤ a₂ ∧ a ≤ a₃ ∧ a ≤ a₄ ∧ a ≤ a₅ :=
    ⟨min P.aV1' (min a₁ (min a₂ (min a₃ (min a₄ a₅)))), lt_min P.aV1'_pos (lt_min p1 (lt_min p2 (lt_min p3 (lt_min p4 p5)))), by simp only [min_le_iff, le_refl, true_or, or_true, and_self]⟩
  exact ⟨P.shrink a ha0 k0, h1, h2, h3, h4, hP, ⟨H1 a ha0 k0 k1, H2 a ha0 k0 k2, H3 a ha0 k0 k3⟩, ⟨H4 a ha0 k0 k4, H5 a ha0 k0 k5⟩⟩

end CoreLean.WilsonLoop

end
