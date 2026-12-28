module

public import CoreLean.RetainedMinimalSequence
public import Mathlib.Tactic.Monotonicity.Lemmas
public import HaarChartDensity
public import HaarChartDensity.ChangeOfVariables
public import Mathlib.Algebra.Order.Archimedean.Real.Hom
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.RingTheory.Etale.Weakly
public import Mathlib.RingTheory.PicardGroup
public import Mathlib.Topology.Algebra.Star.Unitary

@[expose] public section

/-! # `def:polarisation`: the sequence with `Ω₁ = ⋯ = Ω_j = 𝕋`

BALABAN_CORE.tex (`7b1bc7ee4571`), `def:polarisation`: "let the sequence of domains be the one with
`Ω₁ = ⋯ = Ω_j = 𝕋`", and the proof of `prop:polarisation`: "The sequence of Definition `def:polarisation` has the single
layer `T^{(j)}`".

The minimal sequence of the whole torus is this sequence: the complement of `𝕋` is empty, so every cube of the grids
lies in the domains (`minimalDomain_univ`, the cubes of a grid cover the torus, `cells_cover`). The objects of
`prop:near-derivatives` for `Z = 𝕋` (`zoneT S Q univ j`, a `ZoneChart` for `univ`) are therefore those of
`def:polarisation`.
* `cubesOf_lattice_univ`, `minimalDomain_univ`, `minimalSeq_univ_Ω`. -/

open Set

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages

variable (S : SeqDom)
local notation "Torus" => Tor (ellT S.L S.mT)

/-- The cubes of the lattice of a grid cover the torus. -/
theorem cubesOf_lattice_univ {s : ℝ} (hs : 0 < s) (P : Torus → Prop) (hP : ∀ c ∈ Lat (ellT S.L S.mT) s, P c) :
    cubesOf S s {c | c ∈ Lat (ellT S.L S.mT) s ∧ P c} = univ := by
  refine eq_univ_of_forall fun z => ?_
  obtain ⟨c, hc, hzc⟩ := cells_cover (p := ellT S.L S.mT) hs z
  exact mem_iUnion₂.2 ⟨c, ⟨hc, hP c hc⟩, hzc⟩

/-- **The minimal domains of the whole torus are the torus.** -/
theorem minimalDomain_univ (m₁ mc : ℕ) : ∀ i, minimalDomain S m₁ mc (univ : Set Torus) i = univ
  | 0 => rfl
  | 1 => by
    show cubesOf S (gridSide S (S.L ^ mc) 1) _ = univ
    exact cubesOf_lattice_univ S (gridSide_pos S mc 1) _ fun c _ => ⟨subset_univ _, fun h => by simp at h⟩
  | n + 2 => by
    show cubesOf S (gridSide S (S.L ^ mc) (n + 2)) _ = univ
    rw [show minimalDomainRec (minimalFirst S m₁ mc univ) (minimalNext S mc) (n + 1) = univ from
      minimalDomain_univ m₁ mc (n + 1)]
    exact cubesOf_lattice_univ S (gridSide_pos S mc (n + 2)) _ fun c _ => ⟨subset_univ _, fun h => by simp at h⟩

/-- **The minimal sequence of `𝕋` of the order `j`**: `Ω_i = 𝕋` for `i ⩽ j`. -/
theorem minimalSeq_univ_Ω (m₁ mc : ℕ) {j : ℕ} (hj : j ≤ S.k) (hmc : mc ≤ S.mT) {i : ℕ} (hi : i ≤ j) :
    (minimalSeq S m₁ mc (univ : Set Torus) j hj hmc).Ω i = univ := by
  rw [minimalSeq_Ω (S := S) hj hmc hi, minimalDomain_univ]
  rfl

end RetainedSmallField
end CoreLean

end
