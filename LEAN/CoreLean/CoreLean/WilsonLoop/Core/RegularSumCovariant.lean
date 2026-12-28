module

public import CoreLean.WilsonLoop.Core.CubeSystemSeqDom
public import CoreLean.WilsonLoop.Core.EffectiveTerms
public import CoreLean.WilsonLoop.Core.LocalRegularTerms

@[expose] public section

/-!
# The covariance of the sums of a family of regular terms

Core `def:regular-terms`(iv) for a family of regular terms on our spaces of pairs: the sum of the terms over the points of `T^{(j)}` and the domains of
`𝐃_j` is invariant under the isometries of the torus which map `T^{(j)}` onto itself, at the minimal configurations of the sequence
`Ω_1 = ⋯ = Ω_j = 𝕋` for data `e^{iB}` with a small `B`.

## Main definitions

* `CoreLean.WilsonLoop.RegularFamily.SumCovariant`: `def:regular-terms`(iv).

## References

* Core `def:regular-terms`(iv), `eq:regular-covariance`.
-/

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

namespace WilsonLoop

open RetainedSmallField

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {C : CubeSystem}

/-- **The covariance of the sums** (Core, `def:regular-terms`(iv)): there is an `ε > 0` such that for an isometry `r` of the torus which maps `T^{(j)}`
onto itself and a minimal configuration `U` of the sequence `Ω_1 = ⋯ = Ω_j = 𝕋` for data `e^{iB}` with `‖B‖_∞ ≤ ε` (`IsSmallMinimal`), the sums of the
terms at `U` and at `U' = rU` agree, if the pairs of `U` and of `rU` lie in the spaces `𝔘 X` for every `X ∈ 𝐃_j`. -/
def RegularFamily.SumCovariant (hG : G.LieInput) {j : ℕ} (hj : j ≤ C.k) (a : ℝ) (𝔘 : PairSets N (C.pi j hj))
    (E : RegularFamily N (C.pi j hj) (C.cells j hj)) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ (r : TorusIsometry C.seqDom j) (U U' : Config N C.size), IsSmallMinimal C.seqDom hG j hj a ε (U.cast C.size_eq_N0) →
    U'.cast C.size_eq_N0 = isometryConfig C.seqDom r (U.cast C.size_eq_N0) →
    (∀ X ∈ Cubes.domains (C.pi j hj).num, PairOn.ofCurrent (C.spacing 0) hG ((C.pi j hj).unionSites X) U ∈ 𝔘 X) →
    (∀ X ∈ Cubes.domains (C.pi j hj).num, PairOn.ofCurrent (C.spacing 0) hG ((C.pi j hj).unionSites X) U' ∈ 𝔘 X) →
    ∑ z, E.sumIn (C.spacing 0) hG univ U' z = ∑ z, E.sumIn (C.spacing 0) hG univ U z

/-- The sums of the vanishing family are covariant. -/
theorem RegularFamily.sumCovariant_zero (hG : G.LieInput) {j : ℕ} (hj : j ≤ C.k) (a : ℝ) (𝔘 : PairSets N (C.pi j hj)) :
    (0 : RegularFamily N (C.pi j hj) (C.cells j hj)).SumCovariant hG hj a 𝔘 :=
  ⟨1, one_pos, fun _ _ _ _ _ _ _ ↦ sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ rfl⟩

end WilsonLoop

end CoreLean
