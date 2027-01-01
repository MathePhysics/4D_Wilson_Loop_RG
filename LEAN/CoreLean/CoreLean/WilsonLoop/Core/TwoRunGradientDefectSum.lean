module

public import CoreLean.WilsonLoop.Core.TripleSetNormAdd
public import CoreLean.WilsonLoop.Core.TwoRunFields
import CoreLean.RetainedLandauDivergence
import CoreLean.WilsonLoop.Core.CurrentRemainderOn
import CoreLean.WilsonLoop.Core.DivergenceFormsCongr

/-!
# Addition of the two sources of the gradient difference

## Main statements

* `TwoRunStep.Ds2_eq_of_eqOn_plaquettes` checks that cutting off a two-form outside
  the plaquettes of `Y(σ)` preserves its divergence within `4a₀` of `Z(σ)`.
* `TwoRunStep.hasGradientDefect_of_split` adds the localised curl and small value
  source to a source for the tensor term on that same neighbourhood.

## Implementation notes

The split requires only equality of divergences on the specified bonds. Agreement on
all plaquettes of `Y(σ)` is a separate sufficient condition for this equality.

## References

* Supplement `prop:two-run-gradients`, `eq:two-run-gradient-triple`,
  `eq:divergence-source-map`, `lem:tensor-divergence` (i).
* Core `eq:divergence-source-norm`, `def:differences`.
-/

public section

open scoped Matrix.Norms.L2Operator

namespace CoreLean

open Lattices SequenceAverages SequenceIndex WalkBridge WalkLocal PairConcrete LatticePaths

namespace WilsonLoop.TwoRunStep

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {hG : G.LieInput} {ν : TwoRunNumbers}
  {T : TwoRunStep hG ν} {Yc : Set (Tor (ellT T.A.L T.A.mT))}
  {σ : Finset (Tor (ellT T.A.L T.A.mT))}

/-- On the bonds of Supplement `eq:two-run-gradient-triple`, any two extensions of
a two-form from the plaquettes of `Y(σ)` have the same divergence (Core `def:differences`). -/
theorem Ds2_eq_of_eqOn_plaquettes {K K' : Form2 N (SequenceAverages.N0 T.A)}
    (hK : ∀ i j x, i ≠ j → PlaqIn (T.sitesA Yc σ) i j x → K i j x = K' i j x)
    (μ : Fin 4) {x : Site (SequenceAverages.N0 T.A)}
    (hx : ∃ z ∈ T.zA Yc σ, dist (T.A.ef x) z ≤ 4 * a0 T.A) :
    Ds2 (aC T.A) T.quadA.U K μ x = Ds2 (aC T.A) T.quadA.U K' μ x := by
  exact RetainedSmallField.Ds2_congr_interior (S := T.A) (fun _ _ _ ↦ rfl) hK
    (ParameterFamilies.isInteriorBond_of_mem_enlargement T.termsA.three_le T.twelve_le_L
      (mem_enlargement_of_dist hx) μ)

variable {s : Tor (ellT T.A.L T.A.mT) → ℂ}
  {X : Form1 N (SequenceAverages.N0 T.shift.fine)}

local notation "regionA" => ParameterFamilies.region T.A T.m T.n Yc σ
local notation "sourceA" => retainedTripleSource (S := T.A) T.quadA.U
local notation "normSourceA" =>
  retainedTripleSetSourceNorm (S := T.A) regionA T.quadA.U (fun _ ↦ 1) ν.β
local notation "mappedB" => (T.shift.sourceMap T.quadB.U (T.gradientSourceB Yc σ s X))
local notation "gradA" => (T.gradientSourceA Yc σ s X)

/-- Final addition in Supplement `prop:two-run-gradients`, `eq:two-run-gradient-triple`.
The supported source `(K, 0, p)`, its bound and the local splitting are assumed here
(expected from `prop:two-run-gradients`). The supported source for `g` and its bound
are also assumed here (expected from `lem:tensor-divergence` (i)). Both identities
are needed only within `4a₀` of `Z(σ)`. -/
theorem hasGradientDefect_of_split (K : Form2 N (SequenceAverages.N0 T.A))
    (p g : Form1 N (SequenceAverages.N0 T.A)) {C D : ℝ}
    (hKp : RetainedTripleSetLieSource (S := T.A) (G := G) regionA (K, 0, p))
    (hC : normSourceA (K, 0, p) ≤ C)
    (hsplit : ∀ μ x, (∃ z ∈ T.zA Yc σ, dist (T.A.ef x) z ≤ 4 * a0 T.A) →
      Ds2 (aC T.A) T.quadA.U K μ x = Ds2 (aC T.A) T.quadA.U (mappedB.1 - gradA.1) μ x ∧
      p μ x + g μ x = mappedB.2.2 μ x - gradA.2.2 μ x)
    (ht : ∃ t, RetainedTripleSetLieSource (S := T.A) (G := G) regionA t ∧
      normSourceA t ≤ D ∧ ∀ μ x, (∃ z ∈ T.zA Yc σ, dist (T.A.ef x) z ≤ 4 * a0 T.A) →
        sourceA t μ x = g μ x) :
    T.HasGradientDefect Yc σ s X (C + D) := by
  obtain ⟨t, ht, hD, hg⟩ := ht
  refine ⟨(K, 0, p) + t, hKp.add hG ht, ?_, ?_⟩
  · have hadd : sourceA ((K, 0, p) + t) = sourceA (K, 0, p) + sourceA t :=
      map_add (landauDivergenceCurrentL (S := T.A) T.quadA.U) _ _
    have hA : gradA.2.1 = 0 := rfl
    have hB : mappedB.2.1 = 0 :=
      map_zero (SequenceOperators.firstQp (h := hS T.A) (m := T.A.mT) (k := T.A.k) T.quadB.U)
    intro μ x hx
    obtain ⟨hK, hp⟩ := hsplit μ x hx
    simp only [hadd, Pi.add_apply, hg μ x hx]
    simp only [Ds2_sub, Pi.sub_apply] at hK
    simp only [retainedTripleSource, landauDivergenceCurrent, hA, hB, WalkFamilies.D0_zero,
      add_zero, Pi.add_apply]
    rw [add_assoc, hp, hK, add_sub_add_comm]
  · exact (retainedTripleSetSourceNorm_add_le _ _ _ (fun _ ↦ zero_le_one) _).trans
      (add_le_add hC hD)

end WilsonLoop.TwoRunStep

end CoreLean
