module

public import CoreLean.AA2b

@[expose] public section

/-! # The points of `Y` are at distance at least one side from the complement of `Z` when `Y^∼ ⊂ Z`

BALABAN_CORE.tex, proof of `prop:localised-action`, "The quadruples and the field" (b): "the quadruple `q₁` of
`lem:space-admissible` is admissible on the set `Z^-`, which contains every `Y` with `Y^∼ ⊂ Z`". `Z^-` is the set of
the sites of `Z` at a distance at least `a₀` from the complement of `Z`. A point within the distance `s` of a union `Y`
of cubes of side `s` lies in `Y^∼` (`mem_tilde_of_near`), so the points of `Y` have the distance at least `s ⩾ a₀` from
the complement of `Z` (`sites_sub_Zminus`).
* `sites_sub_Zminus`. -/

open Set Metric

noncomputable section

namespace CoreLean.RetainedSmallField

open Lattices SeqDom SequenceAverages RetainedVariational

variable (S : SeqDom)

local notation "Torus" => Tor (ellT S.L S.mT)

/-- **`Y ⊂ Z^-` when `Y^∼ ⊂ Z`** (see the module documentation). -/
theorem sites_sub_Zminus {s : ℝ} {M : ℕ} (hs : 0 < s) (hM : 0 < M) (hp : ellT S.L S.mT = M * s)
    (ha : SequenceAverages.a0 S ≤ s) {Y Z : Set Torus} (hY : IsCubeUnion S s Y) (hYZ : tilde S s Y ⊆ Z) :
    S.ef ⁻¹' Y ⊆ {x | S.ef x ∈ Z ∧ ∀ y, y ∉ Z → SequenceAverages.a0 S ≤ dist (S.ef x) y} := by
  intro x hx
  refine ⟨hYZ (Or.inl hx), fun y hy => ?_⟩
  by_contra hlt
  push Not at hlt
  have hnear : dist y (S.ef x) < s := by rw [dist_comm]; linarith
  exact hy (hYZ (mem_tilde_of_near S hs hM hp hY hx hnear))

end CoreLean.RetainedSmallField
