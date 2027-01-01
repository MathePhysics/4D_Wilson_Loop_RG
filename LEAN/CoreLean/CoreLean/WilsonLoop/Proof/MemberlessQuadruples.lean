module

public import CoreLean.WilsonLoop.Proof.MemberlessVertices

/-!
# The rooted sum over the polymer vertices without members

After [WL] `eq:root-reduction` the proof of `prop:rooted-sums`(iv) sums, over the polymer vertices
without members whose polymer contains a cube `Δ₀`, the majorant of the weights in which the
exponent has been distributed over the polymer, its components and its retained clusters
(`Cubes.polymerMajorant`). This file bounds that sum for every set of polymer vertices without
members (`MarkedConstituent.IsMemberlessQuadruple`), occurring in a term or not.

## Main statements

* `MarkedConstituent.rootedSumLE_memberless_majorant`: the sums at a polymer cube of the majorant
  over a set of polymer vertices without members are at most `2 α L⁴ e^{-κ'}`.
* `MarkedConstituent.summable_and_tsum_memberless_majorant_le`: the same bound for the series at
  a cube, the form of the right-hand side of `eq:root-reduction`.

## Implementation notes

The vertices are encoded by `MarkedConstituent.exists_memberlessVertexData` and counted by
`Cubes.rootedSumLE_polymer`, with no collar clusters, the reference weight zero and no extra
exponent. The bound on the clusters of the reference weight zero holds since the given bound of
the present weight bounds the empty sum.

## References

[WL] `lem:word-expansion`, the polymer vertices before `prop:rooted-sums`, `eq:root-reduction`,
`prop:rooted-sums`(iv).
-/

@[expose] public section

open Finset SimpleGraph

namespace CoreLean.WilsonLoop.MarkedConstituent

variable {C : CubeSystem} {κ : Type*} {γ : κ → List (Bond C.size)} {k : ℕ} {hk : k + 1 ≤ C.k}
  {h : k ≤ C.k} {U : Set (MarkedConstituent (C.pi k h) (C.pi (k + 1) hk) (TermGroup C γ h))}
  {B : Multiset (Finset (C.pi (k + 1) hk).Idx) → ℝ} {Λ ν r u κ' α : ℝ}

/-- **[WL] `prop:rooted-sums`(iv) after `eq:root-reduction`**: for every set `U` of polymer
vertices without members, the sum at a cube `Δ₀` of `π_{k+1}`, over the vertices of `U` whose
polymer `M` contains `Δ₀`, of
`e^{198ν} α e^{-(r - u - 1/800) #M} e^{-κ' #(𝔜_v)} ∏_{𝒞 ∈ 𝒦_v} ξ(𝒞) e^{N(𝒞)/800}`
is at most `2 α L⁴ e^{-κ'}`, under the conditions `eq:count-conditions` in the form
`L⁴ e^{-κ'} ≤ 1` and the Kotecký–Preiss bound of Core `lem:fluctuation-kp`(iv) with the constant
`u`. The vertices need not occur in a term: a cube of `π_k` near the edge of `M` is admissible
even when its enlargement leaves `M`. -/
theorem rootedSumLE_memberless_majorant (hΛ : 1 ≤ Λ) (hν : ν ≤ 1 / (1.2 * 10 ^ 6 * Λ))
    (hr : 10 ≤ r) (hα : 0 ≤ α) (hκ : (C.L : ℝ) ^ 4 * Real.exp (-κ') ≤ 1)
    (hu : (6 * Real.exp 1 + 1) * u + 1 / 800 ≤ 1)
    (hB : ∀ M, Cubes.WeightedClusterBound M B (u * #M))
    (hU : ∀ v ∈ U, v.IsMemberlessQuadruple) :
    RootedSumLE (fun v ↦ v.polymer) (· ∈ U)
      (fun v ↦ Cubes.polymerMajorant B 0 ν α r u κ' v.polymer (v.components.sup id) v.clusters ∅)
      (2 * α * (C.L : ℝ) ^ 4 * Real.exp (-κ')) := by
  obtain ⟨D, -, hsel, hlinks, hcollar⟩ := exists_memberlessVertexData U ν Λ r u κ' hU hΛ hν hr hκ hu
  -- The reference weight zero: its cluster sums vanish, and `0 ≤ u #M` is the empty sum of `B`.
  have hB₀ (M : Finset (C.pi (k + 1) hk).Idx) : Cubes.WeightedClusterBound M 0 (u * #M) :=
    ⟨fun _ ↦ le_rfl, fun _ _ ↦ by simpa using (hB M).sum_le ∅ (by simp)⟩
  refine (Cubes.rootedSumLE_polymer D (fun v _ ↦ Cubes.PolymerKPInput.of_forall hu hB hB₀ _) hα
    (w := fun v ↦ Cubes.polymerMajorant B 0 ν α r u κ' v.polymer (v.components.sup id)
      v.clusters ∅) (b := 0) (g := 0) (p := fun _ ↦ True) ?_).mono
    (fun v hv ↦ ⟨hv, trivial⟩) fun v _ ↦ by simp
  intro v _ _
  simp [Cubes.MemberlessVertexData.majorant, hsel, hlinks, hcollar]

/-- **The series form of [WL] `prop:rooted-sums`(iv) after `eq:root-reduction`**: at every cube
`Δ₀` of `π_{k+1}`, the series of the majorant over the polymer vertices without members of `U`
whose polymer contains `Δ₀` converges, with sum at most `2 α L⁴ e^{-κ'}`
(`rootedSumLE_memberless_majorant`). -/
theorem summable_and_tsum_memberless_majorant_le (hΛ : 1 ≤ Λ) (hν : ν ≤ 1 / (1.2 * 10 ^ 6 * Λ))
    (hr : 10 ≤ r) (hα : 0 ≤ α) (hκ : (C.L : ℝ) ^ 4 * Real.exp (-κ') ≤ 1)
    (hu : (6 * Real.exp 1 + 1) * u + 1 / 800 ≤ 1)
    (hB : ∀ M, Cubes.WeightedClusterBound M B (u * #M))
    (hU : ∀ v ∈ U, v.IsMemberlessQuadruple) (x : (C.pi (k + 1) hk).Idx) :
    (Summable fun v : {v // x ∈ v.polymer ∧ v ∈ U} ↦
      Cubes.polymerMajorant B 0 ν α r u κ' v.1.polymer (v.1.components.sup id) v.1.clusters ∅) ∧
    ∑' v : {v // x ∈ v.polymer ∧ v ∈ U},
      Cubes.polymerMajorant B 0 ν α r u κ' v.1.polymer (v.1.components.sup id) v.1.clusters ∅ ≤
        2 * α * (C.L : ℝ) ^ 4 * Real.exp (-κ') :=
  (rootedSumLE_memberless_majorant hΛ hν hr hα hκ hu hB hU).summable_and_tsum_le
    (fun _ _ ↦ Cubes.polymerMajorant_nonneg hα (hB ∅).nonneg (fun _ ↦ le_rfl) _ _ _ _) x

end CoreLean.WilsonLoop.MarkedConstituent
