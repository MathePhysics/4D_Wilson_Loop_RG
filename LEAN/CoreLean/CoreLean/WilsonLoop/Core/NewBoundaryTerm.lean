module

public import CoreLean.WilsonLoop.Core.EffectiveAction

@[expose] public section

/-!
# The new boundary terms of a step

Core, the proof of `thm:step-density`, "The terms at scale `n + 1`", `eq:new-boundary-term`: a sum over the polymers `X` of `π_{n+1}` of numbers `P(X)` is the
sum of the regular terms over the points of `Λ_{n+1}^{∼-1}`, of the new `𝐑`-terms over the polymers in `Λ_{n+1}^{∼-1}`, and of the numbers
`𝐁(X) = P(X) − 𝟏_{X ⊂ Λ} ∑_{z ∈ X ∩ Λ^{∼-1}} 𝐄(X, q_X, z) − 𝟏_{X ⊂ Λ^{∼-1}} 𝐑(X, q_X)`.

* `RegularFamily.sum_sumIn_eq`: the exchange of the sums over the points and over the polymers.
* `newBoundaryTerm`, `sum_eq_add_newBoundaryTerm`: the new boundary terms.
-/

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Cubes

variable {N : ℕ} {G : GaugeGroup N} {n : ℕ} [NeZero n] {π c : CubeGrid n}

open Classical in
/-- **The exchange of the sums over the points and over the polymers** (`eq:regular-sum`). -/
theorem RegularFamily.sum_sumIn_eq (E : RegularFamily N π c) (a : ℂ) (hG : G.LieInput) (Λ Λi : Finset (Site n)) (U : Config N n) :
    ∑ z ∈ c.pointsIn Λi, E.sumIn a hG Λ U z =
      ∑ X ∈ domains π.num, if π.unionSites X ⊆ Λ then
        ∑ z ∈ c.pointsIn (π.unionSites X ∩ Λi), E X (PairOn.ofCurrent a hG (π.unionSites X) U) z else 0 := by
  have h2 : ∀ z, E.sumIn a hG Λ U z = ∑ X ∈ (domains π.num).filter (fun X => π.unionSites X ⊆ Λ),
      if z ∈ c.pointsIn (π.unionSites X) then E X (PairOn.ofCurrent a hG (π.unionSites X) U) z else 0 := fun z => by
    rw [← sum_filter, filter_filter]
    exact sum_congr (filter_congr fun X _ => and_comm) fun _ _ => rfl
  rw [sum_congr rfl fun z _ => h2 z, sum_comm, ← sum_filter]
  refine sum_congr rfl fun X _ => ?_
  rw [← sum_filter]
  refine sum_congr ?_ fun _ _ => rfl
  ext z
  rw [mem_filter, CubeGrid.mem_pointsIn, CubeGrid.mem_pointsIn, CubeGrid.mem_pointsIn, mem_inter, and_comm]

open Classical in
/-- **The new boundary terms** (Core, `eq:new-boundary-term`), for the numbers `P(X)` of the exponent, a regular family, and the new `𝐑`-terms. -/
def newBoundaryTerm (Pt : Finset π.Idx → ℂ) (E : RegularFamily N π c) (R : RTermFamily N π) (a : ℂ) (hG : G.LieInput) (Λ Λi : Finset (Site n)) (U : Config N n)
    (X : Finset π.Idx) : ℂ :=
  (Pt X - if π.unionSites X ⊆ Λ then ∑ z ∈ c.pointsIn (π.unionSites X ∩ Λi), E X (PairOn.ofCurrent a hG (π.unionSites X) U) z else 0) -
    if π.unionSites X ⊆ Λi then R X (PairOn.ofCurrent a hG (R.sites X) U) else 0

open Classical in
/-- **The terms at the scale `n + 1`** (Core, the proof of `thm:step-density`). -/
theorem sum_eq_add_newBoundaryTerm (Pt : Finset π.Idx → ℂ) (E : RegularFamily N π c) (R : RTermFamily N π) (a : ℂ) (hG : G.LieInput) (Λ Λi : Finset (Site n))
    (U : Config N n) :
    ∑ X ∈ domains π.num, Pt X = ∑ z ∈ c.pointsIn Λi, E.sumIn a hG Λ U z +
      ∑ X ∈ (domains π.num).filter (fun X => π.unionSites X ⊆ Λi), R X (PairOn.ofCurrent a hG (R.sites X) U) +
        ∑ X ∈ domains π.num, newBoundaryTerm Pt E R a hG Λ Λi U X := by
  rw [E.sum_sumIn_eq, sum_filter, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun X _ => ?_
  unfold newBoundaryTerm
  ring

end CoreLean.WilsonLoop

end
