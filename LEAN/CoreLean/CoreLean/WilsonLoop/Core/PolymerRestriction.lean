module

public import CoreLean.ClusterRestrict
public import CoreLean.WilsonLoop.Core.MarkedFamilies
public import CoreLean.WilsonLoop.Core.PolymerIncompatibility

/-!
# The polymer sum over the polymers which do not touch a union of cubes

Let `Ξ` be the polymer sum of `thm:polymer-logarithm` (Core, `Continuum Limit
Drafts/BALABAN_CORE.tex`) and `M` a union of cubes.  The polymer sum over the polymers which have
neither a cube nor a wall in common with `M` is `Ξ exp(-Σ_{X ≁ M} 𝖤(X))`, the sum over the connected
unions `X` which have one: a cluster survives the restriction if and only if its union does
(Supplement, the proof of `lem:marked-seeds`).

Upstream's `CoreLean.PolymerGrid.marked_ratio` is this quotient with the exponent written over
clusters, under the stronger bound `eq:vacuum-activity-bound`.  Here the hypotheses are those of
`thm:polymer-logarithm`, and the exponent is written with the functions `𝖤(X)`.

## Main statements

* `Cubes.polymerLog_compatibleWith`: `𝖤(X)` of the restricted polymers is `𝖤(X)` or `0`.
* `CubeGrid.polymerSum_eq_exp`: `Ξ = exp(Σ_X 𝖤(X))`.
* `CubeGrid.polymerSum_compatibleWith`: the quotient.

## References

* Core, `thm:polymer-logarithm`; Supplement (`Continuum Limit Manuscripts/BALABAN_SUPPLEMENT.tex`),
  the proof of `lem:marked-seeds`.
-/

@[expose] public section

open Finset

namespace CoreLean.WilsonLoop

open PolymerGrid (NotSim kappa2 c7)

namespace Cubes

variable {m : ℕ} [NeZero m]

omit [NeZero m] in
theorem mem_compatibleWith_singleton {P : Finset (Finset (Fin 4 → ZMod m))}
    {Z M : Finset (Fin 4 → ZMod m)} : Z ∈ compatibleWith P {M} ↔ Z ∈ P ∧ ¬NotSim Z M := by
  simp [not_notSim_iff_separated]

open scoped Classical in
/-- **A cluster survives the restriction if and only if its union does** (Supplement, the proof of
`lem:marked-seeds`): the function `𝖤(X)` of the polymers of `P` which are not `≁` a union `M` of
cubes is that of all polymers of `P` if `X` is not `≁` `M`, and `0` otherwise. -/
theorem polymerLog_compatibleWith (P : Finset (Finset (Fin 4 → ZMod m)))
    (H : Finset (Fin 4 → ZMod m) → ℂ) (M X : Finset (Fin 4 → ZMod m)) :
    polymerLog (compatibleWith P {M}) (fun Z ↦ H Z) X =
      if NotSim X M then 0 else polymerLog P (fun Z ↦ H Z) X := by
  split_ifs with hX
  · refine polymerLog_eq_zero_of_forall_exists fun k Z hZ ↦ ?_
    obtain ⟨c, hc, c', hc', h⟩ := hX
    obtain ⟨i, -, hi⟩ := mem_sup.1 (hZ ▸ hc : c ∈ TreeGraph.unionOf Subtype.val Z)
    exact absurd ⟨c, hi, c', hc', h⟩ (mem_compatibleWith_singleton.1 (Z i).2).2
  · refine TreeGraph.EX_restrict NotSim H fun Z hZ ↦ ?_
    rw [mem_compatibleWith_singleton, and_iff_left]
    exact fun h ↦ hX (h.mono hZ subset_rfl)

end Cubes

namespace CubeGrid

open Cubes

variable {n : ℕ} [NeZero n] {g : CubeGrid n} {P : Finset (Finset g.Idx)} {κ ε : ℝ}

/-- **`Ξ = exp(Σ_X 𝖤(X))`** (Core, `thm:polymer-logarithm`), the sum over the connected unions `X`
of cubes. -/
theorem polymerSum_eq_exp (hP : ∀ Z ∈ P, IsConn Z) (hκ : kappa2 ≤ κ) (hε0 : 0 ≤ ε)
    (hε : ε ≤ c7 * Real.exp (-3 * κ)) {H : P → ℂ}
    (hH : ∀ Z, ‖H Z‖ ≤ ε * Real.exp (-κ * g.linSize Z.1)) :
    polymerSum P H = Complex.exp (∑ X ∈ domains g.num, polymerLog P H X) := by
  obtain ⟨-, ⟨L, -, -, hLe, hL1⟩, -⟩ := g.polymer_logarithm P hP hκ hε0 hε H hH
  have h1 := hLe 1 (by simp)
  simp only [Complex.ofReal_one, one_mul] at h1
  rw [← h1, hL1, domains]

open scoped Classical in
/-- **The polymer sum over the polymers which do not touch `M`** (Supplement, the proof of
`lem:marked-seeds`): under the hypotheses of `thm:polymer-logarithm` it is
`Ξ exp(-Σ_{X ≁ M} 𝖤(X))`, the sum over the connected unions `X` which have a cube or a wall in
common with `M`. -/
theorem polymerSum_compatibleWith (hP : ∀ Z ∈ P, IsConn Z) (hκ : kappa2 ≤ κ) (hε0 : 0 ≤ ε)
    (hε : ε ≤ c7 * Real.exp (-3 * κ)) {H : Finset g.Idx → ℂ}
    (hH : ∀ Z ∈ P, ‖H Z‖ ≤ ε * Real.exp (-κ * g.linSize Z)) (M : Finset g.Idx) :
    polymerSum (compatibleWith P {M}) (fun Z ↦ H Z) = polymerSum P (fun Z ↦ H Z) *
      Complex.exp (-∑ X ∈ domains g.num with NotSim X M, polymerLog P (fun Z ↦ H Z) X) := by
  rw [polymerSum_eq_exp hP hκ hε0 hε fun Z ↦ hH Z Z.2,
    polymerSum_eq_exp (fun Z hZ ↦ hP Z (compatibleWith_subset hZ)) hκ hε0 hε
      fun Z ↦ hH Z (compatibleWith_subset Z.2), ← Complex.exp_add]
  simp only [polymerLog_compatibleWith]
  rw [← sum_filter_add_sum_filter_not (domains g.num) (NotSim · M) (polymerLog P fun Z ↦ H Z),
    sum_ite, sum_const_zero]
  congr 1
  ring

end CubeGrid

end CoreLean.WilsonLoop
