module

public import CoreLean.RemPhiFamily
public import CoreLean.RemPhiLocal
public import CoreLean.WilsonLoop.Core.EnlargeCount
public import CoreLean.WilsonLoop.Core.LinearSize
public import CoreLean.WilsonLoop.Core.LocalisationFieldCubeTerms

/-!
# The action of a cube of a grid

The proof of Balaban Core `lem:remainder-local` ("The action as a sum over the cubes") divides the
change of the action of a moved configuration over the cubes `□` of the step by a partition of
unity `Σ_□ ζ_□ = 1` (`eq:cube-partition`): `Φ_□(𝐀) = Σ_p ζ_□(x_p)(a(e^{ia₀𝐀}𝐔(∂p)) - a(𝐔(∂p)))`
(upstream's `DirectAction.phiBox`), and uses of `Φ_□` that it is holomorphic in `𝐀` and that it
reads `𝐀` near the cube only.  This file gives these properties for any weight `ζ` on the sites of
a grid, and the simplest partition of unity on a grid: the indicators of its cubes.

## Main definitions

* `CoreLean.WilsonLoop.CubeGrid.cubeWeight g c`: the indicator of the sites of the cube `c`, as a
  weight; the weights of the cubes of a grid sum to `1` at every site (`sum_cubeWeight`).

## Main statements

* `CoreLean.DirectAction.analyticAt_phiBox`: `Φ_□` is holomorphic in the field (upstream's
  `phiBox_analyticAt_family` at a fixed configuration).
* `CoreLean.WilsonLoop.CubeGrid.readsCubes_phiBox`: for a weight vanishing outside the sites of a
  set `X` of cubes, `Φ_□` reads the field at the bonds whose initial site lies in the enlargement
  `X^∼` (`Cubes.enlarge`) only, the plaquettes with a corner in `X` having their bonds there.
* `CoreLean.WilsonLoop.CubeGrid.cubeOf_add_unit_mem_enlarge`: the cube of a neighbour of a site
  touches the cube of the site.

## Implementation notes

* **The weights.**  The Core's weights `ζ_□` of `def:step-cubes` are smooth, products of a
  function `ζ₀` of each coordinate, on the cubes of side `2M a_n`.  The proof of
  `lem:remainder-local` uses of them that they lie in `[0, 1]`, sum to `1` and vanish away from the
  cube; the indicators of the cubes of a grid have these properties, and are what the terms of
  `DomainSeq.exists_stepCubeTerms` are formed with.  Upstream's smooth weights
  (`StepCubes.stepZeta`) live on upstream's sequences of averages (`SequenceAverages`).

## References

* Balaban Core (`Continuum Limit Drafts/BALABAN_CORE.tex`), `def:step-cubes`,
  `eq:cube-partition`, the proof of `lem:remainder-local` ("The action as a sum over the cubes").
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

namespace DirectAction

variable {N n : ℕ} [NeZero n]

/-- **`Φ_□` is holomorphic in the field** (Balaban Core, the proof of `lem:remainder-local`(ii)):
upstream's `phiBox_analyticAt_family` at the constant configuration `𝐔` and the field `𝐀`. -/
theorem analyticAt_phiBox (ζ : Site n → ℝ) (U : Config N n) (η : ℝ) (A : Form1 N n) :
    AnalyticAt ℂ (phiBox ζ U η) A :=
  phiBox_analyticAt_family ζ η (fun _ ↦ U) id A (fun _ _ ↦ analyticAt_const)
    (fun _ _ ↦ analyticAt_const) analyticAt_id

/-- `Φ_□` is differentiable in the field. -/
theorem differentiable_phiBox (ζ : Site n → ℝ) (U : Config N n) (η : ℝ) :
    Differentiable ℂ (phiBox ζ U η) :=
  fun A ↦ (analyticAt_phiBox ζ U η A).differentiableAt

end DirectAction

namespace WilsonLoop

namespace CubeGrid

variable {n : ℕ} [NeZero n] (g : CubeGrid n)

/-! ### The cubes of the neighbours of a site -/

/-- **The cube of a neighbour of a site touches the cube of the site**: it is the cube of the site
or the next one in the direction of the neighbour (`CubeGrid.cubeOf_add_unit`). -/
theorem touch_cubeOf_add_unit (x : Site n) (μ : Fin 4) :
    Cubes.Touch (g.cubeOf x) (g.cubeOf (x + unit n μ)) := by
  refine Cubes.near_iff'.2 fun ν ↦ ?_
  rcases g.cubeOf_add_unit x μ with h | h <;> rw [h]
  · simp [Blocks.cd_zero]
  · by_cases hν : ν = μ
    · subst hν
      simpa [unit] using Cubes.cd_one_le
    · simp [unit, Pi.single_eq_of_ne hν, Blocks.cd_zero]

/-- The cube of a neighbour of a site of `X` lies in the enlargement `X^∼`. -/
theorem cubeOf_add_unit_mem_enlarge {X : Finset g.Idx} {x : Site n} (hx : g.cubeOf x ∈ X)
    (μ : Fin 4) : g.cubeOf (x + unit n μ) ∈ Cubes.enlarge X :=
  Cubes.mem_enlarge.2 ⟨_, hx, g.touch_cubeOf_add_unit x μ⟩

/-- The cube of a site of `X` lies in the enlargement `X^∼`. -/
theorem cubeOf_mem_enlarge {X : Finset g.Idx} {x : Site n} (hx : g.cubeOf x ∈ X) :
    g.cubeOf x ∈ Cubes.enlarge X :=
  Cubes.subset_enlarge X hx

/-! ### The action of a cube reads the field near the cube -/

variable {N : ℕ}

/-- **`Φ_□` reads the field near the support of its weight** (Balaban Core, the proof of
`lem:remainder-local`: `Φ_□` is a function of the field on the bonds of the plaquettes with a
corner in the support of `ζ_□`): for a weight `ζ` which vanishes at the sites whose cube is not in
`X`, `Φ_□` depends on the field at the bonds whose initial site lies in a cube of the enlargement
`X^∼` only (`DirectAction.phiBox_congr`). -/
theorem readsCubes_phiBox {X : Finset g.Idx} {ζ : Site n → ℝ} (hζ : ∀ x, ζ x ≠ 0 → g.cubeOf x ∈ X)
    (U : Config N n) (η : ℝ) :
    ReadsCubes (fun _ x ↦ g.cubeOf x) (Cubes.enlarge X : Set g.Idx)
      (DirectAction.phiBox ζ U η) := fun A A' hA ↦
  DirectAction.phiBox_congr ζ U η A A' fun x hx μ ν _ ↦
    ⟨hA μ x (g.cubeOf_mem_enlarge (hζ x hx)),
      hA ν _ (g.cubeOf_add_unit_mem_enlarge (hζ x hx) μ),
      hA μ _ (g.cubeOf_add_unit_mem_enlarge (hζ x hx) ν),
      hA ν x (g.cubeOf_mem_enlarge (hζ x hx))⟩

/-! ### The indicators of the cubes as weights -/

/-- **The indicator of a cube as a weight**: `1` at the sites of the cube `c` and `0` elsewhere.
The weights of the cubes of a grid are a partition of unity (`sum_cubeWeight`), the simplest
weights `ζ_□` of Balaban Core `eq:cube-partition`. -/
def cubeWeight (c : g.Idx) (x : Site n) : ℝ :=
  if g.cubeOf x = c then 1 else 0

variable {g}

omit [NeZero n] in
theorem cubeWeight_apply (c : g.Idx) (x : Site n) :
    g.cubeWeight c x = if g.cubeOf x = c then 1 else 0 :=
  rfl

omit [NeZero n] in
@[simp]
theorem cubeWeight_cubeOf (x : Site n) : g.cubeWeight (g.cubeOf x) x = 1 := by
  simp [cubeWeight]

omit [NeZero n] in
theorem cubeWeight_eq_zero {c : g.Idx} {x : Site n} (h : g.cubeOf x ≠ c) :
    g.cubeWeight c x = 0 := by
  simp [cubeWeight, h]

omit [NeZero n] in
theorem cubeOf_eq_of_cubeWeight_ne_zero {c : g.Idx} {x : Site n} (h : g.cubeWeight c x ≠ 0) :
    g.cubeOf x = c :=
  not_not.1 fun h' ↦ h (cubeWeight_eq_zero h')

omit [NeZero n] in
theorem cubeWeight_nonneg (c : g.Idx) (x : Site n) : 0 ≤ g.cubeWeight c x := by
  unfold cubeWeight
  split_ifs <;> norm_num

omit [NeZero n] in
theorem cubeWeight_le_one (c : g.Idx) (x : Site n) : g.cubeWeight c x ≤ 1 := by
  unfold cubeWeight
  split_ifs <;> norm_num

/-- **The weights of the cubes sum to `1`** (Balaban Core `eq:cube-partition`): every site lies in
exactly one cube. -/
theorem sum_cubeWeight (x : Site n) : ∑ c, g.cubeWeight c x = 1 := by
  simp [cubeWeight]

/-- The weight of a cube vanishes outside its sites. -/
theorem cubeWeight_eq_zero_of_notMem_unionSites {c : g.Idx} {x : Site n}
    (hx : x ∉ g.unionSites {c}) : g.cubeWeight c x = 0 :=
  cubeWeight_eq_zero fun h ↦ hx (g.mem_unionSites.2 (by simp [h]))

/-- **The action of a cube reads the field on the cubes which touch it**
(`CubeGrid.readsCubes_phiBox`). -/
theorem readsCubes_phiBox_cubeWeight (c : g.Idx) (U : Config N n) (η : ℝ) :
    ReadsCubes (fun _ x ↦ g.cubeOf x) (Cubes.enlarge {c} : Set g.Idx)
      (DirectAction.phiBox (g.cubeWeight c) U η) :=
  g.readsCubes_phiBox (fun _ hx ↦ by simp [cubeOf_eq_of_cubeWeight_ne_zero hx]) U η

/-! ### The cubes which touch a cube -/

/-- The cubes which touch a cube are connected (`Cubes.IsConn.enlarge`). -/
theorem isConn_enlarge_singleton (c : g.Idx) : Cubes.IsConn (Cubes.enlarge {c}) :=
  (Cubes.isConn_singleton c).enlarge

/-- At most `3⁴` cubes touch a cube (`Cubes.card_enlargeIter_le_two_mul_add_one`). -/
theorem card_enlarge_singleton_le (c : g.Idx) : #(Cubes.enlarge {c}) ≤ 3 ^ 4 := by
  simpa using Cubes.card_enlargeIter_le_two_mul_add_one 1 ({c} : Finset g.Idx)

/-- **At most `#Y` cubes have their touching cubes in `Y`**: a cube lies among the cubes which
touch it. -/
theorem card_filter_enlarge_subset_le (Y : Finset g.Idx) :
    #{c | Cubes.enlarge {c} ⊆ Y} ≤ #Y :=
  card_le_card fun c hc ↦ (mem_filter.1 hc).2 (Cubes.subset_enlarge _ (mem_singleton_self c))

end CubeGrid

end WilsonLoop

end CoreLean
