module

public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Data.Finset.Piecewise

@[expose] public section

/-!
# Analyticity of a piecewise family of points of a finite product

For analytic families `u`, `v : D → Π i, F i` of points of a finite product and a finite set `t`
of coordinates, the family `p ↦ t.piecewise (u p) (v p)`, which takes the coordinates of `u p`
on `t` and those of `v p` elsewhere, is analytic: each of its coordinates is a coordinate of
`u` or of `v`.

## Main statements

* `AnalyticWithinAt.finsetPiecewise`, `AnalyticAt.finsetPiecewise`, `AnalyticOn.finsetPiecewise`,
  `AnalyticOnNhd.finsetPiecewise`.

## Implementation notes

This is the analyticity used by the Core's coefficients `ParamExp.coeff` of functions of the
parameters `s(Δ)` (`lem:parameter-expansion`), when some of the parameters are frozen at the
base point: `p ↦ t.piecewise p s` is analytic.  A Mathlib candidate, next to
`AnalyticAt.pi` in `Mathlib/Analysis/Analytic/Constructions.lean`.
-/

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {D : Type*} [NormedAddCommGroup D] [NormedSpace 𝕜 D] {ι : Type*} [Fintype ι]
  {F : ι → Type*} [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace 𝕜 (F i)] {t : Finset ι}
  [∀ i, Decidable (i ∈ t)] {u v : D → Π i, F i} {x : D} {s : Set D}

/-- **A piecewise family of points is analytic within a set**: for families `u`, `v` of points
of a finite product analytic within `s` at `x`, so is `p ↦ t.piecewise (u p) (v p)`. -/
theorem AnalyticWithinAt.finsetPiecewise (hu : AnalyticWithinAt 𝕜 u s x)
    (hv : AnalyticWithinAt 𝕜 v s x) :
    AnalyticWithinAt 𝕜 (fun p ↦ t.piecewise (u p) (v p)) s x := by
  refine AnalyticWithinAt.pi fun i ↦ ?_
  by_cases h : i ∈ t
  · simpa only [Finset.piecewise_eq_of_mem _ _ _ h] using analyticWithinAt_pi_iff.1 hu i
  · simpa only [Finset.piecewise_eq_of_notMem _ _ _ h] using analyticWithinAt_pi_iff.1 hv i

/-- **A piecewise family of points is analytic**: for analytic families `u`, `v` of points of a
finite product, `p ↦ t.piecewise (u p) (v p)`, the values of `u p` on `t` and of `v p` elsewhere,
is analytic. -/
theorem AnalyticAt.finsetPiecewise (hu : AnalyticAt 𝕜 u x) (hv : AnalyticAt 𝕜 v x) :
    AnalyticAt 𝕜 (fun p ↦ t.piecewise (u p) (v p)) x := by
  rw [← analyticWithinAt_univ] at hu hv ⊢
  exact hu.finsetPiecewise hv

theorem AnalyticOn.finsetPiecewise (hu : AnalyticOn 𝕜 u s) (hv : AnalyticOn 𝕜 v s) :
    AnalyticOn 𝕜 (fun p ↦ t.piecewise (u p) (v p)) s :=
  fun x hx ↦ (hu x hx).finsetPiecewise (hv x hx)

theorem AnalyticOnNhd.finsetPiecewise (hu : AnalyticOnNhd 𝕜 u s) (hv : AnalyticOnNhd 𝕜 v s) :
    AnalyticOnNhd 𝕜 (fun p ↦ t.piecewise (u p) (v p)) s :=
  fun x hx ↦ (hu x hx).finsetPiecewise (hv x hx)
