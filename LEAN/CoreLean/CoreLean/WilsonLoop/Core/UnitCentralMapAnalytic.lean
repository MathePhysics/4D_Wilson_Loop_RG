module

public import CoreLean.WilsonLoop.Core.UnitConfigAnalytic
public import CoreLean.WilsonLoop.Core.UnitDataTranslation
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Analytic.LinearMap

/-!
# The map of the central bonds is analytic in the configuration

Core `lem:unit-average-bond`(i): the maps `L q_c` of the central bonds are analytic in the
configuration near `1`.  Along a family of configurations `V(p)`, real analytic at `p₀` with
`V(p₀) = 1`, the real linear maps `L q_c(V(p))` of `𝔤` are real analytic at `p₀`
(`analyticAt_unitQcLie`): they are holomorphic along the holomorphic families through `1`, whose
loops are trivial (`analyticAt_smul_unitQc_comp`, `Config.avgLoopsLtAt_one`), hence real analytic
along the real families (`Config.analyticAt_comp_of_forall_analyticAt`).  The map of the central
bonds `ν ↦ (L q_c(V) ν(c))_c` on `ℓ²` (`unitCentralMap`) is analytic along any family along which
its blocks `L q_c` are (`analyticAt_unitCentralMap_of_forall`), so along the analytic families
through `1` (`analyticAt_unitCentralMap`).

## Main statements

* `analyticAt_unitQcLie`: `p ↦ L q_c(V(p))` is analytic at `p₀` when `V` is, with `V(p₀) = 1`.
* `analyticAt_unitCentralMap_of_forall`, `analyticAt_unitCentralMap`: the map of the central bonds
  is analytic where its blocks are, and along the analytic families through `1`.

## References

* Core (`BALABAN_CORE.tex`) `lem:unit-average-bond`, `def:unit-average`.
-/

@[expose] public section

open Filter
open scoped Topology Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open GaugeGroup

variable {N : ℕ} {G : GaugeGroup N} {hG : G.LieInput} {r : ℝ} {L m : ℕ} [NeZero (L * m)]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {V : E → Config N (L * m)} {p₀ : E}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- **The maps `L q_c` are analytic in the configuration near `1`** (Core
`lem:unit-average-bond`(i)): for odd `L` and `0 < r ≤ 1`, along a family of configurations `V(p)`
real analytic at `p₀` with `V(p₀) = 1`, `p ↦ L q_c(V(p)) X` is real analytic at `p₀`.  The maps
are holomorphic along the holomorphic families through `1`, whose loops are trivial
(`analyticAt_smul_unitQc_comp`, `Config.avgLoopsLtAt_one`), hence real analytic along the real
families (`Config.analyticAt_comp_of_forall_analyticAt`). -/
theorem analyticAt_unitQcLie (hr : 0 < r) (hr₁ : r ≤ 1) (hL : Odd L)
    (hV : ∀ σ w, AnalyticAt ℝ (fun p ↦ ((V p σ w : GLN) : Mat)) p₀) (h1 : V p₀ = 1)
    (c : Fin 4 × Site m) (X : LieSpace hG) :
    AnalyticAt ℝ (fun p ↦ unitQcLie hG r L (V p) c X) p₀ := by
  have hq : AnalyticAt ℝ (fun p ↦ ((L : ℂ) • unitQc r L (V p) c) (LieSpace.val X)) p₀ :=
    Config.analyticAt_comp_of_forall_analyticAt (U := V)
      (F := fun W ↦ ((L : ℂ) • unitQc r L W c) (LieSpace.val X))
      (fun _ _ hW hW₀ ↦ (analyticAt_smul_unitQc_comp hL hr₁ hW
        (by rw [hW₀, h1]; exact Config.avgLoopsLtAt_one hr)).clm_apply analyticAt_const) hV
  exact ((LieSpace.proj hG).toContinuousLinearMap.analyticAt _).comp hq

/-- **The map of the central bonds is analytic where its blocks are**: if the maps `L q_c(V(p))` of
the bonds `c ∈ T` are real analytic at `p₀`, so is the map `ν ↦ (L q_c(V(p)) ν(c))_c` on `ℓ²`
(`unitCentralMap`, `analyticAt_toContinuousLinearMap_iff`). -/
theorem analyticAt_unitCentralMap_of_forall {T : Finset (Fin 4 × Site m)}
    (h : ∀ c ∈ T, ∀ X : LieSpace hG, AnalyticAt ℝ (fun p ↦ unitQcLie hG r L (V p) c X) p₀) :
    AnalyticAt ℝ (fun p ↦ LinearMap.toContinuousLinearMap (unitCentralMap hG r L (V p) T)) p₀ := by
  refine analyticAt_toContinuousLinearMap_iff.2 fun f ↦ ?_
  have hc : AnalyticAt ℝ (fun p (c : T) ↦ unitQcLie hG r L (V p) c.1 (f.ofLp c)) p₀ :=
    analyticAt_pi_iff.2 fun c ↦ h c.1 c.2 (f.ofLp c)
  exact (((PiLp.continuousLinearEquiv 2 ℝ fun _ : T ↦ LieSpace hG).symm.analyticAt _).comp
    hc).congr (Eventually.of_forall fun _ ↦ rfl)

/-- **The map of the central bonds is analytic in the configuration near `1`** (Core
`lem:unit-average-bond`(i)): for odd `L` and `0 < r ≤ 1`, along a family of configurations `V(p)`
real analytic at `p₀` with `V(p₀) = 1`, `p ↦ L q(V(p))` is real analytic at `p₀`
(`analyticAt_unitQcLie`, `analyticAt_unitCentralMap_of_forall`). -/
theorem analyticAt_unitCentralMap (hr : 0 < r) (hr₁ : r ≤ 1) (hL : Odd L)
    (hV : ∀ σ w, AnalyticAt ℝ (fun p ↦ ((V p σ w : GLN) : Mat)) p₀) (h1 : V p₀ = 1)
    (T : Finset (Fin 4 × Site m)) :
    AnalyticAt ℝ (fun p ↦ LinearMap.toContinuousLinearMap (unitCentralMap hG r L (V p) T)) p₀ :=
  analyticAt_unitCentralMap_of_forall fun c _ X ↦ analyticAt_unitQcLie hr hr₁ hL hV h1 c X

end CoreLean.WilsonLoop
