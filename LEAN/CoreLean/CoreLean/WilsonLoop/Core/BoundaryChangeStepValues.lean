module

public import CoreLean.WilsonLoop.Core.BoundaryChangeStep

/-!
# The values of the fluctuation in the setting of the change of the boundary field
-/


@[expose] public section

open Finset MeasureTheory

open scoped ENNReal Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

namespace WilsonLoop

open Cubes CubeGrid GaugeGroup GaugeGroup.LieSpace

variable {N : ℕ}


namespace Label

variable {C : CubeSystem} {n : ℕ}

end Label

namespace Scales

variable {G : GaugeGroup N} {hG : G.LieInput} (S : Scales) (n : ℕ) (hn : n + 1 ≤ S.k)
  (T : Finset (Fin 4 × Site (S.L * S.cellNum (n + 1))))

end Scales

namespace HistoryTests

section Objects

variable {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem} (H : HistoryTests C G)
  (P : BoundaryParams C G) {n : ℕ} (ℓ : Label C n) {hk : n < C.k} (σ : ℓ.StepChoice hk)
  (hLR : 27 < 8 * C.L * C.R (n + 1)) (W : Finset (Site C.size)) (V : Data G C.toScales)
  (Vn : GField G (C.cellNum n))

end Objects

/-! ### The data of a step -/

variable {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem} (H : HistoryTests C G)

namespace BoundaryChangeStep

variable {H} {eM₁ R₂ : ℕ} {n : ℕ} {ℓ : Label C n} {hk : n < C.k} {σ : ℓ.StepChoice hk}
  (S : H.BoundaryChangeStep eM₁ R₂ σ)

omit [CompactSpace G.carrier] in
/-- The log radius `r_G` of the numbers of the boundary field is that of the tests
(`toCubeTestParams_eq`). -/
theorem P_r_eq_cubeTest_r : S.P.r = H.cubeTest.r :=
  congrArg CubeTestParams.r S.toCubeTestParams_eq

/-- **`Ψ_{n+1}` of the step is `boundaryChange`** on the bonds `𝖻^*(Ω_{n+1})`, with the sets `𝖲`
and `𝖳` and the boundary field read along the bond of `T^{(n)}` of each bond
(`Scales.stepBoundaryChange`). -/
theorem change_eq_boundaryChange :
    S.change = boundaryChange S.g (H.ϑ n).toReal
      (C.bondOfUnitBond n hk S.unitBonds ⁻¹' S.boundaryBonds)
      (C.bondOfUnitBond n hk S.unitBonds ⁻¹' ↑(C.fluctTestBonds hk σ.region))
      (fun t ↦ S.boundaryField (C.bondOfUnitBond n hk S.unitBonds t)) :=
  rfl

omit [CompactSpace G.carrier] in
/-- The fluctuation vanishes at the bonds of `T^{(n)}` whose unit bond is not in `𝖻^*(Ω_{n+1})`. -/
theorem fluct_of_notMem (A : S.unitBonds → LieSpace S.P.hG) {b : Fin 4 × Site (C.cellNum n)}
    (hb : C.unitBond n hk b ∉ S.unitBonds) : S.fluct A b = 0 :=
  Scales.fluctOnBonds_of_notMem _ hb

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

end BoundaryChangeStep

end HistoryTests

end WilsonLoop

end CoreLean
