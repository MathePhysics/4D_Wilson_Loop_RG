import CoreLean.WilsonLoop.Core.FluctuationCoordinates
import CoreLean.WilsonLoop.Core.UnitAverageReal
import CoreLean.WilsonLoop.Core.UnitAverageEstimates
import CoreLean.WilsonLoop.ForMathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# A real invertible average on the unit lattice

At a bond `c` of `T^{(n+1)}` where the hypothesis of `lem:unit-average-bond` of the Core
(`Continuum Limit Drafts/BALABAN_CORE.tex`) holds with a form `A` with values in `𝔤`, the map
`L q_c` is invertible (`lem:unit-average-bond`(i)) and the linear part `Q̃` of the average maps
the forms with values in `𝔤` to values in `𝔤` at `c` (`lem:unit-average-bond`(iv)).  This file
packages these two conclusions at the bonds of a set `cs` (`IsRealUnitAverage`) and derives what
the Gaussian normalisation of a step uses: `L q_c` and `(L q_c)⁻¹` map `𝔤` to itself, the real map
`L q_c` of `𝔤` is bijective, and the factor `∏_c |det(L q_c)|⁻¹` is positive.

## Main definitions

* `CoreLean.WilsonLoop.IsRealUnitAverage G r L V cs`: at the bonds `c ∈ cs`, `L q_c` is invertible
  and `Q̃` is real.

## Main statements

* `CoreLean.WilsonLoop.IsRealUnitAverage.of_isNearTrivialWith`: from the hypothesis of
  `lem:unit-average-bond` with a form with values in `𝔤`.
* `CoreLean.WilsonLoop.IsRealUnitAverage.mapsTo_unitQc`, `mapsTo_inverse_unitQc`,
  `bijective_unitQcLie`, `centralFactor_pos`.

## References

* Core, `lem:unit-average-bond`(i), (iv) and its proof, `def:coordinate-setting`,
  `def:unit-average`.
-/

open Function

noncomputable section

namespace CoreLean

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

namespace WilsonLoop

open _root_.CoreLean.GaugeGroup

/-- **The average on the unit lattice is invertible and real at the bonds of `cs`**: at every
`c ∈ cs` the map `L q_c` is invertible (Core, `lem:unit-average-bond`(i)) and `Q̃ B` takes a value
in `𝔤` at `c` for every form `B` with values in `𝔤` (`lem:unit-average-bond`(iv)).  By
`IsRealUnitAverage.of_isNearTrivialWith` this holds wherever the hypothesis of
`lem:unit-average-bond` holds with a form `A` with values in `𝔤` (a real setting of the
coordinates, `def:coordinate-setting`).

"Real" means that the form `A` of the hypothesis of `lem:unit-average-bond` has values in `𝔤`, as
in a real setting of `def:coordinate-setting`.  Upstream's `CoordSetting.IsReal`
(`CoreLean/RetainedUnitLinearising*.lean`) is a property of the whole setting of the coordinates;
this structure records only its two consequences for the average at the bonds of `cs`. -/
structure IsRealUnitAverage {m : ℕ} (G : GaugeGroup N) (r : ℝ) (L : ℕ) [NeZero (L * m)]
    (V : Config N (L * m)) (cs : Finset (Fin 4 × Site m)) : Prop where
  /-- `L q_c` is invertible. -/
  isUnit : ∀ c ∈ cs, IsUnit ((L : ℂ) • unitQc r L V c)
  /-- `Q̃` maps the forms with values in `𝔤` to forms with values in `𝔤` at the bonds of `cs` (the
  proof of `lem:unit-average-bond`(iv)). -/
  mem_lie : ∀ c ∈ cs, ∀ B : Form1 N (L * m), (∀ σ w, B σ w ∈ G.lie) → unitQ r L V B c.1 c.2 ∈ G.lie

variable {G : GaugeGroup N} {m : ℕ} {r : ℝ} {L : ℕ} [NeZero (L * m)] {V : Config N (L * m)}
  {cs : Finset (Fin 4 × Site m)}

/-- **A real setting of the coordinates at the bonds of `cs`** gives a real invertible average
(Core, `lem:unit-average-bond`(i), (iv)): at every `c ∈ cs` the hypothesis of
`lem:unit-average-bond` holds with a form `A` with values in `𝔤` on the bonds of `B^1(c)`. -/
theorem IsRealUnitAverage.of_isNearTrivialWith (hG : G.LieInput) (hr : G.IsLogRadius r)
    (hL : Odd L) (hm : 2 ≤ m)
    (h : ∀ c ∈ cs, ∃ (u : Site (L * m) → (Matrix (Fin N) (Fin N) ℂ)ˣ) (A : Form1 N (L * m)),
      IsNearTrivialWith L G V c (unitNearRadius r L) u A ∧
        ∀ σ w, blockPair L c.1 c.2 w → blockPair L c.1 c.2 (w + unit _ σ) → A σ w ∈ G.lie) :
    IsRealUnitAverage G r L V cs where
  isUnit c hc := by
    obtain ⟨u, A, hA, -⟩ := h c hc
    exact isUnit_unitQc hr hL hm hA
  mem_lie c hc B hB := by
    obtain ⟨u, A, hA, hAg⟩ := h c hc
    exact hA.unitQ_apply_mem_lie hG hr hL hm
      (unitNearRadius_lt_unitRadius_div_four hr.pos hL.pos).le hAg fun σ w _ _ ↦ hB σ w

variable (hV : IsRealUnitAverage G r L V cs)
include hV

/-- In a real invertible average, `L q_c` maps `𝔤` to itself. -/
theorem IsRealUnitAverage.mapsTo_unitQc (hG : G.LieInput) {c : Fin 4 × Site m} (hc : c ∈ cs) :
    Set.MapsTo ((L : ℂ) • unitQc r L V c) G.lie G.lie := fun Z hZ ↦ by
  rw [smul_apply, unitQc_apply, Nat.cast_smul_eq_nsmul]
  refine (lieSubmodule hG).nsmul_mem (hV.mem_lie c hc _ fun σ w ↦ ?_) L
  rw [Form1.single_apply]
  split_ifs
  exacts [hZ, G.zero_mem_lie]

/-- In a real invertible average, `(L q_c)⁻¹` maps `𝔤` to itself. -/
theorem IsRealUnitAverage.mapsTo_inverse_unitQc (hG : G.LieInput) {c : Fin 4 × Site m}
    (hc : c ∈ cs) :
    Set.MapsTo (Ring.inverse ((L : ℂ) • unitQc r L V c) : Mat →L[ℂ] Mat) G.lie G.lie :=
  ContinuousLinearMap.mapsTo_ringInverse (S := lieSubmodule hG) (hV.isUnit c hc)
    (hV.mapsTo_unitQc hG hc)

/-- In a real invertible average, the real linear map `L q_c` of `𝔤` (`unitQcLie`) is bijective. -/
theorem IsRealUnitAverage.bijective_unitQcLie (hG : G.LieInput) {c : Fin 4 × Site m}
    (hc : c ∈ cs) : Bijective (unitQcLie hG r L V c) := by
  have hinj : Injective (unitQcLie hG r L V c) := fun X Y hXY ↦ by
    have h := congrArg LieSpace.val hXY
    simp only [unitQcLie, LieSpace.val_compress_of_mapsTo (T := ((L : ℂ) • unitQc r L V c :
      Mat →L[ℂ] Mat).toLinearMap.restrictScalars ℝ) fun _ hZ ↦ hV.mapsTo_unitQc hG hc hZ] at h
    have h₁ : ((L : ℂ) • unitQc r L V c) (LieSpace.val X) =
        ((L : ℂ) • unitQc r L V c) (LieSpace.val Y) := h
    refine LieSpace.val_injective ?_
    rw [← ContinuousLinearMap.ringInverse_apply_apply (hV.isUnit c hc) (LieSpace.val X), h₁,
      ContinuousLinearMap.ringInverse_apply_apply (hV.isUnit c hc)]
  exact ⟨hinj, LinearMap.injective_iff_surjective.1 hinj⟩

/-- **The factor `∏_c |det(L q_c)|⁻¹` is positive** in a real setting, the maps `L q_c` of `𝔤`
being invertible. -/
theorem IsRealUnitAverage.centralFactor_pos (hG : G.LieInput) : 0 < centralFactor hG r L V cs :=
  Finset.prod_pos fun _ hc ↦ inv_pos.2 <| abs_pos.2
    (LinearEquiv.isUnit_det' (LinearEquiv.ofBijective _ (hV.bijective_unitQcLie hG hc))).ne_zero

end WilsonLoop

end CoreLean
