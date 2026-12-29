module

public import CoreLean.WilsonLoop.Core.CoordinateSetting
public import CoreLean.WilsonLoop.Core.UnitAverageReal
public import CoreLean.WilsonLoop.Core.UnitAverageEstimates
public import CoreLean.WilsonLoop.ForMathlib.LinearAlgebra.FiniteDimensional.Basic
public import CoreLean.WilsonLoop.GaugeGroup.LieSpace

/-!
# A real invertible average on the unit lattice, and a real setting of the coordinates

At a bond `c` of `T^{(n+1)}` where the hypothesis of `lem:unit-average-bond` of the Core
(`Continuum Limit Drafts/BALABAN_CORE.tex`) holds with a form `A` with values in `𝔤`, the map
`L q_c` is invertible (`lem:unit-average-bond`(i)) and the linear part `Q̃` of the average maps
the forms with values in `𝔤` to values in `𝔤` at `c` (`lem:unit-average-bond`(iv)).  This file
packages these two conclusions at the bonds of a set `cs` (`IsRealUnitAverage`) and derives that
`L q_c`, `(L q_c)⁻¹`, `h` and `C` preserve `𝔤`.  In a *real* setting of the coordinates
(`def:coordinate-setting`: `V^ref` is a gauge field on `𝖻' ∪ 𝖿'`) the forms `A` have values in
`𝔤`, and the linearising transformation `B ↦ B - h D̃(B)` preserves the forms with values in `𝔤`
(`prop:unit-linearising`(ii), (iii)).

## Main definitions

* `CoreLean.WilsonLoop.IsRealUnitAverage G r L V cs`: at the bonds `c ∈ cs`, `L q_c` is invertible
  and `Q̃` is real.
* `CoreLean.WilsonLoop.unitQcLie`, `centralFactor`: `L q_c` as a real linear map of `𝔤`, and the
  factor `Π_c |det(L q_c)|⁻¹` of the central bonds (`eq:jacobian`, `def:step-weights`(iii)).
* `CoreLean.WilsonLoop.IsRealCoordinateSetting G r S F V`: a real setting of the coordinates
  (`def:coordinate-setting`), `V^ref` with values in `G` on `𝖻'`;
  `IsRealCoordinateSetting.of_gField`: the setting of a gauge field is real.

## Main statements

* `CoreLean.WilsonLoop.IsRealUnitAverage.of_isNearTrivialWith`: from the hypothesis of
  `lem:unit-average-bond` with a form with values in `𝔤`, at a radius up to twice the Core's.
* `CoreLean.WilsonLoop.IsRealUnitAverage.mapsTo_unitQc`, `mapsTo_inverse_unitQc`,
  `unitH_apply_mem_lie`, `unitProj_apply_mem_lie`: `L q_c`, `(L q_c)⁻¹`, `h` and `C` preserve `𝔤`.
* `CoreLean.WilsonLoop.IsRealUnitAverage.bijective_unitQcLie`, `det_unitQcLie_ne_zero`,
  `centralFactor_pos`: the real linear maps `L q_c` of `𝔤` are bijective, with nonzero
  determinants, and `Π_c |det(L q_c)|⁻¹ > 0`.
* `CoreLean.WilsonLoop.IsRealCoordinateSetting.valuedIn_lie`,
  `IsRealCoordinateSetting.isRealUnitAverage`: in a real setting, every form `A` has values in
  `𝔤` and the average is real and invertible.
* `CoreLean.WilsonLoop.IsRealCoordinateSetting.unitLinearising_apply_mem_lie`: in a real setting,
  the linearising transformation preserves the forms with values in `𝔤`.

## References

* Core, `lem:unit-average-bond`(i), (iv) and its proof, `def:coordinate-setting`,
  `def:unit-average`, `prop:unit-linearising`(ii), `lem:logarithm`, `eq:jacobian`,
  `eq:step-constant`, `lem:jacobian-factor`(iv).
-/

@[expose] public section

open Function

open scoped Matrix.Norms.L2Operator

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
in a real setting of `def:coordinate-setting` (`IsRealCoordinateSetting`, upstream's
`CoordSetting.IsReal`), which is a property of the whole setting of the coordinates; this structure
records only its two consequences for the average at the bonds of `cs`
(`IsRealCoordinateSetting.isRealUnitAverage`). -/
structure IsRealUnitAverage {m : ℕ} (G : GaugeGroup N) (r : ℝ) (L : ℕ) [NeZero (L * m)]
    (V : Config N (L * m)) (cs : Finset (Fin 4 × Site m)) : Prop where
  /-- `L q_c` is invertible. -/
  isUnit : ∀ c ∈ cs, IsUnit ((L : ℂ) • unitQc r L V c)
  /-- `Q̃` maps the forms with values in `𝔤` to forms with values in `𝔤` at the bonds of `cs` (the
  proof of `lem:unit-average-bond`(iv)). -/
  mem_lie : ∀ c ∈ cs, ∀ B : Form1 N (L * m), (∀ σ w, B σ w ∈ G.lie) → unitQ r L V B c.1 c.2 ∈ G.lie

/-! ### The real linear maps `L q_c` of `𝔤` -/

section UnitQcLie

variable {G : GaugeGroup N} (hG : G.LieInput) {m : ℕ} (r : ℝ) (L : ℕ) [NeZero (L * m)]

/-- **The map `L q_c` as a real linear map of `𝔤`** (Core, `eq:jacobian`, `def:step-weights`(iii)):
the compression to `𝔤` of `L q_c` (`unitQc`), which is its restriction where `q_c` preserves `𝔤`
(in a real setting, `lem:unit-average-bond`(iv), `LieSpace.compress_eq_restrict`).  At a complex
configuration `q_c` does not preserve `𝔤`, and `lem:jacobian-factor`(ii) takes instead the
determinant of the complex linear map `L q_c` of `𝔤^c`, which is not this one. -/
def unitQcLie (V : Config N (L * m)) (c : Fin 4 × Site m) : LieSpace hG →ₗ[ℝ] LieSpace hG :=
  LieSpace.compress hG (((L : ℂ) • unitQc r L V c).toLinearMap.restrictScalars ℝ)

/-- **The factor of the central bonds** (Core, `eq:step-constant`): `z = ∏_{c ∈ s} |det(L q_c)|⁻¹`
for a set `s` of bonds of the block lattice, the determinant being that of the real linear map
`L q_c` of `𝔤` (`unitQcLie`), as in `lem:jacobian-factor`(iv).  At a step, `s = 𝖼(Ω_{n+1})` and
`V` is the field of the data of `lem:old-tests`(ii), and this is `z^{(n)}` of
`def:step-weights`(iii).  This is the real determinant of `lem:jacobian-factor`(iv); at complex
fields `lem:jacobian-factor`(ii) uses the complex determinant on `𝔤^c`, not defined here. -/
def centralFactor (V : Config N (L * m)) (s : Finset (Fin 4 × Site m)) : ℝ :=
  ∏ c ∈ s, |LinearMap.det (unitQcLie hG r L V c)|⁻¹

end UnitQcLie

variable {G : GaugeGroup N} {m : ℕ} {r : ℝ} {L : ℕ} [NeZero (L * m)] {V : Config N (L * m)}
  {cs : Finset (Fin 4 × Site m)}

/-- **The hypothesis of `lem:unit-average-bond` with a real form at the bonds of `cs`** gives a
real invertible average (Core, `lem:unit-average-bond`(i), (iv)): at every `c ∈ cs` the hypothesis
of `lem:unit-average-bond` holds with a radius `ρ ≤ r_0²/(16 L³)` and a form `A` with values in
`𝔤` on the bonds of `B^1(c)`.  The Core's radius is `r_0²/(32 L³)` (`unitNearRadius_le_two_mul`);
up to twice that covers the configurations `e^{iB'}V^ref` of the charts centred at `Ψ(W, B̃)`
(`IsNearTrivialWith.move`). -/
theorem IsRealUnitAverage.of_isNearTrivialWith (hG : G.LieInput) (hr : G.IsLogRadius r)
    (hL : Odd L) (hm : 2 ≤ m) {ρ : ℝ} (hρ : ρ ≤ 2 * unitNearRadius r L)
    (h : ∀ c ∈ cs, ∃ (u : Site (L * m) → (Matrix (Fin N) (Fin N) ℂ)ˣ) (A : Form1 N (L * m)),
      IsNearTrivialWith L G V c ρ u A ∧
        ∀ σ w, blockPair L c.1 c.2 w → blockPair L c.1 c.2 (w + unit _ σ) → A σ w ∈ G.lie) :
    IsRealUnitAverage G r L V cs where
  isUnit c hc := by
    obtain ⟨u, A, hA, -⟩ := h c hc
    exact isUnit_unitQc hr hL hm hA hρ
  mem_lie c hc B hB := by
    obtain ⟨u, A, hA, hAg⟩ := h c hc
    exact hA.unitQ_apply_mem_lie hG hr hL hm (hρ.trans (by
      linarith [unitNearRadius_le_unitRadius_div_32 hr.pos hL.pos, unitRadius_pos hr.pos hL.pos]))
      hAg fun σ w _ _ ↦ hB σ w

section RealUnitAverage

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

/-- In a real invertible average, `h` maps the forms with values in `𝔤` on `cs` to forms with
values in `𝔤`. -/
theorem IsRealUnitAverage.unitH_apply_mem_lie (hG : G.LieInput) {μ : Form1 N m}
    (hμ : ∀ c ∈ cs, μ c.1 c.2 ∈ G.lie) (σ : Fin 4) (w : Site (L * m)) :
    unitH r L V cs μ σ w ∈ G.lie := by
  rw [unitH_apply, Finset.sum_apply, Finset.sum_apply]
  refine (lieSubmodule hG).sum_mem fun c hc ↦ ?_
  rw [Form1.single_apply]
  split_ifs
  exacts [hV.mapsTo_inverse_unitQc hG hc (hμ c hc), G.zero_mem_lie]

/-- In a real invertible average, `C` maps the forms with values in `𝔤` to forms with values in
`𝔤`. -/
theorem IsRealUnitAverage.unitProj_apply_mem_lie (hG : G.LieInput) {B : Form1 N (L * m)}
    (hB : ∀ σ w, B σ w ∈ G.lie) (σ : Fin 4) (w : Site (L * m)) :
    unitProj r L V cs B σ w ∈ G.lie := by
  refine (lieSubmodule hG).sub_mem (hB σ w) (hV.unitH_apply_mem_lie hG (fun c hc ↦ ?_) σ w)
  change (L : ℂ) • unitQ r L V B c.1 c.2 ∈ G.lie
  rw [Nat.cast_smul_eq_nsmul]
  exact (lieSubmodule hG).nsmul_mem (hV.mem_lie c hc B hB) L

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

/-- In a real invertible average, the real linear map `L q_c` of `𝔤` (`unitQcLie`) has a nonzero
determinant. -/
theorem IsRealUnitAverage.det_unitQcLie_ne_zero (hG : G.LieInput) {c : Fin 4 × Site m}
    (hc : c ∈ cs) : LinearMap.det (unitQcLie hG r L V c) ≠ 0 :=
  (LinearEquiv.isUnit_det' (LinearEquiv.ofBijective _ (hV.bijective_unitQcLie hG hc))).ne_zero

/-- **The factor `∏_c |det(L q_c)|⁻¹` is positive** in a real setting, the maps `L q_c` of `𝔤`
being invertible. -/
theorem IsRealUnitAverage.centralFactor_pos (hG : G.LieInput) : 0 < centralFactor hG r L V cs :=
  Finset.prod_pos fun _ hc ↦ inv_pos.2 <| abs_pos.2 (hV.det_unitQcLie_ne_zero hG hc)

end RealUnitAverage

/-! ### A real setting of the coordinates -/

section RealSetting

variable {S : CoordinateSets L m} {F : Config N (L * m)}

/-- **A real setting of the coordinates** (Core, `def:coordinate-setting`: "the setting is real if
`V^ref` is a gauge field"): a setting of the coordinates (`IsCoordinateSetting`) in which
`V = V^ref` has values in `G` on `𝖻'`.  On `𝖿'` it is the fixed field, which has values in `G`
there, so that `V^ref` is a gauge field on `𝖻' ∪ 𝖿'`, as in upstream's `CoordSetting.IsReal`
(`CoreLean/RetainedStepSetting.lean`).  A setting whose `V^ref` is a gauge field (`GField`) is real
(`IsRealCoordinateSetting.of_gField`). -/
structure IsRealCoordinateSetting (G : GaugeGroup N) (r : ℝ) (S : CoordinateSets L m)
    (F V : Config N (L * m)) : Prop extends IsCoordinateSetting G r S F V where
  /-- `V^ref` has values in `G` on `𝖻'`. -/
  mem_fine : ∀ b ∈ S.fine, V b.1 b.2 ∈ G.carrier

/-- **A setting of the coordinates of a gauge field is real.** -/
theorem IsRealCoordinateSetting.of_gField {V : GField G (L * m)}
    (hV : IsCoordinateSetting G r S F V.toConfig) : IsRealCoordinateSetting G r S F V.toConfig :=
  { hV with mem_fine := fun b _ ↦ (V b.1 b.2).2 }

namespace IsRealCoordinateSetting

variable (hV : IsRealCoordinateSetting G r S F V)
include hV

/-- In a real setting, `V^ref` has values in `G` on the bonds of the two blocks `B^1(c)` of every
`c ∈ 𝖼'`, which lie in `𝖻' ∪ 𝖿'` (`CoordinateSets.mem_fine_or_mem_fixedBonds`). -/
theorem apply_mem_carrier {c : Fin 4 × Site m} (hc : c ∈ S.coarse) {σ : Fin 4}
    {w : Site (L * m)} (hw : blockPair L c.1 c.2 w) (hw' : blockPair L c.1 c.2 (w + unit _ σ)) :
    V σ w ∈ G.carrier := by
  rcases S.mem_fine_or_mem_fixedBonds hc (b := (σ, w)) ⟨hw, hw'⟩ with hb | hb
  · exact hV.mem_fine _ hb
  · rw [hV.eq_fixed _ hb]
    exact hV.fixed_mem _ hb

/-- **In a real setting the forms `A` have values in `𝔤`** (Core, `def:coordinate-setting`: "the
setting is real if `V^ref` is a gauge field; then `A` has its values in `𝔤`"): at every `c ∈ 𝖼'`,
every form `A` of the hypothesis of `lem:unit-average-bond` (`IsNearTrivialWith`) has values in `𝔤`
on the bonds of `B^1(c)` (`IsNearTrivialWith.valuedIn_lie`). -/
theorem valuedIn_lie (hr : G.IsLogRadius r) (hL : Odd L) {c : Fin 4 × Site m} (hc : c ∈ S.coarse)
    {u : Site (L * m) → (Matrix (Fin N) (Fin N) ℂ)ˣ} {A : Form1 N (L * m)}
    (h : IsNearTrivialWith L G V c (unitNearRadius r L) u A) :
    Form1.ValuedIn (blockPair L c.1 c.2) G.lie A :=
  h.valuedIn_lie hr (two_mul_unitNearRadius_le hr.pos hL.pos) fun _ _ ↦ hV.apply_mem_carrier hc

/-- **A real setting of the coordinates has a real invertible average** on `𝖼'` (Core,
`prop:unit-linearising`(i): "in a real setting `q_c` maps `𝔤` to itself"). -/
theorem isRealUnitAverage (hG : G.LieInput) (hr : G.IsLogRadius r) (hL : Odd L) (hm : 2 ≤ m) :
    IsRealUnitAverage G r L V S.coarse :=
  .of_isNearTrivialWith hG hr hL hm unitNearRadius_le_two_mul fun c hc ↦
    let ⟨u, A, h⟩ := hV.near c hc
    ⟨u, A, h, hV.valuedIn_lie hr hL hc h⟩

/-- **The linearising transformation of a real setting preserves `𝔤`** (Core,
`prop:unit-linearising`(ii): "`D̃(B)` is real for real `B` in a real setting"): for a form `B` with
values in `𝔤` and `‖B‖_∞ ≤ a_7`, `B - h D̃(B)` has values in `𝔤`. -/
theorem unitLinearising_apply_mem_lie (hG : G.LieInput) (hr : G.IsLogRadius r) (hL : Odd L)
    (hm : 2 ≤ m) {B : Form1 N (L * m)} (hB : ‖B‖ ≤ unitFixedRadius r L)
    (hBg : ∀ σ w, B σ w ∈ G.lie) (σ : Fin 4) (w : Site (L * m)) :
    unitLinearising r L V S.coarse B σ w ∈ G.lie := by
  refine (lieSubmodule hG).sub_mem (hBg σ w)
    ((hV.isRealUnitAverage hG hr hL hm).unitH_apply_mem_lie hG (fun c hc ↦ ?_) σ w)
  obtain ⟨u, A, h⟩ := hV.near c hc
  exact unitD_apply_mem_lie hG hr hL hm h (hV.valuedIn_lie hr hL hc h) (fun σ w _ _ ↦ hBg σ w)
    ((blockNorm_le_norm c B).trans hB)

end IsRealCoordinateSetting

end RealSetting

end WilsonLoop

end CoreLean
