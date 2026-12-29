module

public import CoreLean.WilsonLoop.Core.BareFibreIntegrand
public import CoreLean.WilsonLoop.Core.BondStencilVertices
public import CoreLean.WilsonLoop.Core.UnitAverageTransfer
public import CoreLean.WilsonLoop.Core.UnitCentralMapAnalytic
public import CoreLean.WilsonLoop.Sanity.Gauge

/-!
# The map of the central bonds is a decimated bond-local stencil

Supplement `S-sec:symbols` ("Symbols"), `S-eq:vertex-symbols`; Core `lem:unit-average-bond`,
`prop:relative-average`(viii): at the configuration `e^{iz}` of a field `z` on the bonds of the
unit lattice `T^{(n)}` of a step, the map of the central bonds `ν ↦ (L q_c(e^{iz}) ν(c))_c`
(`unitCentralMap`) is diagonal in the bonds `c` of `T^{(n+1)}`, and its block `L q_c` at `c` is a
function of `z` on the bonds of the box `[-L/2, 3L/2]⁴` from the image `L c₋` of the first end of
`c`, the same function at every bond in the direction of `c` and on every torus of at least two
blocks per side (`unitQc_eq_of_forall_inR`): it is `L q` of the reference torus `(ℤ/2L)^4` at its
bond `(μ, 0)`, at the configuration `e^{iβ}` of the field `β` read from the box
(`unitCentralCoeff`), a real analytic function of `β` at `0` (`analyticAt_unitCentralCoeff`).
So, read in a chart `(y, d) ↦ (μ(d), φ(y) + o(d))` of the translations of a coarser lattice on the
bonds, the map of the central bonds is a decimated bond-local stencil
(`IsDecimatedBondLocalStencil`): it reads the fields of the bonds at the points `y` of the chart
itself and the field `z` at the points `L φ(y)` (`isDecimatedBondLocalStencil_unitCentralMap`).

## Main definitions

* `unitCentralCoeff hG r L μ β`: `L q` of the reference torus at the bond `(μ, 0)` and the
  configuration `e^{iβ}`, as a real linear map of `𝔤`.
* `unitCentralStencilCoeff hG r L μ`: the coefficients of the stencil of the map of the central
  bonds, diagonal in the points of the cell.

## Main statements

* `analyticAt_unitCentralCoeff`: the coefficients are real analytic at `0`.
* `unitQcLie_eq_unitCentralCoeff`: `L q_c` is the coefficient at the field read from the box of
  `c`.
* `isDecimatedBondLocalStencil_unitCentralMap`: **the map of the central bonds is a decimated
  bond-local stencil**.

## References

* Supplement (`BALABAN_SUPPLEMENT.tex`) `S-sec:symbols` ("Symbols"), `S-eq:vertex-symbols`.
* Core (`BALABAN_CORE.tex`) `def:unit-average`, `lem:unit-average-bond`,
  `prop:relative-average`(viii).
-/

@[expose] public section

open Filter
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open GaugeGroup LatticePaths RelativeAverage AxialReference

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

variable {G : GaugeGroup N} (hG : G.LieInput) (r : ℝ) (L : ℕ) [NeZero L]

/-! ### The coefficients -/

/-- **The coefficient of the map of the central bonds** (Core `lem:unit-average-bond`,
`prop:relative-average`(viii)): at the field `β` on the bonds of the reference torus `(ℤ/2L)^4`,
which holds the box of one bond, `L q` at the bond `(μ, 0)` of the block lattice `(ℤ/2)^4` and at
the configuration `e^{iβ}`, as a real linear map of `𝔤` (`unitQcLie`).  For `L = 2h + 1` this is
upstream's reference torus `(ℤ/(4h + 2))^4` of `RelativeAverage.relAvg_reference`, read through
`RelativeAverage.refConfig` and `RelativeAverage.refForm`
(`RelativeAverage.refForm_eq_boxTransport`). -/
def unitCentralCoeff (μ : Fin 4) (β : Fin 4 × Site (L * 2) → LieSpace hG) :
    LieSpace hG →L[ℝ] LieSpace hG :=
  LinearMap.toContinuousLinearMap (unitQcLie hG r L (expField hG 1 β).toConfig (μ, 0))

theorem unitCentralCoeff_apply (μ : Fin 4) (β : Fin 4 × Site (L * 2) → LieSpace hG)
    (X : LieSpace hG) :
    unitCentralCoeff hG r L μ β X = unitQcLie hG r L (expField hG 1 β).toConfig (μ, 0) X :=
  rfl

variable {hG r L}

/-- **The coefficients of the map of the central bonds are real analytic at `0`** (Core
`lem:unit-average-bond`(i)): `β ↦ e^{iβ}` is a real analytic family through `1`
(`analyticAt_expField_apply`), along which `L q_c` is real analytic (`analyticAt_unitQcLie`). -/
theorem analyticAt_unitCentralCoeff [NeZero N] (hr : 0 < r) (hr₁ : r ≤ 1) (hL : Odd L)
    (μ : Fin 4) : AnalyticAt ℝ (unitCentralCoeff hG r L μ) 0 :=
  analyticAt_toContinuousLinearMap_iff.2 fun X ↦
    analyticAt_unitQcLie hr hr₁ hL (fun σ w ↦ analyticAt_expField_apply hG 1 σ w 0)
      (show (expField hG 1 0).toConfig = 1 by rw [expField_zero, GField.toConfig_one]) (μ, 0) X

/-- **`L q_c` is the coefficient at the field read from the box of `c`** (Core
`lem:unit-average-bond`, `prop:relative-average`(viii)): for odd `L`, on a torus of at least two
blocks per side, if the configuration `V` on the box `[-L/2, 3L/2]⁴` from `L c₋` is `e^{iβ}` read
from the reference torus (`β` at the offset `v` of the box sits at the point `v` of `(ℤ/2L)^4`),
then `L q_c(V) = unitCentralCoeff β` (`unitQc_eq_of_forall_inR`). -/
theorem unitQcLie_eq_unitCentralCoeff [NeZero N] {m : ℕ} [NeZero (L * m)] (hL : Odd L)
    (hm : 2 ≤ m) {V : Config N (L * m)} {c : Fin 4 × Site m}
    {β : Fin 4 × Site (L * 2) → LieSpace hG}
    (hV : ∀ v, InR (L / 2) v → ∀ ν,
      V ν (ofs (scaleSite L c.2) v) = expU (Complex.I • LieSpace.val (β (ν, ofs 0 v)))) :
    unitQcLie hG r L V c = (unitCentralCoeff hG r L c.1 β : LieSpace hG →ₗ[ℝ] LieSpace hG) := by
  refine LinearMap.ext fun X ↦ ?_
  rw [ContinuousLinearMap.coe_coe, unitCentralCoeff_apply, unitQcLie, unitQcLie,
    unitQc_eq_of_forall_inR hL hm le_rfl (c' := (c.1, 0)) rfl fun v hv ν ↦ ?_]
  rw [hV v hv ν, show scaleSite L (0 : Site 2) = 0 from funext fun _ ↦ by simp [scaleSite]]
  simp [expField_apply, GField.toConfig_apply]

/-! ### The stencil -/

variable (hG r L)

/-- **The coefficients of the stencil of the map of the central bonds**: from the point `d` to the
point `d'` of the cell, `0` for `d ≠ d'`, and for `d = d'` the coefficient `unitCentralCoeff` in
the direction `μ(d')` of the bond `d'` at the field on the slots of `d'`. -/
def unitCentralStencilCoeff {D : Type*} [DecidableEq D] (μ : D → Fin 4) (_ : Unit) (d' d : D)
    (β : D × Fin 4 × Site (L * 2) → LieSpace hG) : LieSpace hG →L[ℝ] LieSpace hG :=
  if d = d' then unitCentralCoeff hG r L (μ d') fun x ↦ β (d', x) else 0

variable {hG r L}

/-- **The coefficients of the stencil of the map of the central bonds are real analytic at `0`**
(`analyticAt_unitCentralCoeff`). -/
theorem analyticAt_unitCentralStencilCoeff [NeZero N] {D : Type*} [Fintype D] [DecidableEq D]
    (hr : 0 < r) (hr₁ : r ≤ 1) (hL : Odd L) (μ : D → Fin 4) (t : Unit) (d' d : D) :
    AnalyticAt ℝ (unitCentralStencilCoeff hG r L μ t d' d) 0 := by
  unfold unitCentralStencilCoeff
  split_ifs
  · exact (analyticAt_unitCentralCoeff hr hr₁ hL (μ d')).comp_of_eq
      ((ContinuousLinearMap.pi fun x ↦ ContinuousLinearMap.proj (R := ℝ)
        (φ := fun _ : D × Fin 4 × Site (L * 2) ↦ LieSpace hG) (d', x)).analyticAt 0)
      rfl
  · exact analyticAt_const

/-- **The map of the central bonds is a decimated bond-local stencil** (Supplement
`S-sec:symbols`, "Symbols"; Core `lem:unit-average-bond`, `prop:relative-average`(viii)): for odd
`L`, on a block lattice `(ℤ/m)^4` of at least two blocks per side, let a coarser lattice act on a
set `T` of bonds through a chart whose point `(y, d)` is the bond `(μ(d), φ(y) + o(d))`.  Then the
family `z ↦ (ν ↦ (L q_c(e^{iz}) ν(c))_{c ∈ T})` of the fields `z` on the bonds of the unit lattice,
read along `M = L m`, is the decimated bond-local stencil which reads the fields of `T` at the
points `y` of the chart, with the single shift `0`, and the field `z` at the points `ι(y) = L φ(y)`,
with the slots `(ν, L o(d) + v)` at the offsets `v` of the box of a bond and the coefficients
`unitCentralStencilCoeff` (`unitQcLie_eq_unitCentralCoeff`). -/
theorem isDecimatedBondLocalStencil_unitCentralMap [NeZero N] {K m M : ℕ} [NeZero K]
    [NeZero (L * m)] [NeZero M] (e : M = L * m) (hL : Odd L) (hm : 2 ≤ m)
    {T : Finset (Fin 4 × Site m)} [AddAction (Site K) T] {D : Type*} [Fintype D] [DecidableEq D]
    {c : AddAction.FundamentalChart (Site K) D T} {φ : Site K → Site m} {μ : D → Fin 4}
    {o : D → Fin 4 → ℤ}
    (hc : ∀ y d, (c.equiv (y, d) : Fin 4 × Site m) = (μ d, φ y + fun i ↦ (o d i : ZMod m)))
    {ι : Site K → Site M} (hι : ∀ y, (ι y).cast e = scaleSite L (φ y)) :
    IsDecimatedBondLocalStencil c c id ι (fun _ : Unit ↦ 0)
      (fun x : D × Fin 4 × Site (L * 2) ↦ x.2.1)
      (fun x ↦ (L : ℤ) • o x.1 + rep 0 (L / 2) x.2.2) (unitCentralStencilCoeff hG r L μ)
      (bareMapFamily hG fun V : Config N M ↦ unitCentralMap hG r L (V.cast e) T) := by
  intro b f y d'
  simp only [Fintype.sum_unique, id, Pi.zero_apply, Int.cast_zero]
  rw [show (y + fun _ ↦ (0 : ZMod K)) = y from add_zero y,
    Finset.sum_eq_single d' (fun d _ hd ↦ by simp [unitCentralStencilCoeff, hd]) (by simp),
    unitCentralStencilCoeff, ite_eq_left_of_eq_true _ _ (eq_self d')]
  change unitQcLie hG r L ((expField hG 1 b).toConfig.cast e) (c.equiv (y, d')).1
    (f.ofLp (c.equiv (y, d'))) = _
  rw [hc]
  have hn := (Nat.four_mul_div_two_add_two_le_mul_iff hL).2 (le_refl 2)
  rw [unitQcLie_eq_unitCentralCoeff hL hm fun v hv ν ↦ ?_]
  · rfl
  have : NeZero m := ⟨by omega⟩
  have hs : (ofs (scaleSite L (φ y + fun i ↦ (o d' i : ZMod m))) v).cast e.symm =
      ι y + fun i ↦ ((((L : ℤ) • o d' + v) i : ℤ) : ZMod M) := by
    subst e
    rw [Site.cast_rfl]
    refine (ofs_scaleSite_ofs L (φ y) (o d') v).trans ?_
    rw [← hι, Site.cast_rfl]
    rfl
  rw [Config.cast_apply_eq, rep_ofs_of_inR hn hv, hs]
  simp [expField_apply, GField.toConfig_apply]

end CoreLean.WilsonLoop
