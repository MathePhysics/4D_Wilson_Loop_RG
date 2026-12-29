module

public import CoreLean.WilsonLoop.Core.BondLocalMapOffsets
public import CoreLean.WilsonLoop.Core.LieCCompression
public import CoreLean.WilsonLoop.Core.UnitAverageTransfer
public import CoreLean.WilsonLoop.Core.UnitGaugeFixing

/-!
# The linear parts of the transports are one function for all positions and all tori

Core `def:unit-form`(i), `prop:relative-average`(viii) ("One function for all scales"): the
transport `V(y, x)` from the site `y` of the block lattice to the point `x` of its block
(`unitTransport`, upstream's `RelativeAverage.trans`) reads the configuration only on the box of
`L y` (upstream's `RelativeAverage.trans_agree`), so the linear part `B ↦ B̃(y, x)` of the
transport of `e^{iB} V` (`unitTransportLin`) is one function of the configuration and the form on
that box: on two tori of at least two blocks per side, when the configurations agree on the boxes
of `y` and `y'`, `B̃(y, x)` is the value at `y'` of the form transported to the box of `y'`
(`RelativeAverage.boxTransport`).  At the trivial configuration this gives one formula for
`B̃(y, x)` on every torus, a linear map of the values of `B` at the integer offsets of the box from
`L y` (`unitTransportOneFormula`), the one read by the gauge-fixing map `A(1)` of the levels.

## Main definitions

* `unitTransportOneFormula N L x`: the linear part of the transport to `x` at `U = 1`, as a
  function of the values of the form at the integer offsets of the box.
* `gaugeFixingOneFormula hG L x`: its compression to `𝔤^c`, the formula of the gauge-fixing map
  `A(1)` (`coe_gaugeFixingOneFormula_apply`, `dependsOn_gaugeFixingOneFormula`).

## Main statements

* `unitTransportLin_apply_eq_of_forall_inR`: **`B ↦ B̃(y, x)` is one function of the configuration
  and the form on the box of `L y`**; `unitTransportLin_apply_eq_of_agree`: its value at two forms
  which agree on the boxes.
* `unitTransportLin_one_apply_eq_formula`: at `U = 1`, `B̃(y, x)` is the formula at the values of
  `B` read from `L y`.

## References

* Core (`BALABAN_CORE.tex`) `def:group-mean`, `def:unit-form`(i), `prop:relative-average`(viii).
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open RelativeAverage LatticePaths AxialReference BlockPaths

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

section Transfer

variable {m m' L : ℕ} [NeZero (L * m)] [NeZero (L * m')]

/-- **`B ↦ B̃(y, x)` is one function of the configuration and the form on the box of `L y`**
(Core `def:unit-form`(i), `prop:relative-average`(viii)): for odd `L`, on two tori of at least two
blocks per side, if two configurations agree on the positive bonds of the boxes `[-L/2, 3L/2]⁴`
from the images `L y`, `L y'` of two sites of the block lattices (`RelativeAverage.InR`), then
`B̃(y, x)` is `B̃'(y', x)` at the transport `B'` of `B` to the box of `y'`
(`RelativeAverage.boxTransport`).  The transports of `V` and `e^{iB} V` from `L y` read only the
box (upstream's `RelativeAverage.trans_agree`), so the functions whose derivatives are the linear
parts are one function of the data on the box (`fderiv_eq_comp_boxTransport_of_agree`). -/
theorem unitTransportLin_apply_eq_of_forall_inR (hL : Odd L) (hm : 2 ≤ m) (hm' : 2 ≤ m')
    {V : Config N (L * m)} {V' : Config N (L * m')} {y : Site m} {y' : Site m'}
    (hV : ∀ v, InR (L / 2) v → ∀ ν,
      V ν (ofs (scaleSite L y) v) = V' ν (ofs (scaleSite L y') v)) (x : blockPts L)
    (B : Form1 N (L * m)) :
    unitTransportLin L V y x B =
      unitTransportLin L V' y' x (boxTransport (L / 2) (scaleSite L y) (scaleSite L y') B) := by
  have h0 : EndOK (L / 2) 0 := fun σ ↦ by simp; omega
  refine congrArg (· B) (fderiv_eq_comp_boxTransport_of_agree
    ((Nat.four_mul_div_two_add_two_le_mul_iff hL).2 hm)
    ((Nat.four_mul_div_two_add_two_le_mul_iff hL).2 hm') hV
    (f := fun C ↦ (1 / Complex.I : ℂ) • LogM ((unitTransport L (AverageHolo.moveC V C) y x *
      (unitTransport L V y x)⁻¹ : Matˣ) : Mat))
    (f' := fun C ↦ (1 / Complex.I : ℂ) • LogM ((unitTransport L (AverageHolo.moveC V' C) y' x *
      (unitTransport L V' y' x)⁻¹ : Matˣ) : Mat)) fun C C' hA ↦ ?_)
  have h := trans_agree hA h0 x
  simp only [ofs_zero] at h
  rw [unitTransport_def, unitTransport_def, unitTransport_def, unitTransport_def, h.1, h.2]

/-- **`B̃(y, x)` is the same for configurations and forms which agree on the boxes of `L y` and
`L y'`** (Core `def:unit-form`(i), `prop:relative-average`(viii)): the two transports to the second
box agree (`RelativeAverage.boxTransport_eq_of_agree`). -/
theorem unitTransportLin_apply_eq_of_agree (hL : Odd L) (hm : 2 ≤ m) (hm' : 2 ≤ m')
    {V : Config N (L * m)} {V' : Config N (L * m')} {B : Form1 N (L * m)}
    {B' : Form1 N (L * m')} {y : Site m} {y' : Site m'}
    (h : Agree (L / 2) V B (scaleSite L y) V' B' (scaleSite L y')) (x : blockPts L) :
    unitTransportLin L V y x B = unitTransportLin L V' y' x B' := by
  rw [unitTransportLin_apply_eq_of_forall_inR hL hm hm' (fun v hv ν ↦ (h v hv ν).1),
    unitTransportLin_apply_eq_of_forall_inR hL hm' hm' (V' := V') (y' := y')
      (fun _ _ _ ↦ rfl) x B', boxTransport_eq_of_agree h]

variable [NeZero L]

variable (N L) in
/-- **The linear part of the transport at `U = 1` as one formula** (Core `def:unit-form`(i),
`prop:relative-average`(viii)): the value `B̃(y, x)` at the trivial configuration as a linear map
of the values `B(μ, L y + b)` of the form at the integer offsets `b` of the box from `L y`, the
linear part of the transport on the torus of two blocks per side at the form with these values
(`RelativeAverage.offsetForm`).  It is the same on every torus
(`unitTransportLin_one_apply_eq_formula`). -/
def unitTransportOneFormula (x : blockPts L) : (Fin 4 × (Fin 4 → ℤ) → Mat) →ₗ[ℂ] Mat :=
  (unitTransportLin L (1 : Config N (L * 2)) 0 x).toLinearMap ∘ₗ
    offsetForm (L / 2) (0 : Site (L * 2))

omit [NeZero L] in
/-- The formula reads only the box `[-L/2, 3L/2]⁴` (`RelativeAverage.InR`). -/
theorem dependsOn_unitTransportOneFormula (x : blockPts L) :
    DependsOn (unitTransportOneFormula N L x) {b | InR (L / 2) b.2} :=
  dependsOn_comp_offsetForm _ (L / 2) (0 : Site (L * 2))

omit [NeZero (L * m')] in
/-- **At `U = 1`, `B̃(y, x)` is the formula at the values of `B` read from `L y`** (Core
`def:unit-form`(i), `prop:relative-average`(viii)), on every torus of at least two blocks per
side (`unitTransportLin_apply_eq_of_forall_inR`). -/
theorem unitTransportLin_one_apply_eq_formula (hL : Odd L) (hm : 2 ≤ m) (B : Form1 N (L * m))
    (y : Site m) (x : blockPts L) :
    unitTransportLin L 1 y x B =
      unitTransportOneFormula N L x fun b ↦
        B b.1 (scaleSite L y + fun σ ↦ (b.2 σ : ZMod (L * m))) := by
  rw [unitTransportLin_apply_eq_of_forall_inR (V' := (1 : Config N (L * 2))) (y' := 0) hL hm
    le_rfl (fun _ _ _ ↦ rfl) x B, scaleSite_zero, boxTransport_eq_offsetForm]
  rfl

end Transfer

/-! ### The formula of the gauge-fixing map at `U = 1` -/

section GaugeFixing

open GaugeGroup GaugeGroup.LieSpace

variable {G : GaugeGroup N} (hG : G.LieInput) {L : ℕ}

variable (L) in
/-- **The formula of the gauge-fixing map at `U = 1`** (Core `def:unit-form`(i)) at a point `x` of
a block, in the values of a `𝔤^c`-valued form at the integer offsets of the box from the image `L y`
of a site: the compression to `𝔤^c` of the formula of the transport to `x`
(`unitTransportOneFormula`). -/
def gaugeFixingOneFormula (x : blockPts L) :
    (Fin 4 × (Fin 4 → ℤ) → G.lieCSubmodule hG) →ₗ[ℂ] G.lieCSubmodule hG :=
  LinearMap.proj () ∘ₗ
    compressLieC hG (LinearMap.pi fun _ : Unit ↦ unitTransportOneFormula N L x)

/-- The value of the formula: the projection to `𝔤^c` of the formula of the transport. -/
theorem coe_gaugeFixingOneFormula_apply (x : blockPts L)
    (F : Fin 4 × (Fin 4 → ℤ) → G.lieCSubmodule hG) :
    (gaugeFixingOneFormula hG L x F : Mat) =
      piProj hG (unitTransportOneFormula N L x fun b ↦ F b) :=
  rfl

/-- **The formula reads the box `[-L/2, 3L/2]⁴` only** (`dependsOn_unitTransportOneFormula`). -/
theorem dependsOn_gaugeFixingOneFormula (x : blockPts L) :
    DependsOn (gaugeFixingOneFormula hG L x) {b | InR (L / 2) b.2} :=
  fun F F' h ↦ Subtype.ext <| by
    rw [coe_gaugeFixingOneFormula_apply, coe_gaugeFixingOneFormula_apply,
      dependsOn_unitTransportOneFormula x fun b hb ↦ congrArg Subtype.val (h b hb)]

end GaugeFixing

end CoreLean.WilsonLoop
