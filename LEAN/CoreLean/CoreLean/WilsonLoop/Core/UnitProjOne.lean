module

public import CoreLean.WilsonLoop.Core.UnitAverageTransfer
public import CoreLean.WilsonLoop.Core.UnitAverageTrivial
public import CoreLean.WilsonLoop.ForMathlib.LinearAlgebra.RingInverseSmulConj

/-!
# The projection `C` of the unit average at the trivial field

Core `def:unit-average`(ii), (iii), at the trivial configuration `V = 1`: there `q_c = L⁻⁴`
(`unitQc_one`), so `h μ` has the value `L³ μ(c)` at the central bond `b_0(c)`
(`unitH_one_apply_unitCentralBond`), and `C = 1 - h L Q̃` is

`(C B)(b_0(c)) = B(b_0(c)) - L³ (L Q̃ B)(c)`,  `(C B)(b) = B(b)` at the other bonds `b`

(`unitProj_one_apply_unitCentralBond`, `unitProj_apply_of_forall_ne`).  Moreover `L Q̃(1)` is one
linear formula of the values of the form in the box of the bond, the same at every bond in a given
direction and on every torus of at least two blocks per side
(`smul_unitQ_one_apply_eq_formula`): so `C(1)` is a local operator commuting with the
translations of the block lattice, whose Bloch fibres are its symbol (Supplement `S-sec:symbols`,
"Symbols").

## Main definitions

* `unitQOneFormula r L μ`: the value of `L Q̃(1)` at a bond in the direction `μ`, as a linear
  formula of the values of the form at the integer offsets from the first end of the bond.

## Main statements

* `smul_unitQc_one`, `ringInverse_smul_unitQc_one`: `L q_c = L⁻³` and `(L q_c)⁻¹ = L³`.
* `unitProj_apply_unitCentralBond`: `C` at a central bond, at every configuration.
* `unitH_one_apply_unitCentralBond`, `unitProj_one_apply_unitCentralBond`: the maps `h` and `C`.
* `smul_unitQ_one_apply_eq_formula`, `dependsOn_unitQOneFormula`: `L Q̃(1)` is `unitQOneFormula`,
  which reads the box `[-L/2, 3L/2]⁴` only.

## References

* Core (`BALABAN_CORE.tex`) `def:unit-average`(ii), (iii), `lem:unit-average-bond` and the remark
  before it, `prop:relative-average`(viii); Supplement (`BALABAN_SUPPLEMENT.tex`) `S-sec:symbols`
  ("Symbols").
-/

@[expose] public section

noncomputable section

namespace CoreLean.WilsonLoop

open RelativeAverage LatticePaths AxialReference

variable {N m : ℕ} {r : ℝ} {L : ℕ}

/-- The complex matrices, the values of the forms. -/
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

section Projection

variable [NeZero (L * m)]

/-- **`L q_c = L⁻³` at the trivial field** (Core, the remark before `lem:unit-average-bond`;
`unitQc_one`). -/
theorem smul_unitQc_one (hr : 0 < r) (hL : Odd L) (hm : 2 ≤ m) (c : Fin 4 × Site m) :
    (L : ℂ) • unitQc r L (1 : Config N (L * m)) c = ((L : ℂ) ^ 3)⁻¹ • 1 := by
  have hL0 : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hL.pos.ne'
  rw [unitQc_one hr hL hm, smul_smul]
  congr 1
  field_simp

/-- **`(L q_c)⁻¹ = L³` at the trivial field** (`smul_unitQc_one`). -/
theorem ringInverse_smul_unitQc_one (hr : 0 < r) (hL : Odd L) (hm : 2 ≤ m) (c : Fin 4 × Site m) :
    Ring.inverse ((L : ℂ) • unitQc r L (1 : Config N (L * m)) c) = (L : ℂ) ^ 3 • 1 := by
  have hL0 : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hL.pos.ne'
  rw [smul_unitQc_one hr hL hm, Ring.inverse_smul (inv_ne_zero (pow_ne_zero 3 hL0)), inv_inv,
    Ring.inverse_one]

/-- **`(h μ)(b_0(c)) = L³ μ(c)` at the trivial field** (Core `def:unit-average`(ii)), at the
central bond of a bond `c` of the set `cs` (`ringInverse_smul_unitQc_one`). -/
theorem unitH_one_apply_unitCentralBond [NeZero m] (hr : 0 < r) (hL : Odd L) (hm : 2 ≤ m)
    {cs : Finset (Fin 4 × Site m)} {c : Fin 4 × Site m} (hc : c ∈ cs) (μ : Form1 N m) :
    unitH r L 1 cs μ (unitCentralBond L c).1 (unitCentralBond L c).2 =
      (L : ℂ) ^ 3 • μ c.1 c.2 := by
  rw [unitH_apply_unitCentralBond hL hc, ringInverse_smul_unitQc_one hr hL hm]
  rfl

/-- **`(C B)(b_0(c)) = B(b_0(c)) - (L q_c)⁻¹ (L Q̃ B)(c)`** (Core `def:unit-average`(iii)), at the
central bond of a bond `c` of the set `cs` and at every configuration. -/
theorem unitProj_apply_unitCentralBond [NeZero m] {V : Config N (L * m)} (hL : Odd L)
    {cs : Finset (Fin 4 × Site m)} {c : Fin 4 × Site m} (hc : c ∈ cs) (B : Form1 N (L * m)) :
    unitProj r L V cs B (unitCentralBond L c).1 (unitCentralBond L c).2 =
      B (unitCentralBond L c).1 (unitCentralBond L c).2 -
        Ring.inverse ((L : ℂ) • unitQc r L V c) ((L : ℂ) • unitQ r L V B c.1 c.2) := by
  rw [unitProj_apply, Pi.sub_apply, Pi.sub_apply, unitH_apply_unitCentralBond hL hc]
  rfl

/-- **`(C B)(b_0(c)) = B(b_0(c)) - L³ (L Q̃ B)(c)` at the trivial field** (Core
`def:unit-average`(iii); `unitProj_apply_unitCentralBond`, `ringInverse_smul_unitQc_one`). -/
theorem unitProj_one_apply_unitCentralBond [NeZero m] (hr : 0 < r) (hL : Odd L) (hm : 2 ≤ m)
    {cs : Finset (Fin 4 × Site m)} {c : Fin 4 × Site m} (hc : c ∈ cs) (B : Form1 N (L * m)) :
    unitProj r L 1 cs B (unitCentralBond L c).1 (unitCentralBond L c).2 =
      B (unitCentralBond L c).1 (unitCentralBond L c).2 -
        (L : ℂ) ^ 3 • (L : ℂ) • unitQ r L 1 B c.1 c.2 := by
  rw [unitProj_apply_unitCentralBond hL hc, ringInverse_smul_unitQc_one hr hL hm]
  rfl

end Projection

/-! ### `L Q̃(1)` is one formula of the values in the box -/

variable [NeZero L]

variable (N) (r L) in
/-- **The formula of `L Q̃(1)` at a bond in the direction `μ`** (Core `def:unit-average`(i),
`prop:relative-average`(viii)): a linear function of the values `F(ν, v)` of a form at the bonds
`(ν, x + v)`, `v ∈ ℤ⁴` the offsets from the first end `x` of the bond, the value of `L Q̃(1)` on the
reference torus of two blocks per side at the bond `(μ, 0)`, at the form with these values on the
box from the origin (`RelativeAverage.offsetForm`, `smul_unitQ_one_apply_eq_formula`).

The formula is defined through the reference torus, as the coefficients of `L q_c(V)` are
(`unitCentralCoeff`); written out it is the mean over the block of the sums of the form along the
straight paths and the difference of the site factors of the two blocks
(`smul_unitQ_one_apply`). -/
def unitQOneFormula (μ : Fin 4) : (Fin 4 × (Fin 4 → ℤ) → Mat) →ₗ[ℂ] Mat :=
  (L : ℂ) • ((Form1.eval (μ, (0 : Site 2)) ∘L unitQ r L 1).toLinearMap ∘ₗ
    offsetForm (L / 2) (0 : Site (L * 2)))

/-- **The formula of `L Q̃(1)` reads the box `[-L/2, 3L/2]⁴` only**
(`RelativeAverage.dependsOn_comp_offsetForm`). -/
theorem dependsOn_unitQOneFormula (μ : Fin 4) :
    DependsOn (unitQOneFormula N r L μ) {b | InR (L / 2) b.2} :=
  fun _ _ hF ↦ congrArg ((L : ℂ) • ·) (dependsOn_comp_offsetForm
    (Form1.eval (μ, (0 : Site 2)) ∘L unitQ r L 1).toLinearMap (L / 2) (0 : Site (L * 2)) hF)

/-- **`L Q̃(1)` is one formula of the values of the form in the box of the bond** (Core
`def:unit-average`(i), `prop:relative-average`(viii); `unitQ_apply_eq_of_forall_inR`): for an odd
`L` and a block lattice of at least two points per side, `(L Q̃ B)(μ, y)` is `unitQOneFormula` of
the values `B(ν, L y + v)` at the offsets `v` from the image `L y` of `y`. -/
theorem smul_unitQ_one_apply_eq_formula [NeZero (L * m)] (hL : Odd L) (hm : 2 ≤ m)
    (B : Form1 N (L * m)) (μ : Fin 4) (y : Site m) :
    (L : ℂ) • unitQ r L 1 B μ y =
      unitQOneFormula N r L μ fun b ↦ B b.1 (scaleSite L y + fun σ ↦ (b.2 σ : ZMod (L * m))) := by
  rw [unitQ_apply_eq_of_forall_inR (V' := (1 : Config N (L * 2))) (y' := 0) hL hm le_rfl μ
    (fun _ _ _ ↦ rfl) B, scaleSite_zero, boxTransport_eq_offsetForm]
  rfl

end CoreLean.WilsonLoop
