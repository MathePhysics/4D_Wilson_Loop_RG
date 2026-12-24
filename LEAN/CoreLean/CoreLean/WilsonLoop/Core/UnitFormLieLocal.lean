module

public import CoreLean.WilsonLoop.Core.CoordSettingStepAt
public import CoreLean.WilsonLoop.GaugeGroup.LieSubspace

@[expose] public section

/-!
# The operators of the unit lattice preserve `𝔤`: locality and the second order

The operators of upstream's form of the unit lattice (`RetainedUnit.unitForm`, Core,
`Continuum Limit Drafts/BALABAN_CORE.tex`, `def:unit-form`, `eq:unit-form`) map the functions
with values in `𝔤` to such functions at a field which is `G`-valued with small plaquettes near
the bonds they read.  Upstream proves the pieces at fields which are `G`-valued on the whole
torus (`RetainedUnit.Btil_mem_lie`) or at real settings of small radius
(`RetainedUnit.hmap_mem_lie`).  This file proves two of the facts from which the statements at
the field `V^{(n)}` of a step follow (`Core/UnitFormLie.lean`): the second order of `C̃` along
real rays, and the locality of `B̃(y, x)`.  It imports upstream's library,
`Core/CoordSettingStepAt.lean` and `GaugeGroup/LieSubspace.lean` only.

## Main statements

* `CoreLean.RetainedUnit.secondPart_mem_of_eventually_ofReal_smul`: `½ D²f(0)(v, v)` lies in a
  closed real subspace `S` where `f(tv)` does for all small real `t`
  (`fderiv_fderiv_apply_mem_of_eventually_ofReal_smul_mem`).
* `CoreLean.RetainedUnit.Ct2_mem_lie_of_ray`: `C̃^{(2)}(B)(c) ∈ 𝔤` where `C̃(tB)(c) ∈ 𝔤` for small
  real `t`.
* `CoreLean.RetainedUnit.Btil_congr`: `B̃(y, x)` reads the field only on the bonds of the block
  `B(y)` (`prop:relative-average`(i), the locality of the transports).

## References

* Core, `def:unit-average`, `def:unit-form`, `eq:unit-form`, `prop:relative-average`(i),
  `def:group`(i), `lem:lie-algebra`.
-/

open Filter Topology
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

namespace RetainedUnit

/-- **`½ D²f(0)(v, v)` along a real ray stays in a closed real subspace** (`secondPart`, the part
of the second order of `def:unit-average`;
`fderiv_fderiv_apply_mem_of_eventually_ofReal_smul_mem`). -/
theorem secondPart_mem_of_eventually_ofReal_smul {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F] {S : Submodule ℝ F}
    (hS : IsClosed (S : Set F)) (f : E → F) (v : E)
    (h : ∀ᶠ t : ℝ in 𝓝 0, f ((t : ℂ) • v) ∈ S) : secondPart f v ∈ S := by
  have e : (2 : ℂ)⁻¹ = (((2 : ℝ)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
  rw [secondPart, e, Complex.coe_smul]
  exact S.smul_mem _ (fderiv_fderiv_apply_mem_of_eventually_ofReal_smul_mem hS v
    (h.mono fun _ ht ↦ by rwa [zero_add]))

/-- The norm `‖tB‖_c` is small for all small real `t`. -/
theorem eventually_normC_ofReal_smul_lt {n : ℕ} [NeZero n] (y : Site n) (h : ℕ) (μ : Fin 4)
    (B : Form1 N n) {r : ℝ} (hr : 0 < r) : ∀ᶠ t : ℝ in 𝓝 0, normC y h μ ((t : ℂ) • B) < r := by
  have hT : Tendsto (fun t : ℝ ↦ ‖(t : ℂ)‖ * normC y h μ B) (𝓝 0) (𝓝 0) := by
    simpa using ((continuous_norm.comp Complex.continuous_ofReal).mul continuous_const).tendsto
      (0 : ℝ) (f := fun t : ℝ ↦ ‖(t : ℂ)‖ * normC y h μ B)
  filter_upwards [hT (Iio_mem_nhds hr)] with t ht
  rwa [normC_smul]

/-- **`C̃^{(2)}(B)(c) ∈ 𝔤`** (Core, `def:unit-average`(ii), the second order of `C̃`) at a field
for which `C̃(tB)(c) ∈ 𝔤` for all small real `t`, `𝔤` being closed (`LieInput.isClosed_lie`), for
any group with a Lie input: `C̃^{(2)}(B)(c)` is
`½ D²C̃(0)(B, B)` (`secondPart_mem_of_eventually_ofReal_smul`).  Upstream's `Ct_mem_lie` gives
the hypothesis at a `G`-valued field near the identity and `B` with values in `𝔤`. -/
theorem Ct2_mem_lie_of_ray {G : GaugeGroup N} (hG : G.LieInput) {n : ℕ} [NeZero n]
    {V : Config N n} {y : Site n} {μ : Fin 4} {h : ℕ} {B : Form1 N n}
    (hB : ∀ᶠ t : ℝ in 𝓝 0, Ct V ((t : ℂ) • B) y μ h ∈ G.lie) : Ct2 V B y μ h ∈ G.lie :=
  secondPart_mem_of_eventually_ofReal_smul (S := lieSub hG) hG.isClosed_lie _ B hB

/-! ### The locality of `B̃(y, x)` -/

open AxialReference in
/-- **`B̃(y, x)` reads the field only on the block `B(y)`** (Core, `prop:relative-average`(i), the
locality of the transports; `def:unit-form`(i)): two configurations which agree on the positive
bonds with both ends in `B(y)` have the same `B̃(y, x)`, on a torus of side `n ≥ 4h + 2`. -/
theorem Btil_congr {n : ℕ} [NeZero n] {h : ℕ} (hn : 4 * h + 2 ≤ n) {y : Site n}
    {V V' : Config N n} (hVV : ∀ μ z, Bm y h z → Bm y h (z + unit n μ) → V μ z = V' μ z)
    (x : BlockPaths.Pts h) : Btil V y h x = Btil V' y h x := by
  have hmove : ∀ B, RelativeAverage.trans (AverageHolo.moveC V B) y h x =
      RelativeAverage.trans (AverageHolo.moveC V' B) y h x := fun B ↦
    RelativeAverage.trans_local hn (fun μ z hz hz' ↦ by
      simp only [AverageHolo.moveC, hVV μ z hz hz']) x
  simp only [Btil, hmove, RelativeAverage.trans_local hn hVV x]

end RetainedUnit

end CoreLean
