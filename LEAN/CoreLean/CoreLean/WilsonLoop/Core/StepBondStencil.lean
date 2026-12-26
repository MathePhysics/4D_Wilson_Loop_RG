module

public import CoreLean.WilsonLoop.Core.BareFibreIntegrand
public import CoreLean.WilsonLoop.Core.BondStencilVertices
public import CoreLean.WilsonLoop.Core.RelativeAverageReference
public import CoreLean.WilsonLoop.Core.StepStencil

/-!
# The bare step is a decimated bond-local stencil

Supplement `S-sec:symbols` ("Symbols"), `S-eq:vertex-symbols`, Core `prop:relative-average`(i),
(viii): at the configuration `e^{iz}` of a field `z` on the bonds of `T^{(j)}`, the step
`Q̃(e^{iz}) = L² Q(e^{iz})` reads, at the bond `(μ, y)` of `T^{(j+1)}`, the form on the bonds of
the box of the bond `(μ, Ly)` of `T^{(j)}`, with coefficients which are functions of `z` on the
bonds of the same box (`RelativeAverage.Qlin_eq_reference`): the box is the integer box
`[-h, 3h + 1]⁴` from `Ly` (`AxialReference.rep`), the same on every torus which holds it.  So the
bare step `z ↦ Q̃(e^{iz})` is a decimated bond-local stencil
(`IsDecimatedBondLocalStencil`): its shifts and its slots are the points of the box
(`stepBoxOffset`), and its coefficient from the component `ν` at the point `x` of the box to the
component `μ` is `L² Q` of the reference torus at the configuration `e^{iβ}` of the field `β` on
the box, applied to the form with the value `X` at the bond `(ν, x)` only, projected to `𝔤`
(`bareStepCoeff`), a real analytic function of `β` at `0`
(`analyticAt_bareStepCoeff`, `RelativeAverage.analyticAt_Qlin_apply_of_eq_one`).  Read on the
chain, its vertices at the Bloch waves of the top lattice therefore have the explicit symbols of
the stencil at the decimated offsets
(`hasStencilBlochVertexFibresAlong_of_isDecimatedBondLocalStencil`,
`MultiscaleAverages.up_intCast`;
`ZeroCouplingSetting.exists_hasBlochVertexSymbolsAlong_bareChainLevelStep`).

## Main definitions

* `stepBoxOffset h x`: the integer offset in `[-h, 3h + 1]⁴` of the point `x` of the reference
  torus of size `4h + 2`.
* `bareStepCoeff hG h x μ ν β`: the coefficient of the bare step.

## Main statements

* `analyticAt_bareStepCoeff`: the coefficients are real analytic at `0`.
* `isDecimatedBondLocalStencil_bareMapFamily_levelStepAt`: **the bare step is a decimated
  bond-local stencil**.

## References

* Supplement (`BALABAN_SUPPLEMENT.tex`) `S-sec:symbols` ("Symbols"), `S-eq:vertex-symbols`.
* Core `prop:relative-average`(i), (viii), `eq:linear-part`.
-/

@[expose] public section

open Filter
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open GaugeGroup MultiscaleAverages RelativeAverage AxialReference

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

attribute [local instance] AddAction.prodSnd

/-- **The offsets of the box of a bond**: the point `x` of the reference torus of size `4h + 2`
is the point of offset `rep(x) ∈ [-h, 3h + 1]⁴` from the base point (`AxialReference.rep`); these
are the shifts and the slots of the step. -/
abbrev stepBoxOffset (h : ℕ) (x : Site (4 * h + 2)) : Fin 4 → ℤ :=
  rep 0 h x

variable {G : GaugeGroup N} (hG : G.LieInput)

/-- **The coefficients of the bare step** (Core `prop:relative-average`(viii)): from the
component `ν` at the point `x` of the box to the component `μ`, at the field `β` on the bonds of
the box, `X ↦ proj(L² Q(e^{iβ})[X δ_{(ν, x)}])`: `L²` times the linear part of the relative
average of the reference torus of size `4h + 2` at its base point, at the configuration `e^{iβ}`,
applied to the form with the value `X` at the bond `(ν, x)` only, projected to `𝔤`. -/
def bareStepCoeff (h : ℕ) (x : Site (4 * h + 2)) (μ ν : Fin 4 × Unit)
    (β : Fin 4 × Site (4 * h + 2) → LieSpace hG) : LieSpace hG →L[ℝ] LieSpace hG :=
  LinearMap.toContinuousLinearMap (LieSpace.proj hG ∘ₗ
    ((((2 * h + 1 : ℕ) : ℂ) ^ 2 • Qlin (expField hG 1 β).toConfig 0 μ.1 h).toLinearMap
      |>.restrictScalars ℝ) ∘ₗ (LinearMap.single ℝ _ ν.1 ∘ₗ LinearMap.single ℝ _ x) ∘ₗ
        LieSpace.val (hG := hG))

theorem bareStepCoeff_apply (h : ℕ) (x : Site (4 * h + 2)) (μ ν : Fin 4 × Unit)
    (β : Fin 4 × Site (4 * h + 2) → LieSpace hG) (X : LieSpace hG) :
    bareStepCoeff hG h x μ ν β X = LieSpace.proj hG ((((2 * h + 1 : ℕ) : ℂ) ^ 2 •
      Qlin (expField hG 1 β).toConfig 0 μ.1 h) (Pi.single ν.1 (Pi.single x (LieSpace.val X)))) :=
  rfl

/-- **The coefficients of the bare step are real analytic at `0`** (Core
`prop:relative-average`(i)): the linear part of the relative average is holomorphic along complex
families through `1` (`RelativeAverage.analyticAt_Qlin_apply_of_eq_one`), and `β ↦ e^{iβ}` is a
real analytic family through `1` (`analyticAt_expField_apply`). -/
theorem analyticAt_bareStepCoeff [NeZero N] (h : ℕ) (x : Site (4 * h + 2)) (μ ν : Fin 4 × Unit) :
    AnalyticAt ℝ (bareStepCoeff hG h x μ ν) 0 :=
  analyticAt_toContinuousLinearMap_iff.2 fun X ↦
    ((LieSpace.proj hG).toContinuousLinearMap.analyticAt _).comp
      (Config.analyticAt_comp_of_forall_analyticAt
        (F := fun W ↦ ((2 * h + 1 : ℕ) : ℂ) ^ 2 •
          Qlin W 0 μ.1 h (Pi.single ν.1 (Pi.single x (LieSpace.val X))))
        (fun _ _ hW hW₀ ↦ (analyticAt_Qlin_apply_of_eq_one hW
          (hW₀.trans (by rw [expField_zero]; rfl)) _ _ _).fun_const_smul)
        fun σ w ↦ analyticAt_expField_apply hG 1 σ w 0)

/-- **The bare step is a decimated bond-local stencil** (Supplement `S-sec:symbols`, "Symbols";
Core `prop:relative-average`(viii)): for `j < k`, at the configuration `e^{iz}` of a field `z` on
the bonds of `T^{(j)}`, `Q̃(e^{iz})` at the bond `(μ, y)` of `T^{(j+1)}` is
`Σ_{x, ν} C_{x μ ν}((z(ν', Ly + rep(x')))_{(ν', x')}) f(ν, Ly + rep(x))`, the sum over the box, with
the coefficients `bareStepCoeff`: `Q(e^{iz})` at `Ly` is `Q` of the reference torus at the box
data (`RelativeAverage.Qlin_eq_reference`, `4h + 2 ≤ nn j`), and the box data of `f` are the sum
of their values at the bonds. -/
theorem isDecimatedBondLocalStencil_bareMapFamily_levelStepAt [NeZero N] {h m k j : ℕ}
    (hj : j < k) :
    IsDecimatedBondLocalStencil
      ((AddAction.FundamentalChart.self (Site (nn h m k j))).prodSnd (Fin 4))
      ((AddAction.FundamentalChart.self (Site (nn h m k (j + 1)))).prodSnd (Fin 4))
      (up h m k j) (up h m k j) (stepBoxOffset h) Prod.fst (fun b ↦ stepBoxOffset h b.2)
      (bareStepCoeff hG h)
      (bareMapFamily hG (levelStepAt hG h m k j)) := by
  rintro b f y ⟨μ, ⟨⟩⟩
  simp only [AddAction.FundamentalChart.prodSnd_equiv_apply,
    AddAction.FundamentalChart.self_equiv_apply, Fintype.sum_prod_type, Fintype.sum_unique,
    bareStepCoeff_apply]
  set z : Site (nn h m k j) := up h m k j y
  have hV : refConfig h (expField hG 1 b).toConfig z = (expField hG 1 fun c ↦
      b (c.1, z + fun i ↦ (stepBoxOffset h c.2 i : ZMod (nn h m k j)))).toConfig := rfl
  have hB : refFormL h z (LieSpace.valForm1L2 hG _ f) = ∑ r, ∑ ν, Pi.single ν (Pi.single r
      (LieSpace.val (f.ofLp (ν, z + fun i ↦ (stepBoxOffset h r i : ZMod (nn h m k j)))))) := by
    funext ν x
    simp only [Finset.sum_apply, Pi.single_apply, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rfl
  change LieSpace.proj hG ((((2 * h + 1 : ℕ) : ℂ) ^ 2 • Qlin (expField hG 1 b).toConfig z μ h)
    (LieSpace.valForm1L2 hG _ f)) = _
  rw [Qlin_eq_reference (four_mul_add_two_le_nn h m k j hj), hV, smul_apply,
    ContinuousLinearMap.comp_apply, hB]
  simp only [map_sum, Finset.smul_sum]
  rfl

end CoreLean.WilsonLoop
