module

public import CoreLean.RelativeAverageReduce
public import CoreLean.WilsonLoop.Core.LandauOperatorFamilies
public import CoreLean.WilsonLoop.Core.StepBondStencil

/-!
# The step of the averages of the gauge parameters as a stencil in the field

The step `P̃(V)` of the averages of the `0`-forms, `L²` times the transported block average
`Q'(V)`, at the configuration `V = e^{iz}` of a field `z` on the bonds, is a decimated stencil: its
value at a site `y` of the coarser lattice is a sum over the sites of the box of radius `h` at
`L y`, with coefficients which depend on `z` through its values on the bonds of the box only, by
functions which are the same for all the tori and all the levels.  It is the analogue for the
`0`-forms of `Core/StepBondStencil.lean`.

## Main definitions

* `levelGaugeStepAt hG h m k j V`: the step at a configuration `V` of the level `j`.
* `gaugeStepCoeff hG h x β`: the coefficient of the step.

## Main statements

* `RelativeAverage.blockAvg_eq_reference`: the block average is that of the reference torus at the
  box data.
* `analyticAt_gaugeStepCoeff`: the coefficients are real analytic at `0`.
* `isDecimatedBondLocalStencil_bareMapFamily_levelGaugeStepAt`: the step is a decimated bond-local
  stencil.

## References

* Supplement `S-sec:symbols` ("Symbols"), `S-eq:vertex-symbols`.
* Core `eq:block-average`, `def:operators`(i).
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

namespace RelativeAverage

open LatticePaths BlockPaths AxialReference

variable {N n : ℕ} [NeZero n]

/-- **The block average is that of the reference torus at the box data** (Core
`eq:block-average`), for every configuration (`blockAvg_reference` is the case `e^{iX}`). -/
theorem blockAvg_eq_reference (h : ℕ) (V : Config N n)
    (lam : Site n → Matrix (Fin N) (Fin N) ℂ) (y : Site n) :
    blockAvg V lam y h = blockAvg (refConfig h V y) (ref0 h lam y) 0 h := by
  have ht (x) := (trans_agree (agree_ref h V 0 y) (endOK_zero h) x).1
  simp only [ofs_zero] at ht
  have hl (x : Pts h) : ref0 h lam y (ofs 0 (offP h x)) = lam (ofs y (offP h x)) := by
    simp only [ref0]
    rw [rep_ofs 0 h fun σ ↦ by have := offP_inM h x σ; push_cast; constructor <;> omega]
  simp only [blockAvg, ht, hl]

/-- The block average as a linear map of the `0`-form. -/
def blockAvgL (V : Config N n) (y : Site n) (h : ℕ) :
    (Site n → Matrix (Fin N) (Fin N) ℂ) →ₗ[ℂ] Matrix (Fin N) (Fin N) ℂ where
  toFun lam := blockAvg V lam y h
  map_add' l l' := by
    simp only [blockAvg, Pi.add_apply, Ad_add, Finset.sum_add_distrib, smul_add]
  map_smul' c l := by
    simp only [blockAvg, Pi.smul_apply, Ad_smul, ← Finset.smul_sum, RingHom.id_apply]
    rw [smul_comm]

end RelativeAverage

namespace WilsonLoop

open GaugeGroup MultiscaleAverages RelativeAverage AxialReference SequenceOperators

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

variable {G : GaugeGroup N} (hG : G.LieInput)

/-- **The step `P̃(V)` of the averages of the gauge parameters at a configuration `V` of the level
`j`** (Core `eq:block-average`, `def:operators`(i)): `L² Q'(V)` compressed to `𝔤`; the step of the
levels is, by definition, its value at the averaged configuration.  It is
`levelStepAt` for the `0`-forms. -/
def levelGaugeStepAt (h m k j : ℕ) (V : Config N (nn h m k j)) :
    LieSpace.L2 hG (Site (nn h m k j)) →ₗ[ℝ] LieSpace.L2 hG (Site (nn h m k (j + 1))) :=
  LieSpace.compressL2 hG ((((2 * h + 1 : ℕ) : ℂ) ^ 2 • QpStep h m k j V).restrictScalars ℝ)

/-- **The coefficients of the step of the gauge parameters** (Core `eq:block-average`): from the
point `x` of the box, at the field `β` on the bonds of the box, `X ↦ proj(L² Q'(e^{iβ})[X δ_x])` at
the base point of the reference torus of size `4h + 2`. -/
def gaugeStepCoeff (h : ℕ) (x : Site (4 * h + 2)) (_ _ : Unit)
    (β : Fin 4 × Site (4 * h + 2) → LieSpace hG) : LieSpace hG →L[ℝ] LieSpace hG :=
  LinearMap.toContinuousLinearMap (LieSpace.proj hG ∘ₗ
    ((((2 * h + 1 : ℕ) : ℂ) ^ 2 • blockAvgL (expField hG 1 β).toConfig 0 h).restrictScalars ℝ) ∘ₗ
      LinearMap.single ℝ _ x ∘ₗ LieSpace.val (hG := hG))

/-- **The coefficients are real analytic at `0`** (Core `eq:block-average`): the transports are
holomorphic along complex families through `1`. -/
theorem analyticAt_gaugeStepCoeff [NeZero N] (h : ℕ) (x : Site (4 * h + 2)) (u u' : Unit) :
    AnalyticAt ℝ (gaugeStepCoeff hG h x u u') 0 :=
  analyticAt_toContinuousLinearMap_iff.2 fun X ↦
    ((LieSpace.proj hG).toContinuousLinearMap.analyticAt _).comp
      (Config.analyticAt_comp_of_forall_analyticAt
        (F := fun W ↦ ((2 * h + 1 : ℕ) : ℂ) ^ 2 • blockAvg W (Pi.single x (LieSpace.val X)) 0 h)
        (fun _ _ hW hW₀ ↦ (analyticAt_blockAvg_of_eq_one hW
          (hW₀.trans (by rw [expField_zero]; rfl)) _ _).fun_const_smul)
        fun σ w ↦ analyticAt_expField_apply hG 1 σ w 0)

/-- **The step of the gauge parameters is a decimated bond-local stencil** (Supplement
`S-sec:symbols`, "Symbols"; Core `eq:block-average`): for `j < k`, at the configuration `e^{iz}`,
`P̃(e^{iz})` at the site `y` of `T^{(j+1)}` is
`Σ_x C_x((z(ν', Ly + rep(x')))_{(ν', x')}) f(Ly + rep(x))`, the sum over the box, with the
coefficients `gaugeStepCoeff`. -/
theorem isDecimatedBondLocalStencil_bareMapFamily_levelGaugeStepAt (h m k j : ℕ) :
    IsDecimatedBondLocalStencil (AddAction.FundamentalChart.self (Site (nn h m k j)))
      (AddAction.FundamentalChart.self (Site (nn h m k (j + 1))))
      (up h m k j) (up h m k j) (stepBoxOffset h) Prod.fst (fun b ↦ stepBoxOffset h b.2)
      (gaugeStepCoeff hG h) (bareMapFamily hG (levelGaugeStepAt hG h m k j)) := by
  rintro b f y ⟨⟩
  simp only [AddAction.FundamentalChart.self_equiv_apply, Fintype.sum_unique]
  set z : Site (nn h m k j) := up h m k j y
  have hB : ref0 h (LieSpace.valL2 hG _ f) z = ∑ r, Pi.single r
      (LieSpace.val (f.ofLp (z + fun i ↦ (stepBoxOffset h r i : ZMod (nn h m k j))))) := by
    funext x
    simp only [Finset.sum_apply, Pi.single_apply, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rfl
  change LieSpace.proj hG (((2 * h + 1 : ℕ) : ℂ) ^ 2 •
    blockAvg (expField hG 1 b).toConfig (LieSpace.valL2 hG _ f) z h) = _
  rw [blockAvg_eq_reference, hB]
  change LieSpace.proj hG (((2 * h + 1 : ℕ) : ℂ) ^ 2 • blockAvgL _ 0 h _) = _
  simp only [map_sum, Finset.smul_sum]
  rfl

end WilsonLoop

end CoreLean
