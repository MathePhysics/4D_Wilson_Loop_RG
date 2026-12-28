module

public import CoreLean.HolderNorm
public import CoreLean.SequenceOperators
public import CoreLean.WilsonLoop.Core.DivergenceForm

/-!
# Covariant differences as complex linear maps

## Main definitions

* `DfwLinearMap` and `gradULinearMap` give the forward difference and the gradient of a one-form.
* `D1LinearMap` and `Ds2LinearMap` give the curl of a one-form and the divergence of a two-form.

## Main statement

* `proj_comp_D0L` identifies the components of upstream's `SequenceOperators.D0L` with
  `DfwLinearMap`. Upstream bundles `D0L` and `Ds1L` under `[NeZero n]`. See also
  `SFBounds.DfwL` in `SFProjection` and `WalkLocal.DfwM` in `WalkUnitsS`.

## Implementation notes

All four maps evaluate to the original operators by definition. We use the linearity of
`D0` and `Ds2` from `DivergenceForm` at arbitrary complex spacing and lattice size. In particular,
the subtraction rules in the proof of `lem:two-moves` need no assumption on the period.

## References

Core, `def:differences`(i)–(ii), `eq:forward-difference`, `def:current`, `lem:two-moves`.
-/

@[expose] public section

noncomputable section

namespace CoreLean.WilsonLoop

open Transports

variable {N n : ℕ} (a : ℂ) (U : Config N n)

/-- One component of the covariant difference on zero-forms (Core, `eq:forward-difference`). -/
def DfwLinearMap (μ : Fin 4) : Module.End ℂ (Form0 N n) where
  toFun := Dfw a U μ
  map_add' f g := congrFun (D0_add a U f g) μ
  map_smul' c f := congrFun (D0_smul a c U f) μ

@[simp] theorem DfwLinearMap_apply (μ : Fin 4) (f : Form0 N n) :
    DfwLinearMap a U μ f = Dfw a U μ f := rfl

/-- The component of upstream's covariant derivative on zero-forms is the forward difference
(Core, `def:differences`(i), `eq:forward-difference`). -/
theorem proj_comp_D0L [NeZero n] (μ : Fin 4) :
    LinearMap.proj μ ∘ₗ SequenceOperators.D0L a U = DfwLinearMap a U μ := rfl

/-- The covariant gradient of a one-form (Core, `def:current`), indexed by direction and
component. -/
def gradULinearMap : Form1 N n →ₗ[ℂ] (Fin 4 × Fin 4 → Form0 N n) :=
  LinearMap.pi fun i ↦ DfwLinearMap a U i.1 ∘ₗ LinearMap.proj i.2

@[simp] theorem gradULinearMap_apply (A : Form1 N n) :
    gradULinearMap a U A = gradU a U A := rfl

/-- The curl is the antisymmetrisation of the gradient (Core, `def:differences`(ii)). -/
def D1LinearMap : Form1 N n →ₗ[ℂ] Form2 N n :=
  LinearMap.pi fun μ ↦ LinearMap.pi fun ν ↦
    LinearMap.proj (μ, ν) ∘ₗ gradULinearMap a U - LinearMap.proj (ν, μ) ∘ₗ gradULinearMap a U

@[simp] theorem D1LinearMap_apply (A : Form1 N n) : D1LinearMap a U A = D1 a U A := rfl

/-- The divergence of a two-form (Core, `def:differences`(ii)). -/
def Ds2LinearMap : Form2 N n →ₗ[ℂ] Form1 N n where
  toFun := Ds2 a U
  map_add' := Ds2_add a U
  map_smul' c := Ds2_smul a c U

@[simp] theorem Ds2LinearMap_apply (K : Form2 N n) : Ds2LinearMap a U K = Ds2 a U K := rfl

end CoreLean.WilsonLoop
