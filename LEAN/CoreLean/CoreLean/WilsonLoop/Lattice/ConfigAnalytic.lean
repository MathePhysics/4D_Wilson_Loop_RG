module

public import CoreLean.Differences
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Normed.Ring.Units

/-!
# Real analyticity along real families from holomorphy in the configuration

The Core (`Continuum Limit Drafts/BALABAN_CORE.tex`) states the analyticity of its objects as
holomorphy in complex configurations near the gauge fields (`lem:average-domain`(ii),
`lem:unit-average-bond`(i), `thm:unit-lattice`(iii)).  The statements about the gauge fields read
them along real analytic families of configurations, over real parameter spaces (the unit fields
`B` of `lem:zero-coupling-family`).  This file gives the passage for the objects which are
holomorphic in the full matrix coordinates of the configuration, along every family with values in
`GL(N, ℂ)`: the averages `M^j` and the maps `q_c` (`Core/UnitConfigAnalytic.lean`).

A configuration is a function on the positive bonds with values in `GL(N, ℂ)`; its values form
a matrix valued `1`-form (`Config.toForm`), and every `1`-form gives a configuration with its
values where they are invertible and `1` elsewhere (`Config.ofForm`), a total left inverse of
`Config.toForm`.  A function `F` of the configurations which is holomorphic along complex families
is in particular holomorphic, as a function of the `1`-forms, along `Config.ofForm` at the values
of a configuration (`Config.analyticAt_ofForm_apply`); restricting the scalars and composing with
the values of a real analytic family gives the real analyticity of `F` along the family
(`Config.analyticAt_comp_of_analyticAt_ofForm`).

## Main definitions

* `CoreLean.Config.toForm U`: the values of a configuration, as a `1`-form.
* `CoreLean.Config.ofForm X`: the configuration with the values of `X` where they are invertible
  and `1` elsewhere.

## Main statements

* `AnalyticAt.form1_apply`: the values of an analytic family of `1`-forms are analytic.
* `CoreLean.Config.ofForm_toForm`, `CoreLean.Config.toForm_ofForm`: `ofForm` is a left inverse
  of `toForm`, and a right inverse on the `1`-forms with invertible values;
  `CoreLean.Config.toForm_injective`.
* `CoreLean.Config.analyticAt_ofForm_apply`: the values of `ofForm X` are holomorphic in `X` at a
  `1`-form with invertible values.
* `CoreLean.Config.analyticAt_comp_of_analyticAt_ofForm`: a function of the configurations which
  is holomorphic along `ofForm` at the values of `U(p₀)` is real analytic along every family `U`
  whose values are real analytic at `p₀`.
* `CoreLean.Config.analyticAt_comp_of_forall_analyticAt`: the same, from holomorphy along every
  complex analytic family of configurations through `U(p₀)`.

## Implementation notes

* **Matrix coordinates.**  The hypothesis is holomorphy along all families with values in
  `GL(N, ℂ)`, in the full matrix coordinates of the bonds.  When `𝔤^c ≠ 𝔤𝔩_N`, this is stronger
  than the holomorphy which the Core states for some of its objects, in the forms `A ∈ 𝔤^c` of the
  configurations `e^{iA}U` (`thm:unit-lattice`(iii) for the form `Δ^{(n)}`, and upstream's
  `CoreLean.RetainedUnit.unit_lattice_iii` on its `PairDomain`, with values in `𝔤^c`).  Such
  objects need a second passage, in exponential coordinates (`A ↦ e^{iA}U` with `A` in `𝔤^c`,
  restricted to `𝔤` along real families), which is owed.  Its charts exist: upstream's
  `CoreLean.SFBox.cfgX` (`X ↦ e^{iX}`, analytic by `CoreLean.SFBounds.cfgX_analyticAt`) and
  `CoreLean.AverageHolo.moveC` (`e^{iB}U`, analytic by
  `CoreLean.AverageHolo.analyticAt_moveC_apply`).
* The matrices carry the operator norm (`Matrix.Norms.L2Operator`), as in the analyticity
  statements of the averages (`Config.analyticAt_blockAverage_apply`); analyticity does not
  depend on the choice of the norm, the space being of finite dimension.

## References

* Core, `lem:average-domain`(ii), `lem:unit-average-bond`(i); [WL] `lem:zero-coupling-family`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

/-- **The values of an analytic family of `1`-forms are analytic**: the evaluation at a bond is a
continuous linear map (`analyticAt_pi_iff`). -/
theorem _root_.AnalyticAt.form1_apply {𝕜 : Type*} [NontriviallyNormedField 𝕜] {N n : ℕ} [NeZero n]
    [NormedSpace 𝕜 (Matrix (Fin N) (Fin N) ℂ)] {E : Type*} [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] {B : E → Form1 N n} {p₀ : E} (hB : AnalyticAt 𝕜 B p₀) (σ : Fin 4)
    (w : Site n) : AnalyticAt 𝕜 (fun p ↦ B p σ w) p₀ :=
  analyticAt_pi_iff.1 (analyticAt_pi_iff.1 hB σ) w

namespace Config

variable {N n : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- **The values of a configuration, as a `1`-form** with values in the matrices. -/
def toForm (U : Config N n) : Form1 N n :=
  fun σ w ↦ (U σ w : Mat)

@[simp]
theorem toForm_apply (U : Config N n) (σ : Fin 4) (w : Site n) : toForm U σ w = (U σ w : Mat) :=
  rfl

/-- **The configuration of a `1`-form**: its values where they are invertible, and `1` elsewhere
(`Units.unitOrOne`).  It is a left inverse of `Config.toForm` (`ofForm_toForm`). -/
def ofForm (X : Form1 N n) : Config N n :=
  fun σ w ↦ Units.unitOrOne (X σ w)

@[simp]
theorem ofForm_apply (X : Form1 N n) (σ : Fin 4) (w : Site n) :
    ofForm X σ w = Units.unitOrOne (X σ w) :=
  rfl

/-- `Config.ofForm` is a left inverse of `Config.toForm`. -/
@[simp]
theorem ofForm_toForm (U : Config N n) : ofForm (toForm U) = U := by
  ext1 σ
  ext1 w
  simp

@[simp]
theorem toForm_one : toForm (1 : Config N n) = 1 :=
  rfl

/-- `Config.toForm` is injective: `Config.ofForm` is a left inverse of it. -/
theorem toForm_injective : Function.Injective (toForm : Config N n → Form1 N n) :=
  Function.LeftInverse.injective ofForm_toForm

/-- On the `1`-forms with invertible values, `Config.toForm` is a left inverse of
`Config.ofForm`. -/
theorem toForm_ofForm {X : Form1 N n} (hX : ∀ σ w, IsUnit (X σ w)) : toForm (ofForm X) = X :=
  funext fun σ ↦ funext fun w ↦ Units.val_unitOrOne_of_isUnit (hX σ w)

variable [NeZero n]

/-- **The values of `ofForm X` are holomorphic in `X`** at a `1`-form `X₀` with invertible values:
near `X₀` they are the values of `X` (`analyticAt_val_unitOrOne`). -/
theorem analyticAt_ofForm_apply {X₀ : Form1 N n} (hX₀ : ∀ σ w, IsUnit (X₀ σ w)) (σ : Fin 4)
    (w : Site n) : AnalyticAt ℂ (fun X ↦ ((ofForm X σ w : GLN) : Mat)) X₀ := by
  have hev : AnalyticAt ℂ (fun X : Form1 N n ↦ X σ w) X₀ :=
    ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Site n ↦ Mat) w).comp
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 4 ↦ Site n → Mat) σ)).analyticAt X₀
  exact (analyticAt_val_unitOrOne (hX₀ σ w)).comp_of_eq hev rfl

/-- The values of `ofForm X` are holomorphic in `X` at the values of a configuration. -/
theorem analyticAt_ofForm_apply_toForm (U : Config N n) (σ : Fin 4) (w : Site n) :
    AnalyticAt ℂ (fun X ↦ ((ofForm X σ w : GLN) : Mat)) (toForm U) :=
  analyticAt_ofForm_apply (fun σ w ↦ (U σ w).isUnit) σ w

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {U : E → Config N n} {p₀ : E}

/-- The values of a family of configurations, as a family of `1`-forms, are real analytic where
each value is. -/
theorem analyticAt_toForm_comp (hU : ∀ σ w, AnalyticAt ℝ (fun p ↦ (U p σ w : Mat)) p₀) :
    AnalyticAt ℝ (fun p ↦ toForm (U p)) p₀ :=
  analyticAt_pi_iff.2 fun σ ↦ analyticAt_pi_iff.2 fun w ↦ hU σ w

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y]

/-- **Real analyticity along real families from holomorphy in the configuration**: if a function
`F` of the configurations, read on the `1`-forms through `Config.ofForm`, is holomorphic at the
values of `U(p₀)`, then `p ↦ F(U(p))` is real analytic at `p₀` along every family `U` of
configurations whose values are real analytic at `p₀`: `F ∘ U = (F ∘ ofForm) ∘ toForm ∘ U`
(`ofForm_toForm`), a holomorphic function, hence a real analytic one
(`AnalyticAt.restrictScalars`), of a real analytic family of `1`-forms. -/
theorem analyticAt_comp_of_analyticAt_ofForm {F : Config N n → Y}
    (hF : AnalyticAt ℂ (fun X ↦ F (ofForm X)) (toForm (U p₀)))
    (hU : ∀ σ w, AnalyticAt ℝ (fun p ↦ (U p σ w : Mat)) p₀) :
    AnalyticAt ℝ (fun p ↦ F (U p)) p₀ := by
  have h := (hF.restrictScalars (𝕜 := ℝ)).comp_of_eq (analyticAt_toForm_comp hU) rfl
  simpa only [Function.comp_def, ofForm_toForm] using h

/-- **Real analyticity along real families from holomorphy along complex families**: if `F` is
holomorphic along every family of configurations over the `1`-forms whose values (in `GL(N, ℂ)`,
in the full matrix coordinates) are holomorphic at a point, through `U(p₀)` there, then
`p ↦ F(U(p))` is real analytic at `p₀` along every family `U` whose values are real analytic at
`p₀`.  The family used is `Config.ofForm` at the values of `U(p₀)`
(`analyticAt_comp_of_analyticAt_ofForm`).  The hypothesis holds for the averages `M^j` and the
maps `q_c`; it is stronger than holomorphy in the forms `A ∈ 𝔤^c` of `e^{iA}U` when
`𝔤^c ≠ 𝔤𝔩_N` (see the implementation notes of the file). -/
theorem analyticAt_comp_of_forall_analyticAt {F : Config N n → Y}
    (hF : ∀ (V : Form1 N n → Config N n) (X₀ : Form1 N n),
      (∀ σ w, AnalyticAt ℂ (fun X ↦ ((V X σ w : GLN) : Mat)) X₀) → V X₀ = U p₀ →
        AnalyticAt ℂ (fun X ↦ F (V X)) X₀)
    (hU : ∀ σ w, AnalyticAt ℝ (fun p ↦ (U p σ w : Mat)) p₀) :
    AnalyticAt ℝ (fun p ↦ F (U p)) p₀ :=
  analyticAt_comp_of_analyticAt_ofForm
    (hF ofForm _ (analyticAt_ofForm_apply_toForm (U p₀)) (ofForm_toForm _)) hU

end Config

end CoreLean
