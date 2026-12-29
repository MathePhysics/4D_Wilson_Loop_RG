module

public import CoreLean.AverageLocality
public import CoreLean.WilsonLoop.Core.FieldAverageLinear
public import CoreLean.WilsonLoop.Core.PolarisationSymmetry

/-!
# The exponential chart at `1` and the translations

The translation `θ_t` of the torus acts on the fields with values in `𝔤` by
`LatticeSymm.fieldEquiv`, `(θ_t A)(μ, x) = A(μ, x - t)`, on the gauge fields by the pull-back
along its inverse (`LatticeSymm.pullback`), and on the configurations by
`StraightExtension.translate`, `(θ_t U)_μ(x) = U_μ(x - t)`.  The exponential chart at `1` and the
logarithm commute with these actions: `e^{i θ_t A} = θ_t e^{iA}`.

## Main statements

* `LatticeSymm.pullback_translation_apply`: `(θ_t V)_μ(x) = V_μ(x + t)` for the pull-back.
* `LatticeSymm.toConfig_pullback_translation_inv`: the pull-back along the inverse of a translation
  is the translate of the configuration.
* `expField_fieldEquiv_translation`: `e^{i θ_t A} = θ_t e^{iA}`.
* `logField_pullback_translation_inv`: `(1/i) log θ_t V = θ_t (1/i) log V`.
-/

@[expose] public section

noncomputable section

namespace CoreLean.WilsonLoop

open _root_.CoreLean.GaugeGroup

variable {N n : ℕ} {G : GaugeGroup N}

/-- **The pull-back by a translation reads the field at the translated site**:
`(θ_t V)_μ(x) = V_μ(x + t)`. -/
@[simp]
theorem LatticeSymm.pullback_translation_apply (t : Site n) (V : GField G n) (μ : Fin 4)
    (x : Site n) : (LatticeSymm.translation t).pullback V μ x = V μ (x + t) := by
  simp only [LatticeSymm.pullback, LatticeSymm.bond_translation, GField.val_pos]

/-- **The pull-back along the inverse of the translation by `t` is the translate by `t`** of the
configuration: `((θ_t)⁻¹ V)_μ(x) = V_μ(x - t)`. -/
theorem LatticeSymm.toConfig_pullback_translation_inv (t : Site n) (V : GField G n) :
    ((LatticeSymm.translation t)⁻¹.pullback V).toConfig =
      StraightExtension.translate V.toConfig t := by
  funext μ x
  rw [LatticeSymm.translation_inv, GField.toConfig_apply, LatticeSymm.pullback_translation_apply,
    StraightExtension.translate, GField.toConfig_apply, sub_eq_add_neg]

variable (hG : G.LieInput)

/-- **The exponential chart at `1` commutes with the translations**: `e^{i θ_t A} = θ_t e^{iA}`,
the translation acting on the fields with values in `𝔤` (`LatticeSymm.fieldEquiv`) and on the gauge
fields by the pull-back along its inverse. -/
theorem expField_fieldEquiv_translation (t : Site n) (A : Fin 4 × Site n → LieSpace hG) :
    expField hG 1 ((LatticeSymm.translation t).fieldEquiv (LieSpace hG) A) =
      (LatticeSymm.translation t)⁻¹.pullback (expField hG 1 A) := by
  funext μ x
  have hs : (translateBond t).symm (μ, x) = (μ, x - t) := by
    rw [sub_eq_neg_add]
    rfl
  rw [LatticeSymm.translation_inv, LatticeSymm.pullback_translation_apply, expField_apply,
    expField_apply, LatticeSymm.fieldEquiv_translation, permField_apply, hs, sub_eq_add_neg]
  simp

/-- **The logarithm at `1` commutes with the translations**: `(1/i) log θ_t V = θ_t (1/i) log V`,
as `expField_fieldEquiv_translation`. -/
theorem logField_pullback_translation_inv (t : Site n) (V : GField G n) :
    logField hG 1 ((LatticeSymm.translation t)⁻¹.pullback V) =
      (LatticeSymm.translation t).fieldEquiv (LieSpace hG) (logField hG 1 V) := by
  funext b
  have hs : (translateBond t).symm b = (b.1, b.2 - t) := by
    rw [sub_eq_neg_add]
    rfl
  rw [LatticeSymm.translation_inv, LatticeSymm.fieldEquiv_translation, permField_apply, hs,
    sub_eq_add_neg]
  simp

end CoreLean.WilsonLoop
