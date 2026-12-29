module

public import CoreLean.WilsonLoop.Core.AverageLatticeSymmComplex
public import CoreLean.WilsonLoop.Core.FormPullback

/-!
# The pull-back of the complex `1`-forms is an equivalence

The pull-back `h^*_V` of the complex `1`-forms along a symmetry `h` of the lattice, at a
configuration `V` (Core `def:grid-maps`(iii); `LatticeSymm.formPullback`), is invertible, with
inverse the pull-back `(h⁻¹)^*_{hV}` along `h⁻¹` at the pulled-back configuration `hV`
(`LatticeSymm.formPullbackCLE`); on the positive bonds it is a weighted permutation, with the
weight `LatticeSymm.formWeight`, the identity or `-Ad_{V(h_* b)}⁻¹`, a continuous linear
equivalence of `M_N(ℂ)` (the complex analogue of `LatticeSymm.pullbackWeight`).  It is
upstream's transformed exponent `AverageHolo.actF` (`LatticeSymm.actF_bond`), so
`h(e^{iB} V) = e^{i h^*_V B} hV` (`LatticeSymm.act_moveC`).

These are the linear maps by which the derivatives of the maps of the fields are conjugated
under the symmetries of the lattice (`unitQ_pullback`).

## Main definitions

* `CoreLean.WilsonLoop.LatticeSymm.formWeight`: the weight of the pull-back at a positive bond.
* `CoreLean.WilsonLoop.LatticeSymm.formPullbackCLE`: `h^*_V` as a continuous linear equivalence.

## Main statements

* `CoreLean.WilsonLoop.LatticeSymm.formPullback_apply_eq_formWeight`: the weighted permutation.
* `CoreLean.WilsonLoop.LatticeSymm.val_pullbackWeight_eq_formWeight`,
  `LatticeSymm.pullbackWeight_proj_eq_formWeight`: the weight of the functions with values in `𝔤`
  is `formWeight`.
* `CoreLean.WilsonLoop.LatticeSymm.formPullback_inv_formPullback`,
  `LatticeSymm.formPullback_formPullback_inv`: the inverse.
* `CoreLean.WilsonLoop.LatticeSymm.actF_bond`, `LatticeSymm.act_moveC`: the bridge to upstream's
  `AverageHolo.actF`, `AverageHolo.act_moveC`.

## References

* Core `def:grid-maps`(iii), `lem:permuted-grid-maps`.
-/

@[expose] public section

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N n : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **Upstream's exponent of a bond of `e^{iB} U` relative to `U` is the value of `B` at the
oriented bond** (`AverageHolo.Yb`, `orientedForm`). -/
theorem _root_.CoreLean.AverageHolo.Yb_eq_orientedForm (U : Config N n) (B : Form1 N n) :
    AverageHolo.Yb U B = orientedForm U B := by
  funext b
  obtain ⟨x, μ, _ | _⟩ := b <;> rfl

namespace LatticeSymm

open GaugeGroup

variable (h : LatticeSymm n)

/-- **The weight of the pull-back of the complex `1`-forms at a positive bond `b`**: the identity
if `h` keeps the orientation of `b`, and `-Ad_{V(h_* b)}⁻¹` if it reverses it (Core
`def:grid-maps`(iii)); the complex analogue of `LatticeSymm.pullbackWeight`. -/
def formWeight (V : Config N n) (b : Fin 4 × Site n) : Mat ≃L[ℂ] Mat :=
  if h.sign b.1 then ContinuousLinearEquiv.refl ℂ Mat else
    (AdCLE (V (h.imageBond b).1 (h.imageBond b).2)⁻¹).trans (ContinuousLinearEquiv.neg ℂ)

theorem formWeight_apply (V : Config N n) (b : Fin 4 × Site n) (X : Mat) :
    h.formWeight V b X =
      if h.sign b.1 then X else -Ad (V (h.imageBond b).1 (h.imageBond b).2)⁻¹ X := by
  unfold formWeight
  split_ifs <;> rfl

/-- **The pull-back on the positive bonds is a weighted permutation**:
`(h^*_V B)(b) = w_b (B(h_* b))`, the weight `w_b` being `LatticeSymm.formWeight`. -/
theorem formPullback_apply_eq_formWeight (V : Config N n) (B : Form1 N n) (b : Fin 4 × Site n) :
    h.formPullback V B b.1 b.2 = h.formWeight V b (B (h.imageBond b).1 (h.imageBond b).2) := by
  rw [formPullback_apply, formWeight_apply]

/-- **The weight of the pull-back of the functions with values in `𝔤` is `formWeight`**, read in
`M_N(ℂ)` (`LatticeSymm.pullbackWeight`). -/
theorem val_pullbackWeight_eq_formWeight {G : GaugeGroup N} (hG : G.LieInput) {V : Config N n}
    (hV : LatticeKappa.IsGField G V) (b : Fin 4 × Site n) (X : LieSpace hG) :
    LieSpace.val (h.pullbackWeight hG hV b X) = h.formWeight V b (LieSpace.val X) := by
  rw [val_pullbackWeight, formWeight_apply]

/-- The weight of the pull-back of the functions with values in `𝔤` commutes with the orthogonal
projection onto `𝔤`: `w_b(proj X) = proj (formWeight_b X)` (`LatticeSymm.pullbackWeight_proj`). -/
theorem pullbackWeight_proj_eq_formWeight {G : GaugeGroup N} (hG : G.LieInput) {V : Config N n}
    (hV : LatticeKappa.IsGField G V) (b : Fin 4 × Site n) (X : Mat) :
    h.pullbackWeight hG hV b (LieSpace.proj hG X) = LieSpace.proj hG (h.formWeight V b X) := by
  rw [pullbackWeight_proj, formWeight_apply]

variable [NeZero n]

/-- The pull-back along `h⁻¹` at the pulled-back configuration `hV` is a left inverse of the
pull-back along `h` at `V`. -/
theorem formPullback_inv_formPullback (V : Config N n) (B : Form1 N n) :
    h⁻¹.formPullback (AverageHolo.act h.bond V) (h.formPullback V B) = B := by
  funext μ x
  rw [formPullback_apply_eq_orientedForm, orientedForm_formPullback, bond_inv_bond,
    orientedForm_mk_true]

/-- The pull-back along `h⁻¹` at the pulled-back configuration `hV` is a right inverse of the
pull-back along `h` at `V`. -/
theorem formPullback_formPullback_inv (V : Config N n) (B : Form1 N n) :
    h.formPullback V (h⁻¹.formPullback (AverageHolo.act h.bond V) B) = B := by
  have hV : AverageHolo.act h⁻¹.bond (AverageHolo.act h.bond V) = V := by
    rw [← act_mul, mul_inv_cancel, act_one]
  funext μ x
  have e := h⁻¹.orientedForm_formPullback (AverageHolo.act h.bond V) B (h.bond ⟨x, μ, true⟩)
  rw [hV, inv_bond_bond, orientedForm_mk_true] at e
  rw [formPullback_apply_eq_orientedForm, e]

/-- **The pull-back `h^*_V` of the complex `1`-forms as a continuous linear equivalence**, with
inverse the pull-back `(h⁻¹)^*_{hV}` (`formPullback_inv_formPullback`,
`formPullback_formPullback_inv`); the space of the forms has finite dimension. -/
def formPullbackCLE (V : Config N n) : Form1 N n ≃L[ℂ] Form1 N n :=
  LinearEquiv.toContinuousLinearEquiv
    { h.formPullback V with
      invFun := h⁻¹.formPullback (AverageHolo.act h.bond V)
      left_inv := h.formPullback_inv_formPullback V
      right_inv := h.formPullback_formPullback_inv V }

@[simp]
theorem formPullbackCLE_apply (V : Config N n) (B : Form1 N n) :
    h.formPullbackCLE V B = h.formPullback V B :=
  rfl

@[simp]
theorem formPullbackCLE_symm_apply (V : Config N n) (B : Form1 N n) :
    (h.formPullbackCLE V).symm B = h⁻¹.formPullback (AverageHolo.act h.bond V) B :=
  rfl

omit [NeZero n] in
/-- **Upstream's transformed exponent along `h` is the pull-back of the form**:
`AverageHolo.actF h.bond V B = h^*_V B`. -/
theorem actF_bond (V : Config N n) (B : Form1 N n) :
    AverageHolo.actF h.bond V B = h.formPullback V B := by
  funext μ x
  simp only [AverageHolo.actF, AverageHolo.Yb_eq_orientedForm, formPullback_apply_eq_orientedForm]

/-- **`h(e^{iB} V) = e^{i h^*_V B} hV`**: the pull-back of the configurations moves the exponent
by the pull-back of the forms (upstream's `AverageHolo.act_moveC`). -/
theorem act_moveC (V : Config N n) (B : Form1 N n) :
    AverageHolo.act h.bond (AverageHolo.moveC V B) =
      AverageHolo.moveC (AverageHolo.act h.bond V) (h.formPullback V B) := by
  rw [AverageHolo.act_moveC, actF_bond]

end LatticeSymm

end WilsonLoop

end CoreLean
