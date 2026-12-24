module

public import CoreLean.WilsonLoop.ForMathlib.Analysis.Normed.Lp.SignedPerm
public import CoreLean.WilsonLoop.Proof.LatticeSymmetry

@[expose] public section

/-!
# The linear part of a symmetry of the lattice

A symmetry `h(x) = O x + t` of the lattice (`CoreLean.WilsonLoop.LatticeSymm`) has the linear part
`O`, a signed permutation of the four axes.  The symmetries act on the positions; their linear
parts act on the momenta and on the amplitudes `ℂ⁴ ⊗ W` of the fields
(`SignedPerm.linearIsometryEquiv`), and the symbols of the operators which commute with the
symmetries are covariant under them (Balaban supplement, `lem:second-order-vanishing`(a)).

## Main definitions

* `CoreLean.WilsonLoop.LatticeSymm.linearPart h`: the signed permutation `(σ, ε)` of `h`, as a
  `SignedPerm (Fin 4)`; `CoreLean.WilsonLoop.LatticeSymm.linearPartHom`: the same as a
  homomorphism of groups.
* `CoreLean.WilsonLoop.LatticeSymm.ofSignedPerm O`: the symmetry without shift with the linear
  part `O` (`linearPart_ofSignedPerm`, `ofSignedPerm_linearPart`), on the lattice of every size.

## Main statements

* `CoreLean.WilsonLoop.LatticeSymm.linearPart_mul`, `linearPart_one`, `linearPart_inv`: the linear
  part is a homomorphism.
* `CoreLean.WilsonLoop.LatticeSymm.linearPart_reflection`: the linear part of the reflection
  `θ_{μ,a}` is the reflection `SignedPerm.reflection μ` of the axis `μ`.
* `CoreLean.WilsonLoop.LatticeSymm.linearPart_translation`: translations have trivial linear part.

## Implementation notes

Both structures use the convention `(O x)_{σ μ} = ε_μ x_μ`, with the signs `ε_μ` indexed by the
source axis, and the composition `(h k).ε_μ = h.ε_{k.σ μ} k.ε_μ`.
-/

namespace CoreLean.WilsonLoop.LatticeSymm

variable {n : ℕ}

/-- **The linear part `O` of a symmetry `h(x) = O x + t` of the lattice**: the signed permutation
of the axes with `O e_μ = ε_μ e_{σ μ}`. -/
def linearPart (h : LatticeSymm n) : SignedPerm (Fin 4) := ⟨h.perm, h.signUnit⟩

@[simp] theorem linearPart_perm (h : LatticeSymm n) : h.linearPart.perm = h.perm := rfl

@[simp] theorem linearPart_sign (h : LatticeSymm n) : h.linearPart.sign = h.signUnit := rfl

@[simp] theorem linearPart_one : (1 : LatticeSymm n).linearPart = 1 := rfl

/-- The linear part of a composition is the product of the linear parts. -/
@[simp] theorem linearPart_mul (h k : LatticeSymm n) :
    (h * k).linearPart = h.linearPart * k.linearPart := by
  ext μ
  · rfl
  · simp [signUnit_mul]

/-- **The linear part of the symmetries of the lattice**, as a homomorphism to the signed
permutations of the four axes. -/
@[simps]
def linearPartHom : LatticeSymm n →* SignedPerm (Fin 4) where
  toFun := linearPart
  map_one' := linearPart_one
  map_mul' := linearPart_mul

@[simp] theorem linearPart_inv (h : LatticeSymm n) : h⁻¹.linearPart = h.linearPart⁻¹ :=
  map_inv linearPartHom h

/-- The linear part of the signed permutation `x ↦ P x`. -/
theorem linearPart_signedPerm (σ : Equiv.Perm (Fin 4)) (ε : Fin 4 → Bool) :
    (signedPerm σ ε : LatticeSymm n).linearPart = ⟨σ, fun μ ↦ if ε μ then 1 else -1⟩ := rfl

/-- The linear part of a translation is the identity. -/
theorem linearPart_translation (t : Site n) :
    (translation t).linearPart = 1 := by
  ext1
  · rfl
  · funext μ
    simp [signUnit, translation]

/-- The linear part of the reflection `θ_{μ,a}` of the lattice is the reflection of the axis
`μ`. -/
theorem linearPart_reflection (μ : Fin 4) (a : ZMod n) :
    (reflection μ a).linearPart = SignedPerm.reflection μ := by
  ext1
  · rfl
  · funext ν
    by_cases h : ν = μ <;> simp [signUnit, reflection, SignedPerm.reflection_sign, h]

/-! ### The symmetry without shift of a signed permutation -/

/-- **The signed permutation `x ↦ O x` of the coordinates of the lattice** for a signed
permutation `O` of the axes: the symmetry `signedPerm` without shift whose linear part is `O`
(`linearPart_ofSignedPerm`).  It lets one signed permutation act on the lattices of all the
scales, as the isometry `r` of `def:box-background` and `def:box-fluctuation`(iii) does. -/
def ofSignedPerm (O : SignedPerm (Fin 4)) : LatticeSymm n :=
  signedPerm O.perm fun μ ↦ decide (O.sign μ = 1)

@[simp] theorem ofSignedPerm_perm (O : SignedPerm (Fin 4)) :
    (ofSignedPerm O : LatticeSymm n).perm = O.perm := rfl

@[simp] theorem ofSignedPerm_shift (O : SignedPerm (Fin 4)) :
    (ofSignedPerm O : LatticeSymm n).shift = 0 := rfl

@[simp] theorem ofSignedPerm_signUnit (O : SignedPerm (Fin 4)) (μ : Fin 4) :
    (ofSignedPerm O : LatticeSymm n).signUnit μ = O.sign μ := by
  rcases Int.units_eq_one_or (O.sign μ) with h | h <;>
    simp [ofSignedPerm, signUnit, signedPerm, h]

/-- The linear part of `ofSignedPerm O` is `O`. -/
@[simp] theorem linearPart_ofSignedPerm (O : SignedPerm (Fin 4)) :
    (ofSignedPerm O : LatticeSymm n).linearPart = O := by
  ext μ
  · rfl
  · simp

/-- A symmetry without shift is the symmetry of its linear part. -/
theorem ofSignedPerm_linearPart {h : LatticeSymm n} (hh : h.shift = 0) :
    ofSignedPerm h.linearPart = h := by
  ext μ
  · rfl
  · cases hs : h.sign μ <;> simp [ofSignedPerm, signedPerm, signUnit, hs]
  · simp [hh]

/-- The signed permutation `x ↦ P x` is the symmetry of its linear part. -/
@[simp] theorem ofSignedPerm_linearPart_signedPerm (σ : Equiv.Perm (Fin 4)) (ε : Fin 4 → Bool) :
    (ofSignedPerm (signedPerm σ ε : LatticeSymm n).linearPart : LatticeSymm n) =
      signedPerm σ ε :=
  ofSignedPerm_linearPart rfl

end CoreLean.WilsonLoop.LatticeSymm
