module

public import CoreLean.WilsonLoop.Core.LatticeTransport
public import CoreLean.WilsonLoop.Core.Polarisation

/-!
# The symmetries of the lattice on the unit fields, and the polarisation

The isometries `h(x) = O x + t` of the torus which preserve the lattice (`LatticeSymm`) act on the
unit fields `B`, the functions on the positive bonds, by `(hB)(hb) = B(b)` on the oriented bonds,
with the convention `B(b⁻¹) = -B(b)` (Core, proof of `prop:polarisation`(ii)).  On the positive
bonds this is the weighted permutation `permField` of `Core/Polarisation.lean` along the action
`LatticeSymm.bondPerm` of `h` on the positive bonds, with the signs `LatticeSymm.bondSign`.  For a
function `F` of the unit fields invariant near `0` under `h`, the coefficients of its polarisation
satisfy `Π(hb, hb') = Π(b, b')` (Core `prop:polarisation`(ii)), with the extension
`Π(b⁻¹, b') = -Π(b, b') = Π(b, b'⁻¹)` to the negative bonds.

## Main definitions

* `CoreLean.WilsonLoop.orientedVal B b`: the value at an oriented bond `b` of a function `B` on
  the positive bonds, extended by `B(b⁻¹) = -B(b)`, and `orientedValL R E b`, the same as a
  continuous linear map (upstream's `RetainedUnit.bval`: `Core/OrientedValBridge.lean`).
* `CoreLean.WilsonLoop.LatticeSymm.fieldEquiv E h`: the action `B ↦ hB` of a symmetry on the
  fields with values in `E`, `permField E h.bondPerm h.bondSign`.
* `CoreLean.WilsonLoop.polarisationCoeffBond F b b'`: the coefficients `Π(b, b')` of the
  polarisation of `F`, extended to the oriented bonds.

## Main statements

* `map_orientedVal`: an additive map commutes with the extension `orientedVal` to the oriented
  bonds.
* `LatticeSymm.orientedVal_fieldEquiv_bond`: `(hB)(hb) = B(b)` on every oriented bond.
* `LatticeSymm.fieldEquiv_mul`, `LatticeSymm.fieldEquiv_one`, `LatticeSymm.fieldEquivHom`: the
  action is a left action of the group of the symmetries, a homomorphism into the automorphisms.
* `LatticeSymm.fieldEquiv_translation`: on the translations it is the translation `translateBond`
  of the positive bonds of `Core/Polarisation.lean`;
  `LatticeSymm.fieldEquiv_translation_eq_self_iff`: the fields it fixes.
* `PairOn.transport_ofConfig_one`, `PairOn.transport_ofConfig_one_lieSpace`: at the trivial
  configuration, the transport of pairs along `h` (Core `def:grid-maps`(iii)) acts on the
  `1`-forms by the same weighted permutation.
* `polarisationCoeff_latticeSymm`: `Π(h_* b, h_* b') = ε_μ ε_ν Π(b, b')` on the positive bonds,
  and `polarisationCoeffBond_latticeSymm`: `Π(hb, hb') = Π(b, b')` on the oriented bonds
  (`prop:polarisation`(ii)); `polarisationCoeffBond_comm`: `Π(b, b') = Π(b', b)` on the oriented
  bonds.

## Implementation notes

* The source's `r B` is defined by `(rB)(rb) = B(b)`, the push-forward of the field; it is a left
  action, `(hk)B = h(kB)`.  The pull-back `LatticeSymm.pullback` of the gauge fields,
  `(hU)(b) = U(hb)`, is the push-forward along `h⁻¹`.
* The lattice is `(ℤ/n)⁴`, as in `LatticeSymm`; the translations `translateBond` of
  `Core/Polarisation.lean` are stated on `(ℤ/n)^d`.

## References

* Core, `prop:polarisation`(ii) and its proof, `def:grid-maps`(iii).
-/

@[expose] public section

open Filter
open scoped Topology

noncomputable section

namespace CoreLean.WilsonLoop

variable {N n : ℕ}

/-! ### Fields on the oriented bonds -/

section OrientedVal

variable {E : Type*}

/-- **The value of a field at an oriented bond**: a field `B` on the positive bonds `(μ, x)`,
extended to the negative bonds by `B(b⁻¹) = -B(b)` (Core, proof of `prop:polarisation`(ii)). -/
def orientedVal [Neg E] (B : Fin 4 × Site n → E) (b : Bond n) : E :=
  if b.pos then B b.posCoord else -B b.posCoord

@[simp]
theorem orientedVal_mk_true [Neg E] (B : Fin 4 × Site n → E) (x : Site n) (μ : Fin 4) :
    orientedVal B ⟨x, μ, true⟩ = B (μ, x) :=
  rfl

@[simp]
theorem orientedVal_mk_false [Neg E] (B : Fin 4 × Site n → E) (x : Site n) (μ : Fin 4) :
    orientedVal B ⟨x, μ, false⟩ = -B (μ, x - unit n μ) :=
  rfl

/-- `B(b⁻¹) = -B(b)`. -/
@[simp]
theorem orientedVal_rev [InvolutiveNeg E] (B : Fin 4 × Site n → E) (b : Bond n) :
    orientedVal B b.rev = -orientedVal B b := by
  unfold orientedVal
  rw [Bond.posCoord_rev]
  cases hb : b.pos <;> simp [Bond.rev, hb]

/-- The value at an oriented bond depends only on the value at the positive bond which carries
it. -/
theorem orientedVal_congr [Neg E] {B B' : Fin 4 × Site n → E} {b : Bond n}
    (h : B b.posCoord = B' b.posCoord) : orientedVal B b = orientedVal B' b := by
  simp [orientedVal, h]

/-- A field multiplied by a scalar function: the scalar is read at the positive bond which carries
the oriented bond. -/
theorem orientedVal_smul [AddCommGroup E] [Module ℝ E] (f : Fin 4 × Site n → ℝ)
    (B : Fin 4 × Site n → E) (b : Bond n) :
    orientedVal (fun c ↦ f c • B c) b = f b.posCoord • orientedVal B b := by
  unfold orientedVal; split_ifs <;> simp

@[simp]
theorem orientedVal_zero [NegZeroClass E] (b : Bond n) :
    orientedVal (0 : Fin 4 × Site n → E) b = 0 := by
  unfold orientedVal; split_ifs <;> simp

@[simp]
theorem orientedVal_add [SubtractionCommMonoid E] (B B' : Fin 4 × Site n → E) (b : Bond n) :
    orientedVal (B + B') b = orientedVal B b + orientedVal B' b := by
  unfold orientedVal
  split_ifs
  · rfl
  · exact neg_add _ _

@[simp]
theorem orientedVal_neg [InvolutiveNeg E] (B : Fin 4 × Site n → E) (b : Bond n) :
    orientedVal (-B) b = -orientedVal B b := by
  unfold orientedVal; split_ifs <;> rfl

@[simp]
theorem orientedVal_const_smul {R : Type*} [Monoid R] [AddGroup E] [DistribMulAction R E] (a : R)
    (B : Fin 4 × Site n → E) (b : Bond n) : orientedVal (a • B) b = a • orientedVal B b := by
  unfold orientedVal; split_ifs <;> simp [smul_neg]

/-- An additive map commutes with the extension `B(b⁻¹) = -B(b)` of a field to the oriented
bonds. -/
theorem map_orientedVal {F M : Type*} [AddGroup E] [AddGroup F] [FunLike M E F]
    [AddMonoidHomClass M E F] (f : M) (B : Fin 4 × Site n → E) (b : Bond n) :
    f (orientedVal B b) = orientedVal (fun c ↦ f (B c)) b := by
  unfold orientedVal
  split_ifs
  · rfl
  · exact map_neg f _

end OrientedVal

section OrientedValL

variable (R E : Type*) [Ring R] [AddCommGroup E] [Module R E] [TopologicalSpace E]
  [IsTopologicalAddGroup E]

/-- **The value at an oriented bond as a continuous linear map** `B ↦ B(b)`, with
`B(b⁻¹) = -B(b)`. -/
def orientedValL (b : Bond n) : (Fin 4 × Site n → E) →L[R] E :=
  if b.pos then ContinuousLinearMap.proj b.posCoord else -ContinuousLinearMap.proj b.posCoord

variable {R E}

@[simp]
theorem orientedValL_apply (b : Bond n) (B : Fin 4 × Site n → E) :
    orientedValL R E b B = orientedVal B b := by
  unfold orientedValL orientedVal; split_ifs <;> rfl

end OrientedValL

/-! ### The action of the symmetries on the fields -/

namespace LatticeSymm

variable (h k : LatticeSymm n)

/-- `h` maps the oriented bond `b` onto a bond carried by `h.imageBond b.posCoord`, with the
orientation changed by `ε_μ`: the value of a field at `hb` is `ε_μ` times the value of the field
read through `imageBond` at `b`. -/
theorem orientedVal_bond {E : Type*} [AddCommGroup E] [Module ℝ E] (B : Fin 4 × Site n → E)
    (b : Bond n) :
    orientedVal B (h.bond b) = (h.dirSign b.dir : ℝ) • orientedVal (B ∘ h.imageBond) b := by
  obtain ⟨x, μ, s⟩ := b
  have hp := h.posCoord_bond ⟨x, μ, s⟩
  simp only [orientedVal, Function.comp_apply, ← hp]
  cases s <;> cases hs : h.sign μ <;> simp [bond, hs]

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **The action `B ↦ hB` of a symmetry of the lattice on the unit fields** (Core, proof of
`prop:polarisation`(ii)): `(hB)(hb) = B(b)` on the oriented bonds, with `B(b⁻¹) = -B(b)`
(`orientedVal_fieldEquiv_bond`).  On the positive bonds `(hB)(b) = ε(b) B(h⁻¹ b)`, the weighted
permutation `permField` along `bondPerm` with the signs `bondSign`. -/
def fieldEquiv : (Fin 4 × Site n → E) ≃L[ℝ] (Fin 4 × Site n → E) :=
  permField E h.bondPerm h.bondSign

variable {E}

/-- `(hB)(b) = ε(b) B(h⁻¹ b)` on the positive bonds. -/
theorem fieldEquiv_apply (B : Fin 4 × Site n → E) (b : Fin 4 × Site n) :
    h.fieldEquiv E B b = (h.bondSign b : ℝ) • B (h.preBond b) :=
  rfl

/-- `(hB)(h_* b) = ε_μ B(b)` on the positive bonds `b = (μ, x)`. -/
@[simp]
theorem fieldEquiv_apply_imageBond (B : Fin 4 × Site n → E) (b : Fin 4 × Site n) :
    h.fieldEquiv E B (h.imageBond b) = (h.dirSign b.1 : ℝ) • B b := by
  rw [fieldEquiv_apply, bondSign_imageBond, preBond_imageBond]

/-- **`(hB)(hb) = B(b)` on every oriented bond** (Core, proof of `prop:polarisation`(ii)), with the
convention `B(b⁻¹) = -B(b)`. -/
@[simp]
theorem orientedVal_fieldEquiv_bond (B : Fin 4 × Site n → E) (b : Bond n) :
    orientedVal (h.fieldEquiv E B) (h.bond b) = orientedVal B b := by
  have : h.fieldEquiv E B ∘ h.imageBond = fun c ↦ (h.dirSign c.1 : ℝ) • B c :=
    funext (h.fieldEquiv_apply_imageBond B)
  rw [orientedVal_bond, this, orientedVal_smul, smul_smul]
  simp

/-- The action on the fields is a left action: `(hk)B = h(kB)`. -/
theorem fieldEquiv_mul : (h * k).fieldEquiv E = (k.fieldEquiv E).trans (h.fieldEquiv E) := by
  ext B b
  simp [fieldEquiv_apply, bondSign_mul, preBond_mul, mul_smul]

@[simp]
theorem fieldEquiv_one : (1 : LatticeSymm n).fieldEquiv E = ContinuousLinearEquiv.refl ℝ _ := by
  ext B b
  simp [fieldEquiv_apply]

variable (n E) in
/-- **The action on the fields as a group homomorphism** into the group of the continuous linear
automorphisms, whose product is the composition. -/
def fieldEquivHom : LatticeSymm n →* ((Fin 4 × Site n → E) ≃L[ℝ] (Fin 4 × Site n → E)) where
  toFun h := h.fieldEquiv E
  map_one' := fieldEquiv_one
  map_mul' h k := fieldEquiv_mul h k

@[simp] theorem fieldEquivHom_apply : fieldEquivHom n E h = h.fieldEquiv E := rfl

theorem fieldEquiv_inv : h⁻¹.fieldEquiv E = (h.fieldEquiv E).symm :=
  map_inv (fieldEquivHom n E) h

/-- The translation by `t` acts on the positive bonds by `translateBond t`. -/
theorem bondPerm_translation (t : Site n) : (translation t).bondPerm = translateBond t :=
  Equiv.ext fun c ↦ by simp [add_comm]

/-- **On the translations the action is the translation of the positive bonds**
`translateBond` of `Core/Polarisation.lean`, with the weights `1`. -/
theorem fieldEquiv_translation (t : Site n) :
    (translation t).fieldEquiv E = permField E (translateBond t) 1 := by
  rw [fieldEquiv, bondPerm_translation, bondSign_translation]

/-- **A field is invariant under the translation by `s` iff its values at `x + s` and `x`
agree.** -/
theorem fieldEquiv_translation_eq_self_iff {s : Site n} {B : Fin 4 × Site n → E} :
    (translation s).fieldEquiv E B = B ↔ ∀ c : Fin 4 × Site n, B (c.1, c.2 + s) = B c := by
  rw [fieldEquiv_translation]
  refine ⟨fun h ⟨μ, y⟩ ↦ ?_, fun h ↦ funext fun ⟨μ, y⟩ ↦ ?_⟩
  · have e := congrFun h (μ, y + s)
    simp only [permField_apply, translateBond] at e
    simpa using e.symm
  · have e := h (μ, -s + y)
    rw [show -s + y + s = y by abel] at e
    simpa [permField_apply, translateBond] using e.symm

end LatticeSymm

/-! ### The transport of pairs at the trivial configuration -/

namespace PairOn

open GaugeGroup

variable {G : GaugeGroup N} [NeZero n] {X Y : Finset (Site n)} (h : LatticeSymm n)
  (hY : Y = X.image h.site)

/-- **At the trivial configuration, the transport of pairs acts on the `1`-forms by the
weighted permutation of the bonds** (Core `def:grid-maps`(iii)): `(h_* 𝐉)(b) = ε(b) 𝐉(h⁻¹ b)`,
since `-Ad_{𝟙}⁻¹ 𝐉(b) = -𝐉(b)`. -/
theorem transport_ofConfig_one (J : Form1 N n) :
    (ofConfig X 1 J).transport h hY = ofConfig Y 1 fun ν y ↦
      (h.bondSign (ν, y) : ℝ) • J (h.preBond (ν, y)).1 (h.preBond (ν, y)).2 := by
  ext b : 2
  · simp [transport_U]
  · simp only [transport_J, ofConfig_J, ofConfig_U, coe_preBondIn, LatticeSymm.bondSign]
    split_ifs with hs
    · simp [hs]
    · simp [Bool.eq_false_iff.2 hs, Ad]

/-- **The transport of the pair `(𝟙, B)` of a unit field `B` with values in `𝔤` is the pair
`(𝟙, hB)`** of the field transported by `LatticeSymm.fieldEquiv` (Core `def:grid-maps`(iii), proof
of `prop:polarisation`(ii)). -/
theorem transport_ofConfig_one_lieSpace {hG : G.LieInput} (B : Fin 4 × Site n → LieSpace hG) :
    (ofConfig X 1 fun μ x ↦ LieSpace.val (B (μ, x))).transport h hY =
      ofConfig Y 1 fun ν y ↦ LieSpace.val (h.fieldEquiv (LieSpace hG) B (ν, y)) := by
  rw [transport_ofConfig_one]
  simp [LatticeSymm.fieldEquiv_apply, -LatticeSymm.preBond_fst]

end PairOn

/-! ### The coefficients of the polarisation: `prop:polarisation`(ii) -/

section Polarisation

variable [NeZero n] {E W : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup W] [NormedSpace ℝ W]
  {F : (Fin 4 × Site n → E) → W}

/-- **The coefficients along a symmetry of the lattice, on the positive bonds** (Core
`prop:polarisation`(ii)): for `F` invariant near `0` under the action of `h` on the fields,
`Π(h_* b, h_* b') = ε_μ ε_ν Π(b, b')` for the positive bonds `b = (μ, x)`, `b' = (ν, y)`; the
signs are those of the orientations of `hb` and `hb'` (`polarisationCoeffBond_latticeSymm`). -/
theorem polarisationCoeff_latticeSymm (h : LatticeSymm n) (hF : F ∘ h.fieldEquiv E =ᶠ[𝓝 0] F)
    (b b' : Fin 4 × Site n) :
    polarisationCoeff F (h.imageBond b) (h.imageBond b') =
      ((h.dirSign b.1 : ℝ) * h.dirSign b'.1) • polarisationCoeff F b b' := by
  simpa only [LatticeSymm.bondPerm_apply, LatticeSymm.bondSign_imageBond,
    ← Units.val_inv_eq_inv_val, LatticeSymm.dirSign_inv_eq_self] using
    polarisationCoeff_perm hF b b'

variable (F) in
/-- **The coefficients `Π(b, b')` of the oriented bonds** (Core `prop:polarisation`, last line):
`polarisationCoeff F` on the positive bonds, extended by `Π(b⁻¹, b') = -Π(b, b') = Π(b, b'⁻¹)`. -/
def polarisationCoeffBond (b b' : Bond n) : W :=
  orientedVal (fun c ↦ orientedVal (polarisationCoeff F c) b') b

@[simp]
theorem polarisationCoeffBond_mk_true (x y : Site n) (μ ν : Fin 4) :
    polarisationCoeffBond F ⟨x, μ, true⟩ ⟨y, ν, true⟩ = polarisationCoeff F (μ, x) (ν, y) :=
  rfl

/-- `Π(b⁻¹, b') = -Π(b, b')`. -/
@[simp]
theorem polarisationCoeffBond_rev_left (b b' : Bond n) :
    polarisationCoeffBond F b.rev b' = -polarisationCoeffBond F b b' :=
  orientedVal_rev _ b

/-- `Π(b, b'⁻¹) = -Π(b, b')`. -/
@[simp]
theorem polarisationCoeffBond_rev_right (b b' : Bond n) :
    polarisationCoeffBond F b b'.rev = -polarisationCoeffBond F b b' := by
  simp only [polarisationCoeffBond, orientedVal_rev]
  obtain ⟨x, μ, s⟩ := b
  cases s <;> simp [orientedVal]

/-- **`Π(b, b') = Π(b', b)` on the oriented bonds** for `F` of class `C²` at `0` (Core
`prop:polarisation`(ii), second part). -/
theorem polarisationCoeffBond_comm (hF : ContDiffAt ℝ 2 F 0) (b b' : Bond n) :
    polarisationCoeffBond F b b' = polarisationCoeffBond F b' b := by
  obtain ⟨x, μ, s⟩ := b
  obtain ⟨y, ν, s'⟩ := b'
  cases s <;> cases s' <;>
    simp only [polarisationCoeffBond, orientedVal_mk_true, orientedVal_mk_false, neg_neg,
      polarisationCoeff_comm hF (μ, _) (ν, _)]

/-- **`Π(hb, hb') = Π(b, b')` for the symmetries `h` of the lattice which preserve `F`** (Core
`prop:polarisation`(ii)), on the oriented bonds, with the extension `Π(b⁻¹, b') = -Π(b, b')`. -/
theorem polarisationCoeffBond_latticeSymm (h : LatticeSymm n)
    (hF : F ∘ h.fieldEquiv E =ᶠ[𝓝 0] F) (b b' : Bond n) :
    polarisationCoeffBond F (h.bond b) (h.bond b') = polarisationCoeffBond F b b' := by
  have hc (c : Fin 4 × Site n) : orientedVal (polarisationCoeff F (h.imageBond c)) (h.bond b') =
      (h.dirSign c.1 : ℝ) • orientedVal (polarisationCoeff F c) b' := by
    rw [h.orientedVal_bond]
    have : polarisationCoeff F (h.imageBond c) ∘ h.imageBond =
        fun c' ↦ ((h.dirSign c.1 : ℝ) * h.dirSign c'.1) • polarisationCoeff F c c' :=
      funext (polarisationCoeff_latticeSymm h hF c)
    rw [this, orientedVal_smul, smul_smul]
    congr 1
    simp only [Bond.posCoord_fst]
    rw [mul_comm, mul_assoc, LatticeSymm.coe_dirSign_mul_self, mul_one]
  have : (fun c ↦ orientedVal (polarisationCoeff F c) (h.bond b')) ∘ h.imageBond =
      fun c ↦ (h.dirSign c.1 : ℝ) • orientedVal (polarisationCoeff F c) b' :=
    funext hc
  rw [polarisationCoeffBond, h.orientedVal_bond, this, orientedVal_smul, smul_smul]
  simp [polarisationCoeffBond]

end Polarisation

end CoreLean.WilsonLoop
