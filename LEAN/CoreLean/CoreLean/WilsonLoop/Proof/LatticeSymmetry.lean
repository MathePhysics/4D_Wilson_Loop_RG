module

public import CoreLean.WilsonLoop.Lattice.GFieldCast
public import CoreLean.WilsonLoop.Proof.Observable
public import Mathlib.Algebra.Group.Action.Pointwise.Finset

/-!
# The symmetries of the lattice

A symmetry of the lattice with `n` sites per side is a map `h(x) = O x + t` of the sites in
which `O` is a signed permutation matrix ([WL], before `cor:symmetries`).  It acts on the bonds, on
the paths, and on the gauge fields by `(hU)(b) = U(hb)` ([WL], before
`lem:lattice-invariance`).

## Main definitions

* `CoreLean.WilsonLoop.LatticeSymm n`: the data `(σ, ε, t)` of the map
  `h(x)_{σ μ} = ε_μ x_μ + t_{σ μ}`.
* `CoreLean.WilsonLoop.LatticeSymm.site`, `CoreLean.WilsonLoop.LatticeSymm.bond`: the action on
  the sites and on the bonds.
* `CoreLean.WilsonLoop.LatticeSymm.invSite`, `CoreLean.WilsonLoop.LatticeSymm.siteEquiv`: the
  inverse of the action on the sites, and the action as a permutation of the sites.
* `CoreLean.WilsonLoop.LatticeSymm.translation t`, `LatticeSymm.signedPerm σ ε`,
  `LatticeSymm.permute σ`, `LatticeSymm.reflection μ a`: the translation `x ↦ x + t`, the signed
  permutations of the coordinates, the permutations, and the reflection `x_μ ↦ 2a - x_μ`.
* `CoreLean.WilsonLoop.LatticeSymm.scale h r`: a symmetry of the lattice with `n` sites per side
  as a symmetry of the lattice with `r * n` sites per side; `LatticeSymm.cast`: a symmetry
  transported along an equality of sizes.
* `CoreLean.WilsonLoop.LatticeSymm.signUnit`, `CoreLean.WilsonLoop.LatticeSymm.eps`: the signs
  `ε_μ = ±1` in `ℤˣ` and in `ℤ / n ℤ`.
* The group `LatticeSymm n` of the symmetries under composition, `(h * k)(x) = h(k(x))`, and its
  actions `MulAction (LatticeSymm n) (Site n)`, `MulAction (LatticeSymm n) (Bond n)` on the sites
  and on the oriented bonds.
* `CoreLean.WilsonLoop.LatticeSymm.pullback`: the gauge field `hU`, in terms of the values
  `CoreLean.WilsonLoop.GField.val` of `CoreLean.WilsonLoop.Lattice.GField`.

## Main results

* `CoreLean.WilsonLoop.LatticeSymm.mul_site`, `CoreLean.WilsonLoop.LatticeSymm.site_inv`,
  `CoreLean.WilsonLoop.LatticeSymm.mul_bond`: the composition and the inverse act on the sites
  and on the bonds by composition and by `invSite`; `signUnit_mul`: the signs of a composition.
* `CoreLean.WilsonLoop.LatticeSymm.pullback_mul`: the pull-back of the gauge fields is a right
  action.
* `CoreLean.WilsonLoop.LatticeSymm.val_pullback`, `CoreLean.WilsonLoop.LatticeSymm.hol_pullback`:
  `(hU)(b) = U(hb)` on every bond and `(hU)(γ) = U(hγ)` on every path.
* `CoreLean.WilsonLoop.LatticeSymm.translation_mul_signedPerm`, `signedPerm_eq_mul`,
  `LatticeSymm.induction_on`: every symmetry is a translation after a permutation and reflections
  `x_μ ↦ -x_μ`, and a property closed under products which holds for these holds for all.
* `CoreLean.WilsonLoop.LatticeSymm.scale_mul`, `scale_site_scaleSite`: `scale` is a homomorphism
  compatible with the inclusion `scaleSite` of the lattices; `LatticeSymm.cast_pullback`.
-/

@[expose] public section

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N n : ℕ}

/-- A symmetry `h(x) = O x + t` of the lattice with `n` sites per side, where `O` is a signed
permutation matrix: `O e_μ = ε_μ e_{σ μ}` ([WL], before `cor:symmetries`). -/
@[ext]
structure LatticeSymm (n : ℕ) where
  /-- The permutation `σ` of the axes. -/
  perm : Equiv.Perm (Fin 4)
  /-- `sign μ` says whether `ε_μ = 1`; otherwise `ε_μ = -1`. -/
  sign : Fin 4 → Bool
  /-- The translation vector `t`. -/
  shift : Site n

namespace LatticeSymm

variable (h : LatticeSymm n)

/-- The sign `ε_μ = ± 1`, as a unit of `ℤ`. -/
def signUnit (μ : Fin 4) : ℤˣ := if h.sign μ then 1 else -1

/-- `ε_μ² = 1`. -/
@[simp] theorem signUnit_mul_self (μ : Fin 4) : h.signUnit μ * h.signUnit μ = 1 :=
  Int.units_mul_self _

/-- The signs of two symmetries agree iff their `sign` fields do. -/
theorem signUnit_eq_signUnit_iff {k : LatticeSymm n} {μ ν : Fin 4} :
    h.signUnit μ = k.signUnit ν ↔ h.sign μ = k.sign ν := by
  unfold signUnit
  cases h.sign μ <;> cases k.sign ν <;> decide

/-- The sign `ε_μ = ± 1`, as an element of `ℤ / n ℤ`. -/
def eps (μ : Fin 4) : ZMod n := if h.sign μ then 1 else -1

/-- `ε_μ ∈ ℤ / n ℤ` is the image of the sign `ε_μ ∈ ℤˣ`. -/
theorem eps_eq_signUnit (μ : Fin 4) : h.eps μ = ((h.signUnit μ : ℤ) : ZMod n) := by
  unfold eps signUnit; split_ifs <;> simp

/-- `ε_μ² = 1`. -/
@[simp] theorem eps_mul_self (μ : Fin 4) : h.eps μ * h.eps μ = 1 := by
  rw [eps_eq_signUnit, ← Int.cast_mul, ← Units.val_mul, signUnit_mul_self, Units.val_one,
    Int.cast_one]

/-- The action on the sites: `h(x)_{σ μ} = ε_μ x_μ + t_{σ μ}`. -/
def site (x : Site n) : Site n :=
  fun ν ↦ h.eps (h.perm.symm ν) * x (h.perm.symm ν) + h.shift ν

@[simp] theorem site_apply_perm (x : Site n) (μ : Fin 4) :
    h.site x (h.perm μ) = h.eps μ * x μ + h.shift (h.perm μ) := by
  simp [site]

theorem site_injective : Function.Injective h.site := by
  intro x y hxy
  funext μ
  have := congrFun hxy (h.perm μ)
  simp only [site_apply_perm, add_left_inj] at this
  simpa [← mul_assoc] using congrArg (h.eps μ * ·) this

/-- The inverse of the action on the sites: `h⁻¹(y)_μ = ε_μ (y_{σ μ} - t_{σ μ})`. -/
def invSite (y : Site n) : Site n := fun μ ↦ h.eps μ * (y (h.perm μ) - h.shift (h.perm μ))

@[simp]
theorem site_invSite (y : Site n) : h.site (h.invSite y) = y := by
  funext ν
  obtain ⟨μ, rfl⟩ := h.perm.surjective ν
  simp [invSite, ← mul_assoc]

@[simp]
theorem invSite_site (x : Site n) : h.invSite (h.site x) = x := by
  funext μ
  simp [invSite, ← mul_assoc]

/-- The action on the sites as a permutation of the sites. -/
def siteEquiv : Site n ≃ Site n := ⟨h.site, h.invSite, h.invSite_site, h.site_invSite⟩

@[simp] theorem siteEquiv_apply (x : Site n) : h.siteEquiv x = h.site x := rfl

@[simp] theorem siteEquiv_symm_apply (y : Site n) : h.siteEquiv.symm y = h.invSite y := rfl

theorem invSite_injective : Function.Injective h.invSite :=
  h.siteEquiv.symm.injective

/-- A site lies in the image of `X` iff its preimage lies in `X`. -/
theorem mem_image_site {X : Finset (Site n)} {y : Site n} :
    y ∈ X.image h.site ↔ h.invSite y ∈ X := by
  constructor
  · intro hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
    simpa using hx
  · exact fun hy ↦ Finset.mem_image.2 ⟨_, hy, h.site_invSite y⟩

theorem site_mem_image_site {X : Finset (Site n)} {x : Site n} :
    h.site x ∈ X.image h.site ↔ x ∈ X := by
  rw [mem_image_site, invSite_site]

/-- `h(x + e_μ) = h(x) + ε_μ e_{σ μ}`. -/
theorem site_add_unit (x : Site n) (μ : Fin 4) :
    h.site (x + unit n μ) = h.site x + h.eps μ • unit n (h.perm μ) := by
  funext ν
  obtain ⟨ρ, rfl⟩ := h.perm.surjective ν
  by_cases hρ : ρ = μ
  · subst hρ; simp [unit, mul_add, add_right_comm]
  · have : h.perm ρ ≠ h.perm μ := fun e ↦ hρ (h.perm.injective e)
    simp [unit, Pi.single_eq_of_ne hρ, Pi.single_eq_of_ne this]

/-- `h(x - e_μ) = h(x) - ε_μ e_{σ μ}`. -/
theorem site_sub_unit (x : Site n) (μ : Fin 4) :
    h.site (x - unit n μ) = h.site x - h.eps μ • unit n (h.perm μ) := by
  have := h.site_add_unit (x - unit n μ) μ
  rw [sub_add_cancel] at this
  rw [this, add_sub_cancel_right]

/-- The action on the bonds: the bond from `x` to `y` is mapped to the bond from `h(x)` to
`h(y)` ([WL], before `lem:lattice-invariance`). -/
def bond (b : Bond n) : Bond n := ⟨h.site b.site, h.perm b.dir, b.pos == h.sign b.dir⟩

@[simp] theorem bond_site (b : Bond n) : (h.bond b).site = h.site b.site := rfl

@[simp] theorem bond_dir (b : Bond n) : (h.bond b).dir = h.perm b.dir := rfl

/-- The image of a bond ends at the image of its end. -/
theorem bond_plus (b : Bond n) : (h.bond b).plus = h.site b.plus := by
  obtain ⟨x, μ, s⟩ := b
  cases s <;> cases hs : h.sign μ <;>
    simp [bond, Bond.plus, site_add_unit, site_sub_unit, eps, hs]
  abel

/-- The image of the reversed bond is the reversed image. -/
theorem bond_rev (b : Bond n) : h.bond b.rev = (h.bond b).rev := by
  obtain ⟨x, μ, s⟩ := b
  have hp := h.bond_plus ⟨x, μ, s⟩
  cases s <;> cases hs : h.sign μ <;> simp_all [bond, Bond.rev]

/-- The translation `x ↦ x + t` by the vector `t` of the lattice: `σ = 1`, `ε = 1`. -/
def translation (t : Site n) : LatticeSymm n := ⟨Equiv.refl _, fun _ ↦ true, t⟩

@[simp] theorem translation_site (t x : Site n) : (translation t).site x = x + t := by
  funext ν
  simp [translation, site, eps]

/-- **The signed permutation `x ↦ P x` of the coordinates**, `(P x)_{σ μ} = ε_μ x_μ` (Core,
`def:regular-terms`(vi), `def:grid-maps`(iii)): the symmetry without shift. -/
def signedPerm (σ : Equiv.Perm (Fin 4)) (ε : Fin 4 → Bool) : LatticeSymm n := ⟨σ, ε, 0⟩

@[simp] theorem signedPerm_perm (σ : Equiv.Perm (Fin 4)) (ε : Fin 4 → Bool) :
    (signedPerm σ ε : LatticeSymm n).perm = σ := rfl

@[simp] theorem signedPerm_sign (σ : Equiv.Perm (Fin 4)) (ε : Fin 4 → Bool) :
    (signedPerm σ ε : LatticeSymm n).sign = ε := rfl

@[simp] theorem signedPerm_shift (σ : Equiv.Perm (Fin 4)) (ε : Fin 4 → Bool) :
    (signedPerm σ ε : LatticeSymm n).shift = 0 := rfl

/-- **The permutation `x ↦ x ∘ σ⁻¹` of the coordinates**, `(P x)_{σ μ} = x_μ` (Core
`lem:average`(iv)): the signed permutation with the signs `1`. -/
def permute (σ : Equiv.Perm (Fin 4)) : LatticeSymm n := signedPerm σ fun _ ↦ true

/-- The reflection `θ_{μ,a}`, which replaces `x_μ` by `2a - x_μ` ([WL], before `cor:symmetries`):
`σ = 1`, `ε_μ = -1`, `ε_ν = 1` for `ν ≠ μ`. -/
def reflection (μ : Fin 4) (a : ZMod n) : LatticeSymm n where
  perm := Equiv.refl _
  sign := fun ν ↦ decide (ν ≠ μ)
  shift := Pi.single μ (2 * a)

/-- The reflection `x_μ ↦ -x_μ` is the signed permutation with the permutation `1` and the sign
`-1` in the direction `μ` only (Core `lem:average`(iv)). -/
theorem reflection_zero_eq_signedPerm (μ : Fin 4) :
    (reflection μ 0 : LatticeSymm n) = signedPerm 1 fun ν ↦ decide (ν ≠ μ) := by
  ext ν
  · rfl
  · rfl
  · simp [reflection, signedPerm]

open scoped Pointwise in
/-- The image of a set under the translation by `t` is its translate `t +ᵥ X`. -/
theorem image_translation_site (t : Site n) (X : Finset (Site n)) :
    X.image (translation t).site = t +ᵥ X := by
  ext y
  simp [Finset.mem_vadd_finset, add_comm]

theorem bond_injective : Function.Injective h.bond := by
  rintro ⟨x, μ, s⟩ ⟨y, ν, s'⟩ hb
  simp only [bond, Bond.mk.injEq] at hb
  obtain ⟨hx, hμ, hs⟩ := hb
  obtain rfl := h.perm.injective hμ
  obtain rfl := h.site_injective hx
  have : s = s' := by cases s <;> cases s' <;> cases h.sign μ <;> simp_all
  rw [this]

/-! ### The group of the symmetries -/

/-- The identity `x ↦ x`. -/
instance : One (LatticeSymm n) := ⟨⟨1, fun _ ↦ true, 0⟩⟩

/-- The composition `(h * k)(x) = h(k(x))`: the permutation `σ_h σ_k`, the signs
`ε_μ = ε^h_{σ_k μ} ε^k_μ` and the shift `h(t_k)`. -/
instance : Mul (LatticeSymm n) :=
  ⟨fun h k ↦ ⟨k.perm.trans h.perm, fun μ ↦ k.sign μ == h.sign (k.perm μ), h.site k.shift⟩⟩

/-- The inverse `h⁻¹(y) = O⁻¹(y - t)`: the permutation `σ⁻¹`, the signs `ε_{σ⁻¹ ν}` and the
shift `h⁻¹(0)`. -/
instance : Inv (LatticeSymm n) :=
  ⟨fun h ↦ ⟨h.perm.symm, fun ν ↦ h.sign (h.perm.symm ν), h.invSite 0⟩⟩

@[simp] theorem perm_one : (1 : LatticeSymm n).perm = 1 := rfl

@[simp] theorem sign_one : (1 : LatticeSymm n).sign = fun _ ↦ true := rfl

@[simp] theorem shift_one : (1 : LatticeSymm n).shift = 0 := rfl

variable (k : LatticeSymm n)

@[simp] theorem perm_mul : (h * k).perm = h.perm * k.perm := rfl

theorem sign_mul (μ : Fin 4) : (h * k).sign μ = (k.sign μ == h.sign (k.perm μ)) := rfl

@[simp] theorem shift_mul : (h * k).shift = h.site k.shift := rfl

@[simp] theorem perm_inv : h⁻¹.perm = h.perm⁻¹ := rfl

theorem sign_inv (ν : Fin 4) : h⁻¹.sign ν = h.sign (h.perm.symm ν) := rfl

@[simp] theorem shift_inv : h⁻¹.shift = h.invSite 0 := rfl

/-- The identity is the translation by `0`. -/
theorem translation_zero : translation (0 : Site n) = 1 := rfl

@[simp] theorem signUnit_one (μ : Fin 4) : (1 : LatticeSymm n).signUnit μ = 1 := rfl

/-- **The signs of a composition**: `ε^{hk}_μ = ε^h_{σ_k μ} ε^k_μ`. -/
theorem signUnit_mul (μ : Fin 4) :
    (h * k).signUnit μ = h.signUnit (k.perm μ) * k.signUnit μ := by
  have key (a b : Bool) : (if (a == b) = true then (1 : ℤˣ) else -1) =
      (if b then 1 else -1) * if a then 1 else -1 := by
    cases a <;> cases b <;> decide
  exact key _ _

theorem signUnit_inv (ν : Fin 4) : h⁻¹.signUnit ν = h.signUnit (h.perm.symm ν) := rfl

/-- The signs of a composition in `ℤ / n ℤ`: `ε^{hk}_μ = ε^h_{σ_k μ} ε^k_μ`. -/
theorem eps_mul (μ : Fin 4) : (h * k).eps μ = h.eps (k.perm μ) * k.eps μ := by
  simp only [eps_eq_signUnit, signUnit_mul, Units.val_mul, Int.cast_mul]

/-- The shift is the image of the origin. -/
theorem site_zero : h.site 0 = h.shift := by
  funext ν
  simp [site]

@[simp] theorem one_site (x : Site n) : (1 : LatticeSymm n).site x = x := by
  funext ν
  simp [site, eps, Equiv.Perm.one_def]

/-- The composition acts on the sites by composition: `(h * k)(x) = h(k(x))`. -/
@[simp]
theorem mul_site (x : Site n) : (h * k).site x = h.site (k.site x) := by
  funext ν
  obtain ⟨μ, rfl⟩ := (h * k).perm.surjective ν
  rw [site_apply_perm, eps_mul, shift_mul, perm_mul, Equiv.Perm.mul_apply, site_apply_perm,
    site_apply_perm, site_apply_perm]
  ring

/-- The inverse acts on the sites by `invSite`. -/
@[simp]
theorem site_inv : h⁻¹.site = h.invSite := by
  funext y μ
  simp only [site, invSite, perm_inv, Equiv.Perm.inv_def, Equiv.symm_symm, shift_inv, eps,
    sign_inv, Equiv.symm_apply_apply, Pi.zero_apply]
  ring

/-- **The symmetries of the lattice form a group** under the composition of the maps
`x ↦ O x + t` ([WL], before `cor:symmetries`). -/
instance : Group (LatticeSymm n) where
  mul_assoc h k l := by
    ext μ
    · rfl
    · rw [← signUnit_eq_signUnit_iff]
      simp only [signUnit_mul, perm_mul, Equiv.Perm.mul_apply, mul_assoc]
    · simp
  one_mul h := by
    ext μ
    · rfl
    · simp [sign_mul]
    · simp
  mul_one h := by
    ext μ
    · rfl
    · simp [sign_mul]
    · exact congrFun h.site_zero μ
  inv_mul_cancel h := by
    ext μ
    · simp
    · simp [sign_mul, sign_inv]
    · rw [shift_mul, site_inv, ← h.site_zero, invSite_site, shift_one]

/-- The translations form a subgroup isomorphic to the group of the vectors:
`x ↦ x + (s + t)` is the composition of the translations by `t` and by `s`. -/
theorem translation_add (s t : Site n) : translation (s + t) = translation s * translation t := by
  ext μ
  · rfl
  · rfl
  · rw [shift_mul, translation_site]
    exact congrFun (add_comm s t) μ

/-- The inverse of the translation by `t` is the translation by `-t`. -/
theorem translation_inv (t : Site n) : (translation t)⁻¹ = translation (-t) :=
  inv_eq_of_mul_eq_one_right <| by rw [← translation_add, add_neg_cancel, translation_zero]

/-- **The symmetries of the lattice act on the sites.** -/
instance : MulAction (LatticeSymm n) (Site n) where
  smul h x := h.site x
  one_smul := one_site
  mul_smul h k x := mul_site h k x

@[simp] theorem smul_def (x : Site n) : h • x = h.site x := rfl

/-- The action on the sites as a permutation is `siteEquiv`. -/
theorem toPerm_eq_siteEquiv : MulAction.toPerm h = h.siteEquiv := Equiv.ext fun _ ↦ rfl

open scoped Pointwise in
/-- The image of a set of sites is its image under the action. -/
theorem image_site_eq_smul_finset (X : Finset (Site n)) : X.image h.site = h • X := rfl

@[simp] theorem one_bond (b : Bond n) : (1 : LatticeSymm n).bond b = b := by
  obtain ⟨x, μ, s⟩ := b
  cases s <;> simp [bond, Equiv.Perm.one_def]

/-- The composition acts on the bonds by composition: `(h * k)(b) = h(k(b))`. -/
@[simp]
theorem mul_bond (b : Bond n) : (h * k).bond b = h.bond (k.bond b) := by
  obtain ⟨x, μ, s⟩ := b
  simp only [bond, mul_site, perm_mul, Equiv.Perm.mul_apply, sign_mul, Bond.mk.injEq, true_and]
  cases s <;> cases k.sign μ <;> cases h.sign (k.perm μ) <;> rfl

/-- **The symmetries of the lattice act on the oriented bonds** ([WL], before
`lem:lattice-invariance`). -/
instance : MulAction (LatticeSymm n) (Bond n) where
  smul h b := h.bond b
  one_smul := one_bond
  mul_smul h k b := mul_bond h k b

@[simp] theorem smul_bond_def (b : Bond n) : h • b = h.bond b := rfl

@[simp] theorem inv_bond_bond (b : Bond n) : h⁻¹.bond (h.bond b) = b := inv_smul_smul h b

@[simp] theorem bond_inv_bond (b : Bond n) : h.bond (h⁻¹.bond b) = b := smul_inv_smul h b

end LatticeSymm

/-! ### The action on the gauge fields -/

variable {G : GaugeGroup N}

namespace LatticeSymm

variable (h : LatticeSymm n)

/-- The gauge field `hU`, with `(hU)(b) = U(hb)` ([WL], before `lem:lattice-invariance`). -/
def pullback (V : GField G n) : GField G n := fun μ x ↦ V.val (h.bond ⟨x, μ, true⟩)

/-- `(hU)(b) = U(hb)` on every bond. -/
theorem val_pullback [NeZero n] (V : GField G n) (b : Bond n) :
    (h.pullback V).val b = V.val (h.bond b) := by
  obtain ⟨x, μ, s⟩ := b
  cases s
  · have hb : (⟨x, μ, false⟩ : Bond n) = (⟨x - unit n μ, μ, true⟩ : Bond n).rev := by
      simp [Bond.rev, Bond.plus]
    rw [hb, GField.val_rev, bond_rev, GField.val_rev, GField.val_pos]
    rfl
  · rw [GField.val_pos]
    rfl

/-- `(hU)(γ) = U(hγ)` on every path ([WL], before `lem:lattice-invariance`). -/
theorem hol_pullback [NeZero n] (V : GField G n) (γ : List (Bond n)) :
    (h.pullback V).hol γ = V.hol (γ.map h.bond) := by
  simp only [GField.hol_eq_prod, List.map_map]
  congr 1
  exact List.map_congr_left fun b _ ↦ h.val_pullback V b

/-- The pull-back is a right action: `(hk)U = k(hU)`. -/
theorem pullback_mul [NeZero n] (k : LatticeSymm n) (V : GField G n) :
    (h * k).pullback V = k.pullback (h.pullback V) := by
  funext μ x
  simp only [pullback, mul_bond, val_pullback]

@[simp]
theorem pullback_one [NeZero n] (V : GField G n) : (1 : LatticeSymm n).pullback V = V := by
  funext μ x
  simp only [pullback, one_bond, GField.val_pos]

/-- The pull-back of the trivial field is trivial. -/
@[simp]
theorem pullback_trivial : h.pullback (1 : GField G n) = 1 := by
  funext μ x
  refine Subtype.ext ?_
  simp only [pullback, GField.val, GField.toConfig_one, Config.val, Pi.one_apply]
  split_ifs <;> simp

/-- The gauge field `hU` depends continuously on `U`. -/
theorem continuous_pullback : Continuous (h.pullback : GField G n → GField G n) :=
  continuous_pi fun _ ↦ continuous_pi fun _ ↦ GField.continuous_val _

end LatticeSymm

/-! ### The generators -/

namespace LatticeSymm

variable (h : LatticeSymm n)

/-- **A symmetry is a translation after a signed permutation**: `h(x) = O x + t`. -/
theorem translation_mul_signedPerm : translation h.shift * signedPerm h.perm h.sign = h := by
  ext μ
  · rfl
  · simp [sign_mul, translation]
  · simp [translation_site]

/-- **A signed permutation is a permutation after a change of signs**:
`(P x)_{σ μ} = ε_μ x_μ`. -/
theorem signedPerm_eq_mul (σ : Equiv.Perm (Fin 4)) (ε : Fin 4 → Bool) :
    (signedPerm σ ε : LatticeSymm n) = permute σ * signedPerm 1 ε := by
  ext μ
  · rfl
  · simp [sign_mul, permute]
  · simp [site_zero, permute]

/-- Adding a direction `μ` to the set of the reflected directions multiplies the change of signs
by the reflection `x_μ ↦ -x_μ`. -/
theorem signedPerm_one_insert {s : Finset (Fin 4)} {μ : Fin 4} (hμ : μ ∉ s) :
    (signedPerm 1 fun ν ↦ decide (ν ∉ insert μ s) : LatticeSymm n) =
      reflection μ 0 * signedPerm 1 fun ν ↦ decide (ν ∉ s) := by
  ext ν
  · rfl
  · rw [sign_mul]
    by_cases hν : ν = μ
    · subst hν
      simp [reflection, hμ]
    · simp [reflection, hν, Equiv.Perm.one_def]
  · simp [reflection, site_zero]

/-- **An induction principle for the symmetries**: a property which holds for `1`, the
translations, the permutations of the coordinates and the reflections `x_μ ↦ -x_μ`, and which is
closed under products, holds for every symmetry (`translation_mul_signedPerm`,
`signedPerm_eq_mul`, `signedPerm_one_insert`). -/
@[elab_as_elim]
theorem induction_on {P : LatticeSymm n → Prop} (h : LatticeSymm n) (one : P 1)
    (mul : ∀ a b, P a → P b → P (a * b)) (translation : ∀ t, P (translation t))
    (permute : ∀ σ, P (permute σ)) (reflection : ∀ μ, P (reflection μ 0)) : P h := by
  have hsigns : ∀ s : Finset (Fin 4), P (signedPerm 1 fun ν ↦ decide (ν ∉ s)) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      convert one using 1
      ext <;> simp [signedPerm]
    | insert μ s hμ ih => rw [signedPerm_one_insert hμ]; exact mul _ _ (reflection μ) ih
  have hε : h.sign = fun ν ↦ decide (ν ∉ Finset.univ.filter fun μ ↦ h.sign μ = false) := by
    funext ν
    by_cases hs : h.sign ν <;> simp [hs]
  rw [← h.translation_mul_signedPerm, signedPerm_eq_mul, hε]
  exact mul _ _ (translation _) (mul _ _ (permute _) (hsigns _))

/-- The translation by `t` moves the bonds by `t`. -/
@[simp]
theorem bond_translation (t : Site n) (b : Bond n) :
    (translation t).bond b = ⟨b.site + t, b.dir, b.pos⟩ := by
  obtain ⟨x, μ, s⟩ := b
  cases s <;> simp only [bond, translation_site] <;> rfl

/-! ### The symmetries of the finer lattices -/

variable [NeZero n] (r : ℕ)

/-- A symmetry of the lattice with `n` sites per side as a symmetry of the lattice with `r * n`
sites per side, in which the first lattice is included by `scaleSite r`. -/
def scale : LatticeSymm (r * n) := ⟨h.perm, h.sign, scaleSite r h.shift⟩

omit [NeZero n] in
/-- `h(x + k e_μ) = h(x) + k ε_μ e_{σ μ}`. -/
theorem site_add_zsmul_unit (x : Site n) (k : ℤ) (μ : Fin 4) :
    h.site (x + k • unit n μ) = h.site x + k • h.eps μ • unit n (h.perm μ) := by
  funext ν
  obtain ⟨ρ, rfl⟩ := h.perm.surjective ν
  by_cases hρ : ρ = μ
  · subst hρ; simp [unit]; ring
  · have : h.perm ρ ≠ h.perm μ := fun e ↦ hρ (h.perm.injective e)
    simp [unit, Pi.single_eq_of_ne hρ, Pi.single_eq_of_ne this]

/-- The inclusion of the coarse lattice in the fine one commutes with the symmetry. -/
theorem scale_site_scaleSite (x : Site n) :
    (h.scale r).site (scaleSite r x) = scaleSite r (h.site x) := by
  have hsite : h.site x = (fun ν ↦ h.eps (h.perm.symm ν) * x (h.perm.symm ν)) + h.shift := rfl
  rw [hsite, scaleSite_add]
  funext ν
  simp only [site, scale, Pi.add_apply, add_left_inj, eps]
  by_cases hs : h.sign (h.perm.symm ν)
  · simp [hs, scaleSite]
  · have := congrFun (scaleSite_neg r fun ν ↦ x (h.perm.symm ν)) ν
    simpa [scaleSite, hs] using this.symm

omit [NeZero n] in
@[simp]
theorem scale_one : (1 : LatticeSymm n).scale r = 1 := by
  ext μ
  · rfl
  · rfl
  · simp [scale, scaleSite]

/-- **The inclusion in the finer lattice is a homomorphism.** -/
theorem scale_mul (k : LatticeSymm n) : (h * k).scale r = h.scale r * k.scale r := by
  ext μ
  · rfl
  · rfl
  · simp only [scale, shift_mul]
    exact congrFun (h.scale_site_scaleSite r k.shift).symm μ

omit [NeZero n] in
@[simp]
theorem scale_translation (t : Site n) : (translation t).scale r = translation (scaleSite r t) :=
  rfl

omit [NeZero n] in
@[simp]
theorem scale_signedPerm (σ : Equiv.Perm (Fin 4)) (ε : Fin 4 → Bool) :
    (signedPerm σ ε : LatticeSymm n).scale r = signedPerm σ ε := by
  ext μ
  · rfl
  · rfl
  · simp [scale, scaleSite]

omit [NeZero n] in
@[simp]
theorem scale_permute (σ : Equiv.Perm (Fin 4)) :
    (permute σ : LatticeSymm n).scale r = permute σ :=
  scale_signedPerm r _ _

omit [NeZero n] in
@[simp]
theorem scale_reflection_zero (μ : Fin 4) :
    (reflection μ 0 : LatticeSymm n).scale r = reflection μ 0 := by
  rw [reflection_zero_eq_signedPerm, scale_signedPerm, reflection_zero_eq_signedPerm]

end LatticeSymm

/-! ### Transport along an equality of sizes -/

namespace LatticeSymm

variable {n' : ℕ}

/-- **A symmetry transported along an equality of sizes**: the same signed permutation and the
transported shift. -/
def cast (e : n = n') (h : LatticeSymm n) : LatticeSymm n' := ⟨h.perm, h.sign, h.shift.cast e⟩

@[simp] theorem cast_perm (e : n = n') (h : LatticeSymm n) : (h.cast e).perm = h.perm := rfl

@[simp] theorem cast_sign (e : n = n') (h : LatticeSymm n) : (h.cast e).sign = h.sign := rfl

@[simp]
theorem cast_shift (e : n = n') (h : LatticeSymm n) : (h.cast e).shift = h.shift.cast e := rfl

@[simp] theorem cast_rfl (h : LatticeSymm n) : h.cast rfl = h := rfl

/-- **The transport commutes with the action on the gauge fields.** -/
theorem cast_pullback (e : n = n') (h : LatticeSymm n) (V : GField G n) :
    (h.pullback V).cast e = (h.cast e).pullback (V.cast e) := by
  subst e
  rfl

end LatticeSymm

end WilsonLoop

end CoreLean
