import CoreLean.WilsonLoop.Proof.Observable
import Mathlib.Algebra.Group.Action.Pointwise.Finset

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
* `CoreLean.WilsonLoop.LatticeSymm.translation t`: the translation `x ↦ x + t`.
* `CoreLean.WilsonLoop.LatticeSymm.pullback`: the gauge field `hU`, in terms of the values
  `CoreLean.WilsonLoop.GField.val` of `CoreLean.WilsonLoop.Lattice.GField`.

## Main results

* `CoreLean.WilsonLoop.LatticeSymm.val_pullback`, `CoreLean.WilsonLoop.LatticeSymm.hol_pullback`:
  `(hU)(b) = U(hb)` on every bond and `(hU)(γ) = U(hγ)` on every path.
-/

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N n : ℕ}

/-- A symmetry `h(x) = O x + t` of the lattice with `n` sites per side, where `O` is a signed
permutation matrix: `O e_μ = ε_μ e_{σ μ}` ([WL], before `cor:symmetries`). -/
structure LatticeSymm (n : ℕ) where
  /-- The permutation `σ` of the axes. -/
  perm : Equiv.Perm (Fin 4)
  /-- `sign μ` says whether `ε_μ = 1`; otherwise `ε_μ = -1`. -/
  sign : Fin 4 → Bool
  /-- The translation vector `t`. -/
  shift : Site n

namespace LatticeSymm

variable (h : LatticeSymm n)

/-- The sign `ε_μ = ± 1`, as an element of `ℤ / n ℤ`. -/
def eps (μ : Fin 4) : ZMod n := if h.sign μ then 1 else -1

@[simp] theorem eps_mul_eps (μ : Fin 4) : h.eps μ * h.eps μ = 1 := by
  unfold eps; split_ifs <;> simp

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

/-- The gauge field `hU` depends continuously on `U`. -/
theorem continuous_pullback : Continuous (h.pullback : GField G n → GField G n) :=
  continuous_pi fun _ ↦ continuous_pi fun _ ↦ GField.continuous_val _

end LatticeSymm

end WilsonLoop

end CoreLean
