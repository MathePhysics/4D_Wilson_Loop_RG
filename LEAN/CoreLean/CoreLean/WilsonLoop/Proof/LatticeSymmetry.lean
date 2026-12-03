import CoreLean.WilsonLoop.Proof.Observable

/-!
# The symmetries of the lattice

A symmetry of the lattice with `n` sites per side is a map `h(x) = O x + t` of the sites in
which `O` is a signed permutation matrix ([WL] l.197).  It acts on the bonds, on the paths, and
on the gauge fields by `(hU)(b) = U(hb)` ([WL] l.4421).

## Main definitions

* `CoreLean.WilsonLoop.LatticeSymm n`: the data `(σ, ε, t)` of the map
  `h(x)_{σ μ} = ε_μ x_μ + t_{σ μ}`.
* `CoreLean.WilsonLoop.LatticeSymm.site`, `CoreLean.WilsonLoop.LatticeSymm.bond`: the action on
  the sites and on the bonds.
* `CoreLean.WilsonLoop.GField.val`: the value of a gauge field with values in `G` on a bond, as
  an element of `G`.
* `CoreLean.WilsonLoop.LatticeSymm.pullback`: the gauge field `hU`.

## Main results

* `CoreLean.WilsonLoop.LatticeSymm.val_pullback`, `CoreLean.WilsonLoop.LatticeSymm.hol_pullback`:
  `(hU)(b) = U(hb)` on every bond and `(hU)(γ) = U(hγ)` on every path.
-/

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N n : ℕ}

/-- A symmetry `h(x) = O x + t` of the lattice with `n` sites per side, where `O` is a signed
permutation matrix: `O e_μ = ε_μ e_{σ μ}` ([WL] l.197). -/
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
`h(y)` ([WL] l.4421). -/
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

/-- The value `U(b)` of a gauge field with values in `G` on a bond, as an element of `G`. -/
def GField.val (V : GField G n) (b : Bond n) : G.carrier := ⟨V.toConfig.val b, V.val_mem b⟩

@[simp] theorem GField.coe_val (V : GField G n) (b : Bond n) :
    (V.val b : (Matrix (Fin N) (Fin N) ℂ)ˣ) = V.toConfig.val b := rfl

@[simp] theorem GField.val_pos (V : GField G n) (x : Site n) (μ : Fin 4) :
    V.val ⟨x, μ, true⟩ = V μ x := by
  ext1; simp [Config.val, GField.toConfig]

/-- `U(b⁻¹) = U(b)⁻¹`. -/
theorem GField.val_rev [NeZero n] (V : GField G n) (b : Bond n) : V.val b.rev = (V.val b)⁻¹ := by
  ext1; simp [Config.val_rev]

/-- The value of a gauge field on a bond depends continuously on the field. -/
theorem GField.continuous_val (b : Bond n) : Continuous fun V : GField G n ↦ V.val b :=
  (GField.continuous_val_toConfig b).subtype_mk _

/-- The parallel transport as the product of the values on the bonds. -/
theorem GField.hol_eq_prod (V : GField G n) (γ : List (Bond n)) :
    V.hol γ = (γ.map V.val).prod := by
  ext1
  induction γ with
  | nil => rfl
  | cons b γ ih =>
    simp only [List.map_cons, List.prod_cons, Subgroup.coe_mul, ← ih]
    rfl

namespace LatticeSymm

variable (h : LatticeSymm n)

/-- The gauge field `hU`, with `(hU)(b) = U(hb)` ([WL] l.4421). -/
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

/-- `(hU)(γ) = U(hγ)` on every path ([WL] l.4421). -/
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
