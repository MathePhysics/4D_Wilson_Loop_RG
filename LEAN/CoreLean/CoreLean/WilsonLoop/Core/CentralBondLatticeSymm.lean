module

public import CoreLean.WilsonLoop.Core.FormPullbackEquiv
public import CoreLean.WilsonLoop.Core.StepSetting

/-!
# The central bonds and the forms carried by one bond under the symmetries of the lattice

A symmetry `h` of the lattice maps a form carried by one positive bond onto a form carried by one
positive bond: `h^*_V δ_{h_* b} X = δ_b (w_b X)`, the weight `w_b` of the pull-back at `b` being
`LatticeSymm.formWeight` (`LatticeSymm.formPullback_single_imageBond`).

For a symmetry `h` of the block lattice, acting on the unit lattice as `k = h.scale L`
(`x ↦ O x + L t`), and blocks of an odd side `L`, `k` maps the central bond `b_0(c)` of a bond
`c` of the block lattice onto the central bond `b_0(h_* c)` of its image, up to orientation
(`LatticeSymm.scale_imageBond_unitCentralBond`): the blocks are centred at the sites `L y`, and
`b_0(c)` is the bond of the straight path from `L y` to `L (y + e_μ)` which crosses its middle.
Where `h` reverses the orientation of `c`, the first end `L y + ⌊L/2⌋ e_μ` of `b_0(c)` is mapped
onto the second end of `b_0(h_* c)`, since `L - ⌊L/2⌋ = ⌊L/2⌋ + 1` for odd `L`.

These are the lattice facts behind the covariance of the map `h` of Core `def:unit-average`(ii)
(`unitH_pullback`).

## Main statements

* `CoreLean.WilsonLoop.LatticeSymm.formPullback_single_imageBond`: the pull-back of a form carried
  by one bond.
* `CoreLean.WilsonLoop.LatticeSymm.scale_imageBond_unitCentralBond`: `k_* b_0(c) = b_0(h_* c)`.

## References

* Core `def:grid-maps`(iii), `def:step-setting`(ii), `def:unit-average`(ii),
  `lem:permuted-grid-maps`.
-/

@[expose] public section

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

namespace LatticeSymm

/-- **The pull-back of a form carried by one bond is carried by one bond**:
`h^*_V δ_{h_* b} X = δ_b (w_b X)`, with the weight `w_b` of the pull-back at `b`
(`LatticeSymm.formWeight`; Core `def:grid-maps`(iii)). -/
theorem formPullback_single_imageBond {n : ℕ} (h : LatticeSymm n) (V : Config N n)
    (b : Fin 4 × Site n) (X : Mat) :
    h.formPullback V (Form1.single (h.imageBond b) X) = Form1.single b (h.formWeight V b X) := by
  funext σ w
  rw [h.formPullback_apply_eq_formWeight V _ (σ, w)]
  have hne : h.imageBond (σ, w) = h.imageBond b ↔ (σ, w) = b := h.bondPerm.injective.eq_iff
  simp only [Form1.single_apply, Prod.mk.eta, hne]
  split_ifs with hb
  · rw [hb]
  · exact map_zero _

/-- **A symmetry of the block lattice maps the central bonds onto the central bonds** (Core
`def:step-setting`(ii)): for blocks of an odd side `L`, `k = h.scale L` maps the central bond
`b_0(c)` onto `b_0(h_* c)`, up to orientation. -/
theorem scale_imageBond_unitCentralBond {m L : ℕ} [NeZero m] (h : LatticeSymm m) (hL : Odd L)
    (c : Fin 4 × Site m) :
    (h.scale L).imageBond (unitCentralBond L c) = unitCentralBond L (h.imageBond c) := by
  obtain ⟨μ, y⟩ := c
  obtain ⟨q, rfl⟩ := hL
  have hq : (2 * q + 1) / 2 = q := by omega
  have hc : ∀ ν (z : Site m), unitCentralBond (2 * q + 1) (ν, z) =
      (ν, scaleSite (2 * q + 1) z + (q : ℤ) • unit _ ν) := fun ν z ↦ by
    simp only [unitCentralBond, hq, natCast_zsmul]
    rfl
  have hk : (h.scale (2 * q + 1)).sign = h.sign := rfl
  have hp : (h.scale (2 * q + 1)).perm = h.perm := rfl
  have hk' : ∀ z t, (h.scale (2 * q + 1)).site (scaleSite (2 * q + 1) z + t • unit _ μ) =
      scaleSite (2 * q + 1) (h.site z) + t • (h.scale (2 * q + 1)).eps μ • unit _ (h.perm μ) :=
    fun z t ↦ by rw [site_add_zsmul_unit, scale_site_scaleSite, hp]
  cases hs : h.sign μ
  · have e : scaleSite (2 * q + 1) y + (q : ℤ) • unit _ μ + unit _ μ =
        scaleSite (2 * q + 1) y + ((q : ℤ) + 1) • unit _ μ := by
      rw [add_smul, one_smul, add_assoc]
    simp only [hc, imageBond, hk, hs, hp, Bool.false_eq_true, ↓reduceIte, e, hk', site_add_unit,
      eps, scaleSite_add, neg_one_smul, scaleSite_neg, scaleSite_unit, Prod.mk.injEq, true_and]
    rw [add_assoc, ← natCast_zsmul, ← neg_smul, smul_neg, ← neg_smul, ← add_smul]
    congr 2
    push_cast
    ring
  · simp only [hc, imageBond, hk, hs, hp, ↓reduceIte, hk', eps, one_smul]

end LatticeSymm

end WilsonLoop

end CoreLean
