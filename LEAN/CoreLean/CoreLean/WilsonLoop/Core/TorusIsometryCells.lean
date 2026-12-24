module

public import CoreLean.WilsonLoop.Core.TorusUnitDataLatticeSymm
public import CoreLean.RetainedRegularTerms

@[expose] public section

/-!
# Upstream's isometries of the torus as symmetries of the lattice of the cells

Core `def:regular-terms`(iv) quantifies over the isometries `x ↦ P x + t` of the torus which map
`T^{(j)}` onto itself (upstream's `RetainedSmallField.TorusIsometry`, acting on the configurations
by `RetainedSmallField.isometryConfig`, `(rU)(rb) = U(b)`).  Our symmetries of `T^{(j)}` are the
symmetries of the lattice of its cells (`LatticeSymm (S.cellNum j)`), lifted to the fine lattice by
`CubeGrid.liftSymm`, `x ↦ O x + L^j t`, and acting on the configurations by the pull-back
`AverageHolo.act`.  This file identifies the two, on the torus sequences of the chain.

## Main definitions

* `CoreLean.RetainedSmallField.TorusIsometry.cellSymm`: the symmetry of `T^{(p)}` of an isometry of
  the torus which maps `T^{(p)}` onto itself.

## Main statements

* `CoreLean.RetainedSmallField.TorusIsometry.liftSymm_cellSymm`: the isometry `x ↦ P x + t` is the
  lift of its symmetry of `T^{(p)}`.
* `CoreLean.RetainedSmallField.TorusIsometry.isometryConfig_cast`: **`rU` is the pull-back of `U`
  along the inverse of the lift**.
* `CoreLean.WilsonLoop.LatticeSymm.act_bond_gauge`: the pull-back of a gauge transform is the gauge
  transform of the pull-back by the transformation moved along the symmetry.
* `CoreLean.WilsonLoop.LatticeSymm.instFinite`: a lattice has finitely many symmetries.

## Implementation notes

* Upstream's convention is the forward transport `(rU)(rb) = U(b)`, ours the pull-back
  `(hU)(b) = U(hb)` ([WL] before `lem:lattice-invariance`): `rU` is the pull-back along `ĥ⁻¹`,
  `ĥ` the lift of the symmetry of `r` (`SignedPerm.config_eq_act_toLatticeSymm`).
* The translation `t` of an isometry is a site of upstream's fine lattice whose point is in
  `T^{(p)}`; it is the centre of its cell of `T^{(p)}` (`CubeGrid.centre_cubeOf_eq_self_iff`), and
  the symmetry of `T^{(p)}` translates by that cell.

## References

* Core `def:regular-terms`(iv), `def:grid-maps`(iii), `def:grids`; [WL] before `cor:symmetries`
  and `lem:lattice-invariance`.
-/

open Set

noncomputable section

namespace CoreLean

open Lattices SeqDom SequenceAverages SequenceIndex RetainedVariational RetainedSmallField
  WilsonLoop

/-! ### The isometries as symmetries of the cells -/

/-- Transporting a symmetry along an equality of sizes and back gives the symmetry. -/
@[simp]
theorem WilsonLoop.LatticeSymm.cast_symm_cast {n n' : ℕ} (e : n = n') (h : LatticeSymm n') :
    (h.cast e.symm).cast e = h := by
  subst e
  rfl

namespace RetainedSmallField.TorusIsometry

variable {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R] {D : DomainSeq S e he R} {p : ℕ}

/-- **The symmetry of `T^{(p)}` of an isometry of the torus which maps `T^{(p)}` onto itself**
(Core `def:regular-terms`(iv)): the signed permutation of the isometry, and the translation by the
cell of `T^{(p)}` whose centre is the translation `t` of the isometry. -/
def cellSymm (r : TorusIsometry D.toSeqDom p) (hp : p ≤ S.k) : LatticeSymm (S.cellNum p) :=
  ⟨r.P.σ, fun μ ↦ !r.P.neg μ, (S.cells p hp).cubeOf (r.t.cast D.size_eq_N0.symm)⟩

/-- The translation of an isometry is the centre of its cell. -/
theorem centre_cubeOf_t (r : TorusIsometry D.toSeqDom p) (hp : p ≤ S.k) :
    (S.cells p hp).centre ((S.cells p hp).cubeOf (r.t.cast D.size_eq_N0.symm)) =
      r.t.cast D.size_eq_N0.symm := by
  have h : S.emb (r.t.cast D.size_eq_N0.symm) ∈ T S.L S.k S.mT p := by
    rw [← DomainSeq.ef_eq_emb]
    exact r.t_mem
  exact CubeGrid.centre_cubeOf_eq_self_iff.2 (Scales.emb_mem_T_iff.1 h)

/-- **An isometry `x ↦ P x + t` is the lift of its symmetry of `T^{(p)}`**, read on our fine lattice
(`CubeGrid.liftSymm`, `SignedPerm.toLatticeSymm`). -/
theorem liftSymm_cellSymm (r : TorusIsometry D.toSeqDom p) (hp : p ≤ S.k) :
    (S.cells p hp).liftSymm (r.cellSymm hp) =
      (r.P.toLatticeSymm r.t).cast D.size_eq_N0.symm := by
  ext μ
  · rfl
  · rfl
  · exact congrFun (r.centre_cubeOf_t hp) μ

/-- **`rU` is the pull-back of `U` along the inverse of the lift of the symmetry of `r`** (Core
`def:regular-terms`(iv), `def:grid-maps`(iii)): for a configuration `U` of our fine lattice, read
on upstream's (`Config.cast`), `(rU)(b) = U(ĥ⁻¹ b)` with `ĥ = (S.cells p).liftSymm r.cellSymm`. -/
theorem isometryConfig_cast {N : ℕ} (r : TorusIsometry D.toSeqDom p) (hp : p ≤ S.k)
    (U : Config N S.size) :
    isometryConfig D.toSeqDom r (U.cast D.size_eq_N0) =
      (AverageHolo.act ((S.cells p hp).liftSymm (r.cellSymm hp))⁻¹.bond U).cast D.size_eq_N0 := by
  rw [Config.cast_act_bond, liftSymm_cellSymm, LatticeSymm.cast_inv, LatticeSymm.cast_symm_cast]
  exact SignedPerm.config_eq_act_toLatticeSymm r.P r.t _

end RetainedSmallField.TorusIsometry

/-! ### The pull-back of a gauge transform, and the number of the symmetries -/

namespace WilsonLoop.LatticeSymm

variable {N n : ℕ}

/-- **The pull-back of a gauge transform is the gauge transform of the pull-back** by the
transformation moved along the symmetry: `ĥ(U^u) = (ĥU)^{u ∘ h}`, `(ĥU)(b) = U(hb)`. -/
theorem act_bond_gauge [NeZero n] (h : LatticeSymm n) (U : Config N n)
    (u : Site n → (Matrix (Fin N) (Fin N) ℂ)ˣ) :
    AverageHolo.act h.bond (U.gauge u) = (AverageHolo.act h.bond U).gauge (u ∘ h.site) := by
  funext ν z
  change (U.gauge u).val (h.bond ⟨z, ν, true⟩) = _
  rw [Config.val_gauge, bond_site, bond_plus]
  rfl

/-- **A lattice has finitely many symmetries**: a symmetry is a permutation of the axes, signs
and a translation. -/
instance instFinite [NeZero n] : Finite (LatticeSymm n) :=
  Finite.of_injective (fun h : LatticeSymm n ↦ (h.perm, h.sign, h.shift)) fun h k hhk ↦ by
    simp only [Prod.mk.injEq] at hhk
    exact LatticeSymm.ext hhk.1 hhk.2.1 hhk.2.2

end WilsonLoop.LatticeSymm

end CoreLean
