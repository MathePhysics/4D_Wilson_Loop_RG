module

public import CoreLean.WilsonLoop.Core.ComplexAverage
public import CoreLean.WilsonLoop.Core.LayerCubes

/-!
# The covariance of the averages of a configuration with values in `GL_N(ℂ)`

`lem:average`(iii) of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`) for configurations with
values in `GL_N(ℂ)`: `M^n(𝐔^u) = M^n(𝐔)^{u_n}` with `u_n(y) = u(y)` at the point `y` of `T^{(n)}`,
read as a point of the fine lattice, the centre of its cell.  For gauge fields this is
`CoreLean.WilsonLoop.fieldAverage_gauge`.

## Main statements

* `CoreLean.WilsonLoop.Scales.ups_cast`: upstream's inclusion `SFCov.ups` of `T^{(n)}` in the fine
  lattice is the centre of the cell.
* `CoreLean.WilsonLoop.Scales.complexAverage_gauge`: the covariance;
  `CoreLean.WilsonLoop.Scales.complexAverage_eq_of_gauge_eq`: the average in a gauge.

## References

* Core, `lem:average`(iii).
-/

@[expose] public section

open CoreLean.MultiscaleAverages

noncomputable section

namespace CoreLean.WilsonLoop.Scales

variable {N : ℕ} {S : Scales} {n : ℕ}

local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- **The point of the fine lattice of a point of `T^{(n)}`**, upstream's `SFCov.ups`, is the centre
of its cell. -/
theorem ups_cast (hn : n ≤ S.k) (y : Site (S.cellNum n)) :
    SFCov.ups S.blockRadius S.mT S.k n (y.cast (cellNum_eq_nn hn)) =
      ((S.cells n hn).centre y).cast S.size_eq_nn := by
  have key : ∀ (j : ℕ), j ≤ S.k → ∀ (y : Site (nn S.blockRadius S.mT S.k j)) (i : Fin 4),
      (SFCov.ups S.blockRadius S.mT S.k j y i).val = S.L ^ j * (y i).val := by
    intro j
    induction j with
    | zero => intro _ y i; simp [SFCov.ups]
    | succ j ih =>
      intro hj y i
      have hy : S.L * (y i).val < nn S.blockRadius S.mT S.k j := by
        rw [nn_succ _ _ _ _ hj, ← S.L_eq_two_mul_blockRadius_add_one]
        exact Nat.mul_lt_mul_of_pos_left (ZMod.val_lt _) S.L_pos
      have hu : (up S.blockRadius S.mT S.k j y i).val = S.L * (y i).val := by
        rw [up, ← S.L_eq_two_mul_blockRadius_add_one, ZMod.val_natCast, Nat.mod_eq_of_lt hy]
      change (SFCov.ups _ _ _ j (up S.blockRadius S.mT S.k j y) i).val = _
      rw [ih (by omega), hu, pow_succ, Nat.mul_assoc]
  funext i
  apply ZMod.val_injective
  rw [key n hn, S.centre_cells_eq_cast_scaleSite hn, Site.val_cast_apply, Site.val_cast_apply,
    Site.val_cast_apply]
  exact ((ZMod.val_natCast _ _).trans (Nat.mod_eq_of_lt
    (Nat.mul_lt_mul_of_pos_left (ZMod.val_lt _) (pow_pos S.L_pos n)))).symm

/-- **The covariance of the averages** (Core, `lem:average`(iii)) for a configuration with values in
`GL_N(ℂ)`. -/
theorem complexAverage_gauge (hn : n ≤ S.k) (U : Config N S.size) (u : Site S.size → GLN) :
    S.complexAverage n hn (U.gauge u) =
      (S.complexAverage n hn U).gauge fun y ↦ u ((S.cells n hn).centre y) := by
  funext μ y
  have hy : SFCov.ups S.blockRadius S.mT S.k n
      (y.cast (cellNum_eq_nn hn) + unit _ μ) =
        ((S.cells n hn).centre (y + unit _ μ)).cast S.size_eq_nn := by
    exact (congrArg _ (Site.cast_add_unit (cellNum_eq_nn hn) y μ).symm).trans (ups_cast hn _)
  have h := congrFun₂ (SFCov.Mpow_gauge S.blockRadius S.mT S.k (U.cast S.size_eq_nn)
    (fun x ↦ u (x.cast S.size_eq_nn.symm)) n hn) μ (y.cast (cellNum_eq_nn hn))
  rw [complexAverage, Config.cast_gauge]
  refine h.trans ?_
  simp only [Config.gauge, Function.comp_apply, ups_cast hn, hy, Site.cast_cast, Site.cast_rfl]
  rfl

/-- **The average of a configuration in a gauge** (Core, `lem:average`(iii)): if `W^v = F` on the
blocks of a bond `c` of `T^{(n)}`, then `M^n(W)(c) = v(c₋)⁻¹M^n(F)(c)v(c₊)`. -/
theorem complexAverage_eq_of_gauge_eq {hn : n ≤ S.k} {b : Fin 4 × Site (S.cellNum n)}
    {W F : Config N S.size} {v : Site S.size → GLN}
    (h : EqOnBondsIn (S.bondCells hn b) (W.gauge v) F) :
    S.complexAverage n hn W b.1 b.2 = (v ((S.cells n hn).centre b.2))⁻¹ *
      S.complexAverage n hn F b.1 b.2 * v ((S.cells n hn).centre (b.2 + unit _ b.1)) := by
  rw [← complexAverage_congr h, complexAverage_gauge]
  exact (fun x y z ↦ by group : ∀ x y z : GLN, y = x⁻¹ * (x * y * z⁻¹) * z) _ _ _

end CoreLean.WilsonLoop.Scales
