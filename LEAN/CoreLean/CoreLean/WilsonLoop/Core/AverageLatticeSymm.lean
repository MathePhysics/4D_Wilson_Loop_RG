module

public import CoreLean.WilsonLoop.Core.AverageLatticeSymmComplex

@[expose] public section

/-!
# The symmetry of the average: `lem:average`(iv)

The average `M` of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`, `def:average`;
`Config.blockAverage`, `WilsonLoop.blockAverage`) commutes with the symmetries of the lattice:
`M(θU) = θ M(U)` for the translations by the points of the coarse lattice, the reflections
`x_μ ↦ -x_μ` and the permutations of the coordinates (`lem:average`(iv)).  In the convention of
`LatticeSymm.pullback`, `(hU)(b) = U(hb)`, this is `M(ĥU) = h M(U)` for every symmetry `h` of the
coarse lattice, `ĥ = h.scale L` the same symmetry of the fine lattice (`x ↦ O x + L t`).
Iterated, the average `M^j` of the order `j` of the fine lattice commutes with the lifts to the fine
lattice of the symmetries of `T^{(j)}` (`fieldAverage_pullback`), and so with those of `T^{(p)}`
for every `p ≥ j` (`CubeGrid.refineSymm`).

The symmetry holds at every configuration with values in `GL(N, ℂ)` at which the ball
`‖W - 1‖ ≤ r_G` and the logarithm behave under the reversal at the loops
(`Config.blockAverage_act_scale`, `Core/AverageLatticeSymmComplex.lean`: upstream's generators
`AverageHolo.avgG_translate`, `avgG_perm`, `avgG_refl` extended by `LatticeSymm.induction_on`,
with `lem:average`(i) at the reflection in the direction of the bond).  The gauge fields with
values in `G` are such configurations (`Config.avgLoopsRevIn_of_isGField`: `Average.inBall_inv`,
`Average.logU_inv_of_mem`), and this file states the symmetry for them, for the iterated averages
and for the averages of the fine lattice.

Upstream has a parallel development for the signed permutations composed with translations,
`RetainedSmallField.SignedPerm` (`RetainedRegularTerms.lean`), with the averages of its
configurations in `UnitLatticeIVIso.lean` (`RetainedSmallField.SignedPerm.config_decomp`,
`avgG_config`, `Mcfg_config`, `Mpow_config`); a bridge between the two is owed.

## Main definitions

* `CoreLean.WilsonLoop.LatticeSymm.scalePow h L k`: a symmetry of a lattice as a symmetry of the
  lattice `k` steps finer, `x ↦ O x + L^k t`.

## Main statements

* `CoreLean.AverageHolo.avgZ_inBall_neg`: `lem:average`(i) for the average of `def:average` at a
  gauge field with values in `G`.
* `CoreLean.WilsonLoop.GField.toConfig_pullback`: the pull-back of the gauge fields is upstream's
  action `AverageHolo.act`.
* `CoreLean.WilsonLoop.blockAverage_pullback`: **`lem:average`(iv)**, `M(ĥV) = h M(V)` for every
  symmetry `h` of the coarse lattice and every gauge field `V` with values in `G`.
* `CoreLean.WilsonLoop.averagePow_pullback`: the same for the iterated average `M^k`.
* `CoreLean.WilsonLoop.fieldAverage_pullback`, `fieldAverage_pullback_refineSymm`: the averages
  `M^j` of the fine lattice commute with the lifts of the symmetries of `T^{(j)}`, and with those
  of the symmetries of `T^{(p)}`, `j ≤ p`, acting on `T^{(j)}` by `CubeGrid.refineSymm`.

## Implementation notes

* **Conventions.**  Upstream's actions are push-forwards, `(θU)(b) = U(θ⁻¹b)`, the Core's
  convention in `lem:average`(iv); `LatticeSymm.pullback` is the pull-back `(hU)(b) = U(hb)`, the
  push-forward along `h⁻¹`.  The statements are equivalent, the symmetries forming a group.
* **The values in `G`.**  The source's `M` is a map on the oriented bonds, where (iv) holds for
  every complex configuration (upstream's `AverageHolo.avgG_translate`, `avgG_perm`, `avgG_refl`).
  `Config.blockAverage` stores the positive bonds only, the negative ones being the inverses, and
  for it (iv) for every `h` is equivalent to `lem:average`(i) at the configuration.  That holds at
  the unitary configurations and near those whose loops lie strictly inside the ball
  (`Config.AvgLoopsRevIn`, `Core/AverageLatticeSymmComplex.lean`); the statements here are for the
  gauge fields with values in `G`, which is what the construction uses.
* **Any `L`.**  The blocks of `Config.blockAverage` have the offsets `[-L/2, L/2]⁴` for every `L`,
  which the reflections preserve, so the statements hold for every `L`, not only for odd `L`.

## References

* Core `def:average`, `lem:average`(i), (iv) and their proofs; [WL], the paragraph before
  `cor:symmetries`.
-/

open Matrix

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

namespace AverageHolo

open LatticePaths LatticeKappa

variable {n : ℕ} {ι : Type*} [Fintype ι] {P : ι → Type*} [∀ x, Fintype (P x)]

/-- **`lem:average`(i) for the average of the Core at a gauge field**: for a configuration with
values in `G` the average with the ball `‖W - 1‖ ≤ r_G` and the logarithm series at the bond
`(y + Le_κ, y)` of length `-L` is the inverse of the average at `(y, y + Le_κ)`.  The loops are
unitary, so the ball and the logarithm behave under `W ↦ k⁻¹W⁻¹k` as `avgZ_neg_of_loop` asks
(`Average.reversibleLoop_of_mem`, `avgZ_neg_of_loopsWith`). -/
theorem avgZ_inBall_neg [NeZero n] {G : GaugeGroup N} {r : ℝ} (hr : G.IsLogRadius r)
    {V : Config N n} (hV : IsGField G V) (y : Site n) (κ : Fin 4) (L : ℤ) (off : ι → Fin 4 → ℤ)
    (ord : ∀ x, P x → List (Fin 4)) :
    avgZ (Average.InBall r) Average.logU V (ofs y (Pi.single κ L)) κ (-L) off ord =
      (avgZ (Average.InBall r) Average.logU V y κ L off ord)⁻¹ :=
  avgZ_neg_of_loopsWith fun _ _ _ ↦
    Average.reversibleLoop_of_mem hr (hV.hol_mem _) (hV.hol_mem _)

end AverageHolo

namespace WilsonLoop

variable {n : ℕ}

namespace LatticeSymm

/-! ### The symmetries of the lattices `k` steps finer -/

variable (h : LatticeSymm n) (L : ℕ)

/-- **A symmetry of a lattice as a symmetry of the lattice `k` steps finer**, `x ↦ O x + L^k t`
(`scale` iterated): the lattice is included in the finer one by `coarseIncl`. -/
def scalePow : (k : ℕ) → LatticeSymm (fineSize L n k)
  | 0 => h
  | k + 1 => (scalePow k).scale L

@[simp] theorem scalePow_zero : h.scalePow L 0 = h := rfl

theorem scalePow_succ (k : ℕ) : h.scalePow L (k + 1) = (h.scalePow L k).scale L := rfl

@[simp]
theorem scalePow_perm (k : ℕ) : (h.scalePow L k).perm = h.perm := by
  induction k with
  | zero => rfl
  | succ k ih => exact ih

@[simp]
theorem scalePow_sign (k : ℕ) : (h.scalePow L k).sign = h.sign := by
  induction k with
  | zero => rfl
  | succ k ih => exact ih

/-- The shift of the symmetry of the finer lattice is the included shift, `L^k t`. -/
theorem scalePow_shift (k : ℕ) : (h.scalePow L k).shift = coarseIncl L k h.shift := by
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg (scaleSite L) ih

end LatticeSymm

/-! ### The pull-back and upstream's action -/

namespace GField

variable {G : GaugeGroup N}

/-- **The pull-back of the gauge fields is upstream's action `AverageHolo.act`** along the action
on the bonds. -/
theorem toConfig_pullback (h : LatticeSymm n) (V : GField G n) :
    (h.pullback V).toConfig = AverageHolo.act h.bond V.toConfig :=
  rfl

end GField

/-! ### `lem:average`(iv) -/

section Average

open AverageHolo

variable (G : GaugeGroup N) [CompactSpace G.carrier] {r : ℝ} (hr : G.IsLogRadius r) (L : ℕ)
  [NeZero n] [NeZero (L * n)]

/-- **`lem:average`(iv)**: the average commutes with the symmetries of the lattice,
`M(ĥV) = h M(V)` for every symmetry `h` of the coarse lattice, `ĥ = h.scale L` the same symmetry
of the fine lattice, and every gauge field `V` with values in `G`, for every `L` (the blocks
`[-L/2, L/2]⁴` are symmetric).  In the Core's convention `(θU)(b) = U(θ⁻¹b)` this is
`M(θU) = θ M(U)`.  The case of the gauge fields (`Config.avgLoopsRevIn_of_isGField`) of the
statement for the complex configurations, `Config.blockAverage_act_scale`.
Upstream's `RetainedSmallField.SignedPerm.avgG_config` is a parallel statement for its signed
permutations composed with translations. -/
theorem blockAverage_pullback (h : LatticeSymm n) (V : GField G (L * n)) :
    blockAverage G hr L ((h.scale L).pullback V) = h.pullback (blockAverage G hr L V) :=
  GField.toConfig_injective <|
    Config.blockAverage_act_scale (Config.avgLoopsRevIn_of_isGField hr V.isGField_toConfig) h

end Average

section Iterate

variable (G : GaugeGroup N) [CompactSpace G.carrier] {r : ℝ} (hr : G.IsLogRadius r) (L : ℕ)
  [NeZero L] [NeZero n]

/-- **`lem:average`(iv) iterated**: the average `M^k` commutes with the symmetries,
`M^k(ĥV) = h M^k(V)` with `ĥ = h.scalePow L k`, `x ↦ O x + L^k t`, the same symmetry of the
lattice `k` steps finer (`blockAverage_pullback`). -/
theorem averagePow_pullback (k : ℕ) (h : LatticeSymm n) (V : GField G (fineSize L n k)) :
    averagePow G hr L k ((h.scalePow L k).pullback V) = h.pullback (averagePow G hr L k V) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [averagePow_succ, averagePow_succ, ← ih]
    exact congrArg _ (blockAverage_pullback G hr L _ V)

end Iterate

section Scales

variable {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} (S : Scales) (hr : G.IsLogRadius r)

/-- The lift of a symmetry of `T^{(j)}` to the fine lattice, read on the lattice `j` steps finer
than `T^{(j)}`, is the symmetry `x ↦ O x + L^j t` of that lattice (Core `def:lattices`: the points
of `T^{(j)}` are the fine sites with coordinates in `L^j ℤ`). -/
theorem Scales.cast_liftSymm_cells {j : ℕ} (hj : j ≤ S.k) (h : LatticeSymm (S.cellNum j)) :
    ((S.cells j hj).liftSymm h).cast (S.fineSize_cellNum (by omega)) = h.scalePow S.L j := by
  ext μ
  · simp only [LatticeSymm.cast_perm, LatticeSymm.scalePow_perm]
    rfl
  · simp only [LatticeSymm.cast_sign, LatticeSymm.scalePow_sign]
    rfl
  · rw [LatticeSymm.cast_shift, LatticeSymm.scalePow_shift, coarseIncl_apply]
    change Site.cast _ (fun σ ↦ ((S.L ^ j * (h.shift σ).val : ℕ) : ZMod S.size)) μ = _
    rw [Site.cast_natCast]

/-- **`lem:average`(iv) for the averages of the fine lattice**: `M^j(ĥV) = h M^j(V)` for every
symmetry `h` of `T^{(j)}`, `ĥ = (S.cells j).liftSymm h` its lift `x ↦ O x + L^j t` to the fine
lattice, and every gauge field `V` with values in `G`. -/
theorem fieldAverage_pullback {j : ℕ} (hj : j ≤ S.k) (h : LatticeSymm (S.cellNum j))
    (V : GField G S.size) :
    fieldAverage S hr j hj (((S.cells j hj).liftSymm h).pullback V) =
      h.pullback (fieldAverage S hr j hj V) := by
  unfold fieldAverage
  rw [LatticeSymm.cast_pullback, Scales.cast_liftSymm_cells, averagePow_pullback]

/-- **The averages `M^j` commute with the symmetries of the coarser lattices** (Core
`lem:average`(iv) for the averages of all orders): for `j ≤ p`, a symmetry `h` of `T^{(p)}`,
lifted to the fine lattice as `x ↦ O x + L^p t`, acts on `T^{(j)}` by `CubeGrid.refineSymm`, and
`M^j(ĥV) = h_j M^j(V)`.  This is the form in which the step `n + 1` uses it, with `p = n + 1` and
`j = n, n + 1`. -/
theorem fieldAverage_pullback_refineSymm {j p : ℕ} (hjp : j ≤ p) (hp : p ≤ S.k)
    (h : LatticeSymm (S.cellNum p)) (V : GField G S.size) :
    fieldAverage S hr j (hjp.trans hp) (((S.cells p hp).liftSymm h).pullback V) =
      (CubeGrid.refineSymm (S.cells j (hjp.trans hp)) (S.cells p hp) h).pullback
        (fieldAverage S hr j (hjp.trans hp) V) := by
  have e := CubeGrid.liftSymm_refineSymm (g := S.cells j (hjp.trans hp)) (G := S.cells p hp) h
    (pow_dvd_pow S.L hjp)
  exact (congrArg (fun k ↦ fieldAverage S hr j _ (k.pullback V)) e.symm).trans
    (fieldAverage_pullback S hr _ _ V)

end Scales

end WilsonLoop

end CoreLean
