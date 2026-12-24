module

public import CoreLean.WilsonLoop.Core.BoxBackground
public import CoreLean.WilsonLoop.Core.LatticeSymmLinearPart
public import CoreLean.WilsonLoop.Core.StageTests
public import CoreLean.WilsonLoop.ForMathlib.MeasureTheory.BorelGraph
public import CoreLean.WilsonLoop.Lattice.ShellTree

@[expose] public section

/-!
# The fluctuation field of the box

After the stages of the operation `𝐑` of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`,
`sec:preparatory`) the field of a small and old component `X` is, in the box `Λ_X`, the field
`V^{(N)}` on the bonds `𝐁^{(N)}` of the layers of the last sequence.  The Core compares it there
with the averages of the configuration `U^r_0` of `def:box-background`: in the gauge in which the
two agree on a tree `T^r_0`, the logarithm `B'` of their quotient is the fluctuation field of the
box, and `χ'` tests that it is small.  This file defines these objects.

## The definitions of the Core (`def:box-fluctuation`(i)–(iv))

`P_0 := Λ_X`, `P_q := Z''_{n-q+1}` for `1 ≤ q ≤ N`, and `P_{N+1} := W_h^{∼1}`, so that
`P_q \ P_{q+1}` carries the layer at scale `n - q` of `𝐁^{(N)}`.

* (i) `𝐁₀` is the set of the bonds of the layers of `𝐁^{(N)}` with an end in `Λ°_X` and no end in
  `P_{N+1}`; `V₀` is the field on `𝐁₀` which on a bond `c` of the layer `i` equals
  `M^i(U^♮_0)(c)`, `U^♮_0 = (U^r_0)^{u₀}`; `V' := V^{(N)} V₀⁻¹` and `B' := (1/i) log V'` on `𝐁₀`.
* (ii) the tree of `(P, P')` for boxes `P ⊃ P'` of points of a lattice
  (`CoreLean.WilsonLoop.shellTree`, `Lattice/ShellTree.lean`).
* (iii) `T^r_0` is the union, over `q ∈ [N]₀`, of the tree of `(P_q, P_{q+1})` in the lattice of
  the layer of `P_q \ P_{q+1}`, of the bond of the lattice `T^{(n)}` which joins the root of the
  tree of `(P_0, P_1)` to the point obtained from it by lowering the coordinate `0`, and, for
  `1 ≤ q ≤ N`, of the bond `e_q` of the layer at scale `n - q + 1` in the direction `0` whose end
  in `P_q` is the first point of `T^{(n-q+1)}` in `P_q`, all in the coordinates which `r` carries
  to the standard ones.
* (iv) `χ'` is the characteristic function of `{‖B'(b)‖ < δ'_n for all b ∈ 𝐁₀}`, for the field
  `V^{(N)}` in the gauge in which `V' = 1` on `T^r_0`.

## Main definitions

* `CoreLean.WilsonLoop.Label.boxShell`, `.boxPoints`, `.boxVertices`: the sets `P_q`, the points
  of `T^{(i)}` in `P_q`, and the points of the layers in `P_0 \ P_{N+1}`.
* `CoreLean.WilsonLoop.Label.IsSmallOld.boxBonds`: the bonds of `𝐁₀` of each scale.
* `CoreLean.WilsonLoop.Label.boxTree`: the bonds of `T^r_0` of each scale, for a signed
  permutation `R` of the axes.
* `CoreLean.WilsonLoop.Label.IsBoxTreeGauge`, `.boxTreeGauge`, `.boxGaugedData`: the gauge of
  (iv), and the data in this gauge.
* `CoreLean.WilsonLoop.Label.boxFluctuation`: the field `B'`.
* `CoreLean.WilsonLoop.Label.IsSmallOld.boxFluctuationTest`: the function `χ'`.

## Main results

* `CoreLean.WilsonLoop.Label.IsSmallOld.boxShell_succ_subset`: the sets `P_q` decrease.
* `CoreLean.WilsonLoop.Label.exists_mem_bondEnds_of_mem_boxTree`: a bond of `T^r_0` of the scale
  `i` has an end in `P_{n-i}` or `P_{n-i+1}`.
* `CoreLean.WilsonLoop.Label.boxTreeGaugeOfUnique_eq_of_forall_iff`,
  `CoreLean.WilsonLoop.Label.boxGaugedData_congr`,
  `CoreLean.WilsonLoop.Label.IsSmallOld.boxFluctuationTest_congr`: the gauge of (iv) and `χ'` read
  the reference data only on `T^r_0` and `𝐁₀`, whether or not the gauge is unique.
* `CoreLean.WilsonLoop.Label.IsSmallOld.existsUnique_isBoxTreeGauge` (**`sorry`**): the gauge of
  (iv) exists and is unique if `Λ_X` does not wrap around the torus, the remark after
  `def:box-fluctuation` that `T^r_0` is a spanning tree of the points of the layers in
  `P_0 \ P_{N+1}`; with it, `CoreLean.WilsonLoop.Label.IsSmallOld.isBoxTreeGauge_boxTreeGauge`:
  `boxTreeGauge` is this gauge.
* `CoreLean.WilsonLoop.Label.measurable_boxTreeGauge`, `.measurable_boxGaugedData`,
  `CoreLean.WilsonLoop.Label.IsSmallOld.measurable_boxFluctuationTest`: the gauge, the data in
  this gauge and `χ'` are Borel functions of the reference data and of the data, with no
  hypothesis.
* `CoreLean.WilsonLoop.Label.boxGaugedData_gauge_reference`,
  `CoreLean.WilsonLoop.Label.IsSmallOld.boxFluctuationTest_gauge_reference`: a gauge transformation
  of the reference data at the points of the layers conjugates `V'`, and does not change `χ'`.
* `CoreLean.WilsonLoop.Label.IsSmallOld.centre_mem_boxVertices_of_mem`: the ends in
  `Λ_X` of the bonds of `T^r_0` and `𝐁₀` are points of the layers; with it,
  `IsSmallOld.boxFluctuationTest_gauge_reference_of_treatedBox` and
  `IsSmallOld.boxFluctuationTest_averages_gauge`: `χ'` does not change under the gauge
  transformations trivial off `Λ_X`, the class of `u₀`.

## Implementation notes

* **The reference data and `u₀`.**  The objects are functions of the data `W = V^{(N)}` and of
  reference data `W₀`, of which only the values on `T^r_0` and `𝐁₀` are read
  (`IsSmallOld.boxFluctuationTest_congr`); the Core's are `W₀ = (M^i(U^♮_0))_i`.  The gauge
  transformation `u₀` of `prop:box-background`(iv) is not formalised: `χ'` does not change when
  the field is transformed by a gauge transformation trivial off `Λ_X` before the averages are
  taken (`IsSmallOld.boxFluctuationTest_averages_gauge`), so that it can be formed with
  `W₀ = (M^i(U^r_0))_i` (`Data.averages`).
* **The gauge of (iv)** is defined by its characterisation (`IsBoxTreeGauge`): the transformation
  which is trivial off the points of the layers in `P_0 \ P_{N+1}` and after which the data equal
  the reference data on `T^r_0`; where it is not unique the junk value is `1`.  It exists and is
  unique because `T^r_0` is a spanning tree of these points, with its root outside `Λ_X`
  (`existsUnique_isBoxTreeGauge`).  `boxTreeGauge` is its measurable form (`measurableOrConst`, as
  for `measurableAxialMinimiser`): a Borel function with no hypothesis, and the gauge of (iv)
  where the latter exists and is unique for all data (`isBoxTreeGauge_boxTreeGauge`).
* **No wrapping.**  That `T^r_0` is a spanning tree needs that `Λ_X` does not wrap around the
  torus (`Cubes.InShortBox`), which the Core assumes implicitly (ledger #481); the statements
  which rest on it take this hypothesis.  It follows from the convention of `box_general` and
  `box_background` (`IsSmallOld.inShortBox_treatedBox`).
* **The isometry `r`.**  `def:r-operation` does not say which isometry `r` forms `T^r_0` and
  `U^r_0`; here it is a parameter, a signed permutation `R : SignedPerm (Fin 4)` of the axes, which
  acts on the lattices of all the scales (`LatticeSymm.ofSignedPerm`); `BoxBackgroundProperty`
  takes it as the pair `(σ, η)` of `LatticeSymm.signedPerm`, and
  `LatticeSymm.ofSignedPerm_linearPart_signedPerm` joins the two.
* **The logarithm** is the series `CoreLean.LogM` (`bondLog`), which is the logarithm of the Core
  for `‖V'(b) - 1‖ < 1`; `χ'` is `1` where `‖V'(b) - 1‖ < 1` and `‖B'(b)‖ < δ'_n` on `𝐁₀`.  For
  unitary `V'(b)` and `δ'_n ≤ π/3` this is the Core's condition with the principal logarithm of
  `def:logarithm`, since then `‖B'(b)‖ < δ'_n` gives `‖V'(b) - 1‖ ≤ 2 sin(δ'_n/2) < 1`; this is
  not proved here.
* **Scales.**  The bonds of a lattice `T^{(i)}` are indexed by the scale `i ≤ k`; the shell
  `P_q \ P_{q+1}` carries the scale `i = n - q`, `h ≤ i ≤ n`.

## References

* Core, `def:box-fluctuation`(i)–(iv) and the remark after it, `def:box-background`,
  `prop:box-background`(iv), `def:reduced-regions`, `def:successive-sequences`, `def:logarithm`.
-/

open MeasureTheory Finset

open scoped ENNReal NNReal Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

namespace Label

variable {C : CubeSystem} {n : ℕ} (ℓ : Label C n) (P : OperationParams)
  (X : Finset (C.pi n ℓ.ord_le).Idx)

/-! ### The shells of the box -/

/-- **The sets `P_q`** (Core, `def:box-fluctuation`): `P_0 = Λ_X`, `P_q = Z''_{n-q+1}` for
`1 ≤ q ≤ N`, and `P_q = W_h^{∼1}` (operations of `𝗋_{h+1}`) for `q > N`. -/
def boxShell (q : ℕ) : Finset (Site C.size) :=
  if q = 0 then ℓ.treatedBox P X
  else if q ≤ P.depth then ℓ.reducedRegion P X (n - q + 1)
  else ℓ.oldNbhd X (P.oldOrder n) 1

/-- `P_0 = Λ_X`. -/
@[simp]
theorem boxShell_zero : ℓ.boxShell P X 0 = ℓ.treatedBox P X := by
  simp [boxShell]

variable {P} in
/-- `P_q = Z''_{n-q+1}` for `1 ≤ q ≤ N`. -/
theorem boxShell_of_pos_of_le {q : ℕ} (hq : 0 < q) (hqN : q ≤ P.depth) :
    ℓ.boxShell P X q = ℓ.reducedRegion P X (n - q + 1) := by
  simp [boxShell, hq.ne', hqN]

variable {P} in
/-- `P_q = W_h^{∼1}` for `q > N`. -/
theorem boxShell_of_depth_lt {q : ℕ} (hq : P.depth < q) :
    ℓ.boxShell P X q = ℓ.oldNbhd X (P.oldOrder n) 1 := by
  have h0 : q ≠ 0 := by omega
  simp [boxShell, h0, hq.not_ge]

/-- **The points of the lattice `T^{(i)}` in `P_q`** (Core, `def:box-fluctuation`). -/
def boxPoints (i : ℕ) (hi : i ≤ C.k) (q : ℕ) : Finset (Site (C.cellNum i)) :=
  (C.cells i hi).pointsIn (ℓ.boxShell P X q)

variable {ℓ P X} in
/-- The points of `T^{(i)}` in `P_q` are those whose centre lies in `P_q`. -/
@[simp]
theorem mem_boxPoints {i : ℕ} {hi : i ≤ C.k} {q : ℕ} {y : Site (C.cellNum i)} :
    y ∈ ℓ.boxPoints P X i hi q ↔ (C.cells i hi).centre y ∈ ℓ.boxShell P X q :=
  CubeGrid.mem_pointsIn

namespace IsSmallOld

variable {ℓ P X} (hX : ℓ.IsSmallOld P X)

include hX in
/-- **The sets `P_q` decrease**: `P_{q+1} ⊂ P_q` (Core, `def:box-fluctuation`, from
`lem:reduced-regions`(i): `Z''_n ⊂ Λ_X`, `Z''_j ⊂ Z''_{j+1}` and `W_h^{∼1} ⊂ Z''_{h+1}`). -/
theorem boxShell_succ_subset (q : ℕ) : ℓ.boxShell P X (q + 1) ⊆ ℓ.boxShell P X q := by
  have hN := hX.isActive.depth_lt
  have h1 := P.one_le_depth
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · rw [boxShell_of_pos_of_le ℓ X Nat.one_pos h1, boxShell_zero, Nat.sub_add_cancel (by omega)]
    exact hX.reducedRegion_self_subset_treatedBox
  rcases lt_trichotomy q P.depth with hqN | rfl | hqN
  · rw [boxShell_of_pos_of_le ℓ X (Nat.succ_pos q) hqN, boxShell_of_pos_of_le ℓ X hq hqN.le]
    exact hX.reducedRegion_mono (by unfold OperationParams.oldOrder; omega) (by omega)
  · rw [boxShell_of_depth_lt ℓ X (Nat.lt_succ_self _), boxShell_of_pos_of_le ℓ X hq le_rfl]
    exact hX.oldNbhd_one_subset_reducedRegion_succ le_rfl
      hX.isActive.oldOrder_lt_baseOrder.le
  · rw [boxShell_of_depth_lt ℓ X (by omega), boxShell_of_depth_lt ℓ X hqN]

include hX in
/-- The sets `P_q` decrease: `P_{q'} ⊂ P_q` for `q ≤ q'`. -/
theorem boxShell_subset_of_le {q q' : ℕ} (hqq' : q ≤ q') :
    ℓ.boxShell P X q' ⊆ ℓ.boxShell P X q := by
  induction q', hqq' using Nat.le_induction with
  | base => exact Subset.rfl
  | succ q' _ ih => exact (hX.boxShell_succ_subset q').trans ih

include hX in
/-- The points of `T^{(i)}` in the sets `P_q` decrease: those in `P_{q'}` are in `P_q` for
`q ≤ q'`. -/
theorem boxPoints_subset_of_le (i : ℕ) (hi : i ≤ C.k) {q q' : ℕ} (hqq' : q ≤ q') :
    ℓ.boxPoints P X i hi q' ⊆ ℓ.boxPoints P X i hi q := fun _ hy ↦
  mem_boxPoints.2 (hX.boxShell_subset_of_le hqq' (mem_boxPoints.1 hy))

end IsSmallOld

open Classical in
/-- **The points of the layers in `P_0 \ P_{N+1}`** (Core, the remark after `def:box-fluctuation`),
as points of the fine lattice: the points of `T^{(i)}` in `P_{n-i} \ P_{n-i+1}`, for the scales
`h ≤ i ≤ n`.  They are the points at which the gauge of `def:box-fluctuation`(iv) acts. -/
def boxVertices : Finset (Site C.size) :=
  univ.filter fun x ↦ ∃ i, ∃ hi : i ≤ C.k, P.oldOrder n ≤ i ∧ i ≤ n ∧
    ∃ y ∈ ℓ.boxPoints P X i hi (n - i) \ ℓ.boxPoints P X i hi (n - i + 1),
      (C.cells i hi).centre y = x

variable {ℓ P X} in
/-- The points of the layers are the centres of the points of `T^{(i)}` in `P_{n-i} \ P_{n-i+1}`,
`h ≤ i ≤ n`. -/
theorem mem_boxVertices {x : Site C.size} :
    x ∈ ℓ.boxVertices P X ↔ ∃ i, ∃ hi : i ≤ C.k, P.oldOrder n ≤ i ∧ i ≤ n ∧
      ∃ y ∈ ℓ.boxPoints P X i hi (n - i) \ ℓ.boxPoints P X i hi (n - i + 1),
        (C.cells i hi).centre y = x := by
  simp [boxVertices]

/-- The centre of a point of `T^{(i)}`, `h ≤ i ≤ n`, in `P_{n-i} \ P_{n-i+1}` is a point of the
layers. -/
theorem centre_mem_boxVertices {i : ℕ} (hi : i ≤ C.k) (hh : P.oldOrder n ≤ i) (hin : i ≤ n)
    {y : Site (C.cellNum i)} (hy : (C.cells i hi).centre y ∈ ℓ.boxShell P X (n - i))
    (hy' : (C.cells i hi).centre y ∉ ℓ.boxShell P X (n - i + 1)) :
    (C.cells i hi).centre y ∈ ℓ.boxVertices P X :=
  mem_boxVertices.2 ⟨i, hi, hh, hin, y, by simp [hy, hy'], rfl⟩

/-! ### The bonds `𝐁₀` -/

/-- **The bonds of `𝐁₀` of the scale `i`** (Core, `def:box-fluctuation`(i)): the bonds of the
layer `i` of the `N`-th sequence (the bonds of `𝐁^{(N)}` of this scale) with an end in `Λ°_X` and
no end in `P_{N+1} = W_h^{∼1}`. -/
def IsSmallOld.boxBonds {ℓ : Label C n} {P : OperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx}
    (hX : ℓ.IsSmallOld P X) (hL : 28 ≤ C.L) (i : ℕ) (hi : i ≤ C.k) :
    Finset (Fin 4 × Site (C.cellNum i)) :=
  ((hX.stageSeq hL P.depth).layerBonds i hi ∩ C.bondsMeeting i hi (ℓ.treatedBoxShell P X)) \
    C.bondsMeeting i hi (ℓ.oldNbhd X (P.oldOrder n) 1)

/-- A bond of `𝐁₀` is a bond of a layer of `𝐁^{(N)}` with an end in `Λ°_X` and no end in
`W_h^{∼1}`. -/
theorem IsSmallOld.mem_boxBonds {ℓ : Label C n} {P : OperationParams}
    {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : ℓ.IsSmallOld P X) (hL : 28 ≤ C.L) {i : ℕ}
    {hi : i ≤ C.k} {b : Fin 4 × Site (C.cellNum i)} :
    b ∈ hX.boxBonds hL i hi ↔ b ∈ (hX.stageSeq hL P.depth).layerBonds i hi ∧
      b ∈ C.bondsMeeting i hi (ℓ.treatedBoxShell P X) ∧
      b ∉ C.bondsMeeting i hi (ℓ.oldNbhd X (P.oldOrder n) 1) := by
  simp [boxBonds, and_assoc]

/-! ### The tree `T^r_0` -/

/-- The points of `T^{(i)}` in `P_q`, in the coordinates which the signed permutation `R` of the
axes carries to the standard ones: their images under `R` (`LatticeSymm.ofSignedPerm`). -/
def boxPointsImage (R : SignedPerm (Fin 4)) (i : ℕ) (hi : i ≤ C.k) (q : ℕ) :
    Finset (Site (C.cellNum i)) :=
  (ℓ.boxPoints P X i hi q).image (LatticeSymm.ofSignedPerm R).site

variable {ℓ P X} in
/-- A point is in the image of `P_q` under `R` if its preimage is a point of `P_q`. -/
@[simp]
theorem mem_boxPointsImage {R : SignedPerm (Fin 4)} {i : ℕ} {hi : i ≤ C.k} {q : ℕ}
    {y : Site (C.cellNum i)} :
    y ∈ ℓ.boxPointsImage P X R i hi q ↔
      (C.cells i hi).centre ((LatticeSymm.ofSignedPerm R : LatticeSymm (C.cellNum i)).invSite y) ∈
        ℓ.boxShell P X q := by
  refine ⟨fun hy ↦ ?_, fun hy ↦ mem_image.2 ⟨_, mem_boxPoints.2 hy, LatticeSymm.site_invSite _ _⟩⟩
  obtain ⟨x, hx, rfl⟩ := mem_image.1 hy
  rwa [LatticeSymm.invSite_site, ← mem_boxPoints]

/-- **The bonds of the tree `T^r_0` of the scale `i`** (Core, `def:box-fluctuation`(iii)), for the
isometry `r` which is the signed permutation `R` of the axes.  For `h ≤ i ≤ n` and `q = n - i`, in
the coordinates which `r` carries to the standard ones (the pull-back along `r`,
`LatticeSymm.pullbackBonds`): the tree of `(P_q, P_{q+1})` in the lattice `T^{(i)}`
(`shellTree`); for `i = n`, the bond which joins the root of the tree of `(P_0, P_1)` to the point
obtained from it by lowering the coordinate `0` (`axialRoot`); and for `i > h`, the bond `e_{q+1}`
of the direction `0` whose end in `P_{q+1}` is the first point of `T^{(i)}` in `P_{q+1}`
(`axialRoot`).  No bond for the other scales. -/
def boxTree (R : SignedPerm (Fin 4)) (i : ℕ) (hi : i ≤ C.k) :
    Finset (Fin 4 × Site (C.cellNum i)) :=
  if P.oldOrder n ≤ i ∧ i ≤ n then
    (LatticeSymm.ofSignedPerm R).pullbackBonds
      (shellTree (ℓ.boxPointsImage P X R i hi (n - i)) (ℓ.boxPointsImage P X R i hi (n - i + 1)) ∪
        (if i = n then axialRoot (ℓ.boxPointsImage P X R i hi (n - i)) else ∅) ∪
        (if P.oldOrder n < i then axialRoot (ℓ.boxPointsImage P X R i hi (n - i + 1)) else ∅))
  else ∅

variable {ℓ P X} in
/-- `T^r_0` has no bond of the scales outside `[h, n]`. -/
theorem boxTree_eq_empty_of_not {R : SignedPerm (Fin 4)} {i : ℕ} {hi : i ≤ C.k}
    (h : ¬(P.oldOrder n ≤ i ∧ i ≤ n)) : ℓ.boxTree P X R i hi = ∅ := by
  simp [boxTree, h]

variable {ℓ P X} in
/-- A bond belongs to `T^r_0` if its image under `r` is a bond of the tree of
`(P_q, P_{q+1})`, the bond at the root of this tree for `i = n`, or the bond `e_{q+1}` for
`i > h`. -/
theorem mem_boxTree {R : SignedPerm (Fin 4)} {i : ℕ} {hi : i ≤ C.k}
    (hh : P.oldOrder n ≤ i) (hin : i ≤ n) {b : Fin 4 × Site (C.cellNum i)} :
    b ∈ ℓ.boxTree P X R i hi ↔
      (LatticeSymm.ofSignedPerm R).imageBond b ∈
          shellTree (ℓ.boxPointsImage P X R i hi (n - i))
            (ℓ.boxPointsImage P X R i hi (n - i + 1)) ∨
        (i = n ∧ (LatticeSymm.ofSignedPerm R).imageBond b ∈
          axialRoot (ℓ.boxPointsImage P X R i hi (n - i))) ∨
        (P.oldOrder n < i ∧ (LatticeSymm.ofSignedPerm R).imageBond b ∈
          axialRoot (ℓ.boxPointsImage P X R i hi (n - i + 1))) := by
  simp only [boxTree, hh, hin, and_self, ↓reduceIte, LatticeSymm.mem_pullbackBonds, mem_union,
    or_assoc]
  refine or_congr Iff.rfl (or_congr ?_ ?_) <;> split_ifs with h <;> simp [h]

variable {ℓ P X} in
/-- **A bond of `T^r_0` of the scale `i` has an end in `P_{n-i}` or in `P_{n-i+1}`** (Core,
`def:box-fluctuation`(iii)): the bonds of the tree of `(P_q, P_{q+1})` have their ends in `P_q`, the
bond at the root of the tree of `(P_0, P_1)` has an end in `P_0`, and the bond `e_{q+1}` an end in
`P_{q+1}`. -/
theorem exists_mem_bondEnds_of_mem_boxTree {R : SignedPerm (Fin 4)} {i : ℕ} {hi : i ≤ C.k}
    {b : Fin 4 × Site (C.cellNum i)} (hb : b ∈ ℓ.boxTree P X R i hi) :
    ∃ y ∈ bondEnds b, (C.cells i hi).centre y ∈ ℓ.boxShell P X (n - i) ∨
      (C.cells i hi).centre y ∈ ℓ.boxShell P X (n - i + 1) := by
  by_cases hih : P.oldOrder n ≤ i ∧ i ≤ n
  swap
  · simp [boxTree_eq_empty_of_not hih] at hb
  set h := (LatticeSymm.ofSignedPerm R : LatticeSymm (C.cellNum i))
  have key : ∀ q, (∃ y' ∈ bondEnds (h.imageBond b), y' ∈ ℓ.boxPointsImage P X R i hi q) →
      ∃ y ∈ bondEnds b, (C.cells i hi).centre y ∈ ℓ.boxShell P X q := fun q ⟨y', hy', hyQ⟩ ↦
    let ⟨y, hy, hyP⟩ := h.exists_mem_bondEnds_of_mem_image hy' hyQ
    ⟨y, hy, mem_boxPoints.1 hyP⟩
  rcases (mem_boxTree hih.1 hih.2).1 hb with hT | ⟨-, hR⟩ | ⟨-, hR⟩
  · exact (key _ ⟨_, Sym2.mem_mk_left _ _, (mem_sdiff.1 (fst_mem_of_mem_shellTree hT)).1⟩).imp
      fun _ ↦ And.imp_right .inl
  · exact (key _ (exists_mem_bondEnds_of_mem_axialRoot hR)).imp fun _ ↦ And.imp_right .inl
  · exact (key _ (exists_mem_bondEnds_of_mem_axialRoot hR)).imp fun _ ↦ And.imp_right .inr

/-! ### The gauge of `def:box-fluctuation`(iv) -/

variable {G : GaugeGroup N}

/-- **The gauge of `def:box-fluctuation`(iv)**, by its characterisation: `u` is trivial off the
points of the layers in `P_0 \ P_{N+1}` (`boxVertices`), and after the transformation by `u` the
data `W` equal the reference data `W₀` on the bonds of `T^r_0` (`boxTree`), that is,
`V' = W^u W₀⁻¹ = 1` on `T^r_0`. -/
def IsBoxTreeGauge (R : SignedPerm (Fin 4)) (W₀ W : Data G C.toScales)
    (u : Site C.size → G.carrier) : Prop :=
  (∀ x ∉ ℓ.boxVertices P X, u x = 1) ∧
    ∀ i (hi : i ≤ C.k), ∀ b ∈ ℓ.boxTree P X R i hi, W.gauge u i b.1 b.2 = W₀ i b.1 b.2

open Classical in
/-- The gauge of `def:box-fluctuation`(iv) at the pair `(W₀, W)` of the reference data and the
data, where it exists and is unique (`IsBoxTreeGauge`); the junk value `1` elsewhere. -/
def boxTreeGaugeOfUnique (R : SignedPerm (Fin 4))
    (p : Data G C.toScales × Data G C.toScales) : Site C.size → G.carrier :=
  if h : ∃! u, ℓ.IsBoxTreeGauge P X R p.1 p.2 u then h.exists.choose else 1

/-- **The gauge of `def:box-fluctuation`(iv)** at the pair `(W₀, W)` of the reference data and the
data, in its measurable form: `boxTreeGaugeOfUnique` if this is a Borel function, which it is
where the gauge exists and is unique for all data (`boxTreeGauge_eq`, and
`IsSmallOld.existsUnique_isBoxTreeGauge`), and the constant `1` otherwise.  It is a Borel function
with no hypothesis (`measurable_boxTreeGauge`). -/
def boxTreeGauge (R : SignedPerm (Fin 4)) :
    Data G C.toScales × Data G C.toScales → Site C.size → G.carrier :=
  measurableOrConst (ℓ.boxTreeGaugeOfUnique P X R) 1

/-- **The data `V^{(N)}` in the gauge of `def:box-fluctuation`(iv)**: the data `W` transformed by
the gauge of the pair `(W₀, W)`. -/
def boxGaugedData (R : SignedPerm (Fin 4)) (W₀ W : Data G C.toScales) :
    Data G C.toScales :=
  W.gauge (ℓ.boxTreeGauge P X R (W₀, W))

/-- **The fluctuation field `B' = (1/i) log V'` of the box** (Core, `def:box-fluctuation`(i)),
`V' = V^{(N)} V₀⁻¹`, at a bond `b` of the lattice `T^{(i)}`: the logarithm `bondLog` of the
deviation of the data in the gauge of (iv) from the reference data. -/
def boxFluctuation (R : SignedPerm (Fin 4)) (W₀ W : Data G C.toScales)
    (i : ℕ) (b : Fin 4 × Site (C.cellNum i)) : Mat :=
  bondLog (ℓ.boxGaugedData P X R W₀ W i) (W₀ i) b

/-- The data in the gauge of `def:box-fluctuation`(iv) are the data transformed by
`boxTreeGauge`. -/
theorem boxGaugedData_def (R : SignedPerm (Fin 4)) (W₀ W : Data G C.toScales) :
    ℓ.boxGaugedData P X R W₀ W = W.gauge (ℓ.boxTreeGauge P X R (W₀, W)) :=
  rfl

/-- The set of the pairs of data and of transformations which are in the gauge of
`def:box-fluctuation`(iv) is measurable. -/
theorem measurableSet_isBoxTreeGauge (R : SignedPerm (Fin 4)) :
    MeasurableSet {q : (Data G C.toScales × Data G C.toScales) × (Site C.size → G.carrier) |
      ℓ.IsBoxTreeGauge P X R q.1.1 q.1.2 q.2} := by
  have hg : Measurable fun q : (Data G C.toScales × Data G C.toScales) ×
      (Site C.size → G.carrier) ↦ q.1.2.gauge q.2 :=
    (measurable_snd.comp measurable_fst).data_gauge measurable_snd
  refine measurableSet_setOfPred.2 (Measurable.and (Measurable.forall fun x ↦
    Measurable.imp measurable_const (Measurable.eq ((measurable_pi_apply x).comp measurable_snd)
      measurable_const)) (Measurable.forall fun i ↦ Measurable.forall fun hi ↦
    Measurable.forall fun b ↦ Measurable.imp measurable_const (Measurable.eq ?_ ?_)))
  · exact (measurable_pi_apply b.2).comp ((measurable_pi_apply b.1).comp
      ((measurable_pi_apply i).comp hg))
  · exact (measurable_pi_apply b.2).comp ((measurable_pi_apply b.1).comp
      ((measurable_pi_apply i).comp (measurable_fst.comp measurable_fst)))

/-- **The gauge of `def:box-fluctuation`(iv) is a Borel function of the reference data and the
data.** -/
theorem measurable_boxTreeGauge (R : SignedPerm (Fin 4)) :
    Measurable (ℓ.boxTreeGauge (G := G) P X R) :=
  measurable_measurableOrConst _ _

/-- **The data in the gauge of `def:box-fluctuation`(iv) are a Borel function of the reference
data and the data.** -/
theorem measurable_boxGaugedData (R : SignedPerm (Fin 4)) :
    Measurable fun p : Data G C.toScales × Data G C.toScales ↦
      ℓ.boxGaugedData P X R p.1 p.2 :=
  Measurable.data_gauge (S := C.toScales) measurable_snd (ℓ.measurable_boxTreeGauge P X R)

/-- **`B'` is a Borel function of the reference data and the data.** -/
theorem measurable_boxFluctuation (R : SignedPerm (Fin 4))
    (i : ℕ) (b : Fin 4 × Site (C.cellNum i)) :
    Measurable fun p : Data G C.toScales × Data G C.toScales ↦
      ℓ.boxFluctuation P X R p.1 p.2 i b :=
  Measurable.bondLog (V := fun p : Data G C.toScales × Data G C.toScales ↦
      ℓ.boxGaugedData P X R p.1 p.2 i) (W := fun p ↦ p.1 i)
    ((measurable_pi_apply i).comp (ℓ.measurable_boxGaugedData P X R))
    ((measurable_pi_apply i).comp measurable_fst) b

variable {ℓ P X}

/-- **The unique gauge of `def:box-fluctuation`(iv) is the same at two pairs of reference data and
data which have the same transformations in this gauge.** -/
theorem boxTreeGaugeOfUnique_eq_of_forall_iff {R : SignedPerm (Fin 4)}
    {p p' : Data G C.toScales × Data G C.toScales}
    (h : ∀ u, ℓ.IsBoxTreeGauge P X R p.1 p.2 u ↔ ℓ.IsBoxTreeGauge P X R p'.1 p'.2 u) :
    ℓ.boxTreeGaugeOfUnique P X R p = ℓ.boxTreeGaugeOfUnique P X R p' := by
  classical
  unfold boxTreeGaugeOfUnique
  exact congrArg (fun Q : (Site C.size → G.carrier) → Prop ↦
    if h : ∃! u, Q u then h.exists.choose else (1 : Site C.size → G.carrier))
    (funext fun u ↦ propext (h u))

/-- The gauge of `def:box-fluctuation`(iv) reads the reference data only on `T^r_0`. -/
theorem isBoxTreeGauge_congr {R : SignedPerm (Fin 4)} {W₀ W₀' W : Data G C.toScales}
    {u : Site C.size → G.carrier}
    (h : ∀ i (hi : i ≤ C.k), ∀ b ∈ ℓ.boxTree P X R i hi, W₀ i b.1 b.2 = W₀' i b.1 b.2) :
    ℓ.IsBoxTreeGauge P X R W₀ W u ↔ ℓ.IsBoxTreeGauge P X R W₀' W u :=
  and_congr Iff.rfl (forall₂_congr fun i hi ↦ forall₂_congr fun b hb ↦ by rw [h i hi b hb])

/-- The transformations in the gauge of `def:box-fluctuation`(iv) of the reference data `W₀^w`,
for a transformation `w` trivial off the points of the layers, are the products `w u` with the
transformations `u` in the gauge for `W₀`. -/
theorem IsBoxTreeGauge.mul {R : SignedPerm (Fin 4)}
    {W₀ W : Data G C.toScales} {u w : Site C.size → G.carrier}
    (hu : ℓ.IsBoxTreeGauge P X R W₀ W u) (hw : ∀ x ∉ ℓ.boxVertices P X, w x = 1) :
    ℓ.IsBoxTreeGauge P X R (W₀.gauge w) W (w * u) := by
  refine ⟨fun x hx ↦ by simp [hu.1 x hx, hw x hx], fun i hi b hb ↦ ?_⟩
  rw [← Data.gauge_gauge, Data.gauge_apply_of_le _ _ hi, Data.gauge_apply_of_le W₀ _ hi]
  exact (GField.gauge_apply_eq_iff _ _ _ _ _).2 (hu.2 i hi b hb)

/-- The unique gauge of `def:box-fluctuation`(iv) reads the reference data only on `T^r_0`. -/
theorem boxTreeGaugeOfUnique_congr {R : SignedPerm (Fin 4)} {W₀ W₀' W : Data G C.toScales}
    (h : ∀ i (hi : i ≤ C.k), ∀ b ∈ ℓ.boxTree P X R i hi, W₀ i b.1 b.2 = W₀' i b.1 b.2) :
    ℓ.boxTreeGaugeOfUnique P X R (W₀, W) = ℓ.boxTreeGaugeOfUnique P X R (W₀', W) :=
  boxTreeGaugeOfUnique_eq_of_forall_iff fun _ ↦ isBoxTreeGauge_congr h

variable [CompactSpace G.carrier]

/-- **Where the gauge of `def:box-fluctuation`(iv) exists and is unique for all data**, its
measurable form is the gauge. -/
theorem boxTreeGauge_eq {R : SignedPerm (Fin 4)}
    (H : ∀ W₀ W : Data G C.toScales, ∃! u, ℓ.IsBoxTreeGauge P X R W₀ W u) :
    ℓ.boxTreeGauge (G := G) P X R = ℓ.boxTreeGaugeOfUnique P X R := by
  refine measurableOrConst_of_measurable ?_ _
  have : StandardBorelSpace (Data G C.toScales × Data G C.toScales) := StandardBorelSpace.prod
  refine measurable_of_unique_mem_measurableSet (ℓ.measurableSet_isBoxTreeGauge P X R)
    MeasurableSet.univ (y₀ := 1) (fun p _ ↦ ?_) (fun p _ u hu ↦ ?_) (fun p hp ↦ (hp trivial).elim)
  · simp only [boxTreeGaugeOfUnique, H p.1 p.2, ↓reduceDIte, Set.mem_ofPred_eq]
    exact (H p.1 p.2).exists.choose_spec
  · refine (H p.1 p.2).unique hu ?_
    simp only [boxTreeGaugeOfUnique, H p.1 p.2, ↓reduceDIte]
    exact (H p.1 p.2).exists.choose_spec

/-- **The gauge of `def:box-fluctuation`(iv)**: where it exists and is unique for all data, the
transformation `boxTreeGauge` is trivial off the points of the layers, and after it the data equal
the reference data on `T^r_0`. -/
theorem isBoxTreeGauge_boxTreeGauge {R : SignedPerm (Fin 4)}
    (H : ∀ W₀ W : Data G C.toScales, ∃! u, ℓ.IsBoxTreeGauge P X R W₀ W u)
    (W₀ W : Data G C.toScales) :
    ℓ.IsBoxTreeGauge P X R W₀ W (ℓ.boxTreeGauge P X R (W₀, W)) := by
  rw [boxTreeGauge_eq H]
  simp only [boxTreeGaugeOfUnique, H W₀ W, ↓reduceDIte]
  exact (H W₀ W).exists.choose_spec

omit [CompactSpace G.carrier] in
/-- **The data in the gauge of `def:box-fluctuation`(iv) read the reference data only on
`T^r_0`**, whether or not this gauge is unique. -/
theorem boxGaugedData_congr {R : SignedPerm (Fin 4)} {W₀ W₀' W : Data G C.toScales}
    (h : ∀ i (hi : i ≤ C.k), ∀ b ∈ ℓ.boxTree P X R i hi, W₀ i b.1 b.2 = W₀' i b.1 b.2) :
    ℓ.boxGaugedData P X R W₀ W = ℓ.boxGaugedData P X R W₀' W := by
  rw [boxGaugedData_def, boxGaugedData_def]
  exact congrArg W.gauge (measurableOrConst_apply_congr (boxTreeGaugeOfUnique_congr h))

/-- **A gauge transformation of the reference data at the points of the layers transforms the
data in the gauge of `def:box-fluctuation`(iv)** in the same way, where this gauge exists and is
unique for all data. -/
theorem boxGaugedData_gauge_reference {R : SignedPerm (Fin 4)}
    (H : ∀ W₀ W : Data G C.toScales, ∃! u, ℓ.IsBoxTreeGauge P X R W₀ W u)
    (W₀ W : Data G C.toScales) {w : Site C.size → G.carrier}
    (hw : ∀ x ∉ ℓ.boxVertices P X, w x = 1) :
    ℓ.boxGaugedData P X R (W₀.gauge w) W = (ℓ.boxGaugedData P X R W₀ W).gauge w := by
  have h := (H (W₀.gauge w) W).unique (isBoxTreeGauge_boxTreeGauge H (W₀.gauge w) W)
    ((isBoxTreeGauge_boxTreeGauge H W₀ W).mul hw)
  rw [boxGaugedData_def, boxGaugedData_def, h, Data.gauge_gauge]

/-- **`‖B'‖` does not change under a gauge transformation of the reference data at the points of
the layers**, where the gauge of `def:box-fluctuation`(iv) exists and is unique for all data:
`V'` is conjugated (`norm_bondLog_gauge`). -/
theorem norm_boxFluctuation_gauge_reference {R : SignedPerm (Fin 4)}
    (H : ∀ W₀ W : Data G C.toScales, ∃! u, ℓ.IsBoxTreeGauge P X R W₀ W u)
    (W₀ W : Data G C.toScales) {w : Site C.size → G.carrier}
    (hw : ∀ x ∉ ℓ.boxVertices P X, w x = 1) {i : ℕ} (hi : i ≤ C.k)
    (b : Fin 4 × Site (C.cellNum i)) :
    ‖ℓ.boxFluctuation P X R (W₀.gauge w) W i b‖ = ‖ℓ.boxFluctuation P X R W₀ W i b‖ := by
  rw [boxFluctuation, boxGaugedData_gauge_reference H W₀ W hw, Data.gauge_apply_of_le _ _ hi,
    Data.gauge_apply_of_le _ _ hi, norm_bondLog_gauge, boxFluctuation]

/-- The deviation of the data in the gauge of `def:box-fluctuation`(iv) from the reference data
does not change under a gauge transformation of the reference data at the points of the layers,
where this gauge exists and is unique for all data (`bondDeviation_gauge`). -/
theorem bondDeviation_boxGaugedData_gauge_reference {R : SignedPerm (Fin 4)}
    (H : ∀ W₀ W : Data G C.toScales, ∃! u, ℓ.IsBoxTreeGauge P X R W₀ W u)
    (W₀ W : Data G C.toScales) {w : Site C.size → G.carrier}
    (hw : ∀ x ∉ ℓ.boxVertices P X, w x = 1) {i : ℕ} (hi : i ≤ C.k)
    (b : Fin 4 × Site (C.cellNum i)) :
    bondDeviation (ℓ.boxGaugedData P X R (W₀.gauge w) W i) (W₀.gauge w i) b =
      bondDeviation (ℓ.boxGaugedData P X R W₀ W i) (W₀ i) b := by
  rw [boxGaugedData_gauge_reference H W₀ W hw, Data.gauge_apply_of_le _ _ hi,
    Data.gauge_apply_of_le _ _ hi, bondDeviation_gauge]

/-! ### The ends of the bonds of `T^r_0` and `𝐁₀` -/

namespace IsSmallOld

variable {P : OperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : ℓ.IsSmallOld P X)
  (hL : 28 ≤ C.L)

private theorem mem_boxVertices_of_mem_boxShell (hX : ℓ.IsSmallOld P X) {i : ℕ} (hi : i ≤ C.k)
    (hh : P.oldOrder n ≤ i) (hin : i ≤ n) {z : Site (C.cellNum i)}
    (hx : (C.cells i hi).centre z ∈ ℓ.boxShell P X (n - i))
    (hxout : (C.cells i hi).centre z ∉ ℓ.boxShell P X (P.depth + 1)) :
    (C.cells i hi).centre z ∈ ℓ.boxVertices P X := by
  have hN : P.depth ≤ n := hX.isActive.depth_lt.le
  have hle : n - i ≤ P.depth := by unfold OperationParams.oldOrder at hh; omega
  have hstep : ∀ d, n - i ≤ d → (C.cells i hi).centre z ∉ ℓ.boxShell P X (d + 1) →
      ∃ q, n - i ≤ q ∧ q ≤ d ∧ (C.cells i hi).centre z ∈ ℓ.boxShell P X q ∧
        (C.cells i hi).centre z ∉ ℓ.boxShell P X (q + 1) := by
    intro d
    induction d with
    | zero =>
      intro h0 hout
      have hni : n - i = 0 := by omega
      exact ⟨0, h0, le_rfl, hni ▸ hx, hout⟩
    | succ d ih =>
      intro hd hout
      by_cases hmem : (C.cells i hi).centre z ∈ ℓ.boxShell P X (d + 1)
      · exact ⟨d + 1, hd, le_rfl, hmem, hout⟩
      · rcases hd.eq_or_lt with heq | hlt
        · exact (hmem (heq ▸ hx)).elim
        · obtain ⟨q, hq1, hq2, hq3, hq4⟩ := ih (by omega) hmem
          exact ⟨q, hq1, by omega, hq3, hq4⟩
  obtain ⟨q, hq1, hq2, hqin, hqout⟩ := hstep P.depth hle hxout
  set j := n - q
  have hjh : P.oldOrder n ≤ j := by unfold OperationParams.oldOrder; omega
  have hji : j ≤ i := by omega
  have hjn : j ≤ n := hji.trans hin
  have hj : j ≤ C.k := hji.trans hi
  have hnj : n - j = q := by omega
  have hmul : ∀ μ, Blocks.IsMul (C.cells j hj).side ((C.cells i hi).centre z μ) := fun μ ↦ by
    have hside : (C.cells i hi).side = (C.cells j hj).side * C.L ^ (i - j) := by
      simp only [Scales.cells_side, ← pow_add, Nat.add_sub_of_le hji]
    exact Blocks.IsMul.of_mul (l := C.L ^ (i - j)) (hside ▸ (C.cells i hi).isMul_centre z μ)
  obtain ⟨y, hy⟩ := CubeGrid.mem_range_centre_iff.2 hmul
  rw [← hy]
  exact ℓ.centre_mem_boxVertices P X hj hjh hjn (by rw [hy, hnj]; exact hqin)
    (by rw [hy, hnj]; exact hqout)

private theorem distGE_boxShell_succ (hX : ℓ.IsSmallOld P X) (hL : 28 ≤ C.L) {q : ℕ}
    (hq : q ≤ P.depth) :
    DistGE (C.L ^ (n - q) + 1) (ℓ.boxShell P X (q + 1)) (ℓ.boxShell P X q)ᶜ := by
  have hN : P.depth < n := hX.isActive.depth_lt
  have h1 : 1 ≤ P.depth := P.one_le_depth
  have h2 : P.baseOrder C n + 1 < n := hX.isActive.baseOrder_add_one_lt
  have hM : C.L ^ 2 ≤ C.M := by
    rw [CubeSystem.M]
    exact Nat.pow_le_pow_right C.L_pos (by have := C.eM₂_add_two_le; omega)
  have hLpos : 0 < C.L := C.L_pos
  rcases Nat.eq_zero_or_pos q with rfl | hqpos
  · rw [boxShell_of_pos_of_le ℓ X Nat.one_pos h1, boxShell_zero, Nat.sub_zero,
      Nat.sub_add_cancel (by omega), hX.reducedRegion_self, Label.treatedBox]
    have hd := distGE_oldNbhd (ℓ := ℓ) (X := X) (j := P.baseOrder C n) (by omega) 3 1
    rw [one_mul, hX.M_mul_R_mul_pow_baseOrder_succ_eq] at hd
    refine hd.mono ?_ Subset.rfl Subset.rfl
    have hp : 0 < C.L ^ n := pow_pos hLpos n
    have hM2 : 2 ≤ C.M := (by nlinarith : 2 ≤ C.L ^ 2).trans hM
    nlinarith
  rcases hq.lt_or_eq with hqlt | rfl
  · rw [boxShell_of_pos_of_le ℓ X (Nat.succ_pos q) hqlt, boxShell_of_pos_of_le ℓ X hqpos hqlt.le,
      show n - (q + 1) + 1 = n - q by omega]
    have hd := hX.distGE_reducedRegion_succ hL (j := n - q)
      (by unfold OperationParams.oldOrder; omega) (by omega)
    refine hd.mono ?_ Subset.rfl Subset.rfl
    have hp : 0 < C.L ^ (n - q) := pow_pos hLpos _
    have hM1 : 1 ≤ C.M := (Nat.one_le_pow _ _ hLpos).trans hM
    nlinarith
  · rw [boxShell_of_depth_lt ℓ X (Nat.lt_succ_self _), boxShell_of_pos_of_le ℓ X hqpos le_rfl]
    have hlt : P.oldOrder n < P.oldOrder n + 1 := Nat.lt_succ_self _
    have hle : P.oldOrder n + 1 ≤ P.baseOrder C n := hX.isActive.oldOrder_lt_baseOrder
    have heq : n - P.depth + 1 = P.oldOrder n + 1 := rfl
    rw [heq, reducedRegion_of_le_baseOrder hlt hle (by omega), Nat.add_sub_cancel]
    have hd := distGE_oldNbhd (ℓ := ℓ) (X := X) (j := P.oldOrder n) (by omega) 1 2
    refine hd.mono ?_ Subset.rfl Subset.rfl
    have hR : 1 ≤ C.R (P.oldOrder n + 1) := Nat.one_le_pow _ _ hLpos
    have hM1 : 1 ≤ C.M := (Nat.one_le_pow _ _ hLpos).trans hM
    have hpow : C.L ^ (n - P.depth) ≤ C.L ^ (P.oldOrder n + 1) :=
      Nat.pow_le_pow_right hLpos (by unfold OperationParams.oldOrder; omega)
    have hp : 0 < C.L ^ (P.oldOrder n + 1) := pow_pos hLpos _
    have h1' : C.L ^ (P.oldOrder n + 1) ≤
        C.M * C.R (P.oldOrder n + 1) * C.L ^ (P.oldOrder n + 1) := by
      have : 1 ≤ C.M * C.R (P.oldOrder n + 1) := Nat.mul_pos hM1 hR
      nlinarith
    omega

private theorem distGE_boxShell_succ_coarse (hX : ℓ.IsSmallOld P X) (hL : 28 ≤ C.L) {q : ℕ}
    (hq : q < P.depth) :
    DistGE (C.L ^ (n - q) + 1) (ℓ.boxShell P X (q + 2)) (ℓ.boxShell P X (q + 1))ᶜ := by
  have hN : P.depth < n := hX.isActive.depth_lt
  have h2 : P.baseOrder C n + 1 < n := hX.isActive.baseOrder_add_one_lt
  have hLpos : 0 < C.L := C.L_pos
  have hM : C.L ≤ C.M := by
    rw [CubeSystem.M]
    exact le_trans (by simp : C.L ≤ C.L ^ 1)
      (Nat.pow_le_pow_right hLpos (show 1 ≤ C.eM by have := C.eM₂_add_two_le; omega))
  rcases (show q + 1 ≤ P.depth by omega).lt_or_eq with hq1 | hq1
  · rw [boxShell_of_pos_of_le ℓ X (by omega) hq1, boxShell_of_pos_of_le ℓ X (by omega) hq1.le,
      show n - (q + 2) + 1 = n - (q + 1) by omega, show n - (q + 1) + 1 = n - q by omega]
    have hd := hX.distGE_reducedRegion_succ hL (j := n - (q + 1))
      (by unfold OperationParams.oldOrder; omega) (by omega)
    rw [show n - (q + 1) + 1 = n - q by omega] at hd
    refine hd.mono ?_ Subset.rfl Subset.rfl
    have hpow : C.L ^ (n - q) = C.L * C.L ^ (n - (q + 1)) := by
      rw [← pow_succ', show n - (q + 1) + 1 = n - q by omega]
    rw [hpow]
    have hp : 0 < C.L ^ (n - (q + 1)) := pow_pos hLpos _
    nlinarith
  · rw [show q + 2 = P.depth + 1 by omega, hq1,
      boxShell_of_depth_lt ℓ X (Nat.lt_succ_self _),
      boxShell_of_pos_of_le ℓ X P.one_le_depth le_rfl]
    have hlt : P.oldOrder n < P.oldOrder n + 1 := Nat.lt_succ_self _
    have hle : P.oldOrder n + 1 ≤ P.baseOrder C n := hX.isActive.oldOrder_lt_baseOrder
    have heq : n - P.depth + 1 = P.oldOrder n + 1 := rfl
    rw [heq, reducedRegion_of_le_baseOrder hlt hle (by omega), Nat.add_sub_cancel]
    have hd := distGE_oldNbhd (ℓ := ℓ) (X := X) (j := P.oldOrder n) (by omega) 1 2
    refine hd.mono ?_ Subset.rfl Subset.rfl
    have hR : 1 ≤ C.R (P.oldOrder n + 1) := Nat.one_le_pow _ _ hLpos
    have hM1 : 1 ≤ C.M := (by omega : 1 ≤ C.L).trans hM
    have heqn : n - q = P.oldOrder n + 1 := by unfold OperationParams.oldOrder; omega
    rw [heqn]
    have hp : 0 < C.L ^ (P.oldOrder n + 1) := pow_pos hLpos _
    have h1' : C.L ^ (P.oldOrder n + 1) ≤
        C.M * C.R (P.oldOrder n + 1) * C.L ^ (P.oldOrder n + 1) := by
      have : 1 ≤ C.M * C.R (P.oldOrder n + 1) := Nat.mul_pos hM1 hR
      nlinarith
    omega

/-- **The ends in `Λ_X` of the bonds of `T^r_0` and of `𝐁₀` are points of the layers** (Core,
`def:box-fluctuation`(i), (iii) and the remark after it): the centre of such an end lies in
`boxVertices`.  A bond of the layer `n - q` with an end in `P_{q+1}` has this end at a point of
`T^{(n-q)}`, which is a point of `T^{(n-q-1)}` in the shell `P_{q+1} \ P_{q+2}` (the centres of the
cells of `T^{(i)}` are centres of cells of `T^{(i-1)}`); the bonds of `𝐁₀` have no end in
`P_{N+1}`; the end of the bond at the root which is not in `P_1` lies outside `Λ_X`, and the end of
`e_q` outside `P_q` lies in `P_{q-1} \ P_q`, by the margins of `lem:reduced-regions`.  With it, the
gauge transformation `u₀` of `prop:box-background`(iv), which is trivial off `Λ_X`, acts on
`χ'` as one trivial off the points of the layers
(`IsSmallOld.boxFluctuationTest_gauge_reference_of_treatedBox`).  The statement needs no
hypothesis that `Λ_X` does not wrap around the torus (unlike `existsUnique_isBoxTreeGauge`): it is
local, a membership which follows from the rule of the trees and the margins of
`lem:reduced-regions` in the metric of the torus. -/
theorem centre_mem_boxVertices_of_mem (R : SignedPerm (Fin 4)) {i : ℕ} (hi : i ≤ C.k)
    {b : Fin 4 × Site (C.cellNum i)} (hb : b ∈ ℓ.boxTree P X R i hi ∨ b ∈ hX.boxBonds hL i hi)
    {z : Site (C.cellNum i)} (hz : z = b.2 ∨ z = b.2 + unit _ b.1)
    (hzΛ : (C.cells i hi).centre z ∈ ℓ.treatedBox P X) :
    (C.cells i hi).centre z ∈ ℓ.boxVertices P X := by
  have hN : P.depth < n := hX.isActive.depth_lt
  have hzb : z ∈ bondEnds b := by rcases hz with rfl | rfl <;> simp [bondEnds]
  have hd_end : ∀ w ∈ bondEnds b,
      Blocks.dinf ((C.cells i hi).centre z) ((C.cells i hi).centre w) ≤ C.L ^ i := by
    intro w hw
    have hside : (C.cells i hi).side = C.L ^ i := by simp [Scales.cells_side]
    rw [← hside]
    have hw' : w = b.2 ∨ w = b.2 + unit _ b.1 := by simpa [bondEnds] using hw
    rcases hz with rfl | rfl <;> rcases hw' with rfl | rfl
    · simp
    · exact (C.cells i hi).dinf_centre_add_unit_le b.2 b.1
    · rw [Blocks.dinf_comm]; exact (C.cells i hi).dinf_centre_add_unit_le b.2 b.1
    · simp
  rcases hb with hT | hB
  · by_cases hih : P.oldOrder n ≤ i ∧ i ≤ n
    swap
    · simp [boxTree_eq_empty_of_not hih] at hT
    set h : LatticeSymm (C.cellNum i) := LatticeSymm.ofSignedPerm R
    have hzb' : h.site z ∈ bondEnds (h.imageBond b) := by
      rw [h.bondEnds_imageBond, Sym2.mem_map]
      exact ⟨z, hzb, rfl⟩
    rcases (mem_boxTree hih.1 hih.2).1 hT with hS | ⟨hin_eq, hR⟩ | ⟨hgt, hR⟩
    · have hmem : h.site z ∈ ℓ.boxPointsImage P X R i hi (n - i) \
          ℓ.boxPointsImage P X R i hi (n - i + 1) := by
        have hzeq : h.site z = (h.imageBond b).2 ∨
            h.site z = (h.imageBond b).2 + unit _ (h.imageBond b).1 := by
          simpa [bondEnds] using hzb'
        rcases hzeq with heq | heq
        · exact heq ▸ fst_mem_of_mem_shellTree hS
        · exact heq ▸ add_unit_mem_of_mem_shellTree hS
      obtain ⟨h1, h2⟩ := mem_sdiff.1 hmem
      rw [mem_boxPointsImage, h.invSite_site] at h1 h2
      exact ℓ.centre_mem_boxVertices P X hi hih.1 hih.2 h1 h2
    · obtain ⟨hb0, hyQ, hymin⟩ := mem_axialRoot.1 hR
      have hni0 : n - i = 0 := by omega
      have hout : (h.imageBond b).2 ∉ ℓ.boxPointsImage P X R i hi (n - i) := by
        simpa [hb0] using hymin 0
      have hzeq : h.site z = (h.imageBond b).2 ∨
          h.site z = (h.imageBond b).2 + unit _ 0 := by
        rw [bondEnds, Sym2.mem_iff, hb0] at hzb'
        exact hzb'
      rcases hzeq with heq | heq
      · exfalso
        apply hout
        rw [← heq, mem_boxPointsImage, h.invSite_site, hni0, boxShell_zero]
        exact hzΛ
      · have hwb' : (h.imageBond b).2 ∈ bondEnds (h.imageBond b) := Sym2.mem_mk_left _ _
        rw [h.bondEnds_imageBond, Sym2.mem_map] at hwb'
        obtain ⟨w, hwb, hweq⟩ := hwb'
        have hwout : (C.cells i hi).centre w ∉ ℓ.boxShell P X 0 := by
          intro hw0
          apply hout
          rw [← hweq, mem_boxPointsImage, h.invSite_site, hni0]
          exact hw0
        have hznot1 : (C.cells i hi).centre z ∉ ℓ.boxShell P X 1 := by
          intro hz1
          have hfar := hX.distGE_boxShell_succ hL (q := 0) (Nat.zero_le _)
            _ hz1 _ (mem_compl.2 hwout)
          have hnear := hd_end w hwb
          rw [Nat.sub_zero, ← hin_eq] at hfar
          omega
        exact ℓ.centre_mem_boxVertices P X hi hih.1 hih.2
          (by rw [hni0, boxShell_zero]; exact hzΛ)
          (by rw [hni0, zero_add]; exact hznot1)
    · obtain ⟨hb0, hyQ, hymin⟩ := mem_axialRoot.1 hR
      have hout : (h.imageBond b).2 ∉ ℓ.boxPointsImage P X R i hi (n - i + 1) := by
        simpa [hb0] using hymin 0
      have hqlt : n - i < P.depth := by unfold OperationParams.oldOrder at hgt; omega
      have hzeq : h.site z = (h.imageBond b).2 ∨
          h.site z = (h.imageBond b).2 + unit _ 0 := by
        rw [bondEnds, Sym2.mem_iff, hb0] at hzb'
        exact hzb'
      rcases hzeq with heq | heq
      · -- `z` is the outer end `∉ P_{n-i+1}`; the other end `w` lies in `P_{n-i+1}`.
        have hwb' : (h.imageBond b).2 + unit _ 0 ∈ bondEnds (h.imageBond b) := by
          rw [← hb0]; exact Sym2.mem_mk_right _ _
        rw [h.bondEnds_imageBond, Sym2.mem_map] at hwb'
        obtain ⟨w, hwb, hweq⟩ := hwb'
        have hwin : (C.cells i hi).centre w ∈ ℓ.boxShell P X (n - i + 1) := by
          have := hweq ▸ hyQ
          rwa [mem_boxPointsImage, h.invSite_site] at this
        have hzout : (C.cells i hi).centre z ∉ ℓ.boxShell P X (n - i + 1) := by
          intro hzin
          apply hout
          rw [← heq, mem_boxPointsImage, h.invSite_site]
          exact hzin
        have hzin : (C.cells i hi).centre z ∈ ℓ.boxShell P X (n - i) := by
          by_contra hnot
          have hfar := hX.distGE_boxShell_succ hL (q := n - i) hqlt.le
            _ hwin _ (mem_compl.2 hnot)
          have hnear := hd_end w hwb
          rw [Blocks.dinf_comm] at hfar
          rw [Nat.sub_sub_self hih.2] at hfar
          omega
        exact ℓ.centre_mem_boxVertices P X hi hih.1 hih.2 hzin hzout
      · -- `z` is the inner end `∈ P_{n-i+1}`; the other end `w` lies outside `P_{n-i+1}`.
        have hwb' : (h.imageBond b).2 ∈ bondEnds (h.imageBond b) := Sym2.mem_mk_left _ _
        rw [h.bondEnds_imageBond, Sym2.mem_map] at hwb'
        obtain ⟨w, hwb, hweq⟩ := hwb'
        have hwout : (C.cells i hi).centre w ∉ ℓ.boxShell P X (n - i + 1) := by
          intro hwin
          apply hout
          rw [← hweq, mem_boxPointsImage, h.invSite_site]
          exact hwin
        have hzin : (C.cells i hi).centre z ∈ ℓ.boxShell P X (n - i + 1) := by
          have := heq ▸ hyQ
          rwa [mem_boxPointsImage, h.invSite_site] at this
        have hznot2 : (C.cells i hi).centre z ∉ ℓ.boxShell P X (n - i + 2) := by
          intro hz2
          have hfar := hX.distGE_boxShell_succ_coarse hL (q := n - i) hqlt
            _ hz2 _ (mem_compl.2 hwout)
          have hnear := hd_end w hwb
          rw [Nat.sub_sub_self hih.2] at hfar
          omega
        -- `z` is a centre of `T^{(i)} ⊆ T^{(i-1)}`, lying in `P_{n-(i-1)} \ P_{n-(i-1)+1}`.
        have hmul : ∀ μ, Blocks.IsMul (C.cells (i - 1) (by omega)).side
            ((C.cells i hi).centre z μ) := fun μ ↦ by
          have hside : (C.cells i hi).side = (C.cells (i - 1) (by omega)).side * C.L := by
            simp only [Scales.cells_side, ← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ i)]
          exact Blocks.IsMul.of_mul (l := C.L) (hside ▸ (C.cells i hi).isMul_centre z μ)
        obtain ⟨y, hy⟩ := CubeGrid.mem_range_centre_iff.2 hmul
        rw [← hy]
        have hni1 : n - (i - 1) = n - i + 1 := by omega
        exact ℓ.centre_mem_boxVertices P X (by omega) (by omega) (by omega)
          (by rw [hy, hni1]; exact hzin) (by rw [hy, hni1]; exact hznot2)
  · obtain ⟨hL', -, hnotW⟩ := (hX.mem_boxBonds hL).1 hB
    rw [DomainSeq.mem_layerBonds, stageSeq_Ω, stageΩ_depth hN.le, stageΩ_depth hN.le] at hL'
    have hzx : (C.cells i hi).centre z ∈ (C.pi n ℓ.ord_le).unionSites X :=
      hX.treatedBox_subset_unionSites hzΛ
    have hznotW : (C.cells i hi).centre z ∉ ℓ.oldNbhd X (P.oldOrder n) 1 := fun hmem ↦ by
      rcases hz with rfl | rfl
      · exact hnotW (Scales.mem_bondsMeeting.2 (Or.inl hmem))
      · exact hnotW (Scales.mem_bondsMeeting.2 (Or.inr hmem))
    have hznotΩ : (C.cells i hi).centre z ∉ ℓ.reducedΩ P X (i + 1) := by
      rcases hz with rfl | rfl
      exacts [hL'.2.1, hL'.2.2]
    have hin : i ≤ n := by
      by_contra hgt
      push Not at hgt
      rw [reducedΩ_of_gt hgt] at hL'
      simpa using hL'.1
    have hhi : P.oldOrder n ≤ i := by
      by_contra hlt
      push Not at hlt
      have hi1 : i + 1 ≤ P.oldOrder n := by omega
      rw [reducedΩ_of_le_oldOrder hi1] at hznotΩ
      have hznotΩh : (C.cells i hi).centre z ∉ ℓ.Ω (P.oldOrder n) := fun hmem ↦
        hznotΩ (ℓ.toDomainSeq.Ω_anti hi1 hmem)
      have hzW0 : (C.cells i hi).centre z ∈ ℓ.oldNbhd X (P.oldOrder n) 0 :=
        hX.sdiff_Ω_oldOrder_subset (mem_sdiff.2 ⟨hzx, hznotΩh⟩)
      exact hznotW (oldNbhd_mono (Nat.zero_le 1) hzW0)
    have hzshell : (C.cells i hi).centre z ∈ ℓ.boxShell P X (n - i) := by
      rcases hin.eq_or_lt with rfl | hilt
      · simpa using hzΛ
      · have hqpos : 0 < n - i := by omega
        have hqle : n - i ≤ P.depth := by unfold OperationParams.oldOrder at hhi; omega
        rw [boxShell_of_pos_of_le ℓ X hqpos hqle, show n - (n - i) + 1 = i + 1 by omega]
        rw [reducedΩ_of_oldOrder_lt (by omega)] at hznotΩ
        by_contra hnotR
        exact hznotΩ (mem_union_right _ (mem_sdiff.2 ⟨hzx, hnotR⟩))
    exact hX.mem_boxVertices_of_mem_boxShell hi hhi hin hzshell
      (by rwa [boxShell_of_depth_lt ℓ X (Nat.lt_succ_self _)])

omit [CompactSpace G.carrier] in
include hX hL in
/-- **The gauge of `def:box-fluctuation`(iv) exists and is unique** (Core, the remark after
`def:box-fluctuation`), if `Λ_X` does not wrap around the torus (`Cubes.InShortBox`; it follows
from the convention of ledger #481 for `box_general` and `box_background`,
`Cubes.InShortBox ((C.pi n ℓ.ord_le).unionSites X)`, by `inShortBox_treatedBox`): `T^r_0` is a
spanning tree of the points of the layers in `P_0 \ P_{N+1}`, whose bond at the root of the tree of
`(P_0, P_1)` leaves `Λ_X`; the transformation is determined along the paths of the tree from this
bond.

The remark "`T^r_0` is a spanning tree" needs that `Λ_X` does not wrap around the torus, which the
Core assumes implicitly (ledger #481): on a torus of side `2L M a_n`, `L` odd in `[28, 49]`, the
definitions allow a `Λ_X` which wraps around it in one direction, and then the tree of `(P_0, P_1)`
contains a full circle of bonds and `T^r_0` has no bond at the root.  This is tentative: the
evidence is an argument on paper and a check by brute force of the rule of `shellTree`, not a
counterexample in Lean.  Not yet proved: the tree of `(P, P')` is a tree (`shellTree`), and the
bonds `e_q` join the trees of the shells. -/
theorem existsUnique_isBoxTreeGauge (hΛ : Cubes.InShortBox (ℓ.treatedBox P X))
    (R : SignedPerm (Fin 4)) (W₀ W : Data G C.toScales) :
    ∃! u, ℓ.IsBoxTreeGauge P X R W₀ W u := by
  sorry

include hX hL in
/-- **The gauge of `def:box-fluctuation`(iv)**, if `Λ_X` does not wrap around the torus: the
transformation `boxTreeGauge` is trivial off the points of the layers, and after it the data equal
the reference data on `T^r_0`. -/
theorem isBoxTreeGauge_boxTreeGauge (hΛ : Cubes.InShortBox (ℓ.treatedBox P X))
    (R : SignedPerm (Fin 4)) (W₀ W : Data G C.toScales) :
    ℓ.IsBoxTreeGauge P X R W₀ W (ℓ.boxTreeGauge P X R (W₀, W)) :=
  Label.isBoxTreeGauge_boxTreeGauge (hX.existsUnique_isBoxTreeGauge hL hΛ R) W₀ W

end IsSmallOld

/-! ### The test `χ'` -/

/-- **The condition of `χ'` at a bond `b` of the lattice `T^{(i)}`** (Core,
`def:box-fluctuation`(iv)): `‖B'(b)‖ < δ'_n`, for the data `W = V^{(N)}` in the gauge of (iv) and
the reference data `W₀`; the logarithm of `V'(b)` is the series `bondLog`, and the condition asks
that it converge, `‖V'(b) - 1‖ < 1`. -/
def IsBoxBondSmall (ℓ : Label C n) (P : ROperationParams) (X : Finset (C.pi n ℓ.ord_le).Idx)
    (R : SignedPerm (Fin 4)) (W₀ W : Data G C.toScales) (i : ℕ) (b : Fin 4 × Site (C.cellNum i)) :
    Prop :=
  bondDeviation (ℓ.boxGaugedData P.toOperationParams X R W₀ W i) (W₀ i) b < 1 ∧
    ‖ℓ.boxFluctuation P.toOperationParams X R W₀ W i b‖ < P.δ' n

omit [CompactSpace G.carrier] in
/-- The condition of `χ'` at a bond is a Borel condition on the reference data and the data. -/
theorem measurableSet_isBoxBondSmall (ℓ : Label C n) (P : ROperationParams)
    (X : Finset (C.pi n ℓ.ord_le).Idx) (R : SignedPerm (Fin 4)) (i : ℕ)
    (b : Fin 4 × Site (C.cellNum i)) :
    MeasurableSet {p : Data G C.toScales × Data G C.toScales |
      ℓ.IsBoxBondSmall P X R p.1 p.2 i b} :=
  (measurableSet_lt (Measurable.bondDeviation (V := fun p : Data G C.toScales × Data G C.toScales ↦
      ℓ.boxGaugedData P.toOperationParams X R p.1 p.2 i) (W := fun p ↦ p.1 i)
      ((measurable_pi_apply i).comp (ℓ.measurable_boxGaugedData P.toOperationParams X R))
      ((measurable_pi_apply i).comp measurable_fst) b) measurable_const).inter
    (measurableSet_lt (ℓ.measurable_boxFluctuation P.toOperationParams X R i b).norm
      measurable_const)

namespace IsSmallOld

variable {P : ROperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx}
  (hX : ℓ.IsSmallOld P.toOperationParams X) (hL : 28 ≤ C.L)

open Classical in
/-- **The test `χ'` of the fluctuation field of the box** (Core, `def:box-fluctuation`(iv)): the
characteristic function of `{‖B'(b)‖ < δ'_n for all b ∈ 𝐁₀}`, for the data `W = V^{(N)}` in the
gauge of (iv) and the reference data `W₀` (`IsBoxBondSmall` at every bond of `𝐁₀`). -/
def boxFluctuationTest (R : SignedPerm (Fin 4)) (W₀ W : Data G C.toScales) : ℝ :=
  if ∀ i (hi : i ≤ C.k), ∀ b ∈ hX.boxBonds hL i hi, ℓ.IsBoxBondSmall P X R W₀ W i b then 1 else 0

omit [CompactSpace G.carrier] in
/-- `χ' = 1` if and only if `‖V'(b) - 1‖ < 1` and `‖B'(b)‖ < δ'_n` for all `b ∈ 𝐁₀`. -/
theorem boxFluctuationTest_eq_one_iff {R : SignedPerm (Fin 4)} {W₀ W : Data G C.toScales} :
    hX.boxFluctuationTest hL R W₀ W = 1 ↔
      ∀ i (hi : i ≤ C.k), ∀ b ∈ hX.boxBonds hL i hi, ℓ.IsBoxBondSmall P X R W₀ W i b := by
  classical
  unfold boxFluctuationTest
  split_ifs with h
  · exact iff_of_true rfl h
  · exact iff_of_false zero_ne_one h

omit [CompactSpace G.carrier] in
/-- `χ' = 0` if and only if `‖V'(b) - 1‖ ≥ 1` or `‖B'(b)‖ ≥ δ'_n` for some `b ∈ 𝐁₀`. -/
theorem boxFluctuationTest_eq_zero_iff {R : SignedPerm (Fin 4)} {W₀ W : Data G C.toScales} :
    hX.boxFluctuationTest hL R W₀ W = 0 ↔
      ¬∀ i (hi : i ≤ C.k), ∀ b ∈ hX.boxBonds hL i hi, ℓ.IsBoxBondSmall P X R W₀ W i b := by
  classical
  unfold boxFluctuationTest
  split_ifs with h
  · exact iff_of_false one_ne_zero (not_not.2 h)
  · exact iff_of_true rfl h

omit [CompactSpace G.carrier] in
/-- `χ'` is a characteristic function: it takes the values `0` and `1` only. -/
theorem boxFluctuationTest_eq_zero_or_eq_one (R : SignedPerm (Fin 4))
    (W₀ W : Data G C.toScales) :
    hX.boxFluctuationTest hL R W₀ W = 0 ∨ hX.boxFluctuationTest hL R W₀ W = 1 := by
  unfold boxFluctuationTest
  split_ifs <;> simp

omit [CompactSpace G.carrier] in
/-- `χ' ∈ [0, 1]`. -/
theorem boxFluctuationTest_mem_Icc (R : SignedPerm (Fin 4)) (W₀ W : Data G C.toScales) :
    hX.boxFluctuationTest hL R W₀ W ∈ Set.Icc 0 1 := by
  rcases hX.boxFluctuationTest_eq_zero_or_eq_one hL R W₀ W with h | h <;> simp [h]

omit [CompactSpace G.carrier] in
/-- `χ'` is the same at two pairs of reference data and data at which the conditions on each bond
of `𝐁₀` are equivalent. -/
theorem boxFluctuationTest_eq_of_forall_iff {R : SignedPerm (Fin 4)}
    {W₀ W W₀' W' : Data G C.toScales}
    (h : ∀ i (hi : i ≤ C.k), ∀ b ∈ hX.boxBonds hL i hi,
      ℓ.IsBoxBondSmall P X R W₀ W i b ↔ ℓ.IsBoxBondSmall P X R W₀' W' i b) :
    hX.boxFluctuationTest hL R W₀ W = hX.boxFluctuationTest hL R W₀' W' := by
  classical
  unfold boxFluctuationTest
  exact if_congr (forall₂_congr fun i hi ↦ forall₂_congr (h i hi)) rfl rfl

omit [CompactSpace G.carrier] in
/-- **`χ'` reads the reference data only on `T^r_0` and `𝐁₀`**, whether or not `Λ_X` wraps around
the torus. -/
theorem boxFluctuationTest_congr
    {R : SignedPerm (Fin 4)} {W₀ W₀' : Data G C.toScales} (W : Data G C.toScales)
    (hT : ∀ i (hi : i ≤ C.k), ∀ b ∈ ℓ.boxTree P.toOperationParams X R i hi,
      W₀ i b.1 b.2 = W₀' i b.1 b.2)
    (hB : ∀ i (hi : i ≤ C.k), ∀ b ∈ hX.boxBonds hL i hi, W₀ i b.1 b.2 = W₀' i b.1 b.2) :
    hX.boxFluctuationTest hL R W₀ W = hX.boxFluctuationTest hL R W₀' W := by
  refine hX.boxFluctuationTest_eq_of_forall_iff hL fun i hi b hb ↦ ?_
  rw [IsBoxBondSmall, IsBoxBondSmall, boxFluctuation, boxFluctuation, boxGaugedData_congr hT,
    bondDeviation_congr rfl (hB i hi b hb), bondLog_congr rfl (hB i hi b hb)]

/-- **`χ'` does not change under a gauge transformation of the reference data at the points of
the layers**, if `Λ_X` does not wrap around the torus (`V'` is conjugated on `𝐁₀`). -/
theorem boxFluctuationTest_gauge_reference
    (hΛ : Cubes.InShortBox (ℓ.treatedBox P.toOperationParams X)) (R : SignedPerm (Fin 4))
    (W₀ W : Data G C.toScales) {w : Site C.size → G.carrier}
    (hw : ∀ x ∉ ℓ.boxVertices P.toOperationParams X, w x = 1) :
    hX.boxFluctuationTest hL R (W₀.gauge w) W = hX.boxFluctuationTest hL R W₀ W := by
  have H := hX.existsUnique_isBoxTreeGauge (G := G) hL hΛ R
  refine hX.boxFluctuationTest_eq_of_forall_iff hL fun i hi b _ ↦ ?_
  rw [IsBoxBondSmall, IsBoxBondSmall, bondDeviation_boxGaugedData_gauge_reference H W₀ W hw hi,
    norm_boxFluctuation_gauge_reference H W₀ W hw hi]

/-- **`χ'` does not depend on the gauge transformation `u₀` of `prop:box-background`(iv)** (Core,
`def:box-fluctuation`(i), (iv)): it does not change under a gauge transformation of the reference
data which is trivial off `Λ_X`, if `Λ_X` does not wrap around the torus.  On the bonds of `T^r_0`
and `𝐁₀` such a transformation agrees with one trivial off the points of the layers
(`centre_mem_boxVertices_of_mem`). -/
theorem boxFluctuationTest_gauge_reference_of_treatedBox
    (hΛ : Cubes.InShortBox (ℓ.treatedBox P.toOperationParams X)) (R : SignedPerm (Fin 4))
    (W₀ W : Data G C.toScales) {w : Site C.size → G.carrier}
    (hw : ∀ x ∉ ℓ.treatedBox P.toOperationParams X, w x = 1) :
    hX.boxFluctuationTest hL R (W₀.gauge w) W = hX.boxFluctuationTest hL R W₀ W := by
  classical
  set w' : Site C.size → G.carrier := fun x ↦ if x ∈ ℓ.boxVertices P.toOperationParams X then w x
    else 1 with hw'
  have hend : ∀ i (hi : i ≤ C.k) (b : Fin 4 × Site (C.cellNum i)),
      b ∈ ℓ.boxTree P.toOperationParams X R i hi ∨ b ∈ hX.boxBonds hL i hi →
      ∀ z, z = b.2 ∨ z = b.2 + unit _ b.1 → w ((C.cells i hi).centre z) =
        w' ((C.cells i hi).centre z) := fun i hi b hb z hz ↦ by
    by_cases hzΛ : (C.cells i hi).centre z ∈ ℓ.treatedBox P.toOperationParams X
    · simp [hw', hX.centre_mem_boxVertices_of_mem hL R hi hb hz hzΛ]
    · simp only [hw', hw _ hzΛ, ite_self]
  have hagree : ∀ i (hi : i ≤ C.k) (b : Fin 4 × Site (C.cellNum i)),
      b ∈ ℓ.boxTree P.toOperationParams X R i hi ∨ b ∈ hX.boxBonds hL i hi →
      W₀.gauge w i b.1 b.2 = W₀.gauge w' i b.1 b.2 := fun i hi b hb ↦ by
    rw [Data.gauge_apply_of_le _ _ hi, Data.gauge_apply_of_le _ _ hi]
    simp only [GField.gauge, hend i hi b hb b.2 (Or.inl rfl),
      hend i hi b hb (b.2 + unit _ b.1) (Or.inr rfl)]
  rw [hX.boxFluctuationTest_congr hL W (fun i hi b hb ↦ hagree i hi b (Or.inl hb))
    fun i hi b hb ↦ hagree i hi b (Or.inr hb)]
  exact hX.boxFluctuationTest_gauge_reference hL hΛ R W₀ W fun x hx ↦ by simp [hw', hx]

/-- **`χ'` at the averages of a field does not depend on a gauge transformation of the field which
is trivial off `Λ_X`** (Core, `def:box-fluctuation`(i)): with the field `U^r_0` continued by `1`,
`χ'` at the averages of `(U^r_0)^{u₀}`, for the gauge transformation `u₀` of the points of `Λ_X` of
`prop:box-background`(iv), is `χ'` at the averages of `U^r_0` (`Data.averages_gauge`). -/
theorem boxFluctuationTest_averages_gauge
    (hΛ : Cubes.InShortBox (ℓ.treatedBox P.toOperationParams X)) (R : SignedPerm (Fin 4))
    {r : ℝ} (hr : G.IsLogRadius r) (V : GField G C.size) (W : Data G C.toScales)
    {w : Site C.size → G.carrier} (hw : ∀ x ∉ ℓ.treatedBox P.toOperationParams X, w x = 1) :
    hX.boxFluctuationTest hL R (Data.averages hr (V.gauge w)) W =
      hX.boxFluctuationTest hL R (Data.averages hr V) W := by
  rw [Data.averages_gauge]
  exact hX.boxFluctuationTest_gauge_reference_of_treatedBox hL hΛ R _ W hw

omit [CompactSpace G.carrier] in
/-- **`χ'` is a Borel function of the reference data and the data.** -/
theorem measurable_boxFluctuationTest (R : SignedPerm (Fin 4)) :
    Measurable fun p : Data G C.toScales × Data G C.toScales ↦
      hX.boxFluctuationTest hL R p.1 p.2 := by
  classical
  refine Measurable.ite ?_ measurable_const measurable_const
  exact measurableSet_setOfPred.2 (Measurable.forall fun i ↦ Measurable.forall fun hi ↦
    Measurable.forall fun b ↦ Measurable.imp measurable_const
      (measurableSet_setOfPred.1 (ℓ.measurableSet_isBoxBondSmall P X R i b)))

end IsSmallOld

end Label

end WilsonLoop

end CoreLean
