module

public import CoreLean.WilsonLoop.Core.BoxBackground
public import CoreLean.WilsonLoop.Core.LatticeSymmLinearPart
public import CoreLean.WilsonLoop.Core.LayerForest
public import CoreLean.WilsonLoop.Core.StageTests
public import CoreLean.WilsonLoop.ForMathlib.MeasureTheory.BorelGraph
public import CoreLean.WilsonLoop.Lattice.ShellTree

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
* `CoreLean.WilsonLoop.Label.IsSmallOld.distGE_boxShell_succ`: `P_{q+1}` is farther than the
  length of a bond of the scale `n - q + 1` from the complement of `P_q`.
* `CoreLean.WilsonLoop.Label.IsSmallOld.isLayerBoxes_boxShell`: the sets `P_{N+1} ⊂ … ⊂ P_0` are
  nested boxes with the margins of `CoreLean.WilsonLoop.Scales.IsLayerBoxes`.
* `CoreLean.WilsonLoop.Label.IsSmallOld.boxTree_subset_layerBonds`: every tree bond belongs
  to the layer of its own scale in the last sequence.
* `CoreLean.WilsonLoop.Label.IsSmallOld.existsUnique_isBoxTreeGauge`: the gauge of
  (iv) exists and is unique if `Λ_X` does not wrap around the torus (which `IsSmallOld` gives,
  `IsSmallOld.inShortBox_treatedBox`), the remark after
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

`Core/BoxFluctuationEnds.lean` shows that the ends in `Λ_X` of the bonds of `T^r_0` and `𝐁₀` are
points of the layers, and hence that `χ'` does not change under the gauge transformations trivial
off `Λ_X`, the class of `u₀`.

## Implementation notes

* **The reference data and `u₀`.**  The objects are functions of the data `W = V^{(N)}` and of
  reference data `W₀`, of which only the values on `T^r_0` and `𝐁₀` are read
  (`IsSmallOld.boxFluctuationTest_congr`); the Core's are `W₀ = (M^i(U^♮_0))_i`,
  `Label.boxReferenceData` in `Core/OperationFactors.lean`, with the gauge transformation `u₀` of
  `prop:box-background`(iv).  `χ'` does not depend on `u₀`: it does not change when the field is
  transformed by a gauge transformation trivial off `Λ_X` before the averages are taken
  (`IsSmallOld.boxFluctuationTest_averages_gauge`, in `Core/BoxFluctuationEnds.lean`).  The test
  `χ_{h,1/2}` does.
* **The gauge of (iv)** is defined by its characterisation (`IsBoxTreeGauge`): the transformation
  which is trivial off the points of the layers in `P_0 \ P_{N+1}` and after which the data equal
  the reference data on `T^r_0`; where it is not unique the junk value is `1`.  It exists and is
  unique because `T^r_0` is a spanning tree of these points, with its root outside `Λ_X`
  (`existsUnique_isBoxTreeGauge`).  `boxTreeGauge` is its measurable form (`measurableOrConst`, as
  for `measurableAxialMinimiser`): a Borel function with no hypothesis, and the gauge of (iv)
  where the latter exists and is unique for all data (`isBoxTreeGauge_boxTreeGauge`).
* **No wrapping.**  That `T^r_0` is a spanning tree needs that `Λ_X` does not wrap around the
  torus (`Cubes.InShortBox`).  It does, `Λ_X` lying in `X`, which `Label.IsSmallOld` asks not to
  wrap (our reading of `def:treated-components`(i), `IsSmallOld.inShortBox`, ledger #481;
  `IsSmallOld.inShortBox_treatedBox`).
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

@[expose] public section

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

variable {ℓ P X} in
/-- The intermediate boxes `Q i = P_{n+1-i}` are exactly `Z''_i` (Core, `def:box-fluctuation`).
The bottom box is instead the enlarged neighbourhood of `W_h`. -/
theorem boxShell_succ_sub_eq_reducedRegion {i : ℕ} (hi : P.oldOrder n < i) (hin : i ≤ n) :
    ℓ.boxShell P X (n + 1 - i) = ℓ.reducedRegion P X i := by
  unfold OperationParams.oldOrder at hi
  rw [boxShell_of_pos_of_le ℓ X (by omega) (by omega)]
  congr 1
  omega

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

/-! ### `T^r_0` as the tree of the layers of nested boxes -/

variable {ℓ P X} in
/-- The points of the layers in `P_0 \ P_{N+1}` are those of the layers of the boxes
`Q_i = P_{n+1-i}` (`Scales.layerPoints`). -/
theorem layerPoints_boxShell :
    C.toScales.layerPoints (P.oldOrder n) n (fun i ↦ ℓ.boxShell P X (n + 1 - i)) =
      ℓ.boxVertices P X := by
  ext x
  rw [mem_coe, mem_boxVertices]
  refine exists_congr fun i ↦ exists_congr fun hi ↦ and_congr_right fun _ ↦
    and_congr_right fun hin ↦ ?_
  simp only [Scales.layer, Nat.add_sub_add_right, Nat.sub_add_comm hin]
  rfl

variable {ℓ P X} in
/-- `T^r_0` is the tree of the layers of the boxes `Q_i = P_{n+1-i}` (`Scales.layerTree`). -/
theorem layerTree_boxShell (R : SignedPerm (Fin 4)) {i : ℕ} (hi : i ≤ C.k)
    (hh : P.oldOrder n ≤ i) (hin : i ≤ n) :
    C.toScales.layerTree (P.oldOrder n) n (fun i ↦ ℓ.boxShell P X (n + 1 - i))
      (fun _ ↦ LatticeSymm.ofSignedPerm R) i hi = ℓ.boxTree P X R i hi := by
  rw [boxTree, ite_eq_left ⟨hh, hin⟩]
  simp only [Scales.layerTree, Nat.add_sub_add_right, Nat.sub_add_comm hin]
  rfl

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

/-! ### The gauge of `def:box-fluctuation`(iv) for a small and old component -/

namespace IsSmallOld

variable {P : OperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : ℓ.IsSmallOld P X)
  (hL : 28 ≤ C.L)

include hX hL in
/-- **The margins of consecutive sets `P_q`** (Core, `def:reduced-regions` and
`lem:reduced-regions`(i), (iii)): for `0 ≤ q ≤ N` the set `P_{q+1}` is farther than `a_{n-q+1}`,
the length of a bond of the next scale after that of the layer `P_q \ P_{q+1}`, from the
complement of `P_q`.  For `q = 0` and `q = N` one or two layers of cubes separate the sets, for
`0 < q < N` this is the separation of the reduced domains (`distGE_reducedRegion_succ`). -/
theorem distGE_boxShell_succ {q : ℕ} (hq : q ≤ P.depth) :
    DistGE (C.L ^ (n - q + 1) + 1) (ℓ.boxShell P X (q + 1)) (ℓ.boxShell P X q)ᶜ := by
  have h0 := hX.isActive.oldOrder_lt_baseOrder
  have h1 := hX.isActive.baseOrder_add_one_lt
  have hN := hX.isActive.depth_lt
  have hN1 := P.one_le_depth
  have hh : P.oldOrder n + P.depth = n := by unfold OperationParams.oldOrder; omega
  have hM : 2 * C.L ≤ C.M := by
    have : C.L ^ 2 ≤ C.M := Nat.pow_le_pow_right C.L_pos (by have := C.eM₂_add_two_le; omega)
    nlinarith
  have hp (i : ℕ) : 0 < C.L ^ i := pow_pos C.L_pos i
  have hpow (i : ℕ) : 2 * C.L ^ (i + 1) ≤ C.M * C.L ^ i := by
    rw [pow_succ']
    nlinarith [hp i]
  rcases Nat.eq_zero_or_pos q with rfl | hq0
  · rw [boxShell_of_pos_of_le ℓ X Nat.one_pos hN1, boxShell_zero, Nat.sub_zero,
      Nat.sub_add_cancel (by omega), hX.reducedRegion_self]
    refine (distGE_oldNbhd (by omega) 3 1).mono ?_ Subset.rfl Subset.rfl
    rw [hX.M_mul_R_mul_pow_baseOrder_succ_eq, one_mul]
    have := hpow n
    have := hp (n + 1)
    omega
  rcases hq.lt_or_eq with hq | rfl
  · rw [boxShell_of_pos_of_le ℓ X (Nat.succ_pos q) hq, boxShell_of_pos_of_le ℓ X hq0 hq.le,
      show n - (q + 1) + 1 = n - q by omega]
    refine (hX.distGE_reducedRegion_succ hL (j := n - q) (by omega) (by omega)).mono ?_
      Subset.rfl Subset.rfl
    have := hpow (n - q)
    rw [mul_assoc]
    omega
  · rw [boxShell_of_depth_lt ℓ X (Nat.lt_succ_self _), boxShell_of_pos_of_le ℓ X hq0 le_rfl,
      show n - P.depth + 1 = P.oldOrder n + 1 by omega,
      reducedRegion_of_le_baseOrder (Nat.lt_succ_self _) h0 (by omega), Nat.succ_sub_one]
    refine (distGE_oldNbhd (by omega) 1 2).mono ?_ Subset.rfl Subset.rfl
    have h3 : 0 < C.M * C.R (P.oldOrder n + 1) :=
      Nat.mul_pos (pow_pos C.L_pos _) (pow_pos C.L_pos _)
    have := hp (P.oldOrder n + 1)
    nlinarith

include hX hL in
/-- **The sets `P_{N+1} ⊂ P_N ⊂ … ⊂ P_0` are nested boxes with the margins of the tree of their
layers** (Core, `def:reduced-regions`, `lem:reduced-regions`(i)–(iii)): with `Q_i = P_{n-i+1}`
for `h ≤ i ≤ n + 1`, `Q_i` is farther than `a_{i+1}` from the complement of `Q_{i+1}`. -/
theorem isLayerBoxes_boxShell :
    C.toScales.IsLayerBoxes (P.oldOrder n) n fun i ↦ ℓ.boxShell P X (n + 1 - i) := by
  have h0 := hX.isActive.oldOrder_lt_baseOrder
  have h1 := hX.isActive.baseOrder_add_one_lt
  have hN := hX.isActive.depth_lt
  have hh : P.oldOrder n + P.depth = n := by unfold OperationParams.oldOrder; omega
  have hN1 := P.one_le_depth
  -- the three kinds of boxes
  have hfirst : ℓ.boxShell P X (n + 1 - P.oldOrder n) = ℓ.oldNbhd X (P.oldOrder n) 1 :=
    boxShell_of_depth_lt ℓ X (by omega)
  have hlast : ℓ.boxShell P X (n + 1 - (n + 1)) = ℓ.treatedBox P X := by
    rw [Nat.sub_self, boxShell_zero]
  refine ⟨by omega, ℓ.ord_le, fun i hi hin ↦ ?_, ?_, ?_, fun i hi hin hik ↦ ?_, ?_,
    fun i hi hin ↦ ?_⟩
  · rcases hin.eq_or_lt with rfl | hin
    · simpa only [hlast] using hX.isBox_treatedBox
    rcases hi.eq_or_lt with rfl | hi
    · simpa only [hfirst] using hX.isBox_oldNbhd le_rfl (by omega) 1
    · simpa only [boxShell_succ_sub_eq_reducedRegion hi (by omega : i ≤ n)] using
        hX.isBox_reducedRegion hi (by omega)
  · simpa only [hfirst] using
      (hX.inter_Z_nonempty le_rfl (by omega)).mono (inter_Z_subset_oldNbhd (by omega) 1)
  · simpa only [hlast] using hX.inShortBox_treatedBox
  · rcases hi.eq_or_lt with rfl | hi
    · simp only [hfirst]
      exact (isUnion_oldNbhd (by omega) 1).of_dvd
        ((CubeSystem.cells_side_dvd_pi hik).trans (C.pi_side_dvd_r_of_le (Nat.le_succ _) _))
    · simp only [boxShell_succ_sub_eq_reducedRegion hi hin]
      exact (hX.isUnion_reducedRegion hi hin).of_dvd (CubeSystem.cells_side_dvd_pi hik)
  · simp only [hlast]
    exact hX.isUnion_treatedBox.of_dvd (CubeSystem.cells_side_dvd_pi ℓ.ord_le)
  · have key := hX.distGE_boxShell_succ hL (q := n - i) (by omega)
    rw [Nat.sub_sub_self hin, ← Nat.sub_add_comm hin, ← Nat.add_sub_add_right n 1 i] at key
    exact key.mono (Nat.le_succ _) Subset.rfl Subset.rfl

include hX hL in
/-- **Every bond of `T^r_0` belongs to the layer of its own scale in `𝐁^{(N)}`** (Core, remark
after `def:box-fluctuation` and the convention after `def:sequence`). A bond of scale `i` meets
`Ω''_i` and avoids `Ω''_{i+1}`. The link crossing into the next smaller box is counted at the
outer scale. At `i = h` we only need `X ∖ Ω_h ⊆ W_h` from `lem:reduced-regions`(iii). -/
theorem boxTree_subset_layerBonds (R : SignedPerm (Fin 4)) (i : ℕ) (hi : i ≤ C.k) :
    ℓ.boxTree P X R i hi ⊆ (hX.stageSeq hL P.depth).layerBonds i hi := by
  intro b hb
  by_cases h : P.oldOrder n ≤ i ∧ i ≤ n
  swap
  · simp [boxTree_eq_empty_of_not h] at hb
  rw [← layerTree_boxShell R hi h.1 h.2] at hb
  obtain ⟨x, hx, y, hxy, hy⟩ := (hX.isLayerBoxes_boxShell hL).ends_of_mem_layerTree h.1 h.2 hb
  obtain ⟨-, hxQ, hxQ'⟩ := Scales.mem_layer.mp hx
  have hxX := hX.boxShell_subset_of_le (Nat.zero_le _) hxQ
  rw [boxShell_zero] at hxX
  have hxΩ : x ∈ ℓ.reducedΩ P X i := by
    have hx' := hX.treatedBox_subset_unionSites hxX
    rcases h.1.eq_or_lt with he | hlt
    · subst i
      rw [reducedΩ_of_le_oldOrder le_rfl]
      rw [boxShell_of_depth_lt ℓ X (by
        have := hX.isActive.depth_lt
        unfold OperationParams.oldOrder
        omega)] at hxQ'
      by_contra hnot
      exact hxQ' (oldNbhd_mono (Nat.zero_le 1)
        (hX.sdiff_Ω_oldOrder_subset (mem_sdiff.mpr ⟨hx', hnot⟩)))
    · rw [boxShell_succ_sub_eq_reducedRegion hlt h.2] at hxQ'
      exact (mem_reducedΩ_iff_of_mem_unionSites hlt hx').mpr hxQ'
  have hout (z : Site C.size) (hz : i < n → z ∈ ℓ.boxShell P X (n + 1 - (i + 1))) :
      z ∉ ℓ.reducedΩ P X (i + 1) := by
    rcases h.2.eq_or_lt with he | hlt
    · simp [reducedΩ_of_gt (by omega : n < i + 1)]
    have hz' := hz hlt
    have hi' : P.oldOrder n < i + 1 := Nat.lt_succ_of_le h.1
    rw [boxShell_succ_sub_eq_reducedRegion hi' hlt] at hz'
    exact fun hm ↦ (mem_reducedΩ_iff_of_mem_unionSites hi'
      (hX.reducedRegion_subset_unionSites _ hz')).mp hm hz'
  have hN := hX.isActive.depth_lt.le
  rw [DomainSeq.mem_layerBonds, stageSeq_Ω, stageΩ_depth hN, stageΩ_depth hN]
  rw [Scales.LowBond.ends_mk] at hxy
  rcases Sym2.eq_iff.mp hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨Or.inl hxΩ, hout _ (fun _ ↦ hxQ), hout _ hy⟩
  · exact ⟨Or.inr hxΩ, hout _ hy, hout _ (fun _ ↦ hxQ)⟩

omit [CompactSpace G.carrier] in
include hX hL in
/-- **The gauge of `def:box-fluctuation`(iv) exists and is unique** (Core, the remark after
`def:box-fluctuation`): `T^r_0` is a spanning tree of the points of the layers in
`P_0 \ P_{N+1}`, whose bond at the root of the tree of `(P_0, P_1)` leaves `Λ_X`; the
transformation is determined along the paths of the tree from this bond.

The remark "`T^r_0` is a spanning tree" needs that `Λ_X` does not wrap around the torus
(`inShortBox_treatedBox`, from our reading of `def:treated-components`(i), ledger #481): on a torus
of side `2L M a_n`, `L` odd in `[28, 49]`, a `Λ_X` which wrapped around it in one direction would
give a tree of `(P_0, P_1)` with a full circle of bonds, and `T^r_0` would have no bond at the
root (an argument on paper and a check by brute force of the rule of `shellTree`).

The proof: `T^r_0` is the tree of the layers of the nested boxes `P_{N+1} ⊂ … ⊂ P_0`
(`layerTree_boxShell`, `isLayerBoxes_boxShell`), which is a tree
(`Scales.IsLayerBoxes.nonempty_edgeForest`) and so fixes the gauge
(`Data.existsUnique_gauge_eq`). -/
theorem existsUnique_isBoxTreeGauge (R : SignedPerm (Fin 4)) (W₀ W : Data G C.toScales) :
    ∃! u, ℓ.IsBoxTreeGauge P X R W₀ W u := by
  obtain ⟨F⟩ := (hX.isLayerBoxes_boxShell hL).nonempty_edgeForest
    fun i ↦ LatticeSymm.ofSignedPerm R
  rw [layerPoints_boxShell] at F
  refine (existsUnique_congr fun u ↦ and_congr Iff.rfl ⟨fun h i hi b hb ↦ ?_, fun h b hb ↦ ?_⟩).1
    (Data.existsUnique_gauge_eq F W₀ W)
  · by_cases hih : P.oldOrder n ≤ i ∧ i ≤ n
    · exact h ⟨⟨i, hi⟩, b⟩ ⟨hih.1, hih.2, by rwa [layerTree_boxShell R hi hih.1 hih.2]⟩
    · simp [boxTree_eq_empty_of_not hih] at hb
  · obtain ⟨hh, hin, hb⟩ := hb
    exact h b.1 b.1.2 b.2 (by rwa [layerTree_boxShell R _ hh hin] at hb)

include hX hL in
/-- **The gauge of `def:box-fluctuation`(iv)**: the transformation `boxTreeGauge` is trivial off
the points of the layers, and after it the data equal the reference data on `T^r_0`. -/
theorem isBoxTreeGauge_boxTreeGauge (R : SignedPerm (Fin 4)) (W₀ W : Data G C.toScales) :
    ℓ.IsBoxTreeGauge P X R W₀ W (ℓ.boxTreeGauge P X R (W₀, W)) :=
  Label.isBoxTreeGauge_boxTreeGauge (hX.existsUnique_isBoxTreeGauge hL R) W₀ W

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
the layers** (`V'` is conjugated on `𝐁₀`). -/
theorem boxFluctuationTest_gauge_reference
    (R : SignedPerm (Fin 4))
    (W₀ W : Data G C.toScales) {w : Site C.size → G.carrier}
    (hw : ∀ x ∉ ℓ.boxVertices P.toOperationParams X, w x = 1) :
    hX.boxFluctuationTest hL R (W₀.gauge w) W = hX.boxFluctuationTest hL R W₀ W := by
  have H := hX.existsUnique_isBoxTreeGauge (G := G) hL R
  refine hX.boxFluctuationTest_eq_of_forall_iff hL fun i hi b _ ↦ ?_
  rw [IsBoxBondSmall, IsBoxBondSmall, bondDeviation_boxGaugedData_gauge_reference H W₀ W hw hi,
    norm_boxFluctuation_gauge_reference H W₀ W hw hi]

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
