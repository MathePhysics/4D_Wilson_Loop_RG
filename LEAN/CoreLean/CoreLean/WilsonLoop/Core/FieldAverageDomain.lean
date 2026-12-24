module

public import CoreLean.WilsonLoop.Core.BlockAverageLocality
public import CoreLean.WilsonLoop.Core.MinimalSequence

@[expose] public section

/-!
# The averages of the fine lattice and the domain read by the constraints of the layers

The averages `M^j` of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`, `def:average`)
of a gauge field on the fine lattice, and the closed domains on which the averages
read by the constraints of the variational problem (`def:regular-fields`(ii), `def:support`) are
continuous.

## The domain of the averages read by the constraints

The average is not continuous: it jumps where a loop leaves the ball of radius `r_G`.  The set
`𝔙_W(V)` of `def:regular-fields`(ii) is therefore not closed in general.  Its constraints read
the averages `M^i(U)(c)` only at the bonds `c` of the layers with both ends in `W`, and only at
the orders `i` of the layers.  By the locality of the average
(`CoreLean.WilsonLoop.continuousOn_blockAverage_apply`; `def:block-paths`: the paths of a bond
`c` run in the two blocks `B(c₋) ∪ B(c₊)`), `M^{i+1}(U)(c)` reads `M^i(U)` only on the bonds of
the two blocks of `c`, and so `M^i(U)(c)` reads only the averages of the orders `l + 1 ≤ i` at
the bonds of `T^{(l+1)}` with both ends in the blocks `B^i(c₋) ∪ B^i(c₊)` of order `i`
(`CoreLean.WilsonLoop.Scales.bondCells`).  The set `fineAvgDomainOn X i` of the fine fields at
which these averages take the first branch of `eq:average`, for a union `X` of cells of
`T^{(i)}`, is closed, and the averages read are continuous on it
(`CoreLean.WilsonLoop.isClosed_fineAvgDomainOn_and_continuousOn`).  The domain
`𝒪_W = layerAvgDomain D W` asks it on the blocks of every bond of a layer with both ends in `W`,
and nowhere else; it is closed for every sequence and every `W`
(`CoreLean.WilsonLoop.isClosed_layerAvgDomain`).

In the Core every estimate concerns fields in `𝒪` (the remark after `def:average`, and
`lem:average-domain`).  That `𝔘_W(α)` lies in `𝒪_W` for `α ≤ c₂`, uniformly in the order, is
`CoreLean.WilsonLoop.extend_mem_layerAvgDomain` (with `prop:regular-averages`(ii)), for a sequence
with `RM ≥ 2L`, `W` a union of cells of `T^{(j)}` and `Ω_{j+1} = ∅`; the existence
theorem `CoreLean.WilsonLoop.exists_isMinimal_of_nonempty` takes the inclusion as a hypothesis.
(An earlier `𝒪_W` asked the first branch at every bond of `T^{(i)}`, `i ≤ j`, with both ends in
`W`; near `∂W`, where a field of `𝔘_W(α)` is only known to have plaquettes at most `α`, this
needed a smallness condition depending on `j`.)

The global set `CoreLean.WilsonLoop.avgDomain` (the first branch at every bond of every step,
`Core/BlockAverageLocality.lean`) is not used for the problem on a support, since it asks the
first branch at bonds the constraints do not read, where it fails in general.

## The model

The average of order `j` is `CoreLean.WilsonLoop.averagePow`, which reads a field of the lattice
with `fineSize L (cellNum j) j` sites per side; this is the fine lattice, and
`CoreLean.WilsonLoop.GField.cast` transports the fields along the equality of the sizes.  These
averages are upstream's `CoreLean.MultiscaleAverages.Mpow` on its lattices
`nn h m_𝕋 k j = cellNum j` (`CoreLean.WilsonLoop.toConfig_fieldAverage_cast`, in
`Core/MultiscaleBridge.lean`).

## Main definitions

* `CoreLean.WilsonLoop.fieldAverage S hr j`: `M^j` from the fine lattice to `T^{(j)}`.
* `CoreLean.WilsonLoop.stepAverage S hr j`: `M` from `T^{(j)}` to `T^{(j+1)}`.
* `CoreLean.WilsonLoop.fineAvgDomainOn`: the domain of the averages read on a set `X` up to the
  order `j`.
* `CoreLean.WilsonLoop.layerAvgDomain`: the domain `𝒪_W` of the averages read by the constraints
  of the layers, for fine fields.

## Main statements

* `CoreLean.WilsonLoop.fieldAverage_succ`, `fieldAverage_succ_eq_stepAverage`:
  `M^{i+1} = M ∘ M^i` for the averages of the fine lattice.
* `CoreLean.WilsonLoop.toConfig_stepAverage`: `stepAverage` is `Config.blockAverage` on the unit
  lattice of `T^{(j+1)}`.
* `CoreLean.WilsonLoop.isClosed_fineAvgDomainOn_and_continuousOn`: the domain of the averages
  read on a union of cells is closed and the averages read are continuous on it.
* `CoreLean.WilsonLoop.isClosed_layerAvgDomain`,
  `CoreLean.WilsonLoop.continuousOn_fieldAverage_layerAvgDomain`: the same for `𝒪_W`.
* `CoreLean.WilsonLoop.fineAvgDomainOn_subset_layerAvgDomain`: for a union `W` of cells of
  `T^{(j)}` with `Ω_{j+1} = ∅`, the domain read on `W` up to the order `j` lies in `𝒪_W`.

## Implementation notes

The basic API of the scales is in `Core/Scales.lean` and `Core/MinimalSequence.lean`.  Three
lemmas on the scales stay here: `CoreLean.WilsonLoop.Scales.fineSize_cellNum` reads
`CoreLean.WilsonLoop.fineSize` (`Proof/IteratedAverage.lean`),
`CoreLean.WilsonLoop.Scales.centre_natCast_val_mem` reads the blocks
`CoreLean.WilsonLoop.blockPair` of a bond (`Core/BlockAverageLocality.lean`), and
`CoreLean.WilsonLoop.Scales.cubeOf_centre_natCast_val` (the nesting of the cells, used only by
the latter) stays with it: moved to another module, the auxiliary proof terms which the
statements of `fieldAverage_succ` and `fineAvgDomainOn_succ` share with it would be renamed.

## References

* Core, `def:average`, `eq:average`, `def:block-paths`, `def:regular-fields`(ii),
  `def:support`, `lem:average-domain`.
-/

open Finset

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ}

/-! ### The averages from the fine lattice -/

namespace Scales

variable (S : Scales)

/-- The lattice `j` steps finer than `T^{(j)}` is the fine lattice. -/
theorem fineSize_cellNum {j : ℕ} (hj : j ≤ S.mT + S.k) :
    S.size = fineSize S.L (S.cellNum j) j := by
  rw [fineSize_eq, S.L_pow_mul_cellNum hj]

end Scales

/-! ### The averages of the orders read on a set -/

section FieldAverage

variable {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} (S : Scales) (hr : G.IsLogRadius r)

/-- The point of `T^{(i)}` of a site of the lattice `L (ℓ_𝕋/a_{i+1})` lies, as a fine site, in
the cell of `T^{(i+1)}` of the block of `T^{(i+1)}` of the site: the cells of the scales are
nested. -/
theorem Scales.cubeOf_centre_natCast_val {i : ℕ} (hi : i + 1 ≤ S.k)
    (w : Site (S.L * S.cellNum (i + 1))) :
    (S.cells (i + 1) hi).cubeOf
        ((S.cells i (by omega)).centre fun σ ↦ ((w σ).val : ZMod (S.cellNum i))) =
      fun σ ↦ blockIdx S.L (S.cellNum (i + 1)) (w σ) := by
  funext σ
  have h1 : S.L ^ i * S.cellNum i = S.size := S.L_pow_mul_cellNum (by omega)
  have h2 : S.L * S.cellNum (i + 1) = S.cellNum i := S.L_mul_cellNum_succ (by omega)
  have hv : (((w σ).val : ZMod (S.cellNum i))).val = (w σ).val := by
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt ((w σ).val_lt.trans_eq h2)]
  change blockIdx (S.L ^ (i + 1)) (S.cellNum (i + 1))
    (blockCtr (S.L ^ i) ((w σ).val : ZMod (S.cellNum i)) : ZMod S.size) = _
  rw [pow_succ, ← blockIdx_blockIdx h1 h2 S.odd_L.pow S.odd_L, blockIdx_blockCtr h1 S.odd_L.pow]
  simp only [blockIdx, hv]

/-- If `W` is a union of cells of `T^{(j)}`, `i + 1 ≤ j`, and `y` is a site of `T^{(i+1)}` whose
centre lies in `W`, then every site of `T^{(i)}` in the block of `y` (read on the lattice
`L (ℓ_𝕋/a_{i+1})`) is a centre in `W`. -/
theorem Scales.centre_natCast_val_mem_of_blockIdx {W : Finset (Site S.size)} {j : ℕ}
    (hj : j ≤ S.k) (hW : (S.cells j hj).IsUnion W) {i : ℕ} (hij : i + 1 ≤ j)
    {y : Site (S.cellNum (i + 1))} (hy : (S.cells (i + 1) (by omega)).centre y ∈ W)
    {w : Site (S.L * S.cellNum (i + 1))}
    (hw : ∀ σ, blockIdx S.L (S.cellNum (i + 1)) (w σ) = y σ) :
    (S.cells i (by omega)).centre (fun σ ↦ ((w σ).val : ZMod (S.cellNum i))) ∈ W := by
  have hik : i + 1 ≤ S.k := by omega
  have hW' : (S.cells (i + 1) hik).IsUnion W := hW.of_dvd (Scales.grid_side_dvd _ _ hij)
  refine hW' _ hy (CubeGrid.mem_sites.2 ?_)
  rw [S.cubeOf_centre_natCast_val hik w]
  exact (funext hw).trans (CubeGrid.cubeOf_centre (g := S.cells (i + 1) hik) y).symm

/-- **The sites of `T^{(i)}` of the two blocks of a bond of `T^{(i+1)}` have their centres in the
blocks of the bond**: a site of the two blocks `B(c₋) ∪ B(c₊)` of a bond `c` of `T^{(i+1)}`, read on
the lattice `L (ℓ_𝕋/a_{i+1})`, is a site of `T^{(i)}` whose centre lies in the blocks
`B^{i+1}(c₋) ∪ B^{i+1}(c₊)` of order `i + 1` (`Scales.bondCells`): the cells of the scales are
nested (`Scales.cubeOf_centre_natCast_val`). -/
theorem Scales.centre_natCast_val_mem_bondCells {i : ℕ} (hi : i + 1 ≤ S.k) {μ : Fin 4}
    {y : Site (S.cellNum (i + 1))} {w : Site (S.L * S.cellNum (i + 1))}
    (hw : blockPair S.L μ y w) :
    (S.cells i (by omega)).centre (fun σ ↦ ((w σ).val : ZMod (S.cellNum i))) ∈
      S.bondCells hi (μ, y) := by
  rw [Scales.mem_bondCells, S.cubeOf_centre_natCast_val hi w]
  rcases blockIdx_of_blockPair S.odd_L hw with h | h
  · exact Or.inl (funext h)
  · exact Or.inr (funext h)

/-- If `W` is a union of cells of `T^{(j)}` and both ends of a bond of `T^{(i+1)}`, `i + 1 ≤ j`,
are centres in `W`, then the sites of `T^{(i)}` of the two blocks of the bond are centres in
`W`. -/
theorem Scales.centre_natCast_val_mem {W : Finset (Site S.size)} {j : ℕ} (hj : j ≤ S.k)
    (hW : (S.cells j hj).IsUnion W) {i : ℕ} (hij : i + 1 ≤ j) {μ : Fin 4}
    {y : Site (S.cellNum (i + 1))} (hy : (S.cells (i + 1) (by omega)).centre y ∈ W)
    (hy' : (S.cells (i + 1) (by omega)).centre (y + unit _ μ) ∈ W)
    {w : Site (S.L * S.cellNum (i + 1))} (hw : blockPair S.L μ y w) :
    (S.cells i (by omega)).centre (fun σ ↦ ((w σ).val : ZMod (S.cellNum i))) ∈ W := by
  rcases blockIdx_of_blockPair S.odd_L hw with h | h
  · exact S.centre_natCast_val_mem_of_blockIdx hj hW hij hy h
  · exact S.centre_natCast_val_mem_of_blockIdx hj hW hij hy' h

/-- The average `M^j` of order `j` of a gauge field on the fine lattice, a gauge field on
`T^{(j)}` (Core, `def:average`). -/
def fieldAverage (j : ℕ) (hj : j ≤ S.k) (V : GField G S.size) : GField G (S.cellNum j) :=
  averagePow G hr S.L j (V.cast (S.fineSize_cellNum (by omega)))

/-- The average `M^j` of order `j` is a Borel function of the field (`measurable_averagePow`). -/
@[fun_prop]
theorem measurable_fieldAverage (j : ℕ) (hj : j ≤ S.k) :
    Measurable (fieldAverage (G := G) S hr j hj) :=
  (measurable_averagePow G hr S.L j).comp (GField.continuous_cast _).measurable

/-- **The averages of the trivial gauge field are trivial** (Core, `def:average`;
`averagePow_one`). -/
@[simp]
theorem fieldAverage_one (j : ℕ) (hj : j ≤ S.k) :
    fieldAverage S hr j hj (1 : GField G S.size) = 1 := by
  rw [fieldAverage, GField.cast_one, averagePow_one]

/-- **`M^{i+1} = M ∘ M^i`** for the averages of the fine lattice. -/
theorem fieldAverage_succ {i : ℕ} (hi : i + 1 ≤ S.k) (V : GField G S.size) :
    fieldAverage S hr (i + 1) hi V = blockAverage G hr S.L
      ((fieldAverage S hr i (by omega) V).cast (S.L_mul_cellNum_succ (by omega)).symm) := by
  unfold fieldAverage
  rw [averagePow_succ', ← averagePow_cast hr S.L (S.L_mul_cellNum_succ (by omega)).symm,
    GField.cast_cast, GField.cast_cast]

/-- **The average `M` from `T^{(j)}` to `T^{(j+1)}`** (Core, `def:average`): the block average of
a gauge field on `T^{(j)}`, a lattice with `L` times as many points on a side as `T^{(j+1)}`. -/
def stepAverage (j : ℕ) (hj : j + 1 ≤ S.k) (V : GField G (S.cellNum j)) :
    GField G (S.cellNum (j + 1)) :=
  blockAverage G hr S.L (V.cast (S.L_mul_cellNum_succ (by omega)).symm)

/-- The average `M` from `T^{(j)}` to `T^{(j+1)}` is the average `Config.blockAverage` of the
configuration of the field read on the unit lattice of `T^{(j+1)}` (as `evaluationConfig`). -/
theorem toConfig_stepAverage (j : ℕ) (hj : j + 1 ≤ S.k) (V : GField G (S.cellNum j)) :
    (stepAverage S hr j hj V).toConfig =
      (V.cast (S.L_mul_cellNum_succ (by omega)).symm).toConfig.blockAverage r S.L :=
  rfl

/-- The average `M` from `T^{(j)}` to `T^{(j+1)}` is a Borel function of the field. -/
theorem measurable_stepAverage (j : ℕ) (hj : j + 1 ≤ S.k) :
    Measurable (stepAverage (G := G) S hr j hj) :=
  (measurable_blockAverage G hr S.L).comp (GField.continuous_cast _).measurable

/-- **`M^{i+1} = M ∘ M^i`**, with the average `M` from `T^{(i)}` to `T^{(i+1)}`. -/
theorem fieldAverage_succ_eq_stepAverage {i : ℕ} (hi : i + 1 ≤ S.k) (V : GField G S.size) :
    fieldAverage S hr (i + 1) hi V = stepAverage S hr i hi (fieldAverage S hr i (by omega) V) :=
  fieldAverage_succ S hr hi V

/-- **The domain of the averages read on a set `W` of fine sites up to the order `j`** (Core,
`def:average`): the fields of the fine lattice at which, for every order
`i + 1 ≤ j`, the average of order `i + 1` takes the first branch of `eq:average` at every bond of
`T^{(i+1)}` both of whose ends are centres in `W`; that is, `⋂_c 𝒪_c` over these bonds `c`, for
the field `M^i(U)` of `T^{(i)}`.  It reads neither the orders above `j` nor the bonds with an end
off `W`.  When `W` is a union of cells of `T^{(j)}`, it is closed and the averages of the orders
`i ≤ j` at the bonds of `T^{(i)}` with both ends in `W` are continuous on it
(`CoreLean.WilsonLoop.isClosed_fineAvgDomainOn_and_continuousOn`). -/
def fineAvgDomainOn (W : Finset (Site S.size)) (j : ℕ) (hj : j ≤ S.k) :
    Set (GField G S.size) :=
  {V | ∀ i (hi : i < j) (μ : Fin 4) (y : Site (S.cellNum (i + 1))),
    (S.cells (i + 1) (by omega)).centre y ∈ W →
      (S.cells (i + 1) (by omega)).centre (y + unit _ μ) ∈ W →
        ((fieldAverage S hr i (by omega) V).cast
          (S.L_mul_cellNum_succ (by omega)).symm).toConfig.AvgLoopsAt r S.L μ y}

theorem fineAvgDomainOn_zero (W : Finset (Site S.size)) :
    fineAvgDomainOn S hr W 0 (Nat.zero_le _) = Set.univ :=
  Set.eq_univ_of_forall fun _ i hi ↦ absurd hi (Nat.not_lt_zero i)

theorem fineAvgDomainOn_succ (W : Finset (Site S.size)) {m : ℕ} (hm : m + 1 ≤ S.k) :
    fineAvgDomainOn S hr W (m + 1) hm = fineAvgDomainOn S hr W m (by omega) ∩
      ⋂ (μ : Fin 4) (y : Site (S.cellNum (m + 1)))
        (_ : (S.cells (m + 1) hm).centre y ∈ W)
        (_ : (S.cells (m + 1) hm).centre (y + unit _ μ) ∈ W),
        {V | ((fieldAverage S hr m (by omega) V).cast
          (S.L_mul_cellNum_succ (by omega)).symm).toConfig.AvgLoopsAt r S.L μ y} := by
  ext V
  simp only [fineAvgDomainOn, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
  refine ⟨fun h ↦ ⟨fun i hi ↦ h i (by omega), fun μ y hy hy' ↦ h m (by omega) μ y hy hy'⟩,
    fun h i hi ↦ ?_⟩
  rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
  · exact h.1 i hi
  · exact h.2

theorem fineAvgDomainOn_anti (W : Finset (Site S.size)) {m j : ℕ} (hmj : m ≤ j) (hj : j ≤ S.k) :
    fineAvgDomainOn S hr W j hj ⊆ fineAvgDomainOn S hr W m (hmj.trans hj) :=
  fun _ hV i hi ↦ hV i (by omega)

/-- The domain of the averages read on a set is antitone in the set: a smaller set reads fewer
bonds. -/
theorem fineAvgDomainOn_subset_of_subset {X W : Finset (Site S.size)} (h : X ⊆ W) {j : ℕ}
    (hj : j ≤ S.k) : fineAvgDomainOn S hr W j hj ⊆ fineAvgDomainOn S hr X j hj :=
  fun _ hV i hi μ y hy hy' ↦ hV i hi μ y (h hy) (h hy')

/-- **The domain of the averages read on `W` is closed, and the averages read are continuous on
it**: if `W` is a union of cells of `T^{(j)}`, then `fineAvgDomainOn W m` is closed for `m ≤ j`,
and for `i ≤ m` the value `M^i(U)(c)` at a bond `c` of `T^{(i)}` with both ends in `W` is a
continuous function of `U` on it.  The proof is the locality of the average
(`CoreLean.WilsonLoop.continuousOn_blockAverage_apply`): `M^{i+1}(U)(c)` reads `M^i(U)` only on
the bonds of the two blocks of `c`, whose ends are centres in `W`. -/
theorem isClosed_fineAvgDomainOn_and_continuousOn {W : Finset (Site S.size)} {j : ℕ}
    (hj : j ≤ S.k) (hW : (S.cells j hj).IsUnion W) :
    ∀ m (hm : m ≤ j), IsClosed (fineAvgDomainOn S hr W m (hm.trans hj)) ∧
      ∀ i (hi : i ≤ m) (μ : Fin 4) (y : Site (S.cellNum i)),
        (S.cells i (by omega)).centre y ∈ W → (S.cells i (by omega)).centre (y + unit _ μ) ∈ W →
          ContinuousOn (fun V ↦ fieldAverage S hr i (by omega) V μ y)
            (fineAvgDomainOn S hr W m (hm.trans hj))
  | 0, _ => by
    rw [fineAvgDomainOn_zero]
    refine ⟨isClosed_univ, fun i hi μ y _ _ ↦ ?_⟩
    obtain rfl : i = 0 := by omega
    exact ((continuous_apply y).comp ((continuous_apply μ).comp
      (GField.continuous_cast _))).continuousOn
  | m + 1, hm => by
    obtain ⟨hC, hc⟩ := isClosed_fineAvgDomainOn_and_continuousOn hj hW m (by omega)
    have hmk : m + 1 ≤ S.k := by omega
    have hn := S.two_le_cellNum (m + 1)
    have h2 : S.L * S.cellNum (m + 1) = S.cellNum m := S.L_mul_cellNum_succ (by omega)
    have hf : ∀ (μ : Fin 4) (y : Site (S.cellNum (m + 1))),
        (S.cells (m + 1) hmk).centre y ∈ W → (S.cells (m + 1) hmk).centre (y + unit _ μ) ∈ W →
        ∀ σ w, blockPair S.L μ y w → blockPair S.L μ y (w + unit _ σ) →
          ContinuousOn (fun V ↦ (fieldAverage S hr m (by omega) V).cast h2.symm σ w)
            (fineAvgDomainOn S hr W m (by omega)) := by
      intro μ y hy hy' σ w hw hw'
      simp only [GField.cast_apply]
      refine hc m le_rfl σ _ (S.centre_natCast_val_mem hj hW (by omega) hy hy' hw) ?_
      convert S.centre_natCast_val_mem hj hW (by omega) hy hy' hw' using 2
      exact congrArg _ (natCast_val_add_unit h2 w σ).symm
    rw [fineAvgDomainOn_succ S hr W hmk]
    refine ⟨?_, fun i hi μ y hy hy' ↦ ?_⟩
    · refine isClosed_inter_iInter_of_inter hC fun μ ↦ isClosed_inter_iInter_of_inter hC fun y ↦
        isClosed_inter_iInter_of_inter hC fun hy ↦ isClosed_inter_iInter_of_inter hC fun hy' ↦ ?_
      exact isClosed_inter_avgLoopsAt S.odd_L hn μ y hC (hf μ y hy hy')
    rcases Nat.lt_or_ge i (m + 1) with h | h
    · exact (hc i (by omega) μ y hy hy').mono Set.inter_subset_left
    obtain rfl : i = m + 1 := by omega
    have e : (fun V ↦ fieldAverage S hr (m + 1) (by omega) V μ y) = fun V ↦
        blockAverage G hr S.L ((fieldAverage S hr m (by omega) V).cast h2.symm) μ y :=
      funext fun V ↦ by rw [fieldAverage_succ]
    rw [e]
    refine continuousOn_blockAverage_apply hr S.odd_L hn μ y
      (fun σ w hw hw' ↦ (hf μ y hy hy' σ w hw hw').mono Set.inter_subset_left) fun V hV ↦ ?_
    simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq] at hV
    exact hV.2 μ y hy hy'

/-- The domain of the averages read on a union `W` of cells of `T^{(j)}` up to the order `j` is
closed. -/
theorem isClosed_fineAvgDomainOn {W : Finset (Site S.size)} {j : ℕ} (hj : j ≤ S.k)
    (hW : (S.cells j hj).IsUnion W) : IsClosed (fineAvgDomainOn S hr W j hj) :=
  (isClosed_fineAvgDomainOn_and_continuousOn S hr hj hW j le_rfl).1

/-- On the domain of the averages read on a union `W` of cells of `T^{(j)}`, the average of an
order `i ≤ j` at a bond of `T^{(i)}` with both ends in `W` is continuous. -/
theorem continuousOn_fieldAverage_apply {W : Finset (Site S.size)} {j : ℕ} (hj : j ≤ S.k)
    (hW : (S.cells j hj).IsUnion W) {i : ℕ} (hij : i ≤ j) (μ : Fin 4) (y : Site (S.cellNum i))
    (hy : (S.cells i (by omega)).centre y ∈ W)
    (hy' : (S.cells i (by omega)).centre (y + unit _ μ) ∈ W) :
    ContinuousOn (fun V ↦ fieldAverage S hr i (by omega) V μ y) (fineAvgDomainOn S hr W j hj) :=
  (isClosed_fineAvgDomainOn_and_continuousOn S hr hj hW j le_rfl).2 i hij μ y hy hy'

/-- On the domain of the averages read on the blocks of order `i` of the ends of a bond `c` of
`T^{(i)}`, the average `M^i(U)(c)` is continuous. -/
theorem continuousOn_fieldAverage_bondCells {i : ℕ} (hi : i ≤ S.k)
    (b : Fin 4 × Site (S.cellNum i)) :
    ContinuousOn (fun V ↦ fieldAverage S hr i hi V b.1 b.2)
      (fineAvgDomainOn S hr (S.bondCells hi b) i hi) :=
  continuousOn_fieldAverage_apply S hr hi (S.isUnion_bondCells hi b) le_rfl b.1 b.2
    (S.centre_mem_bondCells_left hi b) (S.centre_mem_bondCells_right hi b)

end FieldAverage

/-! ### The domain read by the constraints of the layers -/

section LayerAvgDomain

variable {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} {S : Scales} {e : ℕ} {he : e ≤ S.mT}
  {R : ℕ} (hr : G.IsLogRadius r) (D : DomainSeq S e he R) (W : Finset (Site S.size))

/-- **The domain of the averages read by the constraints of `𝔙_W(V)`** (Core, `def:average` and
the remark after it, `def:regular-fields`(ii)): the fine fields at which, for every bond `c` of
a layer `Γ_i` with both ends in `W`, every average of an order `l + 1 ≤ i` takes the first branch
of `eq:average` at the bonds of `T^{(l+1)}` with both ends in the blocks `B^i(c₋) ∪ B^i(c₊)`
(`CoreLean.WilsonLoop.Scales.bondCells`).  By the locality of the average (`lem:average`(ii)),
these are the averages on which the constraint `M^i(U)(c) = V(c)` depends, and the only
ones: a bond of `T^{(l+1)}` which lies in no such pair of blocks is not read. -/
def layerAvgDomain : Set (GField G S.size) :=
  {V | ∀ i (hi : i ≤ S.k), ∀ b ∈ D.layerBonds i hi, (S.cells i hi).centre b.2 ∈ W →
    (S.cells i hi).centre (b.2 + unit _ b.1) ∈ W →
      V ∈ fineAvgDomainOn S hr (S.bondCells hi b) i hi}

@[simp]
theorem mem_layerAvgDomain {V : GField G S.size} :
    V ∈ layerAvgDomain hr D W ↔ ∀ i (hi : i ≤ S.k), ∀ b ∈ D.layerBonds i hi,
      (S.cells i hi).centre b.2 ∈ W → (S.cells i hi).centre (b.2 + unit _ b.1) ∈ W →
        V ∈ fineAvgDomainOn S hr (S.bondCells hi b) i hi :=
  Iff.rfl

/-- The domain of the averages read by the constraints on `W` is antitone in `W`. -/
theorem layerAvgDomain_anti {W' : Finset (Site S.size)} (h : W ⊆ W') :
    layerAvgDomain hr D W' ⊆ layerAvgDomain hr D W :=
  fun _ hV i hi b hb hb1 hb2 ↦ hV i hi b hb (h hb1) (h hb2)


variable {hr D W}

/-- **The bridge from the domain read on `W` up to the order `j`**: if `W` is a union of cells of
`T^{(j)}` and `Ω_{j+1} = ∅`, then `fineAvgDomainOn W j ⊆ layerAvgDomain D W`, since the blocks of
a bond of a layer with both ends in `W` lie in `W` and its order is at most `j`. -/
theorem fineAvgDomainOn_subset_layerAvgDomain {j : ℕ} (hj : j ≤ S.k)
    (hW : (S.cells j hj).IsUnion W) (hΩ : D.Ω (j + 1) = ∅) :
    fineAvgDomainOn S hr W j hj ⊆ layerAvgDomain hr D W := by
  intro V hV i hi b hb hb1 hb2
  have hij : i ≤ j := not_lt.1 fun h ↦ D.notMem_layerBonds_of_lt hΩ hi h b hb
  exact fineAvgDomainOn_subset_of_subset S hr
    (S.bondCells_subset hi (hW.of_dvd (Scales.grid_side_dvd _ _ hij)) hb1 hb2) _
    (fineAvgDomainOn_anti S hr W hij hj hV)

variable (hr D W) in
/-- The domain of the averages read by the constraints is closed. -/
theorem isClosed_layerAvgDomain : IsClosed (layerAvgDomain hr D W) := by
  simp only [layerAvgDomain, Set.ofPred_forall]
  exact isClosed_iInter fun i ↦ isClosed_iInter fun hi ↦ isClosed_iInter fun b ↦
    isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦
      isClosed_fineAvgDomainOn S hr hi (S.isUnion_bondCells hi b)

/-- On the domain of the averages read by the constraints, the average `M^i(U)(c)` at a bond `c`
of the layer `Γ_i` with both ends in `W` is continuous. -/
theorem continuousOn_fieldAverage_layerAvgDomain {i : ℕ} (hi : i ≤ S.k)
    {b : Fin 4 × Site (S.cellNum i)} (hb : b ∈ D.layerBonds i hi)
    (hb1 : (S.cells i hi).centre b.2 ∈ W) (hb2 : (S.cells i hi).centre (b.2 + unit _ b.1) ∈ W) :
    ContinuousOn (fun V ↦ fieldAverage S hr i hi V b.1 b.2) (layerAvgDomain hr D W) :=
  (continuousOn_fieldAverage_bondCells S hr hi b).mono fun _ hV ↦ hV i hi b hb hb1 hb2

end LayerAvgDomain

end WilsonLoop

end CoreLean
