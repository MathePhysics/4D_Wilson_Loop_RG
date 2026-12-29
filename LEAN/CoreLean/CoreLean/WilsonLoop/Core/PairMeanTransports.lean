module

public import CoreLean.WilsonLoop.Core.AveragePlaquettes
public import CoreLean.WilsonLoop.Core.BondBlocks
public import CoreLean.WilsonLoop.Core.ConeMeanTransports
public import CoreLean.WilsonLoop.Core.LayerBondBridge
public import CoreLean.WilsonLoop.Core.MultiscaleBridge
public import CoreLean.WilsonLoop.Core.UnitForm
public import CoreLean.WilsonLoop.Lattice.ConfigCastSupport

/-!
# The transports read by the operators of a pair of a regular field are means

The operators `Q`, `Q^*`, `𝖢^{(2)}`, `Q'`, `Q'^*` of a pair of a sequence of the Core
(`Continuum Limit Drafts/BALABAN_CORE.tex`, `def:operators`, `def:landau-operators`) read the
transports of the averages `M^l(𝐔)` on the cones below the bonds and the points of the layers
(`PairConcrete.Data.HasMeanTransports`).  This file proves that these transports are the means of
`lem:group-mean` when the plaquettes of the fine field are those of a regular field
(`def:regular-fields`(i): at most `a (a₀/a_j)²` in `Ω_j`) with `a` small, for a sequence with
`RM ≥ 2L`: the cone below a bond `c` of the layer `Γ_j` lies in the blocks `B^j(c₋) ∪ B^j(c₊)`,
which lie in `Ω_{j-1}` (`lem:layer-bonds`), the cone below a point of `Γ_j` lies in `Ω_j`, and on
these sets the plaquettes of the averages `M^l(𝐔)`, `l < j`, are at most `2a`
(`prop:regular-averages`(ii)), so that the transports there are means (`lem:moved-transports`(iii),
`lem:block-holonomies`) and the loops of the bonds there lie in the ball of radius `r_G`, the
domain `𝒪_c` of the average (`lem:average-domain`(i), with `c₂ ≤ α_M`).

## Main definitions

* `CoreLean.WilsonLoop.Scales.centresIn S W j`: the sites of upstream's lattice `T^{(j)}`
  (`nn h m_𝕋 k j` points per side) whose centres, as fine sites, lie in a set `W`.
* `CoreLean.WilsonLoop.meanTransportConst G r L`: the constant `min {2 c₂, (2^{12} √N L²)⁻¹}` of
  the mean transports at small plaquettes, depending on `L`, `G` and `r` only.

## Main statements

* `CoreLean.WilsonLoop.Scales.centresIn_eq_sitesWithBlocksIn` identifies the centres in a
  union of cells with the sites whose blocks lie in that union.
* `CoreLean.WilsonLoop.Scales.isBlockClosed_centresIn`: for a union `W` of cells of `T^{(J)}`,
  the sets `centresIn W l`, `l ≤ J`, are closed under the blocks (`IsBlockClosed`).
* `CoreLean.WilsonLoop.Scales.plaqBoundHS_cast_centresIn`: the plaquettes of a field of `T^{(j)}`
  whose corners are centres in `W` are those of upstream's configuration with corners in
  `centresIn W j`.
* `CoreLean.WilsonLoop.Scales.plaqBoundHS_Mpow_centresIn` and
  `CoreLean.WilsonLoop.Scales.plaqBoundHS_Mpow_sitesWithBlocksIn` bound the plaquettes of the
  averages at every order below `J` on a union of cells of order `J`.
* `CoreLean.WilsonLoop.Scales.meanTransportsConeBond_of_plaqDev_le`,
  `CoreLean.WilsonLoop.Scales.meanTransportsConeSite_of_plaqDev_le`: the cone conditions below a
  union of cells of `T^{(J)}` on which the plaquettes of the fine field are at most
  `a (a₀/a_{J-1})²`, `2a ≤ meanTransportConst G r L`.
* `CoreLean.WilsonLoop.DomainSeq.hasMeanTransports_pairData`: the transports read by the operators
  of the pair of a field with the plaquettes of a regular field are means.

## Implementation notes

* **Two lattices.**  The cone conditions are stated on upstream's lattices `nn h m_𝕋 k l` with the
  averages `Mpow`; the plaquette bounds (`prop:regular-averages`(ii)) on the lattices
  `S.cellNum l` of `Scales`, with the averages `fieldAverage`.  They are identified along
  `cellNum = nn` (`Scales.cellNum_eq_nn`, `toConfig_fieldAverage_cast`), and upstream's `up` is our
  `scaleSite L` (`Scales.up_cast_eq_cast_scaleSite`, `Core/MultiscaleBridge.lean`).  The sets
  `centresIn W l` express the plaquette bounds in terms of the grid. Both transport proofs
  use the family `sitesWithBlocksIn`, which agrees with these sets up to the order of the
  cells of `W` by `centresIn_eq_sitesWithBlocksIn`.
* **Not upstream's chain.**  Upstream's route to the same conditions goes through the averages
  `(True, LogM)` and its regional boxes (`SFAnalytic.QGood_of_boxes`); the averages of the pairs
  of the Core have the logarithm on the ball (`Average.InBall r`, `Average.logU`), and the proof
  here works with them directly.

## References

* Core, `def:operators`, `def:landau-operators`, `def:unit-form`, `def:regular-fields`(i),
  `lem:group-mean`, `lem:moved-transports`(iii), `lem:block-holonomies`, `lem:layer-bonds`,
  `prop:regular-averages`(ii).
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

variable {N : ℕ}

namespace WilsonLoop

open MultiscaleAverages BlockHolonomies LatticePaths Lattices SequenceIndex SequenceAverages

/-! ### The sites of upstream's lattices with their centres in a set -/

namespace Scales

variable (S : Scales)

/-- **The sites of upstream's lattice `T^{(j)}` whose centres lie in `W`**: the sites `z` of the
lattice with `nn h m_𝕋 k j` points per side, `j ≤ k`, whose centres `L^j z`, read on the lattice
`T^{(j)}` of `S` (`Scales.cellNum_eq_nn`), lie in the set `W` of fine sites.  For a union `W` of
cells of `T^{(J)}` and `j ≤ J`, these are the sites whose cells lie in `W`. -/
def centresIn (W : Finset (Site S.size)) (j : ℕ) : Set (Site (nn S.blockRadius S.mT S.k j)) :=
  {z | ∃ hj : j ≤ S.k,
    (S.cells j hj).centre (z.cast (cellNum_eq_nn hj).symm : Site (S.cellNum j)) ∈ W}

variable {S}

/-- A site of `T^{(j)}` of `S`, read on upstream's lattice, lies in `centresIn W j` iff its centre
lies in `W`. -/
@[simp]
theorem cast_mem_centresIn_iff {W : Finset (Site S.size)} {j : ℕ} (hj : j ≤ S.k)
    {y : Site (S.cellNum j)} :
    y.cast (cellNum_eq_nn hj) ∈ S.centresIn W j ↔ (S.cells j hj).centre y ∈ W := by
  simp only [centresIn, Set.mem_ofPred_eq, Site.cast_cast, Site.cast_rfl]
  exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨hj, h⟩⟩

/-- For a union of order-`J` cells, the sites of level `j ≤ J` with centre in the union
are precisely those whose whole block lies in it (Core, `def:grids`, `lem:layer-bonds`). -/
theorem centresIn_eq_sitesWithBlocksIn {W : Finset (Site S.size)} {J : ℕ} (hJ : J ≤ S.k)
    (hW : (S.cells J hJ).IsUnion W) {j : ℕ} (hj : j ≤ J) :
    S.centresIn W j = sitesWithBlocksIn S.torusSeqDom (Site.cast S.size_eq_nn '' ↑W) j := by
  ext z
  obtain ⟨y, rfl⟩ := Site.cast_surjective (cellNum_eq_nn (hj.trans hJ)) z
  have hu : (S.cells j (hj.trans hJ)).IsUnion W := hW.of_dvd (grid_side_dvd _ _ hj)
  exact (cast_mem_centresIn_iff (hj.trans hJ)).trans
    ((hu.centre_mem_iff y).trans (cast_mem_sitesWithBlocksIn_iff (hj.trans hJ) y).symm)

/-- **The sets `centresIn W l` are closed under the blocks** (the cells of the scales are nested):
for a union `W` of cells of `T^{(J)}`, `J ≤ k`, and `l < J`, the block `B(L y)` of half-width
`h = (L - 1)/2` of a site `y` of `T^{(l+1)}` whose centre lies in `W` consists of sites of
`T^{(l)}` whose centres lie in `W`. -/
theorem isBlockClosed_centresIn {W : Finset (Site S.size)} {J : ℕ} (hJ : J ≤ S.k)
    (hW : (S.cells J hJ).IsUnion W) : IsBlockClosed J (S.centresIn W) :=
  (isBlockClosed_sitesWithBlocksIn S.torusSeqDom _ J).congr fun _ hj ↦
    (centresIn_eq_sitesWithBlocksIn hJ hW hj).symm

/-- The sites of upstream's lattice `T^{(j)}` whose centres lie in `W` are the transports of the
sites of `T^{(j)}` of `S` whose centres lie in `W`. -/
theorem centresIn_eq_image {W : Finset (Site S.size)} {j : ℕ} (hj : j ≤ S.k) :
    S.centresIn W j = Site.cast (cellNum_eq_nn hj) '' {y | (S.cells j hj).centre y ∈ W} := by
  ext z
  obtain ⟨y, rfl⟩ := Site.cast_surjective (cellNum_eq_nn hj) z
  rw [cast_mem_centresIn_iff hj, Site.cast_mem_image_cast]
  rfl

/-- **The plaquettes on `centresIn W j`**: if the plaquettes of a gauge field `V` of `T^{(j)}`
whose corners are centres in `W` are at most `α`, then so are the plaquettes of upstream's
configuration of `V` (along `cellNum = nn`) with corners in `centresIn W j`
(`Scales.plaqBoundHS_of_forall_centre_mem`). -/
theorem plaqBoundHS_cast_centresIn {G : GaugeGroup N} {W : Finset (Site S.size)} {j : ℕ}
    (hj : j ≤ S.k) {V : GField G (S.cellNum j)} {α : ℝ}
    (hP : ∀ p : Site (S.cellNum j) × Fin 4 × Fin 4,
      DomainSeq.plaqCornerSites j hj p ⊆ W → (plaqDev V p : ℝ) ≤ α) :
    PlaqBoundHS (V.cast (cellNum_eq_nn hj)).toConfig (S.centresIn W j) α := by
  rw [GField.toConfig_cast, centresIn_eq_image hj, BlockHolonomies.plaqBoundHS_cast_iff]
  exact S.plaqBoundHS_of_forall_centre_mem hj (fun _ h ↦ h) hP

end Scales

/-! ### The constant of the transports at small plaquettes -/

section Const

variable (G : GaugeGroup N) [NeZero N] [CompactSpace G.carrier] {r : ℝ} {L : ℕ} {a : ℝ}

/-- **The constant of the mean transports at small plaquettes**: `min {2 c₂, (2^{12} √N L²)⁻¹}`,
with the constant `c₂` of `prop:regular-averages` (`regAvgSmallConst`).  If the plaquettes of a
fine field are those of a regular field with the constant `a` and `2a ≤ meanTransportConst G r L`,
then the plaquettes of its averages are at most `2a` on the cones (`prop:regular-averages`(ii)),
and `2a` is small enough for `lem:moved-transports`(iii) (the bound `2^{12} √N L² α ≤ 1` of
`goodAt_of_plaqBoundHS` and `loopsGood_of_plaqBoundHS`) and for `lem:average-domain`(i)
(`√N · 4L² (2a) ≤ r` from `a ≤ c₂`, `loopsIn_of_plaqBoundHS`).  It depends on `L`, `G` and `r`
only. -/
def meanTransportConst (r : ℝ) (L : ℕ) : ℝ :=
  regAvgSmallConstMin G r L (4096 * Real.sqrt N * (L : ℝ) ^ 2)⁻¹

/-- The constant of the mean transports at small plaquettes is positive. -/
theorem meanTransportConst_pos (hr : 0 < r) (hL : 0 < L) : 0 < meanTransportConst G r L := by
  have hN : 0 < Real.sqrt N := Real.sqrt_pos.2 (by exact_mod_cast NeZero.pos N)
  exact regAvgSmallConstMin_pos G hr hL (by positivity)

variable {G}

/-- `2a ≤ meanTransportConst G r L` gives `a ≤ c₂`, the condition of `prop:regular-averages`(ii). -/
theorem le_regAvgSmallConst_of_two_mul_le (h : 2 * a ≤ meanTransportConst G r L) :
    a ≤ regAvgSmallConst G r L :=
  le_regAvgSmallConst_of_two_mul_le_regAvgSmallConstMin h

/-- A number at most `meanTransportConst G r L` satisfies the bound `2^{12} √N L² α ≤ 1` of
`lem:moved-transports`(iii). -/
theorem mul_le_one_of_le_meanTransportConst (hL : 0 < L) (h : a ≤ meanTransportConst G r L) :
    4096 * Real.sqrt N * (L : ℝ) ^ 2 * a ≤ 1 := by
  have hpos : 0 < 4096 * Real.sqrt N * (L : ℝ) ^ 2 := by
    have : 0 < Real.sqrt N := Real.sqrt_pos.2 (by exact_mod_cast NeZero.pos N)
    positivity
  calc 4096 * Real.sqrt N * (L : ℝ) ^ 2 * a
      ≤ 4096 * Real.sqrt N * (L : ℝ) ^ 2 * (4096 * Real.sqrt N * (L : ℝ) ^ 2)⁻¹ :=
        mul_le_mul_of_nonneg_left (le_of_le_regAvgSmallConstMin h) hpos.le
    _ = 1 := mul_inv_cancel₀ hpos.ne'

end Const

/-! ### The cone conditions below a union of cells -/

namespace Scales

variable {S : Scales} {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N] {r : ℝ}
  (hr : G.IsLogRadius r)

/-- The bound of the cone conditions, `2^{12} √N (2h + 1)² α ≤ 1` with `L = 2h + 1`, for
`α ≤ meanTransportConst G r L`. -/
private theorem mul_le_one_of_le_meanTransportConst' {α : ℝ}
    (h : α ≤ meanTransportConst G r S.L) :
    4096 * Real.sqrt N * (2 * (S.blockRadius : ℝ) + 1) ^ 2 * α ≤ 1 := by
  rw [S.two_mul_blockRadius_add_one_cast]
  exact mul_le_one_of_le_meanTransportConst S.L_pos h

/-- The averages with the logarithm on the ball of radius `r` take the first branch at the loops
of a field whose plaquettes on the blocks of a bond are at most `2a`, for `a ≤ c₂`: the ball of
radius `√N · 4 (2h + 1)² (2a)` about `1`, `L = 2h + 1`, lies in the ball of radius `r`
(`lem:average-domain`(i) with `c₂ ≤ α_M`, `sqrt_mul_two_mul_le_of_le_regAvgSmallConst`). -/
private theorem inBall_of_le_regAvgSmallConst {a : ℝ} (hc : a ≤ regAvgSmallConst G r S.L)
    (W : (Matrix (Fin N) (Fin N) ℂ)ˣ)
    (hW : Average.InBall (Real.sqrt N * (4 * (2 * (S.blockRadius : ℝ) + 1) ^ 2 * (2 * a))) W) :
    Average.InBall r W := by
  rw [Average.InBall, S.two_mul_blockRadius_add_one_cast] at hW
  exact hW.trans (sqrt_mul_two_mul_le_of_le_regAvgSmallConst S.L_pos hc)

include hr in
/-- **The plaquettes of the averages on `centresIn W l`** (`prop:regular-averages`(ii)): for a
union `W` of cells of `T^{(J)}` on which the plaquettes of a fine field `V` are at most
`a (a₀/a_{J-1})²`, `0 ≤ a ≤ c₂`, the plaquettes of `M^l(V)`, `l < J`, read on upstream's lattice,
with corners in `centresIn W l` are at most `2a`. -/
theorem plaqBoundHS_Mpow_centresIn {W : Finset (Site S.size)} {J : ℕ} (hJ : J ≤ S.k)
    (hW : (S.cells J hJ).IsUnion W) {V : GField G S.size} {a : ℝ} (ha : 0 ≤ a)
    (hc : a ≤ regAvgSmallConst G r S.L)
    (hV : ∀ x ν ρ, plaqCorners x ν ρ ⊆ W →
      (plaqDev V (x, ν, ρ) : ℝ) ≤ a * (S.spacing 0 / S.spacing (J - 1)) ^ 2)
    {l : ℕ} (hl : l < J) :
    PlaqBoundHS (Mpow S.blockRadius S.mT S.k (Average.InBall r) Average.logU
      (V.cast S.size_eq_nn).toConfig l) (S.centresIn W l) (2 * a) := by
  rw [← toConfig_fieldAverage_cast hr S (by omega : l ≤ S.k)]
  exact plaqBoundHS_cast_centresIn (by omega) fun p hp ↦
    plaqDev_fieldAverage_le_two_mul_of_le S hr hJ hW (n := J - 1) (by omega) ha hc hV
      (by omega) p hp

include hr in
/-- **The plaquettes of the averages on sites whose blocks lie in a union of cells**
(Core, `prop:regular-averages`(ii)). Let `W` be a union of cells of `T^{(J)}`, `J ≤ k`. If the
plaquettes of the fine field `V` with corners in `W` are at most `a (a₀/a_{J-1})²`, with
`0 ≤ a ≤ c₂` (`regAvgSmallConst`), then for every `l < J` the plaquettes of `M^l(V)` whose
corners have their order-`l` blocks in `W` are at most `2a`. This supplies the plaquette
bound used in `lem:moved-transports`(iii) when `2a` meets its smallness condition. -/
theorem plaqBoundHS_Mpow_sitesWithBlocksIn {W : Finset (Site S.size)} {J : ℕ} (hJ : J ≤ S.k)
    (hW : (S.cells J hJ).IsUnion W) {V : GField G S.size} {a : ℝ} (ha : 0 ≤ a)
    (hc : a ≤ regAvgSmallConst G r S.L)
    (hV : ∀ x ν ρ, plaqCorners x ν ρ ⊆ W →
      (plaqDev V (x, ν, ρ) : ℝ) ≤ a * (S.spacing 0 / S.spacing (J - 1)) ^ 2) :
    ∀ l < J, PlaqBoundHS (Mpow S.blockRadius S.mT S.k (Average.InBall r) Average.logU
      (V.cast S.size_eq_nn).toConfig l)
      (sitesWithBlocksIn S.torusSeqDom (Site.cast S.size_eq_nn '' ↑W) l) (2 * a) :=
  fun _ hl ↦ centresIn_eq_sitesWithBlocksIn hJ hW hl.le ▸
    plaqBoundHS_Mpow_centresIn hr hJ hW ha hc hV hl

include hr in
/-- **The cone condition of `Q_J` below a union of cells** (Core, `lem:moved-transports`(iii) and
`lem:average-domain`(i) with `prop:regular-averages`(ii) on the cone): let `W` be a union of cells
of `T^{(J)}`, `J ≤ k`, on which the plaquettes of a fine gauge field `V` are at most
`a (a₀/a_{J-1})²`, with `0 ≤ a` and `2a ≤ meanTransportConst G r L`.  Then the transports of the
averages `M^l(V)` read by `Q_J(V)` at a bond of `T^{(J)}` with both ends centres in `W` are
means, and the loops of the bonds of the cone lie in the ball of radius `r`, the domain `𝒪_c` of
the averages. -/
theorem meanTransportsConeBond_of_plaqDev_le {W : Finset (Site S.size)} {J : ℕ} (hJ : J ≤ S.k)
    (hW : (S.cells J hJ).IsUnion W) {V : GField G S.size} {a : ℝ} (ha : 0 ≤ a)
    (hα : 2 * a ≤ meanTransportConst G r S.L)
    (hV : ∀ x ν ρ, plaqCorners x ν ρ ⊆ W →
      (plaqDev V (x, ν, ρ) : ℝ) ≤ a * (S.spacing 0 / S.spacing (J - 1)) ^ 2)
    (κ : Fin 4) {y : Site (nn S.blockRadius S.mT S.k J)} (hy : y ∈ S.centresIn W J)
    (hy' : y + unit _ κ ∈ S.centresIn W J) :
    MeanTransportsConeBond S.blockRadius S.mT S.k (Average.InBall r) Average.logU
      (V.cast S.size_eq_nn).toConfig J κ y := by
  rw [centresIn_eq_sitesWithBlocksIn hJ hW le_rfl] at hy hy'
  exact meanTransportsConeBond_of_plaqBoundHS _ _ _ hJ _
    (isBlockClosed_sitesWithBlocksIn S.torusSeqDom (Site.cast S.size_eq_nn '' ↑W) J)
    (fun _ hl ↦ S.isGaugeField_Mpow hr V (by omega))
    (plaqBoundHS_Mpow_sitesWithBlocksIn hr hJ hW ha (le_regAvgSmallConst_of_two_mul_le hα) hV)
    (fun _ _ ↦ by positivity) (fun _ _ ↦ mul_le_one_of_le_meanTransportConst' hα)
    (fun _ _ ↦ inBall_of_le_regAvgSmallConst (le_regAvgSmallConst_of_two_mul_le hα)) J le_rfl κ y
    hy hy'

include hr in
/-- **The cone condition of `Q'_J` below a union of cells** (Core, `lem:moved-transports`(iii) with
`prop:regular-averages`(ii) on the cone): let `W` be a union of cells of `T^{(J)}`, `J ≤ k`, on
which the plaquettes of a fine gauge field `V` are at most `a (a₀/a_{J-1})²`, with `0 ≤ a` and
`2a ≤ meanTransportConst G r L`.  Then the transports of the averages `M^l(V)` read by `Q'_J(V)`
at a site of `T^{(J)}` whose centre lies in `W` are means. -/
theorem meanTransportsConeSite_of_plaqDev_le {W : Finset (Site S.size)} {J : ℕ} (hJ : J ≤ S.k)
    (hW : (S.cells J hJ).IsUnion W) {V : GField G S.size} {a : ℝ} (ha : 0 ≤ a)
    (hα : 2 * a ≤ meanTransportConst G r S.L)
    (hV : ∀ x ν ρ, plaqCorners x ν ρ ⊆ W →
      (plaqDev V (x, ν, ρ) : ℝ) ≤ a * (S.spacing 0 / S.spacing (J - 1)) ^ 2)
    {y : Site (nn S.blockRadius S.mT S.k J)} (hy : y ∈ S.centresIn W J) :
    MeanTransportsConeSite S.blockRadius S.mT S.k (Average.InBall r) Average.logU
      (V.cast S.size_eq_nn).toConfig J y := by
  rw [centresIn_eq_sitesWithBlocksIn hJ hW le_rfl] at hy
  exact meanTransportsConeSite_of_plaqBoundHS _ _ _ _
    (isBlockClosed_sitesWithBlocksIn S.torusSeqDom (Site.cast S.size_eq_nn '' ↑W) J)
    (fun _ hl ↦ S.isGaugeField_Mpow hr V (by omega))
    (plaqBoundHS_Mpow_sitesWithBlocksIn hr hJ hW ha (le_regAvgSmallConst_of_two_mul_le hα) hV)
    (fun _ _ ↦ mul_le_one_of_le_meanTransportConst' hα) J le_rfl y hy

end Scales

/-! ### The pairs of a sequence -/

namespace DomainSeq

variable {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N] {r : ℝ} {S : Scales} {e : ℕ}
  {he : e ≤ S.mT} {R : ℕ} (D : DomainSeq S e he R) [NeZero R]

/-- **The transports read by the operators of the pair of a regular field are means** (Core,
`def:unit-form`: "a pair at which the operators [...] exist"; `lem:group-mean`,
`lem:moved-transports`(iii), with `prop:regular-averages`(ii) and `lem:layer-bonds`): for a
sequence of domains with `2L ≤ RM` and a fine gauge field `V` whose plaquettes with corners in
`Ω_i` are at most `a (a₀/a_i)²` for every `i ≤ k` (the plaquettes of `𝔘(a)`,
`def:regular-fields`(i)), with `0 ≤ a` and `2a ≤ meanTransportConst G r L`, the transports of the
averages `M^l(V)` read by the operators `Q`, `Q^*`, `𝖢^{(2)}`, `Q'`, `Q'^*` of the pair `(V, 𝐉)`
of `D` are the means of `lem:group-mean`, and the loops of the averages read by `Q` lie in the
ball of radius `r` (the domain `𝒪_c` of the average, `lem:average-domain`(i)), for every current
`𝐉` and every constant `𝖺`.

The cone below a bond `c` of the layer `Γ_j` lies in the blocks `B^j(c₋) ∪ B^j(c₊)`, a union of
cells of `T^{(j)}` inside `Ω_{j-1}` (`DomainSeq.bondCells_subset_Ω_pred`); the cone below a point
of `Γ_j` lies in `Ω_j`, a union of cells of `T^{(j)}` (`DomainSeq.isUnion_cells`). -/
theorem hasMeanTransports_pairData (hr : G.IsLogRadius r) (hRM : 2 * S.L ≤ R * S.L ^ e)
    {V : GField G S.size} {a : ℝ} (ha : 0 ≤ a) (hα : 2 * a ≤ meanTransportConst G r S.L)
    (hV : ∀ i ≤ S.k, D.HasSmallPlaquettes i V a)
    (J : Form1 N (SequenceAverages.N0 D.toSeqDom)) (aa : ℝ) :
    (pairData D.toSeqDom r (V.toConfig.cast D.size_eq_N0) J aa).HasMeanTransports := by
  have hU : V.toConfig.cast D.size_eq_N0 = (V.cast S.size_eq_nn).toConfig :=
    (GField.toConfig_cast _ _).symm
  refine ⟨fun c ↦ ?_, fun y ↦ ?_⟩
  · have hj : c.scale ≤ S.k := c.2.1
    have hb := D.mem_layerBonds_lbondSite c
    have hcrd : crd D.toSeqDom c.1.1 c.1.2.1 = (D.lbondSite c).cast (Scales.cellNum_eq_nn hj) :=
      (Site.cast_cast_symm _ _).symm
    have h := S.meanTransportsConeBond_of_plaqDev_le hr hj (S.isUnion_bondCells hj _) ha hα
      (fun _ _ _ hx ↦ (hV _ (by omega)).plaqDev_le (hx.trans (D.bondCells_subset_Ω_pred hRM hj hb)))
      c.1.2.2 ((Scales.cast_mem_centresIn_iff hj).2 (S.centre_mem_bondCells_left hj _))
      (by
        rw [← Site.cast_add_unit, Scales.cast_mem_centresIn_iff hj]
        exact S.centre_mem_bondCells_right hj _)
    rw [← hcrd, ← hU] at h
    exact h
  · have hj : y.1.1 ≤ S.k := y.2.1
    have h := S.meanTransportsConeSite_of_plaqDev_le hr hj (D.isUnion_cells hj) ha hα
      (fun _ _ _ hx ↦ (hV _ (by omega)).plaqDev_le (hx.trans (D.Ω_anti (by omega))))
      ((Scales.cast_mem_centresIn_iff hj).2 (Finset.mem_sdiff.1 (D.centre_bptSite_mem y)).1)
    rw [← D.crd_eq_cast_bptSite, ← hU] at h
    exact h

end DomainSeq

end WilsonLoop

end CoreLean
