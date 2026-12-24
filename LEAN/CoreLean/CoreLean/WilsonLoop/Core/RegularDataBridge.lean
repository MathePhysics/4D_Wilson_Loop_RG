module

public import CoreLean.WilsonLoop.Core.LayerBondBridge
public import CoreLean.WilsonLoop.Core.RetainedSupportUniv
public import CoreLean.WilsonLoop.Core.RetainedVariationalData

@[expose] public section

/-!
# Regular data on a support and on the torus as upstream's regular data

The data `V` of the variational problem of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`)
are *regular with the constant `ε₁`* (`def:regular-data`) if `|V(∂p') - 1| ≤ ε₁` for
every plaquette `p'` of the data of a layer `Γ_j` (a corner in `Ω_j`, no corner in `Ω_{j+1}`),
where on a bond `c` of `p'` with no end in `Ω_j` the datum is replaced by the average `M(V)(c)` of
`def:average`.  Ours is `CoreLean.WilsonLoop.IsRegularData` (`Core/Variational.lean`), with the
average `blockAverage` of the whole field `V_{j-1}`, both branches of `eq:average`; upstream's is
`CoreLean.RetainedVariational.RegularData` (`RetainedVariationalProblem.lean`), with the
holomorphic average `Mcfg … LogM` (no second branch) of the field `layerConfig` which is `V` on
the bonds of the layer `Γ_{j-1}` and `1` elsewhere, for both orientations of the plaquettes.

On a set `W` of fine sites (a support, `def:support`, `thm:support`) both notions bound only the
plaquettes of the data with all corners in `W`: ours is `IsRegularData` on `W`, upstream's is
`CoreLean.RetainedVariational.SupportedRegularData` (`RetainedSupportCovariance.lean`) of the
transported set.

This file proves that the two agree on every set `W` which contains `Ω₁` and is a union of cells
of `T^{(1)}` (every support for `M₁ ≥ L`, and the torus), for a sequence with `2L ≤ RM` and
`√N · 4L² ε₁ ≤ r_G`, in particular for `ε₁ ≤ α_M = r_G/(8√N L²)`, the constant of
`lem:average-domain`.

## Main definitions

* `CoreLean.WilsonLoop.Data.IsInteriorRegular`: the plaquettes of the data with all corners in
  `(Ω_j \ Ω_{j+1}) ∩ W` are at most `α`.

## Main statements

* `CoreLean.WilsonLoop.DomainSeq.levelPoint_cast_mem_Ω_iff`,
  `CoreLean.WilsonLoop.DomainSeq.levelPoint_cast_mem_Γ_iff`: upstream's point of a point of
  `T^{(j)}` lies in `Ω_i`, resp. in the layer `Γ_j`, of `D.toSeqDom` iff it does for `D`.
* `CoreLean.WilsonLoop.DomainSeq.levelPoint_cast`,
  `CoreLean.WilsonLoop.DomainSeq.levelPoint_dataCorner_cast`,
  `CoreLean.WilsonLoop.DomainSeq.isDataPlaquette_cast_iff`: upstream's points of `T^{(j)}`, the
  corners of its plaquettes and its plaquettes of the data are ours;
  `CoreLean.WilsonLoop.DomainSeq.forall_levelPoint_dataCorner_mem_iff`: the corners lie in the
  transported `W` iff they lie in `W`.
* `CoreLean.WilsonLoop.DomainSeq.centre_mem_sites_of_levelPoint_mem_Δy`,
  `CoreLean.WilsonLoop.DomainSeq.sc_centre_of_levelPoint_mem_Δy`: the points of upstream's
  determining block `Δ(y)` lie in the cell of `y` and have the scale `j(y)` of the block.
* `CoreLean.WilsonLoop.Data.dataAtLevel_cast_of_mem_layerBonds`: on the bonds of the layers
  upstream's data at the level `j` is `V_j`.
* `CoreLean.WilsonLoop.Data.dataAtLevel_succ_cast_eq_blockAverage`: at a bond of `T^{(n+1)}`
  whose blocks lie in `Ω_n \ Ω_{n+1}` and whose loops lie in the ball of radius `r_G`, upstream's
  data is our average `M(V_n)`.
* `CoreLean.WilsonLoop.Data.plaq_dataAtLevel_cast`: on a plaquette of the data with all corners
  in `W`, upstream's data and ours have the same holonomy, if the data are regular inside the
  layers on `W` with a constant below `α_M`.
* `CoreLean.WilsonLoop.IsRegularData.isInteriorRegular`,
  `CoreLean.WilsonLoop.Data.isInteriorRegular_of_supportedRegularData`: both notions of regular
  data on `W` imply the regularity inside the layers on `W`, with no condition on `ε₁`.
* `CoreLean.WilsonLoop.isRegularData_iff_supportedRegularData`: **`IsRegularData` on `W` is
  upstream's `SupportedRegularData`**, for `Ω₁ ⊆ W`, `W` a union of cells of `T^{(1)}`, `2L ≤ RM`
  and `√N · 4L² ε₁ ≤ r_G`; `CoreLean.WilsonLoop.DomainSeq.Support.isRegularData_iff` on a
  support for `M₁ ≥ L`.
* `CoreLean.WilsonLoop.isRegularData_univ_iff`: **`IsRegularData` on the torus is upstream's
  `RegularData`**; `CoreLean.WilsonLoop.isRegularData_univ_iff_of_le_avgDomainConst` for
  `ε₁ ≤ α_M`.

## Implementation notes

* **Why a smallness condition.**  On a bond `c` with no end in `Ω_j` of a plaquette of the data
  of `Γ_j`, our datum is `M(V_{j-1})(c)`, which takes the second branch `V_{j-1}([c])` of
  `eq:average` when a loop of `c` leaves the ball of radius `r_G`, while upstream's is the
  holomorphic average, which does not.  The blocks `B(c₋) ∪ B(c₊)` lie in `Ω_{j-1} \ Ω_j` when
  `2L ≤ RM` (`CoreLean.WilsonLoop.DomainSeq.bondCells_subset_sdiff`, the remark after
  `def:regular-data`), so the plaquettes they contain are plaquettes of the data of `Γ_{j-1}`
  all of whose bonds are bonds of the layer; either notion of regularity bounds them by `ε₁`
  (`Data.IsInteriorRegular`), and for `ε₁ ≤ α_M` the loops of `c` lie in the ball
  (`lem:average-domain`(i)), where the two averages agree.  Without the smallness the two notions
  are not expected to agree in general (not proved).
* **The blocks lie in `W`.**  On a set `W`, the regularity bounds only the plaquettes with all
  corners in `W`, so the blocks `B(c₋) ∪ B(c₊)` must lie in `W`: for `j ≥ 2` they lie in
  `Ω_{j-1} ⊆ Ω₁ ⊆ W`, and for `j = 1` the ends of `c` are corners in `W`, whose cells of `T^{(1)}`
  lie in `W` when `W` is a union of such cells.  A support for `M₁ = L^{eM₁}`, `eM₁ ≥ 1`, is one
  (the Core has `M₁ ≥ L²`, `def:support`).
* **The data read off the layers.**  By the locality of the average (`lem:average`(ii)) upstream's
  average at such a bond reads `layerConfig` only on the bonds of the layer `Γ_{j-1}`, where it is
  `V_{j-1}`; this is `CoreLean.MultiscaleAverages.Mcfg_apply_congr` with the geometry above.
  Upstream proves the same locality for its gauge covariance of `RegularData`
  (`CoreLean.RetainedVariational.RegularData.gauge`, `RetainedVariationalDataCovariance.lean`,
  through `CoreLean.RetainedGauge.constraintExterior_child_layer`).
* **Orientations.**  Ours ranges over the positive plaquettes `μ < ν` of `layerPlaquettes`,
  upstream's over `μ ≠ ν`; the plaquettes of a gauge field are unitary
  (`CoreLean.WilsonLoop.plaqDev_swap`).  Upstream's data off the layers need not be unitary, so
  the orientations are compared after the identification of the holonomies.
* **Negative `ε₁`.**  For `ε₁ < 0` both notions say that there is no plaquette of the data, and
  the equivalence holds with no further condition.

## References

* Core, `def:regular-data` and the remark after it, `def:average`, `lem:average`(ii),
  `lem:average-domain`(i), `lem:layer-bonds`.
-/

noncomputable section

namespace CoreLean

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

open Lattices SequenceIndex MultiscaleAverages RetainedGauge

namespace WilsonLoop

open RetainedVariational

/-! ### The points and the plaquettes of the data of `T^{(j)}` -/

namespace DomainSeq

variable {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} (D : DomainSeq S e he R) [NeZero R]

/-- The lattice `T^{(j)}` of `S`, `j ≤ k`, is upstream's lattice of the level `j` of
`D.toSeqDom`, with `nn (hS) m_𝕋 k j` points per side: `Scales.cellNum_eq_nn` stated with the
parameters of `D.toSeqDom`.  This is the transport convention for statements about `D.toSeqDom`
(the transports along it have the types of upstream's statements); do not mix it with
`Scales.cellNum_eq_nn`, along which `rw` and `simp` fail on upstream's terms. -/
theorem cellNum_eq_nn {j : ℕ} (hj : j ≤ S.k) :
    S.cellNum j = nn (SequenceAverages.hS D.toSeqDom) D.toSeqDom.mT D.toSeqDom.k j :=
  Scales.cellNum_eq_nn hj

/-- **Upstream's point of the torus of a point of `T^{(j)}`** (`CoreLean.RetainedGauge.levelPoint`)
is the centre of its cell. -/
theorem levelPoint_cast {j : ℕ} (hj : j ≤ S.k) (y : Site (S.cellNum j)) :
    levelPoint D.toSeqDom j (y.cast (D.cellNum_eq_nn hj)) =
      S.emb ((S.cells j hj).centre y) := by
  have hT : S.emb ((S.cells j hj).centre y) ∈ D.toSeqDom.TL j :=
    Scales.emb_mem_T_iff.2 (CubeGrid.inLat_centre rfl _)
  exact (congrArg (levelPoint D.toSeqDom j) (D.crd_emb_centre hj y)).symm.trans
    (levelPoint_crd D.toSeqDom hj hT)

/-- **Upstream's point of a point of `T^{(j)}` lies in `Ω_i` of `D.toSeqDom` iff its centre lies in
`Ω_i`.** -/
theorem levelPoint_cast_mem_Ω_iff {i j : ℕ} (hj : j ≤ S.k) (y : Site (S.cellNum j)) :
    levelPoint D.toSeqDom j (y.cast (D.cellNum_eq_nn hj)) ∈ D.toSeqDom.Ω i ↔
      (S.cells j hj).centre y ∈ D.Ω i := by
  rw [D.levelPoint_cast hj]
  exact D.emb_mem_toSeqDom_Ω

/-- **The layers of the two models agree** (`eq:layers`): upstream's point of a point `y` of
`T^{(j)}` lies in upstream's layer `Γ_j = (Ω_j ∩ T^{(j)}) \ Ω_{j+1}` of `D.toSeqDom` iff `y` lies in
the layer `Γ_j` of `D`. -/
theorem levelPoint_cast_mem_Γ_iff {j : ℕ} (hj : j ≤ S.k) (y : Site (S.cellNum j)) :
    levelPoint D.toSeqDom j (y.cast (D.cellNum_eq_nn hj)) ∈ D.toSeqDom.Γ j ↔ y ∈ D.layer j hj := by
  refine Iff.trans ?_ (D.mem_layer (c := y)).symm
  rw [Finset.mem_sdiff, SeqDom.Γ, Set.mem_sdiff, Set.mem_inter_iff,
    D.levelPoint_cast_mem_Ω_iff hj, D.levelPoint_cast_mem_Ω_iff hj]
  exact and_congr_left' (and_iff_left (levelPoint_mem_lattice D.toSeqDom hj _))

/-- The bond `(μ, y)` of `T^{(j)}` is a bond of the layer `Γ_j` of `D.toSeqDom`, read at upstream's
point of `y`, if and only if it is one of `D`. -/
theorem isLayerBond_levelPoint_cast_iff {j : ℕ} (hj : j ≤ S.k) (b : Fin 4 × Site (S.cellNum j)) :
    IsLayerBond D.toSeqDom (j, levelPoint D.toSeqDom j (b.2.cast (D.cellNum_eq_nn hj)), b.1) ↔
      b ∈ D.layerBonds j hj := by
  rw [D.levelPoint_cast hj]
  exact D.isLayerBond_iff hj b

/-- The bond of the layers of `D.toSeqDom` read at upstream's point of a bond of the layer `Γ_j`
is `toLBond` of the bond. -/
theorem mk_levelPoint_cast_eq_toLBond {j : ℕ} (hj : j ≤ S.k) {b : Fin 4 × Site (S.cellNum j)}
    (hb : b ∈ D.layerBonds j hj)
    (hq : IsLayerBond D.toSeqDom
      (j, levelPoint D.toSeqDom j (b.2.cast (D.cellNum_eq_nn hj)), b.1)) :
    (⟨_, hq⟩ : LBond D.toSeqDom) = D.toLBond hj b hb :=
  Subtype.ext (Prod.ext rfl (Prod.ext (D.levelPoint_cast hj b.2) rfl))

/-- **Upstream's corners of a plaquette are ours**: the corner `dataCorner … a b` of the plaquette
`p_{μν}(y)` of `T^{(j)}` (upstream's `CoreLean.RetainedVariational.dataCorner`, the corner
`y + a e_μ + b e_ν`) is, read at upstream's point, the centre of the corresponding corner. -/
theorem levelPoint_dataCorner_cast {j : ℕ} (hj : j ≤ S.k) (y : Site (S.cellNum j)) (μ ν : Fin 4)
    (a b : Bool) :
    levelPoint D.toSeqDom j (dataCorner D.toSeqDom j μ ν (y.cast (D.cellNum_eq_nn hj)) a b) =
      S.emb ((S.cells j hj).centre
        (y + (if a then unit _ μ else 0) + (if b then unit _ ν else 0) : Site (S.cellNum j))) := by
  refine (congrArg (levelPoint D.toSeqDom j) ?_).trans (D.levelPoint_cast hj _)
  cases a <;> cases b <;>
    simp only [dataCorner, Bool.false_eq_true, ↓reduceIte, add_zero, Site.cast_add_unit]

/-- **The corners of a plaquette lie in the transported `W` iff they lie in `W`**: upstream's
condition of `SupportedRegularData` on the corners of the plaquette `p_{μν}(y)` of `T^{(j)}` is
that its corners lie in `W`. -/
theorem forall_levelPoint_dataCorner_mem_iff {j : ℕ} (hj : j ≤ S.k) (y : Site (S.cellNum j))
    (μ ν : Fin 4) (W : Finset (Site S.size)) :
    (∀ a b, levelPoint D.toSeqDom j (dataCorner D.toSeqDom j μ ν (y.cast (D.cellNum_eq_nn hj)) a b)
        ∈ D.toSeqDom.ef '' (Site.cast D.size_eq_N0 '' (W : Set (Site S.size)))) ↔
      plaqCornerSites j hj (y, μ, ν) ⊆ W := by
  have k (x : Site S.size) : S.emb x ∈ S.emb '' (W : Set (Site S.size)) ↔ x ∈ W :=
    S.emb_injective.mem_set_image
  simp only [D.ef_image_cast, D.levelPoint_dataCorner_cast hj, Bool.forall_bool,
    Bool.false_eq_true, ↓reduceIte, add_zero, plaqCornerSites, Finset.insert_subset_iff,
    Finset.singleton_subset_iff, ← k]
  tauto

/-- **Upstream's plaquettes of the data are ours** (Core, `def:regular-data`): the plaquette
`p_{μν}(y)` of `T^{(j)}` is a plaquette of the data of `D.toSeqDom`
(`CoreLean.RetainedVariational.IsDataPlaquette`) if and only if `μ ≠ ν` and it is one of `D`. -/
theorem isDataPlaquette_cast_iff {j : ℕ} (hj : j ≤ S.k) (y : Site (S.cellNum j)) (μ ν : Fin 4) :
    RetainedVariational.IsDataPlaquette D.toSeqDom j μ ν (y.cast (D.cellNum_eq_nn hj)) ↔
      μ ≠ ν ∧ D.IsDataPlaquette j hj (y, μ, ν) := by
  have hc : ∀ (z : Site (S.cellNum j)) (a b : Bool),
      dataCorner D.toSeqDom j μ ν (y.cast (D.cellNum_eq_nn hj)) a b =
        (z.cast (D.cellNum_eq_nn hj) :
          Site (nn (SequenceAverages.hS D.toSeqDom) D.toSeqDom.mT D.toSeqDom.k j)) →
      levelPoint D.toSeqDom j (dataCorner D.toSeqDom j μ ν (y.cast (D.cellNum_eq_nn hj)) a b) =
        S.emb ((S.cells j hj).centre z) := fun z a b hz ↦ by
    rw [hz]
    exact D.levelPoint_cast hj z
  have c00 := hc y false false (by simp only [dataCorner, Bool.false_eq_true, ↓reduceIte, add_zero])
  have c10 := hc (y + unit _ μ) true false (by
    simp only [dataCorner, Bool.false_eq_true, ↓reduceIte, add_zero]
    exact (Site.cast_add_unit _ y μ).symm)
  have c01 := hc (y + unit _ ν) false true (by
    simp only [dataCorner, Bool.false_eq_true, ↓reduceIte, add_zero]
    exact (Site.cast_add_unit _ y ν).symm)
  have c11 := hc (y + unit _ μ + unit _ ν) true true (by
    simp only [dataCorner, ↓reduceIte]
    exact ((Site.cast_add_unit _ _ ν).trans
      (congrArg (· + unit _ ν) (Site.cast_add_unit _ y μ))).symm)
  simp only [RetainedVariational.IsDataPlaquette, Bool.exists_bool, Bool.forall_bool, c00, c10,
    c01, c11]
  simp only [emb_mem_toSeqDom_Ω, toSeqDom_k, hj, true_and, DomainSeq.IsDataPlaquette,
    plaqCornerSites, Finset.mem_insert, Finset.mem_singleton, exists_eq_or_imp, exists_eq_left,
    forall_eq_or_imp, forall_eq]
  tauto

/-- **The blocks of a bond of `T^{(i+1)}` on upstream's lattice of `D.toSeqDom`**: if `W` is a union
of cells of `T^{(j)}`, `i + 1 ≤ j`, and both ends of a bond `(μ, y)` of `T^{(i+1)}` are centres in
`W`, then every site of `T^{(i)}` in its blocks, read on upstream's lattice `L · nn (i + 1)` of
`CoreLean.WilsonLoop.blockPair`, is a centre in `W`
(`CoreLean.WilsonLoop.Scales.centre_cast_mem_of_blockPair` with the parameters of
`D.toSeqDom`).  This is the form for statements about `D.toSeqDom`, with the transport
`DomainSeq.cellNum_eq_nn`; do not mix it with `Scales.cellNum_eq_nn`. -/
theorem centre_cast_mem_of_blockPair {W : Finset (Site S.size)} {j : ℕ} (hj : j ≤ S.k)
    (hW : (S.cells j hj).IsUnion W) {i : ℕ} (hij : i + 1 ≤ j) {μ : Fin 4}
    {y : Site (S.cellNum (i + 1))} (hy : (S.cells (i + 1) (by omega)).centre y ∈ W)
    (hy' : (S.cells (i + 1) (by omega)).centre (y + unit _ μ) ∈ W)
    {w : Site ((2 * SequenceAverages.hS D.toSeqDom + 1) *
      nn (SequenceAverages.hS D.toSeqDom) D.toSeqDom.mT D.toSeqDom.k (i + 1))}
    (hw : blockPair (2 * SequenceAverages.hS D.toSeqDom + 1) μ
      (y.cast (D.cellNum_eq_nn (by omega))) w) :
    (S.cells i (by omega)).centre
      ((w.cast (nn_succ _ _ _ i (by simp only [toSeqDom_k]; omega)).symm).cast
        (D.cellNum_eq_nn (by omega)).symm : Site (S.cellNum i)) ∈ W := by
  have h := Scales.cellNum_eq_nn (S := S) (j := i + 1) (by omega)
  exact S.centre_cast_mem_of_blockPair hj hW hij (y := y.cast h)
    (by rwa [Site.cast_symm_cast]) (by rwa [Site.cast_symm_cast]) hw

/-! ### The determining blocks -/

/-- **The points of a determining block lie in the cell of the block**: a point `z` of `T^{(j)}`
which lies, as a point of upstream's level `j`, in the determining block `Δ(y) = B^{j(y)}(y)` of a
point `y` of `𝐁` has its centre in the cell of scale `j(y)` of `y`. -/
theorem centre_mem_sites_of_levelPoint_mem_Δy (p : BPt D.toSeqDom) {j : ℕ} (hj : j ≤ S.k)
    (z : Site (S.cellNum j))
    (hz : levelPoint D.toSeqDom j (z.cast (D.cellNum_eq_nn hj)) ∈ D.toSeqDom.Δy p.val) :
    (S.cells j hj).centre z ∈ (S.cells p.val.1 p.2.1).sites (D.bptSite p) := by
  rw [D.levelPoint_cast hj] at hz
  refine (S.emb_mem_cell_centre_iff (he := by have : p.val.1 ≤ S.k := p.2.1; omega)).1 ?_
  have h : S.emb ((S.cells j hj).centre z) ∈
      Lattices.cell (Lattices.sp S.L S.k p.val.1) p.val.2 :=
    ((Lattices.SeqDom.mem_Δy _).1 hz).1
  rwa [show S.emb ((S.grid p.val.1 _).centre (D.bptSite p)) = p.val.2 from
    D.emb_centre_bptSite p]

/-- **The points of a determining block have the scale of the block**: a point `z` of `T^{(j)}`
which lies, as a point of upstream's level `j`, in the determining block `Δ(y) = B^{j(y)}(y)` of a
point `y` of `𝐁`, is a point of the cell of `y`; so the centre of its cell has the scale
`j(y)`. -/
theorem sc_centre_of_levelPoint_mem_Δy (p : BPt D.toSeqDom) {j : ℕ} (hj : j ≤ S.k)
    (z : Site (S.cellNum j))
    (hz : levelPoint D.toSeqDom j (z.cast (D.cellNum_eq_nn hj)) ∈ D.toSeqDom.Δy p.val) :
    D.toDomSeq.sc ((S.cells j hj).centre z) = p.val.1 := by
  refine (D.cubeOf_mem_layer_iff (hj := p.2.1).1 ?_).symm
  rw [CubeGrid.mem_sites.1 (D.centre_mem_sites_of_levelPoint_mem_Δy p hj z hz)]
  exact D.mem_layer.2 (D.centre_bptSite_mem p)

end DomainSeq

/-! ### Regularity inside the layers -/

namespace Data

variable {G : GaugeGroup N} {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ}
  (D : DomainSeq S e he R)

/-- The data are *regular inside the layers on `W`* with the constant `α`: `|V_j(∂p) - 1| ≤ α`
for every plaquette `p` of `T^{(j)}`, `j ≤ k`, of either orientation, with all its corners in
`(Ω_j \ Ω_{j+1}) ∩ W`.  These are the plaquettes of the data of `Γ_j` all of whose bonds are bonds
of the layer, on which the data of `def:regular-data` is `V_j` itself, and they are the plaquettes
which the average `M(V_j)(c)` at a bond `c` of a plaquette of the data of `Γ_{j+1}` with no end in
`Ω_{j+1}` reads (the remark after `def:regular-data`, `lem:average-domain`).  It is meant for
`α ≥ 0`: the degenerate plaquettes `p_{μμ}`, whose holonomy is `1`, are included.  On the torus
`W = univ`. -/
def IsInteriorRegular (W : Finset (Site S.size)) (V : Data G S) (α : ℝ) : Prop :=
  ∀ j (hj : j ≤ S.k) (p : Site (S.cellNum j) × Fin 4 × Fin 4),
    DomainSeq.plaqCornerSites j hj p ⊆ D.Ω j \ D.Ω (j + 1) →
      DomainSeq.plaqCornerSites j hj p ⊆ W → (plaqDev (V j) p : ℝ) ≤ α

variable {D} {W : Finset (Site S.size)}

/-- **Monotonicity**: regularity inside the layers on `W` with the constant `α` gives it on every
`W' ⊆ W` with every `α' ≥ α`. -/
theorem IsInteriorRegular.mono {V : Data G S} {α α' : ℝ} {W' : Finset (Site S.size)}
    (h : V.IsInteriorRegular D W α) (hW : W' ⊆ W) (hα : α ≤ α') : V.IsInteriorRegular D W' α' :=
  fun j hj p h₁ h₂ ↦ (h j hj p h₁ (h₂.trans hW)).trans hα

/-- Regularity inside the layers on `W` from the bound of the positive plaquettes, for `α ≥ 0`. -/
theorem isInteriorRegular_of_forall_lt {V : Data G S} {α : ℝ} (hα : 0 ≤ α)
    (h : ∀ j (hj : j ≤ S.k) (y : Site (S.cellNum j)) (μ ν : Fin 4), μ < ν →
      DomainSeq.plaqCornerSites j hj (y, μ, ν) ⊆ D.Ω j \ D.Ω (j + 1) →
        DomainSeq.plaqCornerSites j hj (y, μ, ν) ⊆ W → (plaqDev (V j) (y, μ, ν) : ℝ) ≤ α) :
    V.IsInteriorRegular D W α := by
  rintro j hj ⟨y, μ, ν⟩ hp hpW
  rcases lt_trichotomy μ ν with hμν | rfl | hμν
  · exact h j hj y μ ν hμν hp hpW
  · simpa [coe_plaqDev, LatticePaths.plaq_self, CoreLean.SupportCont.hs_zero] using hα
  · rw [← plaqDev_swap]
    rw [← DomainSeq.plaqCornerSites_swap] at hp hpW
    exact h j hj y ν μ hμν hp hpW

end Data

section Regular

variable {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} (hr : G.IsLogRadius r) {S : Scales}
  {e : ℕ} {he : e ≤ S.mT} {R : ℕ} {D : DomainSeq S e he R} {W : Finset (Site S.size)}
  {V : Data G S} {ε₁ : ℝ}

/-- **The plaquettes of the data, of either orientation**: for data regular on `W` with the
constant `ε₁`, `|V(∂p') - 1| ≤ ε₁` for every plaquette `p' = p_{μν}(y)`, `μ ≠ ν`, of the data with
all corners in `W` (`def:regular-data`; the plaquettes of a gauge field are unitary,
`plaqDev_swap`). -/
theorem IsRegularData.plaqDev_le_of_isDataPlaquette (hV : IsRegularData hr D W V ε₁)
    {j : ℕ} (hj : j ≤ S.k) {y : Site (S.cellNum j)} {μ ν : Fin 4} (hμν : μ ≠ ν)
    (hp : D.IsDataPlaquette j hj (y, μ, ν))
    (hpW : DomainSeq.plaqCornerSites j hj (y, μ, ν) ⊆ W) :
    (plaqDev (dataPlaqField hr D V j hj) (y, μ, ν) : ℝ) ≤ ε₁ := by
  rcases hμν.lt_or_gt with h | h
  · exact hV j hj _ (D.mem_layerPlaquettes_iff_isDataPlaquette.2 ⟨h, hp⟩) hpW
  · rw [← plaqDev_swap]
    rw [← DomainSeq.plaqCornerSites_swap] at hpW
    exact hV j hj _ (D.mem_layerPlaquettes_iff_isDataPlaquette.2 ⟨h, D.isDataPlaquette_swap.2 hp⟩)
      hpW

/-- **Our regular data are regular inside the layers** (Core, `def:regular-data`): data regular on
`W` with the constant `ε₁ ≥ 0` satisfy `|V_j(∂p) - 1| ≤ ε₁` on the plaquettes with all corners in
`(Ω_j \ Ω_{j+1}) ∩ W`. -/
theorem IsRegularData.isInteriorRegular (hV : IsRegularData hr D W V ε₁)
    (hε : 0 ≤ ε₁) : V.IsInteriorRegular D W ε₁ :=
  Data.isInteriorRegular_of_forall_lt hε fun j hj y μ ν hμν hp hpW ↦ by
    rw [← plaqDev_dataPlaqField_of_subset hr D V hj (hp.trans Finset.sdiff_subset)]
    exact hV.plaqDev_le_of_isDataPlaquette hr hj hμν.ne (D.isDataPlaquette_of_subset_sdiff hp) hpW

end Regular

/-! ### Upstream's data at our bonds -/

namespace Data

variable {G : GaugeGroup N} {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ}
  (D : DomainSeq S e he R) [NeZero R]

/-- On a bond of the layer `Γ_j`, upstream's configuration of the data `V.toLayer` of the layer
`Γ_j` is `V_j`. -/
theorem layerConfig_cast_of_mem_layerBonds (V : Data G S) {j : ℕ} (hj : j ≤ S.k)
    {b : Fin 4 × Site (S.cellNum j)} (hb : b ∈ D.layerBonds j hj) :
    layerConfig D.toSeqDom (V.toLayer D) j b.1 (b.2.cast (D.cellNum_eq_nn hj)) = V j b.1 b.2 := by
  have hq := (D.isLayerBond_levelPoint_cast_iff hj b).2 hb
  rw [layerConfig_of_isLayerBond _ _ _ _ hq, D.mk_levelPoint_cast_eq_toLBond hj hb hq,
    toLayer_toLBond]

/-- **On the bonds of the layers upstream's data at the level `j` is `V_j`**: at a bond of the
layer `Γ_j`, upstream's `CoreLean.RetainedVariational.dataAtLevel` of the data `V.toLayer` is
`V_j`. -/
theorem dataAtLevel_cast_of_mem_layerBonds (V : Data G S) {j : ℕ} (hj : j ≤ S.k)
    {b : Fin 4 × Site (S.cellNum j)} (hb : b ∈ D.layerBonds j hj) :
    dataAtLevel D.toSeqDom (V.toLayer D) j b.1 (b.2.cast (D.cellNum_eq_nn hj)) =
      V j b.1 b.2 := by
  have hq := (D.isLayerBond_levelPoint_cast_iff hj b).2 hb
  rw [dataAtLevel_of_isLayerBond _ _ _ _ hq, D.mk_levelPoint_cast_eq_toLBond hj hb hq,
    toLayer_toLBond]

/-- **On a plaquette inside the layers upstream's data is `V_j`**: on a plaquette of `T^{(j)}` with
all corners in `Ω_j \ Ω_{j+1}`, upstream's data at the level `j` has the holonomy of `V_j`. -/
theorem plaq_dataAtLevel_cast_of_subset (V : Data G S) {j : ℕ} (hj : j ≤ S.k)
    {y : Site (S.cellNum j)} {μ ν : Fin 4}
    (hp : DomainSeq.plaqCornerSites j hj (y, μ, ν) ⊆ D.Ω j \ D.Ω (j + 1)) :
    plaq (dataAtLevel D.toSeqDom (V.toLayer D) j) μ ν (y.cast (D.cellNum_eq_nn hj)) =
      plaq (V j).toConfig μ ν y := by
  have hb : ∀ (b : Fin 4 × Site (S.cellNum j)),
      (S.cells j hj).centre b.2 ∈ DomainSeq.plaqCornerSites j hj (y, μ, ν) →
      (S.cells j hj).centre (b.2 + unit _ b.1) ∈ DomainSeq.plaqCornerSites j hj (y, μ, ν) →
        b ∈ D.layerBonds j hj := fun b h1 h2 ↦
    D.mem_layerBonds.2 ⟨Or.inl (Finset.mem_sdiff.1 (hp h1)).1, (Finset.mem_sdiff.1 (hp h1)).2,
      (Finset.mem_sdiff.1 (hp h2)).2⟩
  obtain ⟨c₀, c₁, c₂, c₃, c₃'⟩ := DomainSeq.centre_mem_plaqCornerSites hj y μ ν
  rw [plaq_eq, plaq_eq, ← Site.cast_add_unit, ← Site.cast_add_unit,
    dataAtLevel_cast_of_mem_layerBonds D V hj (b := (μ, y)) (hb _ c₀ c₁),
    dataAtLevel_cast_of_mem_layerBonds D V hj (b := (ν, y + unit _ μ)) (hb _ c₁ c₃),
    dataAtLevel_cast_of_mem_layerBonds D V hj (b := (μ, y + unit _ ν)) (hb _ c₂ c₃'),
    dataAtLevel_cast_of_mem_layerBonds D V hj (b := (ν, y)) (hb _ c₀ c₂)]
  simp only [GField.toConfig_apply]

variable {D}

/-- **Upstream's regular data on `W` are regular inside the layers on `W`** (Core,
`def:regular-data`): if upstream's data `V.toLayer` are regular on the transported `W` with the
constant `ε₁ ≥ 0` (`CoreLean.RetainedVariational.SupportedRegularData`), then
`|V_j(∂p) - 1| ≤ ε₁` on the plaquettes with all corners in `(Ω_j \ Ω_{j+1}) ∩ W`. -/
theorem isInteriorRegular_of_supportedRegularData {W : Finset (Site S.size)} {V : Data G S}
    {ε₁ : ℝ}
    (hV : SupportedRegularData D.toSeqDom (Site.cast D.size_eq_N0 '' (W : Set (Site S.size)))
      (V.toLayer D) ε₁) (hε : 0 ≤ ε₁) : V.IsInteriorRegular D W ε₁ :=
  isInteriorRegular_of_forall_lt hε fun j hj y μ ν hμν hp hpW ↦ by
    have h := hV j μ ν _ ((D.isDataPlaquette_cast_iff hj y μ ν).2
      ⟨hμν.ne, D.isDataPlaquette_of_subset_sdiff hp⟩)
      ((D.forall_levelPoint_dataCorner_mem_iff hj y μ ν W).2 hpW)
    rwa [plaq_dataAtLevel_cast_of_subset D V hj hp] at h

/-- Upstream's supported data on the transported torus are its data. -/
theorem supportedRegularData_cast_univ_iff {V : Data G S} {ε₁ : ℝ} :
    SupportedRegularData D.toSeqDom
        (Site.cast D.size_eq_N0 '' ((Finset.univ : Finset (Site S.size)) : Set (Site S.size)))
        (V.toLayer D) ε₁ ↔ RegularData D.toSeqDom (V.toLayer D) ε₁ := by
  rw [Finset.coe_univ, Set.image_univ_of_surjective (Site.cast_surjective _),
    supportedRegularData_univ_iff]

/-- **Upstream's regular data are regular inside the layers** (Core, `def:regular-data`): if
upstream's data `V.toLayer` are regular with the constant `ε₁ ≥ 0`
(`CoreLean.RetainedVariational.RegularData`), then `|V_j(∂p) - 1| ≤ ε₁` on the plaquettes with
all corners in `Ω_j \ Ω_{j+1}`. -/
theorem isInteriorRegular_of_regularData {V : Data G S} {ε₁ : ℝ}
    (hV : RegularData D.toSeqDom (V.toLayer D) ε₁) (hε : 0 ≤ ε₁) :
    V.IsInteriorRegular D Finset.univ ε₁ :=
  isInteriorRegular_of_supportedRegularData (supportedRegularData_cast_univ_iff.2 hV) hε

end Data

/-! ### Upstream's data off the layers -/

section Exterior

variable {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} (hr : G.IsLogRadius r) {S : Scales}
  {e : ℕ} {he : e ≤ S.mT} {R : ℕ} (D : DomainSeq S e he R) [NeZero R]

/-- **One step of the average on upstream's lattices of `D.toSeqDom`**: the block average from
`T^{(n)}` to `T^{(n+1)}` is upstream's `Mcfg` with the domain and the logarithm of the Core
(`CoreLean.WilsonLoop.toConfig_blockAverage_cellNum` with the transport
`DomainSeq.cellNum_eq_nn`). -/
theorem DomainSeq.toConfig_blockAverage_cast {n : ℕ} (hn : n < S.k)
    (X : GField G (S.cellNum n)) :
    ((blockAverage G hr S.L (X.cast (S.L_mul_cellNum_succ (by omega)).symm)).cast
        (D.cellNum_eq_nn hn)).toConfig =
      Mcfg (SequenceAverages.hS D.toSeqDom) D.toSeqDom.mT D.toSeqDom.k (Average.InBall r)
        Average.logU n (X.cast (D.cellNum_eq_nn hn.le)).toConfig :=
  toConfig_blockAverage_cellNum hr S hn X

/-- **Off the layers upstream's data is our average where the loops lie in the ball** (Core,
`def:regular-data`, `def:average`, `lem:average`(ii)): let `c` be a bond of `T^{(n+1)}` whose
blocks `B(c₋) ∪ B(c₊)` lie in `Ω_n \ Ω_{n+1}` (so that `c` is not a bond of the layer `Γ_{n+1}`
and the bonds of `T^{(n)}` in its blocks are bonds of the layer `Γ_n`), and whose loops lie in the
ball of radius `r_G` for the field `V_n`.  Then upstream's data at `c`, the holomorphic average of
the configuration of the data of the layer `Γ_n`, is our average `M(V_n)(c)`. -/
theorem Data.dataAtLevel_succ_cast_eq_blockAverage (V : Data G S) {n : ℕ} (hn : n + 1 ≤ S.k)
    {b : Fin 4 × Site (S.cellNum (n + 1))} (hb : S.bondCells hn b ⊆ D.Ω n \ D.Ω (n + 1))
    (hloops : ((V n).cast (S.L_mul_cellNum_succ (by omega)).symm).toConfig.AvgLoopsAt r S.L
      b.1 b.2) :
    dataAtLevel D.toSeqDom (V.toLayer D) (n + 1) b.1 (b.2.cast (D.cellNum_eq_nn hn)) =
      blockAverage G hr S.L ((V n).cast (S.L_mul_cellNum_succ (by omega)).symm) b.1 b.2 := by
  have hnk : n < D.toSeqDom.k := hn
  have h₁ := Finset.mem_sdiff.1 (hb (S.centre_mem_bondCells_left hn b))
  have h₂ := Finset.mem_sdiff.1 (hb (S.centre_mem_bondCells_right hn b))
  have hq : ¬ IsLayerBond D.toSeqDom
      (n + 1, levelPoint D.toSeqDom (n + 1) (b.2.cast (D.cellNum_eq_nn hn)), b.1) := by
    rw [D.isLayerBond_levelPoint_cast_iff hn b, D.mem_layerBonds]
    exact fun h ↦ h.1.elim h₁.2 h₂.2
  set V' := ((V n).cast (D.cellNum_eq_nn (by omega : n ≤ S.k))).toConfig with hV'
  have e := nn_succ (SequenceAverages.hS D.toSeqDom) D.toSeqDom.mT D.toSeqDom.k n hnk
  -- the bonds of the blocks of `c` are bonds of the layer `Γ_n`, where `layerConfig` is `V_n`
  have hloc : ∀ σ w, blockPair (2 * SequenceAverages.hS D.toSeqDom + 1) b.1
      (b.2.cast (D.cellNum_eq_nn hn)) w →
      blockPair (2 * SequenceAverages.hS D.toSeqDom + 1) b.1 (b.2.cast (D.cellNum_eq_nn hn))
        (w + unit _ σ) →
      (layerConfig D.toSeqDom (V.toLayer D) n).cast e σ w = V'.cast e σ w := by
    intro σ w hw hw'
    have hz := D.centre_cast_mem_of_blockPair hn (S.isUnion_bondCells hn b) le_rfl
      (S.centre_mem_bondCells_left hn b) (S.centre_mem_bondCells_right hn b) hw
    have hz' := D.centre_cast_mem_of_blockPair hn (S.isUnion_bondCells hn b) le_rfl
      (S.centre_mem_bondCells_left hn b) (S.centre_mem_bondCells_right hn b) hw'
    set z : Site (S.cellNum n) := (w.cast e.symm).cast (D.cellNum_eq_nn (by omega)).symm
      with hz_def
    have hw_eq : w = (z.cast (D.cellNum_eq_nn (by omega))).cast e := by
      simp only [hz_def, Site.cast_cast_symm]
    have hmem : (σ, z) ∈ D.layerBonds n (by omega) := by
      have hz₁ := hb hz
      have hz₂ := hb hz'
      rw [Site.cast_add_unit, Site.cast_add_unit] at hz₂
      exact D.mem_layerBonds.2 ⟨Or.inl (Finset.mem_sdiff.1 hz₁).1, (Finset.mem_sdiff.1 hz₁).2,
        (Finset.mem_sdiff.1 hz₂).2⟩
    rw [hw_eq, Config.cast_apply_cast, Config.cast_apply_cast,
      Data.layerConfig_cast_of_mem_layerBonds D V (by omega) hmem, hV', GField.toConfig_cast,
      Config.cast_apply_cast, GField.toConfig_apply]
  have hloops' : (V'.cast e).AvgLoopsAt r (2 * SequenceAverages.hS D.toSeqDom + 1) b.1
      (b.2.cast (D.cellNum_eq_nn hn)) := by
    have hL : S.L = 2 * SequenceAverages.hS D.toSeqDom + 1 := S.L_eq_two_mul_blockRadius_add_one
    have h := (Config.avgLoopsAt_cast_iff hL (D.cellNum_eq_nn hn)
      (by rw [← hL, ← D.cellNum_eq_nn hn]) _ b.1 b.2).2 hloops
    simpa only [hV', GField.toConfig_cast, Config.cast_cast] using h
  have key := congrFun (congrFun (D.toConfig_blockAverage_cast hr hn (V n)) b.1)
    (b.2.cast (D.cellNum_eq_nn hn))
  rw [GField.toConfig_cast, Config.cast_apply_cast, GField.toConfig_apply] at key
  -- upstream's data off the layer, the locality, the first branch, and `M = Mcfg`
  exact (dataAtLevel_succ_of_not_isLayerBond _ _ _ _ hq).trans
    ((Mcfg_apply_congr hnk _ _ b.1 _ hloc).trans
      ((Mcfg_LogM_of_avgLoopsAt hnk V' b.1 _ hloops').trans
        ((congrFun (congrFun (Mcfg_inBall hnk V') b.1) _).symm.trans key.symm)))

/-- **On a bond of a plaquette of the data upstream's data is ours** (Core, `def:regular-data`):
let `2L ≤ RM`, let `W` contain `Ω₁` and be a union of cells of `T^{(1)}`, and let the data be
regular inside the layers on `W` with a constant `α ≥ 0`, `√N · 4L² α ≤ r_G`.  On a bond whose
ends are corners of a plaquette `p_{μν}(y)`, `μ ≠ ν`, of the data of `Γ_j` with all corners in
`W`, upstream's data at the level `j` is our data `dataPlaqField`: `V_j` on the bonds of the
layer, and on a bond `c` with no end in `Ω_j` the average `M(V_{j-1})(c)`, whose loops lie in
the ball of radius `r_G` by `lem:average-domain`(i) (its blocks lie in `W`, see the
implementation notes). -/
theorem Data.dataAtLevel_cast_eq_dataPlaqField (hRM : 2 * S.L ≤ R * S.L ^ e)
    {W : Finset (Site S.size)} (hW₁ : D.Ω 1 ⊆ W)
    (hWc : (S.grid 1 (S.one_le_mT.trans le_self_add)).IsUnion W) {V : Data G S}
    {α : ℝ} (hα : 0 ≤ α) (hsmall : Real.sqrt N * (4 * (S.L : ℝ) ^ 2 * α) ≤ r)
    (hV : V.IsInteriorRegular D W α) {j : ℕ} (hj : j ≤ S.k) {y : Site (S.cellNum j)} {μ ν : Fin 4}
    (hμν : μ ≠ ν) (hp : D.IsDataPlaquette j hj (y, μ, ν))
    (hpW : DomainSeq.plaqCornerSites j hj (y, μ, ν) ⊆ W) {b : Fin 4 × Site (S.cellNum j)}
    (hb₁ : (S.cells j hj).centre b.2 ∈ DomainSeq.plaqCornerSites j hj (y, μ, ν))
    (hb₂ : (S.cells j hj).centre (b.2 + unit _ b.1) ∈ DomainSeq.plaqCornerSites j hj (y, μ, ν)) :
    dataAtLevel D.toSeqDom (V.toLayer D) j b.1 (b.2.cast (D.cellNum_eq_nn hj)) =
      dataPlaqField hr D V j hj b.1 b.2 := by
  obtain ⟨⟨x, hx, hxΩ⟩, hout⟩ := hp
  by_cases hin : (S.cells j hj).centre b.2 ∈ D.Ω j ∨
      (S.cells j hj).centre (b.2 + unit _ b.1) ∈ D.Ω j
  · rw [Data.dataAtLevel_cast_of_mem_layerBonds D V hj
        (D.mem_layerBonds.2 ⟨hin, hout _ hb₁, hout _ hb₂⟩),
      dataPlaqField_apply_of_mem hr D V hj hin]
  cases j with
  | zero => exact absurd (Or.inl (D.Ω_zero ▸ Finset.mem_univ _)) hin
  | succ n =>
    obtain ⟨q, rfl⟩ : ∃ q, (S.cells (n + 1) hj).centre q = x := by
      simp only [DomainSeq.plaqCornerSites, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> exact ⟨_, rfl⟩
    have hcells := D.bondCells_subset_sdiff hRM hj (not_or.1 hin).1 (not_or.1 hin).2 hxΩ
      (DomainSeq.touch_of_mem_plaqCornerSites hμν hb₁ hx)
      (DomainSeq.touch_of_mem_plaqCornerSites hμν hb₂ hx)
    -- the blocks lie in `W`: in `Ω_n ⊆ Ω₁` for `n ≥ 1`, in the cells of `T^{(1)}` for `n = 0`
    have hcellsW : S.bondCells hj b ⊆ W := by
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · exact S.bondCells_subset hj hWc (hpW hb₁) (hpW hb₂)
      · exact hcells.trans (Finset.sdiff_subset.trans ((D.Ω_anti hn).trans hW₁))
    rw [dataPlaqField_succ_apply_of_not_mem hr D V hj hin,
      Data.dataAtLevel_succ_cast_eq_blockAverage hr D V hj hcells
        (S.avgLoopsAt_of_plaqDev_le hj (S.isUnion_bondCells hj b) le_rfl hα hsmall b.1 b.2
          (S.centre_mem_bondCells_left hj b) (S.centre_mem_bondCells_right hj b)
          fun p hp ↦ hV n (by omega) p (hp.trans hcells) (hp.trans hcellsW))]

/-- **On a plaquette of the data upstream's data and ours have the same holonomy** (Core,
`def:regular-data`), for a plaquette with all corners in a set `W` which contains `Ω₁` and is a
union of cells of `T^{(1)}`, for `2L ≤ RM` and data regular inside the layers on `W` with a
constant `α ≥ 0`, `√N · 4L² α ≤ r_G`, for either orientation `μ ≠ ν`. -/
theorem Data.plaq_dataAtLevel_cast (hRM : 2 * S.L ≤ R * S.L ^ e) {W : Finset (Site S.size)}
    (hW₁ : D.Ω 1 ⊆ W) (hWc : (S.grid 1 (S.one_le_mT.trans le_self_add)).IsUnion W)
    {V : Data G S} {α : ℝ} (hα : 0 ≤ α) (hsmall : Real.sqrt N * (4 * (S.L : ℝ) ^ 2 * α) ≤ r)
    (hV : V.IsInteriorRegular D W α) {j : ℕ} (hj : j ≤ S.k) {y : Site (S.cellNum j)} {μ ν : Fin 4}
    (hμν : μ ≠ ν) (hp : D.IsDataPlaquette j hj (y, μ, ν))
    (hpW : DomainSeq.plaqCornerSites j hj (y, μ, ν) ⊆ W) :
    plaq (dataAtLevel D.toSeqDom (V.toLayer D) j) μ ν (y.cast (D.cellNum_eq_nn hj)) =
      plaq (dataPlaqField hr D V j hj).toConfig μ ν y := by
  obtain ⟨c₀, c₁, c₂, c₃, c₃'⟩ := DomainSeq.centre_mem_plaqCornerSites hj y μ ν
  have E := fun b hb₁ hb₂ ↦
    Data.dataAtLevel_cast_eq_dataPlaqField hr D hRM hW₁ hWc hα hsmall hV hj hμν hp hpW (b := b)
      hb₁ hb₂
  rw [plaq_eq, plaq_eq, ← Site.cast_add_unit, ← Site.cast_add_unit, E (μ, y) c₀ c₁,
    E (ν, y + unit _ μ) c₁ c₃, E (μ, y + unit _ ν) c₂ c₃', E (ν, y) c₀ c₂]
  simp only [GField.toConfig_apply]

end Exterior

/-! ### Regular data on a support and on the torus -/

section Torus

variable {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} (hr : G.IsLogRadius r) {S : Scales}
  {e : ℕ} {he : e ≤ S.mT} {R : ℕ} {D : DomainSeq S e he R} [NeZero R]

/-- **Regular data on `W` are upstream's regular supported data** (Core, `def:regular-data`, on a
support by `thm:support`): for a sequence of domains with `2L ≤ RM`, a set `W` which contains
`Ω₁` and is a union of cells of `T^{(1)}`, and `√N · 4L² ε₁ ≤ r_G` (`lem:average-domain`(i)), the
data `V` are regular on `W` with the constant `ε₁` if and only if upstream's data `V.toLayer` are
regular on the transported `W` (`CoreLean.RetainedVariational.SupportedRegularData`).  For
`ε₁ < 0` both say that there is no plaquette of the data with all corners in `W`. -/
theorem isRegularData_iff_supportedRegularData (hRM : 2 * S.L ≤ R * S.L ^ e)
    {W : Finset (Site S.size)} (hW₁ : D.Ω 1 ⊆ W)
    (hWc : (S.grid 1 (S.one_le_mT.trans le_self_add)).IsUnion W) {V : Data G S} {ε₁ : ℝ}
    (hsmall : Real.sqrt N * (4 * (S.L : ℝ) ^ 2 * ε₁) ≤ r) :
    IsRegularData hr D W V ε₁ ↔
      SupportedRegularData D.toSeqDom (Site.cast D.size_eq_N0 '' (W : Set (Site S.size)))
        (V.toLayer D) ε₁ := by
  rcases lt_or_ge ε₁ 0 with hneg | hε₀
  · constructor
    · intro hV j μ ν x hp hx
      have hj : j ≤ S.k := hp.1
      obtain ⟨y, rfl⟩ := Site.cast_surjective (D.cellNum_eq_nn hj) x
      obtain ⟨hμν, hdp⟩ := (D.isDataPlaquette_cast_iff hj y μ ν).1 hp
      exact absurd ((plaqDev _ _).2.trans (hV.plaqDev_le_of_isDataPlaquette hr hj hμν hdp
        ((D.forall_levelPoint_dataCorner_mem_iff hj y μ ν W).1 hx))) hneg.not_ge
    · rintro hV j hj ⟨y, μ, ν⟩ hp hpW
      obtain ⟨h, hdp⟩ := D.mem_layerPlaquettes_iff_isDataPlaquette.1 hp
      exact absurd ((hs_nonneg _).trans
        (hV j μ ν _ ((D.isDataPlaquette_cast_iff hj y μ ν).2 ⟨h.ne, hdp⟩)
          ((D.forall_levelPoint_dataCorner_mem_iff hj y μ ν W).2 hpW))) hneg.not_ge
  constructor
  · intro hV j μ ν x hp hx
    have hj : j ≤ S.k := hp.1
    obtain ⟨y, rfl⟩ := Site.cast_surjective (D.cellNum_eq_nn hj) x
    obtain ⟨hμν, hdp⟩ := (D.isDataPlaquette_cast_iff hj y μ ν).1 hp
    have hpW := (D.forall_levelPoint_dataCorner_mem_iff hj y μ ν W).1 hx
    rw [Data.plaq_dataAtLevel_cast hr D hRM hW₁ hWc hε₀ hsmall
      (IsRegularData.isInteriorRegular hr hV hε₀) hj hμν hdp hpW]
    exact hV.plaqDev_le_of_isDataPlaquette hr hj hμν hdp hpW
  · rintro hV j hj ⟨y, μ, ν⟩ hp hpW
    obtain ⟨h, hdp⟩ := D.mem_layerPlaquettes_iff_isDataPlaquette.1 hp
    have hP := hV j μ ν _ ((D.isDataPlaquette_cast_iff hj y μ ν).2 ⟨h.ne, hdp⟩)
      ((D.forall_levelPoint_dataCorner_mem_iff hj y μ ν W).2 hpW)
    rwa [Data.plaq_dataAtLevel_cast hr D hRM hW₁ hWc hε₀ hsmall
      (Data.isInteriorRegular_of_supportedRegularData hV hε₀) hj h.ne hdp hpW] at hP

/-- `isRegularData_iff_supportedRegularData` for `ε₁ ≤ α_M = r_G/(8√N L²)`, the constant of
`lem:average-domain`. -/
theorem isRegularData_iff_supportedRegularData_of_le_avgDomainConst
    (hRM : 2 * S.L ≤ R * S.L ^ e) {W : Finset (Site S.size)} (hW₁ : D.Ω 1 ⊆ W)
    (hWc : (S.grid 1 (S.one_le_mT.trans le_self_add)).IsUnion W) {V : Data G S} {ε₁ : ℝ}
    (hε : ε₁ ≤ avgDomainConst N r S.L) :
    IsRegularData hr D W V ε₁ ↔
      SupportedRegularData D.toSeqDom (Site.cast D.size_eq_N0 '' (W : Set (Site S.size)))
        (V.toLayer D) ε₁ :=
  isRegularData_iff_supportedRegularData hr hRM hW₁ hWc
    (sqrt_mul_le_of_le_avgDomainConst hr.pos.le hε)

/-- **Regular data on the torus are upstream's regular data** (Core, `def:regular-data`): for a
sequence of domains with `2L ≤ RM` and `√N · 4L² ε₁ ≤ r_G` (`lem:average-domain`(i)), the data
`V` are regular on the torus with the constant `ε₁` if and only if upstream's data `V.toLayer` on
the bonds of the layers are regular with the constant `ε₁`
(`CoreLean.RetainedVariational.RegularData`).  For `ε₁ < 0` both say that there is no plaquette
of the data. -/
theorem isRegularData_univ_iff (hRM : 2 * S.L ≤ R * S.L ^ e) {V : Data G S} {ε₁ : ℝ}
    (hsmall : Real.sqrt N * (4 * (S.L : ℝ) ^ 2 * ε₁) ≤ r) :
    IsRegularData hr D Finset.univ V ε₁ ↔ RegularData D.toSeqDom (V.toLayer D) ε₁ :=
  (isRegularData_iff_supportedRegularData hr hRM (Finset.subset_univ _) CubeGrid.isUnion_univ
    hsmall).trans Data.supportedRegularData_cast_univ_iff

/-- `isRegularData_univ_iff` for `ε₁ ≤ α_M = r_G/(8√N L²)`, the constant of
`lem:average-domain`. -/
theorem isRegularData_univ_iff_of_le_avgDomainConst (hRM : 2 * S.L ≤ R * S.L ^ e)
    {V : Data G S} {ε₁ : ℝ} (hε : ε₁ ≤ avgDomainConst N r S.L) :
    IsRegularData hr D Finset.univ V ε₁ ↔ RegularData D.toSeqDom (V.toLayer D) ε₁ :=
  isRegularData_univ_iff hr hRM (sqrt_mul_le_of_le_avgDomainConst hr.pos.le hε)

end Torus

end WilsonLoop

end CoreLean
