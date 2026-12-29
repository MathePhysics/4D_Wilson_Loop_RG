module

public import CoreLean.RetainedStepMinimiser
public import CoreLean.WilsonLoop.Core.MeanTransport
public import CoreLean.WilsonLoop.Core.RegularDataBridge

/-!
# The axial gauge of the mean transports in upstream's terms — `def:axial-gauge`, rule `m`

Upstream states the axial gauge of a step of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`,
`def:axial-gauge` for the mean transports, the rule of the step: "Throughout this subsection the
mean transports are used, 𝔱 = m") as `CoreLean.RetainedGaugedBound.AxialOnBlock`: along the
chains of every block of the determining set, the transport
`CoreLean.RetainedGauge.transportFromParent S .mean U j x` of upstream's holomorphic average of
order `j` from the parent `up (parent x)` of a point `x` of the level `j` to `x` is `1`.  Ours is
`DomainSeq.IsAxialGauge` for the rule `TransportRule.mean` (`Core/AxialGauge.lean`,
`Core/MeanTransport.lean`), and `DomainSeq.IsAxialGaugeOf` relative to a field, which is upstream's
`CoreLean.RetainedGauge.InAxialGauge S .mean`.  This file shows that the two models agree on the
fields for which the Core's averages and mean transports are defined along the chains
(`DomainSeq.MeanChains`).

## Main definitions

* `CoreLean.WilsonLoop.DomainSeq.MeanChainsAt`: along the chain of a fine site, the field lies in
  the Core's domain of the averages on the cells of the chain, and its averages lie in the domain
  of the mean (`def:axial-gauge`: "gauge fields ... for which the averages and the transports below
  are defined"); `CoreLean.WilsonLoop.DomainSeq.MeanChains`: the same at every fine site.

## Main statements

* `CoreLean.WilsonLoop.Scales.blockCentre_cast_eq_up`: the centre of the block of order one of a
  point of `T^{(n)}` is upstream's `up` of its parent;
  `CoreLean.WilsonLoop.DomainSeq.parent_cast`,
  `CoreLean.WilsonLoop.DomainSeq.parentCoordinate_cast`: upstream's parent and block coordinates
  of a point of `T^{(n)}` are our parent and `Scales.blockPt`.
* `CoreLean.WilsonLoop.DomainSeq.meanTrans_eq_blockTransport_parent`: the mean transport is
  upstream's `CoreLean.RetainedGauge.blockTransport .mean` from the parent, in upstream's
  coordinates.
* `CoreLean.WilsonLoop.DomainSeq.MeanChainsAt.eqOnBlock_averaged`: along the chains, our averages
  are upstream's holomorphic `averaged` on the blocks of order one which the transports read.
* `CoreLean.WilsonLoop.TransportRule.mean_chainStep_eq_transportFromParent`: along the chains, the
  steps `M^j(F)_m(x_{j+1}, x_j)` of the mean rule are upstream's `transportFromParent .mean`.
* `CoreLean.RetainedGauge.inAxialGauge_iff_transportFromParent`: upstream's `InAxialGauge`, an
  equation at the children of the points of the determining blocks, as an equation of the
  transports from the parents at the points of the blocks.
* `CoreLean.WilsonLoop.DomainSeq.forall_lt_sc_iff_forall_mem_Δy`: the points of the chains
  `x_n`, `n < j(x)`, of the fine sites are the points of the levels `n < j(y)` of upstream's
  determining blocks `Δ(y)`.
* `CoreLean.WilsonLoop.DomainSeq.MeanChains.isAxialGauge_iff_axialOnBlock`,
  `CoreLean.WilsonLoop.DomainSeq.MeanChains.isAxialGaugeOf_iff_inAxialGauge`: **our axial gauge of
  the mean rule is upstream's**, for a field (`AxialOnBlock` on every block) and for a field
  relative to another (`InAxialGauge .mean`).

## Implementation notes

* **The coordinates.**  Our lattice `T^{(n)}` is upstream's level `n` along
  `DomainSeq.cellNum_eq_nn`.  The centre of the block of order one of `z` has the coordinates
  `L ⌊(z + h)/L⌋`, `h = (L - 1)/2`, in both models; the coordinates of a point in its block are
  its offsets `Scales.axialOffset` from the centre (ours, `valMinAbs`) and
  `CoreLean.RetainedGauge.parentCoordinate` (upstream's, a choice of offsets in `[-h, h]`), equal
  by upstream's `parentCoordinate_child`.
* **`MeanChainsAt`.**  The Core's averages and transports are partial, and `def:axial-gauge` is
  stated for fields at which "the averages and the transports below are defined"; our rule is
  total (`TransportRule.mean` is the axial transport off the domain of the mean), so the clause
  becomes the hypothesis that, along the chains, the field lies in the Core's domain of the
  averages (`fineAvgDomainOn`) and the averages lie in the domain of the mean.  On the domain of
  the averages our averages (`fieldAverage`, the Core's `M^n`) are upstream's `averaged` (the
  holomorphic continuation, read without a domain) by the locality of the averages
  (`fieldAverage_apply_eq_Mpow_LogM`, `lem:average`(ii)), which gives
  `MeanChainsAt.eqOnBlock_averaged`.  Both clauses are local to the cells of the chains.  They
  hold at the fields the Core feeds to the axial gauge, those with small plaquettes on the
  domains `Ω_j` (the proof of `lem:axial-smallness`): `DomainSeq.meanChains_of_plaqDev_le`
  (`Core/MeanChainsRegular.lean`), and at the background of a step
  `DomainSeq.IsStepSetting.meanChains_stepBackgroundField` (`Core/StepDataBridge.lean`).  The
  domain of the mean is the Core's, of the radius `ϱ_m = min{2^{-10}, r_G/8}`
  (`GaugeGroup.meanRadiusOf r`) for the number `r_G = r` of the parameter `hr : G.IsLogRadius r`,
  the same as that of the averages and of the rule `TransportRule.mean S hr hG`.
* **Homes.**  `CoreLean.RetainedGauge.inAxialGauge_iff_transportFromParent` is a statement on
  upstream's definitions, and belongs to `CoreLean/RetainedStepMinimiser.lean`, next to
  `axialOnBlock_of_inAxialGauge_oneC`; it is here so as not to change upstream's file.

## References

* Core, `def:axial-gauge`, `def:transports`, `def:average`, `lem:average`(ii),
  `def:group-mean`(ii), `def:block-paths`(i), `lem:axial-smallness`, the start of the subsection
  of `def:step-setting`.
-/

@[expose] public section

noncomputable section

namespace CoreLean

variable {N : ℕ}

local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

open LatticePaths BlockPaths RelativeAverage MultiscaleAverages SequenceIndex SequenceAverages
  RetainedGauge RetainedInteriorParentChain RetainedGaugedBound

/-! ### Upstream's axial gauge at the points of the determining blocks -/

/-- **Upstream's axial gauge as an equation of the transports from the parents** (Core,
`def:axial-gauge`): `U` is in the axial gauge of `U₀` for the rule `t` iff, at every point `x` of
a level `j < j(y)` in a determining block `Δ(y)`, the transports of the averages of order `j` of
`U` and of `U₀` from the parent of `x` to `x` agree.  Upstream's `InAxialGauge` states this at the
children of the points of the level `j + 1` in the block, which are the points of the level `j`
in it (`RetainedAxialRepresentative.child_in_determining_block`,
`parent_mem_determining_block`). -/
theorem RetainedGauge.inAxialGauge_iff_transportFromParent {S : Lattices.SeqDom}
    {t : RetainedGauge.TransportRule} {U₀ U : Config N (SequenceAverages.N0 S)} :
    InAxialGauge S t U₀ U ↔ ∀ (p : BPt S) (j : ℕ), j < p.val.1 →
      ∀ x : Site (nn (hS S) S.mT S.k j), levelPoint S j x ∈ S.Δy p.val →
        transportFromParent S t U j x = transportFromParent S t U₀ j x := by
  refine ⟨fun h p j hj x hx ↦ h p j hj _ (parent_mem_determining_block S p hj x hx) _,
    fun h p j hj z hz x ↦ ?_⟩
  have e := h p j hj _
    (CoreLean.RetainedAxialRepresentative.child_in_determining_block S p hj z hz x)
  unfold transportFromParent at e
  rwa [parent_of_child S (hj.trans_le p.property.1) z _ (offP_inM _ _),
    parentCoordinate_child S (hj.trans_le p.property.1) z x] at e

namespace WilsonLoop

/-! ### The blocks of order one in upstream's coordinates -/

namespace Scales

variable {S : Scales} {n : ℕ} (hn : n + 1 ≤ S.k)

/-- **The centre of a block of order one is upstream's `up` of its parent**: the centre of the
block of order one of a point `z` of `T^{(n)}` is the point `L y` of `T^{(n)}`, `y ∈ T^{(n+1)}`
the parent of `z`, read on upstream's lattices along `cellNum = nn`. -/
theorem blockCentre_cast_eq_up (z : Site (S.cellNum n)) :
    (S.blockCentre n hn z).cast (cellNum_eq_nn (by omega)) =
      up S.blockRadius S.mT S.k n
        (Site.cast (cellNum_eq_nn hn)
          (CubeGrid.parent (S.cells n (by omega)) (S.cells (n + 1) hn) z)) := by
  rw [blockCentre_eq_cast_scaleSite, Site.cast_cast]
  exact (up_cast_eq_cast_scaleSite hn _ _).symm

/-- A point of `T^{(n)}`, read on upstream's lattice, is upstream's `up` of its parent shifted by
its offsets `Scales.axialOffset` from the centre of its block. -/
theorem cast_eq_ofs_up (z : Site (S.cellNum n)) :
    z.cast (cellNum_eq_nn (by omega)) =
      ofs (up S.blockRadius S.mT S.k n
        (Site.cast (cellNum_eq_nn hn)
          (CubeGrid.parent (S.cells n (by omega)) (S.cells (n + 1) hn) z)))
        (S.axialOffset hn z) := by
  calc z.cast _
      = (ofs (S.blockCentre n hn z) (S.axialOffset hn z)).cast (cellNum_eq_nn (by omega)) := by
        rw [S.ofs_axialOffset hn z]
    _ = _ := by rw [Site.cast_ofs, blockCentre_cast_eq_up]

/-- The offsets of a point of `T^{(n)}` from the centre of its block lie in upstream's box
`[-h, h]⁴`, `h = (L - 1) / 2` (`CoreLean.AxialReference.InM`). -/
theorem inM_axialOffset (z : Site (S.cellNum n)) :
    AxialReference.InM S.blockRadius (S.axialOffset hn z) := fun σ ↦ by
  have := S.natAbs_axialOffset_le hn z σ
  simp only [blockRadius]
  omega

end Scales

namespace DomainSeq

variable {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} (D : DomainSeq S e he R) [NeZero R]
  {n : ℕ} (hn : n + 1 ≤ S.k)

/-- **Upstream's parent of a point of `T^{(n)}` is ours** (`CoreLean.RetainedInteriorParentChain.
parent`): the point of `T^{(n+1)}` whose block of order one contains it. -/
theorem parent_cast (z : Site (S.cellNum n)) :
    parent D.toSeqDom n (z.cast (D.cellNum_eq_nn (by omega))) =
      Site.cast (D.cellNum_eq_nn hn)
        (CubeGrid.parent (S.cells n (by omega)) (S.cells (n + 1) hn) z) := by
  refine (congrArg (parent D.toSeqDom n) (S.cast_eq_ofs_up hn z)).trans ?_
  exact parent_of_child D.toSeqDom hn _ _ (S.inM_axialOffset hn z)

/-- **Upstream's coordinates of a point in its block are ours**
(`CoreLean.RetainedGauge.parentCoordinate`): they are `Scales.blockPt`, the point of upstream's
block at the offsets of the point from the centre of its block of order one. -/
theorem parentCoordinate_cast (z : Site (S.cellNum n)) :
    parentCoordinate D.toSeqDom n (z.cast (D.cellNum_eq_nn (by omega))) = S.blockPt hn z := by
  have h := parentCoordinate_child D.toSeqDom hn
    (Site.cast (D.cellNum_eq_nn hn) (CubeGrid.parent (S.cells n (by omega)) (S.cells (n + 1) hn) z))
    (S.blockPt hn z)
  rw [show offP (hS D.toSeqDom) (S.blockPt hn z) = S.axialOffset hn z from S.offP_blockPt hn z]
    at h
  exact (congrArg (parentCoordinate D.toSeqDom n) (S.cast_eq_ofs_up hn z)).trans h

/-- Upstream's `up` of the parent of a point of `T^{(n)}` is the centre of its block of order
one. -/
theorem up_parent_cast (z : Site (S.cellNum n)) :
    up (hS D.toSeqDom) D.toSeqDom.mT D.toSeqDom.k n
        (parent D.toSeqDom n (z.cast (D.cellNum_eq_nn (by omega)))) =
      (S.blockCentre n hn z).cast (D.cellNum_eq_nn (by omega)) := by
  rw [D.parent_cast hn]
  exact (S.blockCentre_cast_eq_up hn z).symm

/-- **The mean transport in upstream's coordinates**: the mean transport `𝐔(y, x)` of a
configuration on `T^{(n)}` from the centre of the block of order one of `x` to `x` is upstream's
`CoreLean.RetainedGauge.blockTransport .mean` of the configuration, read on upstream's level `n`,
from `up (parent x)` to the point `parentCoordinate x` of upstream's block. -/
theorem meanTrans_eq_blockTransport_parent (V : Config N (S.cellNum n)) (z : Site (S.cellNum n)) :
    S.meanTrans hn V z =
      blockTransport .mean (V.cast (D.cellNum_eq_nn (by omega)))
        (up (hS D.toSeqDom) D.toSeqDom.mT D.toSeqDom.k n
          (parent D.toSeqDom n (z.cast (D.cellNum_eq_nn (by omega)))))
        (hS D.toSeqDom) (parentCoordinate D.toSeqDom n (z.cast (D.cellNum_eq_nn (by omega)))) := by
  rw [D.up_parent_cast hn, D.parentCoordinate_cast hn]
  exact (trans_cast _ V _ _ _).symm

end DomainSeq

/-! ### The chains of the mean transports -/

namespace DomainSeq

variable {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} {S : Scales} {e : ℕ}
  {he : e ≤ S.mT} {R : ℕ} (D : DomainSeq S e he R) [NeZero R] (hr : G.IsLogRadius r)

/-- **The averages and the mean transports along the chain of a site are defined** (Core,
`def:axial-gauge`: "Let `U_0` and `U` be gauge fields on `T^{(0)}` for which the averages and the
transports below are defined"; `def:average`, `def:group-mean`(ii)): along the chain
`x₀ = x, x₁, …, x_{j(x)}` of the fine site `x`, at every step `n < j(x)`,

* `avgDomain`: the field lies in the Core's domain of the averages up to the order `n`
  (`fineAvgDomainOn`) on the cell `B^{n+1}(x)` of scale `n + 1` of `x`, which contains the block of
  order one of `x_n`, so that the average `M^n(F)` (`fieldAverage`) is defined there;
* `meanDomain`: the average `M^n(F)` lies in the Core's domain of the mean at `x_n`, of the radius
  `ϱ_m = GaugeGroup.meanRadiusOf r`, so that its mean transport from `x_{n+1}` to `x_n` is
  defined and is the value of `TransportRule.mean S hr hG`.

The index of the chain is the scale `j(x) = D.toDomSeq.sc x` of `x`, as in
`DomainSeq.HasChainSteps`.  Both clauses read the field only on the cells of `x`; see the module
docstring.  They hold at the fields with small plaquettes on the domains `Ω_j`, which the Core
feeds to the axial gauge (`DomainSeq.meanChains_of_plaqDev_le`; a constructor from the domain of
the averages on the determining cell is `DomainSeq.MeanChainsAt.of_mem_fineAvgDomainOn`). -/
structure MeanChainsAt (x : Site S.size) (F : GField G S.size) : Prop where
  /-- The averages are defined on the cells of the chain. -/
  avgDomain (n : ℕ) (hn : n < D.toDomSeq.sc x) :
    F ∈ fineAvgDomainOn S hr
      ((S.cells (n + 1) (D.lt_k_of_lt_sc hn)).sites
        ((S.cells (n + 1) (D.lt_k_of_lt_sc hn)).cubeOf x)) n (D.lt_k_of_lt_sc hn).le
  /-- The averages lie in the domain of the mean along the chain. -/
  meanDomain (n : ℕ) (hn : n < D.toDomSeq.sc x) :
    S.MeanDomain (D.lt_k_of_lt_sc hn) (GaugeGroup.meanRadiusOf r)
      (fieldAverage S hr n (D.lt_k_of_lt_sc hn).le F).toConfig
      ((S.cells n (D.lt_k_of_lt_sc hn).le).cubeOf x)

/-- **The averages and the mean transports along the chains are defined** (Core,
`def:axial-gauge`): `DomainSeq.MeanChainsAt` at every fine site. -/
def MeanChains (F : GField G S.size) : Prop :=
  ∀ x, D.MeanChainsAt hr x F

variable {D hr}

/-- **Along the chains, the averages are upstream's** (Core, `lem:average`(ii)): on the block of
order one of the point `x_n`, `n < j(x)`, of the chain of `x`, the average `M^n(F)`
(`fieldAverage`) is upstream's holomorphic average `CoreLean.RetainedGauge.averaged` of order `n`,
read on our lattice. -/
theorem MeanChainsAt.eqOnBlock_averaged {x : Site S.size} {F : GField G S.size}
    (hF : D.MeanChainsAt hr x F) {n : ℕ} (hn : n < D.toDomSeq.sc x) :
    S.EqOnBlock (D.lt_k_of_lt_sc hn) ((S.cells n (D.lt_k_of_lt_sc hn).le).cubeOf x)
      (fieldAverage S hr n (D.lt_k_of_lt_sc hn).le F).toConfig
      ((averaged D.toSeqDom (F.toConfig.cast D.size_eq_N0) n).cast
        (D.cellNum_eq_nn (D.lt_k_of_lt_sc hn).le).symm) := by
  have hk := D.lt_k_of_lt_sc hn
  have hdvd := S.cells_side_dvd_cells hk.le hk n.le_succ
  have hmem : ∀ w, CubeGrid.parent (S.cells n hk.le) (S.cells (n + 1) hk) w =
      CubeGrid.parent (S.cells n hk.le) (S.cells (n + 1) hk) ((S.cells n hk.le).cubeOf x) →
      (S.cells n hk.le).centre w ∈ (S.cells (n + 1) hk).sites ((S.cells (n + 1) hk).cubeOf x) :=
    fun w hw ↦ by
      rw [← CubeGrid.parent_cubeOf hdvd, ← hw]
      exact CubeGrid.centre_mem_sites_parent hdvd w
  intro b hb
  obtain ⟨hb₁, hb₂⟩ := mem_bondsIn.1 hb
  have h := fieldAverage_apply_eq_Mpow_LogM S hr hk.le
    ((CubeGrid.isUnion_sites _).of_dvd hdvd) (hF.avgDomain n hn) le_rfl b.1 b.2
    (hmem _ (CubeGrid.mem_children.1 hb₁)) (hmem _ (CubeGrid.mem_children.1 hb₂))
  refine h.trans ?_
  conv_rhs => rw [← Site.cast_symm_cast (D.cellNum_eq_nn hk.le) b.2]
  rw [Config.cast_apply_cast, ← GField.toConfig_cast]
  rfl

end DomainSeq

namespace TransportRule

variable {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} {S : Scales} {e : ℕ}
  {he : e ≤ S.mT} {R : ℕ} (D : DomainSeq S e he R) [NeZero R]

omit [CompactSpace G.carrier] in
/-- **The mean rule is upstream's `transportFromParent .mean`** (Core, `def:transports`,
`def:group-mean`(ii)): the transport of a field `A` on `T^{(j)}`, `j < k`, from the centre of the
block of order one of `z` to `z`, for the rule `TransportRule.mean S hr hG`, is upstream's
`CoreLean.RetainedGauge.transportFromParent D.toSeqDom .mean U j z` of a configuration `U` of the
fine lattice, if `A` lies in the domain of the mean at `z` and agrees on the block of order one of
`z` with upstream's average `averaged D.toSeqDom U j`. -/
theorem mean_transport_eq_transportFromParent (hr : G.IsLogRadius r) (hG : G.LieInput) {j : ℕ}
    (hj : j + 1 ≤ S.k) (A : GField G (S.cellNum j))
    (U : Config N (SequenceAverages.N0 D.toSeqDom)) {z : Site (S.cellNum j)}
    (hA : S.MeanDomain hj (GaugeGroup.meanRadiusOf r) A.toConfig z)
    (hAU : S.EqOnBlock hj z A.toConfig
      ((averaged D.toSeqDom U j).cast (D.cellNum_eq_nn (by omega)).symm)) :
    ((mean S hr hG).transport j hj A z : GLN) =
      transportFromParent D.toSeqDom .mean U j (z.cast (D.cellNum_eq_nn (by omega))) := by
  rw [mean_transport_of_meanDomain hr hG hj hA, S.meanTrans_congr hj hAU,
    D.meanTrans_eq_blockTransport_parent hj, Config.cast_cast, Config.cast_rfl]
  rfl

/-- **The steps of the chains of the mean rule are upstream's `transportFromParent .mean`** (Core,
`def:axial-gauge`): along the chain of a fine site `x` with `DomainSeq.MeanChainsAt`, the transport
`M^n(F)_m(x_{n+1}, x_n)`, `n < j(x)`, of the average of order `n` of `F` is upstream's
`transportFromParent D.toSeqDom .mean` of `F` at the point `x_n` of the level `n`. -/
theorem mean_chainStep_eq_transportFromParent (hr : G.IsLogRadius r) (hG : G.LieInput)
    {F : GField G S.size} {x : Site S.size} (hF : D.MeanChainsAt hr x F) {n : ℕ}
    (hn : n < D.toDomSeq.sc x) :
    ((mean S hr hG).chainStep hr F n x : GLN) =
      transportFromParent D.toSeqDom .mean (F.toConfig.cast D.size_eq_N0) n
        (Site.cast (D.cellNum_eq_nn (D.lt_k_of_lt_sc hn).le)
          ((S.cells n (D.lt_k_of_lt_sc hn).le).cubeOf x)) := by
  rw [chainStep_of_lt _ _ (D.lt_k_of_lt_sc hn)]
  exact mean_transport_eq_transportFromParent D hr hG _ _ _ (hF.meanDomain n hn)
    (hF.eqOnBlock_averaged hn)

end TransportRule

namespace DomainSeq

variable {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} {S : Scales} {e : ℕ}
  {he : e ≤ S.mT} {R : ℕ} {D : DomainSeq S e he R} [NeZero R] {hr : G.IsLogRadius r}
  {hG : G.LieInput}

omit [CompactSpace G.carrier] in
/-- **The points of the chains are the points of the determining blocks** (Core, `eq:layers`,
`def:axial-gauge`): a property of the points of the levels holds at the points `x_n`, `n < j(x)`,
of the chains of all fine sites `x` iff it holds, in every determining block `Δ(y)` of upstream,
at the points of the levels `n < j(y)`. -/
theorem forall_lt_sc_iff_forall_mem_Δy
    {P : ∀ n, Site (nn (hS D.toSeqDom) D.toSeqDom.mT D.toSeqDom.k n) → Prop} :
    (∀ (x : Site S.size) (n : ℕ) (hn : n < D.toDomSeq.sc x),
        P n (Site.cast (D.cellNum_eq_nn (D.lt_k_of_lt_sc hn).le)
          ((S.cells n (D.lt_k_of_lt_sc hn).le).cubeOf x))) ↔
      ∀ (p : BPt D.toSeqDom) (n : ℕ), n < p.val.1 →
        ∀ x, levelPoint D.toSeqDom n x ∈ D.toSeqDom.Δy p.val → P n x := by
  constructor
  · intro h p n hn x hx
    have hnk : n ≤ S.k := hn.le.trans p.2.1
    obtain ⟨z, rfl⟩ := Site.cast_surjective (D.cellNum_eq_nn hnk) x
    have := h _ n (hn.trans_eq (D.sc_centre_of_levelPoint_mem_Δy p hnk z hx).symm)
    rwa [(CubeGrid.cubeOf_centre (g := S.cells n hnk) z :)] at this
  · intro h x n hn
    have hnk := (D.lt_k_of_lt_sc hn).le
    set w : Site (S.cellNum n) := (S.cells n hnk).cubeOf x
    have hmem := mem_determiningBlockOfFine D.toSeqDom
      (Site.cast D.size_eq_N0 ((S.cells n hnk).centre w))
    rw [D.ef_eq_emb, Site.cast_symm_cast, ← D.levelPoint_cast hnk] at hmem
    refine h _ n ?_ _ hmem
    rw [← D.sc_centre_of_levelPoint_mem_Δy _ hnk w hmem]
    exact hn.trans_eq (D.sc_centre_cubeOf hn.le).symm

/-- **Our axial gauge of the mean rule is upstream's** (Core, `def:axial-gauge` for the rule `m`,
the rule of the step): a fine field `F` with `DomainSeq.MeanChains` is in the axial gauge of
`TransportRule.mean` (`DomainSeq.IsAxialGauge`) iff it satisfies upstream's axial equations
`CoreLean.RetainedGaugedBound.AxialOnBlock` on every block of the determining set. -/
theorem MeanChains.isAxialGauge_iff_axialOnBlock {F : GField G S.size} (hF : D.MeanChains hr F) :
    D.IsAxialGauge (TransportRule.mean S hr hG) hr F ↔
      ∀ p, AxialOnBlock D.toSeqDom p (F.toConfig.cast D.size_eq_N0) := by
  refine Iff.trans ?_ (forall_lt_sc_iff_forall_mem_Δy (P := fun n y ↦
    transportFromParent D.toSeqDom .mean (F.toConfig.cast D.size_eq_N0) n y = 1))
  refine forall_congr' fun x ↦ forall₂_congr fun n hn ↦ ?_
  rw [← TransportRule.mean_chainStep_eq_transportFromParent D hr hG (hF x) hn]
  exact Subtype.ext_iff

/-- **Our axial gauge of the mean rule is upstream's** (Core, `def:axial-gauge` for the rule `m`):
a fine field in the axial gauge of `TransportRule.mean` with `DomainSeq.MeanChains` satisfies
upstream's axial equations `CoreLean.RetainedGaugedBound.AxialOnBlock` on every block of the
determining set. -/
theorem axialOnBlock_of_isAxialGauge_mean_of_meanChains {F : GField G S.size}
    (hax : D.IsAxialGauge (TransportRule.mean S hr hG) hr F) (hF : D.MeanChains hr F)
    (p : BPt D.toSeqDom) : AxialOnBlock D.toSeqDom p (F.toConfig.cast D.size_eq_N0) :=
  hF.isAxialGauge_iff_axialOnBlock.1 hax p

/-- **Our axial gauge of the mean rule relative to a field is upstream's** (Core, `def:axial-gauge`
for the rule `m`): for fine fields `F₀` and `F` with `DomainSeq.MeanChains`, `F` is in the axial
gauge of `F₀` for `TransportRule.mean` (`DomainSeq.IsAxialGaugeOf`) iff it is so for upstream's
`CoreLean.RetainedGauge.InAxialGauge .mean`. -/
theorem MeanChains.isAxialGaugeOf_iff_inAxialGauge {F₀ F : GField G S.size}
    (h₀ : D.MeanChains hr F₀) (hF : D.MeanChains hr F) :
    D.IsAxialGaugeOf (TransportRule.mean S hr hG) hr F₀ F ↔
      InAxialGauge D.toSeqDom .mean (F₀.toConfig.cast D.size_eq_N0)
        (F.toConfig.cast D.size_eq_N0) := by
  rw [inAxialGauge_iff_transportFromParent]
  refine Iff.trans ?_ (forall_lt_sc_iff_forall_mem_Δy (P := fun n y ↦
    transportFromParent D.toSeqDom .mean (F.toConfig.cast D.size_eq_N0) n y =
      transportFromParent D.toSeqDom .mean (F₀.toConfig.cast D.size_eq_N0) n y))
  refine forall_congr' fun x ↦ forall₂_congr fun n hn ↦ ?_
  rw [← TransportRule.mean_chainStep_eq_transportFromParent D hr hG (hF x) hn,
    ← TransportRule.mean_chainStep_eq_transportFromParent D hr hG (h₀ x) hn]
  exact Subtype.ext_iff

end DomainSeq

end WilsonLoop

end CoreLean
