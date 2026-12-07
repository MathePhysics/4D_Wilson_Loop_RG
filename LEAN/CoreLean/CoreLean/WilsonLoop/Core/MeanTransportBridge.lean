import CoreLean.RetainedGaugedBound
import CoreLean.WilsonLoop.Core.MeanTransport
import CoreLean.WilsonLoop.Core.RegularDataBridge

/-!
# The axial gauge of the mean transports in upstream's terms — `def:axial-gauge`, rule `m`

Upstream states the axial gauge of a step of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`,
`def:axial-gauge` for the mean transports, the rule of the step: "Throughout this subsection the
mean transports are used, 𝔱 = m") as `CoreLean.RetainedGaugedBound.AxialOnBlock`: along the
chains of every block of the determining set, the transport
`CoreLean.RetainedGauge.transportFromParent S .mean U j x` of upstream's holomorphic average of
order `j` from the parent `up (parent x)` of a point `x` of the level `j` to `x` is `1`.  Ours is
`DomainSeq.IsAxialGauge` for the rule `TransportRule.mean` (`Core/AxialGauge.lean`,
`Core/MeanTransport.lean`).  This file shows that ours gives upstream's, wherever the Core's
transports are defined and our averages are upstream's.

## Main definitions

* `CoreLean.WilsonLoop.DomainSeq.MeanChains`: along the chains of the blocks of the determining
  set, the averages of a field lie in the domain of the mean, and they are upstream's averages on
  the blocks of order one of the points of the chains (`def:axial-gauge`: "gauge fields ... for
  which the averages and the transports below are defined").

## Main statements

* `CoreLean.WilsonLoop.Scales.blockCentre_cast_eq_up`: the centre of the block of order one of a
  point of `T^{(n)}` is upstream's `up` of its parent;
  `CoreLean.WilsonLoop.DomainSeq.parent_cast`,
  `CoreLean.WilsonLoop.DomainSeq.parentCoordinate_cast`: upstream's parent and block coordinates
  of a point of `T^{(n)}` are our parent and `Scales.blockPt`.
* `CoreLean.WilsonLoop.DomainSeq.meanTrans_eq_blockTransport_parent`: the mean transport is
  upstream's `CoreLean.RetainedGauge.blockTransport .mean` from the parent, in upstream's
  coordinates.
* `CoreLean.WilsonLoop.TransportRule.mean_chainStep_eq_transportFromParent`: along the chains, the
  steps `M^j(F)_m(x_{j+1}, x_j)` of the mean rule are upstream's `transportFromParent .mean`.
* `CoreLean.WilsonLoop.DomainSeq.axialOnBlock_of_isAxialGauge_mean`: a field in our axial gauge of
  the mean rule, with `MeanChains`, is in upstream's axial gauge `AxialOnBlock` on every block of
  the determining set.

## Implementation notes

* **The coordinates.**  Our lattice `T^{(n)}` is upstream's level `n` along
  `DomainSeq.cellNum_eq_nn`.  The centre of the block of order one of `z` has the coordinates
  `L ⌊(z + h)/L⌋`, `h = (L - 1)/2`, in both models; the coordinates of a point in its block are
  its offsets `Scales.axialOffset` from the centre (ours, `valMinAbs`) and
  `CoreLean.RetainedGauge.parentCoordinate` (upstream's, a choice of offsets in `[-h, h]`), equal
  by upstream's `parentCoordinate_child`.
* **`MeanChains`.**  The Core's transports are partial, and `def:axial-gauge` is stated for fields
  at which "the averages and the transports below are defined"; our rule is total
  (`TransportRule.mean` is the axial transport off the domain of the mean), so the clause becomes
  the hypothesis that the averages lie in the domain of the mean along the chains.  The second
  clause identifies our averages (`fieldAverage`, the Core's `M^j` with its domain of definition)
  with upstream's `averaged` (the holomorphic continuation, read without a domain) on the blocks
  which the transports read; they agree where the Core's averages are defined
  (`toConfig_fieldAverage_cast_eq_Mpow_LogM`).  Both clauses are local to the blocks of the
  chains and hold at the fields which the Core feeds to the axial gauge (small plaquettes on
  `Ω_j`, the proof of `lem:axial-smallness`).

## References

* Core, `def:axial-gauge`, `def:transports`, `def:group-mean`(ii), `def:block-paths`(i),
  `lem:axial-smallness`, the start of the subsection of `def:step-setting`.
-/

noncomputable section

namespace CoreLean

variable {N : ℕ}

local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

open LatticePaths BlockPaths RelativeAverage MultiscaleAverages SequenceIndex SequenceAverages
  RetainedGauge RetainedInteriorParentChain RetainedGaugedBound

/-- The transport of sites commutes with the shift by integer offsets. -/
theorem Site.cast_ofs {n n' : ℕ} [NeZero n] [NeZero n'] (h : n = n') (y : Site n)
    (m : Fin 4 → ℤ) : (ofs y m).cast h = ofs (y.cast h) m := by
  subst h
  rfl

/-- **The mean transports do not see the transport of the lattice**: upstream's
`CoreLean.RelativeAverage.trans` of a configuration and a centre transported along an equality of
sizes is that of the configuration and the centre. -/
theorem RelativeAverage.trans_cast {n n' : ℕ} [NeZero n] [NeZero n'] (e : n = n')
    (V : Config N n) (y : Site n) (h : ℕ) (x : Pts h) :
    trans (V.cast e) (y.cast e) h x = trans V y h x := by
  subst e
  rfl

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
  funext μ
  have hc := S.blockCentre_apply hn z μ
  simp only [Site.cast_eq_natCast_val, hc, up, blockCtr, ZMod.val_natCast]
  erw [Site.val_cast_apply]
  generalize hv : (CubeGrid.parent (S.cells n (by omega)) (S.cells (n + 1) hn) z μ).val = v
  rw [← S.L_eq_two_mul_blockRadius_add_one, cellNum_eq_nn (by omega), ZMod.natCast_mod]
  subst hv
  rfl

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

/-! ### The determining blocks -/

/-- **The points of a determining block have the scale of the block**: a point `z` of `T^{(j)}`
which lies, as a point of upstream's level `j`, in the determining block `Δ(y) = B^{j(y)}(y)` of a
point `y` of `𝐁`, is a point of the cell of `y`; so the centre of its cell has the scale
`j(y)`. -/
theorem sc_centre_of_levelPoint_mem_Δy (p : BPt D.toSeqDom) {j : ℕ} (hj : j ≤ S.k)
    (z : Site (S.cellNum j))
    (hz : levelPoint D.toSeqDom j (z.cast (D.cellNum_eq_nn hj)) ∈ D.toSeqDom.Δy p.val) :
    D.toDomSeq.sc ((S.cells j hj).centre z) = p.val.1 := by
  rw [D.levelPoint_cast hj] at hz
  have hmem : (S.cells j hj).centre z ∈ (S.cells p.val.1 p.2.1).sites (D.bptSite p) := by
    refine (S.emb_mem_cell_centre_iff (he := by have : p.val.1 ≤ S.k := p.2.1; omega)).1 ?_
    have h : S.emb ((S.cells j hj).centre z) ∈
        Lattices.cell (Lattices.sp S.L S.k p.val.1) p.val.2 :=
      ((Lattices.SeqDom.mem_Δy _).1 hz).1
    rwa [show S.emb ((S.grid p.val.1 _).centre (D.bptSite p)) = p.val.2 from
      D.emb_centre_bptSite p]
  refine (D.cubeOf_mem_layer_iff (hj := p.2.1).1 ?_).symm
  rw [CubeGrid.mem_sites.1 hmem]
  exact D.mem_layer.2 (D.centre_bptSite_mem p)

end DomainSeq

/-! ### The chains of the mean transports -/

namespace DomainSeq

variable {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} {S : Scales} {e : ℕ}
  {he : e ≤ S.mT} {R : ℕ} (D : DomainSeq S e he R) [NeZero R] (hr : G.IsLogRadius r)

/-- **The averages and the mean transports along the chains are defined** (Core,
`def:axial-gauge`: "Let `U_0` and `U` be gauge fields on `T^{(0)}` for which the averages and the
transports below are defined"; `def:group-mean`(ii)): along the chain `x₀, x₁, …, x_j` of
every point `x₀` of every block `B^j(y)` of the determining set, at every step `n < j`,

* `meanDomain`: the average `M^n(F)` lies in the domain of the mean of the radius
  `GaugeGroup.meanRadius G` at `x_n`, so that its mean transport from `x_{n+1}` to `x_n` is
  defined and is the value of `TransportRule.mean`;
* `eqOnBlock_averaged`: on the block of order one of `x_n`, the average `M^n(F)` (`fieldAverage`)
  is upstream's holomorphic average `CoreLean.RetainedGauge.averaged` of order `n`, read on our
  lattice.

The index `j` of the block of `x₀` is its scale `j(x₀) = D.toDomSeq.sc x₀`, as in
`DomainSeq.HasChainSteps`.  Both clauses read the field only on the blocks of the chains; see the
module docstring. -/
structure MeanChains (F : GField G S.size) : Prop where
  /-- The averages lie in the domain of the mean along the chains. -/
  meanDomain (x : Site S.size) (n : ℕ) (hn : n < D.toDomSeq.sc x) :
    S.MeanDomain (show n + 1 ≤ S.k from (D.toDomSeq.sc_le x).trans' hn) G.meanRadius
      (fieldAverage S hr n ((D.toDomSeq.sc_le x).trans' hn.le) F).toConfig
      ((S.cells n ((D.toDomSeq.sc_le x).trans' hn.le)).cubeOf x)
  /-- The averages are upstream's on the blocks of order one of the points of the chains. -/
  eqOnBlock_averaged (x : Site S.size) (n : ℕ) (hn : n < D.toDomSeq.sc x) :
    S.EqOnBlock (show n + 1 ≤ S.k from (D.toDomSeq.sc_le x).trans' hn)
      ((S.cells n ((D.toDomSeq.sc_le x).trans' hn.le)).cubeOf x)
      (fieldAverage S hr n ((D.toDomSeq.sc_le x).trans' hn.le) F).toConfig
      ((averaged D.toSeqDom (F.toConfig.cast D.size_eq_N0) n).cast
        (D.cellNum_eq_nn ((D.toDomSeq.sc_le x).trans' hn.le)).symm)

end DomainSeq

namespace TransportRule

variable {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} {S : Scales} {e : ℕ}
  {he : e ≤ S.mT} {R : ℕ} (D : DomainSeq S e he R) [NeZero R]

/-- **The mean rule is upstream's `transportFromParent .mean`** (Core, `def:transports`,
`def:group-mean`(ii)): the transport of a field `A` on `T^{(j)}`, `j < k`, from the centre of the
block of order one of `z` to `z`, for the rule `TransportRule.mean`, is upstream's
`CoreLean.RetainedGauge.transportFromParent D.toSeqDom .mean U j z` of a configuration `U` of the
fine lattice, if `A` lies in the domain of the mean at `z` and agrees on the block of order one of
`z` with upstream's average `averaged D.toSeqDom U j`. -/
theorem mean_transport_eq_transportFromParent {j : ℕ} (hj : j + 1 ≤ S.k)
    (A : GField G (S.cellNum j)) (U : Config N (SequenceAverages.N0 D.toSeqDom))
    {z : Site (S.cellNum j)} (hA : S.MeanDomain hj G.meanRadius A.toConfig z)
    (hAU : S.EqOnBlock hj z A.toConfig
      ((averaged D.toSeqDom U j).cast (D.cellNum_eq_nn (by omega)).symm)) :
    ((mean G S).transport j hj A z : GLN) =
      transportFromParent D.toSeqDom .mean U j (z.cast (D.cellNum_eq_nn (by omega))) := by
  rw [mean_transport_of_meanDomain hj hA, S.meanTrans_congr hj hAU,
    D.meanTrans_eq_blockTransport_parent hj, Config.cast_cast, Config.cast_rfl]
  rfl

/-- **The steps of the chains of the mean rule are upstream's `transportFromParent .mean`** (Core,
`def:axial-gauge`): along the chain of a fine site `x` with `MeanChains`, the transport
`M^n(F)_m(x_{n+1}, x_n)`, `n < j(x)`, of the average of order `n` of `F` is upstream's
`transportFromParent D.toSeqDom .mean` of `F` at the point `x_n` of the level `n`. -/
theorem mean_chainStep_eq_transportFromParent {hr : G.IsLogRadius r} {F : GField G S.size}
    (hF : D.MeanChains hr F) {x : Site S.size} {n : ℕ} (hn : n < D.toDomSeq.sc x) :
    ((mean G S).chainStep hr F n x : GLN) =
      transportFromParent D.toSeqDom .mean (F.toConfig.cast D.size_eq_N0) n
        (Site.cast (D.cellNum_eq_nn ((D.toDomSeq.sc_le x).trans' hn.le))
          ((S.cells n ((D.toDomSeq.sc_le x).trans' hn.le)).cubeOf x)) := by
  rw [chainStep_of_lt _ _ ((D.toDomSeq.sc_le x).trans' hn)]
  exact mean_transport_eq_transportFromParent D _ _ _ (hF.meanDomain x n hn)
    (hF.eqOnBlock_averaged x n hn)

end TransportRule

namespace DomainSeq

variable {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} {S : Scales} {e : ℕ}
  {he : e ≤ S.mT} {R : ℕ} {D : DomainSeq S e he R} [NeZero R] {hr : G.IsLogRadius r}

/-- **Our axial gauge of the mean rule is upstream's** (Core, `def:axial-gauge` for the rule `m`,
the rule of the step): a fine field `F` in the axial gauge of `TransportRule.mean`
(`DomainSeq.IsAxialGauge`), along whose chains the averages and the mean transports are defined
(`DomainSeq.MeanChains`), satisfies upstream's axial equations
`CoreLean.RetainedGaugedBound.AxialOnBlock` on every block of the determining set. -/
theorem axialOnBlock_of_isAxialGauge_mean {F : GField G S.size}
    (hax : D.IsAxialGauge (TransportRule.mean G S) hr F) (hF : D.MeanChains hr F)
    (p : BPt D.toSeqDom) : AxialOnBlock D.toSeqDom p (F.toConfig.cast D.size_eq_N0) := by
  intro j hj x hx
  have hjk : j ≤ S.k := hj.le.trans p.2.1
  obtain ⟨z, rfl⟩ := Site.cast_surjective (D.cellNum_eq_nn hjk) x
  have hjx : j < D.toDomSeq.sc ((S.cells j hjk).centre z) :=
    hj.trans_eq (D.sc_centre_of_levelPoint_mem_Δy p hjk z hx).symm
  have h := TransportRule.mean_chainStep_eq_transportFromParent D hF hjx
  rw [hax _ j hjx] at h
  erw [CubeGrid.cubeOf_centre] at h
  exact h.symm

end DomainSeq

end WilsonLoop

end CoreLean
