module

public import CoreLean.WilsonLoop.Core.MeanTransport
public import CoreLean.WilsonLoop.Core.MinimiserDilation

@[expose] public section

/-!
# The transport rules in two readings of the lattices

The transport rules of the Core (`def:transports`) are built from the lattices only: the axial
transport is the transport along the stair from the centre of a block of order one, and the mean
transport is the mean `m` of the transports along the paths of `𝐆(y, x)` (`def:group-mean`(ii))
on the domain of the mean.  On two readings `S`, `S'` of the same lattices (`Scales.IsDilation`)
the blocks of order one, their centres and the offsets of their points are the same, so that each
rule of `S'` is the rule of `S` read in the units of `S'` (`TransportRule.IsDilation`).  This is
what `axialMinimiser_cast` needs of the rule of the step (`TransportRule.mean`).

## Main statements

* `CoreLean.WilsonLoop.GField.hol_stair_cast`, `CoreLean.RelativeAverage.trans_congr_offP`,
  `CoreLean.RelativeAverage.meanDomainAt_cast_iff`: the transports along stairs, upstream's mean
  transports and the domains of the mean along an equality of sizes.
* `CoreLean.WilsonLoop.Scales.IsDilation.blockCentre_cast`, `axialOffset_cast`, `offP_blockPt_cast`:
  the centres of the blocks of order one and the offsets of the points in them are the same in the
  two readings.
* `CoreLean.WilsonLoop.Scales.IsDilation.meanTrans_cast`, `meanDomain_cast_iff`,
  `hol_axialBlockPath_cast`: so are the mean transport, its domain and the axial transport.
* `CoreLean.WilsonLoop.TransportRule.isDilation_ax`,
  `CoreLean.WilsonLoop.TransportRule.isDilation_mean`: the axial and the mean rules of two
  readings are related.

## References

* Core, `def:transports`, `def:group-mean`(ii), `def:block-paths`(i), `sec:axial-gauge`.
* [WL], the proof of `lem:infinite-volume` (the change of units).
-/

noncomputable section

namespace CoreLean

variable {N n n' : ℕ}

/-! ### Stairs and mean transports along an equality of sizes -/

section Cast

variable (e : n = n')

/-- **The domain of the mean does not see the transport of the lattice**: upstream's
`RelativeAverage.MeanDomainAt` of a configuration and a centre transported along an equality of
sizes is that of the configuration and the centre. -/
theorem RelativeAverage.meanDomainAt_cast_iff (V : Config N n) (y : Site n) (r : ℕ)
    (x : BlockPaths.Pts r) (ρ : ℝ) :
    RelativeAverage.MeanDomainAt (V.cast e) (y.cast e) r x ρ ↔
      RelativeAverage.MeanDomainAt V y r x ρ := by
  subst e
  rfl

end Cast

/-- The mean transport to a point of a block depends on the point through its offsets only: two
points of blocks of equal half-sides with the same offsets give the same transport. -/
theorem RelativeAverage.trans_congr_offP [NeZero n] (V : Config N n) (y : Site n) {r r' : ℕ}
    (hr : r = r') {x : BlockPaths.Pts r} {x' : BlockPaths.Pts r'}
    (hx : BlockPaths.offP r x = BlockPaths.offP r' x') :
    RelativeAverage.trans V y r x = RelativeAverage.trans V y r' x' := by
  subst hr
  rw [BlockPaths.offP_inj r hx]

/-- The domain of the mean at a point of a block depends on the point through its offsets only. -/
theorem RelativeAverage.meanDomainAt_congr_offP [NeZero n] (V : Config N n) (y : Site n)
    {r r' : ℕ} (hr : r = r') {x : BlockPaths.Pts r} {x' : BlockPaths.Pts r'}
    (hx : BlockPaths.offP r x = BlockPaths.offP r' x') (ρ : ℝ) :
    RelativeAverage.MeanDomainAt V y r x ρ ↔ RelativeAverage.MeanDomainAt V y r' x' ρ := by
  subst hr
  rw [BlockPaths.offP_inj r hx]

namespace WilsonLoop

/-- **The transport of a transported field along the transported stair is the transport.** -/
theorem GField.hol_stair_cast [NeZero n] [NeZero n'] (e : n = n') {G : GaugeGroup N}
    (V : GField G n) (y : Site n) (m : Fin 4 → ℤ) (l : List (Fin 4)) (o : Fin 4 → ℤ) :
    (V.cast e).hol (LatticePaths.stair (y.cast e) m l o) = V.hol (LatticePaths.stair y m l o) := by
  subst e
  rfl

/-- The centres of the arcs of `s` points containing the coordinates of a site, along equalities
of the sizes and of `s`. -/
private theorem blockCtr_blockIdx_cast {m m' p p' s s' : ℕ} [NeZero p] [NeZero p']
    (e : m = m') (ep : p = p') (es : s' = s) (x : Site m) :
    (fun μ ↦ (blockCtr s' (blockIdx s' p' ((x.cast e) μ)) : ZMod m')) =
      Site.cast e fun μ ↦ (blockCtr s (blockIdx s p (x μ)) : ZMod m) := by
  subst e ep es
  rfl

/-- The offsets of two transported sites are those of the sites. -/
private theorem valMinAbs_cast_sub_cast {m m' : ℕ} (e : m = m') (x y : Site m) (μ : Fin 4) :
    ((x.cast e) μ - (y.cast e) μ).valMinAbs = (x μ - y μ).valMinAbs := by
  subst e
  rfl

namespace Scales

/-- The centre of the block of order one in coordinates, as a function. -/
theorem blockCentre_eq_fun {S : Scales} {n : ℕ} (hn : n + 1 ≤ S.k) (z : Site (S.cellNum n)) :
    S.blockCentre n hn z = fun μ ↦ blockCtr S.L (blockIdx S.L (S.cellNum (n + 1)) (z μ)) := by
  funext μ
  rw [blockCentre_apply, parent_cells_apply]
  rfl

namespace IsDilation

variable {S S' : Scales} (h : S.IsDilation S') {n : ℕ} (hn : n + 1 ≤ S.k) (hn' : n + 1 ≤ S'.k)
include h

/-- **The centres of the blocks of order one are the same in the two readings.** -/
theorem blockCentre_cast (z : Site (S.cellNum n)) :
    S'.blockCentre n hn' (z.cast (h.cellNum_eq n)) =
      (S.blockCentre n hn z).cast (h.cellNum_eq n) := by
  rw [blockCentre_eq_fun, blockCentre_eq_fun]
  exact blockCtr_blockIdx_cast (h.cellNum_eq n) (h.cellNum_eq (n + 1)) h.L_eq z

/-- **The offsets of a point from the centre of its block are the same in the two readings.** -/
theorem axialOffset_cast (z : Site (S.cellNum n)) :
    S'.axialOffset hn' (z.cast (h.cellNum_eq n)) = S.axialOffset hn z := by
  funext μ
  rw [axialOffset, axialOffset, h.blockCentre_cast hn hn', valMinAbs_cast_sub_cast]

/-- The point of upstream's block of a transported point has the offsets of the point. -/
theorem offP_blockPt_cast (z : Site (S.cellNum n)) :
    BlockPaths.offP _ (S'.blockPt hn' (z.cast (h.cellNum_eq n))) =
      BlockPaths.offP _ (S.blockPt hn z) := by
  rw [offP_blockPt, offP_blockPt, h.axialOffset_cast hn hn']

/-- **The mean transports are the same in the two readings** (Core, `def:group-mean`(ii)). -/
theorem meanTrans_cast (U : Config N (S.cellNum n)) (z : Site (S.cellNum n)) :
    S'.meanTrans hn' (U.cast (h.cellNum_eq n)) (z.cast (h.cellNum_eq n)) = S.meanTrans hn U z := by
  rw [meanTrans, meanTrans, h.blockCentre_cast hn hn',
    RelativeAverage.trans_congr_offP _ _ (by rw [h.L_eq]) (h.offP_blockPt_cast hn hn' z),
    RelativeAverage.trans_cast]

/-- **The domains of the mean are the same in the two readings.** -/
theorem meanDomain_cast_iff (ρ : ℝ) (U : Config N (S.cellNum n)) (z : Site (S.cellNum n)) :
    S'.MeanDomain hn' ρ (U.cast (h.cellNum_eq n)) (z.cast (h.cellNum_eq n)) ↔
      S.MeanDomain hn ρ U z := by
  rw [MeanDomain, MeanDomain, h.blockCentre_cast hn hn',
    RelativeAverage.meanDomainAt_congr_offP _ _ (by rw [h.L_eq]) (h.offP_blockPt_cast hn hn' z),
    RelativeAverage.meanDomainAt_cast_iff]

/-- **The axial paths are the same in the two readings**: the transport of a transported field
along the axial path of a transported point is the transport along the axial path. -/
theorem hol_axialBlockPath_cast {G : GaugeGroup N} (V : GField G (S.cellNum n))
    (z : Site (S.cellNum n)) :
    (V.cast (h.cellNum_eq n)).hol (S'.axialBlockPath hn' (z.cast (h.cellNum_eq n))) =
      V.hol (S.axialBlockPath hn z) := by
  rw [axialBlockPath, axialBlockPath, h.blockCentre_cast hn hn', h.axialOffset_cast hn hn',
    GField.hol_stair_cast]

end IsDilation

end Scales

namespace TransportRule

variable {G : GaugeGroup N} {S S' : Scales}

/-- **The axial rules of two readings of the lattices are related** (Core, `def:transports`, the
rule `ax`): the axial paths of the two readings are the same (`hol_axialBlockPath_cast`). -/
theorem isDilation_ax (h : S.IsDilation S') : (ax G S).IsDilation h (ax G S') :=
  ⟨fun _ hn hn' V z ↦ h.hol_axialBlockPath_cast hn hn' V z⟩

/-- **The mean rules of two readings of the lattices are related** (Core, `def:transports`, the
rule `m`): the domains of the mean, the mean transports on them and the axial transports off them
are the same in the two readings (`meanDomain_cast_iff`, `meanTrans_cast`, `isDilation_ax`). -/
theorem isDilation_mean (h : S.IsDilation S') {r : ℝ} (hr : G.IsLogRadius r) (hG : G.LieInput) :
    (mean S hr hG).IsDilation h (mean S' hr hG) := by
  refine ⟨fun n hn hn' V z ↦ ?_⟩
  have hD := h.meanDomain_cast_iff hn hn' (GaugeGroup.meanRadiusOf r) V.toConfig z
  rw [← GField.toConfig_cast] at hD
  by_cases hV : S.MeanDomain hn (GaugeGroup.meanRadiusOf r) V.toConfig z
  · refine Subtype.ext ?_
    rw [mean_transport_of_meanDomain hr hG hn hV, mean_transport_of_meanDomain hr hG hn' (hD.2 hV),
      GField.toConfig_cast, h.meanTrans_cast hn hn']
  · rw [mean_transport_of_not_meanDomain hr hG hn hV,
      mean_transport_of_not_meanDomain hr hG hn' (mt hD.1 hV)]
    exact (isDilation_ax h).transport_cast n hn hn' V z

end TransportRule

end WilsonLoop

end CoreLean
