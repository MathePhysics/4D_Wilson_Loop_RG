module

public import CoreLean.WilsonLoop.Core.AxialConstantGauge
public import CoreLean.WilsonLoop.Core.BoundaryMove

/-!
# The gauge of the argument of a configuration

The third configuration of the chain at a pair (Core, `Continuum Limit Drafts/BALABAN_CORE.tex`) is
in the axial gauge of the localised sequence. Its argument `𝐔` need not be axial. In
`lem:argument-gauge` the inverse of `u_𝐔` puts the third configuration in the gauge of its argument.
This file defines `u_W` for every configuration `W` and proves the block identities. It gives
conditions for `u_W` to take values in `G` and for `u_W` and its inverse to be holomorphic.
Applying these results to `r̂` also requires the corresponding properties of `k₁`.
See `Core/ArgumentRotation.lean` for the conditional estimate on `r̂`.

`u_W` is `1` at the points of the determining set and satisfies
`u_W(x_i) = u_W(x_{i+1}) M^i(W)_m(x_{i+1}, x_i)` along the chains of the blocks
(`eq:argument-gauge`).  Everything here follows from this recursion and its uniqueness on a block:
two solutions differ by a constant on the left.

## Main definitions

* `CoreLean.WilsonLoop.DomainSeq.blockSites`, `.blockPoint`: the block of a point of the determining
  set, and the point in whose block a site lies.
* `CoreLean.WilsonLoop.DomainSeq.FollowsChains`: a transformation satisfies the recursion on a
  block, for the transports of a configuration.
* `CoreLean.WilsonLoop.DomainSeq.relativeGauge`: the transformation of `W` to the axial gauge of
  `V`, on the fine lattice of the scales.
* `CoreLean.WilsonLoop.DomainSeq.argumentGauge`: `u_W`.
* `CoreLean.WilsonLoop.DomainSeq.argumentConfig`, `.argumentRotation`: `ĉ = c^{u_U⁻¹}` and
  `r̂ = u_U⁻¹ k`.

## Main statements

* `CoreLean.WilsonLoop.DomainSeq.axialOnBlock_gauge_iff`: a transformation takes a configuration to
  the axial gauge on a block iff it satisfies the recursion there, under the transport chart and
  adjoint bounds.
* `CoreLean.WilsonLoop.DomainSeq.FollowsChains.eq_mul_argumentGauge`: a solution has the form
  `q(x) = q(y) u_W(x)` on the block of `y`. For the localised sequence this gives
  `k₁(x) = k₁(y') u'_{W₁}(x)` when `k₁` follows the transports of `W₁`.
* `CoreLean.WilsonLoop.DomainSeq.argumentGauge_eq_mul_of_Ω_subset`: `u_W(x) = u_W(y') u'_W(x)` for a
  sequence with smaller domains, as the localised one.
* `CoreLean.WilsonLoop.DomainSeq.argumentGauge_eq_relativeGauge`: `u_W` through `u_V` and the
  transformation of `W` relative to `V`.
* `CoreLean.WilsonLoop.DomainSeq.argumentGauge_mem`, `.analyticAt_argumentGauge`: the values in `G`
  and the holomorphy, for `lem:argument-gauge`(i).
* `CoreLean.WilsonLoop.DomainSeq.argumentGauge_eq_one`, `.argumentConfig_eq_of_axialOnBlock`:
  the identities of `lem:argument-gauge`(iii) for an argument axial on the relevant blocks.
* `CoreLean.WilsonLoop.DomainSeq.argumentGauge_gauge`, `.argumentConfig_gauge`:
  the covariance identities of `lem:argument-gauge`(iv) under chart and adjoint bounds.

## Implementation notes

* **Definition for every configuration.**  The mean transports are total functions (they are formed
  with a total logarithm), so that `u_W` is defined and satisfies the recursion for every `W`.  That
  the transports of a transform are the transformed transports needs that they are in their charts,
  and that the adjoint action of the transformation is at most doubling; so these are hypotheses
  where a transform occurs.
* **The formula.**  `u_W(x) = g(y)⁻¹ g(x)` with `g` the transformation of `W` relative to the
  configuration `1`, which is in the axial gauge.

## References

* Core `lem:argument-gauge`, `eq:argument-gauge`, `eq:argument-configuration`,
  `eq:argument-block`, `eq:axial-transformation`, `lem:axial-representative`, `def:axial-gauge`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop.DomainSeq

open Finset Blocks SmallFieldBlocks Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge
  RetainedVariational RetainedAdmissiblePair PairConcrete LatticePaths AverageHolo RelativeAverage
  RetainedGaugedBound MultiscaleAverages RetainedInteriorParentChain

variable {N : ℕ}

local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

section Blocks

variable {S : Scales} {e e' : ℕ} {he : e ≤ S.mT} {he' : e' ≤ S.mT} {R R' : ℕ} [NeZero R]
  [NeZero R'] {D : DomainSeq S e he R} {D' : DomainSeq S e' he' R'}

variable (D) in
/-- **The block `Δ(y)` of a point of the determining set** (Core, `def:lattices`(iii)), on the fine
lattice of the scales. -/
def blockSites (p : BPt D.toSeqDom) : Finset (Site S.size) :=
  (S.cells p.val.1 p.2.1).sites (D.bptSite p)

variable (D) in
/-- The determining point of the block containing a given site (Core, `def:lattices`(iii)). -/
def blockPoint (x : Site S.size) : BPt D.toSeqDom :=
  determiningBlockOfFine D.toSeqDom (x.cast D.size_eq_N0)

theorem mem_blockSites_iff {p : BPt D.toSeqDom} {x : Site S.size} :
    x ∈ D.blockSites p ↔ D.toSeqDom.ef (x.cast D.size_eq_N0) ∈ D.toSeqDom.Δy p.val :=
  (D.ef_mem_Δy_iff p).symm

theorem mem_blockSites_blockPoint (x : Site S.size) : x ∈ D.blockSites (D.blockPoint x) :=
  mem_blockSites_iff.2 (mem_determiningBlockOfFine D.toSeqDom (x.cast D.size_eq_N0))

theorem sc_eq_of_mem_blockSites {p : BPt D.toSeqDom} {x : Site S.size} (hx : x ∈ D.blockSites p) :
    D.toDomSeq.sc x = p.val.1 :=
  (D.sc_eq_and_mem_sites_of_ef_mem_Δy p (mem_blockSites_iff.1 hx)).1

/-- On the block of a point `y` the point of the determining set is `y`. -/
theorem bc_eq_of_mem_blockSites {p : BPt D.toSeqDom} {x : Site S.size} (hx : x ∈ D.blockSites p) :
    bc D.toDomSeq x = (S.cells p.val.1 p.2.1).centre (D.bptSite p) := by
  rw [bc, D.toDomSeq_L, sc_eq_of_mem_blockSites hx, ← S.centre_cubeOf_cells _ p.2.1,
    CubeGrid.mem_sites.1 hx]

theorem bc_mem_blockSites {p : BPt D.toSeqDom} {x : Site S.size} (hx : x ∈ D.blockSites p) :
    bc D.toDomSeq x ∈ D.blockSites p := by
  rw [bc_eq_of_mem_blockSites hx]
  exact CubeGrid.mem_sites.2 (CubeGrid.cubeOf_centre _)

/-- **A block of a sequence whose domains are smaller lies in a block of the given one** (Core, the
proof of `prop:chain-real`), of at least its scale. -/
theorem blockSites_subset (hΩ : ∀ j, D'.Ω j ⊆ D.Ω j) {p' : BPt D'.toSeqDom} {x : Site S.size}
    (hx : x ∈ D'.blockSites p') :
    p'.val.1 ≤ (D.blockPoint x).val.1 ∧ D'.blockSites p' ⊆ D.blockSites (D.blockPoint x) := by
  have hle : p'.val.1 ≤ (D.blockPoint x).val.1 := by
    rw [← sc_eq_of_mem_blockSites hx, ← sc_eq_of_mem_blockSites (mem_blockSites_blockPoint x)]
    refine (D.toDomSeq.mem_iff x _).1 (D.mem_toDomSeq_Ω.2 (hΩ _ ?_))
    exact D'.mem_toDomSeq_Ω.1 (D'.toDomSeq.mem_sc x)
  refine ⟨hle, fun z hz ↦ ?_⟩
  have hd := S.cells_side_dvd_cells p'.2.1 (D.blockPoint x).2.1 hle
  refine CubeGrid.mem_sites.2 (.trans ?_
    (CubeGrid.mem_sites.1 (mem_blockSites_blockPoint (D := D) x)))
  rw [← CubeGrid.parent_cubeOf hd, ← CubeGrid.parent_cubeOf hd, CubeGrid.mem_sites.1 hz,
    CubeGrid.mem_sites.1 hx]

/-- The points of the levels in a block of a sequence are points of every block of another sequence
which contains it. -/
theorem levelPoint_mem_Δy_of_subset {p : BPt D.toSeqDom} {p' : BPt D'.toSeqDom}
    (hsub : D'.blockSites p' ⊆ D.blockSites p) {j : ℕ} (hj : j ≤ S.k)
    {x : Site (nn (hS D'.toSeqDom) D'.toSeqDom.mT D'.toSeqDom.k j)}
    (hx : levelPoint D'.toSeqDom j x ∈ D'.toSeqDom.Δy p'.val) :
    levelPoint D.toSeqDom j x ∈ D.toSeqDom.Δy p.val := by
  have h₁ : (SFCov.ups (hS D.toSeqDom) D.toSeqDom.mT D.toSeqDom.k j x).cast D.size_eq_N0.symm ∈
      D'.blockSites p' := by
    refine mem_blockSites_iff.2 ?_
    change D'.toSeqDom.ef (((SFCov.ups (hS D'.toSeqDom) D'.toSeqDom.mT D'.toSeqDom.k j x).cast
      D'.size_eq_N0.symm).cast D'.size_eq_N0) ∈ _
    rw [Site.cast_cast, Site.cast_rfl]
    change levelPoint D'.toSeqDom 0 _ ∈ _
    rwa [levelPoint_ups D'.toSeqDom hj]
  have h₂ := mem_blockSites_iff.1 (hsub h₁)
  rw [Site.cast_cast, Site.cast_rfl] at h₂
  exact levelPoint_ups D.toSeqDom hj x ▸ h₂

/-- **Transport charts restrict to subblocks** (Core, the proof of `lem:argument-gauge`). -/
theorem blockTransportChart_of_subset {p : BPt D.toSeqDom} {p' : BPt D'.toSeqDom}
    (hsub : D'.blockSites p' ⊆ D.blockSites p) {W : Config N S.size} {j : ℕ} (hj : j < p'.val.1)
    (h : BlockTransportChart D.toSeqDom .mean p j (averaged D.toSeqDom (W.cast D.size_eq_N0) j)) :
    BlockTransportChart D'.toSeqDom .mean p' j
      (averaged D'.toSeqDom (W.cast D'.size_eq_N0) j) :=
  fun y hy ↦ h y (levelPoint_mem_Δy_of_subset hsub (Nat.succ_le_of_lt hj |>.trans p'.property.1) hy)

end Blocks

/-! ### Transformations which follow the transports -/

section FollowsChains

variable {S : Scales} {e e' : ℕ} {he : e ≤ S.mT} {he' : e' ≤ S.mT} {R R' : ℕ} [NeZero R]
  [NeZero R'] {D : DomainSeq S e he R} {D' : DomainSeq S e' he' R'}

variable (D) in
/-- **The recursion along the chains of a block** (Core, `eq:argument-gauge`):
`q(x_i) = q(x_{i+1}) M^i(W)_m(x_{i+1}, x_i)` for the points `x_i` of the block of `p`, where `W`
stands for the configuration whose mean transports are followed. -/
def FollowsChains (p : BPt D.toSeqDom) (W : Config N S.size) (q : Site S.size → GLN) : Prop :=
  ∀ j < p.val.1, ∀ x : Site (nn (hS D.toSeqDom) D.toSeqDom.mT D.toSeqDom.k j),
    levelPoint D.toSeqDom j x ∈ D.toSeqDom.Δy p.val →
    q ((SFCov.ups (hS D.toSeqDom) D.toSeqDom.mT D.toSeqDom.k j x).cast D.size_eq_N0.symm) =
      q ((SFCov.ups (hS D.toSeqDom) D.toSeqDom.mT D.toSeqDom.k (j + 1)
        (parent D.toSeqDom j x)).cast D.size_eq_N0.symm) *
          transportFromParent D.toSeqDom .mean (W.cast D.size_eq_N0) j x

variable {p : BPt D.toSeqDom} {V W : Config N S.size}
  {q q' s : Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}

namespace FollowsChains

/-- **Two solutions of the recursion differ by a constant on the left** (Core, the uniqueness in
`lem:axial-representative`). -/
theorem mul_inv_eq (h : D.FollowsChains p W q) (h' : D.FollowsChains p W q') {x z : Site S.size}
    (hx : x ∈ D.blockSites p) (hz : z ∈ D.blockSites p) :
    q x * (q' x)⁻¹ = q z * (q' z)⁻¹ := by
  have key := fun x hx ↦ eq_centre_of_forall_parent (p := p) (x := x)
    (f := fun z ↦ q (z.cast D.size_eq_N0.symm) * (q' (z.cast D.size_eq_N0.symm))⁻¹)
    (fun j hj x hx ↦ by
      rw [h j hj x hx, h' j hj x hx]
      group) hx
  have := (key _ (mem_blockSites_iff.1 hx)).trans (key _ (mem_blockSites_iff.1 hz)).symm
  simpa only [Site.cast_cast, Site.cast_rfl] using this

/-- A solution of the recursion times a constant on the left. -/
theorem const_mul (h : D.FollowsChains p W q) (g : GLN) :
    D.FollowsChains p W fun x ↦ g * q x := fun j hj x hx ↦ by
  beta_reduce
  rw [h j hj x hx, mul_assoc]

/-- The recursion reads the transformation on the block only. -/
theorem congr (hq : ∀ x ∈ D.blockSites p, q' x = q x) (h : D.FollowsChains p W q) :
    D.FollowsChains p W q' := fun j hj x hx ↦ by
  rw [hq _ (mem_blockSites_iff.2 ?_), hq _ (mem_blockSites_iff.2 ?_), h j hj x hx]
  · rw [Site.cast_cast, Site.cast_rfl]
    change levelPoint D.toSeqDom 0 _ ∈ _
    rw [levelPoint_ups D.toSeqDom (hj.trans_le p.property.1)]
    exact parent_mem_determining_block D.toSeqDom p hj x hx
  · rw [Site.cast_cast, Site.cast_rfl]
    change levelPoint D.toSeqDom 0 _ ∈ _
    rwa [levelPoint_ups D.toSeqDom (hj.le.trans p.property.1)]

/-- The recursion reads the configuration on the bonds of the block only. -/
theorem congr_config (hW : EqOnBondsIn (D.blockSites p) V W) (h : D.FollowsChains p V q) :
    D.FollowsChains p W q := fun j hj x hx ↦ by
  rw [h j hj x hx]
  exact congrArg _ (transportFromParent_congr_on_determining_block D.toSeqDom .mean p (fun j hj ↦
    (by omega : 4 * hS D.toSeqDom + 2 ≤ 4 * hS D.toSeqDom + 4).trans
      (RetainedInteriorAveragesStep.level_size D.toSeqDom (hj.trans_le p.property.1)))
    (agreesOnDeterminingBlock_cast hW) hj x hx)

/-- The recursion on a block of a sequence with smaller domains is a part of the one on the block of
the given sequence in which it lies: the chains of the former are beginnings of those of the latter
(Core, the proof of `prop:chain-real`). -/
theorem of_subset (h : D.FollowsChains p W q) {p' : BPt D'.toSeqDom} (hp : p'.val.1 ≤ p.val.1)
    (hsub : D'.blockSites p' ⊆ D.blockSites p) : D'.FollowsChains p' W q := by
  exact fun j hj x hx ↦ h j (hj.trans_le hp) x
    (levelPoint_mem_Δy_of_subset hsub (hj.le.trans p'.property.1) hx)

end FollowsChains

/-- **The trivial transformation follows the transports of a configuration in the axial gauge**, and
only of these (Core, `eq:axial-gauge`). -/
theorem followsChains_one_iff :
    D.FollowsChains p W 1 ↔ AxialOnBlock D.toSeqDom p (W.cast D.size_eq_N0) :=
  forall₄_congr fun j _ x _ ↦ by simp [eq_comm]

/-- **A transformation takes a configuration to the axial gauge on a block if and only if it follows
its transports** (Core, `eq:axial-transformation`), where these are in their charts and the adjoint
action of the transformation is at most doubling. -/
theorem axialOnBlock_gauge_iff
    (hW : ∀ j < p.val.1, BlockTransportChart D.toSeqDom .mean p j
      (averaged D.toSeqDom (W.cast D.size_eq_N0) j))
    (hq : ∀ x ∈ D.blockSites p, ∀ X, ‖Ad (q x) X‖ ≤ 2 * ‖X‖) :
    AxialOnBlock D.toSeqDom p ((W.gauge q).cast D.size_eq_N0) ↔ D.FollowsChains p W q := by
  refine forall₄_congr fun j hj x hx ↦ ?_
  rw [Config.cast_gauge, transportFromParent_gauge (fun z hz X ↦ hq _ (mem_blockSites_iff.2
    (by rwa [Site.cast_cast, Site.cast_rfl])) X) hj hx (hW j hj), mul_inv_eq_one, eq_comm]

/-- **The recursion for a transform** (Core, `lem:argument-gauge`(iv)): if `q` follows the
transports of `W`, `q s⁻¹` follows those of `W^s`. -/
theorem FollowsChains.gauge (h : D.FollowsChains p W q)
    (hW : ∀ j < p.val.1, BlockTransportChart D.toSeqDom .mean p j
      (averaged D.toSeqDom (W.cast D.size_eq_N0) j))
    (hs : ∀ x ∈ D.blockSites p, ∀ X, ‖Ad (s x) X‖ ≤ 2 * ‖X‖) :
    D.FollowsChains p (W.gauge s) fun x ↦ q x * (s x)⁻¹ := by
  intro j hj x hx
  rw [Config.cast_gauge, transportFromParent_gauge (fun z hz X ↦ hs _ (mem_blockSites_iff.2
    (by rwa [Site.cast_cast, Site.cast_rfl])) X) hj hx (hW j hj)]
  beta_reduce
  rw [h j hj x hx]
  group

variable (D) in
/-- **The transformation of `W` to the axial gauge of `V`** (Core, `eq:axial-transformation`,
`def:gauged-move`), with the normalisation of the gauged move at the determining set, on the fine
lattice of the scales.  For a move `W` of `V` it is `DomainSeq.moveGauge`. -/
def relativeGauge (V W : Config N S.size) (x : Site S.size) : GLN :=
  principalAdmissibleTransformation D.toSeqDom .mean (V.cast D.size_eq_N0) (W.cast D.size_eq_N0)
    (x.cast D.size_eq_N0)

/-- The transformation of a gauged move is the transformation to the axial gauge of its base. -/
theorem moveGauge_eq_relativeGauge (A : Form1 N S.size) (W : Config N S.size) :
    D.moveGauge A W = D.relativeGauge W (moveC W (((S.spacing 0 : ℝ) : ℂ) • A)) :=
  funext fun x ↦ by rw [relativeGauge, ← moveC_cast_aC_smul, moveGauge]

/-- **The transformation relative to `V` takes a solution of the recursion for `V` to one for
`W`**, for any two configurations. -/
theorem FollowsChains.mul_relativeGauge (h : D.FollowsChains p V q) :
    D.FollowsChains p W fun x ↦ q x * D.relativeGauge V W x := by
  intro j hj x hx
  have h' := admissibleTransformationWith_chainRecursion D.toSeqDom .mean
    (fun W : GLN ↦ Logarithm.principalLog (W : Mat)) (V.cast D.size_eq_N0) (W.cast D.size_eq_N0) p
    hj _ (parent_mem_determining_block D.toSeqDom p hj x hx) (parentCoordinate D.toSeqDom j x)
  simp only [← parentCoordinate_eq_ofs D.toSeqDom (hj.trans_le p.property.1) x] at h'
  have h₂ : D.relativeGauge V W ((SFCov.ups (hS D.toSeqDom) D.toSeqDom.mT D.toSeqDom.k j x).cast
      D.size_eq_N0.symm) = (transportFromParent D.toSeqDom .mean (V.cast D.size_eq_N0) j x)⁻¹ *
        D.relativeGauge V W ((SFCov.ups (hS D.toSeqDom) D.toSeqDom.mT D.toSeqDom.k (j + 1)
          (parent D.toSeqDom j x)).cast D.size_eq_N0.symm) *
            transportFromParent D.toSeqDom .mean (W.cast D.size_eq_N0) j x := by
    simp only [relativeGauge, Site.cast_cast, Site.cast_rfl]
    exact h'
  beta_reduce
  rw [h j hj x hx, h₂]
  group

theorem followsChains_relativeGauge
    (hV : AxialOnBlock D.toSeqDom p (V.cast D.size_eq_N0)) :
    D.FollowsChains p W (D.relativeGauge V W) := by
  simpa using (followsChains_one_iff.2 hV).mul_relativeGauge (W := W)

/-! ### The gauge of the argument -/

variable (D) in
/-- **The transformation `u_W` of a configuration to the axial gauge** (Core, `lem:argument-gauge`,
`eq:argument-gauge`): it is `1` at the points of the determining set and follows the transports of
`W` along the chains of the blocks. -/
def argumentGauge (W : Config N S.size) (x : Site S.size) : GLN :=
  (D.relativeGauge 1 W (bc D.toDomSeq x))⁻¹ * D.relativeGauge 1 W x

/-- `u_W = 1` at the points of the determining set. -/
theorem argumentGauge_bc (W : Config N S.size) (x : Site S.size) :
    D.argumentGauge W (bc D.toDomSeq x) = 1 := by
  rw [argumentGauge, bc_eq_of_mem_blockSites (bc_mem_blockSites (mem_blockSites_blockPoint x)),
    ← bc_eq_of_mem_blockSites (mem_blockSites_blockPoint x), inv_mul_cancel]

variable [NeZero N]

/-- **The recursion `eq:argument-gauge`**, for every configuration. -/
theorem followsChains_argumentGauge : D.FollowsChains p W (D.argumentGauge W) := by
  have h₁ : D.FollowsChains p W (D.relativeGauge 1 W) :=
    followsChains_relativeGauge (by rw [Config.cast_one]; exact axialOnBlock_one D.toSeqDom p)
  exact (h₁.const_mul
    (D.relativeGauge 1 W ((S.cells p.val.1 p.2.1).centre (D.bptSite p)))⁻¹).congr fun x hx ↦ by
      rw [argumentGauge, bc_eq_of_mem_blockSites hx]

/-- **Uniqueness** (Core, `lem:axial-representative`). On the block of a determining point `y`,
every solution of the recursion satisfies `q(x) = q(y) u_W(x)`. -/
theorem FollowsChains.eq_mul_argumentGauge (h : D.FollowsChains p W q) {x : Site S.size}
    (hx : x ∈ D.blockSites p) : q x = q (bc D.toDomSeq x) * D.argumentGauge W x := by
  have := h.mul_inv_eq followsChains_argumentGauge hx (bc_mem_blockSites hx)
  rwa [argumentGauge_bc, _root_.inv_one, mul_one, mul_inv_eq_iff_eq_mul] at this

/-- `u_W` on a block depends on the configuration on the bonds of the block only. -/
theorem argumentGauge_congr (h : EqOnBondsIn (D.blockSites p) V W) {x : Site S.size}
    (hx : x ∈ D.blockSites p) : D.argumentGauge V x = D.argumentGauge W x := by
  have := (followsChains_argumentGauge.congr_config h).eq_mul_argumentGauge hx
  rwa [argumentGauge_bc, one_mul] at this

/-- **`u_W` through another configuration**: with `g` the transformation of `W` relative to `V`,
`u_W(x) = g(y)⁻¹ u_V(x) g(x)`, `y` the point of the determining set of `x`.  For `V` in the axial
gauge `u_W(x) = g(y)⁻¹ g(x)` (Core, the proof of `lem:argument-gauge`). -/
theorem argumentGauge_eq_relativeGauge (V W : Config N S.size) (x : Site S.size) :
    D.argumentGauge W x =
      (D.relativeGauge V W (bc D.toDomSeq x))⁻¹ *
        (D.argumentGauge V x * D.relativeGauge V W x) := by
  have h := ((followsChains_argumentGauge (p := D.blockPoint x) (W := V)).mul_relativeGauge
    (W := W)).eq_mul_argumentGauge (mem_blockSites_blockPoint x)
  rw [argumentGauge_bc, one_mul] at h
  rw [h, inv_mul_cancel_left]

/-- **`u_W = 1` for a configuration in the axial gauge** (Core, `lem:argument-gauge`(iii)). -/
theorem argumentGauge_eq_one (hW : AxialOnBlock D.toSeqDom p (W.cast D.size_eq_N0))
    {x : Site S.size} (hx : x ∈ D.blockSites p) : D.argumentGauge W x = 1 := by
  simpa using ((followsChains_one_iff.2 hW).eq_mul_argumentGauge hx).symm

/-- **On a block of a sequence with smaller domains** (Core, the proof of `lem:argument-gauge`):
`u_W(x) = u_W(y') u'_W(x)`, `y'` the point of the determining set of that sequence, `u'_W` its
transformation. -/
theorem argumentGauge_eq_mul_of_Ω_subset (hΩ : ∀ j, D'.Ω j ⊆ D.Ω j) (W : Config N S.size)
    (x : Site S.size) :
    D.argumentGauge W x = D.argumentGauge W (bc D'.toDomSeq x) * D'.argumentGauge W x := by
  have hx := mem_blockSites_blockPoint (D := D') x
  obtain ⟨hle, hsub⟩ := blockSites_subset hΩ hx
  exact (followsChains_argumentGauge.of_subset hle hsub).eq_mul_argumentGauge hx

/-- **The covariance of `u`** (Core, `lem:argument-gauge`(iv)): `u_{W^s} = s̄ u_W s⁻¹`, with `s̄`
the extension of the values of `s` on the determining set which is constant on the blocks, on a
block where the transports are in their charts and the adjoint action of `s` is at most doubling. -/
theorem argumentGauge_gauge
    (hW : ∀ j < p.val.1, BlockTransportChart D.toSeqDom .mean p j
      (averaged D.toSeqDom (W.cast D.size_eq_N0) j))
    (hs : ∀ x ∈ D.blockSites p, ∀ X, ‖Ad (s x) X‖ ≤ 2 * ‖X‖) {x : Site S.size}
    (hx : x ∈ D.blockSites p) :
    D.argumentGauge (W.gauge s) x = s (bc D.toDomSeq x) * D.argumentGauge W x * (s x)⁻¹ := by
  have h := ((followsChains_argumentGauge (p := p) (W := W)).gauge hW hs).eq_mul_argumentGauge hx
  rw [argumentGauge_bc, one_mul] at h
  rw [mul_assoc, h, mul_inv_cancel_left]

/-- **`u_W` takes `W` to the axial gauge** (Core, `eq:axial-transformation`), on a block where the
transports are in their charts and the adjoint action of `u_W` is at most doubling. -/
theorem axialOnBlock_gauge_argumentGauge
    (hW : ∀ j < p.val.1, BlockTransportChart D.toSeqDom .mean p j
      (averaged D.toSeqDom (W.cast D.size_eq_N0) j))
    (hu : ∀ x ∈ D.blockSites p, ∀ X, ‖Ad (D.argumentGauge W x) X‖ ≤ 2 * ‖X‖) :
    AxialOnBlock D.toSeqDom p ((W.gauge (D.argumentGauge W)).cast D.size_eq_N0) :=
  (axialOnBlock_gauge_iff hW hu).2 followsChains_argumentGauge

/-- **`u_U` has its values in `G` for a gauge field `U`** whose averages and mean transports are
defined (Core, `lem:argument-gauge`(i)). -/
theorem argumentGauge_mem {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ}
    {hr : G.IsLogRadius r} (hG : G.LieInput) {U : GField G S.size} (hU : D.MeanChains hr U)
    (x : Site S.size) : D.argumentGauge U.toConfig x ∈ G.carrier := by
  have hT : ∀ (p : BPt D.toSeqDom) (n : ℕ), n < p.val.1 →
      ∀ x, levelPoint D.toSeqDom n x ∈ D.toSeqDom.Δy p.val →
        transportFromParent D.toSeqDom .mean (U.toConfig.cast D.size_eq_N0) n x ∈ G.carrier :=
    (forall_lt_sc_iff_forall_mem_Δy (P := fun n y ↦
      transportFromParent D.toSeqDom .mean (U.toConfig.cast D.size_eq_N0) n y ∈ G.carrier)).1
        fun x n hn ↦ TransportRule.mean_chainStep_eq_transportFromParent D hr hG (hU x) hn ▸
          Subtype.prop _
  have hu := followsChains_argumentGauge (D := D) (p := D.blockPoint x) (W := U.toConfig)
  have key := fun z hz ↦ eq_centre_of_forall_parent (p := D.blockPoint x) (x := z)
    (f := fun z ↦ D.argumentGauge U.toConfig (z.cast D.size_eq_N0.symm) ∈ G.carrier)
    (fun j hj y hy ↦ by
      rw [hu j hj y hy]
      exact propext (Subgroup.mul_mem_cancel_right _ (hT _ j hj y hy))) hz
  have hx := mem_blockSites_blockPoint (D := D) x
  have h := (key _ (mem_blockSites_iff.1 hx)).trans
    (key _ (mem_blockSites_iff.1 (bc_mem_blockSites hx))).symm
  simpa only [Site.cast_cast, Site.cast_rfl, argumentGauge_bc, one_mem, eq_iff_iff,
    iff_true] using h

/-- **`u` is holomorphic in the argument** (Core, `lem:argument-gauge`(i)), with its inverse, on a
union of blocks: for the argument `e^{ia₀A}U` over a configuration `U` in the axial gauge, in a form
`A` which is a holomorphic function of a parameter, where the averages, transports and logarithms of
the move are in their charts. -/
theorem analyticAt_argumentGauge {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {Y : Finset (Site S.size)} (hY : D.IsBlockUnion Y) {U : Config N S.size}
    (hU : ∀ x ∈ Y, AxialOnBlock D.toSeqDom (D.blockPoint x) (U.cast D.size_eq_N0))
    {A : E → Form1 N S.size} {e₀ : E}
    (hA : ∀ b ∈ bondsIn Y, AnalyticAt ℂ (fun e ↦ A e b.1 b.2) e₀)
    (hchart : ∀ p : BPt D.toSeqDom,
      (∃ x ∈ Y, D.toSeqDom.ef (x.cast D.size_eq_N0) ∈ D.toSeqDom.Δy p.val) →
        PrincipalAdmissibleTransformationAnalyticChart D.toSeqDom .mean (U.cast D.size_eq_N0)
          (moveC (U.cast D.size_eq_N0) (aC D.toSeqDom • Form1.cast D.size_eq_N0 (A e₀))) p)
    {x : Site S.size} (hx : x ∈ Y) :
    AnalyticAt ℂ (fun e ↦
        (D.argumentGauge (moveC U (((S.spacing 0 : ℝ) : ℂ) • A e)) x : Mat)) e₀ ∧
      AnalyticAt ℂ (fun e ↦
        (((D.argumentGauge (moveC U (((S.spacing 0 : ℝ) : ℂ) • A e)) x)⁻¹ : GLN) : Mat)) e₀ := by
  have hbc : bc D.toDomSeq x ∈ Y := by
    refine hY x hx ?_
    rw [bc, D.toDomSeq_L, ← S.centre_cubeOf_cells _ (D.toDomSeq.sc_le x)]
    exact CubeGrid.mem_sites.2 (CubeGrid.cubeOf_centre _)
  have h₁ := D.analyticAt_moveGauge hY hA hchart hx
  have h₂ := D.analyticAt_moveGauge hY hA hchart hbc
  have h (e : E) : D.argumentGauge (moveC U (((S.spacing 0 : ℝ) : ℂ) • A e)) x =
      (D.moveGauge (A e) U (bc D.toDomSeq x))⁻¹ * D.moveGauge (A e) U x := by
    rw [argumentGauge_eq_relativeGauge U, moveGauge_eq_relativeGauge,
      argumentGauge_eq_one (hU x hx) (mem_blockSites_blockPoint x), one_mul]
  simp only [h, mul_inv_rev, inv_inv, Units.val_mul]
  exact ⟨h₂.val_units_inv.mul h₁, h₁.val_units_inv.mul h₂⟩

/-! ### The third configuration in the gauge of its argument -/

variable (D) in
/-- **A configuration in the gauge of its argument** (Core, `eq:argument-configuration`):
`ĉ = c^{u_U⁻¹}` for the argument `U`. -/
def argumentConfig (U c : Config N S.size) : Config N S.size := c.gauge (D.argumentGauge U)⁻¹

variable (D) in
/-- **The rotation of a frame in the gauge of the argument** (Core, `eq:argument-configuration`):
`r̂ = u_U⁻¹ k` for a transformation `k`. -/
def argumentRotation (U : Config N S.size) (k : Site S.size → GLN) (x : Site S.size) : GLN :=
  (D.argumentGauge U x)⁻¹ * k x

omit [NeZero N] in
/-- `ĉ = W^{r̂}` for `c = W^k` (Core, `eq:argument-configuration`). -/
theorem argumentConfig_gauge_right (U W : Config N S.size) (k : Site S.size → GLN) :
    D.argumentConfig U (W.gauge k) = W.gauge (D.argumentRotation U k) := by
  rw [argumentConfig, Config.gauge_gauge]
  rfl

/-- `ĉ = c` where the argument is in the axial gauge (Core, `lem:argument-gauge`(iii)). -/
theorem argumentConfig_eq_of_axialOnBlock {Y : Finset (Site S.size)} {U : Config N S.size}
    (hU : ∀ x ∈ Y, AxialOnBlock D.toSeqDom (D.blockPoint x) (U.cast D.size_eq_N0))
    (c : Config N S.size) : EqOnBondsIn Y (D.argumentConfig U c) c := fun b hb ↦ by
  have h (x) (hx : x ∈ Y) : D.argumentGauge U x = 1 :=
    argumentGauge_eq_one (hU x hx) (mem_blockSites_blockPoint x)
  obtain ⟨h₁, h₂⟩ := mem_bondsIn.1 hb
  simp [argumentConfig, Config.gauge, h _ h₁, h _ h₂]

/-- **The covariance of the configuration in the gauge of its argument** (Core,
`lem:argument-gauge`(iv)): if a configuration over `U^s` is `c^{s̄}`, with the extension `s̄` of `s`
constant on the blocks, in the gauge of its argument it is `ĉ^s`. This uses transport charts for
`U` and the bound `‖Ad_{s(z)} X‖ ≤ 2 ‖X‖` throughout each block meeting `Y`. -/
theorem argumentConfig_gauge {Y : Finset (Site S.size)} {U : Config N S.size}
    (hU : ∀ x ∈ Y, ∀ j < (D.blockPoint x).val.1, BlockTransportChart D.toSeqDom .mean
      (D.blockPoint x) j (averaged D.toSeqDom (U.cast D.size_eq_N0) j))
    (hs : ∀ x ∈ Y, ∀ z ∈ D.blockSites (D.blockPoint x), ∀ X, ‖Ad (s z) X‖ ≤ 2 * ‖X‖)
    {c c' : Config N S.size} (hc : EqOnBondsIn Y c' (c.gauge fun x ↦ s (bc D.toDomSeq x))) :
    EqOnBondsIn Y (D.argumentConfig (U.gauge s) c') ((D.argumentConfig U c).gauge s) := by
  intro b hb
  have h (x) (hx : x ∈ Y) := argumentGauge_gauge (hU x hx) (hs x hx) (mem_blockSites_blockPoint x)
  obtain ⟨h₁, h₂⟩ := mem_bondsIn.1 hb
  simp only [argumentConfig, Config.gauge, Pi.inv_apply, hc b hb, h _ h₁, h _ h₂]
  group

end FollowsChains

end CoreLean.WilsonLoop.DomainSeq
