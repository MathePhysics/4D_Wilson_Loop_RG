module

public import CoreLean.WilsonLoop.Core.OuterRadii
public import CoreLean.WilsonLoop.Core.CentreOuterRadii
public import CoreLean.WilsonLoop.Core.NearGroup
public import CoreLean.WilsonLoop.Core.ThirdOuterDomains
public import CoreLean.WilsonLoop.Core.OperationFamily
public import CoreLean.WilsonLoop.Core.OuterOperationGeometry
public import CoreLean.WilsonLoop.Core.OuterOperationParameters
public import CoreLean.WilsonLoop.Core.ZonePairOuter
public import CoreLean.WilsonLoop.Core.ZoneReadFamily

/-!
# The fields of the chain of an operation

Core, `def:chain-pair`, `def:other-terms`, `prop:third-pair`: the label, the links, the arguments, and the third configuration of the points of an operation along the family of its argument, with the radii of the gluing near the old region.

* `OperationFamily.third_eq`, `OperationFamily.config_eq`: the third configuration is the minimiser of the third link at its data;
* `OperationFamily.room`: the room of the rotations at a site;
* `OperationFamily.IsNearArgument`: the transformation of the third configuration is close to that of the argument.
-/

@[expose] public section

open Filter Topology Metric
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks Label Cubes Lattices SeqDom PairConcrete SequenceAverages RetainedVariational ParamExp LatticePaths

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {B : OperationBase G} {K : OperationConstants G B} {T : ThresholdData} {f c ϖ : ℝ} {a : StepNumbers} {C : CubeSystem} {n : ℕ}

namespace OperationFamily

variable (S : OperationFamily G K T f c ϖ a C n)

/-- The label of the term. -/
abbrev ℓ : Label C S.n := S.t.1.label
/-- The old order `h` of the operation. -/
abbrev old : ℕ := (S.op S.n).oldOrder S.n
/-- The real centre of the chain. -/
abbrev centre : S.ℓ.ChainCentre G := S.A.centre.chainOf S.ξ.treated (S.v Complex.I).f
/-- The third link. -/
abbrev link : MinimiserCentre G C.toScales := S.ℓ.thirdLink (S.op S.n).toOperationParams S.ξ.treated S.A.𝔫.toBoundaryParams S.D.Y₁ S.centre
/-- The sequence of the third link, and the sites of its support. -/
abbrev seq := S.ℓ.labelSeqOn S.A.𝔫.toBoundaryParams S.D.Y₁
abbrev sites : Finset (Site C.size) := S.D.Y₁ ∩ S.ℓ.linkSupport
/-- The arguments and the third configuration at the parameters of the line. -/
abbrev args (z : ℂ) : S.ℓ.ChainArguments N := (S.v z).outerPieceArguments S.D (pieceParameterLine S.s z)
abbrev config (z : ℂ) : Config N C.size := (S.v z).pieceThird S.D (pieceParameterLine S.s z)
/-- The data of the third link along the family. -/
abbrev data (z : ℂ) : ComplexData N C.toScales := (S.v z).thirdData S.centre S.D (pieceParameterLine S.s z)
/-- The second neighbourhoods of the treated components, and the part of the support near them. -/
abbrev nbhd : Finset (Site C.size) := S.ℓ.chainNbhd (S.op S.n).toOperationParams S.ξ.treated 2
abbrev near : Finset (Site C.size) := S.sites ∩ siteNbhd S.nbhd (9 * C.L ^ S.A.𝔫.toBoundaryParams.eMc * C.L ^ S.old)
/-- The radii of the gluing. They leave half of the room of the radii `ρ`, so that the conditions hold also near the segment. -/
abbrev radii : StepRadii := S.Φ.ρ.narrow (1 / 2)
/-- The radii for the family outside the old region, which leave room for a holomorphic choice of the forms of the current of the base. -/
abbrev outerRadii : StepRadii := S.radii.outer S.n
/-- The bound `κρ_{1,h}` near the old region. -/
abbrev small (κ : ℝ) : ℝ := κ * S.radii.ρ₁ S.old
/-- The gauge field of the argument on the lattice of the labels. -/
abbrev field : Config N C.size := S.p.U.cast S.Φ.D₀.size_eq_N0.symm
/-- The exponent of the moduli. -/
abbrev βm : ℝ := (1 + S.Φ.Q₀.βd) / 2

/-- The third configuration is the minimiser of the third link at the data of the member and of the parameters. -/
theorem third_eq (s : Fin 3 → (C.pi S.n S.ℓ.ord_le).Idx → ℂ) (z : ℂ) :
    (S.v z).pieceThird S.D s = S.seq.centredMinimiser S.A.𝔫.toBoundaryParams.hG S.sites S.link ((S.v z).thirdData S.centre S.D s) := by
  have e : (S.v z).f = (S.v Complex.I).f := (S.hv.fields z).1
  change S.A.h𝒳.thirdConfig S.A.𝔫.toBoundaryParams S.A.hL S.ℓ.linkSupport S.D.Y₁ _ _ (S.A.centre.chainOf S.ξ.treated (S.v z).f) ((S.v z).outerPieceArguments S.D s) = _
  rw [e]
  rfl

theorem config_eq (z : ℂ) : S.config z = S.seq.centredMinimiser S.A.𝔫.toBoundaryParams.hG S.sites S.link (S.data z) := S.third_eq (pieceParameterLine S.s z) z

/-- The gauge of the argument, `1` at the points of the determining set (Core, `eq:argument-gauge`). -/
abbrev argGauge (z : ℂ) (x : Site C.size) : (Matrix (Fin N) (Fin N) ℂ)ˣ :=
  RetainedSmallField.blockChainTransport S.ℓ.toDomainSeq.toSeqDom ((S.v z).F.pairConfig.cast S.ℓ.toDomainSeq.size_eq_N0) (x.cast S.ℓ.toDomainSeq.size_eq_N0)

open scoped Classical in
/-- **The room of the rotations at a site** `x` of the layer `i`: `θ_i2^{-(n-i)}`, and at an anchor of a relic region of the scale `m` also at most `θ^a_m2^{-(n-m)}` (Core, `eq:rotation-bound`, `eq:anchor-rotation`). -/
def room (x : Site C.size) : ℝ :=
  (insert (S.Φ.c.rotationRadius (max 1 (S.ℓ.toDomainSeq.toDomSeq.sc x)) * 2⁻¹ ^ (S.n - max 1 (S.ℓ.toDomainSeq.toDomSeq.sc x)))
    ((S.ℓ.relics.filter fun q ↦ x ∈ C.relicAnchors q).image fun q ↦ C.anchorConst * S.Φ.c.collection.ρ₂ q.1 * 2⁻¹ ^ (S.n - q.1))).min' (Finset.insert_nonempty _ _)

/-- **The transformation `t` of the third configuration at a site is close to that of the argument** (Core, `lem:argument-gauge`(ii), `lem:component-rotation`, `lem:anchor-reaction`): outside the treated components `t u_𝐔` is close to `G`,
in the components `t` is, and at the anchors of the relic regions `t` is close to `1`. -/
structure IsNearArgument (κ : ℝ) (z : ℂ) (x : Site C.size) (t : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Prop where
  outer : x ∉ S.ξ.region → G.NearGroup (t * S.argGauge z x) (κ * S.room x)
  inner : x ∈ S.ξ.region → G.NearGroup t (κ * S.room x)
  anchor : ∀ q ∈ S.ℓ.relics, x ∈ C.relicAnchors q → AnchorBound t (κ * S.room x)

end OperationFamily

end CoreLean.WilsonLoop

end
