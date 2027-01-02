module

public import CoreLean.WilsonLoop.Core.OperationArgumentFamily
public import CoreLean.WilsonLoop.Core.PlainChainCentre
public import CoreLean.WilsonLoop.Core.TermReadsFamily
public import CoreLean.WilsonLoop.Core.TermValueGauge
public import CoreLean.WilsonLoop.Core.ThirdAnalytic

/-!
# The readings of the old terms of an operation

Core, `def:term-pieces`(iii), `def:other-terms`(ii), `eq:read-boundary-field`: the rotation and the boundary field with which the terms of the old action read the third configuration.

* `OperationSetting.IsArgumentRotation`: the rotation `g` and the boundary field `η` of the term which is being formed, along the family of the argument.
* `OperationSetting.IsPlain`, `OperationSetting.IsFreshTerm`: the plain chain at the real points, and the terms of a fresh density.
* `OperationFamily.rotation`, `OperationFamily.readGauge`, `OperationFamily.readField`: the rotation `κg`, the transformation `t`, and the boundary fields of a piece.
* `OperationFamily.innerRegion`, `OperationFamily.innerField`: the part of `𝖸` in the treated components, and the boundary field of a gauge field there.
-/

@[expose] public section

open Finset Metric Function Filter
open scoped Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean.WilsonLoop

open Cubes Label ParamExp Label.TermPieceChain Lattices SeqDom PairConcrete SequenceAverages RetainedVariational Blocks

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {B : OperationBase G} {K : OperationConstants G B} {T : ThresholdData} {f c ϖ : ℝ} {a : StepNumbers} {C : CubeSystem} {n : ℕ}

namespace OperationSetting

variable (S : OperationSetting G K T f c ϖ a C n)

/-- **The rotation and the boundary field of the term which is being formed** (Core, `def:other-terms`(ii)), along the family of the argument: with the margin `7/8` on the reading set outside the treated components. -/
structure IsArgumentRotation (g : ℂ → Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ) (η : ℂ → ScaleForms N C.size) : Prop where
  analytic : ∀ y ∈ Set.Icc (-1 : ℝ) 1, (∀ x, AnalyticAt ℂ (fun z ↦ (g z x : Matrix (Fin N) (Fin N) ℂ)) (y * Complex.I)) ∧ ∀ i μ x, AnalyticAt ℂ (fun z ↦ η z i μ x) (y * Complex.I)
  real : ∀ᶠ x : ℝ in 𝓝 0, (∀ y, g x y ∈ G.carrier) ∧ ∀ i μ y, η x i μ y ∈ G.lie
  rotation : ∀ y ∈ Set.Icc (-1 : ℝ) 1, IsRotation G (S.t.1.label.rotationLayers n S.t.1.label.ord_le) (S.Φ.radii (7 / 8)) n ((S.A.readSites ∩ S.t.1.label.support) \ S.ξ.region) (g (y * Complex.I))
  anchor : ∀ y ∈ Set.Icc (-1 : ℝ) 1, ∀ q ∈ S.t.1.label.relics, ∀ x ∈ C.relicAnchors q, x ∈ S.A.readSites ∩ S.t.1.label.support → x ∉ S.ξ.region →
    AnchorBound (g (y * Complex.I) x) (7 / 8 * (C.anchorConst * S.Φ.c.collection.ρ₂ q.1) * 2⁻¹ ^ (n - q.1))
  field : ∀ y ∈ Set.Icc (-1 : ℝ) 1, ∀ i, 1 ≤ i → i ≤ n → ∀ μ x, (μ, x) ∈ S.t.1.readBonds S.A.readSites i → x ∉ S.ξ.region →
    η (y * Complex.I) i μ x ∈ G.lieC ∧ ‖η (y * Complex.I) i μ x‖ < S.Φ.c.boundaryFieldRadius i * (1 + 7 / 8 * 2⁻¹ ^ (n - i)) / 2

/-- **The configurations `W^p` agree with the third configurations of the plain chain** at the real points near `0` (Core, `def:plain-chain`), formed about its own centre over the base of the chain with the fields `fc` of the components, and for the pairs with the first entries `U`. -/
def IsPlain (fc : Finset (C.pi n S.t.1.label.ord_le).Idx → ComponentFields C n (S.op n).toOperationParams G) (U : ℝ → Config N C.size) (D : S.t.1.label.ChainDomains) (Wp : ℝ → Config N C.size) : Prop :=
  ∀ᶠ x : ℝ in 𝓝 0, EqOnBondsIn S.A.readSites (Wp x) (S.A.h𝒳.plainThird S.A.hL S.A.𝔫.toBoundaryParams D (S.A.h𝒳.plainChainCentre S.A.hL S.A.𝔫.toBoundaryParams K.nb.Kd K.nb.ε D (S.A.centre.chainOf S.ξ.treated fc)) (U x))

/-- **The term is a term of a fresh density** of the order `n + 1`: its last families are defined at the pairs of the last step, and its relic regions are older. -/
structure IsFreshStep (S : OperationSetting G K T f c ϖ a C (n + 1)) : Prop where
  θmv_nonneg : ∀ m, 0 ≤ S.Φ.θmv m
  last : S.t.1.IsDefinedLast S.Φ.c S.Φ.D₀ S.hn S.Φ.Q₀ S.Φ.ρ S.Φ.roots S.Φ.τr (S.Φ.fluct S.t.1.formation)
  relic_le : ∀ q ∈ S.t.1.label.relics, q.1 ≤ n
  deep : ∀ j : Fin (n + 1), (S.t.1.rFamily j).IsDefinedOnDeep S.Φ.D₀ S.Φ.Q₀ S.Φ.ρ S.Φ.roots (StepFrame.readSize (n + 1) (j + 1))

/-- The same for every order. An operation is applied to densities of an order `≥ 1` only. -/
def IsFreshTerm : {n : ℕ} → OperationSetting G K T f c ϖ a C n → Prop
  | 0, _ => False
  | _ + 1, S => S.IsFreshStep

end OperationSetting

namespace OperationFamily

variable (S : OperationFamily G K T f c ϖ a C n)

/-- The input rotation `κg` of the pieces: `κ` is the gauge of the argument outside the treated components, and `κ` and `g` are continued by `1` to the components (Core, `def:term-pieces`(iii)). The terms read it on the reading
set only, and only there is `κ` known to be holomorphic. -/
def rotation (g : ℂ → Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ) (z : ℂ) : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ :=
  cutRot S.gaugeSites fun x ↦ S.argGauge z x * g z x

/-- The transformation `t` of the reading, which is needed on the reading set only. -/
def readGauge (w : ℂ → Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ) (z : ℂ) : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ :=
  cutRot (S.A.readSites ∩ S.ℓ.support) (w z)

/-- **The part of `𝖸` in the treated components on which the third configuration is formed** (Core, `lem:chain-boundary-fields`, the set `𝖸_b`): the part of the set `𝖸` between the orders `m` and `m + 1` of the label in the treated
components and in the set of the sites of the third link, which is the same for all stages of the chain. It is a union of components of `𝖸`, cut for `m = 0` to the support of the link. -/
def innerRegion (m : ℕ) : Finset (Site C.size) :=
  S.ℓ.boundaryRegion m ∩ S.ξ.region ∩ (S.A.Y₁ ∩ S.ℓ.linkSupport)

/-- **The boundary field of a gauge field in the treated components** (Core, `eq:covariant-boundary-field`, `lem:chain-boundary-fields`): `(1/i) log(M^m(W)(b) M^m(U_𝖸(W))(b)⁻¹)`, where `U_𝖸(W)` is the minimiser of the sequence
localised to the part `𝖸_b` of `𝖸` in the treated components. The other components of `𝖸`, which can leave the set on which the third configuration is formed, are not read. -/
def innerField (W : GField G C.size) (m : ℕ) (hm : m + 1 ≤ C.k) (b : Fin 4 × Site (C.cellNum m)) : Matrix (Fin N) (Fin N) ℂ :=
  boundaryValue 1 1 (fieldAverage C.toScales S.Φ.c.boundaryParams.hr m (Nat.le_of_succ_le hm) W b.1 b.2)
    (S.ℓ.toDomainSeq.localisedField S.Φ.c.boundaryParams.toBoundaryNumbers (S.innerRegion m) m hm (fieldAverage C.toScales S.Φ.c.boundaryParams.hr (m + 1) hm W)
      (fieldAverage C.toScales S.Φ.c.boundaryParams.hr m (Nat.le_of_succ_le hm) W) b.1 b.2)

open scoped Classical in
/-- **The boundary fields of a piece at a gauge field `W`, before the transformation `t`** (Core, `def:term-pieces`(iii), `eq:read-boundary-field`): in the treated components the boundary field of `W` there, and outside them `h^c` with
`e^{ih^c} = M(W)M(W^p)⁻¹e^{iAd_κη}`. -/
def readField (Wp : Config N C.size) (η : ScaleForms N C.size) (z : ℂ) (W : Config N C.size) : ScaleForms N C.size := fun i μ y ↦
  if y ∈ S.ξ.region then
    if h : LatticeKappa.IsGField G W ∧ i - 1 + 1 ≤ C.k then S.innerField (fun μ x ↦ ⟨W μ x, h.1 μ x⟩) (i - 1) h.2 (μ, (C.cells (i - 1) (Nat.le_of_succ_le h.2)).cubeOf y) else 0
  else if hi : i - 1 ≤ C.k then
    (-Complex.I) • Average.logU (C.complexAverages W (i - 1) μ ((C.cells (i - 1) hi).cubeOf y) * (C.complexAverages Wp (i - 1) μ ((C.cells (i - 1) hi).cubeOf y))⁻¹ * expU (Complex.I • Ad (S.argGauge z y) (η i μ y)))
  else 0

end OperationFamily

end CoreLean.WilsonLoop

end
