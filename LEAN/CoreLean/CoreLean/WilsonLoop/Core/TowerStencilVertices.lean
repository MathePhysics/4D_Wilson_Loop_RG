module

public import CoreLean.WilsonLoop.Core.CovariantDerivativeVertices
public import CoreLean.WilsonLoop.Core.HessianBondStencil
public import CoreLean.WilsonLoop.Core.StencilBlochVertices
public import CoreLean.WilsonLoop.Core.TowerFibres

/-!
# The vertices of the stencils of the levels at the Bloch waves of the chain

Supplement `S-sec:symbols` ("Symbols"), `S-eq:vertex-symbols`: on the tori of the chain for the
step `n + 1`, the cells of the top lattice `T^{(n+1)}` chart the sites and the bonds of the lattice
`T^{(j)}` of every level `j ≤ n + 1` affinely (`towerChart_isAffineIntChart`), so the families of
the bare torus of `T^{(j)}` which are bond-local stencils in the field `z` of the bonds have
symbols of their vertices at the Bloch waves of the top lattice
(`hasStencilBlochVertexFibresAlong_of_isBondLocalStencil`, `HasStencilBlochVertexFibresAlong`):
the Hessian `z ↦ 𝐇(e^{iz})` (`bareLevelHessianFamily`) and the covariant derivative
`z ↦ D_{e^{iz}}` (`bareCovariantDerivativeFamily`).  These are the inputs `G` of the chain rule
for the symbols of the vertices (`HasBlochVertexSymbolsAlong.hasVertexSymbolsAlong_comp`) along
the logarithm `z = Φ(B)` of the configuration `U(B)` in the Landau gauge, on the fine lattice
`j = 0`, and along the logarithm `z = Φ_j(B)` of its average `M^j(U(B))` on the lattice of the
level `j`.

## Main statements

* `ZeroCouplingSetting.hasStencilBlochVertexFibresAlong_bareLevelHessianFamily`: the Hessian.
* `ZeroCouplingSetting.hasStencilBlochVertexFibresAlong_bareCovariantDerivativeFamily`: the
  covariant derivative.

## References

* Supplement (`BALABAN_SUPPLEMENT.tex`) `S-sec:symbols` ("Symbols"), `S-eq:vertex-symbols`.
-/

@[expose] public section

open Filter Representation
open scoped LinearMap.ModuleTopology

noncomputable section

namespace CoreLean.WilsonLoop

namespace ZeroCouplingSetting

open GaugeGroup
open scoped TowerAction

attribute [local instance] AddAction.prodSnd

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}
  (P : ZeroCouplingSetting G L)

/-- The real form `PiLp 2 (D → 𝔤)` of the `𝔤^c`-valued functions on `D`. -/
local notation "cellForm" D =>
  RealForm.piLp (fun _ : D ↦ LieSpace.realForm G.lieInput_of_compactSpace) 2

/-- The real form `𝔤` of `𝔤^c`. -/
local notation "lieForm" G => LieSpace.realForm (GaugeGroup.lieInput_of_compactSpace G)

/-- The offsets `t - (s - 1)/2` of the sites of a cell of the top lattice on the lattice of the
level `j` (`towerChart_isAffineIntChart`), `s = L^{n+1-j}`. -/
local notation "siteOffset" n:max j:max =>
  fun (t : Fin 4 → Fin (L ^ (n + 1 - j))) (μ : Fin 4) ↦ blockOffset (L ^ (n + 1 - j)) (t μ)

/-- The offsets of the bonds of a cell of the top lattice on the lattice of the level `j`. -/
local notation "bondOffset" n:max j:max =>
  fun (b : Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - j)))) (μ : Fin 4) ↦
    blockOffset (L ^ (n + 1 - j)) (Prod.snd b μ)

/-- The directions of the bonds of a cell, as the components `(μ, ())` of the fields on the bonds
of the lattice of the level `j`. -/
local notation "bondComp" n:max j:max =>
  fun (b : Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - j)))) ↦ (Prod.fst b, ())

/-- **The vertices of the Hessian of the lattice of a level at the Bloch waves of the top lattice
have symbols** (Supplement `S-sec:symbols`, "Symbols"): the family `z ↦ 𝐇(e^{iz})` of the
lattice `T^{(j)}`, `j ≤ n + 1`, a bond-local stencil (`isBondLocalStencil_bareLevelHessianFamily`),
read in the charts of the bonds of `T^{(j)}` by the cells of `T^{(n+1)}`, with the offsets
`o(μ, t) = t - (s-1)/2` (`blockOffset`) of the points of a cell of side `s = L^{n+1-j}`
(`hasStencilBlochVertexFibresAlong_of_isBondLocalStencil`), has the symbols `stencilBlochSymbol`,
`stencilBlochSymbol₂` of the stencil. -/
theorem hasStencilBlochVertexFibresAlong_bareLevelHessianFamily (n j : ℕ) (hj : j ≤ n + 1) :
    HasStencilBlochVertexFibresAlong atTop
      (fun m ↦ P.towerBondChart n m j hj)
      (fun m ↦ P.towerBondChart n m j hj)
      (fun m ↦ P.towerBondChart n m j hj)
      (fun m ↦ cellForm (Fin 4 × Site (P.levelSize n m j)))
      (fun m ↦ cellForm (Fin 4 × Site (P.levelSize n m j)))
      (fun m ↦ RealForm.pi fun _ : Fin 4 × Site (P.levelSize n m j) ↦
        LieSpace.realForm G.lieInput_of_compactSpace)
      (fun m _ ↦ bareLevelHessianFamily G.lieInput_of_compactSpace (K := P.levelSize n m j))
      (lieForm G) (lieForm G) (lieForm G) (bondComp n j)
      (levelHessianCoeff G.lieInput_of_compactSpace)
      (stencilReading (L ^ (n + 1 - j)) (bondOffset n j) (bondComp n j) (bondOffset n j)
        levelHessianShift)
      (stencilSlots (L ^ (n + 1 - j)) (bondOffset n j) (bondComp n j) (bondOffset n j)
        levelHessianSlotDir levelHessianSlotOffset) :=
  hasStencilBlochVertexFibresAlong_of_isBondLocalStencil (P.tendsto_chainScales_cellNum n (n + 1))
    (fun m ↦ P.pow_mul_cellNum_eq_levelSize n m j hj)
    (fun m ↦ (P.towerChart_isAffineIntChart n m j hj).prodSnd_isAffineIntOver _)
    (fun m ↦ (P.towerChart_isAffineIntChart n m j hj).prodSnd_isAffineIntOver _)
    (fun m ↦ (P.towerChart_isAffineIntChart n m j hj).prodSnd_isAffineIntOver _)
    (fun r d' d ↦ contDiffAt_levelHessianCoeff _ r d' d 0)
    (.of_forall fun _ _ ↦ isBondLocalStencil_bareLevelHessianFamily _ _) _ _ _

/-- **The vertices of the covariant derivative of the lattice of a level at the Bloch waves of the
top lattice have symbols** (Supplement `S-sec:symbols`, "Symbols"): the family `z ↦ D_{e^{iz}}`
of the lattice `T^{(j)}`, `j ≤ n + 1`, at the spacing `1`, a bond-local stencil
(`isBondLocalStencil_bareCovariantDerivativeFamily`), read in the charts of the sites and of the
bonds of `T^{(j)}` by the cells of `T^{(n+1)}`, has
the symbols `stencilBlochSymbol`, `stencilBlochSymbol₂` of the stencil. -/
theorem hasStencilBlochVertexFibresAlong_bareCovariantDerivativeFamily (n j : ℕ)
    (hj : j ≤ n + 1) :
    HasStencilBlochVertexFibresAlong atTop
      (fun m ↦ P.towerChart n m j hj)
      (fun m ↦ P.towerBondChart n m j hj)
      (fun m ↦ P.towerBondChart n m j hj)
      (fun m ↦ cellForm (Site (P.levelSize n m j)))
      (fun m ↦ cellForm (Fin 4 × Site (P.levelSize n m j)))
      (fun m ↦ RealForm.pi fun _ : Fin 4 × Site (P.levelSize n m j) ↦
        LieSpace.realForm G.lieInput_of_compactSpace)
      (fun m _ ↦ bareCovariantDerivativeFamily G.lieInput_of_compactSpace
        (K := P.levelSize n m j))
      (lieForm G) (lieForm G) (lieForm G) (bondComp n j)
      (covariantDerivativeCoeff G.lieInput_of_compactSpace)
      (stencilReading (L ^ (n + 1 - j)) (siteOffset n j) (fun _ ↦ ()) (bondOffset n j)
        (unitShift 1))
      (stencilSlots (L ^ (n + 1 - j)) (bondOffset n j) (bondComp n j) (bondOffset n j) id 0) :=
  hasStencilBlochVertexFibresAlong_of_isBondLocalStencil (P.tendsto_chainScales_cellNum n (n + 1))
    (fun m ↦ P.pow_mul_cellNum_eq_levelSize n m j hj)
    (fun m ↦ (P.towerChart_isAffineIntChart n m j hj).isAffineIntOver_self)
    (fun m ↦ (P.towerChart_isAffineIntChart n m j hj).prodSnd_isAffineIntOver _)
    (fun m ↦ (P.towerChart_isAffineIntChart n m j hj).prodSnd_isAffineIntOver _)
    (fun r d' d ↦ contDiffAt_covariantDerivativeCoeff _ r d' d)
    (.of_forall fun _ _ ↦ isBondLocalStencil_bareCovariantDerivativeFamily _ _) _ _ _

end ZeroCouplingSetting

end CoreLean.WilsonLoop
