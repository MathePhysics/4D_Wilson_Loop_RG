module

public import CoreLean.WilsonLoop.Core.BondLocalMapComp
public import CoreLean.WilsonLoop.Core.TowerFibres

/-!
# The charts of the tower are affine over the charts of the levels

Supplement `S-sec:symbols` ("Symbols"), `S-lem:top-taylor` (i).  On the torus `𝕋_m` of the chain
for the step `n + 1`, the fundamental chart of the level `j ≤ n + 1` of upstream's tower
(`ZeroCouplingSetting.towerChart`), `(a, t) ↦ ψ_j a + t - (L^{n+1-j} - 1)/2`, is affine in integer
coordinates (`ZeroCouplingSetting.towerChart_isAffineIntChart`).  It is therefore affine over the
chart of the lattice `T^{(j)}` acting on itself, and the chart of its bonds
(`ZeroCouplingSetting.towerBondChart`) over the chart of the bonds of `T^{(j)}`
(`AddAction.FundamentalChart.IsAffineIntOver`): the form in which the symbols of the decimated
bond-local maps are read off on the tower
(`hasBlochFibreSymbol₂Along_complexFDeriv₂_of_isDecimatedBondLocalMap`).

## Main definitions

* `ZeroCouplingSetting.towerSiteOffset`, `ZeroCouplingSetting.towerBondOffset`,
  `ZeroCouplingSetting.towerBondComp`: the offsets of the sites and of the bonds of a cell of the
  top lattice on the lattice of the level `j`, and the directions of the bonds.

## Main statements

* `ZeroCouplingSetting.towerChart_isAffineIntOver`: the chart of the level `j` is affine over the
  chart of `T^{(j)}` acting on itself, with the scale `L^{n+1-j}` and the offsets of the cell.
* `ZeroCouplingSetting.towerBondChart_isAffineIntOver`: the chart of the bonds of the level `j` is
  affine over the chart of the bonds of `T^{(j)}`.
* `ZeroCouplingSetting.exists_hasBlochFibreSymbol₂Along_of_isStencilOf`: the second derivatives of
  the maps with one regular stencil from the bonds of `T^{(0)}` to those of `T^{(j)}` have a
  bilinear symbol at the Bloch waves of the top lattice.

## References

* Supplement (`BALABAN_SUPPLEMENT.tex`) `S-sec:symbols` ("Symbols"), `S-lem:top-taylor` (i).
-/

@[expose] public section

open AddAction

namespace CoreLean.WilsonLoop

namespace ZeroCouplingSetting

/-- **The offsets of the sites of a cell** of the top lattice `T^{(n+1)}` on the lattice of the
level `j`: `o(t) = t - (s - 1)/2` (`blockOffset`), `s = L^{n+1-j}`. -/
def towerSiteOffset (L n j : ℕ) (t : Fin 4 → Fin (L ^ (n + 1 - j))) (μ : Fin 4) : ℤ :=
  blockOffset (L ^ (n + 1 - j)) (t μ)

/-- **The offsets of the bonds of a cell** of the top lattice `T^{(n+1)}` on the lattice of the
level `j`: the bond `(μ, t)` is at the offset `o(t)` of its site (`towerSiteOffset`). -/
def towerBondOffset (L n j : ℕ) (b : Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - j)))) (μ : Fin 4) : ℤ :=
  towerSiteOffset L n j b.2 μ

/-- **The directions of the bonds of a cell** of the top lattice on the lattice of the level `j`,
as the components `(μ, ())` of the fields on the bonds of `T^{(j)}`. -/
def towerBondComp (L n j : ℕ) (b : Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - j)))) : Fin 4 × Unit :=
  (b.1, ())

@[simp]
theorem towerSiteOffset_apply (L n j : ℕ) (t : Fin 4 → Fin (L ^ (n + 1 - j))) (μ : Fin 4) :
    towerSiteOffset L n j t μ = blockOffset (L ^ (n + 1 - j)) (t μ) :=
  rfl

@[simp]
theorem towerBondOffset_apply (L n j : ℕ) (b : Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - j))))
    (μ : Fin 4) : towerBondOffset L n j b μ = blockOffset (L ^ (n + 1 - j)) (b.2 μ) :=
  rfl

@[simp]
theorem towerBondComp_apply (L n j : ℕ) (b : Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - j)))) :
    towerBondComp L n j b = (b.1, ()) :=
  rfl

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}
  (P : ZeroCouplingSetting G L)

/-- **The chart of the level `j` is affine over the chart of `T^{(j)}` acting on itself**:
`(a, t) ↦ L^{n+1-j} ã + o(t)` (`towerChart_isAffineIntChart`), with the offsets
`o(t) = t - (L^{n+1-j} - 1)/2` of the points of a cell (`towerSiteOffset`). -/
theorem towerChart_isAffineIntOver (n m j : ℕ) (hj : j ≤ n + 1) :
    letI := P.towerSiteAction n m j
    (P.towerChart n m j hj).IsAffineIntOver (FundamentalChart.self (Site (P.levelSize n m j)))
      (L ^ (n + 1 - j)) (towerSiteOffset L n j) fun _ ↦ () :=
  letI := P.towerSiteAction n m j
  (P.towerChart_isAffineIntChart n m j hj).isAffineIntOver_self

attribute [local instance] AddAction.prodSnd in
/-- **The chart of the bonds of the level `j` is affine over the chart of the bonds of `T^{(j)}`**
(`FundamentalChart.IsAffineIntChart.prodSnd_isAffineIntOver`): the bond `(μ, t)` of the cell of
`a` is the bond `(μ, L^{n+1-j} ã + o(t))` of `T^{(j)}` (`towerBondOffset`, `towerBondComp`). -/
theorem towerBondChart_isAffineIntOver (n m j : ℕ) (hj : j ≤ n + 1) :
    letI := P.towerBondAction n m j
    (P.towerBondChart n m j hj).IsAffineIntOver
      ((FundamentalChart.self (Site (P.levelSize n m j))).prodSnd (Fin 4)) (L ^ (n + 1 - j))
      (towerBondOffset L n j) (towerBondComp L n j) :=
  letI := P.towerSiteAction n m j
  (P.towerChart_isAffineIntChart n m j hj).prodSnd_isAffineIntOver (Fin 4)

open scoped TowerAction in
/-- **The second derivatives of the maps of the tower with one regular stencil have a bilinear
symbol at the Bloch waves** (Supplement `S-sec:symbols`, "Symbols"; `S-lem:top-taylor` (i)): if the
maps `F_m` from the fields of the bonds of `T^{(0)}` to the `ℓ²` fields of the bonds of the level
`j ≤ n + 1` of the tori of the chain have one stencil `σ` of class `C²` at `0`, decimated by
`L^j` (`BondLocalMapStencil.IsStencilOf`), then there is `f(p)`, bilinear from the values on a cell
of `T^{(0)}` to those on a cell of `T^{(j)}`, such that the values on the cells of
`D²F_m(0)~[ψ_{-q}u, ψ_q u']` have the symbol `f(p)[u, u']` (`HasBlochFibreSymbol₂Along`): the charts
of the tower are affine over the charts of the bonds of the levels
(`towerBondChart_isAffineIntOver`,
`BondLocalMapStencil.hasBlochFibreSymbol₂Along_of_isStencilOf`). -/
theorem exists_hasBlochFibreSymbol₂Along_of_isStencilOf {E E' W₀ W' : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [AddCommGroup E'] [Module ℂ E'] [FiniteDimensional ℂ E']
    [NormedAddCommGroup W₀] [NormedSpace ℝ W₀] [AddCommGroup W'] [Module ℂ W'] (n j : ℕ)
    (hj : j ≤ n + 1) {σ : BondLocalMapStencil (Fin 4 × Unit) E W₀} (hσ : σ.IsRegular 2)
    {F : ∀ m, (Fin 4 × Site (P.levelSize n m 0) → E) →
      PiLp 2 (fun _ : Fin 4 × Site (P.levelSize n m j) ↦ W₀)}
    (hF : ∀ m, σ.IsStencilOf ((L ^ j : ℕ) : ℤ) (F m)) (eE : RealForm E E')
    (e₀' : RealForm W₀ W') :
    ∃ f : EuclideanSpace ℝ (Fin 4) →
        (Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - 0))) → E') →ₗ[ℂ]
          (Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - 0))) → E') →ₗ[ℂ]
            (Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - j))) → W'),
      HasBlochFibreSymbol₂Along Filter.atTop (fun m ↦ P.towerBondChart n m 0 (Nat.zero_le _))
        (fun m ↦ P.towerBondChart n m j hj)
        (fun m ↦ complexFDeriv₂ (RealForm.pi fun _ : Fin 4 × Site (P.levelSize n m 0) ↦ eE)
          (RealForm.piLp (fun _ : Fin 4 × Site (P.levelSize n m j) ↦ e₀') 2) (F m)) f :=
  ⟨_, BondLocalMapStencil.hasBlochFibreSymbol₂Along_of_isStencilOf hσ
    (P.tendsto_chainScales_cellNum n (n + 1))
    (fun m ↦ P.pow_mul_cellNum_eq_levelSize n m 0 (Nat.zero_le _))
    (fun m ↦ P.towerBondChart_isAffineIntOver n m j hj)
    (fun m ↦ P.towerBondChart_isAffineIntOver n m 0 (Nat.zero_le _)) (.of_forall hF) eE e₀'⟩

end ZeroCouplingSetting

end CoreLean.WilsonLoop
