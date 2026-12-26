module

public import CoreLean.WilsonLoop.Core.CurrentOffsets
public import CoreLean.WilsonLoop.Core.LandauCriticalityMap
public import CoreLean.WilsonLoop.Core.TowerChartAffine

/-!
# The current is a bond-local map

Supplement `S-sec:symbols` ("Symbols"), `S-lem:top-taylor` (i); Core `def:current`,
`eq:current`, `lem:current-plaquettes`, `lem:current-expansion`.  The current `J(U) = D^*_U F(U)`
of a configuration, with the curvature `F(U)_{μν}(x) = π Im U(∂p_{μν}(x))` at the spacing `1`,
reads at the bond `(μ, x)` the values of `U` on the bonds of the plaquettes through `(μ, x)` and on
the bonds along which `D^*_U` transports: on every torus it is one formula of the values at the
offsets in `{-1, 0, 1}^4` (`current_apply_eq_offsetCurrent`, `dependsOn_offsetCurrent`).  Along
`U = e^{iX}` the values are analytic functions of the field `X` at the same bonds, so the real
current `X ↦ π_𝔤 J(e^{iX})` is a bond-local map with one stencil for all the tori, the stencil of
the torus of side `3` (`BondLocalMapStencil.isStencilOf_one_ofTorus`), undecimated, analytic at `0`
and vanishing there (`exists_isStencilOf_current`).  On the tori of the chain this gives the
bilinear symbol of the second derivative at `0` of the current `J` of the criticality map
(`exists_hasBlochFibreSymbol₂Along_of_isStencilOf`).

## Main statements

* `exists_isStencilOf_current`: the real current along `e^{iX}` has one stencil for all the tori,
  analytic at `0` and vanishing there.
* `ZeroCouplingSetting.exists_isStencilOf_chainCurrentAt`: so does the current `J` of the
  criticality map on the tori of the chain.
* `ZeroCouplingSetting.exists_hasBlochFibreSymbol₂Along_chainCurrentAt`: `D²J(0)` has a bilinear
  symbol at the Bloch waves of the top lattice.

## References

* Supplement (`BALABAN_SUPPLEMENT.tex`) `S-sec:symbols` ("Symbols"), `S-lem:top-taylor` (i).
* Core (`BALABAN_CORE.tex`) `def:current`, `eq:current`, `lem:current-plaquettes`,
  `lem:current-expansion`.
-/

@[expose] public section

open Filter
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open _root_.CoreLean.GaugeGroup

/-! ### The stencil of the current -/

section Current

variable {N : ℕ} {G : GaugeGroup N} (hG : G.LieInput)

/-- **The current is a bond-local map** (Supplement `S-sec:symbols`, "Symbols"; Core `def:current`,
`eq:current`, `lem:current-plaquettes`, `lem:current-expansion`): there is a stencil
`σ` (`BondLocalMapStencil`), of class `C^ω` at `0` and vanishing there, such that on every torus
`(ℤ/k)^4` the real current `π_𝔤 J(e^{iX})` at the spacing `1` is, at the bond `(μ, x)`,
`C_μ((X(κ_j, x + w_j))_j)` (`BondLocalMapStencil.IsStencilOf`, undecimated).  The spacing is `1`,
as in the chain (`chainCurrentAt`); at the spacing `a` the current is `a⁻³` times this one
(`current_mul_spacing`).

The current at `(μ, x)` is `Σ_{ν ≠ μ} (D_{U,ν}^* F_{νμ})(x)`, with `F_{νμ}(y) = π Im U(∂p_{νμ}(y))`
(Core `lem:current-plaquettes`): it reads `U` on the plaquettes `p_{νμ}(x)` and `p_{νμ}(x - e_ν)`
and on the bond `(ν, x - e_ν)` only (`current_congr` on one torus): on every torus it is one
formula `offsetCurrent` of the values at the offsets in `{-1, 0, 1}^4`
(`current_apply_eq_offsetCurrent`, `dependsOn_offsetCurrent`).  Along `U = e^{iX}` these
values are `e^{iX}` at the same bonds, so the stencil is that of the torus of side `3`
(`BondLocalMapStencil.isStencilOf_one_ofTorus`); it is analytic at `0`
(`analyticAt_current_expField`, `BondLocalMapStencil.isRegular_ofTorus`) and the current of `1`
vanishes (`current_one`). -/
theorem exists_isStencilOf_current :
    ∃ σ : BondLocalMapStencil (Fin 4 × Unit) (LieSpace hG) (LieSpace hG), σ.IsRegular ⊤ ∧
      ∀ (k : ℕ) [NeZero k], σ.IsStencilOf 1 fun X : Fin 4 × Site k → LieSpace hG ↦
        LieSpace.projForm1L2 hG k (current 1 hG (expField hG 1 X).toConfig) := by
  -- on every torus the current is one formula of the values at the offsets
  have hF (k : ℕ) [NeZero k] (X : Fin 4 × Site k → LieSpace hG) (μ : Fin 4) (x : Site k) :
      (LieSpace.projForm1L2 hG k (current 1 hG (expField hG 1 X).toConfig)).ofLp (μ, x) =
        LieSpace.proj hG (offsetCurrent 1 hG
          (fun b ↦ (LieSpace.expChart (X (b.1, x + fun i ↦ (b.2 i : ZMod k))) :
            (Matrix (Fin N) (Fin N) ℂ)ˣ)) μ) := by
    rw [LieSpace.ofLp_projForm1L2_apply, current_apply_eq_offsetCurrent]
    simp only [GField.toConfig, expField_apply, Pi.one_apply, mul_one]
  have hG' (μ : Fin 4) : DependsOn (fun Z : Fin 4 × (Fin 4 → ℤ) → LieSpace hG ↦
      LieSpace.proj hG (offsetCurrent 1 hG
        (fun b ↦ (LieSpace.expChart (Z b) : (Matrix (Fin N) (Fin N) ℂ)ˣ)) μ))
      (offsetBox (Fin 4) 1) :=
    ((dependsOn_offsetCurrent 1 hG μ).precomp fun (_ : Fin 4 × (Fin 4 → ℤ)) (A : LieSpace hG) ↦
      (LieSpace.expChart A : (Matrix (Fin N) (Fin N) ℂ)ˣ)).comp (LieSpace.proj hG)
  refine ⟨BondLocalMapStencil.ofTorus (s := 2 * 1 + 1)
      fun X ↦ LieSpace.projForm1L2 hG _ (current 1 hG (expField hG 1 X).toConfig),
    BondLocalMapStencil.isRegular_ofTorus ?_ ?_, fun k _ ↦
      BondLocalMapStencil.isStencilOf_one_ofTorus hG' (fun X μ ↦ ?_) (hF k)⟩
  · exact (((LinearMap.toContinuousLinearMap (LieSpace.projForm1L2 hG (2 * 1 + 1))).analyticAt
      _).comp (analyticAt_current_expField 1 hG)).contDiffAt
  · rw [expField_zero, GField.toConfig_one, current_one, map_zero]
  · simpa only [zero_add] using hF _ X μ 0

end Current

/-! ### The current of the criticality map -/

namespace ZeroCouplingSetting

open scoped TowerAction

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}
  (P : ZeroCouplingSetting G L)

/-- The complexified Lie algebra `𝔤^c`, the values of the complex fields. -/
local notation "𝔤ᶜ" => G.lieCSubmodule G.lieInput_of_compactSpace

attribute [local instance] AddAction.prodSnd

/-- **The current of the criticality map is a bond-local map** (`exists_isStencilOf_current`): for
every step `n + 1` there is a stencil, of class `C^ω` at `0` and vanishing there, of the current
`J(X)` of `e^{iX}` (`chainCurrentAt`) on every torus of the chain. -/
theorem exists_isStencilOf_chainCurrentAt (n : ℕ) :
    ∃ σ : BondLocalMapStencil (Fin 4 × Unit) (LieSpace G.lieInput_of_compactSpace)
      (LieSpace G.lieInput_of_compactSpace),
      σ.IsRegular ⊤ ∧ ∀ m, σ.IsStencilOf 1 (P.chainCurrentAt n m) := by
  obtain ⟨σ, hσ, hJ⟩ := exists_isStencilOf_current G.lieInput_of_compactSpace
  exact ⟨σ, hσ, fun m ↦ hJ _⟩

/-- **The second derivative of the current has a bilinear symbol at the Bloch waves** (Supplement
`S-sec:symbols`, "Symbols"; `S-lem:top-taylor` (i)): for every step `n + 1`, there is `f(p)`,
bilinear from the values on a cell of the fine lattice to themselves, such that on the tori of the
chain the values on the cells of `D²J(0)~[ψ_{-q}u, ψ_q u']` have the symbol `f(p)[u, u']`
(`HasBlochFibreSymbol₂Along`): the current has one regular stencil
(`exists_isStencilOf_chainCurrentAt`), and the second derivatives of the maps of the tower with
one regular stencil have its bilinear symbol (`exists_hasBlochFibreSymbol₂Along_of_isStencilOf`). -/
theorem exists_hasBlochFibreSymbol₂Along_chainCurrentAt (n : ℕ) :
    ∃ f : EuclideanSpace ℝ (Fin 4) →
        (Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - 0))) → 𝔤ᶜ) →ₗ[ℂ]
          (Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - 0))) → 𝔤ᶜ) →ₗ[ℂ]
            (Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - 0))) → 𝔤ᶜ),
      HasBlochFibreSymbol₂Along atTop (fun m ↦ P.towerBondChart n m 0 (Nat.zero_le _))
        (fun m ↦ P.towerBondChart n m 0 (Nat.zero_le _))
        (fun m ↦ complexFDeriv₂
          (RealForm.pi fun _ : Fin 4 × Site (P.levelSize n m 0) ↦
            LieSpace.realForm G.lieInput_of_compactSpace)
          (RealForm.piLp (fun _ : Fin 4 × Site (P.levelSize n m 0) ↦
            LieSpace.realForm G.lieInput_of_compactSpace) 2) (P.chainCurrentAt n m)) f := by
  obtain ⟨σ, hσ, hJ⟩ := P.exists_isStencilOf_chainCurrentAt n
  exact P.exists_hasBlochFibreSymbol₂Along_of_isStencilOf n 0 (Nat.zero_le _) (hσ.of_le le_top)
    (fun m ↦ by simpa only [pow_zero, Nat.cast_one] using hJ m) _ _

end ZeroCouplingSetting

end CoreLean.WilsonLoop
