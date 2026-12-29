module

public import CoreLean.WilsonLoop.Core.CurrentBracketVertices
public import CoreLean.WilsonLoop.Core.FineBlochFamilies
public import CoreLean.WilsonLoop.Core.TowerStencilVertices

/-!
# The bracket with a free current is a Bloch vertex family

Supplement `S-prop:current-terms`: `S_U` "depends on the current only through `𝒩_U(J)` and
`𝐉 = ζ H₁ᵀ J`", so its operators `T(U, j)` are linear in an independent current `j`, and at
`U = 1` their vertices in `j` are the operators at the Bloch waves of the currents.  The basic one
is the pointwise bracket `c ↦ ½ ⁅c, ·⁆` on the `1`-forms (`LieSpace.halfLieL2`), through which
`𝒩_U(c) = ½ ⁅c, ·⁆ (D_U + 2 ι)` (`hessianDefect_eq`) depends on the current.  It is a bond-local
stencil with one shift, and hence a Bloch vertex family along the chain, for the charts of the
bonds of the fine lattice by the cells of the top lattice.  Being linear, it vanishes at `c = 0`.

## Main definitions

* `LieSpace.halfAdL hG`: `X ↦ ½ ⁅X, ·⁆` as a continuous linear map.
* `bondBracketCoeff`: the coefficients of the stencil `c ↦ ½ ⁅c, ·⁆`.
* `ZeroCouplingSetting.bondBracketSymbols`: its symbols on the cells of the top lattice.

## Main statements

* `isBondLocalStencil_halfLieL2`.
* `ZeroCouplingSetting.isBondBondFamily_halfLieL2`.

## References

* Supplement (`BALABAN_SUPPLEMENT.tex`) `S-prop:current-terms`, `S-eq:hessian-defect`,
  `S-sec:symbols` ("Symbols"), `S-eq:vertex-symbols`.
-/

@[expose] public section

open Filter Representation

noncomputable section

namespace CoreLean

namespace GaugeGroup.LieSpace

variable {N : ℕ} {G : GaugeGroup N} (hG : G.LieInput)

/-- **Half the bracket** `X ↦ ½ ⁅X, ·⁆` of `𝔤`, as a continuous linear map: the value at a bond of
the pointwise bracket `LieSpace.halfLieL2`. -/
def halfAdL : LieSpace hG →L[ℝ] LieSpace hG →L[ℝ] LieSpace hG :=
  LinearMap.toContinuousLinearMap (LinearMap.toContinuousLinearMap.toLinearMap ∘ₗ
    ((2 : ℝ)⁻¹ • (LieAlgebra.ad ℝ (LieSpace hG) : LieSpace hG →ₗ[ℝ] Module.End ℝ (LieSpace hG))))

@[simp]
theorem halfAdL_apply_apply (X Y : LieSpace hG) : halfAdL hG X Y = (2 : ℝ)⁻¹ • ⁅X, Y⁆ :=
  rfl

end GaugeGroup.LieSpace

namespace WilsonLoop

open GaugeGroup

attribute [local instance] AddAction.prodSnd

variable {N : ℕ} {G : GaugeGroup N} (hG : G.LieInput)

/-! ### The stencil -/

/-- **The coefficients of `c ↦ ½ ⁅c, ·⁆`** as a bond-local stencil: `½ ⁅β_μ, ·⁆` from the component
`μ` to itself, read at the slots `β_ρ = c_ρ(x)`, with the one shift `0`. -/
def bondBracketCoeff (_ : Unit) (d' d : Fin 4 × Unit) (β : Fin 4 → LieSpace hG) :
    LieSpace hG →L[ℝ] LieSpace hG :=
  if d = d' then LieSpace.halfAdL hG (β d'.1) else 0

theorem contDiffAt_bondBracketCoeff {k : WithTop ℕ∞} (r : Unit) (d' d : Fin 4 × Unit) :
    ContDiffAt ℝ k (bondBracketCoeff hG r d' d) 0 := by
  unfold bondBracketCoeff
  split_ifs
  · exact ((LieSpace.halfAdL hG).contDiff.comp
      (ContinuousLinearMap.proj (R := ℝ)
      (φ := fun _ : Fin 4 ↦ LieSpace hG) d'.1).contDiff).contDiffAt
  · exact contDiffAt_const

/-- **The bracket with a current is a bond-local stencil**: `(½ ⁅c, A⁆)_μ(x) = ½ ⁅c_μ(x), A_μ(x)⁆`,
with the one shift `0`. -/
theorem isBondLocalStencil_halfLieL2 (K : ℕ) [NeZero K] :
    IsBondLocalStencil ((AddAction.FundamentalChart.self (Site K)).prodSnd (Fin 4))
      ((AddAction.FundamentalChart.self (Site K)).prodSnd (Fin 4)) (fun _ ↦ 0) id 0
      (bondBracketCoeff hG)
      (fun c ↦ LieSpace.halfLieL2 hG (Fin 4 × Site K) (WithLp.toLp 2 c)) := by
  rintro c f x ⟨μ, ⟨⟩⟩
  simp only [AddAction.FundamentalChart.prodSnd_equiv_apply,
    AddAction.FundamentalChart.self_equiv_apply, Fintype.sum_unique, bondBracketCoeff,
    LieSpace.ofLp_halfLieL2_apply_apply, Pi.zero_apply, Int.cast_zero, id]
  rw [Finset.sum_eq_single (μ, ()) (fun d _ h ↦ by simp [h]) (by simp)]
  simp [← Pi.zero_def]

/-- **The bracket with a current is covariant** under the translations of the bonds, through any
homomorphism `φ` to the sites: `½ ⁅τ_g c, ·⁆ = τ_g ½ ⁅c, ·⁆ τ_g⁻¹`. -/
theorem isCovariantNear_halfLieL2 {n : ℕ} [NeZero n] {H : Type*} [AddCommGroup H]
    (φ : H →+ Site n) :
    letI := bondAddAction φ
    (translation ℝ (LieSpace hG) H (Fin 4 × Site n)).IsCovariantNear (bondTranslationRep φ hG)
      (bondTranslationRep φ hG)
      (fun c ↦ LieSpace.halfLieL2 hG (Fin 4 × Site n) (WithLp.toLp 2 c)) 0 := by
  let := bondAddAction φ
  refine fun g ↦ .of_forall fun c ↦ eq_linHom_apply_iff.2 <| LinearMap.ext fun f ↦ ?_
  ext b : 1
  rfl

/-! ### The Bloch vertex family of the chain -/

namespace ZeroCouplingSetting

open scoped TowerAction LinearMap.ModuleTopology

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}
  (P : ZeroCouplingSetting G L)

local notation "h𝔤" => G.lieInput_of_compactSpace
local notation "𝔤ᶜ" => G.lieCSubmodule h𝔤

/-- The offsets of the bonds of a cell of the top lattice on the fine lattice. -/
local notation "bondOffset" n:max =>
  fun (b : Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - 0)))) (μ : Fin 4) ↦
    blockOffset (L ^ (n + 1 - 0)) (Prod.snd b μ)

/-- The directions of the bonds of a cell of the top lattice, as components of the fields. -/
local notation "bondComp" n:max =>
  fun (b : Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - 0)))) ↦ (Prod.fst b, ())

variable (G L) in
/-- **The symbols of `c ↦ ½ ⁅c, ·⁆`** on the cells of the top lattice (Supplement
`S-eq:vertex-symbols`): `0` at `c = 0`, and the symbols `stencilBlochSymbol`,
`stencilBlochSymbol₂` of the stencil `bondBracketCoeff` at the Bloch waves. -/
def bondBracketSymbols (n : ℕ) :
    BlochVertexSymbols (Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - 0)))) 𝔤ᶜ
      (Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - 0)))) 𝔤ᶜ
      (Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - 0)))) 𝔤ᶜ :=
  let R := stencilReading (V' := 𝔤ᶜ) (L ^ (n + 1 - 0)) (bondOffset n) (bondComp n) (bondOffset n)
    (fun _ : Unit ↦ 0)
  let S := stencilSlots (E' := 𝔤ᶜ) (L ^ (n + 1 - 0)) (bondOffset n) (bondComp n) (bondOffset n)
    (id : Fin 4 → Fin 4) 0
  { f₀ := 0
    g₁ := stencilBlochSymbol (LieSpace.realForm h𝔤) (LieSpace.realForm h𝔤) (LieSpace.realForm h𝔤)
      (bondComp n) (bondBracketCoeff h𝔤) R S 1
    g₁' := stencilBlochSymbol (LieSpace.realForm h𝔤) (LieSpace.realForm h𝔤) (LieSpace.realForm h𝔤)
      (bondComp n) (bondBracketCoeff h𝔤) R S (-1)
    g₁₀ := fun p' ↦ stencilBlochSymbol (LieSpace.realForm h𝔤) (LieSpace.realForm h𝔤)
      (LieSpace.realForm h𝔤) (bondComp n) (bondBracketCoeff h𝔤) R S 0 p' 0
    g₂ := stencilBlochSymbol₂ (LieSpace.realForm h𝔤) (LieSpace.realForm h𝔤)
      (LieSpace.realForm h𝔤) (bondComp n) (bondBracketCoeff h𝔤) R S }

/-- **The bracket with a free current of the fine lattice is a Bloch vertex family** (Supplement
`S-prop:current-terms`, `S-sec:symbols`, "Symbols", `S-eq:vertex-symbols`): along the chain for
the step `n + 1`, the family `c ↦ ½ ⁅c, ·⁆` of operators on the `1`-forms of the fine lattice, in
the fields `c` of its bonds, read in the charts of the bonds by the cells of `T^{(n+1)}`, with the
symbols `bondBracketSymbols`.  It is a bond-local stencil (`isBondLocalStencil_halfLieL2`). -/
theorem isBondBondFamily_halfLieL2 (n : ℕ) :
    P.IsBondBondFamily n
      (fun m c ↦ LieSpace.halfLieL2 h𝔤 (Fin 4 × Site (P.levelSize n m 0)) (WithLp.toLp 2 c))
      (bondBracketSymbols G L n) where
  isComplexification_left m := P.isComplexification_levelBondRep n m (.id _) 0
  isComplexification_right m := P.isComplexification_levelBondRep n m (.id _) 0
  isCovariantNear := .of_forall fun m _ ↦ isCovariantNear_halfLieL2 h𝔤 (P.towerTranslationHom n m 0)
  contDiffAt := .of_forall fun m _ ↦
    (isBondLocalStencil_halfLieL2 h𝔤 _).contDiffAt fun r d' d ↦
      contDiffAt_bondBracketCoeff h𝔤 r d' d
  symbol_zero := (IsTorusSymbolAlong.const {0} 0).congr
    (fun m _ _ ↦ by
      beta_reduce
      rw [WithLp.toLp_zero, map_zero, ContinuousLinearMap.toLinearMap_zero, map_zero,
        blochFibre_zero])
    fun _ _ ↦ rfl
  isComplexification_field _ := RealForm.isComplexification_translation _ _ _
  hasBlochVertexSymbols :=
    (hasStencilBlochVertexFibresAlong_of_isBondLocalStencil
      (P.tendsto_chainScales_cellNum n (n + 1))
      (fun m ↦ P.pow_mul_cellNum_eq_levelSize n m 0 (Nat.zero_le _))
      (fun m ↦ (P.towerChart_isAffineIntChart n m 0 (Nat.zero_le _)).prodSnd_isAffineIntOver _)
      (fun m ↦ (P.towerChart_isAffineIntChart n m 0 (Nat.zero_le _)).prodSnd_isAffineIntOver _)
      (fun m ↦ (P.towerChart_isAffineIntChart n m 0 (Nat.zero_le _)).prodSnd_isAffineIntOver _)
      (fun r d' d ↦ contDiffAt_bondBracketCoeff h𝔤 r d' d)
      (.of_forall fun _ _ ↦ isBondLocalStencil_halfLieL2 h𝔤 _) _ _ _).hasBlochVertexSymbolsAlong

end ZeroCouplingSetting

end WilsonLoop

end CoreLean
