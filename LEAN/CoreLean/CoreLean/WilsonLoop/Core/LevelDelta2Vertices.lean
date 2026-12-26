module

public import CoreLean.WilsonLoop.Core.BlochVertexFieldMap
public import CoreLean.WilsonLoop.Core.CurrentFieldMap
public import CoreLean.WilsonLoop.Core.FibreSymbolPointwise
public import CoreLean.WilsonLoop.Core.LandauMap
public import CoreLean.WilsonLoop.Core.LevelDelta2Current
public import CoreLean.WilsonLoop.Core.LevelFineReading
public import CoreLean.WilsonLoop.Core.LevelMinimiserVertices
public import CoreLean.WilsonLoop.Core.LevelSecondOrderVertices
public import CoreLean.WilsonLoop.Core.TowerCurvatureSymbol
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Calculus.FDeriv.EquivariantApply
public import CoreLean.WilsonLoop.ForMathlib.LinearAlgebra.Complex.RealFormPiCompLeft
public import CoreLean.WilsonLoop.ForMathlib.LinearAlgebra.Complex.RealFormProd

/-!
# The vertices of the second correction `Δ^{(2)}(V, J(V))`

On the old sequence of a level `j`, the second correction at the pair `(V, J(V))` is
`Δ^{(2)}(V, J(V)) = S(V, w) + S(V, w)ᵀ` (Core `def:landau-operators`(iii)), where `S(V, w)` is the
second-order part of the averages paired with the field `w(V) = H(V)ᵀ J(V)` on the bonds of the
level.  At `V = e^{iz}` this is the family of the pairs `(z, Rᵀ w(z))` of
`Core/LevelSecondOrderVertices.lean` read along the map of the fields
`Φ(z) = (z, Rᵀ w(z)) = ι₁ z + K(A(z) J(z))` (`levelDelta2PairField`), with `A(z) = H(e^{iz})ᵀ`,
`J` the current and `K = a₀⁻³ ι₂ Rᵀ` (`levelDelta2PairInr`).  The rule for maps of the fields
(`IsBlochVertexFamilyAlong.comp_fieldMap`) then gives the vertices of `Δ^{(2)}`, from

* the fibre symbol of `DΦ(0) = ι₁ + K H(1)ᵀ 𝐇(1)`, continuous and periodic;
* the bilinear symbol of `D²Φ(0) = K D²(A · J)(0)` at the Bloch waves, by the rule for products
  (`HasBlochSymbol₂Along.clm_apply`), which needs the vertices of `A` at every pair of labels.

These come from the vertices of `H(V)` at every pair of labels (Supplement
`S-prop:current-terms`(d), "Regular factors"), those of a constrained minimiser of `G_π⁻¹`
(`HasFineBondBlochFibres.exists_isBlochFibreFamilyAlong_constrainedMinimiser`).

The same vertices have symbols at every pair of labels: the field `H(V)ᵀ J(V)` is a map of the
fields with symbols at every pair of labels
(`exists_isBlochFibreFieldMapAlong_adjoint_chainCurrentAt`,
`IsBlochFibreFieldMapAlong.clm_apply_family`), along which the family of the pairs is read
(`IsBlochFieldMapOn.fieldPair`, `IsBlochVertexFamilyOn.comp_isBlochFieldMapOn`).  These stronger
families are the ones the inverse of the fine Green operator needs (`Core/LevelGreenVertices.lean`).

## Main definitions

* `ZeroCouplingSetting.levelDelta2PairField`: the pair field `Φ(z) = (z, Rᵀ w(z))`.
* `ZeroCouplingSetting.levelDelta2PairInr`: its second factor `K = a₀⁻³ ι₂ Rᵀ`.
* `ZeroCouplingSetting.levelMinimiserCurrentAt`: the field `(H(V) R)ᵀ J(V)`, the current at the
  spacing `1`.

## Main statements

* `ZeroCouplingSetting.eventually_exists_isBlochVertexFamilyOn_bareLevelMinimiserAt`: the vertices
  of `H(V)` at every pair of labels.
* `ZeroCouplingSetting.bareMapFamily_levelDelta2At`: `Δ^{(2)} = S(V, w) + S(V, w)ᵀ` along `Φ`.
* `ZeroCouplingSetting.exists_hasFibreSymbol_fderiv_levelDelta2PairField`,
  `ZeroCouplingSetting.exists_hasBlochSymbol₂Along_levelDelta2PairField`: the symbols of the first
  and second derivatives of `Φ` at `0`.
* `ZeroCouplingSetting.eventually_hasFineBondBlochFamily_bareLevelDelta2`: the vertices of
  `Δ^{(2)}(V, J(V))`; `ZeroCouplingSetting.eventually_hasFineBondBlochFamily_bareLevelDelta2pi`:
  those of `Δ^{(2)}_π = 𝒫ᵀ Δ^{(2)} 𝒫`.
* `ZeroCouplingSetting.exists_isBlochFibreFieldMapAlong_adjoint_chainCurrentAt`: the field
  `H(V)ᵀ J(V)` is a map of the fields with symbols at every pair of labels, for every family `H(V)`
  with such symbols.
* `ZeroCouplingSetting.eventually_hasFineBondBlochFibres_bareLevelDelta2`,
  `ZeroCouplingSetting.eventually_hasFineBondBlochFibres_bareLevelDelta2pi`: the vertices of
  `Δ^{(2)}` and `Δ^{(2)}_π` with symbols at every pair of labels.

## References

Core `def:landau-operators`(ii), (iii), `thm:landau-operators`(i).  Supplement `S-sec:symbols`,
`S-prop:current-terms`(d), `S-eq:vertex-symbols`, `S-lem:top-taylor`(i), (ii).
-/

@[expose] public section

open Filter Representation AddAction
open scoped Topology RealInnerProductSpace LinearMap.ModuleTopology

noncomputable section

namespace CoreLean.WilsonLoop

namespace ZeroCouplingSetting

open GaugeGroup GaugeGroup.LieSpace Lattices PairConcrete SequenceAverages SequenceIndex
  SequenceOperators WalkLocal
open scoped TowerAction LevelAction

attribute [local instance] AddAction.prodSnd

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}
  (P : ZeroCouplingSetting G L)

local notation "h𝔤" => G.lieInput_of_compactSpace
local notation "𝔤ᵣ" => LieSpace.realForm h𝔤
local notation "𝔤ᶜ" => G.lieCSubmodule h𝔤
local notation "cellForm " D:max => RealForm.piLp (fun _ : D ↦ 𝔤ᵣ) 2
local notation "fieldForm " D:max => RealForm.pi fun _ : D ↦ 𝔤ᵣ

/-- **The vertices of `H(V)` at every pair of labels** (Supplement `S-prop:current-terms`(d),
"Regular factors"; `S-lem:top-taylor`(ii); `S-sec:symbols`, "Symbols": "inverses ... are taken
fibrewise"; `S-eq:vertex-symbols`; Core `def:landau-operators`(ii), `thm:landau-operators`(i)):
in the regime, for every level `j`, the constrained minimiser `H(V)` of the pair `(V, J(V))`, read
at `V = e^{iz}` (`bareMapFamily`), is a Bloch vertex family on the reading of every pair of labels
(`IsBlochVertexFamilyOn` on `Set.univ`): its values at `0` and its vertices at the Bloch waves have
symbols continuous at every momentum.  `H` is a regular factor of the Supplement: it is built from
`G_π⁻¹ = Δ_𝖺 - Δ'_π` and the average `Q` by fibrewise inverses whose symbols at `V = 1` are
invertible at every momentum (`Δ'_π(1) = 0`, as `J(1) = 0`).

`S-prop:current-terms`(d) lists `H` and `∂H(1)[A₁]` among the regular factors, and
`S-lem:top-taylor`(ii) gives `H` holomorphic along `U(τ)`, with kernel bounds on the coefficients
of order `≤ 2`.  The vertices in every Bloch direction and of order `2` asked for here go beyond the
list in (d) by the same holomorphy argument.  Here `H` is the constrained minimiser of `G_π⁻¹`,
whose vertices have symbols at every pair of labels and which is the Landau operator at `V = 1`
(`eventually_hasFineBondBlochFibres_bareLevelGpiInverse`,
`HasFineBondBlochFibres.exists_isBlochFibreFamilyAlong_constrainedMinimiser`). -/
theorem eventually_exists_isBlochVertexFamilyOn_bareLevelMinimiserAt [ConnectedSpace G.carrier] :
    ∀ᶠ P in regime G L, ∀ n j : ℕ, ∀ hj : j ≤ n,
      ∃ s : BlochVertexSymbols (Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - 0)))) 𝔤ᶜ
          (Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - j)))) 𝔤ᶜ
          (Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - 0)))) 𝔤ᶜ,
        IsBlochVertexFamilyOn (fun _ ↦ Set.univ) (fun _ _ _ ↦ True) atTop
          (fun m ↦ P.levelBondChart n m j hj) (fun m ↦ P.towerBondChart n m 0 (Nat.zero_le _))
          (fun m ↦ P.towerBondChart n m 0 (Nat.zero_le _))
          (fun m ↦ cellForm (Fin 4 × Site (P.levelFineSize n m j)))
          (fun m ↦ cellForm (Fin 4 × Site (P.levelSize n m 0)))
          (fun m ↦ fieldForm (Fin 4 × Site (P.levelSize n m 0)))
          (fun m ↦ P.towerFieldRep n m 0) (fun m ↦ P.levelFineBondRep n m j)
          (fun m ↦ P.levelBondRep n m (.id _) 0)
          (fun m _ ↦ bareMapFamily h𝔤 (P.levelMinimiserAt n m j hj)) s := by
  filter_upwards [eventually_hasFineBondBlochFibres_bareLevelGpiInverse] with P h n j hj
  exact (h n j hj).exists_isBlochFibreFamilyAlong_constrainedMinimiser hj fun m ↦
    P.levelGpiInverseAt_one n m j hj

/-- The current `J(V)` of the fine lattice at its spacing `a₀`, at `V = e^{iz}`, is `a₀⁻³` times the
current at the spacing `1` (Core `eq:current`, `current_mul_spacing`). -/
theorem projForm1L2_current_expField (n m : ℕ)
    (z : Fin 4 × Site (P.levelSize n m 0) → LieSpace h𝔤) :
    projForm1L2 h𝔤 _ (current ((P.chainScales n m).spacing 0 : ℂ) h𝔤
      (expField h𝔤 1 z).toConfig) =
        ((P.chainScales n m).spacing 0 ^ 3)⁻¹ • P.chainCurrentAt n m z := by
  have h := current_mul_spacing (c := ((P.chainScales n m).spacing 0 : ℂ)) (a := 1) h𝔤
    (expField h𝔤 1 z).toConfig
  rw [mul_one] at h
  rw [chainCurrentAt, ← map_smul, h, ← Complex.coe_smul]
  push_cast
  rfl

/-- **The field `H(V)ᵀ J(V)` at `V = e^{iz}`** (Core `def:landau-operators`(iii)), the current at
the spacing `1`, read on the fine bonds: the transpose of `H(V) R`, with `R` the reading of a field
on the fine bonds at the initial sites of the bonds of the level (`levelFineReading`). -/
def levelMinimiserCurrentAt (n m j : ℕ) (hj : j ≤ n)
    (z : Fin 4 × Site (P.levelSize n m 0) → LieSpace G.lieInput_of_compactSpace) :
    LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelSize n m 0)) :=
  (P.levelMinimiserAt n m j hj (expField h𝔤 1 z).toConfig ∘ₗ
    P.levelFineReading n m j hj).adjoint (P.chainCurrentAt n m z)

/-- **`Δ^{(2)}(V, J(V))` as a value of the family of the pairs of fields** (Core
`def:landau-operators`(iii)), at `V = e^{iz}`: `a₀⁻³ (S + Sᵀ)` with `S = S(V, H(V)ᵀ J(V))`, the
current at the spacing `1`. -/
theorem bareMapFamily_levelDelta2At_eq_smul (n m j : ℕ) (hj : j ≤ n)
    (z : Fin 4 × Site (P.levelSize n m 0) → LieSpace G.lieInput_of_compactSpace) :
    bareMapFamily h𝔤 (P.levelDelta2At n m j hj) z =
      ((P.chainScales n m).spacing 0 ^ 3)⁻¹ •
        (P.levelSecondOrderFamily n m j hj
            (fun x ↦ (z x, (P.levelMinimiserCurrentAt n m j hj z).ofLp x)) +
          ContinuousLinearMap.adjoint (P.levelSecondOrderFamily n m j hj
            fun x ↦ (z x, (P.levelMinimiserCurrentAt n m j hj z).ofLp x))) := by
  rw [bareMapFamily, levelDelta2At, P.projForm1L2_current_expField, levelSecondCorrection,
    map_smul, map_smul, map_smul,
    ← smul_add, map_smul, map_add]
  refine congrArg _ ?_
  have h : LinearMap.toContinuousLinearMap (P.levelSecondOrderPairing n m j hj
      (expField h𝔤 1 z).toConfig ((P.levelMinimiserAt n m j hj (expField h𝔤 1 z).toConfig).adjoint
        (P.chainCurrentAt n m z))) =
      P.levelSecondOrderFamily n m j hj
        fun x ↦ (z x, (P.levelMinimiserCurrentAt n m j hj z).ofLp x) := by
    rw [toContinuousLinearMap_levelSecondOrderPairing_expField _ hj, levelMinimiserCurrentAt,
      LinearMap.adjoint_comp]
    rfl
  exact congrArg₂ (· + ·) h (congrArg ContinuousLinearMap.adjoint h)

section Field

variable {n m j : ℕ} (hj : j ≤ n)

variable (n m j) in
/-- **The pair field of `Δ^{(2)}(V, J(V))`** (Core `def:landau-operators`(iii)): at `V = e^{iz}`,
the pair `(z, Rᵀ w(z))` of the fine field `z` and the field `w(z) = H(V)ᵀ J(V)` on the bonds of the
level, the image of the current of `V` under the transpose of the operator `H` of the pair
`(V, J(V))`, extended by zero to the fine bonds (`Rᵀ`, the transpose of `levelFineReading`). -/
def levelDelta2PairField (z : Fin 4 × Site (P.levelSize n m 0) → LieSpace h𝔤) :
    Fin 4 × Site (P.levelSize n m 0) → LieSpace h𝔤 × LieSpace h𝔤 :=
  fun x ↦ (z x, ((P.levelFineReading n m j hj).adjoint
    ((P.levelMinimiserAt n m j hj (expField h𝔤 1 z).toConfig).adjoint
      (projForm1L2 h𝔤 _ (current ((P.chainScales n m).spacing 0 : ℂ) h𝔤
        (expField h𝔤 1 z).toConfig)))).ofLp x)

/-- **`Δ^{(2)}(V, J(V)) = S(V, w) + S(V, w)ᵀ`** at `V = e^{iz}` and the pair field `(z, Rᵀ w(z))`
(`levelDelta2PairField`). -/
theorem bareMapFamily_levelDelta2At (z : Fin 4 × Site (P.levelSize n m 0) → LieSpace h𝔤) :
    bareMapFamily h𝔤 (P.levelDelta2At n m j hj) z =
      P.levelSecondOrderFamily n m j hj (P.levelDelta2PairField n m j hj z) +
        ContinuousLinearMap.adjoint
          (P.levelSecondOrderFamily n m j hj (P.levelDelta2PairField n m j hj z)) := by
  unfold levelDelta2PairField
  rw [← toContinuousLinearMap_levelSecondOrderPairing_expField _ hj, bareMapFamily,
    levelDelta2At, levelSecondCorrection, map_add]
  rfl

/-- **The pair field is `ι₁ z + a₀⁻³ ι₂ Rᵀ (H(e^{iz})ᵀ J(z))`**, with `J` the current at the spacing
`1` (`chainCurrentAt`), `ι₁`, `ι₂` the inclusions of the factors, and `a₀` the fine spacing: the
current at the spacing `a₀` is `a₀⁻³` times that at `1` (`current_mul_spacing`). -/
theorem levelDelta2PairField_eq (z : Fin 4 × Site (P.levelSize n m 0) → LieSpace h𝔤) :
    P.levelDelta2PairField n m j hj z =
      LinearMap.compLeft (LinearMap.inl ℝ (LieSpace h𝔤) (LieSpace h𝔤)) _ z +
        ((P.chainScales n m).spacing 0 ^ 3)⁻¹ •
          LinearMap.compLeft (LinearMap.inr ℝ (LieSpace h𝔤) (LieSpace h𝔤)) _
            ((P.levelFineReading n m j hj).adjoint (ContinuousLinearMap.adjoint
              (bareMapFamily h𝔤 (P.levelMinimiserAt n m j hj) z)
                (P.chainCurrentAt n m z))).ofLp := by
  have hc := P.projForm1L2_current_expField n m z
  funext x
  simp only [levelDelta2PairField, hc, map_smul, bareMapFamily, Pi.add_apply]
  refine Prod.ext ?_ ?_
  · simp only [LinearMap.compLeft_apply, LinearMap.coe_inl, Function.comp_apply, Pi.smul_apply,
      LinearMap.coe_inr, Prod.smul_mk, smul_zero, Prod.mk_add_mk, add_zero]
  · simp only [PiLp.smul_apply, LinearMap.compLeft_apply, LinearMap.coe_inl, Function.comp_apply,
      Pi.smul_apply, LinearMap.coe_inr, Prod.smul_mk, smul_zero, Prod.mk_add_mk, zero_add]
    rfl

variable (n m j) in
/-- **The second factor of the pair field**, `K w = a₀⁻³ ι₂ Rᵀ w`: a field `w` on the bonds of the
level is extended by zero to the fine bonds (the transpose of the reading `R`, `levelFineReading`),
scaled by the inverse cube of the fine spacing `a₀` and put in the second factor. -/
def levelDelta2PairInr :
    LieSpace.L2 h𝔤 (Fin 4 × Site (P.levelFineSize n m j)) →L[ℝ]
      (Fin 4 × Site (P.levelSize n m 0) → LieSpace h𝔤 × LieSpace h𝔤) :=
  ((P.chainScales n m).spacing 0 ^ 3)⁻¹ • LinearMap.toContinuousLinearMap
    (LinearMap.compLeft (LinearMap.inr ℝ (LieSpace h𝔤) (LieSpace h𝔤)) _ ∘ₗ
      (WithLp.linearEquiv 2 ℝ _).toLinearMap ∘ₗ (P.levelFineReading n m j hj).adjoint)

/-- `K w = a₀⁻³ ι₂ (Rᵀ w)`, pointwise. -/
@[simp]
theorem levelDelta2PairInr_apply (w : LieSpace.L2 h𝔤 (Fin 4 × Site (P.levelFineSize n m j))) :
    P.levelDelta2PairInr n m j hj w = ((P.chainScales n m).spacing 0 ^ 3)⁻¹ •
      LinearMap.compLeft (LinearMap.inr ℝ (LieSpace h𝔤) (LieSpace h𝔤)) _
        ((P.levelFineReading n m j hj).adjoint w).ofLp :=
  rfl

/-- **`K = a₀⁻³ ι₂ Rᵀ` commutes with the translations of the tower**: the extension by zero `Rᵀ`
does (`isIntertwiningMap_levelFineReading`, the translations being unitary), and so does the
pointwise inclusion `ι₂` (`Representation.isIntertwiningMap_translation_compLeft`). -/
theorem isIntertwiningMap_levelDelta2PairInr :
    (P.levelFineBondRep n m j).IsIntertwiningMap
      (Representation.translation ℝ (LieSpace h𝔤 × LieSpace h𝔤)
        (Site ((P.chainScales n m).cellNum (n + 1))) (Fin 4 × Site (P.levelSize n m 0)))
      (P.levelDelta2PairInr n m j hj : _ →ₗ[ℝ] _) := by
  have hR := (P.isIntertwiningMap_levelFineReading (m := m) hj).adjoint
    (P.isUnitary_levelBondRep n m _ 0) isUnitary_bondTranslationRep
  have hL : (P.levelBondRep n m (.id _) 0).IsIntertwiningMap (P.towerFieldRep n m 0)
      (WithLp.linearEquiv 2 ℝ (Fin 4 × Site (P.levelSize n m 0) → LieSpace h𝔤)).toLinearMap :=
    ⟨fun _ _ ↦ rfl⟩
  unfold levelDelta2PairInr
  exact ((Representation.isIntertwiningMap_translation_compLeft
    (LinearMap.inr ℝ (LieSpace h𝔤) (LieSpace h𝔤))).comp (hL.comp hR)).smul _

/-- **The pair field as `ι₁ + K(A · J)`** (`levelDelta2PairField_eq`), with the continuous linear
maps `ι₁` and `K = a₀⁻³ ι₂ Rᵀ` (`levelDelta2PairInr`) and the family `A(z) = H(e^{iz})ᵀ`. -/
theorem levelDelta2PairField_eq_add :
    P.levelDelta2PairField n m j hj = fun z ↦
      LinearMap.toContinuousLinearMap
          (LinearMap.compLeft (LinearMap.inl ℝ (LieSpace h𝔤) (LieSpace h𝔤)) _) z +
        P.levelDelta2PairInr n m j hj
          (ContinuousLinearMap.adjoint (bareMapFamily h𝔤 (P.levelMinimiserAt n m j hj) z)
            (P.chainCurrentAt n m z)) :=
  funext fun z ↦ P.levelDelta2PairField_eq hj z

/-- **The pair field vanishes at `0`**: `J(0) = 0`. -/
@[simp]
theorem levelDelta2PairField_zero : P.levelDelta2PairField n m j hj 0 = 0 := by
  rw [levelDelta2PairField_eq_add]
  simp

/-- **The complex extension of `K = a₀⁻³ ι₂ Rᵀ`** is `a₀⁻³ ι₂ R̃ᵀ`, the complex extension of the
inclusion acting pointwise (`RealForm.pi_extendHom_compLeft`). -/
theorem extendHom_levelDelta2PairInr :
    (cellForm (Fin 4 × Site (P.levelFineSize n m j))).extendHom
        (RealForm.pi fun _ : Fin 4 × Site (P.levelSize n m 0) ↦ (𝔤ᵣ).prod 𝔤ᵣ)
        (P.levelDelta2PairInr n m j hj : _ →ₗ[ℝ] _) =
      ((((P.chainScales n m).spacing 0 ^ 3)⁻¹ : ℝ) : ℂ) •
        (LinearMap.compLeft (LinearMap.inr ℂ 𝔤ᶜ 𝔤ᶜ) _ ∘ₗ
          (cellForm (Fin 4 × Site (P.levelFineSize n m j))).extendHom
            (cellForm (Fin 4 × Site (P.levelSize n m 0)))
            (P.levelFineReading n m j hj).adjoint) := by
  unfold levelDelta2PairInr
  rw [ContinuousLinearMap.toLinearMap_smul, map_smul, LinearMap.coe_toContinuousLinearMap,
    RealForm.extendHom_comp _ (fieldForm (Fin 4 × Site (P.levelSize n m 0))),
    RealForm.pi_extendHom_compLeft, RealForm.extendHom_inr, RealForm.extendHom_pi_linearEquiv_comp]
  rfl

/-- **`K = a₀⁻³ ι₂ Rᵀ` has a constant fibre symbol** (Supplement `S-sec:symbols`, "Symbols"):
`a₀⁻³ ι₂ r^*`, from the constant symbol `r` of the reading (`hasFibreSymbol_levelFineReading`); the
fine spacing `a₀` does not depend on the torus (`chainScales_spacing_eq`). -/
theorem hasFibreSymbol_extendHom_levelDelta2PairInr :
    HasFibreSymbol atTop (fun m ↦ P.levelBondChart n m j hj)
      (fun m ↦ P.towerBondChart n m 0 (Nat.zero_le _))
      (fun m ↦ (cellForm (Fin 4 × Site (P.levelFineSize n m j))).extendHom
        (RealForm.pi fun _ : Fin 4 × Site (P.levelSize n m 0) ↦ (𝔤ᵣ).prod 𝔤ᵣ)
        (P.levelDelta2PairInr n m j hj : _ →ₗ[ℝ] _))
      fun _ ↦ ((((P.chainScales n 0).spacing 0 ^ 3)⁻¹ : ℝ) : ℂ) •
        (LinearMap.compLeft (LinearMap.inr ℂ 𝔤ᶜ 𝔤ᶜ) _ ∘ₗ
          (cellForm (Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - 0))))).adjoint
            (cellForm (Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - j)))))
            (LinearMap.funLeft ℂ 𝔤ᶜ (P.levelFineOffset hj))) := by
  have h₀ (m : ℕ) := isComplexification_bondTranslationRep
    ((P.towerTranslationHom n m 0).comp (AddMonoidHom.id _)) h𝔤
  have h₁ (m : ℕ) := isComplexification_bondTranslationRep (P.levelFineSiteHom n m j) h𝔤
  have hR := (P.hasFibreSymbol_levelFineReading hj).adjoint _ _
    (.of_forall fun m ↦ (h₀ m).isIntertwiningMap_extendHom (h₁ m)
      (P.isIntertwiningMap_levelFineReading (m := m) hj))
  have hRi (m : ℕ) := (h₁ m).isIntertwiningMap_extendHom (h₀ m)
    ((P.isIntertwiningMap_levelFineReading (m := m) hj).adjoint
      (P.isUnitary_levelBondRep n m _ 0) isUnitary_bondTranslationRep)
  refine ((hR.comp (.compLeft _ _ _) (.of_forall hRi)).smul _).congr (.of_forall fun m ↦ ?_)
  rw [P.extendHom_levelDelta2PairInr hj, P.chainScales_spacing_eq n m 0 0]

section Derivatives

/-- **The pair field is equivariant near `0`** under the translations of the tower, if the family
`A(z) = H(e^{iz})ᵀ` is covariant near `0` and continuous at `0`: the inclusions commute with the
translations, and so do `K = a₀⁻³ ι₂ Rᵀ` (`isIntertwiningMap_levelDelta2PairInr`) and the current
(`isEquivariantNear_chainCurrentAt`). -/
theorem isEquivariantNear_levelDelta2PairField
    (hA : (P.towerFieldRep n m 0).IsCovariantNear (P.levelBondRep n m (.id _) 0)
      (P.levelFineBondRep n m j)
      (fun z ↦ ContinuousLinearMap.adjoint (bareMapFamily h𝔤 (P.levelMinimiserAt n m j hj) z)) 0)
    (hc : ContinuousAt
      (fun z ↦ ContinuousLinearMap.adjoint (bareMapFamily h𝔤 (P.levelMinimiserAt n m j hj) z)) 0) :
    (P.towerFieldRep n m 0).IsEquivariantNear
      (Representation.translation ℝ (LieSpace h𝔤 × LieSpace h𝔤)
        (Site ((P.chainScales n m).cellNum (n + 1))) (Fin 4 × Site (P.levelSize n m 0)))
      (P.levelDelta2PairField n m j hj) 0 := by
  rw [levelDelta2PairField_eq_add]
  exact (Representation.isIntertwiningMap_translation_compLeft
    (LinearMap.inl ℝ (LieSpace h𝔤) (LieSpace h𝔤))).isEquivariantNear.add
    ((P.isIntertwiningMap_levelDelta2PairInr hj).isEquivariantNear.comp
      (hA.clm_apply (P.isEquivariantNear_chainCurrentAt 0))
      (hc.clm_apply (P.analyticAt_chainCurrentAt n m).continuousAt))

/-- **The pair field is of class `C²` at `0`** if the family `A(z) = H(e^{iz})ᵀ` is. -/
theorem contDiffAt_levelDelta2PairField
    (hd : ContDiffAt ℝ 2
      (fun z ↦ ContinuousLinearMap.adjoint (bareMapFamily h𝔤 (P.levelMinimiserAt n m j hj) z)) 0) :
    ContDiffAt ℝ 2 (P.levelDelta2PairField n m j hj) 0 := by
  rw [levelDelta2PairField_eq_add]
  exact (ContinuousLinearMap.contDiff _).contDiffAt.add
    ((ContinuousLinearMap.contDiff _).contDiffAt.comp _
      (hd.clm_apply (P.analyticAt_chainCurrentAt n m).contDiffAt))

/-- **The derivative of the pair field at `0`** is `ι₁ + K H(1)ᵀ 𝐇(1)`: `J(0) = 0`, so only the
derivative of the current, the Hessian `𝐇(1)` (`hasFDerivAt_chainCurrentAt`), enters, through
`A(0) = H(1)ᵀ` (`levelMinimiserAt_one`). -/
theorem fderiv_levelDelta2PairField
    (hd : DifferentiableAt ℝ
      (fun z ↦ ContinuousLinearMap.adjoint (bareMapFamily h𝔤 (P.levelMinimiserAt n m j hj) z)) 0) :
    fderiv ℝ (P.levelDelta2PairField n m j hj) 0 =
      LinearMap.toContinuousLinearMap
          (LinearMap.compLeft (LinearMap.inl ℝ (LieSpace h𝔤) (LieSpace h𝔤)) _) +
        (P.levelDelta2PairInr n m j hj).comp
          (LinearMap.toContinuousLinearMap ((P.levelMinimiserOne n m j hj).adjoint ∘ₗ
            levelHessian h𝔤 (1 : Config N (P.levelSize n m 0)) ∘ₗ
              (WithLp.linearEquiv 2 ℝ
                (Fin 4 × Site (P.levelSize n m 0) → LieSpace h𝔤)).symm.toLinearMap)) := by
  rw [levelDelta2PairField_eq_add]
  refine (((ContinuousLinearMap.hasFDerivAt _).add ((ContinuousLinearMap.hasFDerivAt _).comp 0
    (hd.hasFDerivAt.clm_apply (P.hasFDerivAt_chainCurrentAt n m)))).fderiv).trans ?_
  simp only [chainCurrentAt_zero, map_zero, add_zero, bareMapFamily_zero, levelMinimiserAt_one]
  rfl

/-- **The complex extension of the derivative of the pair field at `0`**
(`fderiv_levelDelta2PairField`): `ι₁ + K̃ H̃(1)ᵀ 𝐇̃(1)`, with the complex extension of the inclusion
acting pointwise (`RealForm.pi_extendHom_compLeft`). -/
theorem extendHom_fderiv_levelDelta2PairField
    (hd : DifferentiableAt ℝ
      (fun z ↦ ContinuousLinearMap.adjoint (bareMapFamily h𝔤 (P.levelMinimiserAt n m j hj) z)) 0) :
    (fieldForm (Fin 4 × Site (P.levelSize n m 0))).extendHom
        (RealForm.pi fun _ : Fin 4 × Site (P.levelSize n m 0) ↦ (𝔤ᵣ).prod 𝔤ᵣ)
        (fderiv ℝ (P.levelDelta2PairField n m j hj) 0 : _ →ₗ[ℝ] _) =
      LinearMap.compLeft (LinearMap.inl ℂ 𝔤ᶜ 𝔤ᶜ) _ +
        (cellForm (Fin 4 × Site (P.levelFineSize n m j))).extendHom
            (RealForm.pi fun _ : Fin 4 × Site (P.levelSize n m 0) ↦ (𝔤ᵣ).prod 𝔤ᵣ)
            (P.levelDelta2PairInr n m j hj : _ →ₗ[ℝ] _) ∘ₗ
          ((cellForm (Fin 4 × Site (P.levelSize n m 0))).extendHom
            (cellForm (Fin 4 × Site (P.levelFineSize n m j)))
            (P.levelMinimiserOne n m j hj).adjoint ∘ₗ
          (cellForm (Fin 4 × Site (P.levelSize n m 0))).extendHom
            (cellForm (Fin 4 × Site (P.levelSize n m 0)))
            (levelHessian h𝔤 (1 : Config N (P.levelSize n m 0)))) := by
  rw [P.fderiv_levelDelta2PairField hj hd, ContinuousLinearMap.toLinearMap_add, map_add,
    ContinuousLinearMap.toLinearMap_comp,
    RealForm.extendHom_comp _ (cellForm (Fin 4 × Site (P.levelFineSize n m j))),
    LinearMap.coe_toContinuousLinearMap, LinearMap.coe_toContinuousLinearMap,
    RealForm.pi_extendHom_compLeft, RealForm.extendHom_inl,
    RealForm.extendHom_comp _ (cellForm (Fin 4 × Site (P.levelSize n m 0))),
    ← RealForm.piLp_extendHom]

end Derivatives

/-- **The derivative of the pair field at `0` has a continuous periodic fibre symbol** (Supplement
`S-sec:symbols`, "Symbols"): `ι₁ + k h(p)^* 𝐡(p)`, from the constant symbol `k` of
`K = a₀⁻³ ι₂ Rᵀ` (`hasFibreSymbol_extendHom_levelDelta2PairInr`), the symbol `h(p)` of `H(1)`
(`exists_hasFibreSymbol_levelMinimiserOne`) and the symbol `𝐡(p)` of the Hessian `𝐇(1)`
(`hasFibreSymbol_levelHessian_one`). -/
theorem exists_hasFibreSymbol_fderiv_levelDelta2PairField
    (hd : ∀ᶠ m in atTop, DifferentiableAt ℝ
      (fun z ↦ ContinuousLinearMap.adjoint (bareMapFamily h𝔤 (P.levelMinimiserAt n m j hj) z)) 0) :
    ∃ t : EuclideanSpace ℝ (Fin 4) → (Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - 0))) → 𝔤ᶜ) →ₗ[ℂ]
        (Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - 0))) → 𝔤ᶜ × 𝔤ᶜ),
      HasFibreSymbol atTop (fun m ↦ P.towerBondChart n m 0 (Nat.zero_le _))
        (fun m ↦ P.towerBondChart n m 0 (Nat.zero_le _))
        (fun m ↦ (fieldForm (Fin 4 × Site (P.levelSize n m 0))).extendHom
          (RealForm.pi fun _ : Fin 4 × Site (P.levelSize n m 0) ↦ (𝔤ᵣ).prod 𝔤ᵣ)
          (fderiv ℝ (P.levelDelta2PairField n m j hj) 0 : _ →ₗ[ℝ] _)) t ∧
      Continuous t ∧ MomentumPeriodic t := by
  obtain ⟨h, hhc, hhp, hh⟩ := P.exists_hasFibreSymbol_levelMinimiserOne n j hj
  have hJ := P.hasFibreSymbol_levelHessian_one n
  have h₀ (m : ℕ) := isComplexification_bondTranslationRep
    ((P.towerTranslationHom n m 0).comp (AddMonoidHom.id _)) h𝔤
  have h₁ (m : ℕ) := isComplexification_bondTranslationRep (P.levelFineSiteHom n m j) h𝔤
  have hHi (m : ℕ) := P.isIntertwiningMap_levelMinimiserOne (m := m) hj
  have hA := hh.adjoint _ _
    (.of_forall fun m ↦ (h₁ m).isIntertwiningMap_extendHom (h₀ m) (hHi m))
  have hJi (m : ℕ) := (h₀ m).isIntertwiningMap_extendHom (h₀ m)
    (P.isIntertwiningMap_levelHessian_one (n := n) (m := m))
  have hAi (m : ℕ) := (h₀ m).isIntertwiningMap_extendHom (h₁ m)
    ((hHi m).adjoint isUnitary_bondTranslationRep (P.isUnitary_levelBondRep n m _ 0))
  have hX := (hJ.comp hA (.of_forall hJi)).comp (P.hasFibreSymbol_extendHom_levelDelta2PairInr hj)
    (.of_forall fun m ↦ (hAi m).comp (hJi m))
  have hY := (HasFibreSymbol.compLeft atTop (fun m ↦ P.towerBondChart n m 0 (Nat.zero_le _))
    (LinearMap.inl ℂ 𝔤ᶜ 𝔤ᶜ)).add hX
  refine ⟨_, hY.congr ?_, ?_, ?_⟩
  · filter_upwards [hd] with m hm
    rw [P.extendHom_fderiv_levelDelta2PairField hj hm]
  · exact continuous_const.add (continuous_const.linearMap_comp
      (((RealForm.continuous_adjoint _ _).comp hhc).linearMap_comp (P.continuous_hessianSymbol n)))
  · intro ℓ hℓ p
    simp only [hhp ℓ hℓ p, P.hessianSymbol_add_of_mem_cubicLattice n p hℓ]

open scoped LinearMap.ModuleTopology in
/-- **The second derivative of the pair field at `0` has a bilinear symbol at the Bloch waves**
(Supplement `S-sec:symbols`, "Symbols"; `S-lem:top-taylor` (i)), if the family `A(z) = H(e^{iz})ᵀ`
is a Bloch vertex family at every pair of labels: `D²(ι₁ + K(A · J))(0) = K D²(A · J)(0)`, and the
rule for products applies (`HasBlochSymbol₂Along.clm_apply`) with

* the fibre at the trivial character of `A(0) = H(1)ᵀ` (`exists_hasFibreSymbol_levelMinimiserOne`);
* the fibre symbols of the vertices of `A`, read at the plane wave of `q` for the Bloch wave of
  `-q`;
* the symbol of `DJ(0) = 𝐇(1)` (`hasFibreSymbol_levelHessian_one`) and the bilinear symbol of
  `D²J(0)` (`exists_hasBlochFibreSymbol₂Along_chainCurrentAt`);

then `K` has the constant fibre `k` (`hasFibreSymbol_extendHom_levelDelta2PairInr`). -/
theorem exists_hasBlochSymbol₂Along_levelDelta2PairField
    {s : BlochVertexSymbols (Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - 0)))) 𝔤ᶜ
      (Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - 0)))) 𝔤ᶜ (Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - j)))) 𝔤ᶜ}
    (hA : IsBlochVertexFamilyOn (fun _ ↦ Set.univ) (fun _ _ _ ↦ True) atTop
      (fun m ↦ P.towerBondChart n m 0 (Nat.zero_le _)) (fun m ↦ P.levelBondChart n m j hj)
      (fun m ↦ P.towerBondChart n m 0 (Nat.zero_le _))
      (fun m ↦ cellForm (Fin 4 × Site (P.levelSize n m 0)))
      (fun m ↦ cellForm (Fin 4 × Site (P.levelFineSize n m j)))
      (fun m ↦ fieldForm (Fin 4 × Site (P.levelSize n m 0)))
      (fun m ↦ P.towerFieldRep n m 0) (fun m ↦ P.levelBondRep n m (.id _) 0)
      (fun m ↦ P.levelFineBondRep n m j)
      (fun m _ z ↦ ContinuousLinearMap.adjoint (bareMapFamily h𝔤 (P.levelMinimiserAt n m j hj) z))
      s) :
    ∃ t₂ : EuclideanSpace ℝ (Fin 4) →
        (Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - 0))) → 𝔤ᶜ) →ₗ[ℂ]
          (Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - 0))) → 𝔤ᶜ) →ₗ[ℂ]
            (Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - 0))) → 𝔤ᶜ × 𝔤ᶜ),
      HasBlochSymbol₂Along atTop (fun m ↦ P.towerBondChart n m 0 (Nat.zero_le _))
        (fun m ↦ P.towerBondChart n m 0 (Nat.zero_le _))
        (fun m ↦ complexFDeriv₂ (fieldForm (Fin 4 × Site (P.levelSize n m 0)))
          (RealForm.pi fun _ : Fin 4 × Site (P.levelSize n m 0) ↦ (𝔤ᵣ).prod 𝔤ᵣ)
          (P.levelDelta2PairField n m j hj)) t₂ := by
  obtain ⟨j₂, hj₂⟩ := P.exists_hasBlochFibreSymbol₂Along_chainCurrentAt n
  replace hj₂ := hj₂.hasBlochSymbol₂Along
  obtain ⟨h, -, -, hh⟩ := P.exists_hasFibreSymbol_levelMinimiserOne n j hj
  have hj₁ := (P.hasFibreSymbol_levelHessian_one n).isTorusSymbolAlong_external
    (fun ℓ hℓ p ↦ P.hessianSymbol_add_of_mem_cubicLattice n p hℓ)
    (P.continuous_hessianSymbol n).continuousOn
  have hA₀ := (hh.adjoint _ _ (.of_forall fun m ↦
    (isComplexification_bondTranslationRep (P.levelFineSiteHom n m j)
      h𝔤).isIntertwiningMap_extendHom
      (isComplexification_bondTranslationRep
        ((P.towerTranslationHom n m 0).comp (AddMonoidHom.id _)) h𝔤)
      (P.isIntertwiningMap_levelMinimiserOne (m := m) hj))).congr
    (T' := fun m ↦ (cellForm (Fin 4 × Site (P.levelSize n m 0))).extendHom
      (cellForm (Fin 4 × Site (P.levelFineSize n m j)))
      (ContinuousLinearMap.adjoint (bareMapFamily h𝔤 (P.levelMinimiserAt n m j hj) 0) : _ →ₗ[ℝ] _))
    (.of_forall fun m ↦ by simp only [bareMapFamily_zero, levelMinimiserAt_one]; rfl)
  have hM := HasBlochSymbol₂On.clm_apply
    (A := fun m z ↦ ContinuousLinearMap.adjoint (bareMapFamily h𝔤 (P.levelMinimiserAt n m j hj) z))
    (J := fun m ↦ P.chainCurrentAt n m) (ζ := fun m ↦ P.towerFieldRep n m 0)
    (ρ := fun m ↦ P.levelBondRep n m (.id _) 0)
    (ez := fun m ↦ fieldForm (Fin 4 × Site (P.levelSize n m 0)))
    (ev := fun m ↦ cellForm (Fin 4 × Site (P.levelSize n m 0)))
    (ew := fun m ↦ cellForm (Fin 4 × Site (P.levelFineSize n m j)))
    (c := fun m ↦ P.towerBondChart n m 0 (Nat.zero_le _))
    (cw := fun m ↦ P.levelBondChart n m j hj)
    (fun m ↦ RealForm.isComplexification_translation _ _ _)
    (fun m ↦ P.isComplexification_levelBondRep n m (.id _) 0)
    (hA.contDiffAt.mono fun m hm ↦ hm 0)
    (.of_forall fun m ↦ (P.analyticAt_chainCurrentAt n m).contDiffAt)
    (.of_forall fun m ↦ P.chainCurrentAt_zero n m)
    (.of_forall fun m ↦ P.isEquivariantNear_chainCurrentAt 0) hA₀.eventually_blochFibre_zero
    (fun u ↦ IsTorusFibreSymbolAlong.isTorusSymbolAlong_diag (hA.hasBlochVertexSymbols.vertex' u))
    (hj₁.congr (fun m _ q ↦ by
      rw [(P.hasFDerivAt_chainCurrentAt n m).fderiv, LinearMap.coe_toContinuousLinearMap,
        ← RealForm.piLp_extendHom]) fun _ _ ↦ rfl) hj₂
  have hB := hA.isCovariantNear.mono fun m hm ↦ isIntertwiningMap_complexFDeriv₂
    (hA.isComplexification_field m) (hA.isComplexification_right m)
    ((hm 0).clm_apply (P.isEquivariantNear_chainCurrentAt 0))
  refine ⟨_, (hM.compr₂ hB
    (P.hasFibreSymbol_extendHom_levelDelta2PairInr hj).eventually_blochFibre_zero).congr' ?_
    fun _ ↦ rfl⟩
  filter_upwards [hA.contDiffAt] with m hm
  have hM₂ := (hm 0).clm_apply (P.analyticAt_chainCurrentAt n m).contDiffAt
  rw [levelDelta2PairField_eq_add,
    complexFDeriv₂_add _ _ (ContinuousLinearMap.contDiff _).contDiffAt
    (contDiffAt_const.clm_apply hM₂), complexFDeriv₂_continuousLinearMap,
    zero_add, complexFDeriv₂_clm_comp _ _ (cellForm (Fin 4 × Site (P.levelFineSize n m j))) _ hM₂]

end Field

/-! ### The families -/

/-- **The vertices of `Δ^{(2)}(V, J(V))`** of the old sequence of the level `j` (Core
`def:landau-operators`(iii); Supplement `S-prop:current-terms`(d), "Regular factors",
`S-eq:vertex-symbols`): `Δ^{(2)} = S(V, w) + S(V, w)ᵀ` (`bareMapFamily_levelDelta2At`) is the family
of the pairs read along the pair field `Φ` (`IsBlochVertexFamilyAlong.comp_fieldMap`), whose
derivatives at `0` have symbols (`exists_hasFibreSymbol_fderiv_levelDelta2PairField`,
`exists_hasBlochSymbol₂Along_levelDelta2PairField`) once `H(V)ᵀ` has vertices at every pair of
labels (`eventually_exists_isBlochVertexFamilyOn_bareLevelMinimiserAt`,
`IsBlochVertexFamilyOn.adjoint`). -/
theorem eventually_hasFineBondBlochFamily_bareLevelDelta2 [ConnectedSpace G.carrier] :
    ∀ᶠ P in regime G L, ∀ n j : ℕ, ∀ hj : j ≤ n,
      P.HasFineBondBlochFamily n fun m ↦ bareMapFamily h𝔤 (P.levelDelta2At n m j hj) := by
  filter_upwards [eventually_exists_isBlochVertexFamilyOn_bareLevelMinimiserAt] with P hH n j hj
  obtain ⟨sH, hsH⟩ := hH n j hj
  have hA := hsH.adjoint (isShiftReading_univ _)
  obtain ⟨sF, hF⟩ := P.exists_isBlochFibreFamilyAlong_levelSecondOrderFamily n j hj
    ((𝔤ᵣ).prod 𝔤ᵣ) (ContinuousLinearMap.id ℝ _)
  replace hF := hF.isBlochVertexFamilyAlong
  have hd := hA.contDiffAt.mono fun m hm ↦ hm 0
  obtain ⟨t, ht, htc, htp⟩ := P.exists_hasFibreSymbol_fderiv_levelDelta2PairField hj
    (hd.mono fun m hm ↦ hm.differentiableAt two_ne_zero)
  obtain ⟨t₂, ht₂⟩ := P.exists_hasBlochSymbol₂Along_levelDelta2PairField hj hA
  have hΦ := hF.comp_fieldMap (Φ := fun m ↦ P.levelDelta2PairField n m j hj)
    hA.isComplexification_field (.of_forall fun m ↦ P.levelDelta2PairField_zero hj)
    ((hA.isCovariantNear.and hd).mono fun m hm ↦
      P.isEquivariantNear_levelDelta2PairField hj (hm.1 0) hm.2.continuousAt)
    (hd.mono fun m hm ↦ P.contDiffAt_levelDelta2PairField hj hm) ht (fun ℓ hℓ p ↦ htp ℓ hℓ p)
    htc.continuousOn ht₂
  exact HasFineBondBlochFamilyOn.congr ⟨_, hΦ.add hΦ.adjoint⟩
    (.of_forall fun m ↦ .of_forall fun z ↦ (P.bareMapFamily_levelDelta2At hj z).symm)

/-! ### Symbols at every pair of labels -/

/-- **The reading of a field on the fine bonds at the bonds of a level is a Bloch vertex family**,
constant in the field `z`, with symbols at every pair of labels (`hasFibreSymbol_levelFineReading`,
`isIntertwiningMap_levelFineReading`). -/
theorem isBlochFibreFamilyAlong_levelFineReading {n j : ℕ} (hj : j ≤ n) :
    IsBlochFibreFamilyAlong atTop (fun m ↦ P.towerBondChart n m 0 (Nat.zero_le _))
      (fun m ↦ P.levelBondChart n m j hj) (fun m ↦ P.towerBondChart n m 0 (Nat.zero_le _))
      (fun m ↦ cellForm (Fin 4 × Site (P.levelSize n m 0)))
      (fun m ↦ cellForm (Fin 4 × Site (P.levelFineSize n m j)))
      (fun m ↦ RealForm.pi fun _ : Fin 4 × Site (P.levelSize n m 0) ↦ 𝔤ᵣ)
      (fun m ↦ P.towerFieldRep n m 0) (fun m ↦ P.levelBondRep n m (.id _) 0)
      (fun m ↦ P.levelFineBondRep n m j)
      (fun m _ _ ↦ LinearMap.toContinuousLinearMap (P.levelFineReading n m j hj))
      (.const fun _ ↦ LinearMap.funLeft ℂ 𝔤ᶜ (P.levelFineOffset hj)) := by
  have h := IsBlochVertexFamilyOn.const (R := fun _ ↦ Set.univ) (L := fun _ _ _ ↦ True)
    (l := atTop) (cz := fun m ↦ P.towerBondChart n m 0 (Nat.zero_le _))
    (fun m ↦ RealForm.isComplexification_translation _ _ 𝔤ᵣ)
    (fun m ↦ P.isComplexification_levelBondRep n m (.id _) 0)
    (fun m ↦ isComplexification_bondTranslationRep (P.levelFineSiteHom n m j) h𝔤)
    (C := fun m _ ↦ LinearMap.toContinuousLinearMap (P.levelFineReading n m j hj))
    (fun m _ ↦ P.isIntertwiningMap_levelFineReading hj)
    ((P.hasFibreSymbol_levelFineReading hj).isTorusFibreSymbolAlong continuous_const
      fun _ _ _ ↦ rfl)
  exact h

/-- **The field `H(V)ᵀ J(V)` is a map of the fields with symbols** at every pair of labels
(Supplement `S-sec:symbols`, "Symbols"), for every family `H(V)` from the fields on the bonds of the
level to the fine `1`-forms whose vertices have symbols at every pair of labels: the current
vanishes at `z = 0`, so only the values and the first vertices of `H` enter
(`IsBlochFibreFieldMapAlong.clm_apply_family`). -/
theorem exists_isBlochFibreFieldMapAlong_adjoint_chainCurrentAt {n j : ℕ} (hj : j ≤ n)
    {H : ∀ m, Config N (P.levelSize n m 0) →
      LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelFineSize n m j)) →ₗ[ℝ]
        LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelSize n m 0))}
    {s : BlochVertexSymbols (Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - 0)))) 𝔤ᶜ
      (Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - j)))) 𝔤ᶜ (Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - 0)))) 𝔤ᶜ}
    (fH : IsBlochFibreFamilyAlong atTop (fun m ↦ P.levelBondChart n m j hj)
      (fun m ↦ P.towerBondChart n m 0 (Nat.zero_le _))
      (fun m ↦ P.towerBondChart n m 0 (Nat.zero_le _))
      (fun m ↦ cellForm (Fin 4 × Site (P.levelFineSize n m j)))
      (fun m ↦ cellForm (Fin 4 × Site (P.levelSize n m 0)))
      (fun m ↦ RealForm.pi fun _ : Fin 4 × Site (P.levelSize n m 0) ↦ 𝔤ᵣ)
      (fun m ↦ P.towerFieldRep n m 0) (fun m ↦ P.levelFineBondRep n m j)
      (fun m ↦ P.levelBondRep n m (.id _) 0)
      (fun m _ ↦ bareMapFamily G.lieInput_of_compactSpace (H m)) s) :
    ∃ (t : EuclideanSpace ℝ (Fin 4) →
        Module.End ℂ (Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - 0))) → 𝔤ᶜ))
      (t₂ : EuclideanSpace ℝ (Fin 4) → (Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - 0))) → 𝔤ᶜ) →ₗ[ℂ]
        Module.End ℂ (Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - 0))) → 𝔤ᶜ)),
      IsBlochFibreFieldMapAlong atTop (fun m ↦ P.towerBondChart n m 0 (Nat.zero_le _))
        (fun m ↦ P.towerBondChart n m 0 (Nat.zero_le _))
        (fun m ↦ RealForm.pi fun _ : Fin 4 × Site (P.levelSize n m 0) ↦ 𝔤ᵣ)
        (fun m ↦ cellForm (Fin 4 × Site (P.levelSize n m 0)))
        (fun m ↦ P.towerFieldRep n m 0) (fun m ↦ P.levelBondRep n m (.id _) 0)
        (fun m z ↦ (H m (expField h𝔤 1 z).toConfig ∘ₗ
          P.levelFineReading n m j hj).adjoint (P.chainCurrentAt n m z)) t t₂ := by
  obtain ⟨j₁, j₂, hJ⟩ := P.exists_isBlochFibreFieldMapAlong_chainCurrentAt n
  have hw := hJ.clm_apply_family (A := fun m z ↦ ContinuousLinearMap.adjoint
    ((bareMapFamily h𝔤 (H m) z).comp
      (LinearMap.toContinuousLinearMap (P.levelFineReading n m j hj))))
    (fH.comp (P.isBlochFibreFamilyAlong_levelFineReading hj)).adjoint
  simp only [bareMapFamily, ← LinearMap.toContinuousLinearMap_comp] at hw
  exact ⟨_, _, hw⟩

/-! ### The families at every pair of labels -/

/-- **The vertices of `Δ^{(2)}(V, J(V))` at every pair of labels** of the old sequence of the level
`j` (Core
`def:landau-operators`(iii); Supplement `S-prop:current-terms`(d), "Regular factors",
`S-eq:vertex-symbols`), in the regime: the operators `S(e^{iz}, w)` read along the pair
`(z, H(V)ᵀ J(V))` (`IsBlochVertexFamilyOn.comp_isBlochFieldMapOn`), with symbols at every pair of
labels. -/
theorem eventually_hasFineBondBlochFibres_bareLevelDelta2 [ConnectedSpace G.carrier] :
    ∀ᶠ P in regime G L, ∀ n j : ℕ, ∀ hj : j ≤ n,
      P.HasFineBondBlochFibres n fun m ↦ bareMapFamily h𝔤 (P.levelDelta2At n m j hj) := by
  filter_upwards [eventually_exists_isBlochVertexFamilyOn_bareLevelMinimiserAt] with P h n j hj
  obtain ⟨_, fH⟩ := h n j hj
  obtain ⟨_, _, hw⟩ := P.exists_isBlochFibreFieldMapAlong_adjoint_chainCurrentAt hj fH
  obtain ⟨_, fS⟩ := P.exists_isBlochFibreFamilyAlong_levelSecondOrderFamily n j hj
    (RealForm.prod 𝔤ᵣ 𝔤ᵣ) (.id ℝ _)
  have hS := fS.comp_isBlochFieldMapOn (isShiftReading_univ _)
    (IsBlochFieldMapOn.fieldPair hw)
  refine HasFineBondBlochFamilyOn.congr ⟨_, (hS.add (IsBlochFibreFamilyAlong.adjoint hS)).const_smul
    ((P.chainScales n 0).spacing 0 ^ 3)⁻¹⟩ (.of_forall fun m ↦ .of_forall fun z ↦ ?_)
  rw [bareMapFamily_levelDelta2At_eq_smul, P.chainScales_spacing_eq n 0 m 0]
  rfl

/-- **The vertices of `Δ^{(2)}_π = 𝒫ᵀ Δ^{(2)} 𝒫` at every pair of labels** of the old sequence of
the level `j` at the pair
`(V, J(V))` (Core `def:landau-operators`(iii); Supplement `S-prop:current-terms`(d), "Regular
factors"), from those of `Δ^{(2)}` and `𝒫`. -/
theorem eventually_hasFineBondBlochFibres_bareLevelDelta2pi [ConnectedSpace G.carrier] :
    ∀ᶠ P in regime G L, ∀ n j : ℕ, ∀ hj : j ≤ n,
      P.HasFineBondBlochFibres n fun m ↦ bareMapFamily h𝔤 fun V ↦
        compressForm1L2 h𝔤 ((Delta2pi (P.levelSeq n m j hj) h𝔤
          (P.levelUnitDataAt n m j hj V).pair).restrictScalars ℝ) := by
  filter_upwards [eventually_bareLevelDelta2pi_eventuallyEq,
    eventually_hasFineBondBlochFibres_bareLevelDelta2] with P h h₂ n j hj
  obtain ⟨_, f₂⟩ := h₂ n j hj
  obtain ⟨_, fP⟩ := P.hasFineBondBlochFibres_bareLevelPcal n j hj
  have hR := isShiftReading_univ (ι := Fin 4) fun m ↦ (P.chainScales n m).cellNum (n + 1)
  refine HasFineBondBlochFamilyOn.congr ⟨_, (fP.adjoint hR).comp hR (f₂.comp hR fP)⟩
    (.of_forall fun m ↦ (h n m j hj).symm)

/-- **The vertices of `Δ^{(2)}_π = 𝒫ᵀ Δ^{(2)} 𝒫`** of the old sequence of the level `j` at the pair
`(V, J(V))` (Core `def:landau-operators`(iii); Supplement `S-prop:current-terms`(d), "Regular
factors"), off the singular points: those at every pair of labels
(`eventually_hasFineBondBlochFibres_bareLevelDelta2pi`). -/
theorem eventually_hasFineBondBlochFamily_bareLevelDelta2pi [ConnectedSpace G.carrier] :
    ∀ᶠ P in regime G L, ∀ n j : ℕ, ∀ hj : j ≤ n,
      P.HasFineBondBlochFamily n fun m ↦ bareMapFamily h𝔤 fun V ↦
        compressForm1L2 h𝔤 ((Delta2pi (P.levelSeq n m j hj) h𝔤
          (P.levelUnitDataAt n m j hj V).pair).restrictScalars ℝ) :=
  eventually_hasFineBondBlochFibres_bareLevelDelta2pi.mono fun _ h n j hj ↦
    (h n j hj).hasFineBondBlochFamily

end ZeroCouplingSetting

end CoreLean.WilsonLoop
