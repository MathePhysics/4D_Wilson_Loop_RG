module

public import CoreLean.WilsonLoop.Core.BlochVertexFieldMap
public import CoreLean.WilsonLoop.Core.LandauMap
public import CoreLean.WilsonLoop.Core.LevelDelta2Current
public import CoreLean.WilsonLoop.Core.LevelSecondOrderVertices
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Calculus.FDeriv.EquivariantApply
public import CoreLean.WilsonLoop.ForMathlib.LinearAlgebra.Complex.RealFormPiCompLeft
public import CoreLean.WilsonLoop.ForMathlib.LinearAlgebra.Complex.RealFormProd
public import CoreLean.WilsonLoop.ForMathlib.RepresentationTheory.BlochFibrePointwise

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
`S-prop:current-terms`(d), "Regular factors"), which are stated here and left open.

## Main definitions

* `ZeroCouplingSetting.levelDelta2PairField`: the pair field `Φ(z) = (z, Rᵀ w(z))`.
* `ZeroCouplingSetting.levelDelta2PairInr`: its second factor `K = a₀⁻³ ι₂ Rᵀ`.

## Main statements

* `HasFibreSymbol.congr`, `HasFibreSymbol.compLeft`: symbols of eventually equal families and of
  pointwise maps.
* `ZeroCouplingSetting.eventually_exists_isBlochVertexFamilyOn_bareLevelMinimiserAt`: the vertices
  of `H(V)` at every pair of labels.  **Sorried.**
* `ZeroCouplingSetting.bareMapFamily_levelDelta2At`: `Δ^{(2)} = S(V, w) + S(V, w)ᵀ` along `Φ`.
* `ZeroCouplingSetting.exists_hasFibreSymbol_fderiv_levelDelta2PairField`,
  `ZeroCouplingSetting.exists_hasBlochSymbol₂Along_levelDelta2PairField`: the symbols of the first
  and second derivatives of `Φ` at `0`.
* `ZeroCouplingSetting.eventually_hasFineBondBlochFamily_bareLevelDelta2`: the vertices of
  `Δ^{(2)}(V, J(V))`; `ZeroCouplingSetting.eventually_hasFineBondBlochFamily_bareLevelDelta2pi`:
  those of `Δ^{(2)}_π = 𝒫ᵀ Δ^{(2)} 𝒫`.

## References

Core `def:landau-operators`(ii), (iii), `thm:landau-operators`(i).  Supplement `S-sec:symbols`,
`S-prop:current-terms`(d), `S-eq:vertex-symbols`, `S-lem:top-taylor`(i).
-/

@[expose] public section

open Filter
open scoped Topology RealInnerProductSpace LinearMap.ModuleTopology

noncomputable section

namespace CoreLean.WilsonLoop

section HasFibreSymbol

open Representation AddAction

variable {ι : Type*} {l : Filter ι} {d : ℕ} {K : ι → ℕ} [∀ m, NeZero (K m)]
  {D D' V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {X Y : ι → Type*} [∀ m, AddAction (Fin d → ZMod (K m)) (X m)]
  [∀ m, AddAction (Fin d → ZMod (K m)) (Y m)]
  {c : ∀ m, FundamentalChart (Fin d → ZMod (K m)) D (X m)}
  {c' : ∀ m, FundamentalChart (Fin d → ZMod (K m)) D' (Y m)}

/-- **Symbols only see the family eventually**: a family eventually equal to one with the fibre
symbol `s` has the fibre symbol `s`. -/
theorem HasFibreSymbol.congr {T T' : ∀ m, (X m → V) →ₗ[ℂ] (Y m → W)}
    {s : EuclideanSpace ℝ (Fin d) → (D → V) →ₗ[ℂ] (D' → W)} (h : HasFibreSymbol l c c' T s)
    (hT : ∀ᶠ m in l, T m = T' m) : HasFibreSymbol l c c' T' s := by
  filter_upwards [h, hT] with m hm hTm q
  rw [← hTm, hm]

variable (l c) in
/-- **A pointwise map has the constant symbol of the same pointwise map of the cell**
(`Representation.blochFibre_compLeft`). -/
theorem HasFibreSymbol.compLeft (g : V →ₗ[ℂ] W) :
    HasFibreSymbol l c c (fun m ↦ LinearMap.compLeft g (X m)) fun _ ↦ LinearMap.compLeft g D :=
  .of_forall fun _ _ ↦ blochFibre_compLeft _ _ _

end HasFibreSymbol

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
"Regular factors"; `S-sec:symbols`, "Symbols": "inverses ... are taken fibrewise";
`S-eq:vertex-symbols`; Core `def:landau-operators`(ii), `thm:landau-operators`(i)): in the regime,
for every level `j`, the constrained minimiser `H(V)` of the pair `(V, J(V))`, read at
`V = e^{iz}` (`bareMapFamily`), is a Bloch vertex family on the reading of every pair of labels
(`IsBlochVertexFamilyOn` on `Set.univ`): its values at `0` and its vertices at the Bloch waves have
symbols continuous at every momentum.  `H` is a regular factor of the Supplement: it is built from
`G_π⁻¹ = Δ_𝖺 - Δ'_π` and the average `Q` by fibrewise inverses whose symbols at `V = 1` are
invertible at every momentum.  **Sorried.** -/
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
  sorry

section Field

variable {n m j : ℕ} (hj : j ≤ n)

/-- **The pairing of the second-order part of the averages with a field `w` of the level at `e^{iz}`
is a value of the family of the pairs** `(z, Rᵀw)`: the field `w` is read on the bonds of the
level from its extension `Rᵀ w` by zero (`levelFineReading_adjoint_apply`). -/
theorem toContinuousLinearMap_levelSecondOrderPairing_expField
    (z : Fin 4 × Site (P.levelSize n m 0) → LieSpace h𝔤)
    (w : LieSpace.L2 h𝔤 (Fin 4 × Site (P.levelFineSize n m j))) :
    LinearMap.toContinuousLinearMap
        (P.levelSecondOrderPairing n m j hj (expField h𝔤 1 z).toConfig w) =
      P.levelSecondOrderFamily n m j hj
        fun x ↦ (z x, ((P.levelFineReading n m j hj).adjoint w).ofLp x) := by
  rw [levelSecondOrderFamily]
  congr 2
  exact (P.levelFineReading_adjoint_apply hj w).symm

variable (n m j) in
/-- **The pair field of `Δ^{(2)}(V, J(V))`** (Core `def:landau-operators`(iii)): at `V = e^{iz}`,
the fine field `z` and the field `w(z) = Rᵀ H(V)ᵀ J(V)` on the fine bonds: the image of the current
of `V` under the transpose of the operator `H` of the pair `(V, J(V))`, extended by zero from the
bonds of the level (`levelFineReading`). -/
def levelDelta2PairField (z : Fin 4 × Site (P.levelSize n m 0) → LieSpace h𝔤) :
    Fin 4 × Site (P.levelSize n m 0) → LieSpace h𝔤 × LieSpace h𝔤 :=
  fun x ↦ (z x, ((P.levelFineReading n m j hj).adjoint
    ((P.levelMinimiserAt n m j hj (expField h𝔤 1 z).toConfig).adjoint
      (projForm1L2 h𝔤 _ (current ((P.chainScales n m).spacing 0 : ℂ) h𝔤
        (expField h𝔤 1 z).toConfig)))).ofLp x)

/-- **`Δ^{(2)}(V, J(V)) = S(V, w) + S(V, w)ᵀ`** at `V = e^{iz}` and the pair field `(z, w(z))`
(`levelDelta2PairField`). -/
theorem bareMapFamily_levelDelta2At (z : Fin 4 × Site (P.levelSize n m 0) → LieSpace h𝔤) :
    bareMapFamily h𝔤 (P.levelDelta2At n m j hj) z =
      P.levelSecondOrderFamily n m j hj (P.levelDelta2PairField n m j hj z) +
        ContinuousLinearMap.adjoint
          (P.levelSecondOrderFamily n m j hj (P.levelDelta2PairField n m j hj z)) := by
  unfold levelDelta2PairField
  rw [← toContinuousLinearMap_levelSecondOrderPairing_expField, bareMapFamily,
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
  have hc : projForm1L2 h𝔤 _ (current ((P.chainScales n m).spacing 0 : ℂ) h𝔤
      (expField h𝔤 1 z).toConfig) =
        ((P.chainScales n m).spacing 0 ^ 3)⁻¹ • P.chainCurrentAt n m z := by
    have h := current_mul_spacing (c := ((P.chainScales n m).spacing 0 : ℂ)) (a := 1) h𝔤
      (expField h𝔤 1 z).toConfig
    rw [mul_one] at h
    rw [chainCurrentAt, ← map_smul, h, ← Complex.coe_smul]
    push_cast
    rfl
  funext x
  simp only [levelDelta2PairField, hc, map_smul, bareMapFamily, Pi.add_apply]
  exact Prod.ext (by simp) (by simp; rfl)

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
translations, and so do `Rᵀ` and the current (`isEquivariantNear_chainCurrentAt`). -/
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
  have hR := (P.isIntertwiningMap_levelFineReading (m := m) hj).adjoint
    (P.isUnitary_levelBondRep n m _ 0) isUnitary_bondTranslationRep
  rw [levelDelta2PairField_eq_add]
  unfold levelDelta2PairInr
  refine Representation.IsEquivariantNear.add
    (Representation.IsIntertwiningMap.isEquivariantNear ⟨fun g f ↦ rfl⟩) ?_
  refine Representation.IsEquivariantNear.comp
    (Representation.IsIntertwiningMap.isEquivariantNear ?_)
    (hA.clm_apply (P.isEquivariantNear_chainCurrentAt 0))
    (hc.clm_apply (P.analyticAt_chainCurrentAt n m).continuousAt)
  refine Representation.IsIntertwiningMap.smul ?_ _
  have hι : (P.towerFieldRep n m 0).IsIntertwiningMap
      (Representation.translation ℝ (LieSpace h𝔤 × LieSpace h𝔤)
        (Site ((P.chainScales n m).cellNum (n + 1))) (Fin 4 × Site (P.levelSize n m 0)))
      (LinearMap.compLeft (LinearMap.inr ℝ (LieSpace h𝔤) (LieSpace h𝔤)) _) := ⟨fun g f ↦ rfl⟩
  have hL : (P.levelBondRep n m (.id _) 0).IsIntertwiningMap (P.towerFieldRep n m 0)
      (WithLp.linearEquiv 2 ℝ (Fin 4 × Site (P.levelSize n m 0) → LieSpace h𝔤)).toLinearMap :=
    ⟨fun g f ↦ rfl⟩
  exact hι.comp (hL.comp hR)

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
`S-sec:symbols`, "Symbols"): `ι₁ + k h(p)^* κ̂(p)`, from the constant symbol `k` of
`K = a₀⁻³ ι₂ Rᵀ` (`hasFibreSymbol_extendHom_levelDelta2PairInr`), the symbol `h(p)` of `H(1)`
(`exists_hasFibreSymbol_levelMinimiserOne`) and the symbol `κ̂(p)` of the Hessian `𝐇(1)`
(`exists_hasLimitKernel_levelHessian_one`). -/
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
  obtain ⟨S, κ, hS, hκ⟩ := P.exists_hasLimitKernel_levelHessian_one n
  have hJ := hκ.hasFibreSymbol (P.tendsto_chainScales_cellNum n (n + 1)) hS
  simp only [← RealForm.extendHom_self] at hJ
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
      (((RealForm.continuous_adjoint _ _).comp hhc).linearMap_comp (continuous_kernelSymbol S κ)))
  · intro ℓ hℓ p
    simp only [hhp ℓ hℓ p, momentumPeriodic_kernelSymbol S κ ℓ hℓ p]

open scoped LinearMap.ModuleTopology in
/-- **The second derivative of the pair field at `0` has a bilinear symbol at the Bloch waves**
(Supplement `S-sec:symbols`, "Symbols"; `S-lem:top-taylor` (i)), if the family `A(z) = H(e^{iz})ᵀ`
is a Bloch vertex family at every pair of labels: `D²(ι₁ + K(A · J))(0) = K D²(A · J)(0)`, and the
rule for products applies (`HasBlochSymbol₂Along.clm_apply`) with

* the fibre at the trivial character of `A(0) = H(1)ᵀ` (`exists_hasFibreSymbol_levelMinimiserOne`);
* the fibre symbols of the vertices of `A`, read at the plane wave of `q` for the Bloch wave of
  `-q`;
* the symbol of `DJ(0) = 𝐇(1)` (`exists_hasLimitKernel_levelHessian_one`) and the bilinear symbol of
  `D²J(0)` (`exists_hasBlochSymbol₂Along_chainCurrentAt`);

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
  obtain ⟨j₂, hj₂⟩ := P.exists_hasBlochSymbol₂Along_chainCurrentAt n
  obtain ⟨h, -, -, hh⟩ := P.exists_hasFibreSymbol_levelMinimiserOne n j hj
  obtain ⟨S, κ, hS, hκ⟩ := P.exists_hasLimitKernel_levelHessian_one n
  have hJ := hκ.hasFibreSymbol (P.tendsto_chainScales_cellNum n (n + 1)) hS
  simp only [← RealForm.extendHom_self] at hJ
  have hj₁ := hJ.isTorusSymbolAlong_external
    (fun ℓ hℓ p ↦ kernelSymbol_add_of_mem_cubicLattice S κ p hℓ)
    (continuous_kernelSymbol S κ).continuousOn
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
  have hM := HasBlochSymbol₂Along.clm_apply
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
  obtain ⟨sF, hF⟩ := P.exists_isBlochVertexFamilyAlong_levelSecondOrderFamily n j hj
    ((𝔤ᵣ).prod 𝔤ᵣ) (ContinuousLinearMap.id ℝ _)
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
  exact HasFineBondBlochFamily.congr ⟨_, hΦ.add hΦ.adjoint⟩
    (.of_forall fun m ↦ .of_forall fun z ↦ (P.bareMapFamily_levelDelta2At hj z).symm)

/-- **The vertices of `Δ^{(2)}_π = 𝒫ᵀ Δ^{(2)} 𝒫`** of the old sequence of the level `j` at the pair
`(V, J(V))` (Core `def:landau-operators`(iii); Supplement `S-prop:current-terms`(d), "Regular
factors"), from those of `Δ^{(2)}` and `𝒫`. -/
theorem eventually_hasFineBondBlochFamily_bareLevelDelta2pi [ConnectedSpace G.carrier] :
    ∀ᶠ P in regime G L, ∀ n j : ℕ, ∀ hj : j ≤ n,
      P.HasFineBondBlochFamily n fun m ↦ bareMapFamily h𝔤 fun V ↦
        compressForm1L2 h𝔤 ((Delta2pi (P.levelSeq n m j hj) h𝔤
          (P.levelUnitDataAt n m j hj V).pair).restrictScalars ℝ) := by
  filter_upwards [eventually_bareLevelDelta2pi_eventuallyEq,
    eventually_hasFineBondBlochFamily_bareLevelDelta2] with P h h₂ n j hj
  obtain ⟨_, f₂⟩ := h₂ n j hj
  obtain ⟨_, fP⟩ := P.hasFineBondBlochFamily_bareLevelPcal n j hj
  refine HasFineBondBlochFamily.congr ⟨_, fP.adjoint.comp (f₂.comp fP)⟩
    (.of_forall fun m ↦ (h n m j hj).symm)

end ZeroCouplingSetting

end CoreLean.WilsonLoop
