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
level (`bareMapFamily_levelDelta2At_eq_smul`).  At `V = e^{iz}` this is the family of the pairs
`(z, w(z))` of `Core/LevelSecondOrderVertices.lean` read along the pair of fields, and its vertices
have symbols at every pair of labels:

* the minimiser `H(V)` of `G_π⁻¹` has vertices with symbols at every pair of labels (Supplement
  `S-prop:current-terms`(d), "Regular factors";
  `HasFineBondBlochFibres.exists_isBlochFibreFamilyAlong_constrainedMinimiser`);
* the field `H(V)ᵀ J(V)` is then a map of the fields with symbols at every pair of labels
  (`exists_isBlochFibreFieldMapAlong_adjoint_chainCurrentAt`,
  `IsBlochFibreFieldMapAlong.clm_apply_family`), along which the family of the pairs is read
  (`IsBlochFieldMapOn.fieldPair`, `IsBlochVertexFamilyOn.comp_isBlochFieldMapOn`).

The families at every pair of labels are the ones the inverse of the fine Green operator needs
(`Core/LevelGreenVertices.lean`); those off the singular points are their corollaries.

## Main definitions

* `ZeroCouplingSetting.levelMinimiserCurrentAt`: the field `(H(V) R)ᵀ J(V)`, the current at the
  spacing `1`.

## Main statements

* `ZeroCouplingSetting.eventually_exists_isBlochVertexFamilyOn_bareLevelMinimiserAt`: the vertices
  of `H(V)` at every pair of labels.
* `ZeroCouplingSetting.bareMapFamily_levelDelta2At_eq_smul`: `Δ^{(2)} = a₀⁻³ (S + Sᵀ)` at
  `V = e^{iz}`.
* `ZeroCouplingSetting.exists_isBlochFibreFieldMapAlong_adjoint_chainCurrentAt`: the field
  `H(V)ᵀ J(V)` is a map of the fields with symbols at every pair of labels, for every family `H(V)`
  with such symbols.
* `ZeroCouplingSetting.eventually_hasFineBondBlochFibres_bareLevelDelta2`,
  `ZeroCouplingSetting.eventually_hasFineBondBlochFibres_bareLevelDelta2pi`: the vertices of
  `Δ^{(2)}` and `Δ^{(2)}_π` with symbols at every pair of labels;
  `ZeroCouplingSetting.eventually_hasFineBondBlochFamily_bareLevelDelta2`,
  `ZeroCouplingSetting.eventually_hasFineBondBlochFamily_bareLevelDelta2pi`: off the singular
  points.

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
list in (d) by the same holomorphy argument.  Here `H` is the constrained minimiser of `G_π⁻¹`;
the vertices of `G_π⁻¹` have symbols at every pair of labels, and at `V = 1` it is the Landau
operator (`eventually_hasFineBondBlochFibres_bareLevelGpiInverse`,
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
      (.const fun _ ↦ LinearMap.funLeft ℂ 𝔤ᶜ (P.levelFineOffset hj)) :=
  IsBlochVertexFamilyOn.const (R := fun _ ↦ Set.univ) (L := fun _ _ _ ↦ True)
    (l := atTop) (cz := fun m ↦ P.towerBondChart n m 0 (Nat.zero_le _))
    (fun _ ↦ RealForm.isComplexification_translation _ _ 𝔤ᵣ)
    (fun m ↦ P.isComplexification_levelBondRep n m (.id _) 0)
    (fun m ↦ isComplexification_bondTranslationRep (P.levelFineSiteHom n m j) h𝔤)
    (C := fun m _ ↦ LinearMap.toContinuousLinearMap (P.levelFineReading n m j hj))
    (fun _ _ ↦ P.isIntertwiningMap_levelFineReading hj)
    ((P.hasFibreSymbol_levelFineReading hj).isTorusFibreSymbolAlong continuous_const
      fun _ _ _ ↦ rfl)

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

/-- **The vertices of `Δ^{(2)}(V, J(V))`** of the old sequence of the level `j` (Core
`def:landau-operators`(iii); Supplement `S-prop:current-terms`(d), "Regular factors",
`S-eq:vertex-symbols`), off the singular points: those at every pair of labels
(`eventually_hasFineBondBlochFibres_bareLevelDelta2`). -/
theorem eventually_hasFineBondBlochFamily_bareLevelDelta2 [ConnectedSpace G.carrier] :
    ∀ᶠ P in regime G L, ∀ n j : ℕ, ∀ hj : j ≤ n,
      P.HasFineBondBlochFamily n fun m ↦ bareMapFamily h𝔤 (P.levelDelta2At n m j hj) :=
  eventually_hasFineBondBlochFibres_bareLevelDelta2.mono fun _ h n j hj ↦
    (h n j hj).hasFineBondBlochFamily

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
