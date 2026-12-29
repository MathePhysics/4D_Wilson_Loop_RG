module

public import CoreLean.WilsonLoop.Core.LevelLandauGaugeParameter

/-!
# The step operator of a level at the trivial configuration in a free current

The operator `G₁(1, c)⁻¹ = Δ_𝖺 + K(1, c) - Δ'_π(1, c) - Δ^{(2)}_π(1, c)` of Supplement
`S-eq:g-one-inverse` for a current `c` on the fine lattice, and its inverse, as real operators on
the `𝔤`-valued `1`-forms.  In the operators of the unit lattice, `a₀` being the spacing of the fine
lattice, it is `a₀⁻² Δ_𝖺 + a₀ (K - Δ'_π) - Δ^{(2)}_π`.  Both are Bloch vertex families in the
current.

## Main definitions

* `ZeroCouplingSetting.levelStepDefectOne`: `a₀ (K - Δ'_π) - Δ^{(2)}_π`, linear in the current.
* `ZeroCouplingSetting.levelStepOperatorOne`: `G₁(1, c)⁻¹`.

## Main statements

* `IsBlochVertexFamilyAlong.withSymbolZero_zero`: the symbol at `0` of a family with `A(0) = 0`.
* `ZeroCouplingSetting.exists_isBondBondFamily_levelStepDefectOne`,
  `ZeroCouplingSetting.exists_isBondBondFamily_levelStepOperatorOne`,
  `ZeroCouplingSetting.exists_isBondBondFamily_ringInverse_levelStepOperatorOne`: the families.

## References

Supplement `S-prop:current-terms`(b), (d), `S-eq:g-one-inverse`, `S-eq:vertex-symbols`; Core
`def:landau-operators`(iv).
-/

@[expose] public section

open Filter Representation AddAction
open scoped LinearMap.ModuleTopology Ring

noncomputable section

namespace CoreLean.WilsonLoop

/-- **A Bloch vertex family with the value `0` at `0` has the symbol `0` there.** -/
theorem IsBlochVertexFamilyAlong.withSymbolZero_zero {D D' Dz V' W' Z' : Type*}
    [AddCommGroup V'] [Module ℂ V'] [AddCommGroup W'] [Module ℂ W'] [AddCommGroup Z'] [Module ℂ Z']
    [TopologicalSpace ((D → V') →ₗ[ℂ] (D' → W'))]
    {α : Type*} {l : Filter α} {K : α → ℕ} [∀ a, NeZero (K a)] {Y Y' Yz V W Z : α → Type*}
    [∀ a, AddAction (Site (K a)) (Y a)] [∀ a, AddAction (Site (K a)) (Y' a)]
    [∀ a, AddAction (Site (K a)) (Yz a)]
    [∀ a, NormedAddCommGroup (V a)] [∀ a, NormedSpace ℝ (V a)] [∀ a, NormedAddCommGroup (W a)]
    [∀ a, NormedSpace ℝ (W a)] [∀ a, NormedAddCommGroup (Z a)] [∀ a, NormedSpace ℝ (Z a)]
    {c : ∀ a, FundamentalChart (Site (K a)) D (Y a)}
    {c' : ∀ a, FundamentalChart (Site (K a)) D' (Y' a)}
    {cz : ∀ a, FundamentalChart (Site (K a)) Dz (Yz a)}
    {e : ∀ a, RealForm (V a) (Y a → V')} {e' : ∀ a, RealForm (W a) (Y' a → W')}
    {ez : ∀ a, RealForm (Z a) (Yz a → Z')}
    {ζ : ∀ a, Representation ℝ (Multiplicative (Site (K a))) (Z a)}
    {ρ : ∀ a, Representation ℝ (Multiplicative (Site (K a))) (V a)}
    {σ : ∀ a, Representation ℝ (Multiplicative (Site (K a))) (W a)}
    {A : ∀ a, Site (K a) → Z a → V a →L[ℝ] W a} {s : BlochVertexSymbols Dz Z' D V' D' W'}
    (h : IsBlochVertexFamilyAlong l c c' cz e e' ez ζ ρ σ A s) (h0 : ∀ a q, A a q 0 = 0) :
    IsBlochVertexFamilyAlong l c c' cz e e' ez ζ ρ σ A (s.withSymbolZero 0) :=
  h.withSymbolZero ((IsTorusSymbolAlong.const _ 0).congr
    (fun _ _ _ ↦ by
      rw [h0, ContinuousLinearMap.toLinearMap_zero, map_zero, blochFibre_zero]) fun _ _ ↦ rfl)

namespace ZeroCouplingSetting

open GaugeGroup SequenceOperators
open scoped TowerAction LevelAction

attribute [local instance] AddAction.prodSnd

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}
  (P : ZeroCouplingSetting G L) {n m j : ℕ}

local notation "h𝔤" => G.lieInput_of_compactSpace
local notation "𝔤ᶜ" => G.lieCSubmodule h𝔤
local notation "cellForm " D => RealForm.piLp (fun _ : D ↦ LieSpace.realForm h𝔤) 2

variable (n m j) in
/-- **The part of `G₁(1, c)⁻¹` linear in the current** (Supplement `S-eq:g-one-inverse`):
`a₀ (K(1, c) - Δ'_π(1, c)) - Δ^{(2)}_π(1, c)`. -/
def levelStepDefectOne (hj : j ≤ n)
    (c : LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelSize n m 0))) :
    Module.End ℝ (LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelSize n m 0))) :=
  (P.chainScales n m).spacing 0 •
      (hessianDifference G.lieInput_of_compactSpace (1 : Config N (P.levelSize n m 0)) c -
        P.levelDeltaPiOne n m j c) -
    P.levelDelta2piOne n m j hj c

variable (n m j) in
/-- **The operator `G₁(1, c)⁻¹` of the level `j`** (Supplement `S-eq:g-one-inverse`) in a free
current `c`. -/
def levelStepOperatorOne (hj : j ≤ n)
    (c : LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelSize n m 0))) :
    Module.End ℝ (LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelSize n m 0))) :=
  ((P.chainScales n m).spacing 0 ^ 2)⁻¹ • P.levelDeltaAOne n m j +
    P.levelStepDefectOne n m j hj c

@[simp]
theorem levelStepDefectOne_zero (hj : j ≤ n) : P.levelStepDefectOne n m j hj 0 = 0 := by
  have h₂ : P.levelDelta2piOne n m j hj 0 = 0 := by
    refine LinearMap.ext fun A ↦ ext_inner_left ℝ fun B ↦ ?_
    simp [inner_levelDelta2piOne]
  rw [levelStepDefectOne, map_zero, map_zero, h₂]
  simp

/-- `levelStepDefectOne` in terms of the value of the spacing. -/
theorem levelStepDefectOne_eq_of_spacing (hj : j ≤ n) {a : ℝ}
    (ha : (P.chainScales n m).spacing 0 = a)
    (c : LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelSize n m 0))) :
    P.levelStepDefectOne n m j hj c =
      a • (hessianDifference h𝔤 (1 : Config N (P.levelSize n m 0)) c -
        P.levelDeltaPiOne n m j c) -
      P.levelDelta2piOne n m j hj c := by
  rw [levelStepDefectOne, ha]

@[simp]
theorem levelStepOperatorOne_zero (hj : j ≤ n) :
    P.levelStepOperatorOne n m j hj 0 =
      ((P.chainScales n m).spacing 0 ^ 2)⁻¹ • P.levelDeltaAOne n m j := by
  rw [levelStepOperatorOne, levelStepDefectOne_zero, add_zero]

/-- `levelStepOperatorOne` in terms of the value of the spacing. -/
theorem levelStepOperatorOne_eq_of_spacing (hj : j ≤ n) {a : ℝ}
    (ha : (P.chainScales n m).spacing 0 = a)
    (c : LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelSize n m 0))) :
    P.levelStepOperatorOne n m j hj c =
      (a ^ 2)⁻¹ • P.levelDeltaAOne n m j + P.levelStepDefectOne n m j hj c := by
  rw [levelStepOperatorOne, ha]

/-- `G₁(1, 0)⁻¹` is invertible. -/
theorem isUnit_levelStepOperatorOne_zero (hj : j ≤ n) :
    IsUnit (P.levelStepOperatorOne n m j hj 0) := by
  rw [levelStepOperatorOne_zero]
  exact IsUnit.smul (Units.mk0 _ (inv_ne_zero (pow_ne_zero 2
    ((P.chainScales n m).spacing_pos 0).ne'))) (P.isUnit_levelDeltaAOne (hj.trans n.le_succ))

/-- **The part of `G₁(1, c)⁻¹` linear in the current is a Bloch vertex family** (Supplement
`S-prop:current-terms`(d)). -/
theorem exists_isBondBondFamily_levelStepDefectOne (n j : ℕ) (hj : j ≤ n) :
    ∃ s, P.IsBondBondFamily n (fun m c ↦ LinearMap.toContinuousLinearMap
      (P.levelStepDefectOne n m j hj (WithLp.toLp 2 c))) s ∧ ∀ p, s.f₀ p = 0 := by
  obtain ⟨_, h₁⟩ := P.exists_isBondBondFamily_levelDeltaPiOne n j hj
  obtain ⟨_, h₂⟩ := P.exists_isBondBondFamily_levelDelta2piOne n j hj
  -- the spacing of the fine lattice does not depend on the torus
  obtain ⟨a, ha⟩ : ∃ a, ∀ m, (P.chainScales n m).spacing 0 = a :=
    ⟨_, fun m ↦ P.chainScales_spacing_eq n m 0 0⟩
  have h := (((P.isBondBondFamily_hessianDifference_one n).sub h₁).const_smul a).sub h₂
  have he (m c) := (congrArg LinearMap.toContinuousLinearMap
    (P.levelStepDefectOne_eq_of_spacing (m := m) hj (ha m) (WithLp.toLp 2 c))).symm
  have hd := cast (congrArg (P.IsBondBondFamily n · _) (funext₂ he)) h
  refine ⟨_, hd.withSymbolZero_zero fun m _ ↦ ?_, fun _ ↦ rfl⟩
  exact (congrArg LinearMap.toContinuousLinearMap (P.levelStepDefectOne_zero hj)).trans (map_zero _)

/-- **`Δ_𝖺(1)` of the level as a constant Bloch vertex family** (Core `def:operators`(iv)), with an
invertible symbol. -/
theorem exists_isBondBondFamily_const_levelDeltaAOne (n j : ℕ) (hj : j ≤ n) :
    ∃ g, (∀ p, IsUnit (g p)) ∧ P.IsBondBondFamily n
      (fun m _ ↦ LinearMap.toContinuousLinearMap (P.levelDeltaAOne n m j))
      (BlochVertexSymbols.const g) := by
  have ht := hj.trans n.le_succ
  obtain ⟨g, hgc, hgp, hgpos, hg⟩ := P.exists_hasFibreSymbol_levelDeltaAOne n j ht
  refine ⟨g, fun p ↦ (hgpos p).isUnit, IsBlochVertexFamilyOn.const
    (C := fun m _ ↦ LinearMap.toContinuousLinearMap (P.levelDeltaAOne n m j))
    ?_ ?_ ?_ (fun m _ ↦ ?_) ?_⟩
  · exact fun m ↦ RealForm.isComplexification_translation _ _ _
  · exact fun m ↦ isComplexification_bondTranslationRep _ _
  · exact fun m ↦ isComplexification_bondTranslationRep _ _
  · have hr := isComplexification_bondTranslationRep
      ((P.towerTranslationHom n m 0).comp (AddMonoidHom.id _)) h𝔤
    refine (hr.isIntertwiningMap_extendHom_iff hr).1 ?_
    rw [RealForm.extendHom_self]
    exact P.isIntertwiningMap_translation_extend_levelDeltaAOne ht
  · exact hg.isTorusSymbolAlong_of_continuousOn hgp {0} hgc.continuousOn

/-- **`G₁(1, c)⁻¹` in a free current is a Bloch vertex family** (Supplement
`S-prop:current-terms`(d), `S-eq:g-one-inverse`), with an invertible symbol at `c = 0`. -/
theorem exists_isBondBondFamily_levelStepOperatorOne (n j : ℕ) (hj : j ≤ n) :
    ∃ s, P.IsBondBondFamily n (fun m c ↦ LinearMap.toContinuousLinearMap
      (P.levelStepOperatorOne n m j hj (WithLp.toLp 2 c))) s ∧ ∀ p, IsUnit (s.f₀ p) := by
  obtain ⟨g, hg, hA⟩ := P.exists_isBondBondFamily_const_levelDeltaAOne n j hj
  obtain ⟨s, hs, hs0⟩ := P.exists_isBondBondFamily_levelStepDefectOne n j hj
  obtain ⟨a, ha⟩ : ∃ a, ∀ m, (P.chainScales n m).spacing 0 = a :=
    ⟨_, fun m ↦ P.chainScales_spacing_eq n m 0 0⟩
  have ha0 : (a ^ 2)⁻¹ ≠ 0 :=
    inv_ne_zero (pow_ne_zero 2 (ha 0 ▸ ((P.chainScales n 0).spacing_pos 0).ne'))
  have h := (hA.const_smul (a ^ 2)⁻¹).add hs
  have he (m c) := (congrArg LinearMap.toContinuousLinearMap
    (P.levelStepOperatorOne_eq_of_spacing (m := m) hj (ha m) (WithLp.toLp 2 c))).symm
  refine ⟨_, cast (congrArg (P.IsBondBondFamily n · _) (funext₂ he)) h, fun p ↦ ?_⟩
  change IsUnit ((((a ^ 2)⁻¹ : ℝ) : ℂ) • g p + s.f₀ p)
  rw [hs0, add_zero]
  exact IsUnit.smul (Units.mk0 _ (Complex.ofReal_ne_zero.2 ha0)) (hg p)

/-- **`G₁(1, c)` in a free current is a Bloch vertex family** (Supplement
`S-prop:current-terms`(d)). -/
theorem exists_isBondBondFamily_ringInverse_levelStepOperatorOne (n j : ℕ) (hj : j ≤ n) :
    ∃ s, P.IsBondBondFamily n (fun m c ↦ LinearMap.toContinuousLinearMap
      (P.levelStepOperatorOne n m j hj (WithLp.toLp 2 c))⁻¹ʳ) s := by
  obtain ⟨s, hs, hu⟩ := P.exists_isBondBondFamily_levelStepOperatorOne n j hj
  refine ⟨s.ringInverse, ?_⟩
  simp only [LinearMap.toContinuousLinearMap_ringInverse]
  refine IsBlochVertexFamilyOn.ringInverse_of_isUnit (isShiftReading_torusSymbolRegularSet _) hs
    (.of_forall fun m _ ↦ ?_) fun x _ ↦ hu x.1
  exact (P.isUnit_levelStepOperatorOne_zero hj).map (Module.End.toContinuousLinearMap _)

end ZeroCouplingSetting

end CoreLean.WilsonLoop
