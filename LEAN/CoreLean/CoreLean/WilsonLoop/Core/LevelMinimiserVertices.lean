module

public import CoreLean.WilsonLoop.Core.ConstrainedMinimiserVertices
public import CoreLean.WilsonLoop.Core.LevelDelta2Current

/-!
# The vertices of the minimiser `H` of a level

The operator `H = G_π Q^* (Q G_π Q^*)⁻¹` of Core `def:landau-operators`(iii), of the old sequence of
a level `j` at the pair `(V, J(V))`, `V = e^{iz}`, is formed from `G_π⁻¹ = Δ_𝖺 - Δ'_π` and the
average `Q` by composites, transposes and inverses.  Both are Bloch vertex families with symbols at
every pair of labels, and at the trivial configuration `Δ_𝖺` and `Q Δ_𝖺⁻¹ Q^*` have positive
definite symbols at every momentum, `p ≡ 0` included.  So the vertices of `H` have symbols at every
pair of labels too (Supplement `S-sec:symbols`: "inverses ... are taken fibrewise").  The labels
`q' = q` are needed for the second derivative of the field `H(V)^* J(V)` in the correction
`Δ^{(2)}(V, J(V))`.

The symbols are continuous at `p ≡ 0` for a fixed step `n + 1`.  Nothing here is uniform in `n`.

## Main statements

* `ZeroCouplingSetting.eventually_hasFineBondBlochFibres_bareLevelGpiInverse`: the vertices of
  `G_π⁻¹`.
* `ZeroCouplingSetting.HasFineBondBlochFibres.exists_isBlochFibreFamilyAlong_constrainedMinimiser`:
  the vertices of the minimiser of a family of forms with symbols at every pair of labels.

## References

Core `def:landau-operators`(ii), (iii).  Supplement `S-sec:symbols` ("Symbols"),
`S-eq:vertex-symbols`, `S-prop:current-terms`(d) ("Regular factors").
-/

@[expose] public section

open Filter Representation
open scoped LinearMap.ModuleTopology Topology

noncomputable section

namespace CoreLean.WilsonLoop.ZeroCouplingSetting

open GaugeGroup
open scoped TowerAction LevelAction

attribute [local instance] AddAction.prodSnd

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}

local notation "h𝔤" => G.lieInput_of_compactSpace
local notation "𝔤ᶜ" => G.lieCSubmodule h𝔤
local notation "𝔤ᵣ" => LieSpace.realForm h𝔤
local notation "cellForm " D:max => RealForm.piLp (fun _ : D ↦ 𝔤ᵣ) 2

/-- **The vertices of `G_π⁻¹ = Δ_𝖺 - Δ'_π`** of the old sequence of the level `j` (Core
`def:landau-operators`(ii)), in the regime, with symbols at every pair of labels. -/
theorem eventually_hasFineBondBlochFibres_bareLevelGpiInverse [ConnectedSpace G.carrier] :
    ∀ᶠ P in regime G L, ∀ n j : ℕ, ∀ hj : j ≤ n,
      P.HasFineBondBlochFibres n fun m ↦ bareMapFamily h𝔤 (P.levelGpiInverseAt n m j hj) := by
  filter_upwards [eventually_hasFineBondBlochFibres_bareLevelDeltaPi] with P h n j hj
  exact ((P.hasFineBondBlochFibres_bareLevelDeltaA n j hj).sub (h n j hj)).congr <|
    .of_forall fun m ↦ .of_forall fun z ↦ by
      simp only [bareMapFamily, levelGpiInverseAt_eq_sub, map_sub]

/-- **The vertices of a constrained minimiser of a level** (Core `def:landau-operators`(iii), (iv);
Supplement `S-sec:symbols`, `S-eq:vertex-symbols`): for operators `T(V)` on the fine `1`-forms whose
vertices have symbols at every pair of labels and which at the trivial configuration are `Δ_𝖺(1)`
(`levelDeltaAOne`, in the units of the fine lattice), the vertices of `T⁻¹ Q^* (Q T⁻¹ Q^*)⁻¹` have
symbols at every pair of labels.  They are continuous at `p ≡ 0` for the fixed step `n + 1`, with no
bound uniform in `n`. -/
theorem HasFineBondBlochFibres.exists_isBlochFibreFamilyAlong_constrainedMinimiser
    {P : ZeroCouplingSetting G L} {n j : ℕ} (hj : j ≤ n)
    {T : ∀ m, Config N (P.levelSize n m 0) →
      Module.End ℝ (LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelSize n m 0)))}
    (hT : P.HasFineBondBlochFibres n fun m ↦ bareMapFamily G.lieInput_of_compactSpace (T m))
    (h₁ : ∀ m, T m 1 = ((P.chainScales n m).spacing 0 ^ 2)⁻¹ • P.levelDeltaAOne n m j) :
    ∃ s : BlochVertexSymbols _ 𝔤ᶜ _ 𝔤ᶜ _ 𝔤ᶜ,
      IsBlochFibreFamilyAlong atTop (fun m ↦ P.levelBondChart n m j hj)
        (fun m ↦ P.towerBondChart n m 0 (Nat.zero_le _))
        (fun m ↦ P.towerBondChart n m 0 (Nat.zero_le _))
        (fun m ↦ cellForm (Fin 4 × Site (P.levelFineSize n m j)))
        (fun m ↦ cellForm (Fin 4 × Site (P.levelSize n m 0)))
        (fun m ↦ RealForm.pi fun _ : Fin 4 × Site (P.levelSize n m 0) ↦ 𝔤ᵣ)
        (fun m ↦ P.towerFieldRep n m 0) (fun m ↦ P.levelFineBondRep n m j)
        (fun m ↦ P.levelBondRep n m (.id _) 0)
        (fun m _ ↦ bareMapFamily h𝔤 fun V ↦
          (T m V).constrainedMinimiser (P.levelLayerAverageAt n m j hj V)) s := by
  have ht := hj.trans n.le_succ
  obtain ⟨g, hgc, hgp, hgpos, hg⟩ := P.exists_hasFibreSymbol_levelDeltaAOne n j ht
  obtain ⟨q, hqc, hqp, hqs, hq⟩ :=
    P.exists_hasFibreSymbol_surjective_levelLayerAverageAt_one n j hj
  obtain ⟨_, fT⟩ := hT
  obtain ⟨_, fQ⟩ := P.exists_isBlochFibreFamilyAlong_bareLevelLayerAverage n j hj
  have hs (m : ℕ) := pow_ne_zero 2 ((P.chainScales n m).spacing_pos 0).ne'
  have h1 (m : ℕ) : (expField h𝔤 1 (0 : Fin 4 × Site (P.levelSize n m 0) →
      LieSpace h𝔤)).toConfig = 1 := (congrArg _ (expField_zero h𝔤 1)).trans GField.toConfig_one
  have h0 (m : ℕ) : (P.chainScales n 0).spacing 0 ^ 2 • T m (expField h𝔤 1 0).toConfig =
      P.levelDeltaAOne n m j := by
    rw [h1, h₁, P.chainScales_spacing_eq n 0 m 0, smul_smul, mul_inv_cancel₀ (hs m), one_smul]
  have fT' := fT.const_smul ((P.chainScales n 0).spacing 0 ^ 2)
  simp only [bareMapFamily, ← map_smul] at fT'
  have fH := (fT'.withSymbolZero (g₀ := g) ?_).constrainedMinimiser (isShiftReading_univ _)
    (fQ.withSymbolZero (g₀ := q) ?_) (.of_forall fun m _ ↦ ?_) (fun x _ ↦ (hgpos x.1).isUnit)
    (.of_forall fun m _ ↦ ?_) fun x _ ↦ ((hgpos x.1).averageCovariance (hqs x.1)).isUnit
  · simp only [LinearMap.constrainedMinimiser_smul (hs 0)] at fH
    exact ⟨_, fH⟩
  · refine (hg.isTorusFibreSymbolAlong hgc hgp).congr (fun m _ _ ↦ ?_) fun _ _ ↦ rfl
    rw [LinearMap.coe_toContinuousLinearMap, h0, RealForm.extendHom_self]
  · refine (hq.isTorusFibreSymbolAlong hqc hqp).congr (fun m _ _ ↦ ?_) fun _ _ ↦ rfl
    simp only [bareMapFamily, LinearMap.coe_toContinuousLinearMap, h1]
  · rw [h0]
    exact P.isUnit_levelDeltaAOne ht
  · rw [h0, h1]
    exact (P.isPositive_levelDeltaAOne ht).isUnit_averageCovariance (P.isUnit_levelDeltaAOne ht)
      (P.surjective_levelLayerAverageAt_one hj)

end CoreLean.WilsonLoop.ZeroCouplingSetting
