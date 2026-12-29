module

public import CoreLean.WilsonLoop.Core.LevelBlochGaugeFixing
public import CoreLean.WilsonLoop.Core.LevelBlockFinrank
public import CoreLean.WilsonLoop.Core.LevelCoordinateCharts
public import CoreLean.WilsonLoop.Core.OneLoopCosets
public import CoreLean.WilsonLoop.Core.WindowIdentity

/-!
# The parametrisation of the constraint of a step on a Bloch block

Supplement `S-prop:current-terms`, step (b) of its proof, on the tori of the chain.  The form of
the step at the current `0` lives on the star bonds `𝖻^*(𝕋)`, the bonds of `T^{(j)}` but the
central ones, which parametrise the constraint of the step (Core `def:unit-average`(iii)).  On
the Bloch block `O` of a coset `𝒪 ≠ ℤp` this file shows that

* the block of the star bonds has the dimension of the kernel of the block `Q̃_{j,O}` of the step:
  `dim (𝖻^*)_O + dim (T^{(j+1)} bonds)_O = dim (T^{(j)} bonds)_O`
  (`ZeroCouplingSetting.finrank_blochBlock_levelSets_starRep_add`), since there are as many
  central bonds as bonds of `T^{(j+1)}` and the translations act freely;
* the step `(Z_j, Δ_j, Ȳ_j, D̄_j, Q̃_j, P̃_j, D̄_{j+1})` of the blocks is a linear setting
  `S-eq:linear-setting` at the fields `U(B)` near `B = 0`
  (`ZeroCouplingSetting.eventually_isLinearGaugeSetting_levelBlochStep_windowConfig`).

With the congruence of positive definite forms
(`IsLinearGaugeSetting.exists_isGaugeFixedParametrisation`) these give a gauge-fixed
parametrisation of every positive definite form on the block of the star bonds.

## Main statements

* `ZeroCouplingSetting.levelSize_eq_cellNum`: the side of `T^{(j)}` is `cellNum j`.
* `ZeroCouplingSetting.card_starBonds_levelSets_add`: `|𝖻^*(𝕋)| + |𝖼(𝕋)| = |𝖻(𝕋)|`.
* `ZeroCouplingSetting.finrank_blochBlock_levelSets_starRep_add`,
  `ZeroCouplingSetting.finrank_blochBlock_levelSets_starRep_towerTranslationHom_add`: the
  dimensions of the blocks.
* `ZeroCouplingSetting.exists_levelBlochGaugeFixing_towerTranslationHom`: the gauge fixing of the
  blocks for the translations `T^{(n+1)}`.
* `ZeroCouplingSetting.eventually_isLinearGaugeSetting_levelBlochStep_windowConfig`: the setting
  of the step on the blocks at `U(B)`.

## References

* Supplement `S-prop:current-terms` (step (b)), `S-eq:linear-setting`, `S-cor:one-step`,
  `S-sec:symbols` ("Cosets").
* Core `def:unit-average`(iii), `def:step-setting`(ii).
-/

@[expose] public section

open Filter Finset Module Representation
open scoped Topology

noncomputable section

namespace CoreLean.WilsonLoop

variable {N : ℕ}

open _root_.CoreLean.GaugeGroup

variable [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}

namespace ZeroCouplingSetting

variable (P : ZeroCouplingSetting G L) {n m j : ℕ}

/-! ### The dimension of the block of the star bonds -/

/-- **The side of the lattice `T^{(j)}` of the chain is `cellNum j`** for `j ≤ n + 1`
(`Scales.cellNum_eq_nn`). -/
theorem levelSize_eq_cellNum (hj : j ≤ n + 1) :
    P.levelSize n m j = (P.chainScales n m).cellNum j :=
  (Scales.cellNum_eq_nn (P.le_chainScales_k m hj)).symm

/-- **The star bonds and the bonds of the block lattice make up the bonds of the fine lattice of
the step** (Core `def:step-setting`(ii)): `𝖻^*(𝕋)` is `𝖻(𝕋)` but the central bonds of the bonds
`𝖼(𝕋)` of `T^{(j+1)}` (`mem_starBonds_levelSets_iff`), one for each
(`unitCentralBond_injective`). -/
theorem card_starBonds_levelSets_add (n m j : ℕ) (hj : j ≤ n) :
    #(P.levelSets n m j hj).starBonds +
        Nat.card (Fin 4 × Site ((P.chainScales n m).cellNum (j + 1))) =
      Nat.card (Fin 4 × Site (P.levelFineSize n m j)) := by
  have hi := unitCentralBond_injective (m := (P.chainScales n m).cellNum (j + 1))
    (P.chainScales n m).odd_L
  have hs : (P.levelSets n m j hj).starBonds = (univ.image (unitCentralBond _))ᶜ := by
    ext b
    rw [P.mem_starBonds_levelSets_iff n m j hj b, mem_compl, mem_image]
    simp only [mem_univ, true_and]
  rw [hs, card_compl, card_image_of_injective _ hi, card_univ, Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card]
  exact Nat.sub_add_cancel (Fintype.card_le_of_injective _ hi)

/-- The bonds of the torus of side `k`: `|Fin 4 × Site k| = 4 k⁴`. -/
private theorem card_bonds (k : ℕ) : Nat.card (Fin 4 × Site k) = 4 * k ^ 4 := by
  rw [Nat.card_prod, Nat.card_fun, Nat.card_zmod, Nat.card_eq_fintype_card, Fintype.card_fin]

variable {H : Type*} [AddCommGroup H] [Fintype H]

/-- **The block of the star bonds has the dimension of the kernel of the step** (Supplement
`S-prop:current-terms`(b), "the constraint `δ(L Q̃ B')` is solved by the parametrisation
`B' = 𝒫 B''`"): for translations which act freely,
`dim (𝖻^*)_O + dim (T^{(j+1)} bonds)_O = dim (T^{(j)} bonds)_O`.  The dimensions of the blocks are
proportional to the numbers of the bonds (`CoordinateSets.finrank_blochBlock_starRep_mul_card`,
`finrank_blochBlock_bondTranslationRep_mul_card`), and these add up
(`card_starBonds_levelSets_add`). -/
theorem finrank_blochBlock_levelSets_starRep_add (hj : j ≤ n)
    {θ : H →+ Site ((P.chainScales n m).cellNum (n + 1))} (hθ : Function.Injective θ)
    (ψ₀ : AddChar H ℂ) (O : Finset (AddChar H ℂ ⧸ AddSubgroup.zmultiples ψ₀)) :
    finrank ℝ (((P.levelSets n m j hj).starRep (P.isTranslationInvariant_levelSets n m j hj)
          ((P.levelTranslationHom n m j).comp θ) (LieSpace G.lieInput_of_compactSpace)).blochBlock
          ψ₀ O) +
        finrank ℝ ((bondTranslationRep (P.towerTranslationFamily n m θ (j + 1))
          G.lieInput_of_compactSpace).blochBlock ψ₀ O) =
      finrank ℝ ((bondTranslationRep (P.towerTranslationFamily n m θ j)
        G.lieInput_of_compactSpace).blochBlock ψ₀ O) := by
  have h₀ := CoordinateSets.finrank_blochBlock_starRep_mul_card
    (E := LieSpace G.lieInput_of_compactSpace) (P.isTranslationInvariant_levelSets n m j hj)
    (φ := (P.levelTranslationHom n m j).comp θ) ((P.levelTranslationHom_injective hj).comp hθ)
    ψ₀ (P.chainScales n m).odd_L.pos O
  have h₁ := finrank_blochBlock_bondTranslationRep_mul_card G.lieInput_of_compactSpace
    (φ := P.towerTranslationFamily n m θ (j + 1))
    ((P.towerTranslationHom_injective (Nat.succ_le_succ hj)).comp hθ) ψ₀ O
  have h₂ := finrank_blochBlock_bondTranslationRep_mul_card G.lieInput_of_compactSpace
    (φ := P.towerTranslationFamily n m θ j)
    ((P.towerTranslationHom_injective (hj.trans n.le_succ)).comp hθ) ψ₀ O
  have hc := P.card_starBonds_levelSets_add n m j hj
  rw [card_bonds, card_bonds] at hc
  rw [card_bonds] at h₁ h₂
  have e₁ : P.levelSize n m (j + 1) = (P.chainScales n m).cellNum (j + 1) :=
    P.levelSize_eq_cellNum (Nat.succ_le_succ hj)
  have e₂ : P.levelSize n m j = P.levelFineSize n m j := P.levelSize_eq_L_mul_cellNum n m j hj
  refine Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := H)) ?_
  rw [add_mul, h₀, h₁, h₂, e₁, e₂, ← hc]
  ring

/-- **The block of the star bonds has the dimension of the kernel of the step**, for the
translations `T^{(n+1)}` themselves (`finrank_blochBlock_levelSets_starRep_add` at `θ = id`). -/
theorem finrank_blochBlock_levelSets_starRep_towerTranslationHom_add (hj : j ≤ n)
    (ψ₀ : AddChar (Site ((P.chainScales n m).cellNum (n + 1))) ℂ)
    (O : Finset (AddChar _ ℂ ⧸ AddSubgroup.zmultiples ψ₀)) :
    finrank ℝ (((P.levelSets n m j hj).starRep (P.isTranslationInvariant_levelSets n m j hj)
          (P.levelTranslationHom n m j) (LieSpace G.lieInput_of_compactSpace)).blochBlock ψ₀ O) +
        finrank ℝ ((bondTranslationRep (P.towerTranslationHom n m (j + 1))
          G.lieInput_of_compactSpace).blochBlock ψ₀ O) =
      finrank ℝ ((bondTranslationRep (P.towerTranslationHom n m j)
        G.lieInput_of_compactSpace).blochBlock ψ₀ O) :=
  P.finrank_blochBlock_levelSets_starRep_add hj (θ := AddMonoidHom.id _) Function.injective_id ψ₀ O

/-- **The gauge fixing of the blocks**, for the translations `T^{(n+1)}` themselves
(`exists_levelBlochGaugeFixing` at `θ = id`): a gauge fixing `A` of the residual gauge directions
on the block `O`, with the norms of the gauge-fixing map of the level. -/
theorem exists_levelBlochGaugeFixing_towerTranslationHom (hj : j ≤ n)
    {ψ₀ : AddChar (Site ((P.chainScales n m).cellNum (n + 1))) ℂ}
    {U : Config N (P.chainScales n m).size}
    (hU : ∀ y ∈ ψ₀.ker, P.IsTopTranslationInvariant n m U y)
    (hV : (P.levelUnitData n m j hj U).config.IsBlockRegular G (P.chainScales n m).L univ)
    (O : Finset (AddChar _ ℂ ⧸ AddSubgroup.zmultiples ψ₀)) :
    ∃ A : (bondTranslationRep (P.towerTranslationHom n m j)
        G.lieInput_of_compactSpace).blochBlock ψ₀ O →ₗ[ℝ]
        LinearMap.ker (P.levelBlochGaugeAverage n m (P.towerTranslationHom n m) ψ₀ U j O),
      (∀ x, ‖A x‖ = ‖P.levelGaugeFixingMap hj U x‖) ∧
      Function.Bijective (A ∘ₗ residualGauge
        (P.levelBlochGaugeAction n m (P.towerTranslationHom n m) ψ₀ U j O)
        (P.levelBlochGaugeAverage n m (P.towerTranslationHom n m) ψ₀ U j O)) :=
  exists_levelBlochGaugeFixing (θ := AddMonoidHom.id _) hj Function.injective_id hU hV O

/-! ### The setting of the step on the blocks -/

/-- **The step of the blocks is a linear setting at the fields of the cosets near `B = 0`**
(Supplement `S-cor:one-step` on the block, `S-sec:symbols`, "Cosets"): in the regime, on every
torus of the chain, at every level `j ≤ n`, every label `q` of `T^{(n+1)}` and every coset
`𝒪 ≠ ℤp` of `q`, the step `(Z_j, Δ_j, Ȳ_j, D̄_j, Q̃_j, P̃_j, D̄_{j+1})` of the blocks on `O`
satisfies the hypotheses `S-eq:linear-setting` at the fields `U(B)` near `B = 0`: the levels `j`
and `j + 1` do (`eventually_isLinearGaugeSetting_chainLandauConfig`), the operators commute with
the translations of the kernel of the plane wave (`eventually_act_levelLandauConfig_eq_self`), and
the step of two settings is a setting (`isLinearGaugeSetting_levelForm_blochBlockMap`). -/
theorem eventually_isLinearGaugeSetting_levelBlochStep_windowConfig [ConnectedSpace G.carrier] :
    ∀ᶠ (P : ZeroCouplingSetting G L) in ZeroCouplingSetting.regime G L, ∀ n m : ℕ,
        ∀ j ≤ n, ∀ q : Site ((P.chainScales n m).cellNum (n + 1)),
          ∀ O ∈ (planeWave q).nonzeroBlochPairs, ∀ᶠ B in 𝓝 0,
            IsLinearGaugeSetting
              (P.levelBlochGaugeAction n m (P.towerTranslationHom n m) (planeWave q)
                (P.windowConfig n m q B) j O)
              (P.levelBlochForm n m (P.towerTranslationHom n m) (planeWave q)
                (P.windowConfig n m q B) j O)
              (P.levelBlochStep n m (P.towerTranslationHom n m) (planeWave q)
                (P.windowConfig n m q B) j O)
              (P.levelBlochGaugeAverage n m (P.towerTranslationHom n m) (planeWave q)
                (P.windowConfig n m q B) j O)
              (blochBlockMap (siteTranslationRep (P.towerTranslationHom n m (j + 1)) _)
                (bondTranslationRep (P.towerTranslationHom n m (j + 1)) _) (planeWave q)
                (P.chainLevelGaugeAction n m (P.windowConfig n m q B) (j + 1)) O) := by
  filter_upwards [eventually_act_levelLandauConfig_eq_self,
    eventually_isKerIntertwining_chainLevelOperators_chainLandauConfig.{0},
    eventually_isLinearGaugeSetting_chainLandauConfig.{0}] with P hinv hint hset n m j hj q O hO
  have ht : Tendsto (planeWaveAverage (LieSpace G.lieInput_of_compactSpace) q) (𝓝 0) (𝓝 0) := by
    simpa using (planeWaveAverage (LieSpace G.lieInput_of_compactSpace) q).continuous.tendsto 0
  filter_upwards [ht.eventually (hinv n m n le_rfl), ht.eventually (hint n m),
    ht.eventually (hset n m)] with B hinvB hintB hsetB
  have hθ (y) (hy : y ∈ (planeWave q).ker) :
      (LatticeSymm.translation ((AddMonoidHom.id _) y)).fieldEquiv _
        (planeWaveAverage _ q B) = planeWaveAverage _ q B :=
    fieldEquiv_translation_planeWaveAverage hy B
  exact isLinearGaugeSetting_levelForm_blochBlockMap
    (Ps := P.chainLevelGaugeAverage n m (P.windowConfig n m q B))
    (fun i hi ↦ (hintB (AddMonoidHom.id _) (planeWave q) hθ).2.1 i (by omega))
    (fun i hi ↦ isKerIntertwining_chainLevelGaugeAverage (θ := AddMonoidHom.id _)
      (fun y hy ↦ hinvB y (hθ y hy)) (by omega))
    (hsetB (AddMonoidHom.id _) (planeWave q) hθ O hO j (by omega))
    (hsetB (AddMonoidHom.id _) (planeWave q) hθ O hO (j + 1) (by omega))

end ZeroCouplingSetting

end CoreLean.WilsonLoop
