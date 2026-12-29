module

public import CoreLean.WilsonLoop.Core.LevelCovarianceVertexFamilies

/-!
# The families of the split of the top level are vertex families

Supplement `S-prop:top-level` (a)–(d), `S-eq:top-split`, `S-lem:top-taylor`, `S-sec:symbols`
("Cosets", "Symbols"): along the configuration `U(B)` in the Landau gauge, the transverse form
`A₁ = P_T Δ̃_j P_T + Q(1)` and the transverse projection `A₂ = P_T (1 - Q) P_T + Q(1)` of the split
of the level `j ≤ n + 1` (`levelSplitFormFamily`, `levelSplitProjFamily`), `P_T = 1 - Q(1)`, are
vertex families along the chain (`IsVertexFamilyAlong`).  They are built by the rules of the vertex
families from those of `Core/LevelGaugeVertexFamilies.lean`,
`Core/LevelFeynmanVertexFamilies.lean` and `Core/LevelCovarianceVertexFamilies.lean`:

* the projection of the cosets `Q = D̄_j Γ₀⁻¹ D̄_jᵀ` (`levelRangeProjFamily`), with the symbol
  `R(p')` at `0`, the orthogonal projection onto the range of `σ(p')` (`levelRangeProjSymbol`);
* the transverse form of the cosets `Δ̃_j = S̃⁻¹ - S̃⁻¹ D̄_j Γ̃_j⁻¹ D̄_jᵀ S̃⁻¹`
  (`levelTransverseFormFamily`);
* the fixed projections `P_T` and `Q(1)`, constant families (`IsVertexFamilyAlong.const`,
  `IsVertexFamilyAlong.add_const`) with the symbols `1 - R(p')` and `R(p')`.

The symbols at `0` are those of the operators at `U = 1`: `1` for `A₂(1)`, whose fibres are
`(1 - R)³ + R = 1` off the coset `ℤp` (`levelRangeProjSymbol_comp_self`), and
`(1 - R) δ (1 - R) + R` for `A₁(1)`, `δ` the symbol of `Δ̃_j(1)`, invertible off `p' ≡ 0`
(`isUnit_levelSplitFormSymbol`; `S-prop:top-level` (c): `γ'₀ |p̂|² ≤ Δ⁰(p)`).

## Main definitions

* `ZeroCouplingSetting.levelTransverseFormFamily`: `B ↦ Δ̃_j(U(B))`.

## Main statements

* `ZeroCouplingSetting.eventually_exists_isVertexFamilyAlong_levelTransverseFormFamily`.
* `ZeroCouplingSetting.isTorusSymbolAlong_blochFibre_extend_cosetLevelSplitProj_one`,
  `ZeroCouplingSetting.exists_isTorusSymbolAlong_cosetLevelSplitForm_one`: the symbols of `A₂(1)`
  and `A₁(1)`.
* `ZeroCouplingSetting.eventually_exists_isVertexFamilyAlong_levelSplitProjFamily`,
  `ZeroCouplingSetting.eventually_exists_isVertexFamilyAlong_levelSplitFormFamily`: **the
  transverse projection and the transverse form of the split are vertex families**.

## References

* Supplement (`BALABAN_SUPPLEMENT.tex`) `S-prop:top-level` (a)–(d), `S-eq:top-split`,
  `S-eq:top-vertices`, `S-lem:top-taylor`, `S-sec:symbols` ("Cosets", "Symbols").
-/

@[expose] public section

open Filter Representation
open scoped Topology

noncomputable section

namespace CoreLean.WilsonLoop

namespace ZeroCouplingSetting

open GaugeGroup
open scoped TowerAction LinearMap.ModuleTopology

attribute [local instance] AddAction.prodSnd

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}
  (P : ZeroCouplingSetting G L)

/-- The real form `PiLp 2 (D → 𝔤)` of the `𝔤^c`-valued functions on `D`. -/
local notation "cellForm" D =>
  RealForm.piLp (fun _ : D ↦ LieSpace.realForm G.lieInput_of_compactSpace) 2

/-- The complexified Lie algebra `𝔤^c`, the values of the complex fields. -/
local notation "𝔤ᶜ" => G.lieCSubmodule G.lieInput_of_compactSpace

/-! ### The families -/

/-- **The family of the transverse form of the cosets of the level `j` at `q`** (Supplement
`S-prop:top-level` (a), the form `Δ_k` on the transverse fields): `B ↦ Δ̃_j(U(B))`
(`cosetLevelTransverseForm`). -/
abbrev levelTransverseFormFamily (n m : ℕ) (q : Site ((P.chainScales n m).cellNum (n + 1)))
    (j : ℕ) :
    (Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) → LieSpace G.lieInput_of_compactSpace) →
      LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelSize n m j)) →L[ℝ]
        LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelSize n m j)) :=
  configFamily (P.chainLandauConfig n m)
    (P.cosetLevelTransverseForm n m (AddMonoidHom.id _) (planeWave q) · j)

/-- **The family of the transverse form of the cosets is
`B ↦ S̃⁻¹ - S̃⁻¹ D̄_j Γ̃_j⁻¹ D̄_jᵀ S̃⁻¹`** (`cosetLevelTransverseForm`,
`LinearMap.regularisedSchurComplement`, with the ghost operator of the cosets
`Γ̃_j = D̄_jᵀ S̃⁻¹ D̄_j + P₀`). -/
theorem levelTransverseFormFamily_eq_comp (n m : ℕ)
    (q : Site ((P.chainScales n m).cellNum (n + 1))) (j : ℕ)
    (b : Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) →
      LieSpace G.lieInput_of_compactSpace) :
    P.levelTransverseFormFamily n m q j b =
      Ring.inverse (P.levelCovarianceFamily n m q j b) -
        (Ring.inverse (P.levelCovarianceFamily n m q j b)).comp
          ((P.levelGaugeActionFamily n m j b).comp
            ((Ring.inverse (P.levelGhostFamily n m q j b)).comp
              ((P.levelAdjointGaugeActionFamily n m j b).comp
                (Ring.inverse (P.levelCovarianceFamily n m q j b))))) := by
  refine ContinuousLinearMap.coe_injective ?_
  simp only [ContinuousLinearMap.toLinearMap_sub, ContinuousLinearMap.toLinearMap_comp,
    coe_ringInverse_configFamily, coe_configFamily, cosetLevelTransverseForm,
    LinearMap.regularisedSchurComplement, cosetLevelGhostOperator]

/-! ### The transverse form of the cosets -/

/-- **The transverse form of the cosets `Δ̃_j(U(B)) = S̃⁻¹ - S̃⁻¹ D̄_j Γ̃_j⁻¹ D̄_jᵀ S̃⁻¹` is a
vertex family along the chain** (Supplement `S-prop:top-level` (a)–(c), `S-sec:symbols`, "Symbols":
"inverses, projections, and Schur complements are taken fibrewise"): the covariance and the ghost
operator of the cosets are vertex families with symbols at `0` invertible off `p' ≡ 0`
(`eventually_exists_isVertexFamilyAlong_levelCovarianceFamily`,
`eventually_exists_isVertexFamilyAlong_levelGhostFamily`), so are their inverses
(`IsVertexFamilyAlong.ringInverse_of_isUnit`), and the composites and the difference
(`IsVertexFamilyAlong.comp`, `IsVertexFamilyAlong.sub`). -/
theorem eventually_exists_isVertexFamilyAlong_levelTransverseFormFamily
    [ConnectedSpace G.carrier] :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∀ n j : ℕ, ∀ hj : j ≤ n + 1,
      ∃ s : VertexSymbols (LieSpace G.lieInput_of_compactSpace)
          (Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - j)))) 𝔤ᶜ (Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - j)))) 𝔤ᶜ,
        IsVertexFamilyAlong atTop (fun m ↦ P.towerBondChart n m j hj)
          (fun m ↦ P.towerBondChart n m j hj) (fun m ↦ cellForm (Fin 4 × Site (P.levelSize n m j)))
          (fun m ↦ cellForm (Fin 4 × Site (P.levelSize n m j)))
          (fun m ↦ bondTranslationRep (P.towerTranslationHom n m j) G.lieInput_of_compactSpace)
          (fun m ↦ bondTranslationRep (P.towerTranslationHom n m j) G.lieInput_of_compactSpace)
          (fun m q ↦ P.levelTransverseFormFamily n m q j) s := by
  filter_upwards [eventually_exists_isVertexFamilyAlong_levelGaugeActionFamily,
    eventually_exists_isVertexFamilyAlong_levelAdjointGaugeActionFamily,
    eventually_exists_isVertexFamilyAlong_levelCovarianceFamily,
    eventually_exists_isVertexFamilyAlong_levelGhostFamily] with P hD hDa hS hΓ n j hj
  obtain ⟨d, -, hvD⟩ := hD n j hj
  obtain ⟨da, -, hvDa⟩ := hDa n j hj
  obtain ⟨s, hs, hvS⟩ := hS n j hj
  obtain ⟨g, hg, hvΓ⟩ := hΓ n j hj
  have hvSi := hvS.ringInverse_of_isUnit
    (.of_forall fun m _ ↦ isUnit_chainConfigFamily_zero_iff.2
      (isUnit_cosetLevelCovariance_one _ _ hj))
    fun p hp ↦ (hs p hp).isUnit
  have hvΓi := hvΓ.ringInverse_of_isUnit
    (.of_forall fun m _ ↦ isUnit_chainConfigFamily_zero_iff.2
      (isUnit_cosetLevelGhostOperator_one _ _ hj)) hg
  have hv := hvSi.sub (hvSi.comp (U' := 𝔤ᶜ) (hvD.comp (U' := 𝔤ᶜ) (hvΓi.comp (U' := 𝔤ᶜ)
    (hvDa.comp (U' := 𝔤ᶜ) hvSi))))
  simp only [← levelTransverseFormFamily_eq_comp] at hv
  exact ⟨_, hv⟩

/-! ### The symbols of the split at `U = 1` -/

/-- **The symbol of the transverse projection of the split at `U = 1` is `1`** (Supplement
`S-prop:top-level` (a): `Π_V → P_T` as `B → 0`, so that `P_T Π_V P_T` is the identity of `T₀` at
`B = 0`): along the chain, the fibre of the complex extension of
`A₂(1) = P_T (1 - Q(1)) P_T + Q(1)` (`cosetLevelSplitProj`) at the plane wave of a label `q' ∉ ℤq`
is eventually `1`.  The fibre of `Q(1)` is the orthogonal projection `R(p')`
(`isTorusSymbolAlong_blochFibre_extend_cosetLevelRangeProj_one`, `levelRangeProjSymbol_comp_self`),
`Q(1)` commutes with all the translations (`isIntertwiningMap_cosetLevelRangeProj_one`), so that
the fibre of `A₂(1)` is `(1 - R)³ + R = 1`. -/
theorem isTorusSymbolAlong_blochFibre_extend_cosetLevelSplitProj_one (n j : ℕ) (hj : j ≤ n + 1) :
    IsTorusSymbolAlong atTop (fun m ↦ (P.chainScales n m).cellNum (n + 1)) {0}
      (fun m q' q ↦ blochFibre (P.towerBondChart n m j hj) (P.towerBondChart n m j hj)
        (planeWave q') ((cellForm (Fin 4 × Site (P.levelSize n m j))).extend
          (P.cosetLevelSplitProj n m (AddMonoidHom.id _) (planeWave q) 1 j)))
      fun _ _ ↦ 1 where
  periodic_left _ _ _ _ := rfl
  periodic_right _ _ _ _ := rfl
  continuousOn := continuousOn_const
  eventually_apply_torusMomentum := by
    filter_upwards [(P.isTorusSymbolAlong_blochFibre_extend_cosetLevelRangeProj_one n j
      hj).eventually_apply_torusMomentum] with m hm q q' ⟨hq, hq'⟩
    set Q := P.cosetLevelRangeProj n m (AddMonoidHom.id _) (planeWave q) 1 j
    set e := cellForm (Fin 4 × Site (P.levelSize n m j))
    set c := P.towerBondChart n m j hj
    set R := P.levelRangeProjSymbol n j (torusMomentum q')
    have hQ : (translation ℂ 𝔤ᶜ _ _).IsIntertwiningMap (translation ℂ 𝔤ᶜ _ _) (e.extend Q) :=
      (isComplexification_bondTranslationRep _ _).isIntertwiningMap_extend
        (isIntertwiningMap_cosetLevelRangeProj_one (AddMonoidHom.id _) (planeWave q) hj)
    have hT : (translation ℂ 𝔤ᶜ _ _).IsIntertwiningMap (translation ℂ 𝔤ᶜ _ _) (1 - e.extend Q) :=
      ((translation ℂ 𝔤ᶜ _ _).isIntertwiningMap_id).sub hQ
    have hR : blochFibre c c (planeWave q') (1 - e.extend Q) = 1 - R := by
      rw [blochFibre_sub, Module.End.one_eq_id, blochFibre_id, ← hm q q' ⟨hq, hq'⟩]
      rfl
    have hRR : (1 - R) * (1 - R) = 1 - R := by
      rw [sub_mul, one_mul, mul_sub, mul_one, Module.End.mul_eq_comp,
        P.levelRangeProjSymbol_comp_self, sub_self, sub_zero]
    have hext : e.extend (P.cosetLevelSplitProj n m (AddMonoidHom.id _) (planeWave q) 1 j) =
        (1 - e.extend Q) * ((1 - e.extend Q) * (1 - e.extend Q)) + e.extend Q := by
      simp only [cosetLevelSplitProj, ← RealForm.extendAlgHom_apply, ← Module.End.mul_eq_comp,
        map_add, map_mul, map_sub, map_one, Q]
    simp only [hext, blochFibre_add, Module.End.mul_eq_comp]
    rw [(hT.comp hT).blochFibre_comp, hT.blochFibre_comp, hR, ← hm q q' ⟨hq, hq'⟩,
      ← Module.End.mul_eq_comp, ← Module.End.mul_eq_comp]
    change 1 = (1 - R) * ((1 - R) * (1 - R)) + R
    rw [hRR, hRR, sub_add_cancel]

/-- **The transverse form of the split at `U = 1` has a symbol, invertible off `p ≡ 0`**
(Supplement `S-prop:top-level` (c): "`Δ⁰` is the minimal form `Δ_k` … on transverse fields …
so `γ'₀ |p̂|² ≤ Δ⁰(p) ≤ γ'₁ |p̂|²`"; `S-sec:symbols`, "Symbols"): for every setting, every step
`n + 1` and level `j ≤ n + 1`, the fibres of the complex extension of
`A₁(1) = P_T Δ̃_j(1) P_T + Q(1)` (`cosetLevelSplitForm` at `U = 1`) at the plane waves of the
labels `q' ∉ ℤq` are, on the tori of the chain of large side, a function `f(p')` of the momentum
alone, periodic and continuous off `p' ≡ 0`, and `f(p')` is invertible at `p' ≢ 0`.

With `R(p)` the symbol of `Q(1)` (`levelRangeProjSymbol`), the orthogonal projection onto the
range of the symbol `σ(p)` of `D̄_j(1)`, `f = (1 - R) δ (1 - R) + R` (`levelSplitFormSymbol`) for
the symbol `δ = a - a σ (σ^* a σ)⁻¹ σ^* a` of `Δ̃_j(1)`, `a = s⁻¹` and `s` the symbol of the
covariance `S̃_j(1)` of the cosets (`exists_isTorusSymbolAlong_cosetLevelCovariance_one`,
`isTorusSymbolAlong_blochFibre_extend_cosetLevelSplitForm_one`); `s(p)` is positive definite at
`p ≢ 0`, so `f(p)` is invertible there (`isUnit_levelSplitFormSymbol`); the averages `Q_j(1)` are
onto on every torus (`ZeroCouplingSetting.surjective_seqComp_chainLevelStep_one`). -/
theorem exists_isTorusSymbolAlong_cosetLevelSplitForm_one (n j : ℕ) (hj : j ≤ n + 1) :
    ∃ f : EuclideanSpace ℝ (Fin 4) → Module.End ℂ (Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - j))) → 𝔤ᶜ),
      IsTorusSymbolAlong atTop (fun m ↦ (P.chainScales n m).cellNum (n + 1)) {0}
        (fun m q' q ↦ blochFibre (P.towerBondChart n m j hj) (P.towerBondChart n m j hj)
          (planeWave q') ((cellForm (Fin 4 × Site (P.levelSize n m j))).extend
            (P.cosetLevelSplitForm n m (AddMonoidHom.id _) (planeWave q) 1 j)))
        (fun p' _ ↦ f p') ∧
      ∀ p, 0 < momentumDist p → IsUnit (f p) := by
  obtain ⟨s, hs, hpos⟩ := P.exists_isTorusSymbolAlong_cosetLevelCovariance_one n j hj
  exact ⟨_, P.isTorusSymbolAlong_blochFibre_extend_cosetLevelSplitForm_one n j hj hs hpos,
    fun p hp ↦ P.isUnit_levelSplitFormSymbol n j hp (hpos p hp)⟩

/-! ### The transverse projection and the transverse form of the split -/

/-- **The fixed projection `P_T = 1 - Q(1)` has the symbol `1 - R(p')`**
(`isTorusSymbolAlong_blochFibre_extend_cosetLevelRangeProj_one`). -/
theorem isTorusSymbolAlong_blochFibre_extendHom_one_sub_cosetLevelRangeProj_one (n j : ℕ)
    (hj : j ≤ n + 1) :
    IsTorusSymbolAlong atTop (fun m ↦ (P.chainScales n m).cellNum (n + 1)) {0}
      (fun m q' q ↦ blochFibre (P.towerBondChart n m j hj) (P.towerBondChart n m j hj)
        (planeWave q') ((cellForm (Fin 4 × Site (P.levelSize n m j))).extendHom
          (cellForm (Fin 4 × Site (P.levelSize n m j)))
          (LinearMap.toContinuousLinearMap
            (1 - P.cosetLevelRangeProj n m (AddMonoidHom.id _) (planeWave q) 1 j) :
              LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelSize n m j)) →ₗ[ℝ]
                LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelSize n m j)))))
      fun p' _ ↦ 1 - P.levelRangeProjSymbol n j p' :=
  ((IsTorusSymbolAlong.const {0} 1).sub
    (P.isTorusSymbolAlong_blochFibre_extend_cosetLevelRangeProj_one n j hj)).congr
    (fun m q' q ↦ by
      have h1 : (cellForm (Fin 4 × Site (P.levelSize n m j))).extend 1 = 1 := by
        rw [Module.End.one_eq_id, Module.End.one_eq_id, RealForm.extend_id]
      rw [LinearMap.coe_toContinuousLinearMap, RealForm.extendHom_self, RealForm.extend_sub,
        blochFibre_sub, h1]
      simp only [Module.End.one_eq_id, blochFibre_id])
    fun _ _ ↦ rfl

/-- **The fixed projection `Q(1)` has the symbol `R(p')`**
(`isTorusSymbolAlong_blochFibre_extend_cosetLevelRangeProj_one`). -/
theorem isTorusSymbolAlong_blochFibre_extendHom_cosetLevelRangeProj_one (n j : ℕ)
    (hj : j ≤ n + 1) :
    IsTorusSymbolAlong atTop (fun m ↦ (P.chainScales n m).cellNum (n + 1)) {0}
      (fun m q' q ↦ blochFibre (P.towerBondChart n m j hj) (P.towerBondChart n m j hj)
        (planeWave q') ((cellForm (Fin 4 × Site (P.levelSize n m j))).extendHom
          (cellForm (Fin 4 × Site (P.levelSize n m j)))
          (LinearMap.toContinuousLinearMap
            (P.cosetLevelRangeProj n m (AddMonoidHom.id _) (planeWave q) 1 j) :
              LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelSize n m j)) →ₗ[ℝ]
                LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelSize n m j)))))
      fun p' _ ↦ P.levelRangeProjSymbol n j p' :=
  (P.isTorusSymbolAlong_blochFibre_extend_cosetLevelRangeProj_one n j hj).congr
    (fun m q' q ↦ by rw [LinearMap.coe_toContinuousLinearMap, RealForm.extendHom_self])
    fun _ _ ↦ rfl

/-- **The family of the transverse projection of the split is `B ↦ P_T (1 - Q) P_T + Q(1)`**
(`cosetLevelSplitProj`). -/
theorem levelSplitProjFamily_eq_comp (n m : ℕ) (q : Site ((P.chainScales n m).cellNum (n + 1)))
    (j : ℕ) (b : Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) →
      LieSpace G.lieInput_of_compactSpace) :
    P.levelSplitProjFamily n m q j b =
      (LinearMap.toContinuousLinearMap
          (1 - P.cosetLevelRangeProj n m (AddMonoidHom.id _) (planeWave q) 1 j)).comp
        ((1 - P.levelRangeProjFamily n m q j b).comp (LinearMap.toContinuousLinearMap
          (1 - P.cosetLevelRangeProj n m (AddMonoidHom.id _) (planeWave q) 1 j))) +
      LinearMap.toContinuousLinearMap
        (P.cosetLevelRangeProj n m (AddMonoidHom.id _) (planeWave q) 1 j) := by
  refine ContinuousLinearMap.coe_injective ?_
  simp only [ContinuousLinearMap.toLinearMap_add, ContinuousLinearMap.toLinearMap_comp,
    ContinuousLinearMap.toLinearMap_sub, ContinuousLinearMap.toLinearMap_one,
    LinearMap.coe_toContinuousLinearMap, coe_configFamily, cosetLevelSplitProj]

/-- **The family of the transverse form of the split is `B ↦ P_T Δ̃_j P_T + Q(1)`**
(`cosetLevelSplitForm`). -/
theorem levelSplitFormFamily_eq_comp (n m : ℕ) (q : Site ((P.chainScales n m).cellNum (n + 1)))
    (j : ℕ) (b : Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) →
      LieSpace G.lieInput_of_compactSpace) :
    P.levelSplitFormFamily n m q j b =
      (LinearMap.toContinuousLinearMap
          (1 - P.cosetLevelRangeProj n m (AddMonoidHom.id _) (planeWave q) 1 j)).comp
        ((P.levelTransverseFormFamily n m q j b).comp (LinearMap.toContinuousLinearMap
          (1 - P.cosetLevelRangeProj n m (AddMonoidHom.id _) (planeWave q) 1 j))) +
      LinearMap.toContinuousLinearMap
        (P.cosetLevelRangeProj n m (AddMonoidHom.id _) (planeWave q) 1 j) := by
  refine ContinuousLinearMap.coe_injective ?_
  simp only [ContinuousLinearMap.toLinearMap_add, ContinuousLinearMap.toLinearMap_comp,
    LinearMap.coe_toContinuousLinearMap, coe_configFamily, cosetLevelSplitForm]

/-- **The transverse projection of the split `A₂(U(B)) = P_T (1 - Q) P_T + Q(1)` is a vertex family
along the chain** (Supplement `S-prop:top-level` (a), (d), `S-sec:symbols`, "Symbols"), with the
symbol `1` at `0` (`isTorusSymbolAlong_blochFibre_extend_cosetLevelSplitProj_one`): `Q(U(B))` is
a vertex family (`eventually_exists_isVertexFamilyAlong_levelRangeProjFamily`), so is `1 - Q`
(`IsVertexFamilyAlong.one_sub`), `P_T` and `Q(1)` are constants commuting with the translations
(`isIntertwiningMap_cosetLevelRangeProj_one`, `IsVertexFamilyAlong.const`,
`IsVertexFamilyAlong.add_const`), and the composites are vertex families
(`IsVertexFamilyAlong.comp`). -/
theorem eventually_exists_isVertexFamilyAlong_levelSplitProjFamily [ConnectedSpace G.carrier] :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∀ n j : ℕ, ∀ hj : j ≤ n + 1,
      ∃ s : VertexSymbols (LieSpace G.lieInput_of_compactSpace)
          (Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - j)))) 𝔤ᶜ (Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - j)))) 𝔤ᶜ,
        s.f₀ = 1 ∧
        IsVertexFamilyAlong atTop (fun m ↦ P.towerBondChart n m j hj)
          (fun m ↦ P.towerBondChart n m j hj) (fun m ↦ cellForm (Fin 4 × Site (P.levelSize n m j)))
          (fun m ↦ cellForm (Fin 4 × Site (P.levelSize n m j)))
          (fun m ↦ bondTranslationRep (P.towerTranslationHom n m j) G.lieInput_of_compactSpace)
          (fun m ↦ bondTranslationRep (P.towerTranslationHom n m j) G.lieInput_of_compactSpace)
          (fun m q ↦ P.levelSplitProjFamily n m q j) s := by
  filter_upwards [eventually_exists_isVertexFamilyAlong_levelRangeProjFamily] with P hQ n j hj
  obtain ⟨r, -, hvQ⟩ := hQ n j hj
  have hQ₁ (m : ℕ) (q : Site ((P.chainScales n m).cellNum (n + 1))) :=
    isIntertwiningMap_cosetLevelRangeProj_one (P := P) (m := m) (AddMonoidHom.id _)
      (planeWave q) hj
  have hvT := IsVertexFamilyAlong.const (E := LieSpace G.lieInput_of_compactSpace)
    hvQ.isComplexification_left hvQ.isComplexification_left
    (fun m q ↦ ((bondTranslationRep (P.towerTranslationHom n m j)
      G.lieInput_of_compactSpace).isIntertwiningMap_id).sub (hQ₁ m q))
    (P.isTorusSymbolAlong_blochFibre_extendHom_one_sub_cosetLevelRangeProj_one n j hj)
  have hv := (hvT.comp (U' := 𝔤ᶜ) (hvQ.one_sub.comp (U' := 𝔤ᶜ) hvT)).add_const
    (fun m q ↦ hQ₁ m q) (P.isTorusSymbolAlong_blochFibre_extendHom_cosetLevelRangeProj_one n j hj)
  simp only [← levelSplitProjFamily_eq_comp] at hv
  exact ⟨_, rfl, hv.withSymbolAtOne (g₀ := fun _ ↦ 1) (by
    simpa only [RealForm.extendHom_self] using
      P.isTorusSymbolAlong_blochFibre_extend_cosetLevelSplitProj_one n j hj)⟩

/-- **The transverse form of the split `A₁(U(B)) = P_T Δ̃_j P_T + Q(1)` is a vertex family along
the chain** (Supplement `S-prop:top-level` (a)–(c), `S-sec:symbols`, "Symbols"), with a symbol at
`0` invertible off `p' ≡ 0` (`exists_isTorusSymbolAlong_cosetLevelSplitForm_one`): `Δ̃_j(U(B))` is a
vertex family (`eventually_exists_isVertexFamilyAlong_levelTransverseFormFamily`), `P_T` and `Q(1)`
are constants commuting with the translations (`IsVertexFamilyAlong.const`,
`IsVertexFamilyAlong.add_const`), and the composites are vertex families
(`IsVertexFamilyAlong.comp`). -/
theorem eventually_exists_isVertexFamilyAlong_levelSplitFormFamily [ConnectedSpace G.carrier] :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∀ n j : ℕ, ∀ hj : j ≤ n + 1,
      ∃ s : VertexSymbols (LieSpace G.lieInput_of_compactSpace)
          (Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - j)))) 𝔤ᶜ (Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - j)))) 𝔤ᶜ,
        (∀ p, 0 < momentumDist p → IsUnit (s.f₀ p)) ∧
        IsVertexFamilyAlong atTop (fun m ↦ P.towerBondChart n m j hj)
          (fun m ↦ P.towerBondChart n m j hj) (fun m ↦ cellForm (Fin 4 × Site (P.levelSize n m j)))
          (fun m ↦ cellForm (Fin 4 × Site (P.levelSize n m j)))
          (fun m ↦ bondTranslationRep (P.towerTranslationHom n m j) G.lieInput_of_compactSpace)
          (fun m ↦ bondTranslationRep (P.towerTranslationHom n m j) G.lieInput_of_compactSpace)
          (fun m q ↦ P.levelSplitFormFamily n m q j) s := by
  filter_upwards [eventually_exists_isVertexFamilyAlong_levelTransverseFormFamily] with P hΔ n j hj
  obtain ⟨t, hvΔ⟩ := hΔ n j hj
  obtain ⟨f, hf, hfu⟩ := P.exists_isTorusSymbolAlong_cosetLevelSplitForm_one n j hj
  have hQ₁ (m : ℕ) (q : Site ((P.chainScales n m).cellNum (n + 1))) :=
    isIntertwiningMap_cosetLevelRangeProj_one (P := P) (m := m) (AddMonoidHom.id _)
      (planeWave q) hj
  have hvT := IsVertexFamilyAlong.const (E := LieSpace G.lieInput_of_compactSpace)
    hvΔ.isComplexification_left hvΔ.isComplexification_left
    (fun m q ↦ ((bondTranslationRep (P.towerTranslationHom n m j)
      G.lieInput_of_compactSpace).isIntertwiningMap_id).sub (hQ₁ m q))
    (P.isTorusSymbolAlong_blochFibre_extendHom_one_sub_cosetLevelRangeProj_one n j hj)
  have hv := (hvT.comp (U' := 𝔤ᶜ) (hvΔ.comp (U' := 𝔤ᶜ) hvT)).add_const
    (fun m q ↦ hQ₁ m q) (P.isTorusSymbolAlong_blochFibre_extendHom_cosetLevelRangeProj_one n j hj)
  simp only [← levelSplitFormFamily_eq_comp] at hv
  exact ⟨_, hfu, hv.withSymbolAtOne (g₀ := f) (by
    simpa only [RealForm.extendHom_self] using hf)⟩

end ZeroCouplingSetting

end CoreLean.WilsonLoop
