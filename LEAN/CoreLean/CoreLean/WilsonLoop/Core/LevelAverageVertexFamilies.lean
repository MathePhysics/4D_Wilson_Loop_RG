module

public import CoreLean.WilsonLoop.Core.LevelGaugeVertexFamilies
public import CoreLean.WilsonLoop.Core.StencilBlochVertices
public import CoreLean.WilsonLoop.Core.StepBondStencil
public import CoreLean.WilsonLoop.Core.TowerAverageSymbol

/-!
# The averages of the levels along the chain are vertex families

Supplement `S-sec:symbols` ("Symbols"), `S-eq:two-brackets`, `S-prop:top-level` (b),
`S-eq:top-vertices`, `S-lem:top-taylor`: along the configuration `U(B)` in the Landau gauge of the
top level of the chain, the composite `Q_j(U(B)) = Q̃_{j-1}(U(B)) ⋯ Q̃_0(U(B))` of the steps of the
averages (`levelAverageFamily`) is a vertex family along the chain (`IsVertexFamilyAlong`), and so
its vertices have symbols (`eventually_exists_hasVertexSymbolsAlong_levelAverageFamily`).

Each step `Q̃_i(U) = L² Q(M^i(U))` is a function of the averaged configuration `M^i(U)` of its
level alone (`chainLevelStep_eq_chainLevelStepAt`): it is the step `Q̃(V)` at the configuration
`V = M^i(U)` of the lattice `T^{(i)}` (`levelStepAt`), real analytic in `V` near `1`
(`analyticAt_levelStepAt_apply`), so that the bare step `z ↦ Q̃(e^{iz})` is analytic at `0`
(`analyticAt_bareMapFamily_levelStepAt`).  Near `B = 0` on the large tori `M^i(U(B)) = e^{iΦ_i(B)}`
for the logarithmic coordinates `Φ_i` of the averaged configuration, so the chain rule for the
symbols of the vertices (`hasVertexSymbolsAlong_chainLevelConfigFamily`) gives the symbols of the
vertices of the step `B ↦ Q̃_i(U(B))` (`levelStepFamily`) from those of the Taylor coefficients of
`Φ_i` and those of the vertices of the bare step `z ↦ Q̃(e^{iz})` at the Bloch waves of the top
lattice (`exists_hasBlochVertexSymbolsAlong_bareChainLevelStep`: the bare step is a decimated
bond-local stencil, `isDecimatedBondLocalStencil_bareMapFamily_levelStepAt`).  With the symbol of
`Q̃_i(1)` at `0` and the covariance of the steps, each step is a vertex family
(`eventually_exists_isVertexFamilyAlong_levelStepFamily`), and the rule for composites
(`IsVertexFamilyAlong.comp`) gives the composite `Q_j`.

## Main definitions

* `ZeroCouplingSetting.chainLevelStepAt`: the step `Q̃(V)` (`levelStepAt`) at a configuration `V`
  of the level `j` of the chain.
* `ZeroCouplingSetting.levelStepFamily`, `ZeroCouplingSetting.levelAverageFamily`: the families
  `B ↦ Q̃_j(U(B))` and `B ↦ Q_j(U(B))`.

## Main statements

* `analyticAt_bareMapFamily_levelStepAt`: the bare step `z ↦ Q̃(e^{iz})` is real analytic at `0`.
* `ZeroCouplingSetting.eventually_exists_isVertexFamilyAlong_levelStepFamily`: each step is a
  vertex family along the chain.
* `ZeroCouplingSetting.exists_isVertexFamilyAlong_levelAverageFamily_of_levelStepFamily`: so are
  their composites.
* `ZeroCouplingSetting.eventually_exists_isVertexFamilyAlong_levelAverageFamily`: **`Q_j(U(B))` is a
  vertex family**, with a symbol at `0` onto at every momentum.
* `ZeroCouplingSetting.exists_hasBlochVertexSymbolsAlong_bareChainLevelStep`: the vertices of the
  bare step `z ↦ Q̃(e^{iz})` at the Bloch waves of the top lattice have symbols.
* `ZeroCouplingSetting.eventually_exists_hasVertexSymbolsAlong_levelAverageFamily`: the vertices
  of `Q_j(U(B))` have symbols.

## References

* Supplement (`BALABAN_SUPPLEMENT.tex`) `S-sec:symbols` ("Symbols"), `S-eq:two-brackets`,
  `S-prop:top-level` (b), `S-eq:top-vertices`, `S-lem:top-taylor`.
* Core `prop:relative-average`(i), `eq:composite-linear-part`.
-/

@[expose] public section

open Filter Representation
open scoped Topology Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open GaugeGroup MultiscaleAverages

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-! ### The bare step -/

section BareStep

variable {G : GaugeGroup N} (hG : G.LieInput) {h m k : ℕ}

/-- **The bare step `z ↦ Q̃(e^{iz})` is real analytic at `0`** (`analyticAt_levelStepAt_apply`,
`analyticAt_expField_apply`). -/
theorem analyticAt_bareMapFamily_levelStepAt [NeZero N] (j : ℕ) :
    AnalyticAt ℝ (bareMapFamily hG (levelStepAt hG h m k j)) 0 :=
  analyticAt_toContinuousLinearMap_iff.2 fun f ↦ analyticAt_levelStepAt_apply hG
    (fun σ w ↦ analyticAt_expField_apply hG 1 σ w 0)
    (by rw [expField_zero]; rfl) f

end BareStep

namespace ZeroCouplingSetting

open scoped TowerAction LinearMap.ModuleTopology

attribute [local instance] AddAction.prodSnd

variable [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}
  (P : ZeroCouplingSetting G L)

/-- The real form `PiLp 2 (D → 𝔤)` of the `𝔤^c`-valued functions on `D`. -/
local notation "cellForm" D =>
  RealForm.piLp (fun _ : D ↦ LieSpace.realForm G.lieInput_of_compactSpace) 2

/-- The complexified Lie algebra `𝔤^c`, the values of the complex fields. -/
local notation "𝔤ᶜ" => G.lieCSubmodule G.lieInput_of_compactSpace

/-! ### The steps of the chain -/

/-- **The step `Q̃(V)` at a configuration `V` of the level `j` of the chain** (`levelStepAt`), with
the scales of the chain. -/
abbrev chainLevelStepAt (n m j : ℕ) (V : Config N (P.levelSize n m j)) :
    LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelSize n m j)) →ₗ[ℝ]
      LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelSize n m (j + 1))) :=
  levelStepAt G.lieInput_of_compactSpace (P.chainScales n m).blockRadius (P.chainScales n m).mT
    (P.chainScales n m).k j V

/-- **`Q̃_j(U)` is the step at the averaged configuration `M^j(U)` of the chain.** -/
theorem chainLevelStep_eq_chainLevelStepAt (n m : ℕ) (U : Config N (P.chainScales n m).size)
    (j : ℕ) : P.chainLevelStep n m U j = P.chainLevelStepAt n m j (P.chainLevelConfig n m U j) :=
  rfl

variable {P} in
/-- **The steps of the chain are real analytic along analytic families through `1`**
(`analyticAt_levelStep_apply`), `j ≤ n`. -/
theorem analyticAt_chainLevelStep_apply {n m : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {V : E → Config N (P.chainScales n m).size} {p₀ : E}
    (hV : ∀ σ w, AnalyticAt ℝ (fun p ↦ ((V p σ w : GLN) : Mat)) p₀) (h1 : V p₀ = 1) {j : ℕ}
    (hj : j ≤ n) (f : LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelSize n m j))) :
    AnalyticAt ℝ (fun p ↦ P.chainLevelStep n m (V p) j f) p₀ :=
  analyticAt_levelStep_apply G.lieInput_of_compactSpace P.isLogRadius.pos
    P.isLogRadius.lt_one.le (P.analyticAt_towerConfig_apply hV)
    (by rw [h1, towerConfig, Config.cast_one]) (P.le_chainScales_k m (Nat.succ_le_succ hj)) f

variable {P} in
/-- **The averages of the levels are analytic** along analytic families of configurations of the
chain through `1` (`analyticAt_seqComp_levelStep_apply`). -/
theorem analyticAt_seqComp_chainLevelStep_apply {n m : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {V : E → Config N (P.chainScales n m).size} {p₀ : E}
    (hV : ∀ σ w, AnalyticAt ℝ (fun p ↦ ((V p σ w : GLN) : Mat)) p₀) (h1 : V p₀ = 1) {j : ℕ}
    (hj : j ≤ n + 1)
    (f : LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelSize n m 0))) :
    AnalyticAt ℝ (fun p ↦ seqComp (P.chainLevelStep n m (V p)) j f) p₀ :=
  analyticAt_seqComp_levelStep_apply G.lieInput_of_compactSpace P.isLogRadius.pos
    P.isLogRadius.lt_one.le (P.analyticAt_towerConfig_apply hV)
    (by rw [h1, towerConfig, Config.cast_one]) (P.le_chainScales_k m hj) f

/-! ### The families -/

/-- **The family of the step of the level `j`** (Supplement `S-prop:top-level` (b),
`S-sec:symbols`, "Symbols"): `B ↦ Q̃_j(U(B))`, the step from the `1`-forms of the level `j` to
those of the level `j + 1` at the configuration `U(B)` in the Landau gauge. -/
abbrev levelStepFamily (n m j : ℕ) :
    (Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) → LieSpace G.lieInput_of_compactSpace) →
      LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelSize n m j)) →L[ℝ]
        LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelSize n m (j + 1))) :=
  configFamily (P.chainLandauConfig n m) fun U ↦ P.chainLevelStep n m U j

/-- **The family of the averages of the level `j`** (Supplement `S-eq:two-brackets`, the average
`Q_j` of the covariance `S = Q_j (h + D Dᵀ)⁻¹ Q_jᵀ`; `S-prop:top-level` (b)): `B ↦ Q_j(U(B))`, the
composite of the steps of the levels at the configuration `U(B)` in the Landau gauge, from the
`1`-forms of the fine lattice to those of the level `j`. -/
abbrev levelAverageFamily (n m j : ℕ) :
    (Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) → LieSpace G.lieInput_of_compactSpace) →
      LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelSize n m 0)) →L[ℝ]
        LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelSize n m j)) :=
  configFamily (P.chainLandauConfig n m) fun U ↦ seqComp (P.chainLevelStep n m U) j

/-- **`Q_0(U(B))` is the identity.** -/
@[simp]
theorem levelAverageFamily_zero (n m : ℕ)
    (b : Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) → LieSpace G.lieInput_of_compactSpace) :
    P.levelAverageFamily n m 0 b = 1 :=
  rfl

/-- **`Q_{j+1}(U(B)) = Q̃_j(U(B)) Q_j(U(B))`** (Core `eq:composite-linear-part`). -/
theorem levelAverageFamily_succ (n m j : ℕ)
    (b : Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) → LieSpace G.lieInput_of_compactSpace) :
    P.levelAverageFamily n m (j + 1) b =
      (P.levelStepFamily n m j b).comp (P.levelAverageFamily n m j b) :=
  rfl

/-! ### The symbols of the vertices of the steps -/

/-- **The vertices of the bare step `z ↦ Q̃(e^{iz})` at the Bloch waves of the top lattice have
symbols** (Supplement `S-sec:symbols`, "Symbols": "for `N` larger than the ranges of the local
operators the fibre of each operator at `U = 1` is its infinite-volume symbol";
`S-eq:vertex-symbols`): for every step `n + 1` and level `j ≤ n`, the family of the steps
`Q̃(e^{iz})` at the configurations `e^{iz}` of the lattice `T^{(j)}` (`bareMapFamily`), read in the
charts of the bonds of `T^{(j)}` and of `T^{(j+1)}` by the cells of `T^{(n+1)}`, has symbols of its
vertices at the Bloch waves (`HasBlochVertexSymbolsAlong`).

The step at the bond `(μ, y)` of `T^{(j+1)}` is `L² Q(e^{iz})` at the bond `(μ, Ly)` of `T^{(j)}`,
a function of `z` on the bonds of the box of that bond alone, the same function on all the tori
which hold the box (`RelativeAverage.Qlin_eq_reference`): `z ↦ Q̃(e^{iz})` is a decimated
bond-local stencil (`isDecimatedBondLocalStencil_bareMapFamily_levelStepAt`) with the decimation
`y ↦ Ly` (`MultiscaleAverages.up_intCast`) and real analytic coefficients
(`analyticAt_bareStepCoeff`), so its vertices have the symbols `stencilBlochSymbol`,
`stencilBlochSymbol₂` of the stencil at the decimated offsets
(`hasStencilBlochVertexSymbolsAlong_of_isDecimatedBondLocalStencil`). -/
theorem exists_hasBlochVertexSymbolsAlong_bareChainLevelStep (n j : ℕ) (hj : j ≤ n) :
    ∃ g₁ g₁' g₁₀ g₂, HasBlochVertexSymbolsAlong atTop
      (fun m ↦ P.towerBondChart n m j (hj.trans n.le_succ))
      (fun m ↦ P.towerBondChart n m (j + 1) (Nat.succ_le_succ hj))
      (fun m ↦ P.towerBondChart n m j (hj.trans n.le_succ))
      (fun m ↦ cellForm (Fin 4 × Site (P.levelSize n m j)))
      (fun m ↦ cellForm (Fin 4 × Site (P.levelSize n m (j + 1))))
      (fun m ↦ RealForm.pi fun _ : Fin 4 × Site (P.levelSize n m j) ↦
        LieSpace.realForm G.lieInput_of_compactSpace)
      (fun m _ ↦ bareMapFamily G.lieInput_of_compactSpace (P.chainLevelStepAt n m j))
      g₁ g₁' g₁₀ g₂ := by
  -- the decimation `up` multiplies by `2 h + 1` with the block radius `h = (L - 1) / 2` of the
  -- chain, which is `(L - 1) / 2` for every `m` by definition (`blockRadius`, `chainScales_L`)
  refine ⟨_, _, _, _, (hasStencilBlochVertexSymbolsAlong_of_isDecimatedBondLocalStencil
    (L₀ := 2 * ((L - 1) / 2) + 1) (L := 2 * ((L - 1) / 2) + 1)
    (v := stepBoxOffset ((L - 1) / 2)) (κ := Prod.fst)
    (w := fun b ↦ stepBoxOffset ((L - 1) / 2) b.2)
    (C := bareStepCoeff G.lieInput_of_compactSpace ((L - 1) / 2))
    (ι₀ := fun m ↦
      up (P.chainScales n m).blockRadius (P.chainScales n m).mT (P.chainScales n m).k j)
    (ι := fun m ↦ up (P.chainScales n m).blockRadius (P.chainScales n m).mT (P.chainScales n m).k j)
    (P.tendsto_chainScales_cellNum n (n + 1))
    (fun m ↦ P.pow_mul_cellNum_eq_levelSize n m j (hj.trans n.le_succ))
    (fun m ↦ P.pow_mul_cellNum_eq_levelSize n m j (hj.trans n.le_succ))
    (fun m ↦ (P.towerChart_isAffineIntChart n m j _).prodSnd_isAffineIntOver _)
    (fun m ↦ (P.towerChart_isAffineIntChart n m (j + 1) _).prodSnd_isAffineIntOver _)
    (fun m ↦ (P.towerChart_isAffineIntChart n m j _).prodSnd_isAffineIntOver _)
    ?_ ?_ ?_ ?_ _ _ _).hasBlochVertexSymbolsAlong⟩
  · exact .of_forall fun _ z ↦ up_intCast (Nat.lt_succ_of_le hj) z
  · exact .of_forall fun _ z ↦ up_intCast (Nat.lt_succ_of_le hj) z
  · exact fun x μ ν ↦ (analyticAt_bareStepCoeff _ _ x μ ν).contDiffAt
  · exact .of_forall fun _ _ ↦
      isDecimatedBondLocalStencil_bareMapFamily_levelStepAt _ (Nat.lt_succ_of_le hj)

/-- **The vertices of the step `Q̃_j(U(B))` have symbols along the chain** (Supplement
`S-prop:top-level` (b), `S-eq:top-vertices`, with the Taylor coefficients of `S-lem:top-taylor` (i);
`S-sec:symbols`, "Symbols"): in the regime, for every step `n + 1` and level `j ≤ n`, the step is
the bare step `G(z) = Q̃(e^{iz})` of the level `j` at the logarithm `z = Φ_j(B)` of the averaged
configuration `M^j(U(B)) = e^{iΦ_j(B)}` (`chainLevelStep_eq_chainLevelStepAt`,
`eventually_chainLevelConfig_eq_expField`), so the chain rule
(`hasVertexSymbolsAlong_chainLevelConfigFamily`) gives the symbols of its vertices from those of
the Taylor coefficients of `Φ_j` (`eventually_exists_hasTaylorSymbolsAlong_chainLevelLogField`) and
of the vertices of `G` at the Bloch waves (`exists_hasBlochVertexSymbolsAlong_bareChainLevelStep`),
`G` being analytic at `0` (`analyticAt_bareMapFamily_levelStepAt`). -/
theorem eventually_exists_hasVertexSymbolsAlong_levelStepFamily [ConnectedSpace G.carrier] :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∀ n j : ℕ, ∀ hj : j ≤ n,
      ∃ s₁ s₁' s₂, HasVertexSymbolsAlong atTop
        (fun m ↦ P.towerBondChart n m j (hj.trans n.le_succ))
        (fun m ↦ P.towerBondChart n m (j + 1) (Nat.succ_le_succ hj))
        (fun m ↦ cellForm (Fin 4 × Site (P.levelSize n m j)))
        (fun m ↦ cellForm (Fin 4 × Site (P.levelSize n m (j + 1))))
        (fun m _ ↦ P.levelStepFamily n m j) s₁ s₁' s₂ := by
  filter_upwards [eventually_exists_hasTaylorSymbolsAlong_chainLevelLogField] with P hT n j hj
  obtain ⟨φ₁, φ₁', φ₂, hT⟩ := hT n j (hj.trans n.le_succ)
  obtain ⟨g₁, g₁', g₁₀, g₂, hS⟩ := P.exists_hasBlochVertexSymbolsAlong_bareChainLevelStep n j hj
  exact ⟨_, _, _, P.hasVertexSymbolsAlong_chainLevelConfigFamily (hj.trans n.le_succ) hT hS
    fun _ ↦ (analyticAt_bareMapFamily_levelStepAt _ _).contDiffAt⟩

/-! ### The vertex families -/

/-- **The step `Q̃_j(U(B))` is a vertex family along the chain** (Supplement `S-sec:symbols`,
"Symbols"; `S-prop:top-level` (b)), `j ≤ n`: its symbol at `0` is the symbol of `Q̃_j(1)`, the
symbol of a kernel of finite range (`exists_hasFibreSymbol_chainLevelStep_one`); it is analytic at
`0` (`analyticAt_chainLevelStep_apply`), covariant (`isTranslationCovariant_chainLevelStep`), and
its vertices have symbols (`eventually_exists_hasVertexSymbolsAlong_levelStepFamily`;
`IsVertexFamilyAlong.of_chainConfigFamily`). -/
theorem eventually_exists_isVertexFamilyAlong_levelStepFamily [ConnectedSpace G.carrier] :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∀ n j : ℕ, ∀ hj : j ≤ n,
      ∃ s : VertexSymbols (LieSpace G.lieInput_of_compactSpace)
          (Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - j)))) 𝔤ᶜ
          (Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - (j + 1))))) 𝔤ᶜ,
        IsVertexFamilyAlong atTop (fun m ↦ P.towerBondChart n m j (hj.trans n.le_succ))
          (fun m ↦ P.towerBondChart n m (j + 1) (Nat.succ_le_succ hj))
          (fun m ↦ cellForm (Fin 4 × Site (P.levelSize n m j)))
          (fun m ↦ cellForm (Fin 4 × Site (P.levelSize n m (j + 1))))
          (fun m ↦ bondTranslationRep (P.towerTranslationHom n m j) G.lieInput_of_compactSpace)
          (fun m ↦ bondTranslationRep (P.towerTranslationHom n m (j + 1))
            G.lieInput_of_compactSpace)
          (fun m _ ↦ P.levelStepFamily n m j) s := by
  filter_upwards [eventually_chainLandauConfig_translation,
    eventually_exists_hasVertexSymbolsAlong_levelStepFamily] with P hτ hvert n j hj
  obtain ⟨s₁, s₁', s₂, hv⟩ := hvert n j hj
  obtain ⟨S, κ, -, hq⟩ := P.exists_hasFibreSymbol_chainLevelStep_one n j hj
  exact ⟨⟨kernelSymbol S κ, s₁, s₁', s₂⟩, .of_chainConfigFamily (hτ n)
    (fun _ ↦ isComplexification_bondTranslationRep _ _)
    (fun _ ↦ isComplexification_bondTranslationRep _ _)
    (fun _ _ ↦ P.isTranslationCovariant_chainLevelStep (AddMonoidHom.id _) hj)
    (fun m _ ↦ analyticAt_chainLevelStep_apply (P.analyticAt_chainLandauConfig n m)
      (P.chainLandauConfig_zero n m) hj)
    (hq.isTorusSymbolAlong (fun ℓ hℓ p ↦ kernelSymbol_add_of_mem_cubicLattice S κ p hℓ)
      (continuous_kernelSymbol S κ).continuousOn) hv⟩

/-- **The composites of vertex families of steps are vertex families**: if the steps
`Q̃_i(U(B))`, `i ≤ n`, are vertex families along the chain, so is `Q_j(U(B)) = Q̃_{j-1} ⋯ Q̃_0`
for every `j ≤ n + 1`: `Q_0(U(B)) = 1` (`IsVertexFamilyAlong.one`) and
`Q_{j+1}(U(B)) = Q̃_j(U(B)) Q_j(U(B))` (`levelAverageFamily_succ`, `IsVertexFamilyAlong.comp`). -/
theorem exists_isVertexFamilyAlong_levelAverageFamily_of_levelStepFamily (n : ℕ)
    (hQ : ∀ j (hj : j ≤ n), ∃ s : VertexSymbols (LieSpace G.lieInput_of_compactSpace)
          (Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - j)))) 𝔤ᶜ
          (Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - (j + 1))))) 𝔤ᶜ,
        IsVertexFamilyAlong atTop (fun m ↦ P.towerBondChart n m j (hj.trans n.le_succ))
          (fun m ↦ P.towerBondChart n m (j + 1) (Nat.succ_le_succ hj))
          (fun m ↦ RealForm.piLp (fun _ : Fin 4 × Site (P.levelSize n m j) ↦
            LieSpace.realForm G.lieInput_of_compactSpace) 2)
          (fun m ↦ RealForm.piLp (fun _ : Fin 4 × Site (P.levelSize n m (j + 1)) ↦
            LieSpace.realForm G.lieInput_of_compactSpace) 2)
          (fun m ↦ bondTranslationRep (P.towerTranslationHom n m j) G.lieInput_of_compactSpace)
          (fun m ↦ bondTranslationRep (P.towerTranslationHom n m (j + 1))
            G.lieInput_of_compactSpace)
          (fun m _ ↦ P.levelStepFamily n m j) s) :
    ∀ j (hj : j ≤ n + 1), ∃ s : VertexSymbols (LieSpace G.lieInput_of_compactSpace)
      (Fin 4 × (Fin 4 → Fin (L ^ (n + 1)))) 𝔤ᶜ (Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - j)))) 𝔤ᶜ,
      IsVertexFamilyAlong atTop (fun m ↦ P.towerBondChart n m 0 (Nat.zero_le _))
        (fun m ↦ P.towerBondChart n m j hj) (fun m ↦ cellForm (Fin 4 × Site (P.levelSize n m 0)))
        (fun m ↦ cellForm (Fin 4 × Site (P.levelSize n m j)))
        (fun m ↦ bondTranslationRep (P.towerTranslationHom n m 0) G.lieInput_of_compactSpace)
        (fun m ↦ bondTranslationRep (P.towerTranslationHom n m j) G.lieInput_of_compactSpace)
        (fun m _ ↦ P.levelAverageFamily n m j) s
  | 0, _ => by
    have e : (fun m (_ : Site ((P.chainScales n m).cellNum (n + 1))) ↦
        P.levelAverageFamily n m 0) = fun _ _ _ ↦ 1 :=
      funext fun m ↦ funext fun _ ↦ funext (P.levelAverageFamily_zero n m)
    rw [e]
    exact ⟨_, .one fun m ↦ isComplexification_bondTranslationRep (P.towerTranslationHom n m 0)
      G.lieInput_of_compactSpace⟩
  | j + 1, hj => by
    obtain ⟨s, hs⟩ := exists_isVertexFamilyAlong_levelAverageFamily_of_levelStepFamily n hQ j
      (Nat.le_of_succ_le hj)
    obtain ⟨t, ht⟩ := hQ j (Nat.le_of_succ_le_succ hj)
    have e : (fun m (_ : Site ((P.chainScales n m).cellNum (n + 1))) ↦
        P.levelAverageFamily n m (j + 1)) = fun m _ b ↦
          (P.levelStepFamily n m j b).comp (P.levelAverageFamily n m j b) :=
      funext fun m ↦ funext fun _ ↦ funext (P.levelAverageFamily_succ n m j)
    rw [e]
    exact ⟨_, ht.comp (U' := 𝔤ᶜ) hs⟩

/-- **`Q_j(U(B))` is a vertex family along the chain** (Supplement `S-sec:symbols`, "Symbols";
`S-prop:top-level` (b)), with a symbol at `0` onto at every momentum: the steps are vertex
families (`eventually_exists_isVertexFamilyAlong_levelStepFamily`), hence so are their composites
(`exists_isVertexFamilyAlong_levelAverageFamily_of_levelStepFamily`), and the symbol at `0` may be
taken to be the symbol `q(p')` of `Q_j(1)`, onto at every momentum
(`exists_hasFibreSymbol_seqComp_chainLevelStep_one`, `IsVertexFamilyAlong.withSymbolAtOne`). -/
theorem eventually_exists_isVertexFamilyAlong_levelAverageFamily [ConnectedSpace G.carrier] :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∀ n j : ℕ, ∀ hj : j ≤ n + 1,
      ∃ s : VertexSymbols (LieSpace G.lieInput_of_compactSpace)
          (Fin 4 × (Fin 4 → Fin (L ^ (n + 1)))) 𝔤ᶜ (Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - j)))) 𝔤ᶜ,
        (∀ p, Function.Surjective (s.f₀ p)) ∧
        IsVertexFamilyAlong atTop (fun m ↦ P.towerBondChart n m 0 (Nat.zero_le _))
          (fun m ↦ P.towerBondChart n m j hj) (fun m ↦ cellForm (Fin 4 × Site (P.levelSize n m 0)))
          (fun m ↦ cellForm (Fin 4 × Site (P.levelSize n m j)))
          (fun m ↦ bondTranslationRep (P.towerTranslationHom n m 0) G.lieInput_of_compactSpace)
          (fun m ↦ bondTranslationRep (P.towerTranslationHom n m j) G.lieInput_of_compactSpace)
          (fun m _ ↦ P.levelAverageFamily n m j) s := by
  filter_upwards [eventually_exists_isVertexFamilyAlong_levelStepFamily] with P hQ n j hj
  obtain ⟨s, hs⟩ := P.exists_isVertexFamilyAlong_levelAverageFamily_of_levelStepFamily n (hQ n) j hj
  obtain ⟨q, hq, hc, hper, hsurj⟩ := P.exists_hasFibreSymbol_seqComp_chainLevelStep_one n j hj
  refine ⟨_, fun p ↦ ?_,
    hs.withSymbolAtOne (g₀ := q) (hq.isTorusSymbolAlong hper hc.continuousOn)⟩
  rw [VertexSymbols.withSymbolZero_f₀]
  exact hsurj p

/-- **The vertices of `Q_j(U(B))` have symbols along the chain** (Supplement `S-prop:top-level`
(b), `S-eq:top-vertices`, with the Taylor coefficients of `S-lem:top-taylor` (i), (ii);
`S-sec:symbols`, "Symbols"): in the regime, for every step `n + 1` and level `j ≤ n + 1`, the
vertices of first and second order of `B ↦ Q_j(U(B))` at the plane waves of the labels have fibres
on the cells of `T^{(n+1)}` which are, on the tori of the chain of large side, functions of the
momenta alone, periodic and continuous off their singular points (`HasVertexSymbolsAlong`): the
vertex part of `eventually_exists_isVertexFamilyAlong_levelAverageFamily`, from the steps
`Q̃_i(U(B))` through the rule for composites. -/
theorem eventually_exists_hasVertexSymbolsAlong_levelAverageFamily [ConnectedSpace G.carrier] :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∀ n j : ℕ, ∀ hj : j ≤ n + 1,
      ∃ s₁ s₁' s₂, HasVertexSymbolsAlong atTop (fun m ↦ P.towerBondChart n m 0 (Nat.zero_le _))
        (fun m ↦ P.towerBondChart n m j hj) (fun m ↦ cellForm (Fin 4 × Site (P.levelSize n m 0)))
        (fun m ↦ cellForm (Fin 4 × Site (P.levelSize n m j)))
        (fun m _ ↦ P.levelAverageFamily n m j) s₁ s₁' s₂ := by
  filter_upwards [eventually_exists_isVertexFamilyAlong_levelAverageFamily] with P h n j hj
  obtain ⟨s, -, hv⟩ := h n j hj
  exact ⟨_, _, _, hv.hasVertexSymbols⟩

end ZeroCouplingSetting

end CoreLean.WilsonLoop
