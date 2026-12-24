module

public import CoreLean.WilsonLoop.Core.LevelFunctionalClosedForm
public import CoreLean.WilsonLoop.Core.LevelLinearSetting

@[expose] public section

/-!
# The functionals of the levels of the chain on the Bloch cosets in closed form

Supplement `S-sec:symbols`, "Cosets", and Step 1 of `S-prop:one-loop-window`: on a Bloch block
`O = {𝒪, -𝒪}` with `𝒪 ≠ ℤp`, at the configuration `U(B)` in the Landau gauge for `B` near `0`, the
operators of the levels satisfy the hypotheses `S-eq:linear-setting`
(`eventually_isLinearGaugeSetting_chainLandauConfig`), so the functional `F_{j,𝒪}` of the level
`j` is the closed form of `S-eq:two-brackets`,

`F_{j,𝒪} = -½ log det S - ½ log det(D̄_jᵀ S⁻¹ D̄_j)`,  `S = Q_j (h + D Dᵀ)⁻¹ Q_jᵀ`,

all the operators restricted to the block (`IsLinearGaugeSetting.
levelFunctional_eq_feynmanLevelFunctional`).  This is the form of the functionals in which their
regularity in `B` (`ZeroCouplingSetting.contDiffAt_windowFunctional`) reduces to that of the
operators of the levels at `U(B)` and of the inverses and determinants of invertible operators.

## Main definitions

* `ZeroCouplingSetting.levelBlochFeynmanFunctional`: the closed form
  `feynmanLevelFunctional` of the blocks on `O` of `D = D̄_0`, `h`, `Q_j` and `D̄_j` at `U`.

## Main statements

* `ZeroCouplingSetting.levelBlochFunctional_eq_levelBlochFeynmanFunctional`: in the setting of
  the level `j` on the block, `F_{j,𝒪}(U)` is the closed form.
* `eventually_levelBlochFunctional_chainLandauConfig_eq`: **`F_{j,𝒪}(U(B))` is the closed form
  for `B` near `0`**, on every block `𝒪 ≠ ℤp` and at every level `j ≤ n + 1`.

## References

* Supplement `S-sec:symbols` ("Cosets"), `S-eq:linear-setting`, `S-def:level-functionals`,
  `S-eq:two-brackets`, `S-prop:one-loop-window` (Step 1).
-/

open Filter Representation
open scoped Topology

noncomputable section

namespace CoreLean.WilsonLoop

open _root_.CoreLean.GaugeGroup MultiscaleAverages

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}

namespace ZeroCouplingSetting

variable (P : ZeroCouplingSetting G L) {H : Type*} [AddCommGroup H] [Fintype H]

/-- **The functional `F_{j,𝒪}(U)` of the level `j` of the chain on the Bloch block `O` in closed
form** (Supplement `S-eq:two-brackets`, the second bracket, on the cosets as in `S-sec:symbols`):
`-½ log det S - ½ log det(D̄_jᵀ S⁻¹ D̄_j)`, `S = Q_j (h + D Dᵀ)⁻¹ Q_jᵀ`
(`feynmanLevelFunctional`), with the blocks on `O` of the gauge action `D = D̄_0`, of the gauge
invariant Hessian `h`, of the composite `Q_j` of the steps and of `D̄_j` at `U`, the translations
of the level `i` being indexed through `ψ i`.  It is `F_{j,𝒪}(U)` in the setting of the level
(`levelBlochFunctional_eq_levelBlochFeynmanFunctional`). -/
def levelBlochFeynmanFunctional (n m : ℕ) (ψ : ∀ j, H →+ Site (P.levelSize n m j))
    (ψ₀ : AddChar H ℂ) (U : Config N (P.chainScales n m).size) (j : ℕ)
    (O : Finset (AddChar H ℂ ⧸ AddSubgroup.zmultiples ψ₀)) : ℝ :=
  feynmanLevelFunctional
    (blochBlockMap (siteTranslationRep (ψ 0) G.lieInput_of_compactSpace)
      (bondTranslationRep (ψ 0) G.lieInput_of_compactSpace) ψ₀ (P.chainLevelGaugeAction n m U 0) O)
    (blochBlockMap (bondTranslationRep (ψ 0) G.lieInput_of_compactSpace)
      (bondTranslationRep (ψ 0) G.lieInput_of_compactSpace) ψ₀
      (P.chainGaugeInvariantHessian n m U) O)
    (blochBlockMap (bondTranslationRep (ψ 0) G.lieInput_of_compactSpace)
      (bondTranslationRep (ψ j) G.lieInput_of_compactSpace) ψ₀
      (seqComp (P.chainLevelStep n m U) j) O)
    (blochBlockMap (siteTranslationRep (ψ j) G.lieInput_of_compactSpace)
      (bondTranslationRep (ψ j) G.lieInput_of_compactSpace) ψ₀ (P.chainLevelGaugeAction n m U j) O)

variable {P}

/-- **`F_{j,𝒪}(U)` in closed form** (Supplement `S-eq:two-brackets` on the block `O`): in the
setting `S-eq:linear-setting` of the level `j` on the block (`IsLevelBlochLinearSetting`), the
functional of the level is `levelBlochFeynmanFunctional`
(`IsLinearGaugeSetting.levelFunctional_eq_feynmanLevelFunctional`). -/
theorem levelBlochFunctional_eq_levelBlochFeynmanFunctional {n m : ℕ}
    {ψ : ∀ j, H →+ Site (P.levelSize n m j)} {ψ₀ : AddChar H ℂ}
    {U : Config N (P.chainScales n m).size} {j : ℕ}
    {O : Finset (AddChar H ℂ ⧸ AddSubgroup.zmultiples ψ₀)}
    (hS : P.IsLevelBlochLinearSetting n m ψ ψ₀ U j O) :
    P.levelBlochFunctional n m ψ ψ₀ U j O = P.levelBlochFeynmanFunctional n m ψ ψ₀ U j O :=
  IsLinearGaugeSetting.levelFunctional_eq_feynmanLevelFunctional hS

end ZeroCouplingSetting

/-- **The functionals of the levels on the cosets at `U(B)` in closed form** (Supplement
`S-sec:symbols`, "Cosets", with `S-eq:two-brackets`): in the regime, on every torus of the chain
which admits the step `n + 1`, for the real fields `B` of `T^{(n+1)}` near `0`, for every finite
group `H` acting on `T^{(n+1)}` by the translations `θ` and every character `ψ₀` of `H` whose kernel
`T_p` fixes `B`, on every block `O = {𝒪, -𝒪}` with `𝒪 ≠ ℤp` and at every level `j ≤ n + 1`,
`F_{j,𝒪}(U(B)) = -½ log det S - ½ log det(D̄_jᵀ S⁻¹ D̄_j)`, `S = Q_j (h + D Dᵀ)⁻¹ Q_jᵀ`
(`levelBlochFunctional_eq_levelBlochFeynmanFunctional` in the setting of
`eventually_isLinearGaugeSetting_chainLandauConfig`). -/
theorem eventually_levelBlochFunctional_chainLandauConfig_eq [ConnectedSpace G.carrier] :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∀ n m : ℕ,
      (P.chainScales n m).AdmitsStep (L ^ P.e) (n + 1) →
        ∀ᶠ B in 𝓝 0, ∀ {H : Type*} [AddCommGroup H] [Fintype H]
          (θ : H →+ Site ((P.chainScales n m).cellNum (n + 1))) (ψ₀ : AddChar H ℂ),
          (∀ y ∈ ψ₀.ker, (LatticeSymm.translation (θ y)).fieldEquiv _ B = B) →
            ∀ O ∈ ψ₀.nonzeroBlochPairs, ∀ j ≤ n + 1,
              P.levelBlochFunctional n m (fun j ↦ (P.towerTranslationHom n m j).comp θ) ψ₀
                  (P.chainLandauConfig n m B) j O =
                P.levelBlochFeynmanFunctional n m (fun j ↦ (P.towerTranslationHom n m j).comp θ)
                  ψ₀ (P.chainLandauConfig n m B) j O := by
  filter_upwards [eventually_isLinearGaugeSetting_chainLandauConfig] with P hset n m hm
  filter_upwards [hset n m hm] with B hB H _ _ θ ψ₀ hθ O hO j hj
  exact ZeroCouplingSetting.levelBlochFunctional_eq_levelBlochFeynmanFunctional
    (hB θ ψ₀ hθ O hO j hj)

end CoreLean.WilsonLoop
