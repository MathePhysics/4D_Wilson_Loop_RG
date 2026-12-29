module

public import CoreLean.WilsonLoop.Core.LevelBlochClosedForm
public import CoreLean.WilsonLoop.Core.LevelBlochNormalisationAnalytic

/-!
# The terms of the current on the Bloch cosets are analytic at `U(B)`

Supplement `S-eq:current-term` on the cosets and `S-prop:one-loop-window`, Step 1: on a Bloch block
`O = {𝒪, -𝒪}` with `𝒪 ≠ ℤp`, the term `𝒥^{(j)}_𝒪 = log Z^{(j)}_𝒪 - (F_{j+1,𝒪} - F_{j,𝒪})` of the
current of the level `j` at the configuration `U(B)` in the Landau gauge is real analytic in `B` at
`0`, along every continuous linear family of fields fixed by the translations `T_p`.  The
logarithm of the normalisation is analytic
(`eventually_analyticAt_levelBlochLogNormalisation_chainLandauConfig`), and near `0` the
functionals of the levels are their closed forms of `S-eq:two-brackets`
(`eventually_levelBlochFunctional_chainLandauConfig_eq`), which are analytic
(`eventually_analyticAt_levelBlochFeynmanFunctional_chainLandauConfig`).

This is the regularity of the terms of the current that the symbols read
(`S-lem:level-lift`(iv): `𝔣_{j+1}` is twice continuously differentiable near `0`), at the window
and at every level of the chain, through the change of chain.

## Main statements

* `ZeroCouplingSetting.eventually_analyticAt_levelBlochCurrentTerm_chainLandauConfig`: **the term
  `𝒥^{(j)}_𝒪(U(ℓ x))` of the current is real analytic in `x` at `0`.**

## References

* Supplement `S-eq:current-term`, `S-eq:two-brackets`, `S-prop:one-loop-window` (Step 1),
  `S-sec:symbols` ("Cosets"), `S-lem:level-lift`(iv).
-/

@[expose] public section

open Filter
open scoped Topology

noncomputable section

namespace CoreLean.WilsonLoop

open _root_.CoreLean.GaugeGroup

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}

namespace ZeroCouplingSetting

/-- **The term of the current on a coset is real analytic at `U(B)`** (Supplement
`S-eq:current-term` on the cosets, `S-prop:one-loop-window`, Step 1; `S-sec:symbols`, "Cosets":
"the operators are real-analytic functions of the link variables"): in the regime, on every torus
of the chain, along every continuous real linear family `x ↦ ℓ x`
of fields of `T^{(n+1)}`, for every finite group `H` acting on `T^{(n+1)}` by the translations `θ`
and every character `ψ₀` of `H` whose kernel `T_p` fixes every `ℓ x`, on every block
`O = {𝒪, -𝒪}` with `𝒪 ≠ ℤp`, at every level `j ≤ n` and for every family `φ` of translations of
the lattices `T^{(i+1)}` of the normalisations, `x ↦ 𝒥^{(j)}_𝒪(U(ℓ x))` (`levelBlochCurrentTerm`)
is real analytic at `0`.

The term is `log Z^{(j)}_𝒪 - (F_{j+1,𝒪} - F_{j,𝒪})` (`levelBlochCurrentTerm_eq`): the logarithm of
the normalisation is analytic
(`eventually_analyticAt_levelBlochLogNormalisation_chainLandauConfig`), and near `0` the
functionals are their closed forms (`eventually_levelBlochFunctional_chainLandauConfig_eq`),
which are analytic (`eventually_analyticAt_levelBlochFeynmanFunctional_chainLandauConfig`). -/
theorem eventually_analyticAt_levelBlochCurrentTerm_chainLandauConfig
    [ConnectedSpace G.carrier] :
    ∀ᶠ P : ZeroCouplingSetting G L in regime G L, ∀ n m : ℕ,
        ∀ {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
          (ℓ : F →L[ℝ] (Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) →
            LieSpace G.lieInput_of_compactSpace))
          {H : Type*} [AddCommGroup H] [Fintype H]
          (φ : ∀ i : ℕ, H →+ Site ((P.chainScales n m).cellNum (i + 1)))
          (θ : H →+ Site ((P.chainScales n m).cellNum (n + 1))) (ψ₀ : AddChar H ℂ),
          (∀ x, ∀ y ∈ ψ₀.ker, (LatticeSymm.translation (θ y)).fieldEquiv _ (ℓ x) = ℓ x) →
            ∀ O ∈ ψ₀.nonzeroBlochPairs, ∀ j ≤ n,
              AnalyticAt ℝ (fun x ↦ P.levelBlochCurrentTerm n m φ
                (fun i ↦ (P.towerTranslationHom n m i).comp θ) ψ₀
                (P.chainLandauConfig n m (ℓ x)) j O) 0 := by
  filter_upwards [eventually_analyticAt_levelBlochLogNormalisation_chainLandauConfig,
    eventually_levelBlochFunctional_chainLandauConfig_eq,
    eventually_analyticAt_levelBlochFeynmanFunctional_chainLandauConfig]
    with P hZ hF hA n m F _ _ ℓ H _ _ φ θ ψ₀ hθ O hO j hj
  have hℓ : Tendsto ℓ (𝓝 0) (𝓝 0) := ℓ.continuous.tendsto' 0 0 (map_zero ℓ)
  -- near `0` the functionals of the levels `j`, `j + 1` are their closed forms
  have hF' : ∀ i ≤ n + 1, (fun x ↦ P.levelBlochFunctional n m
      (fun i ↦ (P.towerTranslationHom n m i).comp θ) ψ₀ (P.chainLandauConfig n m (ℓ x)) i O) =ᶠ[𝓝 0]
      fun x ↦ P.levelBlochFeynmanFunctional n m (fun i ↦ (P.towerTranslationHom n m i).comp θ) ψ₀
        (P.chainLandauConfig n m (ℓ x)) i O := fun i hi ↦
    (hℓ.eventually (hF n m)).mono fun x hx ↦ hx θ ψ₀ (hθ x) O hO i hi
  simp only [P.levelBlochCurrentTerm_eq _ _ _ _ hj]
  exact (hZ n m ℓ j hj (φ j) ψ₀ O (Finset.mem_of_mem_erase hO)).sub
    (((hA n m ℓ θ ψ₀ hθ O hO (j + 1) (by omega)).congr (hF' (j + 1) (by omega)).symm).sub
      ((hA n m ℓ θ ψ₀ hθ O hO j (by omega)).congr (hF' j (by omega)).symm))

end ZeroCouplingSetting

end CoreLean.WilsonLoop
