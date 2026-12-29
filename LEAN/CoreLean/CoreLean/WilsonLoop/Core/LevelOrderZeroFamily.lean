module

public import CoreLean.WilsonLoop.Core.LevelFamilyChain

/-!
# The family of order zero of a level — `lem:zero-coupling-family`

[WL] `lem:zero-coupling-family` says that for every configuration `U` of the torus setting of the
step `j + 1` the sum `Σ_z 𝐄^{(j+1)}_0(U, z)` of the family of order zero of the step is
`log Z^{(j)}(U)` up to a constant (`eq:zero-coupling-family`), and Supplement
`S-lem:zero-order-family` that this family is a family of regular terms at the scale `j + 1`.
[WL] `lem:infinite-volume`(ii) adds that the families of two tori of the chain agree on the domains
which are small in the smaller torus (Core `lem:pair-terms`(iii)).

With the identity at every minimal configuration of the step
(`ZeroCouplingSetting.IsNormalisationFamily`, `Core/LevelMinimalOrbit.lean`), this file states the
three results together along the chain for the families without the covariance of the sum
(`ZeroCouplingSetting.exists_localRegularTerms_normalisationFamily_chain`,
`ZeroCouplingSetting.HasNormalisationFamilyChain`), as the part of order zero of the common
statement for the families of the levels (`ZeroCouplingSetting.exists_regularTerms_level_chain`,
`Core/LevelFamilyChain.lean`).  It derives from it the families of
regular terms which give the functionals of the levels, along the chain
(`ZeroCouplingSetting.exists_regularTerms_levelFunction_chain`) and on one torus
(`ZeroCouplingSetting.exists_regularTerms_levelFunction`), read in upstream's language in
`Core/LevelRegularTerms.lean`.  The covariance of the sum comes from the identity and the symmetry
of `Z^{(j)}` (`ZeroCouplingSetting.IsNormalisationFamily.sumCovariant`, our own route; the
Supplement proves (iv) by the limit of vanishing threshold of the whole family).  The identity at
the moved minimiser `U_{j+1}(e^{iB})` near `0` (`IsLevelFamily`) is the identity at one minimal
configuration: for `B` near `0` the moved minimiser is upstream's minimal field of the sequence
`Ω_1 = ⋯ = Ω_{j+1} = 𝕋` (`fullSeq`) for the data `e^{iιB}`
(`ZeroCouplingSetting.eventually_minimalField_levelMinimiser`), a gauge transform of the minimal
configuration of upstream's chart at the trivial pair.

## Main statements

* `CoreLean.WilsonLoop.ZeroCouplingSetting.exists_localRegularTerms_normalisationFamily_chain`:
  [WL] `lem:zero-coupling-family` and `lem:infinite-volume`(ii) with Supplement
  `S-lem:zero-order-family`, along the chain, for the properties of `def:regular-terms` other than
  the covariance of the sum.
* `CoreLean.WilsonLoop.ZeroCouplingSetting.exists_regularTerms_levelFunction_chain`,
  `exists_regularTerms_levelFunction`: the functionals of the levels are sums of regular terms,
  along the chain with the agreement on the small domains, and on one torus.

## Implementation notes

* The minimal configurations of `IsNormalisationFamily` are those of `def:regular-terms`(iv):
  upstream's `MinimalField` of the sequence `fullSeq` with the constant `a^v_0` of the pair
  setting, for the data `e^{iB}` with `B` real and `‖B‖_∞ ≤ ε` (`IsSmallMinimal`).  The source
  states `eq:zero-coupling-family` at the configurations of the torus setting, the minimal
  configurations in the axial gauge; the others are their
  transforms by `𝒢_𝐁` (Core `thm:minimiser`(ii)), at which both sides take the same values, by
  the gauge invariance of the terms (`def:regular-terms`(ii)) and of `Z^{(j)}` (the proof of
  Supplement `S-prop:gaussian-total`).  In Lean the invariance of `Z^{(j)}`
  (`gaussianNormalisation_gauge`) needs the transports read by the form of the step to be means.
  They are at the moved minimiser for `B` near `0`
  (`eventually_hasMeanTransports_levelUnitData_levelMinimiser`), hence along its whole orbit
  under `𝒢_𝐁` (`hasMeanTransports_torusUnitData_gauge_iff`).  The identity at every minimal
  configuration is the form from which the covariance of the sum (`def:regular-terms`(iv))
  follows by the symmetry of `Z^{(j)}` (`gaussianNormalisation_latticeSymm`).
* `Z^{(j)}` is `levelNormalisation`, read at the configuration of the fine lattice of the torus
  of the chain (`size_eq_N0_levelSeqDom`); the constant absorbs the normalisation of the measure.

## References

* [WL] `lem:zero-coupling-family`, `eq:zero-coupling-family`, `lem:infinite-volume`(ii).
* Supplement `S-lem:zero-order-family`, `S-prop:gaussian-total`.
* Core `def:regular-terms`, `thm:minimiser`(ii), `thm:small-field-step`, `lem:pair-terms`(ii),
  (iii), `thm:background-field`(iii), `def:block-size`.
-/

@[expose] public section

open Set Filter
open scoped Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceIndex MultiscaleAverages RetainedSmallField
  RetainedVariational RetainedGauge Cover

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

namespace ZeroCouplingSetting

/-! ### The families of order zero -/

/-- **Along the chain, the families of order zero have the local properties of regular terms, give
the normalisations of the steps, and agree on the small domains** ([WL] `lem:zero-coupling-family`,
`eq:zero-coupling-family` and `lem:infinite-volume`(ii), with Supplement `S-lem:zero-order-family`
and Core `lem:pair-terms`(ii), (iii)): for `L` odd and at least `49` and `𝔤` simple there are good
derived constants `P₀`, admissible numbers `A` of a pair setting for them and a rate `κ` above the
threshold `polarisationKappa` (`RegularFamilyNumbers`), such that in the regime there are constants
`α₀, α₁, E₀ > 0` (`RegularFamilyConstants`) for which, when the block size `L^e` is above the
threshold of the numbers, for every torus `𝕋_m` of the chain and every
level `j + 1 ≤ n + 1`, there are on each torus `𝕋_{m+i}` (`HasNormalisationFamilyChain`) a family
`𝐄_i` with the properties of `def:regular-terms` other than the covariance of the sum
(`LocalRegularTerms`) at the scale `j + 1`, with these constants in the pair setting of the numbers
(`levelPairSetting`), and a constant, such that

* `𝐄_i` gives the normalisation `Z^{(j)}` of the step on `𝕋_{m+i}` at the minimal configurations
  (`IsNormalisationFamily`, `eq:zero-coupling-family`);
* the families of two consecutive tori agree on the domains `X'` of `𝕋_{m+i+1}` small in
  `𝕋_{m+i}` (`AgreeOnSmallDomains`): `πX'` is a domain, and `𝐄_{i+1}(X', q', z') = 𝐄_i(πX', q, πz')`
  for the covering map `π` (`isCover_levelSeqDom`) and the pair `q'` pulled back from `q`, when both
  pairs lie in the pair spaces.

The family is the family of order zero `𝐄^{(j+1)}_0 = (𝖤^d + 𝖹)/N_X` of the step and the
constant is `3dN_c log L + (N/2) log(2π/γ_r)` (`eq:zero-coupling-family`, in the source's
normalisation of the measure `dA`).  The families agree because they are formed from the walks
and the averages of the step, which on a small domain are those of the smaller torus (Core
`lem:pair-terms`(iii)).  The numbers and `κ` are chosen before the regime (see the module
documentation of `Core/LevelRegularFamily.lean`); `κ ≥ κ₃ = max{10κ₂, 2¹⁵}` of Core
`thm:small-field-step` is above the bound.  The simplicity of `𝔤` is the standing assumption of
Core `thm:small-field-step` and `prop:localised-action`, from which Supplement
`S-lem:zero-order-family` takes the family.  The bound `L ≥ 49` is the Core's from
`sec:cluster-expansion` on (`lem:activity-sum`); the holomorphy of the terms `𝖹(X; ·)`
(`lem:pair-terms`(i)) uses `L ≥ 28`, through upstream's `unitLocalField`.

The covariance of the sum (`def:regular-terms`(iv)) follows from the identity and the symmetry of
`Z^{(j)}` (`IsNormalisationFamily.sumCovariant`), our own route from [WL]
`eq:zero-coupling-family` (the Supplement proves it by the limit of vanishing threshold of the
whole family); `HasNormalisationFamilyChain.hasFamilyChain_levelFunction` adds it.

It is the part of order zero of `exists_regularTerms_level_chain`, which asserts it together with
the families of the fluctuation integral, for the same numbers and constants. -/
theorem exists_localRegularTerms_normalisationFamily_chain [ConnectedSpace G.carrier] (hL : Odd L)
    (h49 : 49 ≤ L) (hsimple : G.IsSimple) :
    ∃ K : RegularFamilyNumbers G L, ∀ᶠ (P : ZeroCouplingSetting G L) in regime G L,
      ∃ α : RegularFamilyConstants,
        ∀ (n : ℕ) (j : Fin (n + 1)), P.HasNormalisationFamilyChain K α j := by
  obtain ⟨K, hB⟩ := exists_regularTerms_level_chain (G := G) hL h49 hsimple
  exact ⟨K, hB.mono fun P ⟨α, hP, _⟩ ↦ ⟨α, hP⟩⟩

/-- **Along the chain the functionals of the levels are sums of regular terms which agree on the
small domains** ([WL] `lem:zero-coupling-family`, `eq:zero-coupling-family` and
`lem:infinite-volume`(ii), with Supplement `S-lem:zero-order-family` and Core
`lem:pair-terms`(iii)): with the choices of `exists_localRegularTerms_normalisationFamily_chain`
on each torus `𝕋_{m+i}`, starting at any `𝕋_m` of the chain, there are
a family `𝐄_i` of regular terms and a constant with
`f_{j+1}(B) = Σ_y 𝐄_i(U_{j+1}(e^{iB}), y) + const_i` for the real fields `B` near `0`, such that the
families of two consecutive tori agree on the domains `X'` of `𝕋_{m+i+1}` small in `𝕋_{m+i}`
(`HasFamilyChain`, `IsFamilyChain`): `πX'` is a domain, and
`𝐄_{i+1}(X', q', z') = 𝐄_i(πX', q, πz')` for the covering map `π` (`isCover_levelSeqDom`) and the
pair `q'` pulled back from `q`, when both pairs lie in the pair spaces.

It is `exists_localRegularTerms_normalisationFamily_chain` at the moved minimisers of the tori
(`HasNormalisationFamilyChain.hasFamilyChain_levelFunction`). -/
theorem exists_regularTerms_levelFunction_chain [ConnectedSpace G.carrier] (hL : Odd L)
    (h49 : 49 ≤ L) (hsimple : G.IsSimple) :
    ∃ K : RegularFamilyNumbers G L, ∀ᶠ (P : ZeroCouplingSetting G L) in regime G L,
      ∃ α : RegularFamilyConstants, ∀ {n : ℕ} (j : Fin (n + 1)),
        P.HasFamilyChain K α j fun m ↦ P.levelFunction n m j := by
  obtain ⟨K, hB⟩ :=
    exists_localRegularTerms_normalisationFamily_chain (G := G) hL h49 hsimple
  exact ⟨K, hB.mono fun P ⟨α, hP⟩ ↦ ⟨α, fun j ↦ (hP _ j).hasFamilyChain_levelFunction⟩⟩

/-- **The functionals of the levels are sums of regular terms** ([WL] `lem:zero-coupling-family`,
`eq:zero-coupling-family`, with Supplement `S-lem:zero-order-family`): for `L` odd and at least `49`
and `𝔤` simple there are good derived constants `P₀`, admissible numbers `A` of a pair setting for
them and a rate `κ` (`RegularFamilyNumbers`), such that in the regime there are constants
`α₀, α₁, E₀ > 0` (`RegularFamilyConstants`) for which, when the block size `L^e` is above the
threshold of the numbers, on every torus `𝕋_m` of the chain and at
every level `j + 1 ≤ n + 1`, there are a family `𝐄` of regular terms at the scale `j + 1` with these
constants in the pair setting of the numbers (`levelPairSetting`), and a constant, such that
`f_{j+1}(B) = Σ_y 𝐄(U_{j+1}(e^{iB}), y) + const` for the real fields `B` near `0`, the sum over the
points of `T^{(j+1)}` (`IsLevelFamily`).

It is the first torus of `exists_regularTerms_levelFunction_chain`.  Its proof therefore rests for
now on the whole chain statement, the agreement of the families on the small domains included, which
this statement does not need; the dependence is temporary and goes once the concrete family of order
zero splits that statement into its part on one torus and the agreement. -/
theorem exists_regularTerms_levelFunction [ConnectedSpace G.carrier] (hL : Odd L) (h49 : 49 ≤ L)
    (hsimple : G.IsSimple) :
    ∃ K : RegularFamilyNumbers G L, ∀ᶠ (P : ZeroCouplingSetting G L) in regime G L,
      ∃ α : RegularFamilyConstants,
        ∀ (hM : K.A.blockThreshold ≤ L ^ P.e) (n m : ℕ),
          ∀ j : Fin (n + 1),
            ∃ (T : RegularTerms (P.levelPairSetting K.A hM n m j j.is_le) (j + 1)
                  α.α₀ α.α₁ α.E₀ K.κ)
              (const : ℂ), IsLevelFamily T const := by
  obtain ⟨K, hB⟩ := exists_regularTerms_levelFunction_chain (G := G) hL h49 hsimple
  refine ⟨K, hB.mono fun P ⟨α, hP⟩ ↦ ⟨α, fun hM n m j ↦ ?_⟩⟩
  obtain ⟨T, const, hT⟩ := hP j hM m
  exact ⟨T 0, const 0, hT.isFamilyOf 0⟩

end ZeroCouplingSetting

end CoreLean.WilsonLoop
