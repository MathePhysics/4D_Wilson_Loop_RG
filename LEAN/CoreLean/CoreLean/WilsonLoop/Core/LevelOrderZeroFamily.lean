import CoreLean.ZoneFull
import CoreLean.WilsonLoop.Core.JacobianTerm
import CoreLean.WilsonLoop.Core.LevelMinimalOrbit
import CoreLean.WilsonLoop.Core.LevelRegularFamily
import CoreLean.WilsonLoop.Core.LogNormalisation

/-!
# The family of order zero of a level — `lem:zero-coupling-family`

[WL] `lem:zero-coupling-family` says that for every configuration `U` of the torus setting of the
step `j + 1` the sum `Σ_z 𝐄^{(j+1)}_0(U, z)` of the family of order zero of the step is
`log Z^{(j)}(U)` up to a constant (`eq:zero-coupling-family`), and Supplement
`S-lem:zero-order-family` that this family is a family of regular terms at the scale `j + 1`.
[WL] `lem:infinite-volume`(ii) adds that the families of two tori of the chain agree on the domains
which are small in the smaller torus (Core `lem:pair-terms`(iii)).

This file states the identity at every minimal configuration of the step
(`ZeroCouplingSetting.IsNormalisationFamily`), states the three results together along the chain
as one sorried theorem for the families without the covariance of the sum
(`ZeroCouplingSetting.exists_localRegularTerms_normalisationFamily_chain`, `LocalRegularTerms`),
derives the covariance from the identity (`ZeroCouplingSetting.IsNormalisationFamily.sumCovariant`,
`Core/LevelMinimalOrbit.lean`) and so the chain statement for families of regular terms
(`ZeroCouplingSetting.exists_regularTerms_normalisationFamily_chain`), and derives from it the
families which give the functionals of the levels
(`ZeroCouplingSetting.exists_regularTerms_levelFunction`,
`ZeroCouplingSetting.exists_regularTerms_levelFunction_chain`), read in upstream's language in
`Core/LevelRegularTerms.lean`.  The identity at the moved minimiser `U_{j+1}(e^{iB})` near `0`
(`IsLevelFamily`) is the identity at one minimal configuration: for `B` near `0` the moved
minimiser is upstream's minimal field of the sequence `Ω_1 = ⋯ = Ω_{j+1} = 𝕋` (`fullSeq`) for the
data `e^{iιB}` (`ZeroCouplingSetting.eventually_minimalField_levelMinimiser`), a gauge transform of
the minimal configuration of upstream's chart at the trivial pair.

## Main definitions

* `CoreLean.WilsonLoop.ZeroCouplingSetting.IsNormalisationFamily`: the sum of a family at every
  minimal configuration of the step, for the data `e^{iB}` near `1`, is `log Z^{(j)}` up to a
  constant ([WL] `eq:zero-coupling-family`).

## Main statements

* `CoreLean.WilsonLoop.ZeroCouplingSetting.IsNormalisationFamily.isLevelFamily`: a family which
  gives the normalisation at the minimal configurations gives the functional of the level.
* `CoreLean.WilsonLoop.ZeroCouplingSetting.IsNormalisationFamily.sumCovariant`: such a family has
  the covariance of the sum (`def:regular-terms`(iv)).
* `CoreLean.WilsonLoop.ZeroCouplingSetting.exists_localRegularTerms_normalisationFamily_chain`
  (sorried): [WL] `lem:zero-coupling-family` and `lem:infinite-volume`(ii) with Supplement
  `S-lem:zero-order-family`, along the chain, for the properties of `def:regular-terms` other than
  the covariance of the sum.
* `CoreLean.WilsonLoop.ZeroCouplingSetting.exists_regularTerms_normalisationFamily_chain`: the
  same with families of regular terms.
* `CoreLean.WilsonLoop.ZeroCouplingSetting.exists_regularTerms_levelFunction`,
  `exists_regularTerms_levelFunction_chain`: the functionals of the levels are sums of regular
  terms, on one torus and along the chain with the agreement on the small domains.

## Implementation notes

* The minimal configurations are those of `def:regular-terms`(iv): upstream's `MinimalField` of
  the sequence `fullSeq` with the constant `a^v_0` of the pair setting, for the data `e^{iB}` with
  `B` real and `‖B‖_∞ ≤ ε`.  The source states `eq:zero-coupling-family` at the configurations of
  the torus setting, the minimal configurations in the axial gauge; the others are their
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

open Set Filter
open scoped Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceIndex MultiscaleAverages RetainedSmallField
  RetainedVariational RetainedGauge Cover

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

namespace ZeroCouplingSetting

/-! ### The identity of the family of order zero -/

variable {P : ZeroCouplingSetting G L} {n m : ℕ} {j : Fin (n + 1)}

/-- **A family gives the normalisation of the step at the minimal configurations** ([WL]
`eq:zero-coupling-family`): there is `ε > 0` such that, for every real field `B` on the bonds of
`T^{(j+1)}` with `‖B‖_∞ ≤ ε` and every configuration `U` of the torus which is a minimal
configuration of the sequence `Ω_1 = ⋯ = Ω_{j+1} = 𝕋` for the data `e^{iB}` (upstream's
`MinimalField` of `fullSeq` with the constant `a^v_0` of the pair setting `Q`, as in
`def:regular-terms`(iv), read on upstream's fine lattice, `size_eq_N0_levelSeqDom`), the sum of
the family over the points of `T^{(j+1)}` is `Σ_z 𝐄(U, z) = log Z^{(j)}(U) - const`, the sums
`𝐄(U, z)` of the terms over the domains containing `z` (`regularSumAt`, `eq:regular-covariance`)
and `Z^{(j)}` the normalisation of the step (`levelNormalisation`).

The source states the identity at the configurations of the torus setting, the minimal
configurations in the axial gauge; at the others, their transforms by `𝒢_𝐁` (Core
`thm:minimiser`(ii)), both sides take the same values: the terms are gauge invariant
(`def:regular-terms`(ii)), and so is `Z^{(j)}` (`gaussianNormalisation_gauge`) where the
transports read by the form of the step are means, which holds at the moved minimiser for small
data (`eventually_hasMeanTransports_levelUnitData_levelMinimiser`) and so along its orbit
(`hasMeanTransports_torusUnitData_gauge_iff`). -/
def IsNormalisationFamily
    (Q : PairSetting G.lieInput_of_compactSpace (P.levelSeqDom n m j j.is_le))
    (E : TermFamily (N := N) (P.levelSeqDom n m j j.is_le)) (const : ℂ) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧
    ∀ B : LBond (fullSeq (P.levelSeqDom n m j j.is_le) (j + 1) (Nat.succ_le_succ j.is_le)) → Mat,
      (∀ c, B c ∈ G.lie) → (∀ c, ‖B c‖ ≤ ε) →
      ∀ U : Config N (P.chainScales n m).size,
        MinimalField (fullSeq (P.levelSeqDom n m j j.is_le) (j + 1) (Nat.succ_le_succ j.is_le))
          G.lieInput_of_compactSpace Q.P.aV0 (fun c ↦ expU (Complex.I • B c))
          (U.cast (P.size_eq_N0_levelSeqDom j.is_le)) →
        ∑ᶠ (z : Tor (ellT (P.levelSeqDom n m j j.is_le).L (P.levelSeqDom n m j j.is_le).mT))
            (_ : z ∈ (P.levelSeqDom n m j j.is_le).TL (j + 1)),
            regularSumAt G.lieInput_of_compactSpace (j + 1) E
              (U.cast (P.size_eq_N0_levelSeqDom j.is_le)) z =
          (Real.log (P.levelNormalisation n m j j.is_le U) : ℂ) - const

variable {α₀ α₁ E₀ κ : ℝ} {R₀ : SeqDom} {P₀ : DerivedConstants G.lieInput_of_compactSpace R₀.L}
  {Q : PairSetting G.lieInput_of_compactSpace (P.levelSeqDom n m j j.is_le)}

/-- **A family which gives the normalisation at the minimal configurations gives the functional
of the level** ([WL] `eq:zero-coupling-family` at `U = U_{j+1}(e^{iB})`): in a pair setting `Q`
of `prop:polarisation` at good constants `P₀` on the sequence of the level, a family of regular
terms which gives the normalisation of the step at the minimal configurations
(`IsNormalisationFamily`) gives `f_{j+1}(B) = log Z^{(j)}(U_{j+1}(e^{iB}))` near `0`
(`IsLevelFamily`): the moved minimiser is a minimal configuration for the data `e^{iιB}`
(`eventually_minimalField_levelMinimiser`), and `ιB → 0` with `B`. -/
theorem IsNormalisationFamily.isLevelFamily [ConnectedSpace G.carrier]
    {T : RegularTerms Q (j + 1) α₀ α₁ E₀ κ} {const : ℂ} (hT : IsNormalisationFamily Q T.E const)
    (hR₀ : R₀.L = L) (hP₀ : P₀.Good) (hm : (P.chainScales n m).AdmitsStep (L ^ P.e) (n + 1))
    (hSame : Q.P.SameNumbers P₀) (hϱ : Q.P.ϱ ≤ Q.layer.ϱb)
    (hM : 2 * (27 + L) * L ^ Q.mc ≤ L ^ P.e) :
    IsLevelFamily T const := by
  obtain ⟨ε, hε, hT⟩ := hT
  filter_upwards [P.eventually_minimalField_levelMinimiser hR₀ hP₀ hm j.is_le hSame hϱ hM,
    eventually_norm_dataL_zoneField_lt Q _ (P.nn_levelSeqDom j.is_le) hε] with B hU hB
  have hBε : ∀ c, ‖dataL G.lieInput_of_compactSpace _
      (zoneField _ Q (Nat.succ_le_succ j.is_le) (P.nn_levelSeqDom j.is_le) B)
      ((zoneFullBond _ Q (Nat.succ_le_succ j.is_le)).symm c)‖ ≤ ε := fun c ↦
    (norm_le_pi_norm _ _).trans hB.le
  rw [levelFunction_apply, ← sub_eq_iff_eq_add,
    ← hT _ (fun _ ↦ GaugeGroup.LieSpace.val_mem _) hBε _ hU]
  exact (sum_levelPoint _ (Nat.succ_le_succ j.is_le) _).symm

/-- **A family which gives the normalisation at the minimal configurations has the covariance of
the sum** (Core `def:regular-terms`(iv), the proof of Supplement `S-lem:zero-order-family`(iv)):
`Σ_z 𝐄(rU, z) = log Z^{(j)}(rU) - const = log Z^{(j)}(U) - const = Σ_z 𝐄(U, z)`
(`sumCovariant_of_sum_eq_log_levelNormalisation`). -/
theorem IsNormalisationFamily.sumCovariant [ConnectedSpace G.carrier]
    {E : TermFamily (N := N) (P.levelSeqDom n m j j.is_le)} {const : ℂ}
    (hT : IsNormalisationFamily Q E const) (hR₀ : R₀.L = L) (hP₀ : P₀.Good)
    (hm : (P.chainScales n m).AdmitsStep (L ^ P.e) (n + 1)) (hSame : Q.P.SameNumbers P₀)
    (hϱ : Q.P.ϱ ≤ Q.layer.ϱb) (hM : 2 * (27 + L) * L ^ Q.mc ≤ L ^ P.e) :
    SumCovariant Q (j + 1) α₀ α₁ E :=
  P.sumCovariant_of_sum_eq_log_levelNormalisation hR₀ hP₀ hm j.is_le hSame hϱ hM hT

/-! ### The families of order zero -/

/-- **Along the chain, the families of order zero have the local properties of regular terms, give
the normalisations of the steps, and agree on the small domains** ([WL] `lem:zero-coupling-family`,
`eq:zero-coupling-family` and `lem:infinite-volume`(ii), with Supplement `S-lem:zero-order-family`
and Core `lem:pair-terms`(ii), (iii)): for `L` odd and at least `3` and `𝔤` simple there are good
derived constants `P₀`, numbers `A` of a pair setting for them with `ϱ ≤ ϱ_b` and `β_d ≤ β_b`, and
`κ ≥ κ₁ + 2⁷`, `κ₁ = 2⁹(6 log 2 + 1) + 2`, such that in the regime there are constants
`α₀, α₁, E₀ > 0` for which, when the block size `L^e` is above the threshold of the numbers, for
every torus `𝕋_m` of the chain which admits the step `n + 1` and every level `j + 1 ≤ n + 1`,
there are on each torus `𝕋_{m+i}` a family `𝐄_i` with the properties of `def:regular-terms` other
than the covariance of the sum (`LocalRegularTerms`) at the scale `j + 1`, with these constants in
the pair setting of the numbers (`levelPairSetting`), and a constant, such that

* `𝐄_i` gives the normalisation `Z^{(j)}` of the step on `𝕋_{m+i}` at the minimal configurations
  (`IsNormalisationFamily`, `eq:zero-coupling-family`);
* the families of two consecutive tori agree on the domains `X'` of `𝕋_{m+i+1}` small in
  `𝕋_{m+i}`: `πX'` is a domain, and `𝐄_{i+1}(X', q', z') = 𝐄_i(πX', q, πz')` for the covering
  map `π` (`isCover_levelSeqDom`) and the pair `q'` pulled back from `q`, when both pairs lie in
  the pair spaces.

The family is the family of order zero `𝐄^{(j+1)}_0 = (𝖤^d + 𝖹)/N_X` of the step and the
constant is `3dN_c log L + (N/2) log(2π/γ_r)` (`eq:zero-coupling-family`, in the source's
normalisation of the measure `dA`).  The families agree because they are formed from the walks
and the averages of the step, which on a small domain are those of the smaller torus (Core
`lem:pair-terms`(iii)).  The numbers and `κ` are chosen before the regime (see the module
documentation of `Core/LevelRegularFamily.lean`); `κ ≥ κ₃ = max{10κ₂, 2¹⁵}` of Core
`thm:small-field-step` is above the bound.  The simplicity of `𝔤` is the standing assumption of
Core `thm:small-field-step` and `prop:localised-action`, from which Supplement
`S-lem:zero-order-family` takes the family.

The covariance of the sum (`def:regular-terms`(iv)) follows from the identity
(`IsNormalisationFamily.sumCovariant`), as in the proof of Supplement `S-lem:zero-order-family`;
`exists_regularTerms_normalisationFamily_chain` adds it. -/
theorem exists_localRegularTerms_normalisationFamily_chain [ConnectedSpace G.carrier] (hL : Odd L)
    (h3 : 3 ≤ L) (hsimple : G.IsSimple) :
    ∃ (P₀ : DerivedConstants G.lieInput_of_compactSpace L) (A : PairSettingNumbers P₀) (κ : ℝ),
      P₀.Good ∧ P₀.ϱ ≤ A.layer.ϱb ∧ A.βd ≤ P₀.βb ∧
      2 ^ 9 * (6 * Real.log 2 + 1) + 2 + 2 ^ 7 ≤ κ ∧
      ∀ᶠ (P : ZeroCouplingSetting G L) in regime G L,
        ∃ α₀ α₁ E₀ : ℝ, 0 < α₀ ∧ 0 < α₁ ∧ 0 < E₀ ∧
          ∀ (hM : A.blockThreshold ≤ L ^ P.e) (n m : ℕ),
            (P.chainScales n m).AdmitsStep (L ^ P.e) (n + 1) → ∀ j : Fin (n + 1),
            ∃ (T : ∀ i : ℕ,
                LocalRegularTerms (P.levelPairSetting A hM n (m + i) j j.is_le) (j + 1) α₀ α₁ E₀ κ)
              (const : ℕ → ℂ),
              (∀ i, IsNormalisationFamily (P.levelPairSetting A hM n (m + i) j j.is_le) (T i).E
                (const i)) ∧
              ∀ (i : ℕ) (X' : Set (Tor (ellT (P.levelSeqDom n (m + (i + 1)) j j.is_le).L
                  (P.levelSeqDom n (m + (i + 1)) j j.is_le).mT))),
                IsLocDomain (P.levelSeqDom n (m + (i + 1)) j j.is_le) (j + 1) X' →
                SmallIn (ellT (P.levelSeqDom n (m + (i + 1)) j j.is_le).L
                    (P.levelSeqDom n (m + (i + 1)) j j.is_le).mT)
                  (ellT (P.levelSeqDom n (m + i) j j.is_le).L
                    (P.levelSeqDom n (m + i) j j.is_le).mT) X' →
                IsLocDomain (P.levelSeqDom n (m + i) j j.is_le) (j + 1)
                    (torCovT (coverMul (P.isCover_levelSeqDom n (m + i) j j.is_le)) '' X') ∧
                  ∀ z' ∈ (P.levelSeqDom n (m + (i + 1)) j j.is_le).TL (j + 1) ∩ X',
                  ∀ q ∈ pairSpace₂ (P.levelPairSetting A hM n (m + i) j j.is_le) (j + 1)
                    (torCovT (coverMul (P.isCover_levelSeqDom n (m + i) j j.is_le)) '' X') α₀ α₁,
                  pullPair (P.isCover_levelSeqDom n (m + i) j j.is_le) X' q ∈
                      pairSpace₂ (P.levelPairSetting A hM n (m + (i + 1)) j j.is_le) (j + 1) X'
                        α₀ α₁ →
                    (T (i + 1)).E X' (pullPair (P.isCover_levelSeqDom n (m + i) j j.is_le) X' q)
                        z' =
                      (T i).E (torCovT (coverMul (P.isCover_levelSeqDom n (m + i) j j.is_le)) '' X')
                        q (torCovT (coverMul (P.isCover_levelSeqDom n (m + i) j j.is_le)) z') := by
  -- the input for choosing the numbers `A` with `m_c` large: pair settings of every size `m_c`
  -- with a chart at the trivial pair on the tori of the chain
  have _ := @exists_good_eventually_pairSetting_zoneChart
  -- the constant and the terms `𝗓_c` of the family: `log Z^{(j)}` splits into
  -- `3dN_c log L + Σ_c 𝗓_c + (N/2) log(2π/γ) - ½ tr log(Γ/γ)`, and `𝗓_c` at the complex
  -- configurations near the real ones is local, bounded, holomorphic, gauge invariant,
  -- `e^{-𝗓_c} = det (I + E_c)`, and the real `𝗓_c` at the real ones
  have _ := @ZeroCouplingSetting.log_levelNormalisation_eq
  have _ := @ZeroCouplingSetting.log_levelNormalisation_eq_sub_trace
  have _ := @IsNearTrivialWith.isJacobianGauge
  have _ := @IsRealNearTrivial.exists_isJacobianGauge
  have _ := @norm_jacobianTerm_le
  have _ := @IsJacobianGauge.exp_neg_jacobianTerm
  have _ := @jacobianTerm_congr_config
  have _ := @exists_differentiableOn_jacobianTerm_moveC
  have _ := @jacobianTerm_gauge
  have _ := @IsRealNearTrivial.jacobianTerm_eq_realJacobianTerm
  sorry

/-- **Along the chain, the families of order zero are regular, give the normalisations of the
steps, and agree on the small domains** ([WL] `lem:zero-coupling-family`,
`eq:zero-coupling-family` and `lem:infinite-volume`(ii), with Supplement `S-lem:zero-order-family`
and Core `lem:pair-terms`(ii), (iii)): `exists_localRegularTerms_normalisationFamily_chain`, whose
families have the covariance of the sum (`def:regular-terms`(iv)) because they give the
normalisations at the minimal configurations (`IsNormalisationFamily.sumCovariant`), so that they
are families of regular terms (`LocalRegularTerms.toRegularTerms`). -/
theorem exists_regularTerms_normalisationFamily_chain [ConnectedSpace G.carrier] (hL : Odd L)
    (h3 : 3 ≤ L) (hsimple : G.IsSimple) :
    ∃ (P₀ : DerivedConstants G.lieInput_of_compactSpace L) (A : PairSettingNumbers P₀) (κ : ℝ),
      P₀.Good ∧ P₀.ϱ ≤ A.layer.ϱb ∧ A.βd ≤ P₀.βb ∧
      2 ^ 9 * (6 * Real.log 2 + 1) + 2 + 2 ^ 7 ≤ κ ∧
      ∀ᶠ (P : ZeroCouplingSetting G L) in regime G L,
        ∃ α₀ α₁ E₀ : ℝ, 0 < α₀ ∧ 0 < α₁ ∧ 0 < E₀ ∧
          ∀ (hM : A.blockThreshold ≤ L ^ P.e) (n m : ℕ),
            (P.chainScales n m).AdmitsStep (L ^ P.e) (n + 1) → ∀ j : Fin (n + 1),
            ∃ (T : ∀ i : ℕ,
                RegularTerms (P.levelPairSetting A hM n (m + i) j j.is_le) (j + 1) α₀ α₁ E₀ κ)
              (const : ℕ → ℂ),
              (∀ i, IsNormalisationFamily (P.levelPairSetting A hM n (m + i) j j.is_le) (T i).E
                (const i)) ∧
              ∀ (i : ℕ) (X' : Set (Tor (ellT (P.levelSeqDom n (m + (i + 1)) j j.is_le).L
                  (P.levelSeqDom n (m + (i + 1)) j j.is_le).mT))),
                IsLocDomain (P.levelSeqDom n (m + (i + 1)) j j.is_le) (j + 1) X' →
                SmallIn (ellT (P.levelSeqDom n (m + (i + 1)) j j.is_le).L
                    (P.levelSeqDom n (m + (i + 1)) j j.is_le).mT)
                  (ellT (P.levelSeqDom n (m + i) j j.is_le).L
                    (P.levelSeqDom n (m + i) j j.is_le).mT) X' →
                IsLocDomain (P.levelSeqDom n (m + i) j j.is_le) (j + 1)
                    (torCovT (coverMul (P.isCover_levelSeqDom n (m + i) j j.is_le)) '' X') ∧
                  ∀ z' ∈ (P.levelSeqDom n (m + (i + 1)) j j.is_le).TL (j + 1) ∩ X',
                  ∀ q ∈ pairSpace₂ (P.levelPairSetting A hM n (m + i) j j.is_le) (j + 1)
                    (torCovT (coverMul (P.isCover_levelSeqDom n (m + i) j j.is_le)) '' X') α₀ α₁,
                  pullPair (P.isCover_levelSeqDom n (m + i) j j.is_le) X' q ∈
                      pairSpace₂ (P.levelPairSetting A hM n (m + (i + 1)) j j.is_le) (j + 1) X'
                        α₀ α₁ →
                    (T (i + 1)).E X' (pullPair (P.isCover_levelSeqDom n (m + i) j j.is_le) X' q)
                        z' =
                      (T i).E (torCovT (coverMul (P.isCover_levelSeqDom n (m + i) j j.is_le)) '' X')
                        q (torCovT (coverMul (P.isCover_levelSeqDom n (m + i) j j.is_le)) z') := by
  obtain ⟨P₀, A, κ, hP₀, hϱ, hβd, hκ, hB⟩ :=
    exists_localRegularTerms_normalisationFamily_chain (G := G) hL h3 hsimple
  refine ⟨P₀, A, κ, hP₀, hϱ, hβd, hκ, hB.mono fun P hP ↦ ?_⟩
  obtain ⟨α₀, α₁, E₀, h₀, h₁, hE, hP⟩ := hP
  refine ⟨α₀, α₁, E₀, h₀, h₁, hE, fun hM n m hm j ↦ ?_⟩
  obtain ⟨T, const, hT, hagree⟩ := hP hM n m hm j
  exact ⟨fun i ↦ (T i).toRegularTerms ((hT i).sumCovariant (R₀ := refSeqDom L hL h3) rfl hP₀
      (hm.torusChain_mono (Nat.le_add_right m i)) (.refl _) hϱ
      (A.two_mul_pow_mc_le_pow_mM (P.levelSeqDom n (m + i) j j.is_le) hM)),
    const, hT, hagree⟩

/-- **The functionals of the levels are sums of regular terms** ([WL] `lem:zero-coupling-family`,
`eq:zero-coupling-family`, with Supplement `S-lem:zero-order-family`): for `L` odd and at least `3`
and `𝔤` simple there are good derived constants `P₀`, numbers `A` of a pair setting for them with
`ϱ ≤ ϱ_b` and `β_d ≤ β_b`, and `κ ≥ κ₁ + 2⁷`, `κ₁ = 2⁹(6 log 2 + 1) + 2`, such that in the regime
there are constants `α₀, α₁, E₀ > 0` for which, when the block size `L^e` is above the threshold
of the numbers, on every torus `𝕋_m` of the chain which admits the step `n + 1` and at every level
`j + 1 ≤ n + 1`, there are a family `𝐄` of regular terms at the scale `j + 1` with these constants
in the pair setting of the numbers (`levelPairSetting`), and a constant, such that
`f_{j+1}(B) = Σ_y 𝐄(U_{j+1}(e^{iB}), y) + const` for the real fields `B` near `0`, the sum over the
points of `T^{(j+1)}` (`IsLevelFamily`).

It is the first torus of `exists_regularTerms_normalisationFamily_chain`, at the moved minimiser
(`IsNormalisationFamily.isLevelFamily`).  Its proof therefore rests for now on the whole chain
statement, the agreement of the families on the small domains included, which this statement does
not need; the dependence is temporary and goes once the concrete family of order zero splits that
statement into its part on one torus and the agreement. -/
theorem exists_regularTerms_levelFunction [ConnectedSpace G.carrier] (hL : Odd L) (h3 : 3 ≤ L)
    (hsimple : G.IsSimple) :
    ∃ (P₀ : DerivedConstants G.lieInput_of_compactSpace L) (A : PairSettingNumbers P₀) (κ : ℝ),
      P₀.Good ∧ P₀.ϱ ≤ A.layer.ϱb ∧ A.βd ≤ P₀.βb ∧
      2 ^ 9 * (6 * Real.log 2 + 1) + 2 + 2 ^ 7 ≤ κ ∧
      ∀ᶠ (P : ZeroCouplingSetting G L) in regime G L,
        ∃ α₀ α₁ E₀ : ℝ, 0 < α₀ ∧ 0 < α₁ ∧ 0 < E₀ ∧
          ∀ (hM : A.blockThreshold ≤ L ^ P.e) (n m : ℕ),
            (P.chainScales n m).AdmitsStep (L ^ P.e) (n + 1) → ∀ j : Fin (n + 1),
            ∃ (T : RegularTerms (P.levelPairSetting A hM n m j j.is_le) (j + 1) α₀ α₁ E₀ κ)
              (const : ℂ), IsLevelFamily T const := by
  obtain ⟨P₀, A, κ, hP₀, hϱ, hβd, hκ, hB⟩ :=
    exists_regularTerms_normalisationFamily_chain (G := G) hL h3 hsimple
  refine ⟨P₀, A, κ, hP₀, hϱ, hβd, hκ, hB.mono fun P hP ↦ ?_⟩
  obtain ⟨α₀, α₁, E₀, h₀, h₁, hE, hP⟩ := hP
  refine ⟨α₀, α₁, E₀, h₀, h₁, hE, fun hM n m hm j ↦ ?_⟩
  obtain ⟨T, const, hT, -⟩ := hP hM n m hm j
  exact ⟨T 0, const 0, (hT 0).isLevelFamily (R₀ := refSeqDom L hL h3) rfl hP₀ hm (.refl _) hϱ
    (A.two_mul_pow_mc_le_pow_mM (P.levelSeqDom n m j j.is_le) hM)⟩

/-- **Along the chain the functionals of the levels are sums of regular terms which agree on the
small domains** ([WL] `lem:zero-coupling-family`, `eq:zero-coupling-family` and
`lem:infinite-volume`(ii), with Supplement `S-lem:zero-order-family` and Core
`lem:pair-terms`(iii)): as `exists_regularTerms_levelFunction`, with one family `𝐄_i` and one
constant on each torus `𝕋_{m+i}` of the chain from a torus `𝕋_m` which admits the step `n + 1`,
such that the families of two consecutive tori agree on the domains `X'` of `𝕋_{m+i+1}` small in
`𝕋_{m+i}`: `πX'` is a domain, and `𝐄_{i+1}(X', q', z') = 𝐄_i(πX', q, πz')` for the covering map
`π` (`isCover_levelSeqDom`) and the pair `q'` pulled back from `q`, when both pairs lie in the
pair spaces.

It is `exists_regularTerms_normalisationFamily_chain` at the moved minimisers of the tori
(`IsNormalisationFamily.isLevelFamily`). -/
theorem exists_regularTerms_levelFunction_chain [ConnectedSpace G.carrier] (hL : Odd L)
    (h3 : 3 ≤ L) (hsimple : G.IsSimple) :
    ∃ (P₀ : DerivedConstants G.lieInput_of_compactSpace L) (A : PairSettingNumbers P₀) (κ : ℝ),
      P₀.Good ∧ P₀.ϱ ≤ A.layer.ϱb ∧ A.βd ≤ P₀.βb ∧
      2 ^ 9 * (6 * Real.log 2 + 1) + 2 + 2 ^ 7 ≤ κ ∧
      ∀ᶠ (P : ZeroCouplingSetting G L) in regime G L,
        ∃ α₀ α₁ E₀ : ℝ, 0 < α₀ ∧ 0 < α₁ ∧ 0 < E₀ ∧
          ∀ (hM : A.blockThreshold ≤ L ^ P.e) (n m : ℕ),
            (P.chainScales n m).AdmitsStep (L ^ P.e) (n + 1) → ∀ j : Fin (n + 1),
            ∃ (T : ∀ i : ℕ,
                RegularTerms (P.levelPairSetting A hM n (m + i) j j.is_le) (j + 1) α₀ α₁ E₀ κ)
              (const : ℕ → ℂ), (∀ i, IsLevelFamily (T i) (const i)) ∧
              ∀ (i : ℕ) (X' : Set (Tor (ellT (P.levelSeqDom n (m + (i + 1)) j j.is_le).L
                  (P.levelSeqDom n (m + (i + 1)) j j.is_le).mT))),
                IsLocDomain (P.levelSeqDom n (m + (i + 1)) j j.is_le) (j + 1) X' →
                SmallIn (ellT (P.levelSeqDom n (m + (i + 1)) j j.is_le).L
                    (P.levelSeqDom n (m + (i + 1)) j j.is_le).mT)
                  (ellT (P.levelSeqDom n (m + i) j j.is_le).L
                    (P.levelSeqDom n (m + i) j j.is_le).mT) X' →
                IsLocDomain (P.levelSeqDom n (m + i) j j.is_le) (j + 1)
                    (torCovT (coverMul (P.isCover_levelSeqDom n (m + i) j j.is_le)) '' X') ∧
                  ∀ z' ∈ (P.levelSeqDom n (m + (i + 1)) j j.is_le).TL (j + 1) ∩ X',
                  ∀ q ∈ pairSpace₂ (P.levelPairSetting A hM n (m + i) j j.is_le) (j + 1)
                    (torCovT (coverMul (P.isCover_levelSeqDom n (m + i) j j.is_le)) '' X') α₀ α₁,
                  pullPair (P.isCover_levelSeqDom n (m + i) j j.is_le) X' q ∈
                      pairSpace₂ (P.levelPairSetting A hM n (m + (i + 1)) j j.is_le) (j + 1) X'
                        α₀ α₁ →
                    (T (i + 1)).E X' (pullPair (P.isCover_levelSeqDom n (m + i) j j.is_le) X' q)
                        z' =
                      (T i).E (torCovT (coverMul (P.isCover_levelSeqDom n (m + i) j j.is_le)) '' X')
                        q (torCovT (coverMul (P.isCover_levelSeqDom n (m + i) j j.is_le)) z') := by
  obtain ⟨P₀, A, κ, hP₀, hϱ, hβd, hκ, hB⟩ :=
    exists_regularTerms_normalisationFamily_chain (G := G) hL h3 hsimple
  refine ⟨P₀, A, κ, hP₀, hϱ, hβd, hκ, hB.mono fun P hP ↦ ?_⟩
  obtain ⟨α₀, α₁, E₀, h₀, h₁, hE, hP⟩ := hP
  refine ⟨α₀, α₁, E₀, h₀, h₁, hE, fun hM n m hm j ↦ ?_⟩
  obtain ⟨T, const, hT, hagree⟩ := hP hM n m hm j
  exact ⟨T, const, fun i ↦ (hT i).isLevelFamily (R₀ := refSeqDom L hL h3) rfl hP₀
    (hm.torusChain_mono (Nat.le_add_right m i)) (.refl _) hϱ
    (A.two_mul_pow_mc_le_pow_mM (P.levelSeqDom n (m + i) j j.is_le) hM),
    hagree⟩

end ZeroCouplingSetting

end CoreLean.WilsonLoop
