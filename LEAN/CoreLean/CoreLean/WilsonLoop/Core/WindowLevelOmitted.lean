module

public import CoreLean.WilsonLoop.Core.CoarseLevelBlocks
public import CoreLean.WilsonLoop.Core.LevelBlochDilation
public import CoreLean.WilsonLoop.Core.LevelCurrentFibreSymbol
public import CoreLean.WilsonLoop.Core.PlaneWaveFibreSumAbove
public import CoreLean.WilsonLoop.Core.WindowLevelLift

/-!
# The omitted points of the levels and the convergence at the aliases

Supplement `S-prop:one-loop-window`, Step 2: "the sum over the cosets of `T^{(k)}` is the sum over
`l` of the sums of the level at the external momentum `p₀ + l`, over the quasi-momenta of the level
which lie above the quasi-momenta of `T^{(k)}` outside `ℤp₀`.  Besides `ℤ(p₀ + l)` these sums omit
a set of points which does not depend on `m` and avoids the singular points of the integrands of
the level … By `S-lem:infinite-volume`, as `m → ∞` these sums converge to the alias sums of the
symbols".

The functionals of the levels formed with the cosets of `p` are in `Core/WindowLevelLift.lean`.
This file proves, for each of the two parts:

* **the omitted points**: at the aliases of `p` the symbols of these functionals differ from the
  coset sums of the level, formed with the cosets of the alias, by terms which tend to `0` along
  the chain; the coset sums of the level `j + 1` are those of the torus `𝕋_{m+n-j}` of the chain of
  the step `j + 1`, which has the same lattice `T^{(j+1)}` (`Scales.cellNum_torusChain_add_sub`),
  and those of the level `0` are those of the bare torus.  Both are proved from the exact form of
  the symbols as sums over the fibres above the cosets `𝒪 ≠ ℤp`: the difference is a sum over the
  fibres above `ℤp` outside `ℤx`, which lie on a lattice independent of `m`, at which the
  integrands are bounded, and which therefore do not contribute to the limit
  (`Scales.tendsto_inv_pow_smul_sum_omittedFibres_torusChain`).  At the level `0` the exact form is
  `planeWaveSymbol_windowBareLevelFunctional_eq_sum`; at the levels `j + 1` it is
  `eventually_planeWaveSymbol_windowLevelCurrentTerm_eq_sum`, both through the common step
  `planeWaveSymbol_eq_sum_of_hasPlaneWaveFibreSum_blochPairsAbove`.  At the levels `j + 1` the
  function at the average over `T_θ` is the sum of the terms of the current of the chain of the
  step `j + 1` over the fine pairs above the cosets `𝒪 ≠ ℤp`
  (`eventually_windowLevelCurrentTerm_comp_planeWaveAverage_eventuallyEq`, from the change of
  chain of `Core/LevelBlochDilation.lean`, and
  `eventually_sum_levelBlochCurrentTerm_comp_eventuallyEq_windowCurrentTermOn`),
  which has its integrand pair by pair (`eventually_hasPlaneWaveFibreSum_windowCurrentTermOn`).
  The bound of the integrand is `exists_norm_levelCurrentFibreIntegrand_le`, from its symbol along
  the chain (`Core/LevelCurrentFibreSymbol.lean`);
* **the convergence**: the coset sums of the levels converge (`tendsto_currentWindowSymbol`,
  `tendsto_bareCosetSymbol`), so that the symbols of the levels converge at the aliases
  (`tendsto_windowLevelCurrentSymbol_reducedAliasMomentum`,
  `tendsto_windowBareLevelSymbol_reducedAliasMomentum`), and so do the forms
  (`exists_tendsto_inv_cellNum_pow_mul_symbolForm_levelField_sub_le`).

## Main statements

* `eventually_sum_levelBlochCurrentTerm_comp_eventuallyEq_windowCurrentTermOn`: the coarse coset
  sum of the term of the current is its sum over the fine pairs above the coarse pairs.
* `eventually_windowLevelCurrentTerm_comp_planeWaveAverage_eventuallyEq`: the term of the
  current read on the level `j + 1` is the coset sum of the chain of the step `j + 1` at the
  transported fields.
* `planeWaveSymbol_windowBareLevelFunctional_eq_sum`: the symbols of the bare level on the cosets
  of `p` are sums over the fibres above the cosets `𝒪 ≠ ℤp`.
* `planeWaveSymbol_windowBareLevelFunctional_sub_bareCosetFunctional`: on each torus they differ
  from the coset sums of the bare torus by the fibres above `ℤp` outside `ℤθ`.
* `tendsto_windowBareLevelSymbol_sub_bareCosetSymbol`: the omitted points at the level `0`.
* `eventually_planeWaveSymbol_windowLevelCurrentTerm_eq_sum`: the symbols of the level `j + 1` on
  the cosets of `p` are sums over the fibres above the cosets `𝒪 ≠ ℤp`, from the two statements
  above;
  `exists_norm_levelCurrentFibreIntegrand_le`: the integrand is bounded at the momenta off `ℤp`.
* `tendsto_windowLevelCurrentSymbol_sub_currentWindowSymbol`: the omitted points at the levels
  `j + 1`, from the two statements above.
* `tendsto_windowLevelCurrentSymbol_reducedAliasMomentum`,
  `tendsto_windowBareLevelSymbol_reducedAliasMomentum`: the symbols of the levels converge at the
  aliases.

## References

* Supplement `S-prop:one-loop-window` (Step 2), `S-lem:infinite-volume`.
-/

@[expose] public section

open Filter Finset Matrix
open scoped Topology

noncomputable section

namespace CoreLean.WilsonLoop

open _root_.CoreLean.GaugeGroup

universe u

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}

namespace ZeroCouplingSetting

/-! ### The term of the current on the fine pairs of its level -/

/-- **The coarse coset sum of the term of the current is the sum over the fine pairs above the
coarse pairs `𝒪 ≠ ℤψ`** (Supplement `S-prop:one-loop-window`, Step 2: "The fields of a level
decompose under the translations of `T^{(k)}` … each coset of `T^{(k)}` is a union of fibres of
that level"; the analogue at every level of `sum_blochLevelFunctional_zero_comp_eq_sum`): in the
regime, on every torus of the chain, for a group `H` of translations
read on the top lattice `T^{(n+1)}` through `φ`, a label `θ` of `T^{(n+1)}` and a level `j ≤ n`, the
sum over the pairs `𝒪 ≠ ℤ(ψ_θ ∘ φ)` of cosets of the characters of `H` of the terms
`𝒥^{(j)}_𝒪(U(B))` of the current, with the translations read through `φ`, is near `0` the sum of
`𝒥^{(j)}_{𝒪'}(U(B))` over the pairs `𝒪'` of cosets of `ℤψ_θ` above them
(`AddChar.blochPairsAbove`, `windowCurrentTermOn`).

Near `0` the configuration `U(B)` is fixed by the translations `T_θ`
(`eventually_isTopTranslationInvariant_chainLandauConfig_planeWaveAverage`), the data of the step
`j` are in the real regime and the operators of the fine cosets are invertible
(`eventually_isUnit_comp_planeWaveAverage`); each term is `log Z^{(j)}_𝒪 - (F_{j+1,𝒪} - F_{j,𝒪})`
(`levelBlochCurrentTerm_eq`), the functionals are in closed form on the coarse and on the fine
pairs (`eventually_levelBlochFunctional_chainLandauConfig_eq`), and each of the three terms on a
coarse pair is the sum of its restrictions to the fine pairs above it
(`levelBlochLogNormalisation_comp_eq_sum`, `levelBlochFeynmanFunctional_comp_eq_sum`). -/
theorem eventually_sum_levelBlochCurrentTerm_comp_eventuallyEq_windowCurrentTermOn
    [ConnectedSpace G.carrier] :
    ∀ᶠ P : ZeroCouplingSetting G L in ZeroCouplingSetting.regime G L, ∀ n m : ℕ,
      ∀ {H : Type u} [AddCommGroup H] [Fintype H]
        (φ : H →+ Site ((P.chainScales n m).cellNum (n + 1)))
        (θ : Site ((P.chainScales n m).cellNum (n + 1))) (j : Fin (n + 1)),
        (fun B ↦ ∑ O ∈ ((planeWave θ).compAddMonoidHom φ).nonzeroBlochPairs,
          P.levelBlochCurrentTerm n m (fun i ↦ (P.levelTranslationHom n m i).comp φ)
            (fun i ↦ (P.towerTranslationHom n m i).comp φ) ((planeWave θ).compAddMonoidHom φ)
            (P.windowConfig n m θ B) j O) =ᶠ[𝓝 0]
          P.windowCurrentTermOn n m θ j (AddChar.blochPairsAbove φ (planeWave θ)
            ((planeWave θ).compAddMonoidHom φ).nonzeroBlochPairs) := by
  filter_upwards [eventually_levelBlochFunctional_chainLandauConfig_eq,
    eventually_levelBlochFunctional_chainLandauConfig_eq,
    eventually_isRealRegime_levelUnitData_chainLandauConfig,
    eventually_act_levelLandauConfig_eq_self] with P hFc hFf hR hinv n m H _ _ φ θ j
  have h1 := P.chainLandauConfig_zero n m
  have hV := P.analyticAt_chainLandauConfig n m
  have hj : (j : ℕ) ≤ n + 1 := Nat.le_succ_of_le j.is_le
  have hj' : (j : ℕ) + 1 ≤ n + 1 := Nat.succ_le_succ j.is_le
  set ι := AddMonoidHom.id (Site ((P.chainScales n m).cellNum (n + 1)))
  have ht := tendsto_planeWaveAverage_nhds_zero (LieSpace G.lieInput_of_compactSpace) θ
  -- near `0`: the closed forms of the functionals, the real regime, the invariance under `T_θ`,
  -- and the invertibility of the operators of the fine cosets
  filter_upwards [ht.eventually (hFc n m), ht.eventually (hFf n m),
    ht.eventually (hR n m j), ht.eventually (P.eventually_isGField_chainLandauConfig n m),
    eventually_isTopTranslationInvariant_chainLandauConfig_planeWaveAverage (hinv n m n le_rfl) θ,
    eventually_isUnit_comp_planeWaveAverage
      (f := fun B ↦ P.chainCosetGhostOperator n m ι (planeWave θ) (P.chainLandauConfig n m B))
      (analyticAt_chainCosetGhostOperator_apply ι (planeWave θ) hV)
      (by rw [h1]; exact isUnit_chainCosetGhostOperator_one ι (planeWave θ)) θ,
    eventually_isUnit_comp_planeWaveAverage
      (f := fun B ↦ P.chainCosetFeynmanOperator n m ι (planeWave θ) (P.chainLandauConfig n m B))
      (analyticAt_chainCosetFeynmanOperator_apply ι (planeWave θ) hV h1)
      (by rw [h1]; exact isUnit_chainCosetFeynmanOperator_one ι (planeWave θ)) θ,
    eventually_isUnit_comp_planeWaveAverage
      (f := fun B ↦ P.cosetLevelCovariance n m ι (planeWave θ) (P.chainLandauConfig n m B) j)
      (analyticAt_cosetLevelCovariance_apply ι (planeWave θ) hV h1 hj)
      (by rw [h1]; exact isUnit_cosetLevelCovariance_one ι (planeWave θ) hj) θ,
    eventually_isUnit_comp_planeWaveAverage
      (f := fun B ↦ P.cosetLevelCovariance n m ι (planeWave θ) (P.chainLandauConfig n m B) (j + 1))
      (analyticAt_cosetLevelCovariance_apply ι (planeWave θ) hV h1 hj')
      (by rw [h1]; exact isUnit_cosetLevelCovariance_one ι (planeWave θ) hj') θ,
    eventually_isUnit_comp_planeWaveAverage
      (f := fun B ↦ P.cosetLevelGhostOperator n m ι (planeWave θ) (P.chainLandauConfig n m B) j)
      (analyticAt_cosetLevelGhostOperator_apply ι (planeWave θ) hV h1 hj)
      (by rw [h1]; exact isUnit_cosetLevelGhostOperator_one ι (planeWave θ) hj) θ,
    eventually_isUnit_comp_planeWaveAverage
      (f := fun B ↦ P.cosetLevelGhostOperator n m ι (planeWave θ) (P.chainLandauConfig n m B)
        (j + 1))
      (analyticAt_cosetLevelGhostOperator_apply ι (planeWave θ) hV h1 hj')
      (by rw [h1]; exact isUnit_cosetLevelGhostOperator_one ι (planeWave θ) hj') θ]
    with B hFcB hFfB hRB hGB hTB hu hΔ hS hS' hΓ hΓ'
  simp only [windowCurrentTermOn]
  rw [AddChar.sum_blochPairsAbove]
  refine sum_congr rfl fun O hO ↦ ?_
  -- the functional of a level on the coarse pair is the sum over the fine pairs above it
  have hF (i : ℕ) (hi : i ≤ n + 1)
      (hSi : IsUnit (P.cosetLevelCovariance n m ι (planeWave θ) (P.windowConfig n m θ B) i))
      (hΓi : IsUnit (P.cosetLevelGhostOperator n m ι (planeWave θ) (P.windowConfig n m θ B) i)) :
      P.levelBlochFunctional n m (fun i ↦ (P.towerTranslationHom n m i).comp φ)
          ((planeWave θ).compAddMonoidHom φ) (P.windowConfig n m θ B) i O =
        ∑ O' ∈ AddChar.blochPairsAbove φ (planeWave θ) {O},
          P.levelBlochFunctional n m (P.towerTranslationHom n m) (planeWave θ)
            (P.windowConfig n m θ B) i O' :=
    (hFcB φ ((planeWave θ).compAddMonoidHom φ)
      (fun y hy ↦ fieldEquiv_translation_planeWaveAverage hy B) O hO i hi).trans
      ((levelBlochFeynmanFunctional_comp_eq_sum (θ := ι) φ hTB hi hu hΔ hSi hΓi hO).trans
        (sum_congr rfl fun O' hO' ↦ (hFfB ι (planeWave θ)
          (fun y hy ↦ fieldEquiv_translation_planeWaveAverage hy B) O'
          (AddChar.mem_nonzeroBlochPairs_of_mem_blochPairsAbove hO hO') i hi).symm))
  rw [P.levelBlochCurrentTerm_eq _ _ _ _ j.is_le,
    sum_congr rfl fun O' _ ↦ P.levelBlochCurrentTerm_eq _ _ _ _ j.is_le O', sum_sub_distrib,
    sum_sub_distrib, hF _ hj' hS' hΓ', hF _ hj hS hΓ]
  congr 1
  exact P.levelBlochLogNormalisation_comp_eq_sum j hGB hRB hTB φ O

/-- **The term of the current, read on the level `j + 1`, is the coset sum of the chain of the
step `j + 1` at the transported fields** (Supplement `S-prop:one-loop-window`, Step 2:
"`𝒥^{(j)}` … [is a functional] of the fields of the level `j + 1`"; [WL], the proof of
`lem:infinite-volume`: the change of units): in the regime, on every torus `𝕋_m` of the chain of
the step `n + 1`, at a label `q` of `T^{(n+1)}`, a level `j ≤ n` and a label `θ` of `T^{(j+1)}`
above `q` (`ψ_θ ∘ L^{n-j} = ψ_q`), near `0`, `windowLevelCurrentTerm` at the average `P_θ B` over
the translations `T_θ` is the sum over the pairs `𝒪 ≠ ℤψ_q` of the terms `𝒥^{(j)}_𝒪` of the last
level of the torus `𝕋_{m+n-j}` of the chain of the step `j + 1`, which has the same lattice
`T^{(j+1)}`, with the translations of `T^{(n+1)}` read through `levelTranslationHomCast`, at the
configuration `U(P_θ' B')` of the transported label `θ'` and field `B'`.

The average over `T_q` fixes `P_θ B` (`kerAverage_planeWaveAverage`); near `0` the configuration
`U^L_{j+1}` of the level is that of the window of the chain of the step `j + 1`, transported along
the equality of the sizes (`eventually_levelLandauConfig_eq_cast`), and the average over `T_θ` is
transported with the label (`planeWaveAverage_comp_bondCastEquiv`).  The terms `𝒥^{(j)}_𝒪` of the
two chains agree exactly at the transported configuration, block by block
(`levelBlochCurrentTerm_cast`). -/
theorem eventually_windowLevelCurrentTerm_comp_planeWaveAverage_eventuallyEq
    [ConnectedSpace G.carrier] :
    ∀ᶠ P : ZeroCouplingSetting G L in ZeroCouplingSetting.regime G L, ∀ n m j : ℕ,
      ∀ hj : j ≤ n, ∀ (q : Site ((P.chainScales n m).cellNum (n + 1)))
        (θ : Site ((P.chainScales n m).cellNum (j + 1))),
        (planeWave θ).compAddMonoidHom (P.levelTranslationHom n m j) = planeWave q →
        P.windowLevelCurrentTerm n m q j hj ∘ planeWaveAverage _ θ =ᶠ[𝓝 0] fun B ↦
          ∑ O ∈ ((planeWave (θ.cast (Scales.cellNum_torusChain_add_sub hj (j + 1)).symm)
                ).compAddMonoidHom (P.levelTranslationHomCast n m j hj)).nonzeroBlochPairs,
            P.levelBlochCurrentTerm j (m + (n - j))
              (fun i ↦ (P.levelTranslationHom j (m + (n - j)) i).comp
                (P.levelTranslationHomCast n m j hj))
              (fun i ↦ (P.towerTranslationHom j (m + (n - j)) i).comp
                (P.levelTranslationHomCast n m j hj))
              ((planeWave (θ.cast (Scales.cellNum_torusChain_add_sub hj (j + 1)).symm)
                ).compAddMonoidHom (P.levelTranslationHomCast n m j hj))
              (P.windowConfig j (m + (n - j))
                (θ.cast (Scales.cellNum_torusChain_add_sub hj (j + 1)).symm)
                (B ∘ Site.bondCastEquiv (Scales.cellNum_torusChain_add_sub hj (j + 1)))) j O := by
  filter_upwards [eventually_levelLandauConfig_eq_cast] with P hL n m j hj q θ hθ
  have ht := (planeWaveAverage (LieSpace G.lieInput_of_compactSpace) θ).continuous.tendsto 0
  rw [map_zero] at ht
  filter_upwards [ht.eventually (hL n m j hj)] with B hB
  -- the character of the cosets: `ψ_θ' ∘ ι = ψ_q`
  have hψ : (planeWave (θ.cast (Scales.cellNum_torusChain_add_sub hj (j + 1)).symm)
      ).compAddMonoidHom (P.levelTranslationHomCast n m j hj) = planeWave q := by
    rw [← hθ]
    ext a
    simp only [AddChar.compAddMonoidHom_apply, AddMonoidHom.comp_apply,
      AddEquiv.coe_toAddMonoidHom, Site.castAddEquiv_apply]
    exact planeWave_cast _ _ _
  rw [Function.comp_apply, windowLevelCurrentTerm, kerAverage_planeWaveAverage hθ, hB,
    planeWaveAverage_comp_bondCastEquiv, hψ]
  refine sum_congr rfl fun O _ ↦ ?_
  simpa only [AddMonoidHom.comp_id] using
    P.levelBlochCurrentTerm_cast (AddMonoidHom.id _) (planeWave q) O hj _

/-! ### The omitted points -/

open scoped Classical in
/-- **The symbols of the level `j + 1` on the cosets of `p` are sums over the fibres of the level
above the cosets `𝒪 ≠ ℤp`** (Supplement `S-prop:one-loop-window`, Step 2: "The fields of a level
decompose under the translations of `T^{(k)}` … the sum over the cosets of `T^{(k)}` is the sum
over `l` of the sums of the level at the external momentum `p₀ + l`, over the quasi-momenta of the
level which lie above the quasi-momenta of `T^{(k)}` outside `ℤp₀`"; the analogue at the levels
`j + 1` of `planeWaveSymbol_windowBareLevelFunctional_eq_sum`): in the regime, for every step
`n + 1` and level `j ≤ n`, on the tori `𝕋_m` of the chain of the step `n + 1`, `m` large, at a
label `q` of `T^{(n+1)}` and a label `θ` of `T^{(j+1)}` above it (`ψ_θ ∘ L^{n-j} = ψ_q`,
`levelTranslationHom`), the symbol at `θ` of `windowLevelCurrentTerm` is
`K⁻⁴ Σ_{χ ∘ L^{n-j} ∉ ℤψ_q} 𝓜_𝒥(θ, χ)`, `K` the side of `T^{(j+1)}`, with the integrand
`𝓜_𝒥 = levelCurrentFibreIntegrand` of the term of the current on the torus `𝕋_{m+n-j}` of the
chain of the step `j + 1`, which has the same lattice `T^{(j+1)}`
(`Scales.cellNum_torusChain_add_sub`; the labels and the characters are transported along that
equality).  The fibres `χ` are those of `T^{(j+1)}` which lie above the cosets `𝒪 ≠ ℤp`.  The
source works at `q ≠ 0`; the statement holds at every label.

The proof follows that of the level `0`, through the common step
`planeWaveSymbol_eq_sum_of_hasPlaneWaveFibreSum_blochPairsAbove_cast`:
* the symbol at `θ` is that of the function at the average over the translations `T_θ`
  (the function is of class `C²` at `0`, `eventually_contDiffAt_windowLevelCurrentTerm`);
* near `0` that function is the coset sum of the chain of the step `j + 1` at the transported
  fields, over the pairs `𝒪 ≠ ℤψ_q`
  (`eventually_windowLevelCurrentTerm_comp_planeWaveAverage_eventuallyEq`), which is the sum of
  `𝒥^{(j)}` over the fine pairs of `T^{(j+1)}` above them
  (`eventually_sum_levelBlochCurrentTerm_comp_eventuallyEq_windowCurrentTermOn`);
* the sum of `𝒥^{(j)}` over a set of pairs has the integrand on the characters of these pairs as
  sum over the fibres (`eventually_hasPlaneWaveFibreSum_windowCurrentTermOn`), so that its symbol
  is the sum of `levelCurrentFibreIntegrand` over the fibres above the cosets `𝒪 ≠ ℤp`. -/
theorem eventually_planeWaveSymbol_windowLevelCurrentTerm_eq_sum [ConnectedSpace G.carrier] :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∀ n j : ℕ, ∀ hj : j ≤ n, ∀ᶠ m in atTop,
      ∀ (q : Site ((P.chainScales n m).cellNum (n + 1)))
        (θ : Site ((P.chainScales n m).cellNum (j + 1))),
        (planeWave θ).compAddMonoidHom (P.levelTranslationHom n m j) = planeWave q →
        planeWaveSymbol (P.windowLevelCurrentTerm n m q j hj) θ =
          (((P.chainScales n m).cellNum (j + 1) : ℂ) ^ 4)⁻¹ •
            ∑ χ : AddChar (Site ((P.chainScales n m).cellNum (j + 1))) ℂ with
                χ.compAddMonoidHom (P.levelTranslationHom n m j) ∉
                  AddSubgroup.zmultiples (planeWave q),
              P.levelCurrentFibreIntegrand j (m + (n - j))
                (θ.cast (Scales.cellNum_torusChain_add_sub hj (j + 1)).symm) (Fin.last j)
                (χ.compAddMonoidHom (Site.castAddEquiv
                  (Scales.cellNum_torusChain_add_sub hj (j + 1))).toAddMonoidHom) := by
  filter_upwards [eventually_contDiffAt_windowLevelCurrentTerm,
    eventually_windowLevelCurrentTerm_comp_planeWaveAverage_eventuallyEq,
    eventually_sum_levelBlochCurrentTerm_comp_eventuallyEq_windowCurrentTermOn,
    eventually_hasPlaneWaveFibreSum_windowCurrentTermOn] with P hC hlift hfine hpair n j hj
  filter_upwards with m q θ hθ
  refine planeWaveSymbol_eq_sum_of_hasPlaneWaveFibreSum_blochPairsAbove_cast
    (Scales.cellNum_torusChain_add_sub hj (j + 1)).symm hθ (hC n m q j hj)
    ((hlift n m j hj q θ hθ).trans ?_)
    (hpair j (m + (n - j)) _ (Fin.last j) _ AddChar.blochPairsAbove_nonzeroBlochPairs_subset)
  -- the coarse coset sum of the chain of the step `j + 1` is its sum over the fine pairs, at the
  -- transported fields, which tend to `0` with `B`
  have ht : Tendsto (fun B : Fin 4 × Site ((P.chainScales n m).cellNum (j + 1)) →
      LieSpace G.lieInput_of_compactSpace ↦
        B ∘ Site.bondCastEquiv (Scales.cellNum_torusChain_add_sub hj (j + 1))) (𝓝 0) (𝓝 0) :=
    (continuous_pi fun _ ↦ continuous_apply _).tendsto' 0 0 rfl
  filter_upwards [ht.eventually (hfine j (m + (n - j)) (P.levelTranslationHomCast n m j hj)
    _ (Fin.last j))] with B hB
  exact hB

open scoped Matrix.Norms.L2Operator in
/-- **The integrands of the terms of the current are bounded at the momenta off `ℤp`** (Supplement
`S-prop:one-loop-window`, Step 2: the omitted points avoid "the singular points of the integrands
of the level, where these integrands are therefore bounded"; `S-sec:symbols`, "Symbols": "for `N`
larger than the ranges of the local operators the fibre of each operator at `U = 1` is its
infinite-volume symbol"): in the regime, for every level `j` and momenta `x`, `y`, there is a
bound `C` of the integrand `levelCurrentFibreIntegrand` of the term of the current, on the tori
`𝕋_m` of the chain of the step `j + 1`, `m` large, at every label `θ ≠ 0` of `T^{(j+1)}` of momentum
`x` and every character `ψ_s` of momentum `y`, `s ∉ ℤθ`.

The singular points `p' ≡ 0, ∓x` of the integrand lie in `ℤx + 2πℤ^4`, the momenta of the labels
of `ℤθ`, so that the labels `s ∉ ℤθ` are regular points.  The integrand has a symbol along the
chain (`eventually_exists_isTorusSymbolAlong_levelCurrentFibreIntegrand`, from the vertex families
of the cosets of the levels), so at the fixed momenta `(y, x)` it is eventually the value of the
symbol there (`eventually_exists_norm_levelCurrentFibreIntegrand_le`, at the last level of the
chain of the step `j + 1`). -/
theorem exists_norm_levelCurrentFibreIntegrand_le [ConnectedSpace G.carrier] :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∀ j : ℕ, ∀ x y : EuclideanSpace ℝ (Fin 4),
      ∃ C : ℝ, ∀ᶠ m in atTop, ∀ θ s : Site ((P.chainScales j m).cellNum (j + 1)), θ ≠ 0 →
        s ∉ AddSubgroup.zmultiples θ → torusMomentum θ = x → torusMomentum s = y →
          ‖P.levelCurrentFibreIntegrand j m θ (Fin.last j) (planeWave s)‖ ≤ C := by
  filter_upwards [eventually_exists_norm_levelCurrentFibreIntegrand_le] with P h j x y
  exact h j (Fin.last j) x y

open scoped Classical Matrix.Norms.L2Operator in
/-- **The symbols of the level `j + 1` on the cosets of `p` are the coset sums of the level, up to
the omitted points** (Supplement `S-prop:one-loop-window`, Step 2: "the sum over the cosets of
`T^{(k)}` is the sum over `l` of the sums of the level at the external momentum `p₀ + l`, over the
quasi-momenta of the level which lie above the quasi-momenta of `T^{(k)}` outside `ℤp₀`.  Besides
`ℤ(p₀ + l)` these sums omit a set of points which does not depend on `m` and avoids the singular
points of the integrands of the level, where these integrands are therefore bounded"): in the
regime, for every step `n + 1`, level `j ≤ n`, momentum `p ≢ 0`, `2p ≢ 0` modulo `2π` of a label
of `T^{(n+1)}` on a torus of the chain, and alias `p + 2πl`, at the momentum
`x = L^{-(n-j)}(p + 2πl)` (reduced into `(-π, π]^4`) of `T^{(j+1)}`,
the symbol on the torus `𝕋_m` of the chain of the step `n + 1` of the term of the current on the
cosets of `p`, read on the level `j + 1` (`windowLevelCurrentSymbol`), minus the coset sum of the
level at `x` on the torus `𝕋_{m+n-j}` of the chain of the step `j + 1`, which has the same lattice
`T^{(j+1)}` (`Scales.cellNum_torusChain_add_sub`; `currentWindowSymbol`), tends to `0` as `m → ∞`.

Both are `|T^{(j+1)}|⁻¹` times sums of the one-loop integrand of the level at the external
momentum `x` over the quasi-momenta of `T^{(j+1)}`: the first omits those above `ℤp`, the second
those of `ℤx`.  At the momenta `x` which are not aliases of `p` the statement would be false: `-x`
is then not above `ℤp`.  The momentum `p` must be that of a label (so in `(-π, π]^4`): for
`p + 2πe` the symbols on the left vanish, while the alias `l = -e` of `p + 2πe` is the alias `0` of
`p` (`reducedAliasMomentum_shift`).

The proof: on the torus `𝕋_m`, `m ≥ m₀`, with labels `q` of momentum `p` and `θ` of momentum `x`
above it (the alias label of `q`, `castHom_aliasLabel`), the first symbol is the sum of the
integrand over the fibres above the cosets `𝒪 ≠ ℤp`
(`eventually_planeWaveSymbol_windowLevelCurrentTerm_eq_sum`), the second its sum over
the fibres off `ℤψ_θ` (`eventually_hasPlaneWaveFibreSum_windowCurrentTerm`, transported along
`sum_not_mem_zmultiples_planeWave_cast`); the difference is minus the sum over the fibres above
`ℤψ_q` outside `ℤψ_θ` (`AddChar.sum_compAddMonoidHom_not_mem_sub_sum_not_mem`), at which the
integrand is bounded (`exists_norm_levelCurrentFibreIntegrand_le`), and which do not
contribute to the limit (`Scales.tendsto_inv_pow_smul_sum_omittedFibres_torusChain`). -/
theorem tendsto_windowLevelCurrentSymbol_sub_currentWindowSymbol [ConnectedSpace G.carrier] :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∀ n j : ℕ, ∀ hj : j ≤ n, ∀ p : Fin 4 → ℝ,
      IsWindowMomentum p → ∀ m₀ : ℕ, ∀ q₀ : Site ((P.chainScales n m₀).cellNum (n + 1)),
        momentum q₀ = p → ∀ l : Fin 4 → ℤ,
        Tendsto (fun m ↦ P.windowLevelCurrentSymbol n m j hj p
              (reducedAliasMomentum (Blocks.half L (n - j)) p l) -
            P.currentWindowSymbol j (m + (n - j))
              (reducedAliasMomentum (Blocks.half L (n - j)) p l)) atTop (𝓝 0) := by
  filter_upwards [eventually_planeWaveSymbol_windowLevelCurrentTerm_eq_sum,
    exists_norm_levelCurrentFibreIntegrand_le, eventually_hasPlaneWaveFibreSum_windowCurrentTerm]
    with P hlev hbd hwin n j hj p hp m₀ q₀ hq₀ l
  set x := reducedAliasMomentum (Blocks.half L (n - j)) p l
  have e (m : ℕ) : (P.chainScales n m).cellNum (j + 1) =
      (P.chainScales j (m + (n - j))).cellNum (j + 1) :=
    (Scales.cellNum_torusChain_add_sub hj (j + 1)).symm
  -- on the tori `m ≥ m₀`, a label `q m` of momentum `p`, and its alias `θ m` of momentum `x`
  obtain ⟨q, hq⟩ := P.exists_forall_momentum_eq_chainScales n (n + 1) q₀
  set θ := fun m ↦ aliasLabel ((P.chainScales n m).cellNum (j + 1)) (q m) l
  have hθq (m : ℕ) : (planeWave (θ m)).compAddMonoidHom
      ((P.chainScales n m).cellCentreHom (Nat.succ_le_succ hj)
        (P.succ_le_chainScales_k m (Fin.last n))) = planeWave (q m) := by
    rw [Scales.planeWave_comp_cellCentreHom]
    exact congrArg planeWave (funext (castHom_aliasLabel _ (q m) l))
  have hθx (m : ℕ) (hm : m₀ ≤ m) : momentum (θ m) = x := by
    rw [Scales.momentum_aliasLabel_eq_reducedAliasMomentum _ (Nat.succ_le_succ hj)
      (Nat.le_add_left _ _), hq m hm, hq₀, P.chainScales_L, Nat.succ_sub_succ]
  have hθ0 (m : ℕ) (hm : m₀ ≤ m) : θ m ≠ 0 :=
    aliasLabel_ne_zero (Scales.cellNum_dvd_cellNum _ (Nat.succ_le_succ hj) (Nat.le_add_left _ _))
      (hp.label_ne_zero ((hq m hm).trans hq₀)) l
  -- the integrand of the level, read on the labels of `T^{(j+1)}` of `𝕋_m`
  set g := fun m (s : Site ((P.chainScales n m).cellNum (j + 1))) ↦
    P.levelCurrentFibreIntegrand j (m + (n - j)) ((θ m).cast (e m)) (Fin.last j)
      (planeWave (s.cast (e m)))
  have hg (y : EuclideanSpace ℝ (Fin 4)) : ∃ C, ∀ᶠ m in atTop, ∀ s,
      planeWave s ∉ AddSubgroup.zmultiples (planeWave (θ m)) → torusMomentum s = y →
        ‖g m s‖ ≤ C := by
    obtain ⟨C, hC⟩ := hbd j (WithLp.toLp 2 x) y
    refine ⟨C, ?_⟩
    filter_upwards [eventually_ge_atTop m₀, (tendsto_add_atTop_nat (n - j)).eventually hC]
      with m hm hCm s hs hsy
    refine hCm ((θ m).cast (e m)) (Site.cast (e m) s) ((Site.castAddEquiv (e m)).map_ne_zero_iff.2
      (hθ0 m hm)) ?_ (by rw [Site.torusMomentum_cast, ← toLp_momentum, hθx m hm])
      (by rw [Site.torusMomentum_cast, hsy])
    rwa [Site.cast_mem_zmultiples_cast_iff, ← planeWave_mem_zmultiples_iff]
  have h := (Scales.tendsto_inv_pow_smul_sum_omittedFibres_torusChain (𝕜 := ℂ)
    (Nat.succ_le_succ hj) le_rfl q θ hθq (m₀ := m₀) ?_ g hg).neg
  · rw [neg_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop m₀, hlev n j hj] with m hm hlevm
    have e₁ : P.windowLevelCurrentSymbol n m j hj p x =
        planeWaveSymbol (P.windowLevelCurrentTerm n m (q m) j hj) (θ m) := by
      rw [← hθx m hm, ← hq₀, ← hq m hm, windowLevelCurrentSymbol_momentum]
    have e₂ : P.currentWindowSymbol j (m + (n - j)) x =
        (((P.chainScales j (m + (n - j))).cellNum (j + 1) : ℂ) ^ 4)⁻¹ •
          ∑ χ with χ ∉ AddSubgroup.zmultiples (planeWave ((θ m).cast (e m))),
            P.levelCurrentFibreIntegrand j (m + (n - j)) ((θ m).cast (e m)) (Fin.last j) χ := by
      have h0 : (θ m).cast (e m) ≠ 0 := (Site.castAddEquiv (e m)).map_ne_zero_iff.2 (hθ0 m hm)
      rw [← hθx m hm, ← Site.momentum_cast (e m), currentWindowSymbol, atMomentum_momentum]
      simp only [h0, ↓reduceIte]
      exact (hwin j (m + (n - j)) ((θ m).cast (e m)) (Fin.last j)).planeWaveSymbol_eq
    have hφ := P.levelTranslationHom_of_le (m := m) hj
    have hK : (((P.chainScales j (m + (n - j))).cellNum (j + 1) : ℂ) ^ 4)⁻¹ =
        (((P.chainScales n m).cellNum (j + 1) : ℂ) ^ 4)⁻¹ := by
      rw [e m]
    have hθφ :
        (planeWave (θ m)).compAddMonoidHom (P.levelTranslationHom n m j) = planeWave (q m) := by
      rw [hφ]
      exact hθq m
    rw [e₁, e₂, hlevm (q m) (θ m) hθφ,
      sum_not_mem_zmultiples_planeWave_cast (e m) (θ m), hK, ← smul_sub, hφ,
      AddChar.sum_compAddMonoidHom_not_mem_sub_sum_not_mem _ (hθq m), smul_neg,
      sum_filter_planeWave]
    simp only [g, planeWave_cast_eq_compAddMonoidHom]
  · filter_upwards [eventually_ge_atTop m₀] with m hm
    rw [← toLp_momentum, ← toLp_momentum, hθx m hm, hθx m₀ le_rfl]

open scoped Classical in
/-- **The symbols of `-F_0` on the cosets of `p`, read on the bare level, are sums over the fibres
above the cosets `𝒪 ≠ ℤp`** (Supplement `S-prop:one-loop-window`, Step 2: "the fields of a level
decompose under the translations of `T^{(k)}` … the sum over the cosets of `T^{(k)}` is the sum
over `l` of the sums of the level at the external momentum `p₀ + l`, over the quasi-momenta of the
level which lie above the quasi-momenta of `T^{(k)}` outside `ℤp₀`"; `S-prop:bare-polarisation`,
Steps 1–2, on each coset): for every setting, on the torus `𝕋_m` of the chain of the step `n + 1`,
of fine side `K`, at a label `q` of `T^{(n+1)}` and a label `θ` of the fine lattice above it
(`ψ_θ ∘ L^{n+1} = ψ_q`, `fineTranslationHom`), the symbol at `θ` of `windowBareLevelFunctional` is
`K⁻⁴ Σ_{χ ∘ L^{n+1} ∉ ℤψ_q} 𝓜_θ(χ)`, with the integrand `𝓜_θ` of the bare functional through the
Feynman gauge determinant (`bareFeynmanGaugeIntegrand`) at `θ`: the fibres `χ` of the fine lattice
which lie above the cosets `𝒪 ≠ ℤp`.  The source works in the regime and at `p ≠ 0`; the identity
uses neither, and is stated for every setting and every label.

The proof is the common step `planeWaveSymbol_eq_sum_of_hasPlaneWaveFibreSum_blochPairsAbove`:
the symbol at `θ` is that of the function at the average `P_θ B` over the translations `T_θ` of
the fine lattice (the function is analytic at `0`, `analyticAt_windowBareLevelFunctional`).  There
the configuration is fixed by `T_θ`, which contain the translations `T_p` read on the fine lattice,
and each coarse real Bloch block is spanned by the fine blocks above it, each invariant under the
operators of the level `0`: the functional of a coarse pair is the sum of the functionals of the
fine pairs above it
(`windowBareLevelFunctional_comp_planeWaveAverage_eventuallyEq`, from
`Representation.IsKerIntertwining.det_blochBlockMap_comp`).  So the function is, near `0`, the bare
functional at `θ` on the fine pairs above the cosets `𝒪 ≠ ℤp` (`bareCosetFunctionalOn`), whose
symbol is `K⁻⁴` times the sum of `𝓜_θ` over the fibres of these pairs
(`hasPlaneWaveFibreSum_bareCosetFunctionalOn`); these fibres are the `χ` with
`χ ∘ L^{n+1} ∉ ℤψ_q` (`AddChar.blochPair_mem_blochPairsAbove_nonzeroBlochPairs_iff`). -/
theorem planeWaveSymbol_windowBareLevelFunctional_eq_sum (P : ZeroCouplingSetting G L) (n m : ℕ)
    (q : Site ((P.chainScales n m).cellNum (n + 1))) (θ : Site ((P.chainScales n m).cellNum 0))
    (hθ : (planeWave θ).compAddMonoidHom (P.fineTranslationHom n m) = planeWave q) :
    planeWaveSymbol (P.windowBareLevelFunctional n m q) θ =
      (((P.chainScales n m).cellNum 0 : ℂ) ^ 4)⁻¹ •
        ∑ χ with χ.compAddMonoidHom (P.fineTranslationHom n m) ∉
            AddSubgroup.zmultiples (planeWave q),
          bareFeynmanGaugeIntegrand G.lieInput_of_compactSpace θ χ :=
  planeWaveSymbol_eq_sum_of_hasPlaneWaveFibreSum_blochPairsAbove hθ
    (P.analyticAt_windowBareLevelFunctional n m q).contDiffAt
    (P.windowBareLevelFunctional_comp_planeWaveAverage_eventuallyEq n m hθ)
    (hasPlaneWaveFibreSum_bareCosetFunctionalOn _ θ
      AddChar.blochPairsAbove_nonzeroBlochPairs_subset)

open scoped Classical in
/-- **On each torus, the symbols of the bare level on the cosets of `p` and the coset sums of the
bare torus differ by the fibres above `ℤp` outside `ℤθ`** (Supplement `S-prop:one-loop-window`,
Step 2: "besides `ℤ(p₀ + l)` these sums omit a set of points"): for every setting, on the torus
`𝕋_m` of the chain of the step `n + 1`, of fine side `K`, at a label `q` of `T^{(n+1)}` and a label
`θ` of the fine lattice above it, the symbol at `θ` of `windowBareLevelFunctional` minus that of
`bareCosetFunctional` is `-K⁻⁴ Σ_s 𝓜_θ(ψ_s)` over the labels `s` with `ψ_s ∉ ℤψ_θ` and
`ψ_s ∘ L^{n+1} ∈ ℤψ_q`: the first symbol omits the fibres above `ℤψ_q`
(`planeWaveSymbol_windowBareLevelFunctional_eq_sum`), the second those of `ℤψ_θ`
(`hasPlaneWaveFibreSum_bareCosetFunctional_feynmanGauge`), which lie above `ℤψ_q`. -/
theorem planeWaveSymbol_windowBareLevelFunctional_sub_bareCosetFunctional
    (P : ZeroCouplingSetting G L) (n m : ℕ) (q : Site ((P.chainScales n m).cellNum (n + 1)))
    (θ : Site ((P.chainScales n m).cellNum 0))
    (hθ : (planeWave θ).compAddMonoidHom (P.fineTranslationHom n m) = planeWave q) :
    planeWaveSymbol (P.windowBareLevelFunctional n m q) θ -
        planeWaveSymbol (bareCosetFunctional G.lieInput_of_compactSpace θ) θ =
      -((((P.chainScales n m).cellNum 0 : ℂ) ^ 4)⁻¹ •
        ∑ s with planeWave s ∉ AddSubgroup.zmultiples (planeWave θ) ∧
            (planeWave s).compAddMonoidHom (P.fineTranslationHom n m) ∈
              AddSubgroup.zmultiples (planeWave q),
          bareFeynmanGaugeIntegrand G.lieInput_of_compactSpace θ (planeWave s)) := by
  rw [P.planeWaveSymbol_windowBareLevelFunctional_eq_sum n m q θ hθ,
    (hasPlaneWaveFibreSum_bareCosetFunctional_feynmanGauge _ θ).planeWaveSymbol_eq, ← smul_sub,
    AddChar.sum_compAddMonoidHom_not_mem_sub_sum_not_mem _ hθ, smul_neg, sum_filter_planeWave]

open scoped Matrix.Norms.L2Operator in
/-- **The symbols of the bare level on the cosets of `p` are the coset sums of the bare tori, up to
the omitted points** (Supplement `S-prop:one-loop-window`, Step 2, at the level `0`; as
`tendsto_windowLevelCurrentSymbol_sub_currentWindowSymbol`): in the regime, for every step `n + 1`,
momentum `p ≢ 0`, `2p ≢ 0` modulo `2π` of a label of `T^{(n+1)}` on a torus of the chain, and
alias `p + 2πl`, at the momentum `x = L^{-(n+1)}(p + 2πl)` (reduced into `(-π, π]^4`) of the
fine lattice, the symbol on the torus `𝕋_m` of the chain of the step `n + 1` of `-F_0` on the
cosets of `p`, read on the bare level (`windowBareLevelSymbol`), minus the coset sum `Ψ^{(K)}_0(x)`
of the bare torus of the same side `K` (`bareCosetSymbol`), tends to `0` as `m → ∞`: the first
omits the quasi-momenta above `ℤp`, the
second those of `ℤx`, and the singular points `0, -x` of the bare integrand lie in both.  As in
`tendsto_windowLevelCurrentSymbol_sub_currentWindowSymbol`, `p` must be the momentum of a label.

The proof: on the torus `𝕋_m`, `m ≥ m₀`, with labels `q` of momentum `p` and `θ` of momentum `x`
above it (the alias label of `q`, `castHom_aliasLabel`), the difference is
`-K⁻⁴ Σ_s 𝓜_θ(ψ_s)` over the labels `s` above `ℤψ_q` outside `ℤψ_θ`
(`planeWaveSymbol_windowBareLevelFunctional_sub_bareCosetFunctional`).  For `K` large the
integrand at these labels is the symbol `M(p_s, x)` of the integrand
(`exists_isTorusSymbolOf_bareFeynmanGaugeIntegrand`), so that it is bounded at each momentum, and
such labels do not contribute to the limit
(`Scales.tendsto_inv_pow_smul_sum_omittedFibres_torusChain`). -/
theorem tendsto_windowBareLevelSymbol_sub_bareCosetSymbol [ConnectedSpace G.carrier] :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∀ n : ℕ, ∀ p : Fin 4 → ℝ, IsWindowMomentum p →
      ∀ m₀ : ℕ, ∀ q₀ : Site ((P.chainScales n m₀).cellNum (n + 1)), momentum q₀ = p →
        ∀ l : Fin 4 → ℤ,
        Tendsto (fun m ↦ P.windowBareLevelSymbol n m p
              (reducedAliasMomentum (Blocks.half L (n + 1)) p l) -
            bareCosetSymbol G ((P.chainScales n m).cellNum 0)
              (reducedAliasMomentum (Blocks.half L (n + 1)) p l))
          atTop (𝓝 0) := by
  classical
  obtain ⟨M, hM⟩ := exists_isTorusSymbolOf_bareFeynmanGaugeIntegrand G.lieInput_of_compactSpace
  refine .of_forall fun P n p hp m₀ q₀ hq₀ l ↦ ?_
  set x := reducedAliasMomentum (Blocks.half L (n + 1)) p l
  -- on the tori `m ≥ m₀`, a label `q m` of momentum `p`, and its alias `θ m` of momentum `x`
  obtain ⟨q, hq⟩ := P.exists_forall_momentum_eq_chainScales n (n + 1) q₀
  set θ := fun m ↦ aliasLabel ((P.chainScales n m).cellNum 0) (q m) l
  have hθq (m : ℕ) :
      (planeWave (θ m)).compAddMonoidHom (P.fineTranslationHom n m) = planeWave (q m) := by
    rw [Scales.planeWave_comp_cellCentreHom]
    exact congrArg planeWave (funext (castHom_aliasLabel _ (q m) l))
  have hθx (m : ℕ) (hm : m₀ ≤ m) : momentum (θ m) = x := by
    rw [Scales.momentum_aliasLabel_eq_reducedAliasMomentum (P.chainScales n m) (k := n + 1)
      (Nat.zero_le _) (Nat.le_add_left _ _), hq m hm, hq₀, P.chainScales_L, Nat.sub_zero]
  have hθ0 (m : ℕ) (hm : m₀ ≤ m) : θ m ≠ 0 :=
    aliasLabel_ne_zero (Scales.cellNum_dvd_cellNum _ (Nat.zero_le (n + 1)) (Nat.le_add_left _ _))
      (hp.label_ne_zero ((hq m hm).trans hq₀)) l
  -- for `K` large the integrand at the fibres off `ℤψ_θ` is the symbol `M`
  have hg (y : EuclideanSpace ℝ (Fin 4)) : ∃ C, ∀ᶠ m in atTop, ∀ s,
      planeWave s ∉ AddSubgroup.zmultiples (planeWave (θ m)) → torusMomentum s = y →
        ‖bareFeynmanGaugeIntegrand G.lieInput_of_compactSpace (θ m) (planeWave s)‖ ≤ C := by
    refine ⟨‖M y (WithLp.toLp 2 x)‖, ?_⟩
    filter_upwards [eventually_ge_atTop m₀, (Scales.tendsto_pnat_cellNum_torusChain (L := L)
      (hL := P.odd_L) (h3 := P.three_le_L) (n := n) (e := P.e) 0).eventually
        hM.eventually_apply_torusMomentum] with m hm hMm s hs hsy
    calc ‖bareFeynmanGaugeIntegrand G.lieInput_of_compactSpace (θ m) (planeWave s)‖
        = ‖M (torusMomentum s) (torusMomentum (θ m))‖ :=
          congrArg _ (hMm (θ m) s
            ⟨hθ0 m hm, fun h' ↦ hs (planeWave_mem_zmultiples_iff.2 h')⟩).symm
      _ = ‖M y (WithLp.toLp 2 x)‖ := by rw [hsy, ← toLp_momentum, hθx m hm]
      _ ≤ _ := le_rfl
  have h := (Scales.tendsto_inv_pow_smul_sum_omittedFibres_torusChain (𝕜 := ℂ)
    (Nat.zero_le (n + 1)) le_rfl q θ hθq (m₀ := m₀) ?_
    (fun m s ↦ bareFeynmanGaugeIntegrand G.lieInput_of_compactSpace (θ m) (planeWave s)) hg).neg
  · rw [neg_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop m₀] with m hm
    have e₁ : P.windowBareLevelSymbol n m p x =
        planeWaveSymbol (P.windowBareLevelFunctional n m (q m)) (θ m) := by
      rw [← hθx m hm, ← (hq m hm).trans hq₀, windowBareLevelSymbol_momentum]
    have e₂ : bareCosetSymbol G ((P.chainScales n m).cellNum 0) x =
        planeWaveSymbol (bareCosetFunctional G.lieInput_of_compactSpace (θ m)) (θ m) := by
      rw [← hθx m hm, bareCosetSymbol, atMomentum_momentum]
      exact ite_eq_right_of_eq_false _ _ (eq_false (hθ0 m hm))
    rw [e₁, e₂, P.planeWaveSymbol_windowBareLevelFunctional_sub_bareCosetFunctional n m (q m) (θ m)
      (hθq m)]
  · filter_upwards [eventually_ge_atTop m₀] with m hm
    rw [← toLp_momentum, ← toLp_momentum, hθx m hm, hθx m₀ le_rfl]

/-! ### The convergence at the aliases -/

/-- **The symbols of the level `j + 1` on the cosets of `p` converge at the aliases** (Supplement
`S-prop:one-loop-window`, Step 2: "by `S-lem:infinite-volume`, as `m → ∞` these sums converge to
the alias sums of the symbols of `S-prop:current-terms`"): in the regime, for every step `n + 1`,
level `j ≤ n`, momentum `p ≢ 0`, `2p ≢ 0` modulo `2π` of a label of `T^{(n+1)}` on a torus of the
chain, and alias `p + 2πl`, the symbols of the term of the current on the cosets of `p`, read on
the level `j + 1`, tend to `Π^{(j)}_𝒥(x)` at the momentum `x = L^{-(n-j)}(p + 2πl)` of the alias:
they are the coset sums of the level up to the omitted points
(`tendsto_windowLevelCurrentSymbol_sub_currentWindowSymbol`), which converge along the chain of the
step `j + 1` (`tendsto_currentWindowSymbol`), `x` being the momentum of the label of the alias on
the lattice `T^{(j+1)}`, the top lattice of a torus of that chain
(`Scales.cellNum_torusChain_add_sub`). -/
theorem tendsto_windowLevelCurrentSymbol_reducedAliasMomentum
    [ConnectedSpace G.carrier] (hsimple : G.IsSimple) :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∀ n j : ℕ, ∀ hj : j ≤ n, ∀ p : Fin 4 → ℝ,
      IsWindowMomentum p → ∀ m₀ : ℕ, ∀ q₀ : Site ((P.chainScales n m₀).cellNum (n + 1)),
        momentum q₀ = p → ∀ l : Fin 4 → ℤ,
          Tendsto (fun m ↦ P.windowLevelCurrentSymbol n m j hj p
              (reducedAliasMomentum (Blocks.half L (n - j)) p l)) atTop
            (𝓝 (P.currentTermSymbol j (reducedAliasMomentum (Blocks.half L (n - j)) p l))) := by
  filter_upwards [tendsto_windowLevelCurrentSymbol_sub_currentWindowSymbol,
    tendsto_currentWindowSymbol hsimple] with P hb hc n j hj p hp m₀ q₀ hq₀ l
  -- the alias is the momentum of a label of the top lattice of a torus of the chain of `j + 1`
  have hx : momentum (aliasLabel ((P.chainScales n m₀).cellNum (j + 1)) q₀ l) =
      reducedAliasMomentum (Blocks.half L (n - j)) p l := by
    rw [Scales.momentum_aliasLabel_eq_reducedAliasMomentum _ (Nat.succ_le_succ hj)
      (Nat.le_add_left _ _), hq₀, P.chainScales_L, Nat.succ_sub_succ]
  have h := (hc j (m₀ + (n - j)) ((aliasLabel ((P.chainScales n m₀).cellNum (j + 1)) q₀ l).cast
    (Scales.cellNum_torusChain_add_sub hj (j + 1)).symm)).comp (tendsto_add_atTop_nat (n - j))
  rw [Site.momentum_cast, hx] at h
  simpa using (hb n j hj p hp m₀ q₀ hq₀ l).add h

/-- **The symbols of the bare level on the cosets of `p` converge at the aliases** (Supplement
`S-prop:one-loop-window`, Step 2, at the level `0`: the sums "converge to the alias sums of the
symbols of `S-prop:bare-polarisation`"): in the regime, for every step `n + 1`, momentum `p ≢ 0`,
`2p ≢ 0` modulo `2π` of a label of `T^{(n+1)}` on a torus of the chain, and alias `p + 2πl`, the
symbols of `-F_0` on the cosets of `p`, read on the bare level, tend to `Ψ_0(x)` at the momentum
`x = L^{-(n+1)}(p + 2πl)` of the alias: they are the coset sums of the bare tori up to the omitted
points (`tendsto_windowBareLevelSymbol_sub_bareCosetSymbol`), which converge as the sides of the
fine lattices of the chain grow through the sides of the tori of which `x` is a momentum
(`tendsto_bareCosetSymbol`, `Scales.tendsto_cellNum_torusChain_torusSides`). -/
theorem tendsto_windowBareLevelSymbol_reducedAliasMomentum
    [ConnectedSpace G.carrier] :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∀ n : ℕ, ∀ p : Fin 4 → ℝ, IsWindowMomentum p →
      ∀ m₀ : ℕ, ∀ q₀ : Site ((P.chainScales n m₀).cellNum (n + 1)), momentum q₀ = p →
        ∀ l : Fin 4 → ℤ,
          Tendsto (fun m ↦ P.windowBareLevelSymbol n m p
              (reducedAliasMomentum (Blocks.half L (n + 1)) p l)) atTop
            (𝓝 (bareSymbol G (reducedAliasMomentum (Blocks.half L (n + 1)) p l))) := by
  filter_upwards [tendsto_windowBareLevelSymbol_sub_bareCosetSymbol] with P hb n p hp m₀ q₀ hq₀ l
  -- the alias is the momentum of a label of the fine lattice of a torus of the chain
  have hx : momentum (aliasLabel ((P.chainScales n m₀).cellNum 0) q₀ l) =
      reducedAliasMomentum (Blocks.half L (n + 1)) p l := by
    rw [Scales.momentum_aliasLabel_eq_reducedAliasMomentum (P.chainScales n m₀) (k := n + 1)
      (Nat.zero_le _) (Nat.le_add_left _ _), hq₀, P.chainScales_L, Nat.sub_zero]
  have hK := Scales.tendsto_cellNum_torusChain_torusSides (n := n) (e := P.e) (hL := P.odd_L)
    (h3 := P.three_le_L) 0 m₀ (aliasLabel ((P.chainScales n m₀).cellNum 0) q₀ l)
  rw [← toLp_momentum, hx] at hK
  have h := (tendsto_bareCosetSymbol G _).comp hK
  rw [← zero_add (bareSymbol G _)]
  exact ((hb n p hp m₀ q₀ hq₀ l).add h).congr fun m ↦ sub_add_cancel _ _

end ZeroCouplingSetting

end CoreLean.WilsonLoop
