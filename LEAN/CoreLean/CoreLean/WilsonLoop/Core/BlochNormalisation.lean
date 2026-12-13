import CoreLean.WilsonLoop.Core.OneLoopCosets
import CoreLean.WilsonLoop.Core.UnitDataTranslation
import CoreLean.WilsonLoop.Core.ZeroCoupling
import CoreLean.WilsonLoop.ForMathlib.MeasureTheory.Measure.Haar.PiLp

/-!
# The normalisation of a step on the Bloch cosets

Step 1 of the proof of Supplement `S-prop:one-loop-window`: "The configuration `U(τ)` is invariant
under the translations of `T^{(k)}` which fix `B`, so that every operator in these factors commutes
with them, and each `log Z^{(j)}` is the sum of its restrictions to the fields of the cosets of
`p₀`."  This file defines these restrictions and proves the identity, at any configuration which
is invariant under the translations `T_p = ker ψ₀` which fix the plane wave `ψ₀`.

In the chart `B = C B̃ + h μ` of [WL] `lem:zero-coupling-family`,
`Z^{(j)} = ∏_c |det(L q_c)|⁻¹ ∫ e^{-⟨B̃, Γ B̃⟩/2} dB̃` (`unitGaussianNormalisation_eq`), with the
map `ν ↦ (L q_c ν(c))_c` of the central bonds (`UnitFormData.centralMap`) and the form
`Γ = C^* Δ^{(j)} C` on the star bonds (`UnitFormData.starGamma`).  At an invariant configuration
both commute with `T_p` (`UnitFormData.isKerIntertwining_centralMap`,
`UnitFormData.isKerIntertwining_starGamma`), so that both factors are products over the real
Bloch blocks `X_𝒪` of the pairs `{𝒪, -𝒪}`
(`Representation.IsKerIntertwining.det_eq_prod_det_blochBlockMap`,
`Representation.IsKerIntertwining.integral_exp_neg_inner_div_two_eq_prod`).

## Main definitions

* `CoreLean.WilsonLoop.UnitFormData.blochLogNormalisation hG d hS φ ψ₀ O`: **the logarithm of the
  normalisation of the step restricted to the Bloch block `O`**,
  `log Z_O = -log |det (L q)_O| + log ∫_{X_O} e^{-⟨B̃, Γ_O B̃⟩/2} dB̃`, at the data `d` of any
  configuration (a total definition: the blocks are compressions).
* `CoreLean.WilsonLoop.ZeroCouplingSetting.levelBlochLogNormalisation`: the same for the
  normalisation `Z^{(j)}` of the level `j + 1` on the torus `𝕋_m` of the chain.

## Main statements

* `UnitFormData.log_unitGaussianNormalisation_eq_add_sum`,
  `ZeroCouplingSetting.log_levelNormalisation_eq_add_sum`: **`log Z^{(j)}` is the term of the coset
  `ℤp` plus the sum over the cosets `𝒪 ≠ ℤp` of its restrictions**, at a configuration invariant
  under `T_p`, in a real setting with `Γ` positive definite.
* `ZeroCouplingSetting.sum_log_levelNormalisation_eq_add`: summed over the levels, with the
  restrictions as the logarithms of the abstract coset machinery (`blochCurrentTerm`), the sum
  telescopes to the terms of `ℤp` plus `F_{n+1} - F_0 + 𝒥_{n+1}`.
* `isInvariant_torusUnitData`: the data of the torus are invariant under the symmetries of
  `T^{(j+1)}` which fix the configuration.

## Implementation notes

* **The restriction to a coset.**  The source restricts the δ-constrained integral
  `Z^{(j)} = ∫ δ(L Q̃ B) e^{-⟨B, Δ B⟩/2} dB` to the fields of the cosets.  Here the restriction is
  taken in the chart of [WL] `lem:zero-coupling-family`, the factor `∏_c |det(L q_c)|⁻¹` of the
  central bonds and the Gaussian integral of `Γ` being restricted separately: both are
  translation covariant at an invariant configuration, and the chart maps the fields of a coset to
  the fields of the same coset.
* **The configuration.**  The identity is stated for any configuration `U` invariant under the
  translations `T_p` (the hypothesis `hinv`), with the conditions of the regime of the
  symmetries of `Z^{(j)}` (`gaussianNormalisation_latticeSymm`).  Near the minimiser these are
  discharged by `eventually_avgLoopsLtIn_levelUnitData_levelMinimiser`,
  `eventually_isRealUnitAverage_posDef_levelMinimiser` and, for the transports, by
  `hasMeanTransports_torusUnitData_gauge_iff`.  Step 1 applies it at the configuration
  `U(τ) = e^{i a_0 𝓗_k(τB)}` in the Landau gauge, whose invariance is Supplement
  `S-lem:top-taylor`(i).
* **The group.**  The translations act through `φ : H →+ Site m`, so that every level of the step
  `n + 1` is read with the translations of the top lattice, as the abstract coset machinery
  (`blochLevelFunctional`, `blochCurrentTerm`) requires.

## References

* Supplement `S-sec:symbols` ("Cosets"), `S-prop:one-loop-window` (Step 1, `S-eq:window-identity`).
* [WL] `eq:gaussian-normalisation`, `lem:zero-coupling-family` (proof).
-/

open Finset MeasureTheory Representation

noncomputable section

namespace CoreLean

variable {N : ℕ}

namespace WilsonLoop

open GaugeGroup

namespace UnitFormData

variable [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) {L m : ℕ} [NeZero m] [NeZero (L * m)]
  (d : UnitFormData N L m) (hS : d.sets.IsTranslationInvariant) {H : Type*} [AddCommGroup H]
  (φ : H →+ Site m) (ψ₀ : AddChar H ℂ)

/-- **The logarithm of the normalisation of the step restricted to the Bloch block `O`**
(Supplement `S-prop:one-loop-window`, Step 1: "the restrictions of `log Z^{(j)}` to the fields of
the cosets"): `log Z_O = -log |det (L q)_O| + log ∫_{X_O} e^{-⟨B̃, Γ_O B̃⟩/2} dB̃`, with the block
`(L q)_O` of the map `ν ↦ (L q_c ν(c))_c` of the central bonds (`centralMap`) on the functions of
the coset on `𝖼'`, and the Gaussian integral of the block `Γ_O` of `Γ = C^* Δ C` (`starGamma`) on
the functions of the coset on `𝖻'^*` (`Representation.blochGaussianIntegral`), the translations
acting through `φ`.  The blocks are compressions, so that the definition is total; at a
configuration invariant under `T_p = ker ψ₀` the sum over the blocks is `log Z`
(`log_unitGaussianNormalisation_eq_add_sum`).

The definition is meaningful only at data invariant under `T_p`: there the operators commute with
`T_p`, the compressions are restrictions, and each term is the restriction of `log Z` to the
coset.  Off invariant data the compression is an artefact of the definition, so the polarisations
on the cosets are to be taken along families of invariant data (the configuration `U(τ)` of
Step 1), not as full Hessians in the field.  That at invariant data each term is the logarithm of
the constrained Gaussian integral `∫ δ(L Q̃ B) e^{-⟨B, Δ B⟩/2} dB` over the fields of the coset
(the block form of `unitGaussianNormalisation_eq`) is not proved here; it needs the translations
on the functions on all of `𝖻'` and the constraint as a map between the blocks. -/
def blochLogNormalisation [Fintype H] (O : Finset (AddChar H ℂ ⧸ AddSubgroup.zmultiples ψ₀)) : ℝ :=
  -Real.log |LinearMap.det (blochBlockMap (d.sets.coarseRep hS φ (LieSpace hG))
      (d.sets.coarseRep hS φ (LieSpace hG)) ψ₀ (d.centralMap hG) O)| +
    Real.log ((d.sets.starRep hS φ (LieSpace hG)).blochGaussianIntegral ψ₀ (d.starGamma hG) O)

variable {hG d hS φ ψ₀}
variable (hr : G.IsLogRadius d.r) (hVG : LatticeKappa.IsGField G d.config)
  (hl : d.config.AvgLoopsLtIn d.r L) (hL : Odd L) (hm : 3 ≤ m)
  (hinv : ∀ y ∈ ψ₀.ker, d.IsInvariant hG (LatticeSymm.translation (φ y)))
include hr hVG hl hL hm hinv

/-- **The map of the central bonds commutes with the translations `T_p`** when the data are
invariant under them (Supplement `S-sec:symbols`, "Cosets"; `centralMap_coarseRep`). -/
theorem isKerIntertwining_centralMap :
    (d.sets.coarseRep hS φ (LieSpace hG)).IsKerIntertwining (d.sets.coarseRep hS φ (LieSpace hG))
      ψ₀ (d.centralMap hG) :=
  isKerIntertwining_iff_commute.2 fun y hy ↦ LinearMap.ext fun f ↦
    centralMap_coarseRep hS hr hVG hl (hinv y hy) hL hm φ rfl f

/-- **The form `Γ` commutes with the translations `T_p`** when the data are invariant under them,
in a real setting (Supplement `S-sec:symbols`, "Cosets"; `inner_starGamma_starRep`). -/
theorem isKerIntertwining_starGamma (hV : IsRealUnitAverage G d.r L d.config d.sets.coarse) :
    (d.sets.starRep hS φ (LieSpace hG)).IsKerIntertwining (d.sets.starRep hS φ (LieSpace hG)) ψ₀
      (d.starGamma hG) :=
  isKerIntertwining_iff_commute.2 fun y hy ↦
    (d.sets.isUnitary_starRep hS φ).commute_of_inner_map_map
      (inner_starGamma_starRep hS hr hVG hl (hinv y hy) hL hm hV φ rfl)

/-- **`log Z` is the sum of its restrictions to the Bloch cosets** (Supplement
`S-prop:one-loop-window`, Step 1: "each `log Z^{(j)}` is the sum of its restrictions to the fields
of the cosets of `p₀`"): at data invariant under the translations `T_p = ker ψ₀`, in a real
setting with `Γ` positive definite, `log Z` is the term of the coset `ℤp` plus the sum over the
cosets `𝒪 ≠ ℤp` of `blochLogNormalisation`.  Both factors of the closed form
`Z = |det (L q)|⁻¹ ∫ e^{-⟨B̃, Γ B̃⟩/2} dB̃` (`unitGaussianNormalisation_eq`) are products over the
blocks, the determinant because the map of the central bonds commutes with `T_p`, the Gaussian
integral because `Γ` does (`IsKerIntertwining.integral_exp_neg_inner_div_two_eq_prod`, with the
volume of the functions on `𝖻'^*` that of their `ℓ²` space, `PiLp.volume_preserving_toLp_pi`). -/
theorem log_unitGaussianNormalisation_eq_add_sum [Fintype H]
    (hV : IsRealUnitAverage G d.r L d.config d.sets.coarse)
    (hΓ : (unitRealForm hG d d.sets.starBonds).PosDef) :
    Real.log (unitGaussianNormalisation hG d) =
      d.blochLogNormalisation hG hS φ ψ₀ (ψ₀.blochPair 0) +
        ∑ O ∈ ψ₀.nonzeroBlochPairs, d.blochLogNormalisation hG hS φ ψ₀ O := by
  have hD := isKerIntertwining_centralMap (hS := hS) hr hVG hl hL hm hinv
  have hΓ' := isKerIntertwining_starGamma (hS := hS) hr hVG hl hL hm hinv hV
  -- `Γ` is positive and invertible on `ℓ²`
  have hpos : ∀ f, f ≠ 0 → 0 < inner ℝ f (d.starGamma hG f) := fun f hf ↦ by
    obtain ⟨x, rfl⟩ : ∃ x, WithLp.toLp 2 x = f := ⟨f.ofLp, WithLp.toLp_ofLp 2 f⟩
    rw [inner_toLp_starGamma_toLp]
    exact hΓ x fun hx ↦ hf (by rw [hx, WithLp.toLp_zero])
  have hA := isSymmetric_starGamma.isPositive_of_forall_inner_self_pos hpos
  have hA' := LinearMap.isUnit_of_forall_inner_self_pos hpos
  -- the Gaussian integral over the functions on `𝖻'^*` is that over their `ℓ²` space
  have hint : ∫ x, Real.exp (-unitRealForm hG d d.sets.starBonds x / 2) =
      ∫ f, Real.exp (-inner ℝ f (d.starGamma hG f) / 2) := by
    rw [← PiLp.volume_preserving_toLp_pi.integral_comp
      (MeasurableEquiv.toLp 2 (d.sets.starBonds → LieSpace hG)).measurableEmbedding]
    simp_rw [inner_toLp_starGamma_toLp]
  have hdet : LinearMap.det (d.centralMap hG) ≠ 0 := by
    have h := hV.centralFactor_pos hG
    rw [centralFactor_eq_inv_abs_det_centralMap] at h
    exact abs_pos.1 (inv_pos.1 h)
  rw [hD.det_eq_mul_prod_nonzeroBlochPairs, mul_ne_zero_iff, prod_ne_zero_iff] at hdet
  rw [unitGaussianNormalisation_eq hL hm hV, Real.log_mul (hV.centralFactor_pos hG).ne'
      (integral_exp_pos (ProbabilityTheory.integrable_exp_neg_half_of_posDef hΓ volume)).ne',
    centralFactor_eq_inv_abs_det_centralMap, Real.log_inv, hint,
    hΓ'.log_integral_exp_neg_inner_div_two_eq_add_sum hA hA', hD.det_eq_mul_prod_nonzeroBlochPairs,
    abs_mul, abs_prod, Real.log_mul (abs_ne_zero.2 hdet.1)
      (prod_ne_zero_iff.2 fun O hO ↦ abs_ne_zero.2 (hdet.2 O hO)),
    Real.log_prod fun O hO ↦ abs_ne_zero.2 (hdet.2 O hO)]
  simp only [blochLogNormalisation, sum_add_distrib, sum_neg_distrib]
  ring

end UnitFormData

/-! ### The torus -/

section Torus

variable [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) {S : Scales} {e : ℕ} {he : e ≤ S.mT}
  {R : ℕ} [NeZero R] {r : ℝ} {n : ℕ} {hn : n + 1 ≤ S.k}

omit [NeZero N] in
/-- The sets of the torus data, all the bonds, are invariant under the translations. -/
theorem isTranslationInvariant_sets_torusUnitData (U : Config N S.size) :
    (torusUnitData hG S e he R r n hn U).sets.IsTranslationInvariant :=
  CoordinateSets.isTranslationInvariant_of_eq_univ (fine_torusUnitData hG U)
    (coarse_torusUnitData hG U)

variable [CompactSpace G.carrier] (hr : G.IsLogRadius r)
include hr

/-- **The data of the torus are invariant under the symmetries of `T^{(n+1)}` which fix the
configuration** (`config_torusUnitData_act`, `unitForm_torusUnitData_act`): at a gauge field `U`
with values in `G` at which the loops of `V^{(n)}(U)` lie strictly inside the ball and the
transports read by the form are means, if the lift `ĥ` of `h` fixes `U`, then the data of the step
are invariant under `h`. -/
theorem isInvariant_torusUnitData {U : Config N S.size} (hU : LatticeKappa.IsGField G U)
    (hl : (torusUnitData hG S e he R r n hn U).config.AvgLoopsLtIn r S.L)
    (hd : (torusUnitData hG S e he R r n hn U).HasMeanTransports)
    {h : LatticeSymm (S.cellNum (n + 1))}
    (hinv : AverageHolo.act ((S.cells (n + 1) hn).liftSymm h).bond U = U) :
    (torusUnitData hG S e he R r n hn U).IsInvariant hG h where
  act_config := by
    have e := config_torusUnitData_act (e := e) (he := he) (R := R) (hn := hn) hG hr hU h
    rw [hinv] at e
    exact e.symm
  unitForm_formPullback X X' := by
    have e := unitForm_torusUnitData_act hG hr hU hl hd h (by rwa [hinv]) X X'
    rwa [hinv] at e

end Torus

/-! ### The levels of the chain -/

namespace ZeroCouplingSetting

variable [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}
  (P : ZeroCouplingSetting G L)

/-- **The logarithm of the normalisation `Z^{(j)}` of the level `j + 1` restricted to the Bloch
block `O`**, at a configuration `U` of the torus `𝕋_m` of the chain for the step `n + 1`
(`UnitFormData.blochLogNormalisation` at the data `levelUnitData`), the translations of the
lattice `T^{(j+1)}` being indexed by `H` through `φ`.  At a configuration invariant under
`T_p = ker ψ₀` the sum over the blocks is `log Z^{(j)}(U)` (`log_levelNormalisation_eq_add_sum`). -/
abbrev levelBlochLogNormalisation (n m j : ℕ) (hj : j ≤ n) {H : Type*} [AddCommGroup H] [Fintype H]
    (φ : H →+ Site ((P.chainScales n m).cellNum (j + 1))) (ψ₀ : AddChar H ℂ)
    (U : Config N (P.chainScales n m).size)
    (O : Finset (AddChar H ℂ ⧸ AddSubgroup.zmultiples ψ₀)) : ℝ :=
  (P.levelUnitData n m j hj U).blochLogNormalisation G.lieInput_of_compactSpace
    (isTranslationInvariant_sets_torusUnitData _ U) φ ψ₀ O

/-- **`log Z^{(j)}(U)` is the sum of its restrictions to the Bloch cosets** (Supplement
`S-prop:one-loop-window`, Step 1): at every level `j + 1 ≤ n + 1` of the torus `𝕋_m` of the chain,
at a gauge field `U` with values in `G` invariant under the translations `T_p = ker ψ₀` (through
`φ`) of `T^{(j+1)}`, in the regime of the symmetries of `Z^{(j)}` (the loops of `V^{(j)}(U)`
strictly inside the ball, the transports means), in a real setting with `Γ` positive definite,
`log Z^{(j)}(U)` is the term of the coset `ℤp` plus the sum over the cosets `𝒪 ≠ ℤp` of
`levelBlochLogNormalisation` (`UnitFormData.log_unitGaussianNormalisation_eq_add_sum`).  Near the
minimiser the hypotheses `hl`, `hV`, `hΓ` hold by
`eventually_avgLoopsLtIn_levelUnitData_levelMinimiser` and
`eventually_isRealUnitAverage_posDef_levelMinimiser`, and `hd` transfers along gauge
transformations by `hasMeanTransports_torusUnitData_gauge_iff`. -/
theorem log_levelNormalisation_eq_add_sum {n m j : ℕ} (hj : j ≤ n) {H : Type*} [AddCommGroup H]
    [Fintype H] (φ : H →+ Site ((P.chainScales n m).cellNum (j + 1))) (ψ₀ : AddChar H ℂ)
    {U : Config N (P.chainScales n m).size} (hU : LatticeKappa.IsGField G U)
    (hinv : ∀ y ∈ ψ₀.ker, AverageHolo.act (((P.chainScales n m).cells (j + 1)
      (Nat.succ_le_succ hj)).liftSymm (LatticeSymm.translation (φ y))).bond U = U)
    (hl : (P.levelUnitData n m j hj U).config.AvgLoopsLtIn P.r (P.chainScales n m).L)
    (hd : (P.levelUnitData n m j hj U).HasMeanTransports)
    (hV : IsRealUnitAverage G P.r (P.chainScales n m).L (P.levelUnitData n m j hj U).config
      (P.levelSets n m j hj).coarse)
    (hΓ : (unitRealForm G.lieInput_of_compactSpace (P.levelUnitData n m j hj U)
      (P.levelSets n m j hj).starBonds).PosDef) :
    Real.log (P.levelNormalisation n m j hj U) =
      P.levelBlochLogNormalisation n m j hj φ ψ₀ U (ψ₀.blochPair 0) +
        ∑ O ∈ ψ₀.nonzeroBlochPairs, P.levelBlochLogNormalisation n m j hj φ ψ₀ U O :=
  UnitFormData.log_unitGaussianNormalisation_eq_add_sum P.isLogRadius
    (isGField_config_torusUnitData _ P.isLogRadius hU) hl (P.chainScales n m).odd_L
    ((P.chainScales n m).three_le_cellNum_succ (Nat.succ_le_succ hj))
    (fun y hy ↦ isInvariant_torusUnitData _ P.isLogRadius hU hl hd (hinv y hy)) hV hΓ

/-- **The sum over the levels of `log Z^{(j)}(U)` on the cosets telescopes** (Supplement
`S-prop:one-loop-window`, Step 1, the identity behind `S-eq:window-identity`, before the
coefficients of the second order are taken): at a configuration `U` which satisfies at every level
`j + 1 ≤ n + 1` the hypotheses of `log_levelNormalisation_eq_add_sum`, the translations of the
level being indexed by `H` through `φ j`,
`Σ_{j ≤ n} log Z^{(j)}(U) = Σ_{j ≤ n} log Z^{(j)}_{ℤp}(U) + F_{n+1} - F_0 + 𝒥_{n+1}`, with the
functionals `F_j` of any data of the levels on the cosets `𝒪 ≠ ℤp` (`sumBlochLevelFunctional`) and
the terms of the current `𝒥^{(j)}_𝒪 = log Z^{(j)}_𝒪 - (F_{j+1,𝒪} - F_{j,𝒪})` defined with the
restrictions `log Z^{(j)}_𝒪 = levelBlochLogNormalisation` (`blochCurrentTerm`,
`sum_sum_log_eq_sumBlochLevelFunctional_add`).  The levels of the construction (`h`, `Q_j(U)`,
`D̄_j`) are to be supplied as the data. -/
theorem sum_log_levelNormalisation_eq_add {n m : ℕ} {H : Type*} [AddCommGroup H] [Fintype H]
    (φ : ∀ j : ℕ, H →+ Site ((P.chainScales n m).cellNum (j + 1))) (ψ₀ : AddChar H ℂ)
    {U : Config N (P.chainScales n m).size} (hU : LatticeKappa.IsGField G U)
    (hinv : ∀ j : Fin (n + 1), ∀ y ∈ ψ₀.ker, AverageHolo.act (((P.chainScales n m).cells (j + 1)
      (Nat.succ_le_succ j.is_le)).liftSymm (LatticeSymm.translation (φ j y))).bond U = U)
    (hl : ∀ j : Fin (n + 1),
      (P.levelUnitData n m j j.is_le U).config.AvgLoopsLtIn P.r (P.chainScales n m).L)
    (hd : ∀ j : Fin (n + 1), (P.levelUnitData n m j j.is_le U).HasMeanTransports)
    (hV : ∀ j : Fin (n + 1), IsRealUnitAverage G P.r (P.chainScales n m).L
      (P.levelUnitData n m j j.is_le U).config (P.levelSets n m j j.is_le).coarse)
    (hΓ : ∀ j : Fin (n + 1), (unitRealForm G.lieInput_of_compactSpace
      (P.levelUnitData n m j j.is_le U) (P.levelSets n m j j.is_le).starBonds).PosDef)
    {Zs Ys : ℕ → Type*} [∀ j, NormedAddCommGroup (Zs j)] [∀ j, InnerProductSpace ℝ (Zs j)]
    [∀ j, FiniteDimensional ℝ (Zs j)] [∀ j, NormedAddCommGroup (Ys j)]
    [∀ j, InnerProductSpace ℝ (Ys j)] [∀ j, FiniteDimensional ℝ (Ys j)]
    (ρZ : ∀ j, Representation ℝ (Multiplicative H) (Zs j))
    (ρY : ∀ j, Representation ℝ (Multiplicative H) (Ys j)) (h : Zs 0 →ₗ[ℝ] Zs 0)
    (Dbar : ∀ j, Ys j →ₗ[ℝ] Zs j) (Qs : ∀ j, Zs j →ₗ[ℝ] Zs (j + 1)) :
    ∑ j : Fin (n + 1), Real.log (P.levelNormalisation n m j j.is_le U) =
      ∑ j : Fin (n + 1), P.levelBlochLogNormalisation n m j j.is_le (φ j) ψ₀ U (ψ₀.blochPair 0) +
        (sumBlochLevelFunctional ρZ ρY ψ₀ h Dbar Qs (n + 1) -
          sumBlochLevelFunctional ρZ ρY ψ₀ h Dbar Qs 0 +
          ∑ j ∈ range (n + 1), ∑ O ∈ ψ₀.nonzeroBlochPairs, blochCurrentTerm ρZ ρY ψ₀ h Dbar Qs
            (fun j O ↦ if hj : j ≤ n then P.levelBlochLogNormalisation n m j hj (φ j) ψ₀ U O
              else 0) j O) := by
  have e : ∀ j : Fin (n + 1), Real.log (P.levelNormalisation n m j j.is_le U) =
      P.levelBlochLogNormalisation n m j j.is_le (φ j) ψ₀ U (ψ₀.blochPair 0) +
        ∑ O ∈ ψ₀.nonzeroBlochPairs, P.levelBlochLogNormalisation n m j j.is_le (φ j) ψ₀ U O :=
    fun j ↦ P.log_levelNormalisation_eq_add_sum j.is_le (φ j) ψ₀ hU (hinv j) (hl j) (hd j) (hV j)
      (hΓ j)
  rw [sum_congr rfl fun j _ ↦ e j, sum_add_distrib, ← sum_sum_log_eq_sumBlochLevelFunctional_add,
    ← Fin.sum_univ_eq_sum_range (fun j ↦ ∑ O ∈ ψ₀.nonzeroBlochPairs,
      if hj : j ≤ n then P.levelBlochLogNormalisation n m j hj (φ j) ψ₀ U O else 0)]
  exact congrArg _ (sum_congr rfl fun j _ ↦ by simp only [j.is_le, ↓reduceDIte])

end ZeroCouplingSetting

end WilsonLoop

end CoreLean
