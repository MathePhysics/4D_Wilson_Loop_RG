module

public import CoreLean.WilsonLoop.Core.BlochNormalisation
public import CoreLean.WilsonLoop.Core.CosetLevelFunctional
public import CoreLean.WilsonLoop.Core.LevelCosetOperators
public import CoreLean.WilsonLoop.Core.LevelStepTranslation
public import CoreLean.WilsonLoop.ForMathlib.RepresentationTheory.BlochGaussian
public import CoreLean.WilsonLoop.ForMathlib.RepresentationTheory.BlochRestrictBlock

/-!
# The terms of the levels on a coarse pair, as sums over the fine pairs above it

Supplement `S-prop:one-loop-window`, Step 2: "The fields of a level decompose under the
translations of `T^{(k)}` … each coset of `T^{(k)}` is a union of fibres of that level".  Let
`φ : H' →+ H` read the translations of a coarse lattice through those of a finer one, and `ψ₀` a
character of `H` (the plane wave of a fine momentum `θ`), whose restriction `ψ₀ ∘ φ` is the plane
wave of the coarse momentum.  At a configuration fixed by the fine translations `ker ψ₀`, the
operators of the levels commute with them, so that their blocks on a coarse pair `{𝒪, -𝒪}` of
cosets of `ℤ(ψ₀ ∘ φ)` are the direct sums of their blocks on the fine pairs above it
(`AddChar.blochPairsAbove`).  The restrictions of the normalisations `log Z^{(j)}` and of the
functionals `F_j` of the levels to a coarse pair `𝒪 ≠ ℤ(ψ₀ ∘ φ)` are then the sums of their
restrictions to the fine pairs above it.

* `log Z_𝒪 = -log |det (L q)_𝒪| + (dim X_𝒪 / 2) log 2π - ½ log det Γ_𝒪`: the logarithms of the
  determinants of the coarse blocks are the sums of those of the fine blocks
  (`Representation.IsKerIntertwining.log_det_blochBlockMap_comp`,
  `Representation.IsKerIntertwining.log_abs_det_blochBlockMap_comp`), and the dimensions add up
  (`Representation.finrank_blochBlock_comp`).
* `F_{j,𝒪} = -½ log det S_𝒪 - ½ log det (D̄_jᵀ S⁻¹ D̄_j)_𝒪` with `S = Q_j (h + D Dᵀ)⁻¹ Q_jᵀ`
  (`levelBlochFeynmanFunctional`): the coarse blocks of `S` and of `D̄_jᵀ S⁻¹ D̄_j` are those of the
  operators of the fine cosets `S̃_j`, `Γ̃_j` (`cosetLevelCovariance`, `cosetLevelGhostOperator`),
  which commute with the fine translations; their coarse blocks are determined by their fine blocks
  above the coarse pair (`Representation.IsKerIntertwining.blochBlockMap_comp_congr`), which are
  those of `S` and `D̄_jᵀ S⁻¹ D̄_j` on the fine pairs `𝒪' ≠ ℤψ₀`.

## Main statements

* `UnitFormData.blochLogNormalisation_comp_eq_sum`,
  `ZeroCouplingSetting.levelBlochLogNormalisation_comp_eq_sum`: **the normalisation of a step on
  a coarse pair is the sum of its restrictions to the fine pairs above it.**
* `blochBlockMap_comp_cosetFeynmanOperator`: the coarse blocks `𝒪 ≠ ℤ(ψ₀ ∘ φ)` of the Feynman
  operator of the fine cosets are the Feynman forms of the coarse blocks.
* `ZeroCouplingSetting.blochBlockMap_comp_cosetLevelCovariance`,
  `ZeroCouplingSetting.blochBlockMap_comp_cosetLevelGhostOperator`: on these coarse blocks the
  covariance and the ghost operator of the fine cosets of a level are `S = Q_j (h + D Dᵀ)⁻¹ Q_jᵀ`
  and `D̄_jᵀ S⁻¹ D̄_j` of the coarse blocks (the coarse analogues of
  `blochBlockMap_cosetLevelCovariance`, `blochBlockMap_cosetLevelGhostOperator`, through
  `Representation.IsKerIntertwining.blochBlockMap_averageCovariance` and
  `Representation.IsKerIntertwining.blochBlockMap_ringInverse_adjoint_conj`).
* `ZeroCouplingSetting.levelBlochFeynmanFunctional_comp_eq_sum`: **the functional of a level on a
  coarse pair `𝒪 ≠ ℤ(ψ₀ ∘ φ)` is the sum of its restrictions to the fine pairs above it**, the
  analogue at every level of `blochLevelFunctional_zero_comp_eq_sum`.

## References

* Supplement (`BALABAN_SUPPLEMENT.tex`) `S-sec:symbols` ("Cosets"), `S-eq:two-brackets`,
  `S-prop:one-loop-window` (Step 2).
-/

@[expose] public section

open Finset LinearMap Representation
open scoped Ring

noncomputable section

namespace CoreLean.WilsonLoop

open _root_.CoreLean.GaugeGroup

/-! ### The normalisation of a step -/

namespace UnitFormData

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) {L m : ℕ} [NeZero m]
  [NeZero (L * m)] {d : UnitFormData N L m} {hS : d.sets.IsTranslationInvariant}
  {H : Type*} [AddCommGroup H] [Fintype H] {φ : H →+ Site m} {ψ₀ : AddChar H ℂ}
  {H' : Type*} [AddCommGroup H'] [Fintype H']

/-- **The normalisation of a step on a coarse pair is the sum of its restrictions to the fine pairs
above it** (Supplement `S-prop:one-loop-window`, Step 2: "each coset of `T^{(k)}` is a union of
fibres of that level"): at data invariant under the fine translations `T_p = ker ψ₀`, in a real
setting with `Γ` positive definite, for `φ' : H' →+ H` and a pair `O` of cosets of `ℤ(ψ₀ ∘ φ')`,
`log Z_O = Σ_{O'} log Z_{O'}` over the pairs `O'` of cosets of `ℤψ₀` above `O`.  Both operators
commute with `T_p` (`isKerIntertwining_centralMap`, `isKerIntertwining_starGamma`), so that the
logarithms of the determinants of their coarse blocks are the sums of those of the fine blocks
(`Representation.IsKerIntertwining.log_abs_det_blochBlockMap_comp`,
`Representation.IsKerIntertwining.log_det_blochBlockMap_comp`), and the dimensions of the blocks
add up (`Representation.finrank_blochBlock_comp`). -/
theorem blochLogNormalisation_comp_eq_sum (hr : G.IsLogRadius d.r)
    (hVG : LatticeKappa.IsGField G d.config) (hL : Odd L)
    (hinv : ∀ y ∈ ψ₀.ker, d.IsInvariant hG (LatticeSymm.translation (φ y)))
    (hV : IsRealUnitAverage G d.r L d.config d.sets.coarse)
    (hΓ : (unitRealForm hG d d.sets.starBonds).PosDef) (φ' : H' →+ H)
    (O : Finset (AddChar H' ℂ ⧸ AddSubgroup.zmultiples (ψ₀.compAddMonoidHom φ'))) :
    d.blochLogNormalisation hG hS (φ.comp φ') (ψ₀.compAddMonoidHom φ') O =
      ∑ O' ∈ AddChar.blochPairsAbove φ' ψ₀ {O}, d.blochLogNormalisation hG hS φ ψ₀ O' := by
  have hD := isKerIntertwining_centralMap (hS := hS) hr hVG hL hinv
  have hΓ' := isKerIntertwining_starGamma (hS := hS) hL hinv
  have hdet : IsUnit (d.centralMap hG) := hV.isUnit_centralMap hG
  have hC (O' : Finset (AddChar H ℂ ⧸ AddSubgroup.zmultiples ψ₀)) :
      LinearMap.det (blochBlockMap (d.sets.coarseRep hS φ (LieSpace hG))
        (d.sets.coarseRep hS φ (LieSpace hG)) ψ₀ (d.centralMap hG) O') ≠ 0 :=
    ((LinearMap.isUnit_iff_isUnit_det _).1 (hD.isUnit_blochBlockMap hdet O')).ne_zero
  have hpos := isPositive_starGamma hΓ
  have hu := isUnit_starGamma hΓ
  have hΓu : IsUnit (blochBlockMap (d.sets.starRep hS (φ.comp φ') (LieSpace hG))
      (d.sets.starRep hS (φ.comp φ') (LieSpace hG)) (ψ₀.compAddMonoidHom φ') (d.starGamma hG) O) :=
    hΓ'.compAddMonoidHom.isUnit_blochBlockMap hu O
  have eC : Real.log |LinearMap.det (blochBlockMap (d.sets.coarseRep hS (φ.comp φ') (LieSpace hG))
      (d.sets.coarseRep hS (φ.comp φ') (LieSpace hG)) (ψ₀.compAddMonoidHom φ') (d.centralMap hG)
        O)| =
      ∑ O' ∈ AddChar.blochPairsAbove φ' ψ₀ {O}, Real.log |LinearMap.det (blochBlockMap
        (d.sets.coarseRep hS φ (LieSpace hG)) (d.sets.coarseRep hS φ (LieSpace hG)) ψ₀
        (d.centralMap hG) O')| :=
    hD.log_abs_det_blochBlockMap_comp O fun O' _ ↦ hC O'
  have eΓ : Real.log (LinearMap.det (blochBlockMap (d.sets.starRep hS (φ.comp φ') (LieSpace hG))
      (d.sets.starRep hS (φ.comp φ') (LieSpace hG)) (ψ₀.compAddMonoidHom φ') (d.starGamma hG) O)) =
      ∑ O' ∈ AddChar.blochPairsAbove φ' ψ₀ {O}, Real.log (LinearMap.det (blochBlockMap
        (d.sets.starRep hS φ (LieSpace hG)) (d.sets.starRep hS φ (LieSpace hG)) ψ₀
        (d.starGamma hG) O')) :=
    hΓ'.log_det_blochBlockMap_comp O fun O' _ ↦ ((LinearMap.isUnit_iff_isUnit_det _).1
      (hΓ'.isUnit_blochBlockMap hu O')).ne_zero
  have eX : Module.finrank ℝ ((d.sets.starRep hS (φ.comp φ') (LieSpace hG)).blochBlock
      (ψ₀.compAddMonoidHom φ') O) = ∑ O' ∈ AddChar.blochPairsAbove φ' ψ₀ {O},
        Module.finrank ℝ ((d.sets.starRep hS φ (LieSpace hG)).blochBlock ψ₀ O') :=
    finrank_blochBlock_comp (d.sets.starRep hS φ (LieSpace hG)) φ' ψ₀ O
  unfold blochLogNormalisation
  rw [eC, log_blochGaussianIntegral_eq_of_isUnit (isPositive_blochBlockMap hpos O) hΓu, eΓ, eX]
  simp only [fun O' ↦ log_blochGaussianIntegral_eq_of_isUnit (isPositive_blochBlockMap hpos O')
    (hΓ'.isUnit_blochBlockMap hu O'), Nat.cast_sum, sum_div, sum_mul, mul_sum, sum_add_distrib,
    sum_sub_distrib, sum_neg_distrib]

end UnitFormData

/-! ### The Feynman operator of the cosets on a coarse pair -/

section Coset

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) {n : ℕ} [NeZero n]
  {H : Type*} [AddCommGroup H] [Fintype H] {φ : H →+ Site n} {ψ₀ : AddChar H ℂ} {V : Config N n}
  {H' : Type*} [AddCommGroup H'] [Fintype H'] (φ' : H' →+ H)

/-- **On a coarse pair `𝒪 ≠ ℤ(ψ₀ ∘ φ')` the Feynman operator of the fine cosets is the Feynman form
of the coarse blocks** `h_𝒪 + D_𝒪 D_𝒪ᵀ`, for `V` fixed by the fine translations `T_p = ker ψ₀` and
the ghost operator of the fine cosets invertible: both commute with `T_p`, and they have the same
blocks on the fine pairs above `𝒪`, which are pairs `𝒪' ≠ ℤψ₀`
(`blochBlockMap_cosetFeynmanOperator`, `Representation.IsKerIntertwining.blochBlockMap_comp_congr`).
-/
theorem blochBlockMap_comp_cosetFeynmanOperator
    (hV : ∀ y ∈ ψ₀.ker, StraightExtension.translate V (φ y) = V)
    (hu : IsUnit (cosetGhostOperator hG φ ψ₀ V))
    {O : Finset (AddChar H' ℂ ⧸ AddSubgroup.zmultiples (ψ₀.compAddMonoidHom φ'))}
    (hO : O ∈ (ψ₀.compAddMonoidHom φ').nonzeroBlochPairs) :
    blochBlockMap (bondTranslationRep (φ.comp φ') hG) (bondTranslationRep (φ.comp φ') hG)
        (ψ₀.compAddMonoidHom φ') (cosetFeynmanOperator hG φ ψ₀ V) O =
      feynmanForm (blochBlockMap (siteTranslationRep (φ.comp φ') hG)
          (bondTranslationRep (φ.comp φ') hG) (ψ₀.compAddMonoidHom φ')
          (covariantDerivative hG 1 V) O)
        (blochBlockMap (bondTranslationRep (φ.comp φ') hG) (bondTranslationRep (φ.comp φ') hG)
          (ψ₀.compAddMonoidHom φ') (gaugeInvariantHessian hG V) O) := by
  have hD := isKerIntertwining_covariantDerivative (hG := hG) (a := 1) hV
  have hF := IsIntertwiningMap.add (isKerIntertwining_gaugeInvariantHessian hG hV)
    (IsIntertwiningMap.comp hD
      (IsKerIntertwining.adjoint hD isUnitary_siteTranslationRep isUnitary_bondTranslationRep))
  rw [← blochBlockMap_gaugeInvariantHessian_add hG (φ := φ.comp φ')
    (fun y hy ↦ hV (φ' y) (AddChar.mem_ker.2 (AddChar.mem_ker.1 hy))) O]
  refine (isKerIntertwining_cosetFeynmanOperator hG hV).blochBlockMap_comp_congr hF fun O' hO' ↦ ?_
  rw [blochBlockMap_cosetFeynmanOperator hG hV hu
      (AddChar.ne_blochPair_zero_of_mem_blochPairsAbove hO hO'),
    blochBlockMap_gaugeInvariantHessian_add hG hV O']

end Coset

/-! ### The functionals of the levels on a coarse pair -/

namespace ZeroCouplingSetting

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}
  {P : ZeroCouplingSetting G L} {H : Type*} [AddCommGroup H] [Fintype H] {n m : ℕ}
  {θ : H →+ Site ((P.chainScales n m).cellNum (n + 1))} {ψ₀ : AddChar H ℂ}
  {U : Config N (P.chainScales n m).size} {H' : Type*} [AddCommGroup H'] [Fintype H']
  (φ : H' →+ H)

/-- **On a coarse pair `𝒪 ≠ ℤ(ψ₀ ∘ φ)` the covariance of the fine cosets of the level `j` is
`S = Q_j (h + D Dᵀ)⁻¹ Q_jᵀ` of the coarse blocks**, at a configuration fixed by the fine
translations `T_p = ker ψ₀` where the Feynman and ghost operators of the fine cosets are
invertible (`blochBlockMap_comp_cosetFeynmanOperator`; the analogue on the coarse pairs of
`blochBlockMap_cosetLevelCovariance`). -/
theorem blochBlockMap_comp_cosetLevelCovariance
    (hU : ∀ y ∈ ψ₀.ker, P.IsTopTranslationInvariant n m U (θ y)) {j : ℕ} (hj : j ≤ n + 1)
    (hu : IsUnit (P.chainCosetGhostOperator n m θ ψ₀ U))
    (hΔ : IsUnit (P.chainCosetFeynmanOperator n m θ ψ₀ U))
    {O : Finset (AddChar H' ℂ ⧸ AddSubgroup.zmultiples (ψ₀.compAddMonoidHom φ))}
    (hO : O ∈ (ψ₀.compAddMonoidHom φ).nonzeroBlochPairs) :
    blochBlockMap (P.levelBondRep n m (θ.comp φ) j) (P.levelBondRep n m (θ.comp φ) j)
      (ψ₀.compAddMonoidHom φ) (P.cosetLevelCovariance n m θ ψ₀ U j) O =
    feynmanAverageCovariance
      (blochBlockMap (P.levelSiteRep n m (θ.comp φ) 0) (P.levelBondRep n m (θ.comp φ) 0)
        (ψ₀.compAddMonoidHom φ) (P.chainLevelGaugeAction n m U 0) O)
      (blochBlockMap (P.levelBondRep n m (θ.comp φ) 0) (P.levelBondRep n m (θ.comp φ) 0)
        (ψ₀.compAddMonoidHom φ) (P.chainGaugeInvariantHessian n m U) O)
      (blochBlockMap (P.levelBondRep n m (θ.comp φ) 0) (P.levelBondRep n m (θ.comp φ) j)
        (ψ₀.compAddMonoidHom φ) (seqComp (P.chainLevelStep n m U) j) O) := by
  have hQ : (P.levelBondRep n m (θ.comp φ) 0).IsKerIntertwining
      (P.levelBondRep n m (θ.comp φ) j) (ψ₀.compAddMonoidHom φ)
      (seqComp (P.chainLevelStep n m U) j) :=
    (isKerIntertwining_seqComp_chainLevelStep hU hj).compAddMonoidHom
  have hΔk : (P.levelBondRep n m (θ.comp φ) 0).IsKerIntertwining
      (P.levelBondRep n m (θ.comp φ) 0) (ψ₀.compAddMonoidHom φ)
      (P.chainCosetFeynmanOperator n m θ ψ₀ U) :=
    (isKerIntertwining_chainCosetFeynmanOperator hU).compAddMonoidHom
  have hΔb : blochBlockMap (P.levelBondRep n m (θ.comp φ) 0) (P.levelBondRep n m (θ.comp φ) 0)
      (ψ₀.compAddMonoidHom φ) (P.chainCosetFeynmanOperator n m θ ψ₀ U) O =
      feynmanForm
        (blochBlockMap (P.levelSiteRep n m (θ.comp φ) 0) (P.levelBondRep n m (θ.comp φ) 0)
          (ψ₀.compAddMonoidHom φ) (P.chainLevelGaugeAction n m U 0) O)
        (blochBlockMap (P.levelBondRep n m (θ.comp φ) 0) (P.levelBondRep n m (θ.comp φ) 0)
          (ψ₀.compAddMonoidHom φ) (P.chainGaugeInvariantHessian n m U) O) :=
    blochBlockMap_comp_cosetFeynmanOperator G.lieInput_of_compactSpace φ
      (fun y hy ↦ P.translate_towerConfig_towerTranslationHom (hU y hy)) hu hO
  exact (hΔk.blochBlockMap_averageCovariance hΔ hQ isUnitary_bondTranslationRep
    isUnitary_bondTranslationRep O).trans (congrArg (LinearMap.averageCovariance · _) hΔb)

/-- **On a coarse pair `𝒪 ≠ ℤ(ψ₀ ∘ φ)` the ghost operator of the fine cosets of the level `j` is
`D̄_{j,𝒪}ᵀ S̃_{j,𝒪}⁻¹ D̄_{j,𝒪}`** of the coarse blocks, at a configuration fixed by the fine
translations where the covariance of the fine cosets is invertible: the real Bloch projection of
the fine coset `ℤψ₀` vanishes on the coarse block, as it does on the fine blocks above it
(`Representation.IsKerIntertwining.blochBlockMap_comp_eq_zero`). -/
theorem blochBlockMap_comp_cosetLevelGhostOperator
    (hU : ∀ y ∈ ψ₀.ker, P.IsTopTranslationInvariant n m U (θ y)) {j : ℕ} (hj : j ≤ n + 1)
    (hS : IsUnit (P.cosetLevelCovariance n m θ ψ₀ U j))
    {O : Finset (AddChar H' ℂ ⧸ AddSubgroup.zmultiples (ψ₀.compAddMonoidHom φ))}
    (hO : O ∈ (ψ₀.compAddMonoidHom φ).nonzeroBlochPairs) :
    blochBlockMap (P.levelSiteRep n m (θ.comp φ) j) (P.levelSiteRep n m (θ.comp φ) j)
      (ψ₀.compAddMonoidHom φ) (P.cosetLevelGhostOperator n m θ ψ₀ U j) O =
    (blochBlockMap (P.levelSiteRep n m (θ.comp φ) j) (P.levelBondRep n m (θ.comp φ) j)
      (ψ₀.compAddMonoidHom φ) (P.chainLevelGaugeAction n m U j) O).adjoint ∘ₗ
    (blochBlockMap (P.levelBondRep n m (θ.comp φ) j) (P.levelBondRep n m (θ.comp φ) j)
      (ψ₀.compAddMonoidHom φ) (P.cosetLevelCovariance n m θ ψ₀ U j) O)⁻¹ʳ ∘ₗ
    blochBlockMap (P.levelSiteRep n m (θ.comp φ) j) (P.levelBondRep n m (θ.comp φ) j)
      (ψ₀.compAddMonoidHom φ) (P.chainLevelGaugeAction n m U j) O := by
  have hP : blochBlockMap (P.levelSiteRep n m (θ.comp φ) j) (P.levelSiteRep n m (θ.comp φ) j)
      (ψ₀.compAddMonoidHom φ) ((P.levelSiteRep n m θ j).realBlochProj ψ₀ (ψ₀.blochPair 0)) O =
        0 := by
    have hPk : (P.levelSiteRep n m θ j).IsKerIntertwining (P.levelSiteRep n m θ j) ψ₀
        ((P.levelSiteRep n m θ j).realBlochProj ψ₀ (ψ₀.blochPair 0)) :=
      (isIntertwiningMap_realBlochProj _ ψ₀ _).comp_monoidHom _
    exact hPk.blochBlockMap_comp_eq_zero (φ := φ) fun O' hO' ↦
      blochBlockMap_realBlochProj_of_ne (AddChar.ne_blochPair_zero_of_mem_blochPairsAbove hO hO')
  have hD : (P.levelSiteRep n m (θ.comp φ) j).IsKerIntertwining
      (P.levelBondRep n m (θ.comp φ) j) (ψ₀.compAddMonoidHom φ) (P.chainLevelGaugeAction n m U j) :=
    (P.isKerIntertwining_chainLevelGaugeAction hU hj).compAddMonoidHom
  have hSk : (P.levelBondRep n m (θ.comp φ) j).IsKerIntertwining
      (P.levelBondRep n m (θ.comp φ) j) (ψ₀.compAddMonoidHom φ)
      (P.cosetLevelCovariance n m θ ψ₀ U j) :=
    (isKerIntertwining_cosetLevelCovariance hU hj).compAddMonoidHom
  rw [cosetLevelGhostOperator, blochBlockMap_add, hP, add_zero,
    hSk.blochBlockMap_ringInverse_adjoint_conj hS hD]

/-- **The functional of a level on a coarse pair `𝒪 ≠ ℤ(ψ₀ ∘ φ)` is the sum of its restrictions
to the fine pairs above it** (Supplement `S-prop:one-loop-window`, Step 2: "each coset of `T^{(k)}`
is a union of fibres of that level"; the analogue at every level of
`blochLevelFunctional_zero_comp_eq_sum`): at a configuration fixed by the fine translations
`T_p = ker ψ₀` where the Feynman and ghost operators of the fine cosets and the covariance and the
ghost operator of the fine cosets of the level are invertible, `F_{j,𝒪} = Σ_{𝒪'} F_{j,𝒪'}` in the
closed form `-½ log det S - ½ log det(D̄_jᵀ S⁻¹ D̄_j)` (`levelBlochFeynmanFunctional`), over the
fine pairs `𝒪'` above `𝒪`.  The coarse blocks of `S` and `D̄_jᵀ S⁻¹ D̄_j` are those of the
operators of the fine cosets (`blochBlockMap_comp_cosetLevelCovariance`,
`blochBlockMap_comp_cosetLevelGhostOperator`), the logarithms of whose determinants are the sums
of those of their fine blocks (`Representation.IsKerIntertwining.log_det_blochBlockMap_comp`), and
on the fine pairs `𝒪' ≠ ℤψ₀` the functional is `-½ log det` of these fine blocks
(`levelBlochFeynmanFunctional_eq_log_det`). -/
theorem levelBlochFeynmanFunctional_comp_eq_sum
    (hU : ∀ y ∈ ψ₀.ker, P.IsTopTranslationInvariant n m U (θ y)) {j : ℕ} (hj : j ≤ n + 1)
    (hu : IsUnit (P.chainCosetGhostOperator n m θ ψ₀ U))
    (hΔ : IsUnit (P.chainCosetFeynmanOperator n m θ ψ₀ U))
    (hS : IsUnit (P.cosetLevelCovariance n m θ ψ₀ U j))
    (hΓ : IsUnit (P.cosetLevelGhostOperator n m θ ψ₀ U j))
    {O : Finset (AddChar H' ℂ ⧸ AddSubgroup.zmultiples (ψ₀.compAddMonoidHom φ))}
    (hO : O ∈ (ψ₀.compAddMonoidHom φ).nonzeroBlochPairs) :
    P.levelBlochFeynmanFunctional n m (fun i ↦ (P.towerTranslationHom n m i).comp (θ.comp φ))
        (ψ₀.compAddMonoidHom φ) U j O =
      ∑ O' ∈ AddChar.blochPairsAbove φ ψ₀ {O},
        P.levelBlochFeynmanFunctional n m (fun i ↦ (P.towerTranslationHom n m i).comp θ) ψ₀ U j
          O' := by
  have hSk := isKerIntertwining_cosetLevelCovariance hU hj
  have hΓk := isKerIntertwining_cosetLevelGhostOperator hU hj
  have eS : Real.log (LinearMap.det (blochBlockMap (P.levelBondRep n m (θ.comp φ) j)
      (P.levelBondRep n m (θ.comp φ) j) (ψ₀.compAddMonoidHom φ)
      (P.cosetLevelCovariance n m θ ψ₀ U j) O)) = ∑ O' ∈ AddChar.blochPairsAbove φ ψ₀ {O},
        Real.log (LinearMap.det (blochBlockMap (P.levelBondRep n m θ j) (P.levelBondRep n m θ j)
          ψ₀ (P.cosetLevelCovariance n m θ ψ₀ U j) O')) :=
    hSk.log_det_blochBlockMap_comp O fun O' _ ↦ ((LinearMap.isUnit_iff_isUnit_det _).1
      (hSk.isUnit_blochBlockMap hS O')).ne_zero
  have eΓ : Real.log (LinearMap.det (blochBlockMap (P.levelSiteRep n m (θ.comp φ) j)
      (P.levelSiteRep n m (θ.comp φ) j) (ψ₀.compAddMonoidHom φ)
      (P.cosetLevelGhostOperator n m θ ψ₀ U j) O)) = ∑ O' ∈ AddChar.blochPairsAbove φ ψ₀ {O},
        Real.log (LinearMap.det (blochBlockMap (P.levelSiteRep n m θ j) (P.levelSiteRep n m θ j)
          ψ₀ (P.cosetLevelGhostOperator n m θ ψ₀ U j) O')) :=
    hΓk.log_det_blochBlockMap_comp O fun O' _ ↦ ((LinearMap.isUnit_iff_isUnit_det _).1
      (hΓk.isUnit_blochBlockMap hΓ O')).ne_zero
  rw [sum_congr rfl fun O' hO' ↦ levelBlochFeynmanFunctional_eq_log_det hU hj hu hΔ hS
      (AddChar.ne_blochPair_zero_of_mem_blochPairsAbove hO hO'),
    levelBlochFeynmanFunctional, feynmanLevelFunctional,
    ← blochBlockMap_comp_cosetLevelCovariance φ hU hj hu hΔ hO,
    ← blochBlockMap_comp_cosetLevelGhostOperator φ hU hj hS hO, eS, eΓ]
  simp only [sum_sub_distrib, sum_div, neg_div, sum_neg_distrib]

/-- **The normalisation of a step of the chain on a coarse pair is the sum of its restrictions to
the fine pairs above it** (Supplement `S-prop:one-loop-window`, Step 2): on the torus `𝕋_m` of the
chain of the step `n + 1`, at a configuration `U` with values in `G` whose data of the step `j`
(`levelUnitData`) are in the real regime and which is invariant under the lifts of the fine
translations `T_p = ker ψ` of `T^{(n+1)}`, for the translations `ι : H' →+ T^{(n+1)}` of a
coarser lattice, `log Z^{(j)}_O = Σ_{O'} log Z^{(j)}_{O'}` over the pairs `O'` of cosets of `ℤψ`
above the pair `O` of cosets of `ℤ(ψ ∘ ι)` (`UnitFormData.blochLogNormalisation_comp_eq_sum` at
the data of the level, invariant under `T_p` by
`IsTopTranslationInvariant.isInvariant_levelUnitData`). -/
theorem levelBlochLogNormalisation_comp_eq_sum (j : Fin (n + 1))
    {ψ : AddChar (Site ((P.chainScales n m).cellNum (n + 1))) ℂ}
    (hU : LatticeKappa.IsGField G U)
    (hR : (P.levelUnitData n m j j.is_le U).IsRealRegime G.lieInput_of_compactSpace)
    (hinv : ∀ y ∈ ψ.ker, P.IsTopTranslationInvariant n m U y)
    (ι : H' →+ Site ((P.chainScales n m).cellNum (n + 1)))
    (O : Finset (AddChar H' ℂ ⧸ AddSubgroup.zmultiples (ψ.compAddMonoidHom ι))) :
    P.levelBlochLogNormalisation n m j j.is_le ((P.levelTranslationHom n m j).comp ι)
        (ψ.compAddMonoidHom ι) U O =
      ∑ O' ∈ AddChar.blochPairsAbove ι ψ {O},
        P.levelBlochLogNormalisation n m j j.is_le (P.levelTranslationHom n m j) ψ U O' := by
  have hVG := isGField_config_torusUnitData G.lieInput_of_compactSpace P.isLogRadius hU
    (S := P.chainScales n m) (e := P.e) (he := Scales.le_mT_torusChain) (R := P.R) (n := j)
    (hn := Nat.succ_le_succ j.is_le)
  exact UnitFormData.blochLogNormalisation_comp_eq_sum G.lieInput_of_compactSpace P.isLogRadius hVG
    (P.chainScales n m).odd_L
    (fun y hy ↦ (hinv y hy).isInvariant_levelUnitData j.is_le hU) hR.isRealUnitAverage hR.posDef
    ι O

end ZeroCouplingSetting

end CoreLean.WilsonLoop
