module

public import CoreLean.WilsonLoop.Core.LevelCosetOperators
public import CoreLean.WilsonLoop.ForMathlib.RepresentationTheory.BlochBlockSchur

/-!
# The split of the functional of a level on a fixed transverse space

Supplement `S-prop:top-level` (a), `S-eq:top-split`: on a coset `𝒪 ≠ ℤp` of a momentum `p` of the
top lattice, at configurations `U` near `1` invariant under the translations `T_p`, the functional
of the level `j` (the second bracket of `S-eq:two-brackets`) is

`F_{j,𝒪} = ½ log det_{T₀}(P_T Δ_j P_T) - ½ log det_{T₀}(P_T Π_V P_T) - ½ log det(D̄_Vᵀ D̄_V)`,

with `Δ_j` the form of the level on the transverse fields, the Schur complement of
`S⁻¹|_{ran D̄_V}`, `Π_V` the projection onto `(ran D̄_V)^⊥`, and `P_T` the projection onto the
fixed transverse space `T₀ = (ran D̄₀)^⊥` of `U = 1`.  At the top level the transverse form at
the trivial background has a lower bound proportional to `|p̂'|²` on the transverse fields
(`S-prop:top-level` (c)). The resulting inverse-square bound on the propagator is part of
`ZeroCouplingSetting.eventually_hasTopFibreProductBoundAlong_levelSplitFormFamily` in
`Core/LevelSplitBounds.lean`.
The symbol itself is constructed in `Core/LevelSplitSymbol.lean` by
`ZeroCouplingSetting.eventually_exists_isTorusSymbolAlong_levelSplitIntegrand`.

As in `Core/LevelCosetOperators.lean`, this file defines operators on the fields of the level `j`
which are analytic near `U = 1`, invertible at `U = 1`, commute with `T_p` at the configurations
fixed by `T_p`, and have the blocks of the three operators of the split on the cosets `𝒪 ≠ ℤp`,
the defects of the coset `ℤp` being regularised by the real Bloch projection `P₀` onto it:

* the Laplacian of the cosets `Γ₀ = D̄_jᵀ D̄_j + P₀` on the `0`-forms (`cosetLevelLaplacian`), with
  the block `D̄_{j,𝒪}ᵀ D̄_{j,𝒪}`;
* the projection of the cosets `Q = D̄_j Γ₀⁻¹ D̄_jᵀ` onto the gauge directions
  (`cosetLevelRangeProj`), with the block the projection onto `ran D̄_{j,𝒪}`;
* the transverse form of the cosets `Δ̃_j = S̃⁻¹ - S̃⁻¹ D̄_j Γ̃_j⁻¹ D̄_jᵀ S̃⁻¹`, the Schur
  complement regularised by `P₀` (`cosetLevelTransverseForm`,
  `LinearMap.regularisedSchurComplement`), with the block the Schur complement `Δ_j` of
  `S⁻¹|_{ran D̄_{j,𝒪}}`;
* with `P_T = 1 - Q(1)`, the operators `P_T Δ̃_j P_T + Q(1)` (`cosetLevelSplitForm`) and
  `P_T (1 - Q) P_T + Q(1)` (`cosetLevelSplitProj`), whose blocks are those of `S-eq:top-split`
  completed by the identity off `T₀`.

## Main definitions

* `ZeroCouplingSetting.cosetLevelLaplacian`: `Γ₀(U) = D̄_jᵀ D̄_j + P₀`.
* `ZeroCouplingSetting.cosetLevelRangeProj`: `Q(U) = D̄_j Γ₀⁻¹ D̄_jᵀ`.
* `ZeroCouplingSetting.cosetLevelTransverseForm`: `Δ̃_j(U) = S̃⁻¹ - S̃⁻¹ D̄_j Γ̃_j⁻¹ D̄_jᵀ S̃⁻¹`.
* `ZeroCouplingSetting.cosetLevelSplitForm`: `P_T Δ̃_j(U) P_T + Q(1)`.
* `ZeroCouplingSetting.cosetLevelSplitProj`: `P_T (1 - Q(U)) P_T + Q(1)`.

## Main statements

* `ZeroCouplingSetting.isUnit_cosetLevelSplitForm_one`, `isUnit_cosetLevelSplitProj_one`,
  `isUnit_cosetLevelLaplacian_one`: the operators of the split are invertible at `U = 1`.
* `ZeroCouplingSetting.analyticAt_cosetLevelSplitForm_apply` etc.: they are analytic along analytic
  families of configurations through `1`.
* `ZeroCouplingSetting.blochBlockMap_cosetLevelSplitForm`, `blochBlockMap_cosetLevelSplitProj`,
  `blochBlockMap_cosetLevelLaplacian`: their blocks on the cosets `𝒪 ≠ ℤp`.
* `ZeroCouplingSetting.levelBlochFeynmanFunctional_eq_log_det_split`: `S-eq:top-split` on the
  cosets `𝒪 ≠ ℤp`, `F_{j,𝒪} = ½ log det A₁ - ½ log det A₂ - ½ log det Γ₀` with the blocks of the
  three operators (`LinearMap.neg_log_det_sub_log_det_eq_log_det_projCompress`).

## References

* Supplement `S-prop:top-level` (a), `S-eq:top-split`, `S-eq:two-brackets`, `S-sec:symbols`
  ("Cosets").
-/

@[expose] public section

open Filter LinearMap Representation
open scoped RealInnerProductSpace Ring Topology Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open _root_.CoreLean.GaugeGroup MultiscaleAverages

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

namespace ZeroCouplingSetting

variable (P : ZeroCouplingSetting G L) {H : Type*} [AddCommGroup H] [Fintype H]

/-! ### The operators -/

/-- **The Laplacian of the cosets of the level `j`**: `Γ₀(U) = D̄_jᵀ D̄_j + P₀` on the `𝔤`-valued
`0`-forms of the level `j`, `D̄_j` the coarse gauge action at `U` and `P₀` the real Bloch projection
onto the `0`-forms of the coset `ℤp`.  On the blocks `𝒪 ≠ ℤp` it is `D̄_{j,𝒪}ᵀ D̄_{j,𝒪}`
(`blochBlockMap_cosetLevelLaplacian`), and it is invertible at `U = 1`
(`isUnit_cosetLevelLaplacian_one`).  At the level `0` it is the ghost operator of the cosets
(`cosetGhostOperator`). -/
def cosetLevelLaplacian (n m : ℕ) (θ : H →+ Site ((P.chainScales n m).cellNum (n + 1)))
    (ψ₀ : AddChar H ℂ) (U : Config N (P.chainScales n m).size) (j : ℕ) :
    Module.End ℝ (LieSpace.L2 G.lieInput_of_compactSpace (Site (P.levelSize n m j))) :=
  (P.chainLevelGaugeAction n m U j).adjoint ∘ₗ P.chainLevelGaugeAction n m U j +
    (P.levelSiteRep n m θ j).realBlochProj ψ₀ (ψ₀.blochPair 0)

/-- **The projection of the cosets of the level `j` onto the gauge directions**:
`Q(U) = D̄_j Γ₀⁻¹ D̄_jᵀ`, `Γ₀` the Laplacian of the cosets (`cosetLevelLaplacian`).  On the blocks
`𝒪 ≠ ℤp` where `Γ₀` is invertible it is the orthogonal projection onto the range of `D̄_{j,𝒪}`
(`blochBlockMap_cosetLevelRangeProj`); `1 - Q(U)` is the regularised projection onto the
transverse fields (`LinearMap.regularisedSchurComplement_one`), and `P_T = 1 - Q(1)` is the
projection of `S-prop:top-level` (a) onto the fixed transverse space `T₀ = (ran D̄₀)^⊥` on these
blocks. -/
def cosetLevelRangeProj (n m : ℕ) (θ : H →+ Site ((P.chainScales n m).cellNum (n + 1)))
    (ψ₀ : AddChar H ℂ) (U : Config N (P.chainScales n m).size) (j : ℕ) :
    Module.End ℝ (LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelSize n m j))) :=
  P.chainLevelGaugeAction n m U j ∘ₗ (P.cosetLevelLaplacian n m θ ψ₀ U j)⁻¹ʳ ∘ₗ
    (P.chainLevelGaugeAction n m U j).adjoint

/-- **The transverse form of the cosets of the level `j`** (Supplement `S-prop:top-level` (a), the
form `Δ_k` of the level on the transverse fields):
`Δ̃_j(U) = S̃⁻¹ - S̃⁻¹ D̄_j Γ̃_j⁻¹ D̄_jᵀ S̃⁻¹`, the Schur complement of `S̃_j⁻¹` on the range of
`D̄_j` regularised by `P₀` (`LinearMap.regularisedSchurComplement`), `S̃_j` the covariance of the
cosets (`cosetLevelCovariance`), whose regularising operator `Γ̃_j = D̄_jᵀ S̃_j⁻¹ D̄_j + P₀` is the
ghost operator of the cosets (`cosetLevelGhostOperator`).  On the blocks `𝒪 ≠ ℤp` it is the Schur
complement of `S_𝒪⁻¹` on the range of `D̄_{j,𝒪}` (`blochBlockMap_cosetLevelTransverseForm`). -/
def cosetLevelTransverseForm (n m : ℕ) (θ : H →+ Site ((P.chainScales n m).cellNum (n + 1)))
    (ψ₀ : AddChar H ℂ) (U : Config N (P.chainScales n m).size) (j : ℕ) :
    Module.End ℝ (LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelSize n m j))) :=
  regularisedSchurComplement (P.cosetLevelCovariance n m θ ψ₀ U j)⁻¹ʳ
    (P.chainLevelGaugeAction n m U j)
    ((P.levelSiteRep n m θ j).realBlochProj ψ₀ (ψ₀.blochPair 0))

/-- **The transverse form of the split** (Supplement `S-eq:top-split`, the operator
`P_T Δ_k P_T` on the fixed transverse space `T₀`): `P_T Δ̃_j(U) P_T + Q(1)` with
`P_T = 1 - Q(1)`, `Q` the projection of the cosets onto the gauge directions
(`cosetLevelRangeProj`) and `Δ̃_j` the transverse form of the cosets
(`cosetLevelTransverseForm`).  On the blocks `𝒪 ≠ ℤp` it is `P_T Δ_j P_T` on `T₀` completed by
the identity on `T₀^⊥` (`blochBlockMap_cosetLevelSplitForm`), and it is invertible at `U = 1`
(`isUnit_cosetLevelSplitForm_one`). -/
def cosetLevelSplitForm (n m : ℕ) (θ : H →+ Site ((P.chainScales n m).cellNum (n + 1)))
    (ψ₀ : AddChar H ℂ) (U : Config N (P.chainScales n m).size) (j : ℕ) :
    Module.End ℝ (LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelSize n m j))) :=
  (1 - P.cosetLevelRangeProj n m θ ψ₀ 1 j) ∘ₗ P.cosetLevelTransverseForm n m θ ψ₀ U j ∘ₗ
      (1 - P.cosetLevelRangeProj n m θ ψ₀ 1 j) +
    P.cosetLevelRangeProj n m θ ψ₀ 1 j

/-- **The transverse projection of the split** (Supplement `S-eq:top-split`, the operator
`P_T Π_V P_T` on the fixed transverse space `T₀`): `P_T (1 - Q(U)) P_T + Q(1)` with
`P_T = 1 - Q(1)`, `Q` the projection of the cosets onto the gauge directions
(`cosetLevelRangeProj`).  On the blocks `𝒪 ≠ ℤp` it is `P_T Π_V P_T` on `T₀` completed by the
identity on `T₀^⊥` (`blochBlockMap_cosetLevelSplitProj`), and it is invertible at `U = 1`
(`isUnit_cosetLevelSplitProj_one`). -/
def cosetLevelSplitProj (n m : ℕ) (θ : H →+ Site ((P.chainScales n m).cellNum (n + 1)))
    (ψ₀ : AddChar H ℂ) (U : Config N (P.chainScales n m).size) (j : ℕ) :
    Module.End ℝ (LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelSize n m j))) :=
  (1 - P.cosetLevelRangeProj n m θ ψ₀ 1 j) ∘ₗ (1 - P.cosetLevelRangeProj n m θ ψ₀ U j) ∘ₗ
      (1 - P.cosetLevelRangeProj n m θ ψ₀ 1 j) +
    P.cosetLevelRangeProj n m θ ψ₀ 1 j

variable {P} {n m : ℕ} {θ : H →+ Site ((P.chainScales n m).cellNum (n + 1))} {ψ₀ : AddChar H ℂ}
  {U : Config N (P.chainScales n m).size}

/-! ### The translations -/

/-- **The Laplacian of the cosets at an invariant configuration commutes with `T_p`.** -/
theorem isKerIntertwining_cosetLevelLaplacian
    (hU : ∀ y ∈ ψ₀.ker, P.IsTopTranslationInvariant n m U (θ y)) {j : ℕ} (hj : j ≤ n + 1) :
    (P.levelSiteRep n m θ j).IsKerIntertwining (P.levelSiteRep n m θ j) ψ₀
      (P.cosetLevelLaplacian n m θ ψ₀ U j) :=
  have hD := P.isKerIntertwining_chainLevelGaugeAction hU hj
  IsIntertwiningMap.add (IsIntertwiningMap.comp (IsKerIntertwining.adjoint hD
      isUnitary_siteTranslationRep isUnitary_bondTranslationRep) hD)
    ((isIntertwiningMap_realBlochProj _ ψ₀ _).comp_monoidHom _)

/-- **The projection of the cosets at an invariant configuration commutes with `T_p`.** -/
theorem isKerIntertwining_cosetLevelRangeProj
    (hU : ∀ y ∈ ψ₀.ker, P.IsTopTranslationInvariant n m U (θ y)) {j : ℕ} (hj : j ≤ n + 1) :
    (P.levelBondRep n m θ j).IsKerIntertwining (P.levelBondRep n m θ j) ψ₀
      (P.cosetLevelRangeProj n m θ ψ₀ U j) :=
  have hD := P.isKerIntertwining_chainLevelGaugeAction hU hj
  IsIntertwiningMap.comp hD (IsIntertwiningMap.comp
    (IsIntertwiningMap.ringInverse (isKerIntertwining_cosetLevelLaplacian hU hj))
    (IsKerIntertwining.adjoint hD isUnitary_siteTranslationRep isUnitary_bondTranslationRep))

/-- **The transverse form of the cosets at an invariant configuration commutes with `T_p`.** -/
theorem isKerIntertwining_cosetLevelTransverseForm
    (hU : ∀ y ∈ ψ₀.ker, P.IsTopTranslationInvariant n m U (θ y)) {j : ℕ} (hj : j ≤ n + 1) :
    (P.levelBondRep n m θ j).IsKerIntertwining (P.levelBondRep n m θ j) ψ₀
      (P.cosetLevelTransverseForm n m θ ψ₀ U j) := by
  have hD := P.isKerIntertwining_chainLevelGaugeAction hU hj
  have hDa := IsKerIntertwining.adjoint hD isUnitary_siteTranslationRep isUnitary_bondTranslationRep
  have hM := IsIntertwiningMap.ringInverse (isKerIntertwining_cosetLevelCovariance hU hj)
  have hΓ := IsIntertwiningMap.ringInverse (isKerIntertwining_cosetLevelGhostOperator hU hj)
  exact IsIntertwiningMap.sub hM (IsIntertwiningMap.comp hM (IsIntertwiningMap.comp hD
    (IsIntertwiningMap.comp hΓ (IsIntertwiningMap.comp hDa hM))))

/-- `P_T = 1 - Q(1)` commutes with `T_p`. -/
theorem isKerIntertwining_one_sub_cosetLevelRangeProj_one {j : ℕ} (hj : j ≤ n + 1) :
    (P.levelBondRep n m θ j).IsKerIntertwining (P.levelBondRep n m θ j) ψ₀
      (1 - P.cosetLevelRangeProj n m θ ψ₀ 1 j) :=
  IsIntertwiningMap.sub (isIntertwiningMap_id _)
    (isKerIntertwining_cosetLevelRangeProj (fun _ _ ↦ P.isTopTranslationInvariant_one n m _) hj)

/-- **The transverse form of the split at an invariant configuration commutes with `T_p`.** -/
theorem isKerIntertwining_cosetLevelSplitForm
    (hU : ∀ y ∈ ψ₀.ker, P.IsTopTranslationInvariant n m U (θ y)) {j : ℕ} (hj : j ≤ n + 1) :
    (P.levelBondRep n m θ j).IsKerIntertwining (P.levelBondRep n m θ j) ψ₀
      (P.cosetLevelSplitForm n m θ ψ₀ U j) :=
  have hT := isKerIntertwining_one_sub_cosetLevelRangeProj_one (P := P) (θ := θ) (ψ₀ := ψ₀) hj
  IsIntertwiningMap.add (IsIntertwiningMap.comp hT (IsIntertwiningMap.comp
      (isKerIntertwining_cosetLevelTransverseForm hU hj) hT))
    (isKerIntertwining_cosetLevelRangeProj (fun _ _ ↦ P.isTopTranslationInvariant_one n m _) hj)

/-- **The transverse projection of the split at an invariant configuration commutes with
`T_p`.** -/
theorem isKerIntertwining_cosetLevelSplitProj
    (hU : ∀ y ∈ ψ₀.ker, P.IsTopTranslationInvariant n m U (θ y)) {j : ℕ} (hj : j ≤ n + 1) :
    (P.levelBondRep n m θ j).IsKerIntertwining (P.levelBondRep n m θ j) ψ₀
      (P.cosetLevelSplitProj n m θ ψ₀ U j) :=
  have hT := isKerIntertwining_one_sub_cosetLevelRangeProj_one (P := P) (θ := θ) (ψ₀ := ψ₀) hj
  IsIntertwiningMap.add (IsIntertwiningMap.comp hT (IsIntertwiningMap.comp
      (IsIntertwiningMap.sub (isIntertwiningMap_id _)
        (isKerIntertwining_cosetLevelRangeProj hU hj)) hT))
    (isKerIntertwining_cosetLevelRangeProj (fun _ _ ↦ P.isTopTranslationInvariant_one n m _) hj)

/-! ### Invertibility at `U = 1` -/

/-- **The Laplacian of the cosets is positive.** -/
theorem isPositive_cosetLevelLaplacian (j : ℕ) : (P.cosetLevelLaplacian n m θ ψ₀ U j).IsPositive :=
  (LinearMap.isPositive_adjoint_comp_self _).add
    (isUnitary_siteTranslationRep.isPositive_realBlochProj (ψ₀ := ψ₀) _)

/-- **`1 - Q` is the regularised projection onto the transverse fields**:
`1 - D̄_j (D̄_jᵀ D̄_j + P₀)⁻¹ D̄_jᵀ` (`LinearMap.regularisedSchurComplement_one`). -/
theorem one_sub_cosetLevelRangeProj (j : ℕ) :
    1 - P.cosetLevelRangeProj n m θ ψ₀ U j = regularisedSchurComplement 1
      (P.chainLevelGaugeAction n m U j)
      ((P.levelSiteRep n m θ j).realBlochProj ψ₀ (ψ₀.blochPair 0)) := by
  rw [regularisedSchurComplement_one]
  rfl

variable (θ ψ₀) in
/-- **The Laplacian of the cosets is invertible at `U = 1`**: a `0`-form in the kernel of `D̄_j(1)`
is invariant, so fixed by `P₀`
(`Representation.IsUnitary.isUnit_adjoint_comp_add_realBlochProj`). -/
theorem isUnit_cosetLevelLaplacian_one {j : ℕ} (hj : j ≤ n + 1) :
    IsUnit (P.cosetLevelLaplacian n m θ ψ₀ 1 j) :=
  isUnitary_siteTranslationRep.isUnit_adjoint_comp_add_realBlochProj ψ₀
    (ker_chainLevelGaugeAction_one_le_invariants hj)

variable (θ ψ₀) in
/-- **The transverse projection of the split is invertible at `U = 1`**: `1 - Q(1)` is positive
and has no isotropic vector in the kernel of `D̄_j(1)ᵀ`
(`LinearMap.IsPositive.regularisedSchurComplement`,
`LinearMap.eq_zero_of_inner_regularisedSchurComplement_apply_self_eq_zero`), so that
`(1 - Q(1))³ + Q(1)` is invertible (`LinearMap.IsPositive.isUnit_comp_comp_add_comp_comp_adjoint`).
-/
theorem isUnit_cosetLevelSplitProj_one {j : ℕ} (hj : j ≤ n + 1) :
    IsUnit (P.cosetLevelSplitProj n m θ ψ₀ 1 j) := by
  have hΓ := isUnit_cosetLevelLaplacian_one (P := P) θ ψ₀ hj
  have hP₀ := (P.isUnitary_levelSiteRep n m θ j).isPositive_realBlochProj (ψ₀ := ψ₀)
    (ψ₀.blochPair 0)
  have hX : (1 - P.cosetLevelRangeProj n m θ ψ₀ 1 j).IsPositive := by
    rw [one_sub_cosetLevelRangeProj]
    exact LinearMap.isPositive_one.regularisedSchurComplement hP₀
  exact hX.isUnit_comp_comp_add_comp_comp_adjoint (isPositive_cosetLevelLaplacian j).ringInverse
    hΓ.ringInverse fun g hg h0 ↦ eq_zero_of_inner_regularisedSchurComplement_one_apply_self_eq_zero
      hP₀ hΓ hg (by rwa [← one_sub_cosetLevelRangeProj])

variable (θ ψ₀) in
/-- **The transverse form of the split is invertible at `U = 1`**: `Q_j(1)` is onto
(`surjective_seqComp_chainLevelStep_one`), so `Δ̃_j(1)`, the regularised Schur complement of the
positive definite `S̃_j(1)⁻¹`, is positive and has no isotropic vector in the kernel of `D̄_j(1)ᵀ`
(`LinearMap.IsPositive.regularisedSchurComplement`,
`LinearMap.eq_zero_of_inner_regularisedSchurComplement_apply_self_eq_zero`), so that
`P_T Δ̃_j(1) P_T + Q(1)` is invertible
(`LinearMap.IsPositive.isUnit_comp_comp_add_comp_comp_adjoint`). -/
theorem isUnit_cosetLevelSplitForm_one {j : ℕ} (hj : j ≤ n + 1) :
    IsUnit (P.cosetLevelSplitForm n m θ ψ₀ 1 j) := by
  have hΓ := isUnit_cosetLevelLaplacian_one (P := P) θ ψ₀ hj
  have hP₀ := (P.isUnitary_levelSiteRep n m θ j).isPositive_realBlochProj (ψ₀ := ψ₀)
    (ψ₀.blochPair 0)
  have hM := (isPositive_cosetLevelCovariance_one P θ ψ₀ j).ringInverse
  have hMu := (isUnit_cosetLevelCovariance_one θ ψ₀ hj).ringInverse
  have hX : (P.cosetLevelTransverseForm n m θ ψ₀ 1 j).IsPositive :=
    hM.regularisedSchurComplement hP₀
  exact hX.isUnit_comp_comp_add_comp_comp_adjoint (isPositive_cosetLevelLaplacian j).ringInverse
    hΓ.ringInverse fun g hg h0 ↦ eq_zero_of_inner_regularisedSchurComplement_apply_self_eq_zero
      hM hMu hP₀ (isUnit_cosetLevelGhostOperator_one θ ψ₀ hj) hg h0

/-! ### Analyticity -/

section Analytic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {V : E → Config N (P.chainScales n m).size} {p₀ : E}

variable (θ ψ₀) in
/-- **The Laplacian of the cosets is analytic** along analytic families of configurations
through `1` (`analyticAt_levelGaugeAction_apply`). -/
theorem analyticAt_cosetLevelLaplacian_apply
    (hV : ∀ σ w, AnalyticAt ℝ (fun p ↦ ((V p σ w : GLN) : Mat)) p₀) (h1 : V p₀ = 1) {j : ℕ}
    (hj : j ≤ n + 1) (f : LieSpace.L2 G.lieInput_of_compactSpace (Site (P.levelSize n m j))) :
    AnalyticAt ℝ (fun p ↦ P.cosetLevelLaplacian n m θ ψ₀ (V p) j f) p₀ := by
  have hD := analyticAt_chainLevelGaugeAction_apply hV h1 hj
  simp only [cosetLevelLaplacian, LinearMap.add_apply]
  exact (AnalyticAt.linearMap_comp (AnalyticAt.linearMap_adjoint hD) hD f).add analyticAt_const

variable (θ ψ₀) in
/-- **The projection of the cosets is analytic** along analytic families of configurations
through `1`: `D̄_j` is, and so is the inverse of the Laplacian of the cosets, invertible at
`U = 1` (`isUnit_cosetLevelLaplacian_one`). -/
theorem analyticAt_cosetLevelRangeProj_apply
    (hV : ∀ σ w, AnalyticAt ℝ (fun p ↦ ((V p σ w : GLN) : Mat)) p₀) (h1 : V p₀ = 1) {j : ℕ}
    (hj : j ≤ n + 1)
    (f : LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelSize n m j))) :
    AnalyticAt ℝ (fun p ↦ P.cosetLevelRangeProj n m θ ψ₀ (V p) j f) p₀ := by
  have hD := analyticAt_chainLevelGaugeAction_apply hV h1 hj
  have hΓ := AnalyticAt.linearMap_ringInverse (analyticAt_cosetLevelLaplacian_apply θ ψ₀ hV h1 hj)
    (by rw [h1]; exact isUnit_cosetLevelLaplacian_one θ ψ₀ hj)
  exact AnalyticAt.linearMap_comp hD (AnalyticAt.linearMap_comp hΓ
    (AnalyticAt.linearMap_adjoint hD)) f

variable (θ ψ₀) in
/-- **The transverse form of the cosets is analytic** along analytic families of configurations
through `1`: `D̄_j` is, and so are the inverses of the covariance and of
the ghost operator of the cosets, invertible at `U = 1` (`isUnit_cosetLevelCovariance_one`,
`isUnit_cosetLevelGhostOperator_one`), `Q_j(1)` being onto
(`surjective_seqComp_chainLevelStep_one`). -/
theorem analyticAt_cosetLevelTransverseForm_apply
    (hV : ∀ σ w, AnalyticAt ℝ (fun p ↦ ((V p σ w : GLN) : Mat)) p₀) (h1 : V p₀ = 1) {j : ℕ}
    (hj : j ≤ n + 1)
    (f : LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelSize n m j))) :
    AnalyticAt ℝ (fun p ↦ P.cosetLevelTransverseForm n m θ ψ₀ (V p) j f) p₀ := by
  have hD := analyticAt_chainLevelGaugeAction_apply hV h1 hj
  have hM := AnalyticAt.linearMap_ringInverse
    (analyticAt_cosetLevelCovariance_apply θ ψ₀ hV h1 hj)
    (by rw [h1]; exact isUnit_cosetLevelCovariance_one θ ψ₀ hj)
  have hΓ := AnalyticAt.linearMap_ringInverse
    (analyticAt_cosetLevelGhostOperator_apply θ ψ₀ hV h1 hj)
    (by rw [h1]; exact isUnit_cosetLevelGhostOperator_one θ ψ₀ hj)
  simp only [cosetLevelTransverseForm, regularisedSchurComplement, LinearMap.sub_apply]
  exact (hM f).sub (AnalyticAt.linearMap_comp hM (AnalyticAt.linearMap_comp hD
    (AnalyticAt.linearMap_comp hΓ (AnalyticAt.linearMap_comp (AnalyticAt.linearMap_adjoint hD)
      hM))) f)

variable (θ ψ₀) in
/-- **The transverse form of the split is analytic** along analytic families of configurations
through `1` (`analyticAt_cosetLevelTransverseForm_apply`). -/
theorem analyticAt_cosetLevelSplitForm_apply
    (hV : ∀ σ w, AnalyticAt ℝ (fun p ↦ ((V p σ w : GLN) : Mat)) p₀) (h1 : V p₀ = 1) {j : ℕ}
    (hj : j ≤ n + 1)
    (f : LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelSize n m j))) :
    AnalyticAt ℝ (fun p ↦ P.cosetLevelSplitForm n m θ ψ₀ (V p) j f) p₀ := by
  simp only [cosetLevelSplitForm, LinearMap.add_apply]
  exact (AnalyticAt.linearMap_comp (fun _ ↦ analyticAt_const) (AnalyticAt.linearMap_comp
    (analyticAt_cosetLevelTransverseForm_apply θ ψ₀ hV h1 hj) fun _ ↦ analyticAt_const)
      f).add analyticAt_const

variable (θ ψ₀) in
/-- **The transverse projection of the split is analytic** along analytic families of
configurations through `1` (`analyticAt_cosetLevelRangeProj_apply`). -/
theorem analyticAt_cosetLevelSplitProj_apply
    (hV : ∀ σ w, AnalyticAt ℝ (fun p ↦ ((V p σ w : GLN) : Mat)) p₀) (h1 : V p₀ = 1) {j : ℕ}
    (hj : j ≤ n + 1)
    (f : LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelSize n m j))) :
    AnalyticAt ℝ (fun p ↦ P.cosetLevelSplitProj n m θ ψ₀ (V p) j f) p₀ := by
  simp only [cosetLevelSplitProj, LinearMap.add_apply]
  exact (AnalyticAt.linearMap_comp (fun _ ↦ analyticAt_const) (AnalyticAt.linearMap_comp
    (fun g ↦ analyticAt_const.sub (analyticAt_cosetLevelRangeProj_apply θ ψ₀ hV h1 hj g))
    fun _ ↦ analyticAt_const) f).add analyticAt_const

end Analytic

/-! ### The blocks -/

/-- **On a block `𝒪 ≠ ℤp` the Laplacian of the cosets is `D̄_{j,𝒪}ᵀ D̄_{j,𝒪}`**, at a
configuration fixed by `T_p`: the real Bloch projection vanishes on the block
(`blochBlockMap_realBlochProj_of_ne`). -/
theorem blochBlockMap_cosetLevelLaplacian
    (hU : ∀ y ∈ ψ₀.ker, P.IsTopTranslationInvariant n m U (θ y)) {j : ℕ} (hj : j ≤ n + 1)
    {O : Finset (AddChar H ℂ ⧸ AddSubgroup.zmultiples ψ₀)} (hO : O ≠ ψ₀.blochPair 0) :
    blochBlockMap (P.levelSiteRep n m θ j) (P.levelSiteRep n m θ j) ψ₀
      (P.cosetLevelLaplacian n m θ ψ₀ U j) O =
    (blochBlockMap (P.levelSiteRep n m θ j) (P.levelBondRep n m θ j) ψ₀
      (P.chainLevelGaugeAction n m U j) O).adjoint ∘ₗ
    blochBlockMap (P.levelSiteRep n m θ j) (P.levelBondRep n m θ j) ψ₀
      (P.chainLevelGaugeAction n m U j) O := by
  rw [cosetLevelLaplacian, blochBlockMap_add,
    (P.isKerIntertwining_chainLevelGaugeAction hU hj).blochBlockMap_comp,
    blochBlockMap_realBlochProj_of_ne hO, add_zero, adjoint_blochBlockMap]

/-- **On a block `𝒪 ≠ ℤp` the coarse gauge action is injective**, at a configuration fixed by
`T_p` where the Laplacian of the cosets is invertible: its block `D̄_{j,𝒪}ᵀ D̄_{j,𝒪}` is invertible
(`Representation.IsKerIntertwining.isUnit_blochBlockMap`). -/
theorem injective_blochBlockMap_chainLevelGaugeAction
    (hU : ∀ y ∈ ψ₀.ker, P.IsTopTranslationInvariant n m U (θ y)) {j : ℕ} (hj : j ≤ n + 1)
    (hΓ : IsUnit (P.cosetLevelLaplacian n m θ ψ₀ U j))
    {O : Finset (AddChar H ℂ ⧸ AddSubgroup.zmultiples ψ₀)} (hO : O ≠ ψ₀.blochPair 0) :
    Function.Injective (blochBlockMap (P.levelSiteRep n m θ j) (P.levelBondRep n m θ j) ψ₀
      (P.chainLevelGaugeAction n m U j) O) := by
  have h := (isKerIntertwining_cosetLevelLaplacian hU hj).isUnit_blochBlockMap hΓ O
  rw [blochBlockMap_cosetLevelLaplacian hU hj hO] at h
  exact isUnit_adjoint_comp_self_iff.1 h

/-- **On a block `𝒪 ≠ ℤp` the projection of the cosets is the orthogonal projection onto the
range of `D̄_{j,𝒪}`**, at a configuration fixed by `T_p` where the Laplacian of the cosets is
invertible (`Representation.IsKerIntertwining.blochBlockMap_comp_ringInverse_comp_adjoint`). -/
theorem blochBlockMap_cosetLevelRangeProj
    (hU : ∀ y ∈ ψ₀.ker, P.IsTopTranslationInvariant n m U (θ y)) {j : ℕ} (hj : j ≤ n + 1)
    (hΓ : IsUnit (P.cosetLevelLaplacian n m θ ψ₀ U j))
    {O : Finset (AddChar H ℂ ⧸ AddSubgroup.zmultiples ψ₀)} (hO : O ≠ ψ₀.blochPair 0) :
    blochBlockMap (P.levelBondRep n m θ j) (P.levelBondRep n m θ j) ψ₀
      (P.cosetLevelRangeProj n m θ ψ₀ U j) O =
    ((range (blochBlockMap (P.levelSiteRep n m θ j) (P.levelBondRep n m θ j) ψ₀
      (P.chainLevelGaugeAction n m U j) O)).starProjection : _ →ₗ[ℝ] _) :=
  IsKerIntertwining.blochBlockMap_comp_ringInverse_comp_adjoint isUnitary_bondTranslationRep
    isUnitary_siteTranslationRep (P.isKerIntertwining_chainLevelGaugeAction hU hj)
    ((isIntertwiningMap_realBlochProj _ ψ₀ _).comp_monoidHom _) hΓ
    (blochBlockMap_realBlochProj_of_ne hO)
    (injective_blochBlockMap_chainLevelGaugeAction hU hj hΓ hO)

/-- **On a block `𝒪 ≠ ℤp`, `1 - Q` is the orthogonal projection onto `(ran D̄_{j,𝒪})^⊥`**, at a
configuration fixed by `T_p` where the Laplacian of the cosets is invertible
(`blochBlockMap_cosetLevelRangeProj`). -/
theorem blochBlockMap_one_sub_cosetLevelRangeProj
    (hU : ∀ y ∈ ψ₀.ker, P.IsTopTranslationInvariant n m U (θ y)) {j : ℕ} (hj : j ≤ n + 1)
    (hΓ : IsUnit (P.cosetLevelLaplacian n m θ ψ₀ U j))
    {O : Finset (AddChar H ℂ ⧸ AddSubgroup.zmultiples ψ₀)} (hO : O ≠ ψ₀.blochPair 0) :
    blochBlockMap (P.levelBondRep n m θ j) (P.levelBondRep n m θ j) ψ₀
      (1 - P.cosetLevelRangeProj n m θ ψ₀ U j) O =
    ((range (blochBlockMap (P.levelSiteRep n m θ j) (P.levelBondRep n m θ j) ψ₀
      (P.chainLevelGaugeAction n m U j) O))ᗮ.starProjection : _ →ₗ[ℝ] _) := by
  rw [blochBlockMap_sub, Module.End.one_eq_id, blochBlockMap_id,
    blochBlockMap_cosetLevelRangeProj hU hj hΓ hO]
  refine LinearMap.ext fun x ↦ ?_
  rw [ContinuousLinearMap.coe_coe, Submodule.starProjection_orthogonal_val]
  rfl

/-- **On a block `𝒪 ≠ ℤp` the transverse form of the cosets is the Schur complement `Δ_{j,𝒪}` of
`S_𝒪⁻¹` on the range of `D̄_{j,𝒪}`** (Supplement `S-prop:top-level` (a)), at a configuration
fixed by `T_p` where the covariance, the ghost operator and the Laplacian of the cosets are
invertible (`Representation.IsKerIntertwining.blochBlockMap_regularisedSchurComplement_of_eq_zero`).
-/
theorem blochBlockMap_cosetLevelTransverseForm
    (hU : ∀ y ∈ ψ₀.ker, P.IsTopTranslationInvariant n m U (θ y)) {j : ℕ} (hj : j ≤ n + 1)
    (hS : IsUnit (P.cosetLevelCovariance n m θ ψ₀ U j))
    (hΓ' : IsUnit (P.cosetLevelGhostOperator n m θ ψ₀ U j))
    (hΓ : IsUnit (P.cosetLevelLaplacian n m θ ψ₀ U j))
    {O : Finset (AddChar H ℂ ⧸ AddSubgroup.zmultiples ψ₀)} (hO : O ≠ ψ₀.blochPair 0) :
    blochBlockMap (P.levelBondRep n m θ j) (P.levelBondRep n m θ j) ψ₀
      (P.cosetLevelTransverseForm n m θ ψ₀ U j) O =
    (blochBlockMap (P.levelBondRep n m θ j) (P.levelBondRep n m θ j) ψ₀
      (P.cosetLevelCovariance n m θ ψ₀ U j) O)⁻¹ʳ.schurComplement
      (range (blochBlockMap (P.levelSiteRep n m θ j) (P.levelBondRep n m θ j) ψ₀
      (P.chainLevelGaugeAction n m U j) O)) := by
  have hSk := isKerIntertwining_cosetLevelCovariance hU hj
  rw [cosetLevelTransverseForm,
    IsKerIntertwining.blochBlockMap_regularisedSchurComplement_of_eq_zero
    isUnitary_bondTranslationRep isUnitary_siteTranslationRep (IsIntertwiningMap.ringInverse hSk)
    (P.isKerIntertwining_chainLevelGaugeAction hU hj)
    ((isIntertwiningMap_realBlochProj _ ψ₀ _).comp_monoidHom _) hΓ'
    (blochBlockMap_realBlochProj_of_ne hO)
    (injective_blochBlockMap_chainLevelGaugeAction hU hj hΓ hO),
    hSk.blochBlockMap_ringInverse hS]

/-- **On a block `𝒪 ≠ ℤp` the transverse form of the split is `P_T Δ_{j,𝒪} P_T + P_{T^⊥}`**
(Supplement `S-eq:top-split`), `P_T` the projection onto the fixed transverse space
`T₀ = (ran D̄_{j,𝒪}(1))^⊥`, at a configuration fixed by `T_p` where the covariance, the ghost
operator and the Laplacian of the cosets are invertible (`blochBlockMap_cosetLevelTransverseForm`,
`blochBlockMap_one_sub_cosetLevelRangeProj` at `U = 1`). -/
theorem blochBlockMap_cosetLevelSplitForm
    (hU : ∀ y ∈ ψ₀.ker, P.IsTopTranslationInvariant n m U (θ y)) {j : ℕ} (hj : j ≤ n + 1)
    (hS : IsUnit (P.cosetLevelCovariance n m θ ψ₀ U j))
    (hΓ' : IsUnit (P.cosetLevelGhostOperator n m θ ψ₀ U j))
    (hΓ : IsUnit (P.cosetLevelLaplacian n m θ ψ₀ U j))
    {O : Finset (AddChar H ℂ ⧸ AddSubgroup.zmultiples ψ₀)} (hO : O ≠ ψ₀.blochPair 0) :
    blochBlockMap (P.levelBondRep n m θ j) (P.levelBondRep n m θ j) ψ₀
      (P.cosetLevelSplitForm n m θ ψ₀ U j) O =
    ((blochBlockMap (P.levelBondRep n m θ j) (P.levelBondRep n m θ j) ψ₀
      (P.cosetLevelCovariance n m θ ψ₀ U j) O)⁻¹ʳ.schurComplement
      (range (blochBlockMap (P.levelSiteRep n m θ j) (P.levelBondRep n m θ j) ψ₀
      (P.chainLevelGaugeAction n m U j) O))).projCompress
      (range (blochBlockMap (P.levelSiteRep n m θ j) (P.levelBondRep n m θ j) ψ₀
      (P.chainLevelGaugeAction n m 1 j) O))ᗮ +
    ((range (blochBlockMap (P.levelSiteRep n m θ j) (P.levelBondRep n m θ j) ψ₀
      (P.chainLevelGaugeAction n m 1 j) O))ᗮᗮ.starProjection : _ →ₗ[ℝ] _) := by
  have h1 : ∀ y ∈ ψ₀.ker, P.IsTopTranslationInvariant n m 1 (θ y) :=
    fun _ _ ↦ P.isTopTranslationInvariant_one n m _
  have hΓ1 := isUnit_cosetLevelLaplacian_one (P := P) θ ψ₀ hj
  have hT := isKerIntertwining_one_sub_cosetLevelRangeProj_one (P := P) (θ := θ) (ψ₀ := ψ₀) hj
  rw [cosetLevelSplitForm, blochBlockMap_add, IsKerIntertwining.blochBlockMap_comp
      (IsIntertwiningMap.comp (isKerIntertwining_cosetLevelTransverseForm hU hj) hT),
    hT.blochBlockMap_comp, blochBlockMap_one_sub_cosetLevelRangeProj h1 hj hΓ1 hO,
    blochBlockMap_cosetLevelTransverseForm hU hj hS hΓ' hΓ hO,
    blochBlockMap_cosetLevelRangeProj h1 hj hΓ1 hO]
  simp only [Submodule.orthogonal_orthogonal]
  rfl

/-- **On a block `𝒪 ≠ ℤp` the transverse projection of the split is `P_T Π_V P_T + P_{T^⊥}`**
(Supplement `S-eq:top-split`), `Π_V` the projection onto `(ran D̄_{j,𝒪}(U))^⊥` and `P_T` the
projection onto the fixed transverse space `T₀ = (ran D̄_{j,𝒪}(1))^⊥`, at a configuration fixed by
`T_p` where the Laplacian of the cosets is invertible
(`blochBlockMap_one_sub_cosetLevelRangeProj`). -/
theorem blochBlockMap_cosetLevelSplitProj
    (hU : ∀ y ∈ ψ₀.ker, P.IsTopTranslationInvariant n m U (θ y)) {j : ℕ} (hj : j ≤ n + 1)
    (hΓ : IsUnit (P.cosetLevelLaplacian n m θ ψ₀ U j))
    {O : Finset (AddChar H ℂ ⧸ AddSubgroup.zmultiples ψ₀)} (hO : O ≠ ψ₀.blochPair 0) :
    blochBlockMap (P.levelBondRep n m θ j) (P.levelBondRep n m θ j) ψ₀
      (P.cosetLevelSplitProj n m θ ψ₀ U j) O =
    ((range (blochBlockMap (P.levelSiteRep n m θ j) (P.levelBondRep n m θ j) ψ₀
      (P.chainLevelGaugeAction n m U j) O))ᗮ.starProjection : _ →ₗ[ℝ] _).projCompress
      (range (blochBlockMap (P.levelSiteRep n m θ j) (P.levelBondRep n m θ j) ψ₀
      (P.chainLevelGaugeAction n m 1 j) O))ᗮ +
    ((range (blochBlockMap (P.levelSiteRep n m θ j) (P.levelBondRep n m θ j) ψ₀
      (P.chainLevelGaugeAction n m 1 j) O))ᗮᗮ.starProjection : _ →ₗ[ℝ] _) := by
  have h1 : ∀ y ∈ ψ₀.ker, P.IsTopTranslationInvariant n m 1 (θ y) :=
    fun _ _ ↦ P.isTopTranslationInvariant_one n m _
  have hΓ1 := isUnit_cosetLevelLaplacian_one (P := P) θ ψ₀ hj
  have hT := isKerIntertwining_one_sub_cosetLevelRangeProj_one (P := P) (θ := θ) (ψ₀ := ψ₀) hj
  have hX : (P.levelBondRep n m θ j).IsKerIntertwining (P.levelBondRep n m θ j) ψ₀
      (1 - P.cosetLevelRangeProj n m θ ψ₀ U j) :=
    IsIntertwiningMap.sub (isIntertwiningMap_id _) (isKerIntertwining_cosetLevelRangeProj hU hj)
  rw [cosetLevelSplitProj, blochBlockMap_add, IsKerIntertwining.blochBlockMap_comp
      (IsIntertwiningMap.comp hX hT), hT.blochBlockMap_comp,
    blochBlockMap_one_sub_cosetLevelRangeProj h1 hj hΓ1 hO,
    blochBlockMap_one_sub_cosetLevelRangeProj hU hj hΓ hO,
    blochBlockMap_cosetLevelRangeProj h1 hj hΓ1 hO]
  simp only [Submodule.orthogonal_orthogonal]
  rfl

/-- **The split of the functional of the level `j` on a coset `𝒪 ≠ ℤp`** (Supplement
`S-prop:top-level` (a), `S-eq:top-split`): at a configuration fixed by `T_p` where the Feynman,
ghost and covariance operators of the cosets, the ghost operator, the Laplacian of the cosets and
the transverse projection of the split are invertible,

`F_{j,𝒪} = ½ log det A₁ - ½ log det A₂ - ½ log det(D̄_{j,𝒪}ᵀ D̄_{j,𝒪})`

with `A₁ = P_T Δ_{j,𝒪} P_T + P_{T^⊥}` and `A₂ = P_T Π_V P_T + P_{T^⊥}` the blocks of the
transverse form and of the transverse projection of the split
(`LinearMap.det_mul_det_mul_det_projCompress` with `M = S_𝒪⁻¹` and `T = T₀`, of the dimension of
`(ran D̄_{j,𝒪})^⊥` since `D̄_{j,𝒪}` and `D̄_{j,𝒪}(1)` are injective on the same space). -/
theorem levelBlochFeynmanFunctional_eq_log_det_split
    (hU : ∀ y ∈ ψ₀.ker, P.IsTopTranslationInvariant n m U (θ y)) {j : ℕ} (hj : j ≤ n + 1)
    (hu : IsUnit (P.chainCosetGhostOperator n m θ ψ₀ U))
    (hΔ : IsUnit (P.chainCosetFeynmanOperator n m θ ψ₀ U))
    (hS : IsUnit (P.cosetLevelCovariance n m θ ψ₀ U j))
    (hΓ' : IsUnit (P.cosetLevelGhostOperator n m θ ψ₀ U j))
    (hΓ : IsUnit (P.cosetLevelLaplacian n m θ ψ₀ U j))
    (hA : IsUnit (P.cosetLevelSplitProj n m θ ψ₀ U j))
    {O : Finset (AddChar H ℂ ⧸ AddSubgroup.zmultiples ψ₀)} (hO : O ≠ ψ₀.blochPair 0) :
    P.levelBlochFeynmanFunctional n m (fun j ↦ (P.towerTranslationHom n m j).comp θ) ψ₀ U j O =
      Real.log (LinearMap.det (blochBlockMap (P.levelBondRep n m θ j) (P.levelBondRep n m θ j) ψ₀
        (P.cosetLevelSplitForm n m θ ψ₀ U j) O)) / 2 -
      Real.log (LinearMap.det (blochBlockMap (P.levelBondRep n m θ j) (P.levelBondRep n m θ j) ψ₀
        (P.cosetLevelSplitProj n m θ ψ₀ U j) O)) / 2 -
      Real.log (LinearMap.det (blochBlockMap (P.levelSiteRep n m θ j) (P.levelSiteRep n m θ j) ψ₀
        (P.cosetLevelLaplacian n m θ ψ₀ U j) O)) / 2 := by
  have h1 : ∀ y ∈ ψ₀.ker, P.IsTopTranslationInvariant n m 1 (θ y) :=
    fun _ _ ↦ P.isTopTranslationInvariant_one n m _
  have hS' := (isKerIntertwining_cosetLevelCovariance hU hj).isUnit_blochBlockMap hS O
  have hΓ'' := (isKerIntertwining_cosetLevelGhostOperator hU hj).isUnit_blochBlockMap hΓ' O
  have hA' := ((isKerIntertwining_cosetLevelSplitProj hU hj).isUnit_blochBlockMap hA O).map
    LinearMap.det
  have hinj := injective_blochBlockMap_chainLevelGaugeAction hU hj hΓ hO
  have hinj1 := injective_blochBlockMap_chainLevelGaugeAction h1 hj
    (isUnit_cosetLevelLaplacian_one θ ψ₀ hj) hO
  rw [blochBlockMap_cosetLevelGhostOperator hU hj hS hO] at hΓ''
  rw [blochBlockMap_cosetLevelSplitProj hU hj hΓ hO] at hA' ⊢
  rw [levelBlochFeynmanFunctional_eq_log_det hU hj hu hΔ hS hO,
    blochBlockMap_cosetLevelGhostOperator hU hj hS hO,
    blochBlockMap_cosetLevelSplitForm hU hj hS hΓ' hΓ hO,
    blochBlockMap_cosetLevelLaplacian hU hj hO]
  exact neg_log_det_sub_log_det_eq_log_det_projCompress hS' hinj hΓ''
    (finrank_orthogonal_range_eq hinj1 hinj) hA'.ne_zero

end ZeroCouplingSetting

end CoreLean.WilsonLoop
