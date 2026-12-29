module

public import CoreLean.WilsonLoop.Core.CosetOperators
public import CoreLean.WilsonLoop.Core.LevelBlochAnalytic
public import CoreLean.WilsonLoop.Core.LevelLinearSetting
public import CoreLean.WilsonLoop.Core.TowerFibres
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Analytic.AverageCovariance
public import CoreLean.WilsonLoop.ForMathlib.Analysis.InnerProductSpace.ConstrainedMinimum
public import CoreLean.WilsonLoop.ForMathlib.RepresentationTheory.AverageCovariance
public import CoreLean.WilsonLoop.ForMathlib.RepresentationTheory.BlochBlockConj

/-!
# The operators of the cosets of the levels of the chain

Supplement `S-sec:symbols`, "Cosets", and `S-eq:two-brackets`: on a coset `𝒪 ≠ ℤp` of a momentum
`p` of the top lattice `T^{(n+1)}`, at configurations `U` near `1` invariant under the translations
`T_p`, the functional of the level `j ≤ n + 1` is the second bracket of `S-eq:two-brackets`,

`F_{j,𝒪} = -½ log det S_𝒪 - ½ log det(D̄_{j,𝒪}ᵀ S_𝒪⁻¹ D̄_{j,𝒪})`,  `S = Q_j (h + D Dᵀ)⁻¹ Q_jᵀ`

(`eventually_levelBlochFunctional_chainLandauConfig_eq`), a function of the blocks of `D`, `h`,
`Q_j` and `D̄_j`.  As in `Core/CosetOperators.lean` for the bare level, neither `S` nor
`D̄_jᵀ S⁻¹ D̄_j` is an analytic family of operators on the whole space near `U = 1`: the Feynman
form `h + D Dᵀ` is not invertible at `U = 1`, and `D̄_j(1)` has the constants as kernel.  Both
defects sit on the coset `ℤp`.  This file defines operators on the fields of the level `j` which
are analytic near `U = 1`, invertible at `U = 1`, commute with `T_p` at the configurations fixed by
`T_p`, and have the blocks of `S` and of `D̄_jᵀ S⁻¹ D̄_j` on the cosets `𝒪 ≠ ℤp`:

* the covariance of the cosets `S̃_j = Q_j Δ̃⁻¹ Q_jᵀ` (`cosetLevelCovariance`), `Δ̃` the Feynman
  operator of the cosets on the fine lattice (`cosetFeynmanOperator`);
* the ghost operator of the cosets `Γ̃_j = D̄_jᵀ S̃_j⁻¹ D̄_j + P₀` (`cosetLevelGhostOperator`),
  `P₀` the real Bloch projection onto the `0`-forms of the coset `ℤp` of the level `j`.

So `F_{j,𝒪} = -½ log det S̃_{j,𝒪} - ½ log det Γ̃_{j,𝒪}`
(`levelBlochFeynmanFunctional_eq_log_det`), the form in which the coset sums of the functionals of
the levels are coset sums of `log det` of analytic families (`Core/LevelFibreIntegrand.lean`).

## Main definitions

* `ZeroCouplingSetting.chainCosetFeynmanOperator`: the Feynman operator of the cosets `Δ̃(U)` on
  the fine lattice of the chain.
* `ZeroCouplingSetting.cosetLevelCovariance`: `S̃_j(U) = Q_j Δ̃⁻¹ Q_jᵀ`.
* `ZeroCouplingSetting.cosetLevelGhostOperator`: `Γ̃_j(U) = D̄_jᵀ S̃_j⁻¹ D̄_j + P₀`.

## Main statements

* `ZeroCouplingSetting.isKerIntertwining_cosetLevelCovariance`,
  `ZeroCouplingSetting.isKerIntertwining_cosetLevelGhostOperator`: they commute with `T_p` at the
  configurations fixed by `T_p`.
* `ZeroCouplingSetting.isUnit_cosetLevelCovariance_one`,
  `ZeroCouplingSetting.isUnit_cosetLevelGhostOperator_one`: they are invertible at `U = 1` at
  every level `j ≤ n + 1`, `Q_j(1)` being onto (the covariance wherever `Q_j(1)` is onto:
  `isUnit_cosetLevelCovariance_one_of_surjective`); so are the Feynman and ghost operators of
  the cosets of the chain
  (`isUnit_chainCosetFeynmanOperator_one`, `isUnit_chainCosetGhostOperator_one`).
* `ZeroCouplingSetting.analyticAt_cosetLevelCovariance_apply`,
  `ZeroCouplingSetting.analyticAt_cosetLevelGhostOperator_apply`: they are analytic along analytic
  families of configurations through `1`.
* `ZeroCouplingSetting.blochBlockMap_cosetLevelCovariance`,
  `ZeroCouplingSetting.blochBlockMap_cosetLevelGhostOperator`: their blocks on `𝒪 ≠ ℤp` are `S_𝒪`
  and `D̄_{j,𝒪}ᵀ S_𝒪⁻¹ D̄_{j,𝒪}`.
* `ZeroCouplingSetting.levelBlochFeynmanFunctional_eq_log_det`: **`F_{j,𝒪} = -½ log det S̃_{j,𝒪} -
  ½ log det Γ̃_{j,𝒪}`**.

## References

* Supplement `S-sec:symbols` ("Cosets"), `S-eq:two-brackets`, `S-eq:linear-setting`,
  `S-prop:top-level`, `S-prop:one-loop-window` (Step 1).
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

/-- **The Feynman operator of the cosets on the fine lattice of the chain** (Supplement
`S-eq:two-brackets`, `S-sec:symbols`, "Cosets"): `Δ̃(U) = (1 - Π̃)ᵀ 𝐇 (1 - Π̃) + D Dᵀ + Q₀` at the
configuration `U` read on the tower (`cosetFeynmanOperator`), for the translations `ψ_0 ∘ θ` of the
top lattice on the fine lattice and the character `ψ₀`.  On the blocks `𝒪 ≠ ℤp` it is the Feynman
form `h + D Dᵀ`. -/
abbrev chainCosetFeynmanOperator (n m : ℕ) (θ : H →+ Site ((P.chainScales n m).cellNum (n + 1)))
    (ψ₀ : AddChar H ℂ) (U : Config N (P.chainScales n m).size) :
    Module.End ℝ (LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelSize n m 0))) :=
  cosetFeynmanOperator G.lieInput_of_compactSpace ((P.towerTranslationHom n m 0).comp θ) ψ₀
    (P.towerConfig n m U)

/-- **The ghost operator of the cosets on the fine lattice of the chain**: `Dᵀ D + P₀` at the
configuration `U` read on the tower (`cosetGhostOperator`).  Where it is invertible, the projection
of the cosets in `Δ̃` is the projection onto the range of `D` on the blocks `𝒪 ≠ ℤp`. -/
abbrev chainCosetGhostOperator (n m : ℕ) (θ : H →+ Site ((P.chainScales n m).cellNum (n + 1)))
    (ψ₀ : AddChar H ℂ) (U : Config N (P.chainScales n m).size) :
    Module.End ℝ (LieSpace.L2 G.lieInput_of_compactSpace (Site (P.levelSize n m 0))) :=
  cosetGhostOperator G.lieInput_of_compactSpace ((P.towerTranslationHom n m 0).comp θ) ψ₀
    (P.towerConfig n m U)

/-- **The covariance of the cosets of the level `j`** (Supplement `S-eq:two-brackets`, the
covariance `S = Q_j (h + D Dᵀ)⁻¹ Q_jᵀ` of the average, on the cosets as in `S-sec:symbols`):
`S̃_j(U) = Q_j Δ̃(U)⁻¹ Q_jᵀ`, with the Feynman operator of the cosets `Δ̃`
(`chainCosetFeynmanOperator`) and the composite `Q_j` of the steps of the levels at `U`
(`LinearMap.averageCovariance`).  On the blocks `𝒪 ≠ ℤp` it is `S`
(`blochBlockMap_cosetLevelCovariance`), and it is invertible at `U = 1`
(`isUnit_cosetLevelCovariance_one`). -/
def cosetLevelCovariance (n m : ℕ) (θ : H →+ Site ((P.chainScales n m).cellNum (n + 1)))
    (ψ₀ : AddChar H ℂ) (U : Config N (P.chainScales n m).size) (j : ℕ) :
    Module.End ℝ (LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelSize n m j))) :=
  averageCovariance (P.chainCosetFeynmanOperator n m θ ψ₀ U) (seqComp (P.chainLevelStep n m U) j)

/-- **The ghost operator of the cosets of the level `j`** (Supplement `S-eq:two-brackets`, the
operator `D̄_jᵀ S⁻¹ D̄_j`, on the cosets as in `S-sec:symbols`):
`Γ̃_j(U) = D̄_jᵀ S̃_j⁻¹ D̄_j + P₀`, with the covariance of the cosets `S̃_j`
(`cosetLevelCovariance`), the coarse gauge action `D̄_j` at `U` and the real Bloch projection `P₀`
onto the `0`-forms of the level `j` of the coset `ℤp`.  On the blocks `𝒪 ≠ ℤp` it is
`D̄_jᵀ S⁻¹ D̄_j` (`blochBlockMap_cosetLevelGhostOperator`), and it is invertible at `U = 1`
(`isUnit_cosetLevelGhostOperator_one`). -/
def cosetLevelGhostOperator (n m : ℕ) (θ : H →+ Site ((P.chainScales n m).cellNum (n + 1)))
    (ψ₀ : AddChar H ℂ) (U : Config N (P.chainScales n m).size) (j : ℕ) :
    Module.End ℝ (LieSpace.L2 G.lieInput_of_compactSpace (Site (P.levelSize n m j))) :=
  (P.chainLevelGaugeAction n m U j).adjoint ∘ₗ (P.cosetLevelCovariance n m θ ψ₀ U j)⁻¹ʳ ∘ₗ
      P.chainLevelGaugeAction n m U j +
    (P.levelSiteRep n m θ j).realBlochProj ψ₀ (ψ₀.blochPair 0)

variable {P} {n m : ℕ} {θ : H →+ Site ((P.chainScales n m).cellNum (n + 1))} {ψ₀ : AddChar H ℂ}
  {U : Config N (P.chainScales n m).size}

/-! ### The translations -/

omit [Fintype H] in
/-- **`Q_j` at an invariant configuration commutes with `T_p`**, `j ≤ n + 1`
(`isKerIntertwining_chainLevelStep` along the steps). -/
theorem isKerIntertwining_seqComp_chainLevelStep
    (hU : ∀ y ∈ ψ₀.ker, P.IsTopTranslationInvariant n m U (θ y)) {j : ℕ} (hj : j ≤ n + 1) :
    (P.levelBondRep n m θ 0).IsKerIntertwining (P.levelBondRep n m θ j) ψ₀
      (seqComp (P.chainLevelStep n m U) j) :=
  isIntertwiningMap_seqComp (ρ := fun i ↦ (P.levelBondRep n m θ i).comp
      ψ₀.ker.subtype.toMultiplicative) fun i hi ↦ P.isKerIntertwining_chainLevelStep hU (by omega)

/-- **The Feynman operator of the cosets at an invariant configuration commutes with `T_p`**
(`isKerIntertwining_cosetFeynmanOperator`). -/
theorem isKerIntertwining_chainCosetFeynmanOperator
    (hU : ∀ y ∈ ψ₀.ker, P.IsTopTranslationInvariant n m U (θ y)) :
    (P.levelBondRep n m θ 0).IsKerIntertwining (P.levelBondRep n m θ 0) ψ₀
      (P.chainCosetFeynmanOperator n m θ ψ₀ U) :=
  isKerIntertwining_cosetFeynmanOperator _ fun y hy ↦
    P.translate_towerConfig_towerTranslationHom (hU y hy)

/-- **The covariance of the cosets at an invariant configuration commutes with `T_p`**: `Q_j` and
`Δ̃` do (`Representation.IsKerIntertwining.averageCovariance`). -/
theorem isKerIntertwining_cosetLevelCovariance
    (hU : ∀ y ∈ ψ₀.ker, P.IsTopTranslationInvariant n m U (θ y)) {j : ℕ} (hj : j ≤ n + 1) :
    (P.levelBondRep n m θ j).IsKerIntertwining (P.levelBondRep n m θ j) ψ₀
      (P.cosetLevelCovariance n m θ ψ₀ U j) :=
  (isKerIntertwining_chainCosetFeynmanOperator hU).averageCovariance
    (isKerIntertwining_seqComp_chainLevelStep hU hj) isUnitary_bondTranslationRep
    isUnitary_bondTranslationRep

/-- **The ghost operator of the cosets of the level `j` at an invariant configuration commutes
with `T_p`**: `D̄_j`, `S̃_j` and the real Bloch projection do. -/
theorem isKerIntertwining_cosetLevelGhostOperator
    (hU : ∀ y ∈ ψ₀.ker, P.IsTopTranslationInvariant n m U (θ y)) {j : ℕ} (hj : j ≤ n + 1) :
    (P.levelSiteRep n m θ j).IsKerIntertwining (P.levelSiteRep n m θ j) ψ₀
      (P.cosetLevelGhostOperator n m θ ψ₀ U j) :=
  have hD := P.isKerIntertwining_chainLevelGaugeAction hU hj
  IsIntertwiningMap.add (IsIntertwiningMap.comp (IsKerIntertwining.adjoint hD
      isUnitary_siteTranslationRep isUnitary_bondTranslationRep)
    (IsIntertwiningMap.comp (IsIntertwiningMap.ringInverse
      (isKerIntertwining_cosetLevelCovariance hU hj)) hD))
    ((isIntertwiningMap_realBlochProj _ ψ₀ _).comp_monoidHom _)

/-! ### Invertibility at `U = 1` -/

variable (P θ ψ₀) in
/-- **The covariance of the cosets is positive at `U = 1`**: `Q_j Δ̃(1)⁻¹ Q_jᵀ` with `Δ̃(1)`
positive (`isPositive_cosetFeynmanOperator_one`). -/
theorem isPositive_cosetLevelCovariance_one (j : ℕ) :
    (P.cosetLevelCovariance n m θ ψ₀ 1 j).IsPositive := by
  rw [cosetLevelCovariance, chainCosetFeynmanOperator, towerConfig, Config.cast_one]
  exact (isPositive_cosetFeynmanOperator_one _ _ ψ₀).averageCovariance _

variable (θ ψ₀) in
/-- **The Feynman operator of the cosets of the chain is invertible at `U = 1`**
(`isUnit_cosetFeynmanOperator_one`). -/
theorem isUnit_chainCosetFeynmanOperator_one : IsUnit (P.chainCosetFeynmanOperator n m θ ψ₀ 1) := by
  rw [chainCosetFeynmanOperator, towerConfig, Config.cast_one]
  exact isUnit_cosetFeynmanOperator_one _ _ ψ₀

variable (θ ψ₀) in
/-- **The ghost operator of the cosets of the chain is invertible at `U = 1`**
(`isUnit_cosetGhostOperator_one`). -/
theorem isUnit_chainCosetGhostOperator_one : IsUnit (P.chainCosetGhostOperator n m θ ψ₀ 1) := by
  rw [chainCosetGhostOperator, towerConfig, Config.cast_one]
  exact isUnit_cosetGhostOperator_one _ _ ψ₀

variable (θ ψ₀) in
/-- **The covariance of the cosets is invertible at `U = 1` where `Q_j(1)` is onto**: `Δ̃(1)` is
positive definite (`isPositive_cosetFeynmanOperator_one`, `isUnit_cosetFeynmanOperator_one`), and
so is `Q_j Δ̃(1)⁻¹ Q_jᵀ` (`LinearMap.IsPositive.isUnit_averageCovariance`). -/
theorem isUnit_cosetLevelCovariance_one_of_surjective {j : ℕ}
    (hQ : Function.Surjective (seqComp (P.chainLevelStep n m 1) j)) :
    IsUnit (P.cosetLevelCovariance n m θ ψ₀ 1 j) := by
  rw [cosetLevelCovariance, chainCosetFeynmanOperator, towerConfig, Config.cast_one]
  exact (isPositive_cosetFeynmanOperator_one _ _ ψ₀).isUnit_averageCovariance
    (isUnit_cosetFeynmanOperator_one _ _ ψ₀) hQ

variable (θ ψ₀) in
/-- **The covariance of the cosets of the level `j ≤ n + 1` is invertible at `U = 1`**: `Q_j(1)` is
onto (`surjective_seqComp_chainLevelStep_one`, `isUnit_cosetLevelCovariance_one_of_surjective`). -/
theorem isUnit_cosetLevelCovariance_one {j : ℕ} (hj : j ≤ n + 1) :
    IsUnit (P.cosetLevelCovariance n m θ ψ₀ 1 j) :=
  isUnit_cosetLevelCovariance_one_of_surjective θ ψ₀
    (P.surjective_seqComp_chainLevelStep_one m hj)

omit [Fintype H] in
/-- **A `0`-form of the level `j ≤ n + 1` in the kernel of `D̄_j(1)` is invariant under the
translations** (`chainLevelGaugeAction_one`, `ker_compressForm01L2_D0L_one_le_invariants`). -/
theorem ker_chainLevelGaugeAction_one_le_invariants {j : ℕ} (hj : j ≤ n + 1) :
    LinearMap.ker (P.chainLevelGaugeAction n m 1 j) ≤ (P.levelSiteRep n m θ j).invariants := by
  have hL : ((L : ℝ) ^ j : ℝ) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 P.odd_L.pos.ne')
  rw [P.chainLevelGaugeAction_one hj m]
  exact ker_compressForm01L2_D0L_one_le_invariants G.lieInput_of_compactSpace hL _

variable (θ ψ₀) in
/-- **The ghost operator of the cosets of the level `j ≤ n + 1` is invertible at `U = 1`**:
`S̃_j(1)⁻¹` is positive definite (`isPositive_cosetLevelCovariance_one`,
`isUnit_cosetLevelCovariance_one`, `Q_j(1)` being onto), and a `0`-form in the kernel of
`D̄_j(1)` is translation invariant (`chainLevelGaugeAction_one`,
`ker_compressForm01L2_D0L_one_le_invariants`), so fixed by `P₀`
(`Representation.IsUnitary.isUnit_adjoint_comp_comp_add_realBlochProj`). -/
theorem isUnit_cosetLevelGhostOperator_one {j : ℕ} (hj : j ≤ n + 1) :
    IsUnit (P.cosetLevelGhostOperator n m θ ψ₀ 1 j) :=
  isUnitary_siteTranslationRep.isUnit_adjoint_comp_comp_add_realBlochProj ψ₀
    (isPositive_cosetLevelCovariance_one P θ ψ₀ j).ringInverse
    (isUnit_cosetLevelCovariance_one θ ψ₀ hj).ringInverse
    (ker_chainLevelGaugeAction_one_le_invariants hj)

/-! ### Analyticity -/

section Analytic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {V : E → Config N (P.chainScales n m).size} {p₀ : E}

variable (P) in
/-- An analytic family of configurations of the chain is analytic when read on the tower. -/
theorem analyticAt_towerConfig_apply
    (hV : ∀ σ w, AnalyticAt ℝ (fun p ↦ ((V p σ w : GLN) : Mat)) p₀) (σ : Fin 4)
    (w : Site (P.levelSize n m 0)) :
    AnalyticAt ℝ (fun p ↦ ((P.towerConfig n m (V p) σ w : GLN) : Mat)) p₀ := by
  simp only [towerConfig, Config.cast_apply]
  exact hV σ _

/-- **The coarse gauge action `D̄_j` is analytic** along analytic families of configurations of the
chain through `1`, at every level `j ≤ n + 1` (`analyticAt_levelGaugeAction_apply`). -/
theorem analyticAt_chainLevelGaugeAction_apply
    (hV : ∀ σ w, AnalyticAt ℝ (fun p ↦ ((V p σ w : GLN) : Mat)) p₀) (h1 : V p₀ = 1) {j : ℕ}
    (hj : j ≤ n + 1) (f : LieSpace.L2 G.lieInput_of_compactSpace (Site (P.levelSize n m j))) :
    AnalyticAt ℝ (fun p ↦ P.chainLevelGaugeAction n m (V p) j f) p₀ :=
  analyticAt_levelGaugeAction_apply G.lieInput_of_compactSpace P.isLogRadius.pos
    P.isLogRadius.lt_one.le (P.analyticAt_towerConfig_apply hV)
    (by rw [h1, towerConfig, Config.cast_one]) (P.le_chainScales_k m hj) f

variable (θ ψ₀) in
/-- **The Feynman operator of the cosets of the chain is analytic** along analytic families of
configurations through `1` (`analyticAt_cosetFeynmanOperator_apply`). -/
theorem analyticAt_chainCosetFeynmanOperator_apply
    (hV : ∀ σ w, AnalyticAt ℝ (fun p ↦ ((V p σ w : GLN) : Mat)) p₀) (h1 : V p₀ = 1)
    (f : LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelSize n m 0))) :
    AnalyticAt ℝ (fun p ↦ P.chainCosetFeynmanOperator n m θ ψ₀ (V p) f) p₀ :=
  analyticAt_cosetFeynmanOperator_apply _ _ ψ₀ (P.analyticAt_towerConfig_apply hV)
    (by rw [h1, towerConfig, Config.cast_one]) f

variable (θ ψ₀) in
/-- **The ghost operator of the cosets of the chain is analytic** along analytic families of
configurations (`analyticAt_cosetGhostOperator_apply`). -/
theorem analyticAt_chainCosetGhostOperator_apply
    (hV : ∀ σ w, AnalyticAt ℝ (fun p ↦ ((V p σ w : GLN) : Mat)) p₀)
    (f : LieSpace.L2 G.lieInput_of_compactSpace (Site (P.levelSize n m 0))) :
    AnalyticAt ℝ (fun p ↦ P.chainCosetGhostOperator n m θ ψ₀ (V p) f) p₀ :=
  analyticAt_cosetGhostOperator_apply _ _ ψ₀ (P.analyticAt_towerConfig_apply hV) f

variable (θ ψ₀) in
/-- **The covariance of the cosets is analytic** along analytic families of configurations
through `1`: `Q_j` is (`analyticAt_seqComp_levelStep_apply`), and so is `Δ̃`
(`analyticAt_chainCosetFeynmanOperator_apply`), invertible at `U = 1`
(`isUnit_chainCosetFeynmanOperator_one`; `AnalyticAt.linearMap_averageCovariance`). -/
theorem analyticAt_cosetLevelCovariance_apply
    (hV : ∀ σ w, AnalyticAt ℝ (fun p ↦ ((V p σ w : GLN) : Mat)) p₀) (h1 : V p₀ = 1) {j : ℕ}
    (hj : j ≤ n + 1)
    (f : LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelSize n m j))) :
    AnalyticAt ℝ (fun p ↦ P.cosetLevelCovariance n m θ ψ₀ (V p) j f) p₀ := by
  have hQ := analyticAt_seqComp_levelStep_apply G.lieInput_of_compactSpace P.isLogRadius.pos
    P.isLogRadius.lt_one.le (P.analyticAt_towerConfig_apply hV)
    (by rw [h1, towerConfig, Config.cast_one]) (P.le_chainScales_k m hj)
  exact .linearMap_averageCovariance (analyticAt_chainCosetFeynmanOperator_apply θ ψ₀ hV h1)
    (by rw [h1]; exact isUnit_chainCosetFeynmanOperator_one θ ψ₀) hQ f

variable (θ ψ₀) in
/-- **The ghost operator of the cosets of the level `j` is analytic** along analytic families of
configurations through `1`, at every level `j ≤ n + 1`: `D̄_j` is
(`analyticAt_levelGaugeAction_apply`), and so is `S̃_j`
(`analyticAt_cosetLevelCovariance_apply`), invertible at `U = 1`
(`isUnit_cosetLevelCovariance_one`). -/
theorem analyticAt_cosetLevelGhostOperator_apply
    (hV : ∀ σ w, AnalyticAt ℝ (fun p ↦ ((V p σ w : GLN) : Mat)) p₀) (h1 : V p₀ = 1) {j : ℕ}
    (hj : j ≤ n + 1) (f : LieSpace.L2 G.lieInput_of_compactSpace (Site (P.levelSize n m j))) :
    AnalyticAt ℝ (fun p ↦ P.cosetLevelGhostOperator n m θ ψ₀ (V p) j f) p₀ := by
  have hD := analyticAt_chainLevelGaugeAction_apply hV h1 hj
  have hS := AnalyticAt.linearMap_ringInverse
    (analyticAt_cosetLevelCovariance_apply θ ψ₀ hV h1 hj)
    (by rw [h1]; exact isUnit_cosetLevelCovariance_one θ ψ₀ hj)
  simp only [cosetLevelGhostOperator, LinearMap.add_apply]
  exact (AnalyticAt.linearMap_comp (AnalyticAt.linearMap_adjoint hD)
    (AnalyticAt.linearMap_comp hS hD) f).add analyticAt_const

end Analytic

/-! ### The blocks -/

/-- **On a block `𝒪 ≠ ℤp` the covariance of the cosets is `S = Q_j (h + D Dᵀ)⁻¹ Q_jᵀ`**
(`feynmanAverageCovariance` of the blocks), at a configuration fixed by `T_p` where the Feynman
and ghost operators of the cosets are invertible: there the block of `Δ̃` is the Feynman form
`h_𝒪 + D_𝒪 D_𝒪ᵀ` (`blochBlockMap_cosetFeynmanOperator`), and the block of the covariance of an
average of maps commuting with `T_p` is that of the blocks
(`Representation.IsKerIntertwining.blochBlockMap_averageCovariance`). -/
theorem blochBlockMap_cosetLevelCovariance
    (hU : ∀ y ∈ ψ₀.ker, P.IsTopTranslationInvariant n m U (θ y)) {j : ℕ} (hj : j ≤ n + 1)
    (hu : IsUnit (P.chainCosetGhostOperator n m θ ψ₀ U))
    (hΔ : IsUnit (P.chainCosetFeynmanOperator n m θ ψ₀ U))
    {O : Finset (AddChar H ℂ ⧸ AddSubgroup.zmultiples ψ₀)} (hO : O ≠ ψ₀.blochPair 0) :
    blochBlockMap (P.levelBondRep n m θ j) (P.levelBondRep n m θ j) ψ₀
      (P.cosetLevelCovariance n m θ ψ₀ U j) O =
    feynmanAverageCovariance
      (blochBlockMap (P.levelSiteRep n m θ 0) (P.levelBondRep n m θ 0) ψ₀
        (P.chainLevelGaugeAction n m U 0) O)
      (blochBlockMap (P.levelBondRep n m θ 0) (P.levelBondRep n m θ 0) ψ₀
        (P.chainGaugeInvariantHessian n m U) O)
      (blochBlockMap (P.levelBondRep n m θ 0) (P.levelBondRep n m θ j) ψ₀
        (seqComp (P.chainLevelStep n m U) j) O) :=
  ((isKerIntertwining_chainCosetFeynmanOperator hU).blochBlockMap_averageCovariance hΔ
    (isKerIntertwining_seqComp_chainLevelStep hU hj) isUnitary_bondTranslationRep
    isUnitary_bondTranslationRep O).trans <| congrArg (LinearMap.averageCovariance · _) <| by
      rw [blochBlockMap_cosetFeynmanOperator (φ := (P.towerTranslationHom n m 0).comp θ)
        G.lieInput_of_compactSpace
        (fun y hy ↦ P.translate_towerConfig_towerTranslationHom (hU y hy)) hu hO,
        chainLevelGaugeAction, levelGaugeAction_zero]

/-- **On a block `𝒪 ≠ ℤp` the ghost operator of the cosets of the level `j` is
`D̄_{j,𝒪}ᵀ S̃_{j,𝒪}⁻¹ D̄_{j,𝒪}`**, at a configuration fixed by `T_p` where `S̃_j` is invertible: the
real Bloch projection vanishes on the block (`blochBlockMap_realBlochProj_of_ne`). -/
theorem blochBlockMap_cosetLevelGhostOperator
    (hU : ∀ y ∈ ψ₀.ker, P.IsTopTranslationInvariant n m U (θ y)) {j : ℕ} (hj : j ≤ n + 1)
    (hS : IsUnit (P.cosetLevelCovariance n m θ ψ₀ U j))
    {O : Finset (AddChar H ℂ ⧸ AddSubgroup.zmultiples ψ₀)} (hO : O ≠ ψ₀.blochPair 0) :
    blochBlockMap (P.levelSiteRep n m θ j) (P.levelSiteRep n m θ j) ψ₀
      (P.cosetLevelGhostOperator n m θ ψ₀ U j) O =
    (blochBlockMap (P.levelSiteRep n m θ j) (P.levelBondRep n m θ j) ψ₀
      (P.chainLevelGaugeAction n m U j) O).adjoint ∘ₗ
    (blochBlockMap (P.levelBondRep n m θ j) (P.levelBondRep n m θ j) ψ₀
      (P.cosetLevelCovariance n m θ ψ₀ U j) O)⁻¹ʳ ∘ₗ
    blochBlockMap (P.levelSiteRep n m θ j) (P.levelBondRep n m θ j) ψ₀
      (P.chainLevelGaugeAction n m U j) O := by
  rw [cosetLevelGhostOperator, blochBlockMap_add, blochBlockMap_realBlochProj_of_ne hO, add_zero,
    (isKerIntertwining_cosetLevelCovariance hU hj).blochBlockMap_ringInverse_adjoint_conj hS
      (P.isKerIntertwining_chainLevelGaugeAction hU hj)]

/-- **The functional of the level `j` on a coset `𝒪 ≠ ℤp` is
`-½ log det S̃_{j,𝒪} - ½ log det Γ̃_{j,𝒪}`** (Supplement `S-eq:two-brackets`, the second bracket,
on the cosets of `S-sec:symbols`): the closed form `levelBlochFeynmanFunctional` at a configuration
fixed by `T_p` where the Feynman and ghost operators of the cosets and the covariance of the cosets
are invertible (`blochBlockMap_cosetLevelCovariance`, `blochBlockMap_cosetLevelGhostOperator`). -/
theorem levelBlochFeynmanFunctional_eq_log_det
    (hU : ∀ y ∈ ψ₀.ker, P.IsTopTranslationInvariant n m U (θ y)) {j : ℕ} (hj : j ≤ n + 1)
    (hu : IsUnit (P.chainCosetGhostOperator n m θ ψ₀ U))
    (hΔ : IsUnit (P.chainCosetFeynmanOperator n m θ ψ₀ U))
    (hS : IsUnit (P.cosetLevelCovariance n m θ ψ₀ U j))
    {O : Finset (AddChar H ℂ ⧸ AddSubgroup.zmultiples ψ₀)} (hO : O ≠ ψ₀.blochPair 0) :
    P.levelBlochFeynmanFunctional n m (fun j ↦ (P.towerTranslationHom n m j).comp θ) ψ₀ U j O =
      -Real.log (LinearMap.det (blochBlockMap (P.levelBondRep n m θ j) (P.levelBondRep n m θ j) ψ₀
        (P.cosetLevelCovariance n m θ ψ₀ U j) O)) / 2 -
      Real.log (LinearMap.det (blochBlockMap (P.levelSiteRep n m θ j) (P.levelSiteRep n m θ j) ψ₀
        (P.cosetLevelGhostOperator n m θ ψ₀ U j) O)) / 2 := by
  rw [blochBlockMap_cosetLevelGhostOperator hU hj hS hO,
    blochBlockMap_cosetLevelCovariance hU hj hu hΔ hO]
  rfl

end ZeroCouplingSetting

end CoreLean.WilsonLoop
