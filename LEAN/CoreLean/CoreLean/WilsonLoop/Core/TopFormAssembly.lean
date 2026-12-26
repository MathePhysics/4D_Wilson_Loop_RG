module

public import CoreLean.WilsonLoop.Core.LevelBlochAnalytic
public import CoreLean.WilsonLoop.Core.LevelTopSplitIntegrand
public import CoreLean.WilsonLoop.Core.TopFormTerms
public import CoreLean.WilsonLoop.Core.TopVertexBoundsSum
public import CoreLean.WilsonLoop.Core.TowerChart

/-!
# The bounds of the transverse form of the top level from those of its four terms

Supplement `S-prop:top-level` (b), (c): this file proves the bounds `S-eq:top-vertices` for the
transverse form of the top level from two assumptions on the four terms of `S-eq:top-expansion`
(`Core/TopFormTerms.lean`), compressed to the fixed transverse space `T₀`:

* (`hexp`) up to the third order in `B`, on the tested fibres, the vertices of `P_T Δ̃ P_T` are
  `L^{-2j}` times those of the sum of the terms, `j = n + 1`;
* (`h₁`, …, `h₄`) each term satisfies `S-eq:top-vertices`.

They are the theorems of `Core/TopTermBounds.lean`.  The change from the units of the top lattice,
in which the terms are written, to those of the chain, in which the form is, is made here once: it
multiplies the vertices by `L^{-2(n+1)}`.

## Main definitions

* `ZeroCouplingSetting.cosetLevelTransverseCompression`: the compression `P_T A P_T` to the fixed
  transverse space.
* `ZeroCouplingSetting.levelTransverseTermFamily`: the family of a term in the field of the top
  lattice, compressed to the transverse space.
* `ZeroCouplingSetting.levelTransverseTermsFamily`: the sum of the families of the four terms.

## Main statements

* `ZeroCouplingSetting.eventually_hasTopFibreVertexBoundsAlong_levelSplitFormFamily_of_terms`: the
  vertex bounds of the transverse form from the expansion and the bounds of the four terms.

## Implementation notes

The expansion is assumed in the form that the difference of the two sides has the vertex bounds with
the constant `0`: its vertices vanish on the tested fibres.  The completion of the form by the
identity on the longitudinal fields is constant, so it has no vertices.  The bound of the inverse is
in `Core/TopFormInverse.lean`.

## References

* Supplement `S-prop:top-level` (a)–(c), `S-eq:top-split`, `S-eq:top-expansion`,
  `S-eq:top-vertices`.
-/

@[expose] public section

open Filter LinearMap Representation
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop.ZeroCouplingSetting

open _root_.CoreLean.GaugeGroup
open scoped TowerAction

attribute [local instance] AddAction.prodSnd

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}

local notation "lie" => G.lieInput_of_compactSpace
local notation "chartB" P:max n:max => fun m ↦
  ZeroCouplingSetting.towerBondChart P n m (n + 1) le_rfl
local notation "formB" P:max n:max => fun m ↦
  RealForm.piLp (fun _ : Fin 4 × Site (ZeroCouplingSetting.levelSize P n m (n + 1)) ↦
    LieSpace.realForm lie) 2

section Families

variable (P : ZeroCouplingSetting G L)

/-- **The compression `P_T A P_T` to the fixed transverse space `T₀`** of the cosets of the level
`j` (Supplement `S-prop:top-level` (a)), `P_T = 1 - Q(1)` (`cosetLevelRangeProj`). -/
def cosetLevelTransverseCompression {H : Type*} [AddCommGroup H] [Fintype H] (n m : ℕ)
    (θ : H →+ Site ((P.chainScales n m).cellNum (n + 1))) (ψ₀ : AddChar H ℂ) (j : ℕ)
    (A : Module.End ℝ (LieSpace.L2 lie (Fin 4 × Site (P.levelSize n m j)))) :
    Module.End ℝ (LieSpace.L2 lie (Fin 4 × Site (P.levelSize n m j))) :=
  (1 - P.cosetLevelRangeProj n m θ ψ₀ 1 j) ∘ₗ A ∘ₗ (1 - P.cosetLevelRangeProj n m θ ψ₀ 1 j)

/-- **The form of the split is the compression of the transverse form, completed by the range
projection `Q(1)`** (Supplement `S-prop:top-level` (a)): `P_T Δ̃_j P_T + Q(1)`. -/
theorem cosetLevelSplitForm_eq {H : Type*} [AddCommGroup H] [Fintype H] (n m : ℕ)
    (θ : H →+ Site ((P.chainScales n m).cellNum (n + 1))) (ψ₀ : AddChar H ℂ)
    (U : Config N (P.chainScales n m).size) (j : ℕ) :
    P.cosetLevelSplitForm n m θ ψ₀ U j =
      P.cosetLevelTransverseCompression n m θ ψ₀ j (P.cosetLevelTransverseForm n m θ ψ₀ U j) +
        P.cosetLevelRangeProj n m θ ψ₀ 1 j :=
  rfl

/-- **The family of a term of the transverse form** at the label `q`: `B ↦ P_T A(U(B)) P_T` along
the configuration `U(B)` in the Landau gauge (`chainLandauConfig`), for the cosets of the plane wave
of `q`.  The source bounds the terms on transverse fields only: the gauge parameter of the minimiser
is bounded there (`S-lem:gauge-parameter`). -/
abbrev levelTransverseTermFamily (n m : ℕ) (q : Site ((P.chainScales n m).cellNum (n + 1))) (j : ℕ)
    (A : Config N (P.chainScales n m).size →
      Module.End ℝ (LieSpace.L2 lie (Fin 4 × Site (P.levelSize n m j)))) :
    (Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) → LieSpace lie) →
      LieSpace.L2 lie (Fin 4 × Site (P.levelSize n m j)) →L[ℝ]
        LieSpace.L2 lie (Fin 4 × Site (P.levelSize n m j)) :=
  configFamily (P.chainLandauConfig n m) fun U ↦
    P.cosetLevelTransverseCompression n m (AddMonoidHom.id _) (planeWave q) j (A U)

/-- **The four terms of the transverse form of the level `j`** at the label `q`, in the units of the
level (Supplement `S-eq:top-expansion`): the sum of the families of the analytic, the current, the
quadratic and the mixed term. -/
def levelTransverseTermsFamily (n m : ℕ) (q : Site ((P.chainScales n m).cellNum (n + 1))) (j : ℕ)
    (B : Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) → LieSpace lie) :
    LieSpace.L2 lie (Fin 4 × Site (P.levelSize n m j)) →L[ℝ]
      LieSpace.L2 lie (Fin 4 × Site (P.levelSize n m j)) :=
  P.levelTransverseTermFamily n m q j (P.levelAnalyticTerm n m · j) B +
    P.levelTransverseTermFamily n m q j
      (P.cosetLevelCurrentTerm n m (AddMonoidHom.id _) (planeWave q) · j) B +
    P.levelTransverseTermFamily n m q j
      (P.cosetLevelQuadraticTerm n m (AddMonoidHom.id _) (planeWave q) · j) B +
    P.levelTransverseTermFamily n m q j
      (P.cosetLevelMixedTerm n m (AddMonoidHom.id _) (planeWave q) · j) B

/-- **The four terms together are the compression of their sum.** -/
theorem levelTransverseTermsFamily_eq (n m : ℕ)
    (q : Site ((P.chainScales n m).cellNum (n + 1))) (j : ℕ) :
    P.levelTransverseTermsFamily n m q j = P.levelTransverseTermFamily n m q j fun U ↦
      P.levelAnalyticTerm n m U j +
        P.cosetLevelCurrentTerm n m (AddMonoidHom.id _) (planeWave q) U j +
        P.cosetLevelQuadraticTerm n m (AddMonoidHom.id _) (planeWave q) U j +
          P.cosetLevelMixedTerm n m (AddMonoidHom.id _) (planeWave q) U j := by
  funext B
  refine ContinuousLinearMap.ext fun z ↦ ?_
  simp only [levelTransverseTermsFamily, _root_.add_apply, configFamily_apply,
    cosetLevelTransverseCompression, LinearMap.comp_apply, LinearMap.add_apply, map_add]

end Families

section Assembly

variable {P : ZeroCouplingSetting G L} {n m : ℕ}

/-- The family of a term which is analytic along the configurations is `C²`. -/
theorem contDiffAt_levelTransverseTermFamily {j : ℕ}
    {q : Site ((P.chainScales n m).cellNum (n + 1))}
    {A : Config N (P.chainScales n m).size →
      Module.End ℝ (LieSpace.L2 lie (Fin 4 × Site (P.levelSize n m j)))}
    (hA : ∀ f, AnalyticAt ℝ (fun B ↦ A (P.chainLandauConfig n m B) f) 0) :
    ContDiffAt ℝ 2 (P.levelTransverseTermFamily n m q j A) 0 :=
  (analyticAt_configFamily (AnalyticAt.linearMap_comp (fun _ ↦ analyticAt_const)
    (AnalyticAt.linearMap_comp hA fun _ ↦ analyticAt_const))).contDiffAt

/-- **The vertex bounds of the transverse form from those of its terms** (Supplement
`S-prop:top-level` (b), (c)), for one setting and one level: with the constants `C₁`, …, `C₄` of
the four terms in the units of the top lattice, the constant of the form in the units of the chain
is `L^{-2(n+1)} (C₁ + C₂ + C₃ + C₄)`. -/
theorem hasTopFibreVertexBoundsAlong_levelSplitFormFamily_of_terms
    (h1 : ∀ m, P.chainLandauConfig n m 0 = 1)
    (hU : ∀ m, Config.AnalyticFamilyAt (P.chainLandauConfig n m) 0)
    {C₁ C₂ C₃ C₄ : ℝ}
    (hexp : HasTopFibreVertexBoundsAlong atTop (chartB P n) (formB P n)
      (fun m q B ↦ P.levelSplitFormFamily n m q (n + 1) B -
        (((L : ℝ) ^ (n + 1)) ^ 2)⁻¹ • P.levelTransverseTermsFamily n m q (n + 1) B) 0)
    (h₁ : HasTopFibreVertexBoundsAlong atTop (chartB P n) (formB P n)
      (fun m q ↦ P.levelTransverseTermFamily n m q (n + 1)
        (P.levelAnalyticTerm n m · (n + 1))) C₁)
    (h₂ : HasTopFibreVertexBoundsAlong atTop (chartB P n) (formB P n)
      (fun m q ↦ P.levelTransverseTermFamily n m q (n + 1)
        (P.cosetLevelCurrentTerm n m (AddMonoidHom.id _) (planeWave q) · (n + 1))) C₂)
    (h₃ : HasTopFibreVertexBoundsAlong atTop (chartB P n) (formB P n)
      (fun m q ↦ P.levelTransverseTermFamily n m q (n + 1)
        (P.cosetLevelQuadraticTerm n m (AddMonoidHom.id _) (planeWave q) · (n + 1))) C₃)
    (h₄ : HasTopFibreVertexBoundsAlong atTop (chartB P n) (formB P n)
      (fun m q ↦ P.levelTransverseTermFamily n m q (n + 1)
        (P.cosetLevelMixedTerm n m (AddMonoidHom.id _) (planeWave q) · (n + 1))) C₄) :
    HasTopFibreVertexBoundsAlong atTop (chartB P n) (formB P n)
      (fun m q ↦ P.levelSplitFormFamily n m q (n + 1))
        ((((L : ℝ) ^ (n + 1)) ^ 2)⁻¹ * (C₁ + C₂ + C₃ + C₄)) := by
  have ha : (0 : ℝ) < ((L : ℝ) ^ (n + 1)) ^ 2 := pow_pos (P.L_pow_pos _) 2
  have d₁ (m q) : ContDiffAt ℝ 2 (P.levelTransverseTermFamily n m q (n + 1)
      (P.levelAnalyticTerm n m · (n + 1))) 0 :=
    contDiffAt_levelTransverseTermFamily (analyticAt_levelAnalyticTerm_apply (hU m) (h1 m) le_rfl)
  have d₂ (m q) : ContDiffAt ℝ 2 (P.levelTransverseTermFamily n m q (n + 1)
      (P.cosetLevelCurrentTerm n m (AddMonoidHom.id _) (planeWave q) · (n + 1))) 0 :=
    contDiffAt_levelTransverseTermFamily (analyticAt_cosetLevelCurrentTerm_apply _ _ (hU m))
  have d₃ (m q) : ContDiffAt ℝ 2 (P.levelTransverseTermFamily n m q (n + 1)
      (P.cosetLevelQuadraticTerm n m (AddMonoidHom.id _) (planeWave q) · (n + 1))) 0 :=
    contDiffAt_levelTransverseTermFamily
      (analyticAt_cosetLevelQuadraticTerm_apply _ _ (hU m) le_rfl)
  have d₄ (m q) : ContDiffAt ℝ 2 (P.levelTransverseTermFamily n m q (n + 1)
      (P.cosetLevelMixedTerm n m (AddMonoidHom.id _) (planeWave q) · (n + 1))) 0 :=
    contDiffAt_levelTransverseTermFamily
      (analyticAt_cosetLevelMixedTerm_apply _ _ (hU m) (h1 m) le_rfl)
  have d₀ (m q) : ContDiffAt ℝ 2 (P.levelSplitFormFamily n m q (n + 1)) 0 :=
    (analyticAt_configFamily (analyticAt_cosetLevelSplitForm_apply (AddMonoidHom.id _)
      (planeWave q) (hU m) (h1 m) le_rfl)).contDiffAt
  have dT (m q) : ContDiffAt ℝ 2 (P.levelTransverseTermsFamily n m q (n + 1)) 0 := by
    unfold levelTransverseTermsFamily
    refine ContDiffAt.add (ContDiffAt.add (ContDiffAt.add ?_ ?_) ?_) ?_
    · with_reducible exact d₁ m q
    · with_reducible exact d₂ m q
    · with_reducible exact d₃ m q
    · with_reducible exact d₄ m q
  have dS (m q) : ContDiffAt ℝ 2 (fun B ↦ (((L : ℝ) ^ (n + 1)) ^ 2)⁻¹ •
      P.levelTransverseTermsFamily n m q (n + 1) B) 0 :=
    ContDiffAt.const_smul _ (dT m q)
  have hT : HasTopFibreVertexBoundsAlong atTop (chartB P n) (formB P n)
      (fun m q ↦ P.levelTransverseTermsFamily n m q (n + 1)) (C₁ + C₂ + C₃ + C₄) := by
    unfold levelTransverseTermsFamily
    refine .add (.add (.add ?_ ?_ d₁ d₂) ?_ (fun m q ↦ ContDiffAt.add ?_ ?_) d₃) ?_
      (fun m q ↦ ContDiffAt.add (ContDiffAt.add ?_ ?_) ?_) d₄
    · with_reducible exact h₁
    · with_reducible exact h₂
    · with_reducible exact h₃
    · with_reducible exact d₁ m q
    · with_reducible exact d₂ m q
    · with_reducible exact h₄
    · with_reducible exact d₁ m q
    · with_reducible exact d₂ m q
    · with_reducible exact d₃ m q
  have hV := hexp.add (hT.const_smul (((L : ℝ) ^ (n + 1)) ^ 2)⁻¹)
    (fun m q ↦ (d₀ m q).sub (dS m q)) dS
  convert hV using 1
  · funext m q B
    exact (sub_add_cancel _ _).symm
  · rw [abs_of_pos (inv_pos.2 ha), zero_add]

/-- **The vertex bounds of the transverse form of the top level from the expansion and the bounds of
its four terms** (Supplement `S-prop:top-level` (b), (c)): in the regime, with constants which do
not depend on the level,

* `hexp`: the vertices of the form are `L^{-2(n+1)}` times those of the sum of the four terms
  (`S-eq:top-expansion`);
* `h₁`, `h₂`, `h₃`, `h₄`: the analytic, the current, the quadratic and the mixed term satisfy
  `S-eq:top-vertices`.

The hypotheses are the statements of `Core/TopTermBounds.lean`. -/
theorem eventually_hasTopFibreVertexBoundsAlong_levelSplitFormFamily_of_terms
    [ConnectedSpace G.carrier]
    (hexp : ∀ᶠ P : ZeroCouplingSetting G L in ZeroCouplingSetting.regime G L, ∀ n : ℕ,
      HasTopFibreVertexBoundsAlong atTop (chartB P n) (formB P n)
        (fun m q B ↦ P.levelSplitFormFamily n m q (n + 1) B -
          (((L : ℝ) ^ (n + 1)) ^ 2)⁻¹ • P.levelTransverseTermsFamily n m q (n + 1) B) 0)
    (h₁ : ∀ᶠ P in ZeroCouplingSetting.regime G L, ∃ C : ℝ, ∀ n : ℕ,
      HasTopFibreVertexBoundsAlong atTop (chartB P n) (formB P n)
        (fun m q ↦ P.levelTransverseTermFamily n m q (n + 1)
          (P.levelAnalyticTerm n m · (n + 1))) C)
    (h₂ : ∀ᶠ P in ZeroCouplingSetting.regime G L, ∃ C : ℝ, ∀ n : ℕ,
      HasTopFibreVertexBoundsAlong atTop (chartB P n) (formB P n)
        (fun m q ↦ P.levelTransverseTermFamily n m q (n + 1)
          (P.cosetLevelCurrentTerm n m (AddMonoidHom.id _) (planeWave q) · (n + 1))) C)
    (h₃ : ∀ᶠ P in ZeroCouplingSetting.regime G L, ∃ C : ℝ, ∀ n : ℕ,
      HasTopFibreVertexBoundsAlong atTop (chartB P n) (formB P n)
        (fun m q ↦ P.levelTransverseTermFamily n m q (n + 1)
          (P.cosetLevelQuadraticTerm n m (AddMonoidHom.id _) (planeWave q) · (n + 1))) C)
    (h₄ : ∀ᶠ P in ZeroCouplingSetting.regime G L, ∃ C : ℝ, ∀ n : ℕ,
      HasTopFibreVertexBoundsAlong atTop (chartB P n) (formB P n)
        (fun m q ↦ P.levelTransverseTermFamily n m q (n + 1)
          (P.cosetLevelMixedTerm n m (AddMonoidHom.id _) (planeWave q) · (n + 1))) C) :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∃ C : ℝ, ∀ n : ℕ,
      HasTopFibreVertexBoundsAlong atTop (chartB P n) (formB P n)
        (fun m q ↦ P.levelSplitFormFamily n m q (n + 1)) ((((L : ℝ) ^ (n + 1)) ^ 2)⁻¹ * C) := by
  filter_upwards [hexp, h₁, h₂, h₃, h₄, eventually_analyticAt_chainLandauConfig]
    with P hexp h₁ h₂ h₃ h₄ hU
  obtain ⟨C₁, h₁⟩ := h₁
  obtain ⟨C₂, h₂⟩ := h₂
  obtain ⟨C₃, h₃⟩ := h₃
  obtain ⟨C₄, h₄⟩ := h₄
  exact ⟨C₁ + C₂ + C₃ + C₄, fun n ↦ hasTopFibreVertexBoundsAlong_levelSplitFormFamily_of_terms
    (fun m ↦ (hU n m).1) (fun m ↦ (hU n m).2) (hexp n) (h₁ n) (h₂ n) (h₃ n) (h₄ n)⟩

end Assembly

end CoreLean.WilsonLoop.ZeroCouplingSetting
