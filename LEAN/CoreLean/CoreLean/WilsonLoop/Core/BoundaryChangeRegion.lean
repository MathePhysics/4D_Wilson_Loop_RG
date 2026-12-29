module

public import CoreLean.WilsonLoop.Core.BoundaryChangeProp

/-!
# The change of variables per region `Λ_{n+1}` — `def:step-operation`, `prop:boundary-change`(iii)

The Core (`Continuum Limit Drafts/BALABAN_CORE.tex`, `def:step-operation` and the remark after it)
forms the terms of the new density from a term of `eq:step-identity` in three moves:

1. it inserts `1 = Σ_Λ 𝟏_Λ` over the unions `Λ` of cubes of `𝗋_{n+1}`, where `𝟏_Λ(A)` is one if
   the region `Λ_{n+1}` of `def:step-regions`(vi) formed with the fluctuation `A` is `Λ`;
2. in each summand it changes variables by the map `Ψ_{n+1}` of `def:boundary-field`(iv), which
   reads `Λ_{n+1}` through the new label (the set `𝖸 = (Λ_n ∩ Ω₁^∼) \ Λ_{n+1}` of the
   boundary field), so that the summand of `Λ` is changed by the `Ψ_{n+1}` of `Λ`;
3. it moves `𝟏_Λ` from `A = Ψ_{n+1}(A')` to `A'` by `prop:boundary-change`(iii).

This file builds the layer of one region `Λ`.

* **The choice of a region.**  The label of a step, hence every object of the change of variables,
  reads the failing bonds of a choice only through `Λ_{n+1}` (`Label.step_setFail` and the
  congruences `HistoryTests.stepChange_setFail`, ...).  `Label.StepChoice.ofCascade Ω R Λ` is the
  choice with the region `Ω_{n+1} = Ω`, the set `𝖱 = R ∩ Ω^{∼-1}_{n+1}` (which is `R` for
  `R ⊆ Ω^{∼-1}_{n+1}`), and failing bonds whose region is `Λ` whenever some are
  (`Label.StepChoice.newΛ_ofCascade`); it is a function of `(Ω_{n+1}, 𝖱, Λ)`, and the label of its
  step is that of every choice with the region `Ω`, the set `𝖱` and `Λ_{n+1} = Λ`
  (`Label.step_ofCascade`), so that "the `Ψ_{n+1}` of `Λ`" is the change of variables of the step
  of `ofCascade Ω R Λ`.
* **The integral of a region.**  `HistoryTests.BoundaryChangeStep.regionChangeIntegral` is the
  right side of `eq:boundary-change-identity` with the factor `𝟏_Λ(A')`, and
  `BoundaryChangeConstants.Holds.integral_regionIndicator_smul_eq` is
  `eq:boundary-change-identity` at `𝟏_Λ F`, with `𝟏_Λ` moved to `A'`.

The next step (the terms of the step summed over `Λ`, `Core/StepTermSum.lean`) takes these at
the choice `ofCascade Ω R Λ` for every `Λ`; the new terms of a density (`Core/StepTermIndex.lean`)
are indexed by the `Λ` which some failing bonds give.

## Main definitions

* `CoreLean.WilsonLoop.CubeSystem.cascadeRegions`: the regions `Λ_{n+1}` which the cascade gives
  for some set of failing bonds.
* `CoreLean.WilsonLoop.Label.StepChoice.setFail`: a choice with other failing bonds.
* `CoreLean.WilsonLoop.Label.StepChoice.ofCascade`: the choice with the region `Ω_{n+1}`, the set
  `𝖱 = R ∩ Ω^{∼-1}_{n+1}` and the region `Λ_{n+1} = Λ`.
* `CoreLean.WilsonLoop.HistoryTests.BoundaryChangeStep.regionChangeIntegral`: the term of
  `eq:step-operation` before the split into inner and outer variables, the integral of
  `regionChangeIntegrand`, whose weight `𝟏_Λ χ^{(n)}(X) χ^{(n)c}(R) χ'^{loc}_n(S_{n+1})` is
  `regionChangeWeight` (measurable, with values in `[0, 1]`).

## Main statements

* `CoreLean.WilsonLoop.CubeSystem.regionIndicator_ne_zero_iff`,
  `CubeSystem.regionIndicator_eq_zero_of_notMem_cascadeRegions`: `𝟏_Λ ≠ 0` exactly where the region
  is `Λ`, and `𝟏_Λ ≡ 0` for a `Λ` which is not a region of the cascade, in particular
  (`CubeSystem.notMem_cascadeRegions_of_not_subset`) for a `Λ` outside the start
  `Ω^{∼-2}_{n+1} \ 𝖱'^∼` of the cascade;
  `CubeSystem.subset_cascadeStart_of_regionIndicator_ne_zero`.
* `CoreLean.WilsonLoop.Label.step_congr`: the label of a step is determined by `Ω_{n+1}`,
  `Λ_{n+1}` and `S_{n+1}`; `Label.step_setFail`: it reads the failing bonds only through
  `Λ_{n+1}`; `Label.step_ofCascade`.
* `CoreLean.WilsonLoop.Label.StepChoice.newΛ_ofCascade`,
  `StepChoice.newΛ_ofCascade_of_regionIndicator_ne_zero`: `Λ_{n+1}` of `ofCascade Ω R Λ` is `Λ`
  where `𝟏_Λ ≢ 0`; `StepChoice.newΛ_ofCascade_eq_iff`: it is `Λ` exactly for the regions `Λ` of the
  cascade; `StepChoice.newΛ_ofCascade_self`: it is `Λ_{n+1}` of a choice `σ` at the region,
  the set `𝖱` and `Λ_{n+1}` of `σ`.
* `CoreLean.WilsonLoop.HistoryTests.stepMinimiser_eq_of_region_eq`,
  `HistoryTests.stepBoundaryChangeField_setFail`, `HistoryTests.stepLocalisedField_setFail`,
  `HistoryTests.stepChange_setFail`, `HistoryTests.stepPreDomain_setFail`: the objects of the
  change of variables at choices with the same `Λ_{n+1}`.
* `HistoryTests.BoundaryChangeStep.regionChangeIntegral_eq_zero_of_notMem_cascadeRegions`: the
  integral of a union `Λ` which is not a region of the cascade vanishes.
* `CoreLean.WilsonLoop.BoundaryChangeConstants.Holds.changeIntegral_regionIndicator_smul`,
  `Holds.integral_regionIndicator_smul_eq`: `eq:boundary-change-identity` with `𝟏_Λ`.

## Implementation notes

* **The thresholds.**  The tests of the fluctuation take a threshold `t ≤ ϑ_n` (the Core: `ϑ_n`)
  and the region `Λ_{n+1}` a threshold `t' ≤ ϑ_n` (the Core: `ϑ_n/K_m` with `K_m ≥ 1`, whose
  value is not formalised).  The statements hold for every such `t'`, which is more general.
* **No measurability.**  The identities need no measurability of `F` or of `𝟏_Λ`: the change of
  variables `IsDiffeomorphOn.integral_smul_eq_setIntegral` needs none.  The exchange of `Σ_Λ` with
  the integral, which needs integrability, is not made here.
* **The place of `cascadeRegions`.**  `CubeSystem.cascadeRegions` belongs next to
  `CubeSystem.cascadeRegion` in `Core/StepRegions.lean`; it is kept here, with the indicators and
  the choices which read it, because of the downstream count of that file.

## References

* Core, `def:step-operation` and the remark after it, `prop:boundary-change`(iii),
  `eq:boundary-change-identity`, `def:step-regions`(vi), `lem:region-cascade`(iii), (iv), the proof
  of `lem:step-term` ("The change of variables").
-/

@[expose] public section

open Finset MeasureTheory

open scoped ENNReal

noncomputable section

namespace CoreLean

namespace WilsonLoop

open Cubes CubeGrid GaugeGroup GaugeGroup.LieSpace

variable {N : ℕ}

/-! ### The regions of the cascade and the indicator of a region -/

namespace CubeSystem

section CascadeRegions

variable (C : CubeSystem) {ord : ℕ} (hk : ord < C.k) (Ω : Finset (C.r (ord + 1) hk).Idx)
  (R : Finset (C.s (ord + 1) hk).Idx)

/-- **The regions `Λ_{n+1}` of the cascade** (Core, `def:step-regions`(vi)) for a region
`Ω = Ω_{n+1}` and a set `𝖱 = R`: its final values `cascadeRegion C hk Ω R F`.  The values are taken
over all the sets `F` of bonds of `T^{(n)}`, not only those which are the failing bonds of a field.
Nothing is lost by this: a region which the failing bonds of no field give has the indicator
`𝟏_Λ ≡ 0` (`regionIndicator_eq_zero_iff`). -/
def cascadeRegions : Finset (Finset (C.r (ord + 1) hk).Idx) :=
  univ.image (C.cascadeRegion hk Ω R)

variable {C hk Ω R}

/-- A union `Λ` is a region of the cascade iff some set of failing bonds gives it. -/
theorem mem_cascadeRegions {Λ : Finset (C.r (ord + 1) hk).Idx} :
    Λ ∈ C.cascadeRegions hk Ω R ↔ ∃ F, C.cascadeRegion hk Ω R F = Λ := by
  simp [cascadeRegions]

/-- The final value of the cascade for a set of failing bonds is one of its regions. -/
theorem cascadeRegion_mem_cascadeRegions (F : Finset (Fin 4 × Site (C.cellNum ord))) :
    C.cascadeRegion hk Ω R F ∈ C.cascadeRegions hk Ω R :=
  mem_cascadeRegions.2 ⟨F, rfl⟩

/-- **The regions of the cascade lie in its start** `Ω^{∼-2}_{n+1} \ 𝖱'^∼`
(`cascadeRegion_subset_cascadeStart`). -/
theorem cascadeRegions_subset_powerset :
    C.cascadeRegions hk Ω R ⊆ (C.cascadeStart hk Ω R).powerset :=
  image_subset_iff.2 fun _ _ ↦ mem_powerset.2 cascadeRegion_subset_cascadeStart

/-- A union outside the start of the cascade is not a region of the cascade. -/
theorem notMem_cascadeRegions_of_not_subset {Λ : Finset (C.r (ord + 1) hk).Idx}
    (h : ¬Λ ⊆ C.cascadeStart hk Ω R) : Λ ∉ C.cascadeRegions hk Ω R :=
  fun hΛ ↦ h (mem_powerset.1 (cascadeRegions_subset_powerset hΛ))

end CascadeRegions

variable {C : CubeSystem} {ord : ℕ} {hk : ord < C.k} {Ω : Finset (C.r (ord + 1) hk).Idx}
  {R : Finset (C.s (ord + 1) hk).Idx} {t : ℝ≥0∞} {Λ : Finset (C.r (ord + 1) hk).Idx}
  {a : Fin 4 × Site (C.cellNum ord) → ℝ≥0∞}

/-- `𝟏_Λ(a) ≠ 0` exactly where the region of `def:step-regions`(vi) formed with `a` is `Λ`. -/
theorem regionIndicator_ne_zero_iff :
    C.regionIndicator hk Ω R t Λ a ≠ 0 ↔ C.cascadeRegion hk Ω R (failingBonds a t) = Λ := by
  unfold regionIndicator
  split_ifs with h <;> simp [h]

/-- `𝟏_Λ(a) = 0` exactly where the region formed with `a` is not `Λ`.  So `𝟏_Λ` vanishes at every
field for a union `Λ` which the failing bonds of no field give. -/
theorem regionIndicator_eq_zero_iff :
    C.regionIndicator hk Ω R t Λ a = 0 ↔ C.cascadeRegion hk Ω R (failingBonds a t) ≠ Λ :=
  not_iff_not.1 (regionIndicator_ne_zero_iff.trans not_not.symm)

/-- **`𝟏_Λ ≡ 0` for a union `Λ` which is not a region of the cascade** (Core, the remark after
`def:step-operation`): the sum `1 = Σ_Λ 𝟏_Λ` runs in effect over the regions of the cascade. -/
theorem regionIndicator_eq_zero_of_notMem_cascadeRegions
    (h : Λ ∉ C.cascadeRegions hk Ω R) : C.regionIndicator hk Ω R t Λ a = 0 :=
  not_not.1 fun h' ↦ h (mem_cascadeRegions.2 ⟨_, regionIndicator_ne_zero_iff.1 h'⟩)

/-- **`𝟏_Λ ≠ 0` only for a union `Λ` in the start `Ω^{∼-2}_{n+1} \ 𝖱'^∼` of the cascade**, which
contains every value of the cascade (`cascadeRegion_subset_cascadeStart`). -/
theorem subset_cascadeStart_of_regionIndicator_ne_zero (h : C.regionIndicator hk Ω R t Λ a ≠ 0) :
    Λ ⊆ C.cascadeStart hk Ω R :=
  regionIndicator_ne_zero_iff.1 h ▸ cascadeRegion_subset_cascadeStart

/-- **`𝟏_Λ ≡ 0` for a region `Λ` which no set of failing bonds gives** (Core, the remark after
`def:step-operation`): the sum `1 = Σ_Λ 𝟏_Λ` runs in effect over the regions of the cascade. -/
theorem regionIndicator_eq_zero_of_not_exists
    (h : ¬∃ F, C.cascadeRegion hk Ω R F = Λ) : C.regionIndicator hk Ω R t Λ a = 0 :=
  not_not.1 fun h' ↦ h ⟨_, regionIndicator_ne_zero_iff.1 h'⟩

/-- **`𝟏_Λ ≡ 0` for a union `Λ` outside the start `Ω^{∼-2}_{n+1} \ 𝖱'^∼` of the cascade**: no
failing bonds give it. -/
theorem regionIndicator_eq_zero_of_not_subset (hΛ : ¬Λ ⊆ C.cascadeStart hk Ω R) :
    C.regionIndicator hk Ω R t Λ a = 0 :=
  regionIndicator_eq_zero_of_not_exists fun ⟨_, hF⟩ ↦ hΛ (hF ▸ cascadeRegion_subset_cascadeStart)

theorem regionIndicator_nonneg : 0 ≤ C.regionIndicator hk Ω R t Λ a := by
  unfold regionIndicator
  split_ifs <;> norm_num

theorem regionIndicator_le_one : C.regionIndicator hk Ω R t Λ a ≤ 1 := by
  unfold regionIndicator
  split_ifs <;> norm_num

theorem norm_regionIndicator_le_one : ‖C.regionIndicator hk Ω R t Λ a‖ ≤ 1 := by
  rw [Real.norm_of_nonneg regionIndicator_nonneg]
  exact regionIndicator_le_one

end CubeSystem

/-! ### Choices with other failing bonds -/

namespace Label

variable {C : CubeSystem} {ord : ℕ} {ℓ : Label C ord} {hk : ord < C.k}

namespace StepChoice

variable (σ : ℓ.StepChoice hk) (F : Finset (Fin 4 × Site (C.cellNum ord)))

/-- **A choice of a step with other failing bonds**: the set `F` in the place of the failing
bonds of `σ`.  The region `Ω_{n+1}`, the set `𝖱` and `S_{n+1}` are those of `σ` (by `rfl`), and
the region `Λ_{n+1}` is the cascade read with `F` (`newΛ_setFail`). -/
def setFail : ℓ.StepChoice hk :=
  { σ with fail := F }

@[simp] theorem region_setFail : (σ.setFail F).region = σ.region := rfl

@[simp] theorem setFail_R : (σ.setFail F).R = σ.R := rfl

@[simp] theorem setFail_fail : (σ.setFail F).fail = F := rfl

@[simp] theorem newS_setFail : (σ.setFail F).newS = σ.newS := rfl

theorem newΛ_setFail : (σ.setFail F).newΛ = C.cascadeRegion hk σ.region σ.R F :=
  rfl

theorem setR_setFail (R : Finset (C.s (ord + 1) hk).Idx) :
    (σ.setFail F).setR R = (σ.setR R).setFail F :=
  rfl

@[simp] theorem setFail_self : σ.setFail σ.fail = σ := rfl

@[simp] theorem setFail_setFail (F' : Finset (Fin 4 × Site (C.cellNum ord))) :
    (σ.setFail F).setFail F' = σ.setFail F' :=
  rfl

/-- A choice with the region and the set `𝖱` of `σ` is `σ` with its failing bonds. -/
theorem eq_setFail {τ : ℓ.StepChoice hk} (hΩ : τ.region = σ.region) (hR : τ.R = σ.R) :
    τ = σ.setFail τ.fail :=
  StepChoice.ext hΩ hR rfl

end StepChoice

/-- **The label of a step is determined by `Ω_{n+1}`, `Λ_{n+1}` and `S_{n+1}`** (Core, the remark
after `def:step-regions`: the step extends the label by these three sets and keeps its relic
regions): two choices with the same region, the same `Λ_{n+1}` and the same `S_{n+1}` form the same
label. -/
theorem step_congr {σ τ : ℓ.StepChoice hk} (hLR : 27 < 8 * C.L * C.R (ord + 1))
    (hΩ : σ.region = τ.region) (hΛ : σ.newΛ = τ.newΛ) (hS : σ.newS = τ.newS) :
    ℓ.step σ hLR = ℓ.step τ hLR := by
  apply Label.ext <;> simp only [step, hΩ, hΛ, hS]

/-- **The label of a step reads the failing bonds only through `Λ_{n+1}`** (`step_congr`): two
choices which differ in their failing bonds and give the same region `Λ_{n+1}` form the same
label. -/
theorem step_setFail {σ : ℓ.StepChoice hk} {F : Finset (Fin 4 × Site (C.cellNum ord))}
    (hLR : 27 < 8 * C.L * C.R (ord + 1)) (h : (σ.setFail F).newΛ = σ.newΛ) :
    ℓ.step (σ.setFail F) hLR = ℓ.step σ hLR :=
  step_congr hLR rfl h rfl

namespace StepChoice

variable (Ω : ℓ.newRegions hk) (R : Finset (C.s (ord + 1) hk).Idx)
  (Λ : Finset (C.r (ord + 1) hk).Idx)

/-- **The choice of the term `(Ω_{n+1}, 𝖱, Λ_{n+1})` of a step** (Core, `def:step-operation`: "fix
`Ω_{n+1}` and `𝖱`, ... and a union `Λ_{n+1}` of cubes of `𝗋_{n+1}`"): the choice with the region
`Ω`, the set `𝖱 = R ∩ Ω^{∼-1}` (which is `R` for `R ⊆ Ω^{∼-1}`, `ofCascade_R_of_subset`) and
failing bonds chosen (`Classical.epsilon`) among those whose cascade gives `Λ`.  If there are such
bonds, in particular wherever `𝟏_Λ ≢ 0`, its region `Λ_{n+1}` is `Λ` (`newΛ_ofCascade`,
`newΛ_ofCascade_of_regionIndicator_ne_zero`), and its label is that of every choice with the region
`Ω`, the set `𝖱` and `Λ_{n+1} = Λ` (`Label.step_ofCascade`), so that "the `Ψ_{n+1}` of `Λ`" is the
change of variables of the step of `ofCascade Ω R Λ`.  If there are none, the failing bonds are
arbitrary and the region need not be `Λ`; then `𝟏_Λ ≡ 0`, and the new terms of a step are not
indexed by such a `Λ` (`Label.StepTermIndex`). -/
def ofCascade : ℓ.StepChoice hk :=
  ⟨Ω, R ∩ C.innerCubes hk Ω, inter_subset_right,
    Classical.epsilon fun F ↦ C.cascadeRegion hk Ω (R ∩ C.innerCubes hk Ω) F = Λ⟩

/- The projection lemmas are written by hand: those of `@[simps]` are `@[backward_defeq]` in this
toolchain, so that `dsimp` does not use them, and the region of `ofCascade` has to be rewritten
by `dsimp` in the types which depend on it. -/
@[simp] theorem ofCascade_region : (ofCascade Ω R Λ).region = Ω := rfl

@[simp] theorem ofCascade_R : (ofCascade Ω R Λ).R = R ∩ C.innerCubes hk Ω := rfl

variable {Ω R Λ}

/-- For a set `R` of cubes of `Ω^{∼-1}_{n+1}` the set `𝖱` of `ofCascade Ω R Λ` is `R`. -/
theorem ofCascade_R_of_subset (hR : R ⊆ C.innerCubes hk Ω) : (ofCascade Ω R Λ).R = R :=
  inter_eq_left.2 hR

/-- **`Λ_{n+1}` of `ofCascade Ω R Λ` is `Λ`** for a region `Λ` of the cascade of `Ω` and
`𝖱 = R ∩ Ω^{∼-1}_{n+1}`: some failing bonds give it. -/
theorem newΛ_ofCascade (h : Λ ∈ C.cascadeRegions hk Ω (R ∩ C.innerCubes hk Ω)) :
    (ofCascade Ω R Λ).newΛ = Λ :=
  Classical.epsilon_spec (CubeSystem.mem_cascadeRegions.1 h)

/-- **`Λ_{n+1}` of `ofCascade Ω R Λ` is `Λ` wherever `𝟏_Λ ≠ 0`** (Core, `def:step-operation`): the
term of `Λ` is changed by the map `Ψ_{n+1}` of `Λ`. -/
theorem newΛ_ofCascade_of_regionIndicator_ne_zero {t : ℝ≥0∞}
    {a : Fin 4 × Site (C.cellNum ord) → ℝ≥0∞}
    (h : C.regionIndicator hk Ω (R ∩ C.innerCubes hk Ω) t Λ a ≠ 0) :
    (ofCascade Ω R Λ).newΛ = Λ :=
  newΛ_ofCascade (CubeSystem.mem_cascadeRegions.2 ⟨_, CubeSystem.regionIndicator_ne_zero_iff.1 h⟩)

/-- `newΛ_ofCascade_of_regionIndicator_ne_zero` with the indicator at a set `R` of cubes of
`Ω^{∼-1}_{n+1}`, the form in which a term of `eq:step-identity` carries it. -/
theorem newΛ_ofCascade_of_subset_of_regionIndicator_ne_zero (hR : R ⊆ C.innerCubes hk Ω)
    {t : ℝ≥0∞} {a : Fin 4 × Site (C.cellNum ord) → ℝ≥0∞}
    (h : C.regionIndicator hk Ω R t Λ a ≠ 0) :
    (ofCascade Ω R Λ).newΛ = Λ :=
  newΛ_ofCascade_of_regionIndicator_ne_zero (by rwa [inter_eq_left.2 hR])

/-- **The region `Λ_{n+1}` of a choice is a region of the cascade** of its `Ω_{n+1}` and `𝖱`: its
failing bonds give it. -/
theorem newΛ_mem_cascadeRegions (σ : ℓ.StepChoice hk) :
    σ.newΛ ∈ C.cascadeRegions hk σ.region σ.R :=
  CubeSystem.cascadeRegion_mem_cascadeRegions σ.fail

/-- **`Λ_{n+1}` of the choice `ofCascade` of the region, a set `R` with `𝖱 = R ∩ Ω^{∼-1}_{n+1}` and
`Λ_{n+1}` of a choice `σ` is `Λ_{n+1}` of `σ`**: the failing bonds of `σ` give it. -/
theorem newΛ_ofCascade_self {σ : ℓ.StepChoice hk} (hR : σ.R = R ∩ C.innerCubes hk σ.region) :
    (ofCascade σ.region R σ.newΛ).newΛ = σ.newΛ :=
  newΛ_ofCascade (hR ▸ newΛ_mem_cascadeRegions σ)

/-- **`Λ_{n+1}` of `ofCascade Ω R Λ` is `Λ` exactly for the regions `Λ` of the cascade** of `Ω` and
`𝖱 = R ∩ Ω^{∼-1}_{n+1}`. -/
theorem newΛ_ofCascade_eq_iff :
    (ofCascade Ω R Λ).newΛ = Λ ↔ Λ ∈ C.cascadeRegions hk Ω (R ∩ C.innerCubes hk Ω) := by
  refine ⟨fun h ↦ ?_, newΛ_ofCascade⟩
  have h' := newΛ_mem_cascadeRegions (ofCascade Ω R Λ)
  rwa [h] at h'

/-- **`Λ_{n+1}` of `ofCascade Ω R Λ` is `Λ`** for a set `R` of cubes of `Ω^{∼-1}_{n+1}` and a region
`Λ` of the cascade of `Ω` and `R`: the form in which the indices of the new terms carry them
(`Label.StepTermIndex`). -/
@[simp]
theorem newΛ_ofCascade_of_mem_cascadeRegions (hR : R ⊆ ℓ.regionInnerCubes Ω)
    (hΛ : Λ ∈ C.cascadeRegions hk Ω R) : (ofCascade Ω R Λ).newΛ = Λ :=
  newΛ_ofCascade (by rwa [inter_eq_left.2 hR])

end StepChoice

/-- **The label of the step of `ofCascade Ω R Λ` is that of every choice with the region `Ω`, the
set `𝖱 = R ∩ Ω^{∼-1}_{n+1}` and `Λ_{n+1} = Λ`** (Core, `def:step-operation`): the label, hence
the change of variables `Ψ_{n+1}` of `def:boundary-field`(iv), is determined by
`(Ω_{n+1}, 𝖱, Λ_{n+1})`. -/
theorem step_ofCascade {τ : ℓ.StepChoice hk} {Ω : ℓ.newRegions hk}
    {R : Finset (C.s (ord + 1) hk).Idx} {Λ : Finset (C.r (ord + 1) hk).Idx}
    (hLR : 27 < 8 * C.L * C.R (ord + 1)) (hΩ : τ.region = Ω)
    (hR : τ.R = R ∩ C.innerCubes hk Ω) (hΛ : τ.newΛ = Λ) :
    ℓ.step (StepChoice.ofCascade Ω R Λ) hLR = ℓ.step τ hLR := by
  subst hΩ hΛ
  refine step_congr hLR rfl (StepChoice.newΛ_ofCascade_self hR) ?_
  simp only [StepChoice.newS, StepChoice.ofCascade_region, StepChoice.ofCascade_R, hR]

end Label

/-! ### The objects of the change of variables at choices with the same `Λ_{n+1}` -/

namespace HistoryTests

variable {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem} (H : HistoryTests C G)
  (P : BoundaryParams C G) {n : ℕ} (ℓ : Label C n) {hk : n < C.k}
  (hLR : 27 < 8 * C.L * C.R (n + 1)) (W : Finset (Site C.size)) (V : Data G C.toScales)
  (Vn : GField G (C.cellNum n))

/-- **The minimal configuration `U_{n+1}` of a step reads the choice through its region**: the
sequence of the new label is that of the region (`Label.toDomainSeq_step_eq_of_region_eq`). -/
theorem stepMinimiser_eq_of_region_eq {σ τ : ℓ.StepChoice hk} (h : σ.region = τ.region) :
    H.stepMinimiser ℓ σ hLR W V Vn = H.stepMinimiser ℓ τ hLR W V Vn := by
  unfold stepMinimiser
  rw [Label.toDomainSeq_step_eq_of_region_eq h]

@[simp]
theorem stepMinimiser_setFail (σ : ℓ.StepChoice hk) (F : Finset (Fin 4 × Site (C.cellNum n))) :
    H.stepMinimiser ℓ (σ.setFail F) hLR W V Vn = H.stepMinimiser ℓ σ hLR W V Vn :=
  H.stepMinimiser_eq_of_region_eq ℓ hLR W V Vn (σ.region_setFail F)

variable {H P ℓ hLR W V Vn} {σ : ℓ.StepChoice hk} {F : Finset (Fin 4 × Site (C.cellNum n))}
  (h : (σ.setFail F).newΛ = σ.newΛ)
include h

/-- **The boundary field `𝐇^{(n)}` at choices with the same `Λ_{n+1}`** (`Label.step_setFail`). -/
theorem stepBoundaryChangeField_setFail :
    H.stepBoundaryChangeField P ℓ (σ.setFail F) hLR W V Vn =
      H.stepBoundaryChangeField P ℓ σ hLR W V Vn := by
  unfold stepBoundaryChangeField
  rw [stepMinimiser_setFail, Label.step_setFail hLR h]

/-- **The field `V^{(n)}_𝖸` at choices with the same `Λ_{n+1}`** (`Label.step_setFail`). -/
theorem stepLocalisedField_setFail :
    H.stepLocalisedField P ℓ (σ.setFail F) hLR W V Vn = H.stepLocalisedField P ℓ σ hLR W V Vn := by
  unfold stepLocalisedField
  rw [stepMinimiser_setFail, Label.step_setFail hLR h]

/-- **The change of variables `Ψ_{n+1}` at choices with the same `Λ_{n+1}`**: it is determined by
`(Ω_{n+1}, 𝖱, Λ_{n+1})`. -/
theorem stepChange_setFail (g : ℝ) :
    H.stepChange P ℓ (σ.setFail F) hLR W V Vn g = H.stepChange P ℓ σ hLR W V Vn g := by
  unfold stepChange
  rw [stepBoundaryChangeField_setFail h, Label.step_setFail hLR h]
  rfl

/-- **The set `𝒜'` at choices with the same `Λ_{n+1}`.** -/
theorem stepPreDomain_setFail (g : ℝ) :
    H.stepPreDomain P ℓ (σ.setFail F) hLR W V Vn g = H.stepPreDomain P ℓ σ hLR W V Vn g := by
  unfold stepPreDomain
  rw [stepBoundaryChangeField_setFail h, Label.step_setFail hLR h]
  rfl

end HistoryTests

/-! ### The integral of a region -/

namespace HistoryTests.BoundaryChangeStep

variable {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem} {H : HistoryTests C G}
  {eM₁ R₂ : ℕ}
  {n : ℕ} {ℓ : Label C n} {hk : n < C.k} {σ : ℓ.StepChoice hk} (S : H.BoundaryChangeStep eM₁ R₂ σ)
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **The weight of a region `Λ`** at a field `A` on the bonds of `T^{(n)}` (Core,
`def:step-operation`): `𝟏_Λ(A) χ^{(n)}_t(X)(A) χ^{(n)c}_t(R)(A) χ'^{loc}_n(S_{n+1})(A)`, for
thresholds `t` of the tests and `t'` of the region and sets `X`, `R` of cubes of `Ω^{∼-1}_{n+1}`.
The integral of the region reads it at `A = A'` on the bonds of the step
(`regionChangeIntegrand`). -/
def regionChangeWeight (t t' : ℝ≥0∞) (X R : Finset (C.s (n + 1) hk).Idx)
    (Λ : Finset (C.r (n + 1) hk).Idx) (A : Fin 4 × Site (C.cellNum n) → LieSpace S.P.hG) :
    ℝ :=
  C.regionIndicator hk σ.region R t' Λ (fluctMagnitude S.g A) *
    (fluctPassProduct hk t (fluctMagnitude S.g A) X *
      fluctFailProduct hk t (fluctMagnitude S.g A) R *
      localDeviationProduct hk H.κs (H.ϑ n) S.g A S.localisedField S.referenceField
        S.testCubes)

/-- The weight of a region is a Borel function of the field. -/
theorem measurable_regionChangeWeight (t t' : ℝ≥0∞) (X R : Finset (C.s (n + 1) hk).Idx)
    (Λ : Finset (C.r (n + 1) hk).Idx) : Measurable (S.regionChangeWeight t t' X R Λ) := by
  have ha (b : Fin 4 × Site (C.cellNum n)) :
      Measurable fun A : Fin 4 × Site (C.cellNum n) → LieSpace S.P.hG ↦ fluctMagnitude S.g A b :=
    (continuous_fluctMagnitude_apply S.g b).measurable
  exact (CubeSystem.measurable_regionIndicator _ R ha t' Λ).mul
    (((measurable_fluctPassProduct ha t X).mul (measurable_fluctFailProduct ha t R)).mul
      (measurable_localDeviationProduct (H.ϑ n) S.g measurable_pi_apply measurable_const
        measurable_const _))

/-- The weight of a region takes its values in `[0, 1]`. -/
theorem regionChangeWeight_mem_Icc (t t' : ℝ≥0∞) (X R : Finset (C.s (n + 1) hk).Idx)
    (Λ : Finset (C.r (n + 1) hk).Idx) (A : Fin 4 × Site (C.cellNum n) → LieSpace S.P.hG) :
    S.regionChangeWeight t t' X R Λ A ∈ Set.Icc 0 1 :=
  unitInterval.mul_mem ⟨CubeSystem.regionIndicator_nonneg, CubeSystem.regionIndicator_le_one⟩
    (unitInterval.mul_mem
      (unitInterval.mul_mem (fluctPassProduct_mem_Icc ..) (fluctFailProduct_mem_Icc ..))
      (softProduct_mem_Icc ..))

/-- **The integrand of the term of a region** (`regionChangeIntegral`):
`|det DΨ_{n+1}(A')| 𝟏_Λ(A') χ^{(n)}(X)(A') χ^{(n)c}(R)(A') χ'^{loc}_n(S_{n+1})(A')
F(Ψ_{n+1}(A'))`, the weight `regionChangeWeight` read at `A'`. -/
def regionChangeIntegrand (t t' : ℝ≥0∞) (X R : Finset (C.s (n + 1) hk).Idx)
    (Λ : Finset (C.r (n + 1) hk).Idx) (F : (S.unitBonds → LieSpace S.P.hG) → E)
    (A' : S.unitBonds → LieSpace S.P.hG) : E :=
  |(fderiv ℝ S.change A').det| • S.regionChangeWeight t t' X R Λ (S.fluct A') • F (S.change A')

/-- **The term of a region `Λ` after the change of variables** (Core, `def:step-operation`, before
the split into inner and outer variables): for thresholds `t` of the tests and `t'` of the region,
sets `X`, `R` of cubes of `Ω^{∼-1}_{n+1}`, a union `Λ` of cubes of `𝗋_{n+1}` and a function `F` of
the fluctuation,
`∫_{𝒜'} 𝟏_Λ(A') χ^{(n)}(X) χ^{(n)c}(R) χ'^{loc}_n(S_{n+1}) F(Ψ_{n+1}(A')) |det DΨ_{n+1}(A')| dA'`,
with `𝟏_Λ`, the characteristic functions of the fluctuation and `χ'^{loc}_n` read at `A'` and `F`
at `Ψ_{n+1}(A')`: the right side of `eq:boundary-change-identity` (`changeIntegral`) with the
factor `𝟏_Λ(A')`.

At the step of `ofCascade Ω R Λ` (`Label.StepChoice.ofCascade`), with `X = Ω^{∼-1}_{n+1} \ 𝖱` and
the other factors of a term of `eq:step-identity` in `F`, it is the term of `(Ω_{n+1}, 𝖱, Λ)` in
the form which the proof of `lem:step-term` reaches after "The change of variables".  It is not
yet `eq:step-operation` itself, and it claims nothing about the following, which come later: the
split of `χ^{(n)}(Ω^{∼-1}_{n+1} \ 𝖱)` into the factors of the cubes in and outside `Λ`; the
Gaussian weight of the outer field (the integrand keeps `e^{-g⁻² 𝐆}` and the Jacobian ratio of
`thm:step-identity` in `F`); `𝟏_reg`; and the split of `z^{(n)}` into `z^{(n)}_in z^{(n)}_out`. -/
def regionChangeIntegral (t t' : ℝ≥0∞) (X R : Finset (C.s (n + 1) hk).Idx)
    (Λ : Finset (C.r (n + 1) hk).Idx) (F : (S.unitBonds → LieSpace S.P.hG) → E) : E :=
  ∫ A' in S.preDomain, S.regionChangeIntegrand t t' X R Λ F A'

/-- The integral of a region vanishes at the function `F = 0`. -/
@[simp]
theorem regionChangeIntegral_zero (t t' : ℝ≥0∞) (X R : Finset (C.s (n + 1) hk).Idx)
    (Λ : Finset (C.r (n + 1) hk).Idx) :
    S.regionChangeIntegral t t' X R Λ (0 : (S.unitBonds → LieSpace S.P.hG) → E) = 0 := by
  simp [regionChangeIntegral, regionChangeIntegrand]

/-- **The integral of a region `Λ` which no failing bonds give vanishes**: its indicator is zero
(`CubeSystem.regionIndicator_eq_zero_of_not_exists`). -/
theorem regionChangeIntegral_eq_zero_of_not_exists {R : Finset (C.s (n + 1) hk).Idx}
    {Λ : Finset (C.r (n + 1) hk).Idx}
    (h : ¬∃ F, C.cascadeRegion hk σ.region R F = Λ) (t t' : ℝ≥0∞)
    (X : Finset (C.s (n + 1) hk).Idx) (F : (S.unitBonds → LieSpace S.P.hG) → E) :
    S.regionChangeIntegral t t' X R Λ F = 0 := by
  simp [regionChangeIntegral, regionChangeIntegrand, regionChangeWeight,
    CubeSystem.regionIndicator_eq_zero_of_not_exists h]

/-- **The integral of a union `Λ` outside the start of the cascade vanishes**: no failing bonds give
it. So the facts of the split into inner and outer variables (`Core/StepInnerOuter.lean`), which
hold for the unions in the start, cover every term of the sum over `Λ`. -/
theorem regionChangeIntegral_eq_zero_of_not_subset {R : Finset (C.s (n + 1) hk).Idx}
    {Λ : Finset (C.r (n + 1) hk).Idx} (hΛ : ¬Λ ⊆ C.cascadeStart hk σ.region R)
    (t t' : ℝ≥0∞) (X : Finset (C.s (n + 1) hk).Idx) (F : (S.unitBonds → LieSpace S.P.hG) → E) :
    S.regionChangeIntegral t t' X R Λ F = 0 :=
  S.regionChangeIntegral_eq_zero_of_not_exists
    (fun ⟨_, hF⟩ ↦ hΛ (hF ▸ CubeSystem.cascadeRegion_subset_cascadeStart)) t t' X F

/-- **The integral of a union `Λ` which is not a region of the cascade vanishes**: its indicator is
zero (`CubeSystem.regionIndicator_eq_zero_of_notMem_cascadeRegions`). -/
theorem regionChangeIntegral_eq_zero_of_notMem_cascadeRegions {R : Finset (C.s (n + 1) hk).Idx}
    {Λ : Finset (C.r (n + 1) hk).Idx}
    (h : Λ ∉ C.cascadeRegions hk σ.region R) (t t' : ℝ≥0∞)
    (X : Finset (C.s (n + 1) hk).Idx) (F : (S.unitBonds → LieSpace S.P.hG) → E) :
    S.regionChangeIntegral t t' X R Λ F = 0 := by
  simp [regionChangeIntegral, regionChangeIntegrand, regionChangeWeight,
    CubeSystem.regionIndicator_eq_zero_of_notMem_cascadeRegions h]

end HistoryTests.BoundaryChangeStep

namespace BoundaryChangeConstants.Holds

variable {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem} {H : HistoryTests C G}
  {B : BoundaryChangeConstants} {O : OldTestsConstants} {eM₁ R₂ : ℕ}
  (h : B.Holds O H eM₁ R₂) {n : ℕ} {ℓ : Label C n} {hk : n < C.k} {σ : ℓ.StepChoice hk}
  {S : H.BoundaryChangeStep eM₁ R₂ σ} (hS : S.Hyp B O)
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
include h hS

/-- **`𝟏_Λ` moves from `Ψ_{n+1}(A')` to `A'`** (Core, the remark after `def:step-operation`, by
`prop:boundary-change`(iii)): the right side of `eq:boundary-change-identity` at `𝟏_Λ F` is the
integral of the region `Λ`, for a threshold `t' ≤ ϑ_n` of the region (the Core's `ϑ_n/K_m`). -/
theorem changeIntegral_regionIndicator_smul {t' : ℝ≥0∞} (ht' : t' ≤ H.ϑ n) (t : ℝ≥0∞)
    (X R : Finset (C.s (n + 1) hk).Idx) (Λ : Finset (C.r (n + 1) hk).Idx)
    (F : (S.unitBonds → LieSpace S.P.hG) → E) :
    S.changeIntegral t X R (fun A ↦ C.regionIndicator hk σ.region R t' Λ
        (fluctMagnitude S.g (S.fluct A)) • F A) = S.regionChangeIntegral t t' X R Λ F := by
  refine setIntegral_congr_fun (h.isDiffeomorphOn S hS).isOpen.measurableSet fun A' hA' ↦ ?_
  beta_reduce
  rw [h.regionIndicator_stepChange hS hA' ht' R Λ]
  refine congrArg (|(fderiv ℝ S.change A').det| • ·) ?_
  rw [smul_smul, mul_comm, HistoryTests.BoundaryChangeStep.regionChangeWeight]

/-- **`eq:boundary-change-identity` with the indicator of a region** (Core, `def:step-operation`
and the remark after it; the proof of `lem:step-term`, "The change of variables"): under the
hypotheses of `Holds.integral_eq` at the function `𝟏_Λ F` (the proposition applied to `𝟏_Λ F`),
for a threshold `t ≤ ϑ_n` of the tests, a threshold `t' ≤ ϑ_n`
of the region and a union `Λ` of cubes of `𝗋_{n+1}`,
`∫ χ^{(n)}(X) χ^{(n)c}(R) χ'_n(S_{n+1}) 𝟏_Λ(A) F(A) dA` is the integral of the region `Λ`
(`regionChangeIntegral`), with `𝟏_Λ` read at `A'`.

The Core's thresholds are `ϑ_n` for the tests and `ϑ_n/K_m` for the region (`K_m ≥ 1` is not
formalised); the statement holds for every pair of thresholds at most `ϑ_n`.  It needs no
measurability of `F`. -/
theorem integral_regionIndicator_smul_eq {t t' : ℝ≥0∞} (ht : t ≤ H.ϑ n) (ht' : t' ≤ H.ϑ n)
    {X R : Finset (C.s (n + 1) hk).Idx} (hX : X ⊆ S.innerCubes) (hR : R ⊆ S.innerCubes)
    (Λ : Finset (C.r (n + 1) hk).Idx) (F : (S.unitBonds → LieSpace S.P.hG) → E)
    (hF : ∀ A, C.regionIndicator hk σ.region R t' Λ
        (fluctMagnitude S.g (S.fluct A)) • F A ≠ 0 →
      A ∈ fluctDomain S.P.hG S.g (H.stepRadius O n))
    (V' : (S.unitBonds → LieSpace S.P.hG) → GField G (C.cellNum n))
    (hV' : ∀ A, C.regionIndicator hk σ.region R t' Λ
        (fluctMagnitude S.g (S.fluct A)) • F A ≠ 0 → S.IsStepField (S.fluct A) (V' A)) :
    ∫ A, (fluctPassProduct hk t (fluctMagnitude S.g (S.fluct A)) X *
        fluctFailProduct hk t (fluctMagnitude S.g (S.fluct A)) R *
        H.deviationTestProduct n hk σ.newS (V' A)) •
        (C.regionIndicator hk σ.region R t' Λ
          (fluctMagnitude S.g (S.fluct A)) • F A) =
      S.regionChangeIntegral t t' X R Λ F :=
  (h.integral_eq hS ht hX hR _ hF V' hV').trans
    (h.changeIntegral_regionIndicator_smul hS ht' t X R Λ F)

end BoundaryChangeConstants.Holds

end WilsonLoop

end CoreLean
