module

public import CoreLean.WilsonLoop.Core.BoundaryChangeDomain
public import CoreLean.WilsonLoop.Core.LabelBoundaryField
public import CoreLean.WilsonLoop.Core.LocalDeviationTest
public import CoreLean.WilsonLoop.Core.OldTests
public import CoreLean.WilsonLoop.Core.StepUnitData

/-!
# The data of a step of the change of variables near the boundary — `prop:boundary-change`

The Core (`Continuum Limit Drafts/BALABAN_CORE.tex`, `prop:boundary-change`) changes the variables
of the fluctuation of a step to the order `n + 1` near the boundary of the new region `Ω_{n+1}`.
This file defines the objects of the proposition at a step: the bonds `𝖻^*(Ω_{n+1})` of the
fluctuation, the boundary field `𝐇^{(n)}`, the field `V^{(n)}_𝖸`, the change of variables
`Ψ_{n+1}` and its domain `𝒜'`, and the right side of `eq:boundary-change-identity`; and the data
of a step (`HistoryTests.BoundaryChangeStep`) on which they are named.  The hypotheses and the
statement of the proposition are in `Core/BoundaryChangeProp.lean`.

## Main definitions

* `CoreLean.WilsonLoop.Label.regionUnitBonds`, `Label.regionFluct`: the bonds `𝖻^*(Ω_{n+1})` of
  the fluctuation of a region of a step, and the fluctuation read on the bonds of `T^{(n)}`;
  `Label.stepUnitBonds`, `Label.stepFluct`: those of the region of a choice.
* `CoreLean.WilsonLoop.Label.regionInnerCubes`, `Label.stepInnerCubes`: the cubes of `𝗌_{n+1}` in
  `Ω^{∼-1}_{n+1}` (`CubeSystem.innerCubes`) of a region and of a choice, which the tests of the
  fluctuation and the sets `𝖱` range over.
* `CoreLean.WilsonLoop.HistoryTests.stepBoundaryChangeField`, `stepLocalisedField`,
  `stepChange`, `stepPreDomain`: `𝐇^{(n)}`, `V^{(n)}_𝖸`, `Ψ_{n+1}` and `𝒜'` of a step, at the
  minimal configuration `U_{n+1}` of `lem:old-tests`(ii).
* `CoreLean.WilsonLoop.HistoryTests.IsStepField`: the properties of the field `eq:step-field`
  which the tests of the deviation of `S_{n+1}` read.
* `CoreLean.WilsonLoop.HistoryTests.BoundaryChangeStep`: the data of a step, and its objects
  (`BoundaryChangeStep.background` for `U_{n+1}`, `.evaluationField` for `V^{(n)}`, `.change`,
  `.preDomain`, `.fluct`, ...), with the right side
  `BoundaryChangeStep.changeIntegral` of `eq:boundary-change-identity`.

## Main statements

* `Label.stepUnitBonds_eq_starBonds_stepCoordinateSets`: `𝖻^*(Ω_{n+1})` is the set of the star
  bonds of the coordinate sets of the step (the sets of `Core/StepUnitData.lean`).
* `Label.unitBond_mem_stepUnitBonds`: the bonds `𝖲` of a step are bonds of the fluctuation.
* `HistoryTests.BoundaryChangeStep.fluct_change_apply`, `.fluct_of_notMem`,
  `.mul_norm_fluct_le`: `Ψ_{n+1}` of a step read on the bonds of `T^{(n)}`, the fluctuation off
  `𝖻^*(Ω_{n+1})`, and `g ‖A'(b)‖ ≤ 1/64` on `𝒜'`.

## Implementation notes

* **Data and hypotheses.**  The step bundles the data only; the hypotheses of the proposition
  (`BoundaryChangeStep.Hyp`) are a separate `Prop` on them, as Mathlib bundles data apart from
  predicates.  So the right side `changeIntegral` of the identity is named without a proof of the
  hypotheses, and a sum or an integral of such sides over the regions, the sets `𝖱` and the fields
  needs no dependent sum.
* **Parameters and fields.**  The choice `σ` of a step is a parameter of its type,
  `H.BoundaryChangeStep eM₁ R₂ σ`, and with it the order `n`, the label `ℓ` and the proof
  `hk : n < k`, which the type of `σ` fixes; the rest of the data are fields.  So the objects of
  a step have the types of its label, and a lemma on a step rewrites a goal stated at the label
  (for instance in `Core/StepFibre.lean`).  The separation condition `hLR` stays a field: it is a
  proof, so that two steps at the same choice have the same one up to definitional equality.
* **The field `V_n`.**  As in `lem:old-tests`, the field `V_n` of the step is a field of
  `T^{(n)}` whose average is the field `(W, M(V^{out}_n))` of the term and which is `V^{out}_n` on
  the bonds with no end in `Ω_{n+1}` (for instance `eq:step-field` at `A = 0`): the objects of
  the step (`U_{n+1}`, `V^{(n)}`, the reference fields `V^{(n)}_{□'}`) read only these.
* **The field `eq:step-field`** is `HistoryTests.stepField` (`Core/StepField.lean`); here
  `HistoryTests.IsStepField` lists what the proof of (iii) reads of it.

## References

* Core, `prop:boundary-change`, `eq:boundary-change-identity`, `def:boundary-field`,
  `def:step-setting`, `lem:old-tests`.
-/

@[expose] public section

open Finset MeasureTheory

open scoped ENNReal Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

namespace WilsonLoop

open Cubes CubeGrid GaugeGroup GaugeGroup.LieSpace

variable {N : ℕ}

/-! ### The objects of a step -/

namespace Label

variable {C : CubeSystem} {n : ℕ}

/-- **The bonds `𝖻^*(Ω_{n+1})` of a region** of a step (Core, `def:step-setting`(ii)), as bonds of
the unit lattice of `T^{(n+1)}`: the bonds of the variables `A` of the fluctuation. -/
def regionUnitBonds (ℓ : Label C n) {hk : n < C.k} (Ω : ℓ.newRegions hk) :
    Finset (Fin 4 × Site (C.L * C.cellNum (n + 1))) :=
  C.unitStarBonds n hk ((C.r (n + 1) hk).unionSites Ω)

/-- **The bonds `𝖻^*(Ω_{n+1})` of a step**: those of its region. -/
abbrev stepUnitBonds (ℓ : Label C n) {hk : n < C.k} (σ : ℓ.StepChoice hk) :
    Finset (Fin 4 × Site (C.L * C.cellNum (n + 1))) :=
  ℓ.regionUnitBonds σ.region

/-- **`𝖻^*(Ω_{n+1})` is the set of the star bonds of the coordinate sets of the step**
(`DomainSeq.stepCoordinateSets`, the variables of `thm:fluctuation-coordinates`).  The volumes
on the functions on the two sets correspond under
`MeasureTheory.volume_measurePreserving_piCongrLeft` with `Equiv.subtypeEquivProp`. -/
theorem stepUnitBonds_eq_starBonds_stepCoordinateSets (ℓ : Label C n) {hk : n < C.k}
    (σ : ℓ.StepChoice hk) (hLR : 27 < 8 * C.L * C.R (n + 1)) :
    ℓ.stepUnitBonds σ = ((ℓ.step σ hLR).toDomainSeq.stepCoordinateSets n hk).starBonds := by
  rw [DomainSeq.starBonds_stepCoordinateSets]
  simp only [stepUnitBonds, regionUnitBonds]
  congr 1
  exact (step_Ω_succ (ℓ := ℓ) (hk := hk) σ hLR).symm

/-- **The fluctuation of a region read on the bonds of `T^{(n)}`** (`Scales.fluctOnBonds`): `A` on
the bonds of `𝖻^*(Ω_{n+1})`, and `0` on the others. -/
def regionFluct (ℓ : Label C n) {hk : n < C.k} (Ω : ℓ.newRegions hk) {E : Type*} [Zero E]
    (A : ℓ.regionUnitBonds Ω → E) : Fin 4 × Site (C.cellNum n) → E :=
  C.fluctOnBonds n hk (ℓ.regionUnitBonds Ω) A

/-- **The fluctuation of a step read on the bonds of `T^{(n)}`**: that of its region. -/
abbrev stepFluct (ℓ : Label C n) {hk : n < C.k} (σ : ℓ.StepChoice hk) {E : Type*} [Zero E]
    (A : ℓ.stepUnitBonds σ → E) : Fin 4 × Site (C.cellNum n) → E :=
  ℓ.regionFluct σ.region A

/-- **The cubes of `𝗌_{n+1}` in `Ω^{∼-1}_{n+1}`** of a region of a step (Core,
`def:step-regions`(v)): `CubeSystem.innerCubes` of the region. -/
abbrev regionInnerCubes (ℓ : Label C n) {hk : n < C.k} (Ω : ℓ.newRegions hk) :
    Finset (C.s (n + 1) hk).Idx :=
  C.innerCubes hk Ω

/-- **The cubes of `𝗌_{n+1}` in `Ω^{∼-1}_{n+1}` of a step**: those of its region. -/
abbrev stepInnerCubes (ℓ : Label C n) {hk : n < C.k} (σ : ℓ.StepChoice hk) :
    Finset (C.s (n + 1) hk).Idx :=
  ℓ.regionInnerCubes σ.region

/-- The fluctuation of a region at a bond of `T^{(n)}`. -/
theorem regionFluct_apply (ℓ : Label C n) {hk : n < C.k} (Ω : ℓ.newRegions hk) {E : Type*}
    [Zero E] (A : ℓ.regionUnitBonds Ω → E) (b : Fin 4 × Site (C.cellNum n)) :
    ℓ.regionFluct Ω A b = C.fluctOnBonds n hk (ℓ.regionUnitBonds Ω) A b :=
  rfl

/-- **The bonds `𝖲` of the boundary of a label of the order `n + 1`, read on `T^{(n)}`, are bonds
of `𝖻^*(Ω_{n+1})`** (Core, `def:boundary-field`(iv); `Label.boundaryBonds_subset_starBonds`). -/
theorem stepBoundaryBonds_subset_stepStarBonds {ord : ℕ} (ℓ : Label C ord) (hk : n < C.k) :
    ℓ.stepBoundaryBonds n hk ⊆ ↑(C.stepStarBonds n hk (ℓ.Ω (n + 1))) := fun b hb ↦ by
  have h := ℓ.boundaryBonds_subset_starBonds (Nat.succ_pos n) hk hb
  rw [C.starBonds_succ] at h
  obtain ⟨b', hb', he⟩ := h
  exact C.fineBond_injective n _ he ▸ hb'

/-- **The bonds `𝖲` of a step are bonds of the fluctuation**: their bonds of the unit lattice of
`T^{(n+1)}` lie in `𝖻^*(Ω_{n+1})`. -/
theorem unitBond_mem_stepUnitBonds (ℓ : Label C n) {hk : n < C.k} (σ : ℓ.StepChoice hk)
    (hLR : 27 < 8 * C.L * C.R (n + 1)) {b : Fin 4 × Site (C.cellNum n)}
    (hb : b ∈ (ℓ.step σ hLR).stepBoundaryBonds n hk) :
    C.unitBond n hk b ∈ ℓ.stepUnitBonds σ := by
  have h := (ℓ.step σ hLR).stepBoundaryBonds_subset_stepStarBonds hk hb
  rw [ℓ.step_Ω_succ σ hLR] at h
  exact Scales.mem_unitStarBonds.2 h

/-- The cubes of `𝗌_{n+1}` in `S_{n+1}` are cubes of `Ω^{∼2}_{n+1}`. -/
theorem inner_newS_subset_inner_stepTestRegion (ℓ : Label C n) {hk : n < C.k}
    (σ : ℓ.StepChoice hk) :
    (C.s (n + 1) hk).inner σ.newS ⊆ (C.s (n + 1) hk).inner (ℓ.stepTestRegion σ.region) :=
  fun _ hc ↦ mem_inner.2 ((mem_inner.1 hc).trans
    (σ.newS_subset_region.trans (ℓ.unionSites_region_subset_stepTestRegion σ.region)))

end Label

namespace Scales

variable {G : GaugeGroup N} {hG : G.LieInput} (S : Scales) (n : ℕ) (hn : n + 1 ≤ S.k)
  (T : Finset (Fin 4 × Site (S.L * S.cellNum (n + 1))))

/-- **The set `𝒜'` of a step** (Core, `prop:boundary-change`): `boundaryPreDomain` of the change
of variables `Scales.stepBoundaryChange` on the functions on `T`. -/
def stepBoundaryPreDomain (g ϑ : ℝ) (Sb Tb : Set (Fin 4 × Site (S.cellNum n)))
    (H : Fin 4 × Site (S.cellNum n) → LieSpace hG) : Set (T → LieSpace hG) :=
  boundaryPreDomain g ϑ (S.bondOfUnitBond n hn T ⁻¹' Sb) (S.bondOfUnitBond n hn T ⁻¹' Tb)
    (fun t ↦ H (S.bondOfUnitBond n hn T t))

end Scales

namespace HistoryTests

section Objects

variable {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem} (H : HistoryTests C G)
  (P : BoundaryParams C G) {n : ℕ} (ℓ : Label C n) {hk : n < C.k} (σ : ℓ.StepChoice hk)
  (hLR : 27 < 8 * C.L * C.R (n + 1)) (W : Finset (Site C.size)) (V : Data G C.toScales)
  (Vn : GField G (C.cellNum n))

/-- **The boundary field `𝐇^{(n)}` of a step** (Core, `def:boundary-field`(ii), (iii)): the field
`Label.stepBoundaryFieldLie` of the new label at the minimal configuration `U_{n+1}` of
`lem:old-tests`(ii) (`stepMinimiser`), with the numbers `P`. -/
def stepBoundaryChangeField : Fin 4 × Site (C.cellNum n) → LieSpace P.hG :=
  (ℓ.step σ hLR).stepBoundaryFieldLie P n hk (H.stepMinimiser ℓ σ hLR W V Vn)

/-- **The field `V^{(n)}_𝖸` of a step** (Core, `def:boundary-field`(i)): the field
`DomainSeq.localisedField` of the new sequence localised to `𝖸` (`Label.boundaryRegion`), at the
averages `M^{n+1}(U_{n+1})` and `M^n(U_{n+1})` of the minimal configuration. -/
def stepLocalisedField : GField G (C.cellNum n) :=
  (ℓ.step σ hLR).toDomainSeq.localisedField P.toBoundaryNumbers ((ℓ.step σ hLR).boundaryRegion n)
    n hk (fieldAverage C.toScales P.hr (n + 1) hk (H.stepMinimiser ℓ σ hLR W V Vn))
    (fieldAverage C.toScales P.hr n hk.le (H.stepMinimiser ℓ σ hLR W V Vn))

/-- **The change of variables `Ψ_{n+1}` of a step** (Core, `def:boundary-field`(iv)): on the
functions on `𝖻^*(Ω_{n+1})`, with the coupling `g = g_n`, the threshold `ϑ_n`, the set
`𝖲 = Label.stepBoundaryBonds` of the new label, the set `𝖳` of the tests of the fluctuation and
the boundary field `stepBoundaryChangeField`. -/
def stepChange (g : ℝ) :
    (ℓ.stepUnitBonds σ → LieSpace P.hG) → ℓ.stepUnitBonds σ → LieSpace P.hG :=
  C.stepBoundaryChange n hk (ℓ.stepUnitBonds σ) g (H.ϑ n).toReal
    ((ℓ.step σ hLR).stepBoundaryBonds n hk) ↑(C.fluctTestBonds hk σ.region)
    (H.stepBoundaryChangeField P ℓ σ hLR W V Vn)

/-- **The set `𝒜'` of a step** (Core, `prop:boundary-change`). -/
def stepPreDomain (g : ℝ) : Set (ℓ.stepUnitBonds σ → LieSpace P.hG) :=
  C.stepBoundaryPreDomain n hk (ℓ.stepUnitBonds σ) g (H.ϑ n).toReal
    ((ℓ.step σ hLR).stepBoundaryBonds n hk) ↑(C.fluctTestBonds hk σ.region)
    (H.stepBoundaryChangeField P ℓ σ hLR W V Vn)

/-- `𝒜'` is the set of the `A'` with `g_n ‖A'‖_∞ < 1/64` whose image under `Ψ_{n+1}` lies in
`𝒜`. -/
theorem stepPreDomain_eq (g : ℝ) :
    H.stepPreDomain P ℓ σ hLR W V Vn g =
      {A' : ℓ.stepUnitBonds σ → LieSpace P.hG | ∀ u, g * ‖LieSpace.val (A' u)‖ < 1 / 64} ∩
        H.stepChange P ℓ σ hLR W V Vn g ⁻¹' boundaryDomain g :=
  rfl

/-- **The field `eq:step-field` on the bonds which the tests of the deviation read** (Core,
`thm:step-identity`, the proof of `prop:boundary-change`(iii)): a field `V'` of `T^{(n)}` whose
average `M(V')` is that of `V_n` (`thm:fluctuation-coordinates`(i)), which is
`e^{i g A(b)} V^{(n)}(b)` at the bonds `b` of `𝖲`, for the fluctuation `A` read on the bonds of
`T^{(n)}`, and `V_n(b)` (the field `V^{out}_n`) at the bonds with no end in `Ω_{n+1}`.

The field `eq:step-field` of the Core has these properties at the fluctuations with
`g_n ‖A‖_∞ ≤ a_8`, where it is defined: its average is `(W, M(V^{out}_n))` by
`thm:fluctuation-coordinates`(i); on `𝖻^*(Ω_{n+1}) ⊇ 𝖲` (`Label.boundaryBonds_subset_starBonds`)
the linearised configuration is `C B̃ = B̃` and `h = 0` (`def:unit-average`(ii), (iii)), so that
the field is `e^{i g A(b)} V^{(n)}(b)` there; and it is `V^{out}_n` off `𝖻(Ω_{n+1})`. -/
structure IsStepField {hG : G.LieInput} (g : ℝ) (A : Fin 4 × Site (C.cellNum n) → LieSpace hG)
    (V' : GField G (C.cellNum n)) : Prop where
  /-- The average of `V'` is that of `V_n`. -/
  stepAverage_eq :
    stepAverage C.toScales H.cubeTest.hr n hk V' = stepAverage C.toScales H.cubeTest.hr n hk Vn
  /-- `V'(b) = e^{i g A(b)} V^{(n)}(b)` on `𝖲`. -/
  apply_of_mem : ∀ b ∈ (ℓ.step σ hLR).stepBoundaryBonds n hk,
    V' b.1 b.2 = expChart (g • A b) * H.stepEvaluationField ℓ σ hLR W V Vn b.1 b.2
  /-- `V'(b) = V_n(b)` at the bonds with no end in `Ω_{n+1}`. -/
  apply_of_notMem : ∀ b ∉ C.stepBonds hk σ.region, V' b.1 b.2 = Vn b.1 b.2

end Objects

/-! ### The data of a step -/

variable {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem} (H : HistoryTests C G)

/-- **The data of a step of `prop:boundary-change`** (Core), for the numbers `M₁ = L^{eM₁}`, `R₂`
of the supports, at the step of a label `ℓ` of the order `n` with the choice `σ`: the numbers `P`
of the boundary field, which are those of the tests `H`; the field `V_n` of `T^{(n)}`, the data `V`
of the label and the support `W` of the new sequence; the numbers `ε̂`, `g = g_n` and `a_8`.  The
hypotheses of the proposition at the step are `BoundaryChangeStep.Hyp`
(`Core/BoundaryChangeProp.lean`), apart from the data, so that the objects of the step
(`BoundaryChangeStep.change`, ..., `BoundaryChangeStep.changeIntegral`) are defined on the data
alone.  The order, the label and the choice are parameters, not fields: the objects of a step
then have the types of the label (`Finset (C.r (n + 1) hk).Idx`, ...), and the lemmas on a step
rewrite goals stated at the label. -/
structure BoundaryChangeStep (eM₁ R₂ : ℕ) {n : ℕ} {ℓ : Label C n} {hk : n < C.k}
    (σ : ℓ.StepChoice hk) where
  /-- The numbers of the boundary field. -/
  P : BoundaryParams C G
  /-- The numbers of the boundary field extend those of the plaquette tests. -/
  toCubeTestParams_eq : P.toCubeTestParams = H.cubeTest
  /-- The transport rule of the boundary field is that of the tests. -/
  𝔱_eq : P.𝔱 = H.𝔱
  /-- The separation condition of the step. -/
  hLR : 27 < 8 * C.L * C.R (n + 1)
  /-- The field `V_n` of `T^{(n)}`. -/
  Vn : GField G (C.cellNum n)
  /-- The data of the label. -/
  V : Data G C.toScales
  /-- `M₁ ≤ L^{m_T + k}`. -/
  heM₁ : eM₁ ≤ C.mT + C.k
  /-- The support of the new sequence. -/
  W : (ℓ.step σ hLR).toDomainSeq.Support eM₁ heM₁ R₂
  /-- The Dirichlet domain `Ω_D` of the operators of the step (`def:step-setting`). -/
  ΩD : Set (Tor (Lattices.ellT C.L C.mT))
  /-- The number `ε̂`. -/
  ε : ℝ
  /-- The coupling `g = g_n`. -/
  g : ℝ
  /-- The number `a_8` of `thm:fluctuation-coordinates`. -/
  a₈ : ℝ

namespace BoundaryChangeStep

variable {H} {eM₁ R₂ : ℕ} {n : ℕ} {ℓ : Label C n} {hk : n < C.k} {σ : ℓ.StepChoice hk}
  (S : H.BoundaryChangeStep eM₁ R₂ σ)

omit [CompactSpace G.carrier] in
/-- The log radius `r_G` of the numbers of the boundary field is that of the tests
(`toCubeTestParams_eq`). -/
theorem P_r_eq_cubeTest_r : S.P.r = H.cubeTest.r :=
  congrArg CubeTestParams.r S.toCubeTestParams_eq

/-- The bonds `𝖻^*(Ω_{n+1})` of the fluctuation of the step.  They depend on the choice `σ` only;
the step is an argument for dot notation (`S.unitBonds`). -/
abbrev unitBonds (_ : H.BoundaryChangeStep eM₁ R₂ σ) :
    Finset (Fin 4 × Site (C.L * C.cellNum (n + 1))) :=
  ℓ.stepUnitBonds σ

/-- The set `𝖲` of the step. -/
abbrev boundaryBonds : Set (Fin 4 × Site (C.cellNum n)) :=
  (ℓ.step σ S.hLR).stepBoundaryBonds n hk

/-- The boundary field `𝐇^{(n)}` of the step. -/
abbrev boundaryField : Fin 4 × Site (C.cellNum n) → LieSpace S.P.hG :=
  H.stepBoundaryChangeField S.P ℓ σ S.hLR S.W.sites S.V S.Vn

/-- **The background `U_{n+1}` of a step** (Core, `def:step-setting`(iii), `lem:old-tests`(ii)):
the axial minimiser on the support `W` for the data of the new sequence (`stepMinimiser`). -/
abbrev background : GField G C.size :=
  H.stepMinimiser ℓ σ S.hLR S.W.sites S.V S.Vn

/-- **The field `V^{(n)} = M^n(U_{n+1})` of a step** (Core, `def:step-setting`(iii),
`eq:evaluation-field`): the field of `T^{(n)}` about which the step expands, the average of the
order `n` of the background `U_{n+1}` (`evaluationField_eq`). -/
abbrev evaluationField : GField G (C.cellNum n) :=
  H.stepEvaluationField ℓ σ S.hLR S.W.sites S.V S.Vn

/-- `V^{(n)}` is the average of the order `n` of the background `U_{n+1}` of the step. -/
theorem evaluationField_eq :
    S.evaluationField = fieldAverage C.toScales H.cubeTest.hr n hk.le S.background :=
  H.stepEvaluationField_eq ..

/-- The field `V^{(n)}_𝖸` of the step. -/
abbrev localisedField : GField G (C.cellNum n) :=
  H.stepLocalisedField S.P ℓ σ S.hLR S.W.sites S.V S.Vn

/-- The change of variables `Ψ_{n+1}` of the step. -/
abbrev change : (S.unitBonds → LieSpace S.P.hG) → S.unitBonds → LieSpace S.P.hG :=
  H.stepChange S.P ℓ σ S.hLR S.W.sites S.V S.Vn S.g

/-- The set `𝒜'` of the step. -/
abbrev preDomain : Set (S.unitBonds → LieSpace S.P.hG) :=
  H.stepPreDomain S.P ℓ σ S.hLR S.W.sites S.V S.Vn S.g

/-- **`Ψ_{n+1}` of the step is `boundaryChange`** on the bonds `𝖻^*(Ω_{n+1})`, with the sets `𝖲`
and `𝖳` and the boundary field read along the bond of `T^{(n)}` of each bond
(`Scales.stepBoundaryChange`). -/
theorem change_eq_boundaryChange :
    S.change = boundaryChange S.g (H.ϑ n).toReal
      (C.bondOfUnitBond n hk S.unitBonds ⁻¹' S.boundaryBonds)
      (C.bondOfUnitBond n hk S.unitBonds ⁻¹' ↑(C.fluctTestBonds hk σ.region))
      (fun t ↦ S.boundaryField (C.bondOfUnitBond n hk S.unitBonds t)) :=
  rfl

/-- The fluctuation read on the bonds of `T^{(n)}`. -/
abbrev fluct (A : S.unitBonds → LieSpace S.P.hG) : Fin 4 × Site (C.cellNum n) → LieSpace S.P.hG :=
  ℓ.stepFluct σ A

omit [CompactSpace G.carrier] in
/-- The fluctuation vanishes at the bonds of `T^{(n)}` whose unit bond is not in `𝖻^*(Ω_{n+1})`. -/
theorem fluct_of_notMem (A : S.unitBonds → LieSpace S.P.hG) {b : Fin 4 × Site (C.cellNum n)}
    (hb : C.unitBond n hk b ∉ S.unitBonds) : S.fluct A b = 0 :=
  Scales.fluctOnBonds_of_notMem _ hb

/-- **`Ψ_{n+1}` of the step read on the bonds of `T^{(n)}`**: at a bond whose unit bond is in
`𝖻^*(Ω_{n+1})`, the fluctuation `Ψ_{n+1}(A')` is `boundaryChange` of the fluctuation `A'`, with
the sets `𝖲`, `𝖳` and the boundary field of the step (`Scales.fluctOnBonds_stepBoundaryChange`). -/
theorem fluct_change_apply (A' : S.unitBonds → LieSpace S.P.hG)
    {b : Fin 4 × Site (C.cellNum n)} (hb : C.unitBond n hk b ∈ S.unitBonds) :
    S.fluct (S.change A') b = boundaryChange S.g (H.ϑ n).toReal S.boundaryBonds
      ↑(C.fluctTestBonds hk σ.region) S.boundaryField (S.fluct A') b :=
  Scales.fluctOnBonds_stepBoundaryChange A' hb

/-- **`g ‖A'(b)‖ ≤ 1/64` on `𝒜'`**, at every bond of `T^{(n)}`: on `𝖻^*(Ω_{n+1})` by the
definition of `𝒜'` (`mul_norm_le_of_mem_boundaryPreDomain`), and the fluctuation vanishes
elsewhere. -/
theorem mul_norm_fluct_le {A' : S.unitBonds → LieSpace S.P.hG} (hA' : A' ∈ S.preDomain)
    (b : Fin 4 × Site (C.cellNum n)) : S.g * ‖val (S.fluct A' b)‖ ≤ 1 / 64 := by
  by_cases hb : C.unitBond n hk b ∈ S.unitBonds
  · rw [show S.fluct A' b = C.fluctOnBonds n hk S.unitBonds A' b from rfl,
      Scales.fluctOnBonds_of_mem _ hb]
    exact mul_norm_le_of_mem_boundaryPreDomain hA' _
  · rw [S.fluct_of_notMem A' hb, map_zero, norm_zero, mul_zero]
    norm_num

/-- The reference fields `V^{(n)}_{□''}` of the cubes, at the field `V_n`. -/
abbrev referenceField (c : (C.s (n + 1) hk).Idx) : GField G (C.cellNum n) :=
  H.stepReferenceField n hk c S.Vn

/-- The cubes of `𝗌_{n+1}` in `Ω^{∼-1}_{n+1}`, the cubes of the tests of the fluctuation.  They
depend on the choice `σ` only; the step is an argument for dot notation (`S.innerCubes`). -/
abbrev innerCubes (_ : H.BoundaryChangeStep eM₁ R₂ σ) : Finset (C.s (n + 1) hk).Idx :=
  ℓ.stepInnerCubes σ

/-- The cubes of `𝗌_{n+1}` in `S_{n+1}`, the cubes of the tests of the deviation.  They depend on
the choice `σ` only; the step is an argument for dot notation (`S.testCubes`). -/
abbrev testCubes (_ : H.BoundaryChangeStep eM₁ R₂ σ) : Finset (C.s (n + 1) hk).Idx :=
  (C.s (n + 1) hk).inner σ.newS

/-- `V'` is a field `eq:step-field` of the step at the fluctuation `A`
(`HistoryTests.IsStepField`). -/
abbrev IsStepField (A : Fin 4 × Site (C.cellNum n) → LieSpace S.P.hG)
    (V' : GField G (C.cellNum n)) : Prop :=
  H.IsStepField ℓ σ S.hLR S.W.sites S.V S.Vn S.g A V'

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **The right side of `eq:boundary-change-identity`** (Core, `prop:boundary-change`), for a
threshold `t`, sets `X`, `R` of cubes of `Ω^{∼-1}_{n+1}` and a function `F` of the fluctuation:
`∫_{𝒜'} χ^{(n)}(X) χ^{(n)c}(R) χ'^{loc}_n(S_{n+1}) F(Ψ_{n+1}(A')) |det DΨ_{n+1}(A')| dA'`, the
characteristic functions taken at `A'`. -/
def changeIntegral (t : ℝ≥0∞) (X R : Finset (C.s (n + 1) hk).Idx)
    (F : (S.unitBonds → LieSpace S.P.hG) → E) : E :=
  ∫ A' in S.preDomain, |(fderiv ℝ S.change A').det| •
      (fluctPassProduct hk t (fluctMagnitude S.g (S.fluct A')) X *
        fluctFailProduct hk t (fluctMagnitude S.g (S.fluct A')) R *
        localDeviationProduct hk H.κs (H.ϑ n) S.g (S.fluct A') S.localisedField
          S.referenceField S.testCubes) •
      F (S.change A')

end BoundaryChangeStep

end HistoryTests

end WilsonLoop

end CoreLean
