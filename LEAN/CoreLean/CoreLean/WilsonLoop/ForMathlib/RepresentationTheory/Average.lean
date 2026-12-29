module

public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.RepresentationTheory.Character
public import CoreLean.WilsonLoop.ForMathlib.MeasureTheory.Integral.Average
public import CoreLean.WilsonLoop.ForMathlib.RepresentationTheory.ContinuousLinearEquiv
public import CoreLean.WilsonLoop.ForMathlib.RepresentationTheory.Equiv
public import CoreLean.WilsonLoop.ForMathlib.RepresentationTheory.IsContinuous

/-!
# The average of a representation over a measure on the group

Let `ρ` be a representation of a group `G` on a finite-dimensional normed space `U` over
`𝕜 = ℝ` or `ℂ`, and `μ` a measure on `G`.  The **average** of `ρ` over `μ` is the endomorphism
`ρ.average μ = ⨍ ρ g dμ(g)` of `U`, a mean (`MeasureTheory.average`) in the space of operators
(`Representation.average`).  It is the compact-group form of Mathlib's `Representation.averageMap`
for finite groups: for a left-invariant `μ` its values are invariant
(`Representation.average_mem_invariants`); for a continuous representation of a compact group and
a finite nonzero left-invariant measure (the Haar measure) it is a projection onto the invariants
(`Representation.IsContinuous.isProj_average`), so that the mean of the character is the dimension
of the invariants (`Representation.IsContinuous.average_char_eq_finrank_invariants`).

Applied to the representation `A ↦ σ g ∘ A ∘ ρ g⁻¹` on the continuous linear maps `V →L[𝕜] W`
(`Representation.linHomCLM`, the transport of Mathlib's `Representation.linHom`), this gives the
averaging `A ↦ ⨍ σ g ∘ A ∘ ρ g⁻¹ dμ(g)`, whose values intertwine `ρ` with `σ`
(`Representation.isIntertwiningMap_average_linHomCLM`), and the mean of `χ_σ(g) χ_ρ(g⁻¹)`, the
dimension of the intertwining maps from `ρ` to `σ`
(`Representation.IsContinuous.average_char_mul_char_inv_eq_finrank`).  The consequences of Schur's
lemma, over `ℂ`, are in `ForMathlib/RepresentationTheory/SchurOrthogonality.lean`.

## Main definitions

* `Representation.average ρ μ`: the endomorphism `⨍ ρ g dμ(g)` of `U`.
* `Representation.linHomCLM ρ σ`: the representation `A ↦ σ g ∘ A ∘ ρ g⁻¹` on `V →L[𝕜] W`.

## Main statements

* `LinearMap.integral_trace`: the trace commutes with the integral of an integrable family of
  operators.
* `Representation.average_mem_invariants`, `Representation.IsContinuous.average_apply`,
  `Representation.IsContinuous.isProj_average`: the average is a projection onto the invariants,
  `ρ.average μ u = ⨍ ρ g u dμ(g)`.
* `Representation.IsContinuous.map_average`: `L (ρ.average μ) = ⨍ L (ρ g) dμ(g)` for every
  linear map `L` from the endomorphisms to a normed space.
* `Representation.IsContinuous.trace_average`,
  `Representation.IsContinuous.average_char_eq_finrank_invariants`:
  `⨍ ρ.character dμ = Tr (ρ.average μ) = dim ρ.invariants`.
* `Representation.isIntertwiningMap_average_linHomCLM`,
  `Representation.IsContinuous.average_linHomCLM_apply`: the average of `σ g ∘ A ∘ ρ g⁻¹`
  intertwines `ρ` with `σ`, and it is `v ↦ ⨍ σ g (A (ρ g⁻¹ v)) dμ(g)`.
* `Representation.IsContinuous.average_char_mul_char_inv_eq_finrank`:
  `⨍ χ_σ(g) χ_ρ(g⁻¹) dμ(g) = dim Hom_G(ρ, σ)`.

## Implementation notes

* The average is a mean, `⨍ = (μ G)⁻¹ ∫`, so that it is a projection for every finite nonzero
  left-invariant measure; for a probability measure it is the integral (`average_eq_integral`).
  Since the mean is an integral against the finite measure `(μ G)⁻¹ μ`, no finiteness of `μ` is
  needed for its formulas.  A linear map of the average is the mean of its values
  (`Representation.IsContinuous.map_average`, from `LinearMap.average_comp_comm`); the evaluations,
  the trace and the matrix entries of the average are read off it.  The norm of `U` only serves
  to define the integral: all norms on `U` are equivalent, and the average does not depend on the
  choice (`Representation.IsContinuous.average_apply`).
* Continuity is the predicate `Representation.IsContinuous`.  The invariance of the values of the
  average needs only a left-invariant measure, through `ContinuousLinearEquiv.average_comp_comm`,
  which asks no integrability, and `MeasureTheory.average_mul_left_eq_self`.
* The name `Representation.average` is used with dot notation, `ρ.average μ`; Mathlib's
  `MeasureTheory.average` is written `⨍`.
* Mathlib candidates, next to `Mathlib/RepresentationTheory/Invariants.lean` and
  `Mathlib/RepresentationTheory/Character.lean`.  The plan of the library `PeterWeyl`
  (`LEAN/Libraries/PeterWeyl/SCOPING.md`, milestones M5–M6, not started there) is this averaging.

## References

* [WL] `def:loop-ensemble`(iii) (the characters of irreducible unitary representations, integrated
  against the normalised Haar measure of the compact gauge group).
-/

@[expose] public section

open MeasureTheory Module

/-- **The trace commutes with the integral** of an integrable family of operators on a
finite-dimensional normed space over `𝕜 = ℝ` or `ℂ`. -/
theorem LinearMap.integral_trace {𝕜 X U : Type*} [RCLike 𝕜] [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup U] [NormedSpace 𝕜 U] [NormedSpace ℝ U] [IsScalarTower ℝ 𝕜 U]
    [FiniteDimensional 𝕜 U] {F : X → U →L[𝕜] U} (hF : Integrable F μ) :
    ∫ x, trace 𝕜 U (F x : U →ₗ[𝕜] U) ∂μ = trace 𝕜 U ((∫ x, F x ∂μ : U →L[𝕜] U) : U →ₗ[𝕜] U) :=
  (trace 𝕜 U ∘ₗ ContinuousLinearMap.coeLM 𝕜).integral_comp_comm hF

namespace Representation

/-! ### The average of a representation -/

section Average

variable {𝕜 G U : Type*} [RCLike 𝕜] [Group G] [NormedAddCommGroup U] [NormedSpace 𝕜 U]
  [NormedSpace ℝ U] [IsScalarTower ℝ 𝕜 U] [FiniteDimensional 𝕜 U] [MeasurableSpace G]
  (ρ : Representation 𝕜 G U) (μ : Measure G)

/-- **The average of a representation** `ρ` over a measure `μ` on the group: the endomorphism
`⨍ ρ g dμ(g) = (μ G)⁻¹ ∫ ρ g dμ(g)` of `U`, a mean in the operators on `U` (`0` if `g ↦ ρ g` is
not integrable). -/
noncomputable def average : Module.End 𝕜 U :=
  (⨍ g, LinearMap.toContinuousLinearMap (ρ g) ∂μ : U →L[𝕜] U)

theorem toContinuousLinearMap_average :
    LinearMap.toContinuousLinearMap (ρ.average μ) =
      ⨍ g, LinearMap.toContinuousLinearMap (ρ g) ∂μ :=
  rfl

variable {μ}

/-- **The values of the average are invariant** for a left-invariant measure:
`ρ h (⨍ ρ g dμ(g)) = ⨍ ρ (h g) dμ(g) = ⨍ ρ g dμ(g)`.  No continuity is needed. -/
theorem average_mem_invariants [MeasurableMul G] [μ.IsMulLeftInvariant] (u : U) :
    ρ.average μ u ∈ ρ.invariants := fun h ↦ by
  let L := ContinuousLinearEquiv.arrowCongr (.refl 𝕜 U) (ρ.toContinuousLinearEquiv h)
  have hL (X : U →L[𝕜] U) (v : U) : L X v = ρ h (X v) := rfl
  have hint : ⨍ g, L (LinearMap.toContinuousLinearMap (ρ g)) ∂μ =
      ⨍ g, LinearMap.toContinuousLinearMap (ρ g) ∂μ := by
    refine (congrArg (MeasureTheory.average μ) (funext fun g ↦ ?_)).trans
      (average_mul_left_eq_self (fun g ↦ LinearMap.toContinuousLinearMap (ρ g)) h)
    ext v
    simp [hL]
  have := congrArg (fun X : U →L[𝕜] U ↦ X u) ((L.average_comp_comm _).symm.trans hint)
  simp only [hL] at this
  exact this

variable {ρ} [TopologicalSpace G] [OpensMeasurableSpace G] [CompactSpace G]

/-- **A linear map of the average is the mean of its values**:
`L (⨍ ρ g dμ(g)) = ⨍ L (ρ g) dμ(g)` for every linear map `L` from the endomorphisms of `U` to a
complete normed space, for a continuous representation of a compact group and every measure. -/
theorem IsContinuous.map_average {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    [NormedSpace ℝ F] [CompleteSpace F] (hρ : ρ.IsContinuous) (L : Module.End 𝕜 U →ₗ[𝕜] F) :
    L (ρ.average μ) = ⨍ g, L (ρ g) ∂μ := by
  by_cases hμ : IsFiniteMeasure μ
  · exact ((L ∘ₗ ContinuousLinearMap.coeLM 𝕜).average_comp_comm
      hρ.integrable_toContinuousLinearMap).symm
  · simp [Representation.average, average_of_not_isFiniteMeasure hμ]

/-- **The average acts by averaging the orbit**: `ρ.average μ u = ⨍ ρ g u dμ(g)` for a
continuous representation of a compact group. -/
theorem IsContinuous.average_apply (hρ : ρ.IsContinuous) (u : U) :
    ρ.average μ u = ⨍ g, ρ g u ∂μ :=
  have := FiniteDimensional.completeSpace 𝕜 U
  hρ.map_average (LinearMap.applyₗ u)

/-- **The average fixes the invariants**, for a finite nonzero measure. -/
theorem IsContinuous.average_eq_self_of_mem_invariants [IsFiniteMeasure μ] [NeZero μ]
    (hρ : ρ.IsContinuous) {u : U} (hu : u ∈ ρ.invariants) : ρ.average μ u = u := by
  have := FiniteDimensional.completeSpace 𝕜 U
  rw [hρ.average_apply]
  simp_rw [hu _]
  exact MeasureTheory.average_const μ u

/-- **The average is a projection onto the invariants**, for a continuous representation of a
compact group and a finite nonzero left-invariant measure: the compact-group form of
`Representation.isProj_averageMap`. -/
theorem IsContinuous.isProj_average [MeasurableMul G] [μ.IsMulLeftInvariant] [IsFiniteMeasure μ]
    [NeZero μ] (hρ : ρ.IsContinuous) : LinearMap.IsProj ρ.invariants (ρ.average μ) :=
  ⟨ρ.average_mem_invariants, fun _ ↦ hρ.average_eq_self_of_mem_invariants⟩

/-- **The trace of the average is the mean of the character.** -/
theorem IsContinuous.trace_average (hρ : ρ.IsContinuous) :
    LinearMap.trace 𝕜 U (ρ.average μ) = ⨍ g, ρ.character g ∂μ :=
  hρ.map_average _

/-- **The mean of the character is the dimension of the invariants**, for a continuous
representation of a compact group and a finite nonzero left-invariant measure: the compact-group
form of `FDRep.average_char_eq_finrank_invariants`. -/
theorem IsContinuous.average_char_eq_finrank_invariants [MeasurableMul G] [μ.IsMulLeftInvariant]
    [IsFiniteMeasure μ] [NeZero μ] (hρ : ρ.IsContinuous) :
    ⨍ g, ρ.character g ∂μ = finrank 𝕜 ρ.invariants := by
  rw [← hρ.trace_average, hρ.isProj_average.trace]

end Average

/-! ### The representation on the operators -/

section LinHom

variable {𝕜 G V W : Type*} [RCLike 𝕜] [Group G] [NormedAddCommGroup V] [NormedSpace 𝕜 V]
  [FiniteDimensional 𝕜 V] [NormedAddCommGroup W] [NormedSpace 𝕜 W]
  (ρ : Representation 𝕜 G V) (σ : Representation 𝕜 G W)

/-- **The representation on the continuous linear maps** `A ↦ σ g ∘ A ∘ ρ g⁻¹`: Mathlib's
`Representation.linHom` transported to `V →L[𝕜] W`, which carries the operator norm. -/
noncomputable def linHomCLM : Representation 𝕜 G (V →L[𝕜] W) :=
  (linHom ρ σ).transport LinearMap.toContinuousLinearMap

@[simp]
theorem linHomCLM_apply_apply (g : G) (A : V →L[𝕜] W) (v : V) :
    ρ.linHomCLM σ g A v = σ g (A (ρ g⁻¹ v)) :=
  rfl

/-- `linHom ρ σ` is equivalent to `ρ.linHomCLM σ`, through `LinearMap.toContinuousLinearMap`. -/
noncomputable def linHomCLMEquiv : (linHom ρ σ).Equiv (ρ.linHomCLM σ) :=
  (linHom ρ σ).transportEquiv _

variable {ρ σ} in
/-- **The invariants of `ρ.linHomCLM σ` are the intertwining maps** from `ρ` to `σ`. -/
theorem mem_invariants_linHomCLM_iff {A : V →L[𝕜] W} :
    A ∈ (ρ.linHomCLM σ).invariants ↔ ρ.IsIntertwiningMap σ (A : V →ₗ[𝕜] W) := by
  rw [← mem_linHom_invariants_iff_isIntertwining]
  refine forall_congr' fun g ↦ ⟨fun h ↦ LinearMap.ext fun v ↦ ?_, fun h ↦ ?_⟩
  · simpa using congrArg (fun B : V →L[𝕜] W ↦ B v) h
  · ext v
    simpa using congrArg (fun B : V →ₗ[𝕜] W ↦ B v) h

/-- The invariants of `ρ.linHomCLM σ` have the dimension of the intertwining maps. -/
theorem finrank_invariants_linHomCLM :
    finrank 𝕜 (ρ.linHomCLM σ).invariants = finrank 𝕜 (IntertwiningMap ρ σ) :=
  ((linHomCLMEquiv ρ σ).invariantsEquiv.symm.trans
    (invariantsEquivIntertwiningMap ρ σ)).finrank_eq

variable [FiniteDimensional 𝕜 W]

/-- The character of `ρ.linHomCLM σ` is `g ↦ χ_ρ(g⁻¹) χ_σ(g)`, as for `linHom`. -/
@[simp]
theorem char_linHomCLM (g : G) :
    (ρ.linHomCLM σ).character g = ρ.character g⁻¹ * σ.character g := by
  rw [← char_iso (linHomCLMEquiv ρ σ), char_linHom]

variable {ρ σ}

/-- `ρ.linHomCLM σ` is continuous if `ρ` and `σ` are. -/
theorem IsContinuous.linHomCLM [TopologicalSpace G] [ContinuousInv G] (hρ : ρ.IsContinuous)
    (hσ : σ.IsContinuous) : (ρ.linHomCLM σ).IsContinuous :=
  ⟨fun _ ↦ hσ.continuous_toContinuousLinearMap.clm_comp
    (continuous_const.clm_comp (hρ.continuous_toContinuousLinearMap.comp continuous_inv))⟩

variable [NormedSpace ℝ W] [IsScalarTower ℝ 𝕜 W] [MeasurableSpace G] {μ : Measure G}

/-- **The average of `σ g ∘ A ∘ ρ g⁻¹` intertwines `ρ` with `σ`**, for a left-invariant
measure.  No continuity is needed. -/
theorem isIntertwiningMap_average_linHomCLM [MeasurableMul G] [μ.IsMulLeftInvariant]
    (A : V →L[𝕜] W) :
    ρ.IsIntertwiningMap σ (((ρ.linHomCLM σ).average μ A : V →L[𝕜] W) : V →ₗ[𝕜] W) :=
  mem_invariants_linHomCLM_iff.1 ((ρ.linHomCLM σ).average_mem_invariants A)

variable [TopologicalSpace G] [ContinuousInv G] [OpensMeasurableSpace G] [CompactSpace G]

/-- **The averaged operator**: `(⨍ σ g ∘ A ∘ ρ g⁻¹ dμ(g)) v = ⨍ σ g (A (ρ g⁻¹ v)) dμ(g)`. -/
theorem IsContinuous.average_linHomCLM_apply (hρ : ρ.IsContinuous) (hσ : σ.IsContinuous)
    (A : V →L[𝕜] W) (v : V) :
    (ρ.linHomCLM σ).average μ A v = ⨍ g, σ g (A (ρ g⁻¹ v)) ∂μ :=
  have := FiniteDimensional.completeSpace 𝕜 W
  (hρ.linHomCLM hσ).map_average
    ((ContinuousLinearMap.apply 𝕜 W v : (V →L[𝕜] W) →ₗ[𝕜] W) ∘ₗ LinearMap.applyₗ A)

/-- **The mean of `χ_σ(g) χ_ρ(g⁻¹)` is the dimension of the intertwining maps** from `ρ` to `σ`,
for continuous representations of a compact group and a finite nonzero left-invariant measure;
the compact-group form of `Representation.card_inv_mul_sum_char_mul_char_eq_finrank`. -/
theorem IsContinuous.average_char_mul_char_inv_eq_finrank [NormedSpace ℝ V] [IsScalarTower ℝ 𝕜 V]
    [MeasurableMul G] [μ.IsMulLeftInvariant] [IsFiniteMeasure μ] [NeZero μ]
    (hρ : ρ.IsContinuous) (hσ : σ.IsContinuous) :
    ⨍ g, σ.character g * ρ.character g⁻¹ ∂μ = finrank 𝕜 (IntertwiningMap ρ σ) := by
  simp_rw [mul_comm (σ.character _), ← char_linHomCLM,
    (hρ.linHomCLM hσ).average_char_eq_finrank_invariants, finrank_invariants_linHomCLM]

end LinHom

end Representation
