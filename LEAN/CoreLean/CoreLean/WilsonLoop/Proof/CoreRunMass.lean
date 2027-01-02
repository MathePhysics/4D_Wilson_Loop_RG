module

public import CoreLean.WilsonLoop.Core.ConstructionSequence
public import CoreLean.WilsonLoop.Core.DensityComplexIntegral
public import CoreLean.WilsonLoop.Core.LabelledTerms

/-!
# Mass of the densities of a run of the Core

## Main statements

* `StepFrame.IsConstructed.totalMass_ne_top` and `StepFrame.IsConstructed.complexIntegral_one`
  give finiteness and the integral of the constant one.
* `StepFrame.Run.totalMass_eq_initial` proves conservation along a run with vanishing step
  coefficients under the hypotheses of Core `lem:r-integrals` at the operations.

## Implementation notes

Both integral identities of the relational interface are sums over fibres of finite index maps.
For a step the fibres are over the old terms. For an operation they are over the history marks
of the resulting terms. Only the latter sum needs `lem:r-integrals` to identify the integral
before the operation.

## References

Core `def:local-density`, `thm:step-density`, `thm:r-operation`, `thm:inductive`(i).
[WL] `thm:densities`(i), `sec:two-integrals`.
-/

@[expose] public section

open scoped ENNReal

namespace CoreLean.WilsonLoop

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem}
  {n : ℕ} {hn : n ≤ C.k}

/-- An indexed density has finitely many terms, since a history assigns a mark from a finite
alphabet to each of finitely many slots (Core `def:local-density`). -/
instance IndexedDensity.finite_index (ϱ : IndexedDensity C G n hn) : Finite ϱ.density.Index :=
  Finite.of_injective _ ϱ.injective_index

namespace StepFrame

variable {Φ : StepFrame C G} {w : ℕ} {ϱ : IndexedDensity C G n hn}

/-- Positivity of the measure of each term (Core `thm:inductive`(i)). -/
theorem IsConstructed.isPositive (h : Φ.IsConstructed w ϱ) :
    ϱ.density.toDensityExpansion.IsPositive :=
  h.isStepDensity.isDensity.isPositive

/-- The terms are positive and integrable, so their finite sum has finite mass
(Core `thm:inductive`(i)). -/
theorem IsConstructed.totalMass_ne_top (h : Φ.IsConstructed w ϱ) : ϱ.density.totalMass ≠ ∞ :=
  TermExpansion.IsPositive.totalMass_ne_top_of_finite h.isPositive h.isStepDensity.integrable

/-- The total mass is the integral of one in the complex integral identities of the step and
the operation (Core `thm:inductive`(i)). -/
theorem IsConstructed.complexIntegral_one (h : Φ.IsConstructed w ϱ) :
    ϱ.density.complexIntegral (fun _ ↦ (1 : ℂ)) = ϱ.density.totalMass.toReal := by
  have hm := ϱ.density.toDensityExpansion.toTermExpansion.hasSum_mass_toReal h.totalMass_ne_top
  rw [← hm.tsum_eq, Complex.ofReal_tsum]
  exact tsum_congr fun i ↦ ExpansionTerm.IsPositive.complexIntegral_one (h.isPositive i)

private theorem sum_finsum_fiberwise {α β ι M : Type*} [Fintype α] [Fintype β]
    [AddCommMonoid M] {f : α → ι} {g : β → ι} (hf : Function.Injective f)
    (hg : ∀ b, ∃ a, f a = g b) (v : β → M) :
    ∑ a, ∑ᶠ b ∈ {b | g b = f a}, v b = ∑ b, v b := by
  classical
  have hm : ∀ b ∈ Finset.univ, g b ∈ Finset.univ.image f := by
    simpa using hg
  rw [← Finset.sum_fiberwise_of_maps_to hm, Finset.sum_image hf.injOn]
  simp only [finsum_mem_eq_toFinset_sum, Set.toFinset_ofPred]

variable {hL : 28 ≤ C.L} {op : ℕ → ROperationParams} {s₀ : LumpedNumbers} {K : StepConsts G}

/-- A step with coefficient `0`, so with the factor `e⁰ = 1`, preserves the integral of one.
Sum the integral identity over the old terms (Core `thm:step-density`(i)). -/
theorem IsStepOf.complexIntegral_one {hk : n < C.k} {ρ : IndexedDensity C G n hk.le}
    {ρ' : IndexedDensity C G (n + 1) hk} (h : Φ.IsStepOf hk K 0 ρ ρ') :
    ρ'.density.complexIntegral (fun _ ↦ (1 : ℂ)) = ρ.density.complexIntegral (fun _ ↦ (1 : ℂ)) := by
  classical
  have := Fintype.ofFinite ρ.density.Index
  have := Fintype.ofFinite ρ'.density.Index
  obtain ⟨π, -, -, -, hi⟩ := h.exists_index
  rw [Density.complexIntegral_eq_sum, Density.complexIntegral_eq_sum,
    ← sum_finsum_fiberwise (g := fun i ↦ (π i).1) Function.injective_id (fun _ ↦ ⟨_, rfl⟩)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simpa only [id, Complex.ofReal_one, neg_zero, CoreTerm.mulFactor_zero] using
    (hi i (fun _ ↦ 1) measurable_const ⟨1, fun _ ↦ abs_one.le⟩).symm

/-- Sum the pieces of the operation by their history marks, then apply Core `lem:r-integrals`
to the mean over orientations (Core `thm:r-operation`(i), [WL] `sec:two-integrals`). -/
theorem IsOperationOf.complexIntegral_one [ConnectedSpace G.carrier]
    {ϱ' : IndexedDensity C G n hn} (h : Φ.IsOperationOf hL K op s₀ ϱ ϱ')
    (hr : ϱ.density.IsRIntegralsSetting (op n) (ϱ.oldComponents (op n)) hL
      (Φ.c.stageNumbers Φ.s.g) s₀) :
    ϱ'.density.complexIntegral (fun _ ↦ (1 : ℂ)) = ϱ.density.complexIntegral (fun _ ↦ (1 : ℂ)) := by
  classical
  have := Fintype.ofFinite ϱ'.density.Index
  let μ := ϱ.density.rOperationMean (op n) (ϱ.oldComponents (op n)) hL (Φ.c.stageNumbers Φ.s.g)
    s₀ Φ.c Φ.c.historyTests.𝔱
  have := Fintype.ofFinite μ.Index
  rw [← Density.complexIntegral_rOperationMean (c := Φ.c) (𝔱 := Φ.c.historyTests.𝔱) hr
    (fun _ ↦ Finset.filter_subset _ _) (fun _ ↦ Label.isRIntegralsTest_const _ _ _ _ _),
    Density.complexIntegral_eq_sum, Density.complexIntegral_eq_sum,
    ← sum_finsum_fiberwise (β := μ.Index) ϱ'.injective_index h.exists_term]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simpa only [Complex.ofReal_one] using!
    h.integral_eq i (fun _ ↦ 1) measurable_const ⟨1, fun _ ↦ abs_one.le⟩

namespace Run

variable {k : ℕ} {hk : k ≤ C.k} (R : Φ.Run op hL s₀ K k hk)

/-- Hypotheses of Core `lem:r-integrals` for each fresh density before order `n` is reached.
The operation identity of `Run` identifies a sum of parts, whose integral is evaluated using
these hypotheses. This is the counterpart, for a run of the Core, of
`ParameterConstants.TubeSetting.HasRIntegralsSteps` for the concrete run of a tube, which it
replaces once that run is retired. -/
def HasRIntegralsSteps (n : ℕ) (hn : n ≤ k) : Prop :=
  ∀ j (hj : j < n), (R.fresh j (hj.trans_le hn)).density.IsRIntegralsSetting (op (j + 1))
    ((R.fresh j (hj.trans_le hn)).oldComponents (op (j + 1))) hL (Φ.c.stageNumbers Φ.s.g) s₀

/-- When the step factors are one and the fresh densities satisfy Core `lem:r-integrals`,
the mass equals the bare mass (Core `thm:inductive`(i), [WL] `thm:densities`(i)). -/
theorem totalMass_eq_initial [ConnectedSpace G.carrier] {n : ℕ} (hn : n ≤ k)
    (hr : R.HasRIntegralsSteps n hn)
    (hz : ∀ j (hj : j < n), Φ.stepFactor (R.fresh j (hj.trans_le hn)) = 0) :
    (R.after n hn).density.totalMass =
      (Density.initial (C := C) (G := G) Φ.s.g).totalMass := by
  induction n with
  | zero => rw [R.zero]
  | succ n ih =>
    have hs := R.isStepOf n hn
    rw [hz n n.lt_succ_self] at hs
    have h₁ := R.after_isConstructed (n + 1) hn
    have h₀ := R.after_isConstructed n (Nat.le_of_succ_le hn)
    refine Eq.trans ?_ (ih (Nat.le_of_succ_le hn)
      (fun j hj ↦ hr j (Nat.lt_succ_of_lt hj)) (fun j hj ↦ hz j (Nat.lt_succ_of_lt hj)))
    apply (ENNReal.toReal_eq_toReal_iff' h₁.totalMass_ne_top h₀.totalMass_ne_top).mp
    apply Complex.ofReal_injective
    rw [← h₁.complexIntegral_one, ← h₀.complexIntegral_one]
    exact ((R.isOperationOf n hn).complexIntegral_one (hr n n.lt_succ_self)).trans
      hs.complexIntegral_one

end Run

end StepFrame

end CoreLean.WilsonLoop
