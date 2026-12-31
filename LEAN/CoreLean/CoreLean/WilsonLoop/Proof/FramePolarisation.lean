module

public import CoreLean.WilsonLoop.Proof.CoreRunBridges

/-!
# Real first moments at a step frame

[WL] `lem:infinite-volume`(iii) applies Core `cor:infinite-volume-coefficient` to the first
families of the step. Its last clause needs real moments in the charts used to compare
successive tori. Here we supply the one-torus input, including the trace normalisation.

## Main statements

* `DensityConstants.familyTotal_realPart` and `DensityConstants.im_familyCoeff_realPart` give
  the total and the reality of the moment after taking the real part of each term.
* `TorusStep.im_familyCoeff_E` applies this to the first family at any minimiser constants.
* `StepWorld.familyCoeff_eq_ofReal_natCast_mul_re_polBeta` identifies every trace moment of a family
  with real moment in the normalised trace convention.
* `StepFrame.IsCoefficient.exists_isPolarisationCoeff` supplies a trace expansion in the
  reference chart.
* `StepFrame.isCoefficient_mul_of_isRefCoefficient` returns a real reference coefficient
  to the frame in the normalised trace convention.

## Implementation notes

The family inside `StepFrame.IsCoefficient` is an `OldFamily`. The complex identity
`DensityConstants.familyCoeff_eq_mul_polBeta` applies directly to it. The frame compares
`β / N` to the trace moment, whereas `familyCoeff` uses the scalar product `N⁻¹ Tr XY`.
We keep the chart, reference length and constants fixed in both directions.

In the proof of `step_density_tori`, the world is available on the frame with the torus
sequence. Apply `StepFrame.HasStepWith.exists_isCoefficient_first` and then
`StepFrame.IsCoefficient.exists_isPolarisationCoeff` there before transporting the step back.
The real coefficient obtained in this frame can return to the original sequence by
`StepFrame.IsCoefficient.withSeq`.

## References

* [WL] `eq:polarisation-coefficient`, `eq:beta-definition`, `eq:beta-split`,
  `lem:infinite-volume`(i), (iii).
* Core `real-density-terms`, `def:polarisation`, `prop:polarisation`,
  `def:reference-coefficient`, `cor:infinite-volume-coefficient`, `thm:step-density`(ii).
-/

@[expose] public section

open Set Filter
open scoped Topology

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SequenceIndex RetainedSmallField

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem}
  {j : ℕ}

/-! ### Real parts at the moved minimisers -/

omit [NeZero N] [CompactSpace G.carrier] in
/-- At a gauge field and real spacing, taking the real part of each term commutes with
summing over the torus (Core `real-density-terms`, `eq:regular-covariance`). Only the
configuration at the given input needs to be a gauge field. -/
theorem RegularFamily.torusTotal_realPart {n p : ℕ} [NeZero n] {π c : CubeGrid n}
    (E : RegularFamily N π c) {a : ℂ} (ha : a.im = 0) (hG : G.LieInput) {V : Type*}
    (U : (Fin 4 × Site p → V) → Config N n) (B : Fin 4 × Site p → V)
    (hU : LatticeKappa.IsGField G (U B)) :
    E.realPart.torusTotal a hG U B = ((E.torusTotal a hG U B).re : ℂ) := by
  unfold torusTotal
  rw [Complex.re_sum, Complex.ofReal_sum]
  exact Finset.sum_congr rfl fun z _ ↦ E.sumIn_realPart ha hG _ hU z

namespace DensityConstants

variable (c : DensityConstants C G) (hj : j + 1 ≤ C.k)
  (E : RegularFamily N (C.pi (j + 1) hj) (C.cells (j + 1) hj))

/-- At real Lie inputs the total of the real parts of the terms is the real part of the
original total (Core `real-density-terms`, `def:polarisation`). The moved minimiser takes
values in the group for every such input. -/
theorem familyTotal_realPart (B : Fin 4 × Site (C.cellNum (j + 1)) → GaugeGroup.LieSpace c.hG) :
    c.familyTotal hj E.realPart B = ((c.familyTotal hj E B).re : ℂ) := by
  unfold familyTotal
  apply E.torusTotal_realPart (Complex.ofReal_im _)
  rw [torusMovedMinimiser_eq]
  exact DomainSeq.stepBackground_apply_mem c.hr _ c.hG _ c.a₀v c.a₁v _

/-- The moment of the real part of any family is real (Core `real-density-terms`,
[WL] `eq:polarisation-coefficient`). -/
theorem im_familyCoeff_realPart : (c.familyCoeff hj E.realPart).im = 0 := by
  have h : c.familyTotal hj E.realPart =ᶠ[𝓝 0]
      fun B ↦ ((c.familyTotal hj E B).re : ℂ) + 0 :=
    Eventually.of_forall fun B ↦ (c.familyTotal_realPart hj E B).trans (add_zero _).symm
  rw [familyCoeff_eq_ofReal_polarisationBeta h, Complex.ofReal_im]

end DensityConstants

variable {Φ : StepFrame C G} {hj : j + 1 ≤ C.k}
  {Rf : ∀ i (hi : i ≤ C.k), RTermFamily N (C.pi i hi)}

/-- The first family of a torus step has real moment for every choice of density constants on
the same cube system (Core `real-density-terms`, [WL] `lem:infinite-volume`(iii)). In particular
the step can be formed after changing the reference sequence of the frame. -/
theorem TorusStep.im_familyCoeff_E {𝒲 : StepWorld Φ} {D : DensityCouplings N C}
    (𝒯 : TorusStep 𝒲 hj Rf D) (c : DensityConstants C G) :
    (c.familyCoeff hj 𝒯.E).im = 0 :=
  c.im_familyCoeff_realPart hj _

/-! ### The trace coefficients in the frame's chart -/

section GradedFamily

variable {E : (i : ℕ) → (hi : i ≤ C.k) → RegularFamily N (C.pi i hi) (C.cells i hi)}
  {E₀ β : ℝ}

section Trace

variable (𝒲 : StepWorld Φ) (hE₀ : 0 < E₀)
    (hreal : (Φ.c.familyCoeff hj (E (j + 1) hj)).im = 0)
    {T : OldFamily Φ.Q₀ (j + 1) Φ.c.ᾱ₀ Φ.c.ᾱ₁ E₀ Φ.c.κ}
    (hT : T.E = regularTermFamily Φ.D₀ E (j + 1))
    {ch : ZoneChart Φ.D₀.toSeqDom Φ.Q₀ univ (j + 1) hj}
    {P : LBond (zoneT Φ.D₀.toSeqDom Φ.Q₀ univ (j + 1) hj) →
      LBond (zoneT Φ.D₀.toSeqDom Φ.Q₀ univ (j + 1) hj) → ℂ}
    (hP : IsPolarisationCoeff Φ.D₀.toSeqDom ch T.E P)

include 𝒲 hE₀ hreal hT hP

/-- Every trace expansion of a family with real normalised moment has real trace moment
(Core `def:polarisation`, [WL] `eq:polarisation-coefficient`). -/
theorem StepWorld.im_polBeta_eq_zero_of_im_familyCoeff_eq_zero :
    (Cover.polBeta Φ.D₀.toSeqDom Φ.Q₀ hj P).im = 0 := by
  have heq := Φ.c.familyCoeff_eq_mul_polBeta E hj 𝒲.setting.isMinimalOrbit 𝒲.connected
    𝒲.simple 𝒲.good 𝒲.isPolarisationSetting ch 𝒲.ᾱ₀_pos 𝒲.ᾱ₁_pos hE₀
    𝒲.polarisation_rate_le T hT hP
  rw [heq, ← Complex.ofReal_natCast, Complex.im_ofReal_mul] at hreal
  exact (mul_eq_zero.mp hreal).resolve_left (Nat.cast_ne_zero.2 (NeZero.ne N))

/-- The normalised moment of a family with real moment is `N` times the real part of
its trace moment (Core `def:polarisation`, [WL] `eq:polarisation-coefficient`). -/
theorem StepWorld.familyCoeff_eq_ofReal_natCast_mul_re_polBeta :
    Φ.c.familyCoeff hj (E (j + 1) hj) =
      ((N * (Cover.polBeta Φ.D₀.toSeqDom Φ.Q₀ hj P).re : ℝ) : ℂ) := by
  have him := 𝒲.im_polBeta_eq_zero_of_im_familyCoeff_eq_zero hE₀ hreal hT hP
  rw [Φ.c.familyCoeff_eq_mul_polBeta E hj 𝒲.setting.isMinimalOrbit 𝒲.connected
    𝒲.simple 𝒲.good 𝒲.isPolarisationSetting ch 𝒲.ᾱ₀_pos 𝒲.ᾱ₁_pos hE₀
    𝒲.polarisation_rate_le T hT hP, Complex.ofReal_mul, Complex.ofReal_natCast]
  exact congrArg ((N : ℂ) * ·) (Complex.ext rfl (him.trans (Complex.ofReal_im _).symm))

end Trace

/-- A frame coefficient supplies an old family and a chart with a trace expansion of its
polarisation (Core `def:reference-coefficient`, `prop:polarisation`). The same witnesses
give the reference bound for `β / N`. -/
theorem StepFrame.IsCoefficient.exists_isPolarisationCoeff
    (hβ : Φ.IsCoefficient E E₀ β (j + 1) hj) (𝒲 : StepWorld Φ) (hE₀ : 0 < E₀) :
    ∃ T : OldFamily Φ.Q₀ (j + 1) Φ.c.ᾱ₀ Φ.c.ᾱ₁ E₀ Φ.c.κ,
      T.E = regularTermFamily Φ.D₀ E (j + 1) ∧
      ∃ ch : ZoneChart Φ.D₀.toSeqDom Φ.Q₀ univ (j + 1) hj,
        Cover.IsRefCoefficient Φ.ref.a₆ Φ.ref.C₂₀ Φ.ref.δ₆ Φ.ref.Ct Φ.ref.Cs
          Φ.D₀.toSeqDom Φ.Q₀ hj ch T (β / N) Φ.ℓr ∧
        ∃ P, IsPolarisationCoeff Φ.D₀.toSeqDom ch T.E P := by
  obtain ⟨T, hT, ch, href⟩ := hβ
  exact ⟨T, hT, ch, href, 𝒲.exists_isPolarisationCoeff hE₀ ch T⟩

/-- A real reference coefficient in trace units gives the frame coefficient `N b` at the
same constants and length (Core `def:reference-coefficient`, [WL] `lem:infinite-volume`(i)).
This applies in particular to the real limit in Core `cor:infinite-volume-coefficient` when
its constants and reference length agree with the frame's. -/
theorem StepFrame.isCoefficient_mul_of_isRefCoefficient {i : ℕ} {hi : i ≤ C.k}
    {T : OldFamily Φ.Q₀ i Φ.c.ᾱ₀ Φ.c.ᾱ₁ E₀ Φ.c.κ}
    (hT : T.E = regularTermFamily Φ.D₀ E i) {ch : ZoneChart Φ.D₀.toSeqDom Φ.Q₀ univ i hi}
    {b : ℝ} (hb : Cover.IsRefCoefficient Φ.ref.a₆ Φ.ref.C₂₀ Φ.ref.δ₆ Φ.ref.Ct Φ.ref.Cs
      Φ.D₀.toSeqDom Φ.Q₀ hi ch T b Φ.ℓr) :
    Φ.IsCoefficient E E₀ (N * b) i hi := by
  refine ⟨T, hT, ch, ?_⟩
  rwa [mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 (NeZero.ne N))]

end GradedFamily

/-! ### The first family of a step -/

variable {Rf' : ∀ i (hi : i ≤ C.k), RTermFamily N (C.pi i hi)} {ϱ : Density C G j}
  {E Ec : (h : j + 1 ≤ C.k) → RegularFamily N (C.pi (j + 1) h) (C.cells (j + 1) h)}

/-- The first reference coefficient supplied by a step works for all extension scalars
(Core `thm:step-density`(ii), `def:reference-coefficient`). The extension changes the numbers
of the couplings independently of the regular terms at the new scale. -/
theorem StepFrame.HasStepWith.exists_isCoefficient_first
    (h : Φ.HasStepWith hj Rf ϱ E Ec Rf') :
    ∃ β, ∀ b bc, Φ.IsCoefficient (ϱ.couplings.extend j b bc E Ec).E Φ.c.E₀ β (j + 1) hj := by
  obtain ⟨_, _, ⟨β, hβ⟩, _⟩ := h
  refine ⟨β, fun b bc ↦ hβ.congr fun hi ↦ ?_⟩
  rw [DensityCouplings.extend_E_self, DensityCouplings.extend_E_self]

end CoreLean.WilsonLoop
