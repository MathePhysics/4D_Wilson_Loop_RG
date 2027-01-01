module

import CoreLean.UnitLatticeIVLandau
import CoreLean.WilsonLoop.Core.CurrentContinuity
import CoreLean.WilsonLoop.Core.FieldAverageLinear
import CoreLean.WilsonLoop.GaugeGroup.Logarithm
public import CoreLean.WilsonLoop.Lattice.ConfigMove
import CoreLean.WilsonLoop.Lattice.CurrentLie
import CoreLean.WilsonLoop.Lattice.GFieldConfig
public import CoreLean.WilsonLoop.Proof.DressedLoopRun
public import CoreLean.WilsonLoop.Proof.FullyDressed
public import CoreLean.WilsonLoop.Proof.InsertionDisc

/-!
# A common neighbourhood of the reference field for production

## Main statements

* `eventually_ofCurrent_mem_stepNbhd_one` puts a real field with its physical current
  in the step neighbourhood centred at the trivial configuration on any fixed region.
* `eventually_forall_ofCurrent_mem_stepNbhd_one` makes this simultaneous in the region
  and in finitely many orders, with a separate radius for each order.
* `TermGroup.eventually_forall_mem_productionNbhd_one` gives one neighbourhood of the
  trivial field for all the production orders of a term.
* `ParameterConstants.TubeSetting.eventually_forall_mem_productionNbhd_one` takes the
  radii of the run.

## Implementation notes

Use the logarithmic chart in fine lattice units. The left multiplication in `expMul`
corresponds to the chart of the quotient `U V⁻¹`. At fixed spacing the first differences
of the form and the physical current tend to zero. The local estimate for the disc at
one then applies with the current itself as the remainder in divergence form.

The lattice and the last order are fixed. Intersect the neighbourhoods for the finitely
many orders on the whole lattice, then restrict to each dependence set. This works even
for infinitely many groups.

## References

[WL] `eq:space-of-step`, `eq:production-space`, `prop:new-deviation`, `lem:flat-values`.
Core `lem:logarithm`, `eq:current`.
-/

public section

open CoreLean Filter Finset
open scoped Topology Matrix.Norms.L2Operator

namespace CoreLean.WilsonLoop

variable {N : ℕ} {G : GaugeGroup N}

/-- The exponential coordinates of [WL] `eq:space-of-step` at a gauge field `V`.
At any nonzero spacing `a`, the form is the logarithmic chart divided by `a`.
The chart radius of Core `lem:logarithm` works also for disconnected compact groups. -/
theorem GField.eventually_expMul_inv_smul_logChart [CompactSpace G.carrier]
    {n : ℕ} [NeZero n] (hG : G.LieInput) {a : ℂ} (ha : a ≠ 0) (V : GField G n) :
    ∀ᶠ U : GField G n in 𝓝 V,
      expMul a (a⁻¹ • Config.logChart V.toConfig U.toConfig) V.toConfig = U.toConfig ∧
      ∀ μ x, (a⁻¹ • Config.logChart V.toConfig U.toConfig μ x) ∈ G.lieC := by
  have hr := G.isLogRadius_logRadius
  have hclose : ∀ᶠ U : GField G n in 𝓝 V, ∀ μ x,
      ‖(U μ x * (V μ x)⁻¹).val.val - 1‖ ≤ G.logRadius := by
    refine eventually_all.2 fun μ ↦ eventually_all.2 fun x ↦ ?_
    have h := (V.toConfig.continuous_mul_inv_apply μ x).comp
      (GField.continuous_toConfig (G := G))
    exact (h.continuousAt.eventually_norm_units_val_sub_one_lt (mul_inv_cancel _)
      hr.pos).mono fun _ hu ↦ hu.le
  filter_upwards [hclose] with U hU
  constructor
  · rw [RetainedSmallField.SignedPerm.expMul_eq_moveC, smul_inv_smul₀ ha]
    exact congrArg GField.toConfig (GField.move_logChart hG hr hU)
  · intro μ x
    exact (G.lieCSubmodule hG).smul_mem _ (GaugeGroup.lie_subset_lieC
      (GField.logChart_mem_lie hr hU μ x))

/-- The local disc argument at one in [WL] `prop:new-deviation` applies to any family of
forms and second entries tending to zero on the bonds of `X` and eventually taking values
in the complexified Lie algebra there. Fix the scale and radius in `eq:space-of-step`. -/
theorem eventually_isStepNbhdRep_expMul_one [NeZero N] {S : Scales}
    {ι : Type*} {l : Filter ι} {A J : ι → Form1 N S.size}
    {X : Finset (Site S.size)}
    (hA : ∀ b ∈ bondsIn X, Tendsto (fun i ↦ A i b.1 b.2) l (𝓝 0))
    (hJ : ∀ b ∈ bondsIn X, Tendsto (fun i ↦ J i b.1 b.2) l (𝓝 0))
    (hmem : ∀ᶠ i in l, ∀ b ∈ bondsIn X, A i b.1 b.2 ∈ G.lieC ∧ J i b.1 b.2 ∈ G.lieC)
    (j : ℕ) (β : ℝ) {cF r : ℝ} (hc : 0 < cF) (hr : 0 < r) :
    ∀ᶠ i in l, IsStepNbhdRep G S β cF j r 1
      (PairOn.ofConfig X (expMul (S.spacing 0 : ℂ) (A i) 1) (J i)) (A i) := by
  obtain ⟨δ, hδ, hδ'⟩ := exists_between
    (show 0 < min r (min (1 / 512) (cF * r / 10)) by positivity)
  obtain ⟨hδr, hsmall⟩ := lt_min_iff.mp hδ'
  obtain ⟨hsize, hcurv⟩ := lt_min_iff.mp hsmall
  have hF : 10 * δ < cF * r := by
    rw [mul_comm]
    exact (lt_div_iff₀ (by norm_num : (0 : ℝ) < 10)).mp hcurv
  have bound {f : ι → Matrix (Fin N) (Fin N) ℂ} (hf : Tendsto f l (𝓝 0)) (c : ℝ) :
      ∀ᶠ i in l, c * ‖f i‖ ≤ δ :=
    (hf.norm.const_mul c).eventually_le_const (by simpa using hδ)
  have hform : ∀ᶠ i in l, ∀ b : bondsIn X,
      S.spacing j * ‖A i b.1.1 b.1.2‖ ≤ δ ∧
      S.spacing j ^ 3 * ‖J i b.1.1 b.1.2‖ ≤ δ := by
    refine eventually_all.2 fun b ↦ ?_
    exact (bound (hA b.1 b.2) _).and (bound (hJ b.1 b.2) _)
  have hgrad : ∀ᶠ i in l, ∀ y μ ν, plaqCorners y μ ν ⊆ X →
      S.spacing j ^ 2 * ‖Dfw (S.spacing 0 : ℂ) 1 μ (A i ν) y‖ ≤ δ := by
    refine eventually_all.2 fun y ↦ eventually_all.2 fun μ ↦
      eventually_all.2 fun ν ↦ eventually_all.2 fun hp ↦ ?_
    obtain ⟨hy, hyμ, hyν, hyμν⟩ := plaqCorners_subset_iff.mp hp
    have h₀ := hA (ν, y) (mem_bondsIn.mpr ⟨hy, hyν⟩)
    have h₁ := hA (ν, y + unit _ μ) (mem_bondsIn.mpr ⟨hyμ, hyμν⟩)
    apply bound
    simpa only [Dfw, Pi.one_apply, Ad_one, sub_zero, smul_zero] using
      (h₁.sub h₀).const_smul (S.spacing 0 : ℂ)⁻¹
  filter_upwards [hmem, hform, hgrad] with i hi hb hd
  exact isStepNbhdRep_expMul_one_of_le hδ.le hδr hsize.le hF
    (fun b h ↦ ⟨(hi b h).1, (hb ⟨b, h⟩).1⟩) hd
    (fun b h ↦ ⟨(hi b h).2, (hb ⟨b, h⟩).2⟩)

/-- Near the trivial gauge field, the field with its physical current belongs to
`𝒮_j(1)|_X` of [WL] `eq:space-of-step`. The centre stays at one as the field varies.
This neighbourhood may depend on the lattice, the scale and both positive constants. -/
theorem eventually_ofCurrent_mem_stepNbhd_one
    [NeZero N] [CompactSpace G.carrier]
    (hG : G.LieInput) (S : Scales) (j : ℕ) (β : ℝ) {cF r : ℝ}
    (hc : 0 < cF) (hr : 0 < r) (X : Finset (Site S.size)) :
    ∀ᶠ U : GField G S.size in 𝓝 1,
      PairOn.ofCurrent (S.spacing 0) hG X U.toConfig ∈ stepNbhd G S β cF j r 1 X := by
  let a : ℂ := S.spacing 0
  have ha : a ≠ 0 := Complex.ofReal_ne_zero.mpr (S.spacing_pos 0).ne'
  let A : GField G S.size → Form1 N S.size := fun U ↦ a⁻¹ • Config.logChart 1 U.toConfig
  let J : GField G S.size → Form1 N S.size := fun U ↦ current a hG U.toConfig
  have hA : Tendsto A (𝓝 1) (𝓝 0) := by
    have h := (Config.continuousAt_logChart (1 : Config N S.size)).tendsto
    rw [Config.logChart_self] at h
    have hU := (GField.continuous_toConfig (G := G) (n := S.size)).tendsto 1
    rw [GField.toConfig_one] at hU
    simpa only [A, Function.comp_apply, smul_zero] using (h.comp hU).const_smul a⁻¹
  have hJ : Tendsto J (𝓝 1) (𝓝 0) :=
    (CoreLean.continuous_current a hG GField.continuous_toConfig).tendsto' 1 0
      (by rw [GField.toConfig_one, current_one])
  have hchart := GField.eventually_expMul_inv_smul_logChart hG ha (1 : GField G S.size)
  have hmem : ∀ᶠ U in 𝓝 1, ∀ b ∈ bondsIn X,
      A U b.1 b.2 ∈ G.lieC ∧ J U b.1 b.2 ∈ G.lieC := by
    filter_upwards [hchart] with U hU b _
    exact ⟨hU.2 _ _, GaugeGroup.lie_subset_lieC
      (current_mem_lie_of_isGField hG (Complex.ofReal_im _) U.isGField_toConfig _ _)⟩
  have hstep := eventually_isStepNbhdRep_expMul_one
    (fun b _ ↦ (hA.apply_nhds b.1).apply_nhds b.2)
    (fun b _ ↦ (hJ.apply_nhds b.1).apply_nhds b.2) hmem j β hc hr
  filter_upwards [hchart, hstep] with U hU hrep
  have heq : expMul a (A U) 1 = U.toConfig := hU.1
  rw [heq] at hrep
  exact ⟨A U, hrep⟩

/-- For fixed lattice and last order `k`, one neighbourhood works for every
`𝒮_j(1)|_X` with `1 ≤ j ≤ k` and every region `X` in [WL] `eq:space-of-step`.
The radius at each order may be prescribed independently of the others. -/
theorem eventually_forall_ofCurrent_mem_stepNbhd_one [NeZero N] [CompactSpace G.carrier]
    (hG : G.LieInput) (S : Scales) (k : ℕ) (β : ℝ) {cF : ℝ} (hc : 0 < cF)
    (r : ℕ → ℝ) (hr : ∀ j, 1 ≤ j → j ≤ k → 0 < r j) :
    ∀ᶠ U : GField G S.size in 𝓝 1, ∀ (i : Fin k) (X : Finset (Site S.size)),
      PairOn.ofCurrent (S.spacing 0) hG X U.toConfig ∈
        stepNbhd G S β cF (i.val + 1) (r (i.val + 1)) 1 X := by
  have hstep (i : Fin k) := eventually_ofCurrent_mem_stepNbhd_one hG S
    (i.val + 1) β hc (hr _ (Nat.succ_pos _) i.isLt) univ
  filter_upwards [eventually_all.2 hstep] with U hU i X
  have h := PairOn.restrict_mem_stepNbhd (hU i) (subset_univ X)
  rwa [PairOn.restrict_ofCurrent] at h

variable {C : CubeSystem} {k : ℕ} {κ : Type*} [DecidableEq κ]
  {γ : κ → List (Bond C.size)} {Λ : ℝ}

/-- One neighbourhood of the reference field of [WL] `lem:flat-values` suffices for
all groups of orders `1` through `k` in `eq:production-space`. For arbitrary bounds
positivity at these orders is assumed here (expected from `eq:step-radius`).
For the bounds of a run it follows from `TubeSetting.runBounds_stepRadius_pos`. -/
theorem TermGroup.eventually_forall_mem_productionNbhd_one
    [NeZero N] [CompactSpace G.carrier] (hG : G.LieInput)
    {hk : k ≤ C.k} (c : DressedLoopConstants Λ) (bs : ℕ → DressedLoopBounds)
    (hr : ∀ j, 1 ≤ j → j ≤ k → 0 < (bs j).stepRadius) :
    ∀ᶠ U : GField G C.size in 𝓝 1, ∀ W : TermGroup C γ hk,
      PairOn.ofCurrent (C.spacing 0) hG (W.2.dependenceSet (8 * C.M)) U.toConfig ∈
        W.productionNbhd c bs (1 : GField G C.size) := by
  have hstep := eventually_forall_ofCurrent_mem_stepNbhd_one hG C.toScales k c.βd
    c.cF_pos (fun j ↦ (bs j).stepRadius) hr
  filter_upwards [hstep] with U hU W
  apply (W.mem_productionNbhd_iff rfl).2
  exact hU W.1 (W.2.dependenceSet (8 * C.M))

namespace ParameterConstants.TubeSetting

/-- For the bounds of a run the radii in [WL] `eq:step-radius` are positive throughout
the run. Thus all the production neighbourhoods at one in `eq:production-space` contain
the respective restrictions of the physical pair for every field sufficiently near one
on the fixed lattice, simultaneously at all production orders through `k`. -/
theorem eventually_forall_mem_productionNbhd_one [NeZero N] [CompactSpace G.carrier]
    {L : ℕ} {PC : ParameterConstants L} (S : PC.TubeSetting) (hG : G.LieInput)
    {γ : κ → List (Bond S.cubeSystem.size)} {hk : k ≤ S.cubeSystem.k}
    (c : DressedRunConstants Λ PC.A₁ PC.p₀) (x : ℕ → ℝ) {j₀ : ℕ}
    (E : Ensemble (S.cubeSystem.cellNum j₀) G) :
    ∀ᶠ U : GField G S.cubeSystem.size in 𝓝 1, ∀ W : TermGroup S.cubeSystem γ hk,
      PairOn.ofCurrent (S.cubeSystem.spacing 0) hG
        (W.2.dependenceSet (8 * S.cubeSystem.M)) U.toConfig ∈
        W.productionNbhd c.toDressedLoopConstants (S.runBounds c x E)
          (1 : GField G S.cubeSystem.size) := by
  exact TermGroup.eventually_forall_mem_productionNbhd_one hG c.toDressedLoopConstants
    (S.runBounds c x E) fun _ _ hj ↦ S.runBounds_stepRadius_pos x c E (hj.trans hk)

end ParameterConstants.TubeSetting

end CoreLean.WilsonLoop
