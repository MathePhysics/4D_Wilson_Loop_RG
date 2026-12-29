module

public import CoreLean.PropagatorsCorCovariance
public import CoreLean.RetainedCriticalSupportedCharts
public import CoreLean.RetainedVariationalSupportedGeometry
public import CoreLean.WilsonLoop.Core.FreeHessianBase
public import CoreLean.WilsonLoop.Lattice.CurrentLie
public import CoreLean.ZoneCone

/-!
# Wide regularity along the line of the free Hessian

## Main statements

* `IsFreeHessianBase.regWide` gives the regularity of the pure gauge.
* `IsFreeHessianBase.regCovFieldOn` and `norm_smul_freeHessianCurrent_le`
  give the two bounds along the complex line.

## Implementation notes

The support determines the current on bonds whose six plaquettes belong to it.
Continue this current by zero. On a bond crossing a layer boundary the current
bound uses the largest layer containing **both** ends, as in the definition of
regularity. The wide class can be taken at any block size, in particular `M₁`.

## References

Core, `def:support`(i), `def:regular-pairs`(ii)–(iv), `eq:regular-complex`,
`lem:free-hessian` (the base and the comparison).
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices LatticePaths WalkLocal PairConcrete RetainedVariational RelativeAverage

variable {N : ℕ} {G : GaugeGroup N} {S : SeqDom}

local notation "Fine" => Site (SequenceAverages.N0 S)

/-- The current of a supported field on the bonds of `def:support`(i),
extended by zero where the support does not determine the six plaquettes. -/
def freeHessianCurrent (hG : G.LieInput) {W : Set Fine} (Ue : SupportedConfig S W N) :
    Form1 N (SequenceAverages.N0 S) :=
  fun i ↦ {x | SupportCont.Six (PlaqIn W) i x}.indicator
    (current (aC S) hG (supportedConfigValue S W Ue) i)

variable {W : Set (Site (SequenceAverages.N0 S))} {Ue : SupportedConfig S W N}

namespace IsFreeHessianBase

variable {α : ℝ} {w : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ}
  {A : Form1 N (SequenceAverages.N0 S)}
  (h : IsFreeHessianBase G S W Ue α w A)

include h

/-- At one the configuration on the line restricts to the free minimiser
(Core `lem:free-hessian`). -/
theorem eq_restrictSupport_one :
    Ue = restrictSupport S W (retainedPairDiscField S (oneC.gauge w) A 1) := by
  simpa only [retainedPairDiscField, retainedPairDiscRelative, one_smul] using h.eq_move

/-- The pure gauge is a gauge field on the torus (Core `lem:free-hessian`). -/
theorem isGField : LatticeKappa.IsGField G (oneC.gauge w) :=
  fun _ x ↦ G.carrier.mul_mem (G.carrier.mul_mem (h.gauge_mem x) G.carrier.one_mem)
    (G.carrier.inv_mem (h.gauge_mem _))

/-- The pure gauge is regular with constant zero on every wide class
(Core `def:regular-pairs`(ii), `lem:free-hessian`). -/
theorem regWide (m : ℕ) : S.toDomSeq.RegWide G m (oneC.gauge w) 0 Set.univ :=
  regWide_gauge_of_mem (RetainedSmallField.regWide_oneC S m Set.univ) w h.gauge_mem

/-- The field bound in layer units (Core `eq:background-bounds`). -/
theorem spacing_mul_norm_le [NeZero N] (i : Fin 4) (x : Fine) :
    vectorBlockSpacing S x * ‖A i x‖ ≤ α :=
  (vectorBlockSpacing_mul_norm_le_landauFieldNorm (oneC.gauge w) A i x).trans h.norm_le

/-- The first-difference bound in layer units (Core `eq:background-bounds`). -/
theorem spacing_sq_mul_norm_Dfw_le [NeZero N] (j i : Fin 4) (x : Fine) :
    vectorBlockSpacing S x ^ 2 * ‖Dfw (aC S) (oneC.gauge w) j (A i) x‖ ≤ α :=
  (vectorBlockSpacing_sq_mul_norm_Dfw_le_landauFieldNorm (oneC.gauge w) A j i x).trans h.norm_le

/-- The relative field at `z` has regularity constant `‖z‖ α`
(Core `lem:free-hessian`, `eq:regular-complex`). -/
theorem regCovFieldOn [NeZero N] (z : ℂ) :
    RegCovFieldOn S Set.univ (oneC.gauge w) (retainedPairDiscRelative S A z) (‖z‖ * α) := by
  simpa only [retainedPairDiscRelative, smul_comm (aC S) z] using
    regCovFieldOn_scale (reg_cov_field_of_landau_norm S (oneC.gauge w) A h.norm_le) z

/-- The relative field at `z` takes values in the complexified Lie algebra
(Core `def:regular-pairs`(iii)). -/
theorem relative_mem_lieC (hG : G.LieInput) (z : ℂ) (i : Fin 4) (x : Fine) :
    retainedPairDiscRelative S A z i x ∈ G.lieC :=
  (G.lieCSubmodule hG).smul_mem (aC S)
    ((G.lieCSubmodule hG).smul_mem z (G.lie_subset_lieC (h.real i x)))

end IsFreeHessianBase

/-- On a bond whose six plaquettes are in the support, the extended current
equals the current of the configuration (Core `def:support`(i)). -/
theorem freeHessianCurrent_eq (hG : G.LieInput) (Ue : SupportedConfig S W N)
    {i : Fin 4} {x : Fine} (hx : SupportCont.Six (PlaqIn W) i x) :
    freeHessianCurrent hG Ue i x = current (aC S) hG (supportedConfigValue S W Ue) i x :=
  Set.indicator_of_mem hx _

/-- Off the bonds of `def:support`(i) the extended current vanishes. -/
theorem freeHessianCurrent_eq_zero (hG : G.LieInput) (Ue : SupportedConfig S W N)
    {i : Fin 4} {x : Fine} (hx : ¬ SupportCont.Six (PlaqIn W) i x) :
    freeHessianCurrent hG Ue i x = 0 :=
  Set.indicator_of_notMem hx _

/-- The second entry of the pair takes values in the complexified Lie algebra
(Core `def:regular-pairs`(iv), `def:current`). -/
theorem smul_freeHessianCurrent_mem_lieC (hG : G.LieInput) (hU : ∀ b, Ue b ∈ G.carrier)
    (z : ℂ) (i : Fin 4) (x : Fine) : (z • freeHessianCurrent hG Ue) i x ∈ G.lieC := by
  refine (G.lieCSubmodule hG).smul_mem z (G.lie_subset_lieC ?_)
  by_cases hx : SupportCont.Six (PlaqIn W) i x
  · rw [freeHessianCurrent_eq hG Ue hx]
    exact current_mem_lie_of_isGField hG rfl (supportedConfigValue_isGField S G W Ue hU) i x
  rw [freeHessianCurrent_eq_zero hG Ue hx]
  exact G.zero_mem_lie

/-- The second entry at `z` has constant `‖z‖ γ` on every bond of `Ω_j`
(Core `def:regular-pairs`(iv), `lem:free-hessian`). -/
theorem norm_smul_freeHessianCurrent_le {hG : G.LieInput} {γ : ℝ}
    (hreg : SupportedRegularField S hG W Ue γ) (hγ : 0 ≤ γ) (z : ℂ) {j : ℕ} (hj : j ≤ S.k)
    (i : Fin 4) (x : Fine) (hx : x ∈ S.toDomSeq.Ω j) (hy : x + unit _ i ∈ S.toDomSeq.Ω j) :
    ‖(z • freeHessianCurrent hG Ue) i x‖ ≤ ‖z‖ * γ / sp S.L S.k j ^ 3 := by
  rw [Pi.smul_apply, Pi.smul_apply, norm_smul, mul_div_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg z)
  by_cases hs : SupportCont.Six (PlaqIn W) i x
  · obtain ⟨ν, hν⟩ := exists_ne i
    have hp := (hs ν hν).1
    rw [freeHessianCurrent_eq hG Ue hs]
    exact (hreg.2 j hj).2 i x ⟨hp.1, hx⟩ ⟨hp.2.2.1, hy⟩ hs
  rw [freeHessianCurrent_eq_zero hG Ue hs, norm_zero]
  exact div_nonneg hγ (pow_nonneg (sp_pos S.Lpos _).le _)

end CoreLean.WilsonLoop
