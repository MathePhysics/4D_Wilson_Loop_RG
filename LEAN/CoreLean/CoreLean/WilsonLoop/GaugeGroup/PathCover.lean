module

public import CoreLean.WilsonLoop.ForMathlib.Topology.Covering.Finite
public import CoreLean.WilsonLoop.ForMathlib.Topology.Covering.Kernel
public import CoreLean.WilsonLoop.ForMathlib.Topology.Covering.PathCover
public import CoreLean.WilsonLoop.GaugeGroup.CoverCharacter
public import CoreLean.WilsonLoop.GaugeGroup.ExpChartIdentity
public import Mathlib.Analysis.Normed.Module.Connected

/-!
# Local contractibility and the path cover of a gauge group

## Main statements

* `CoreLean.GaugeGroup.stronglyLocallyContractibleSpace`: a compact gauge group has a basis
  of contractible neighbourhoods.
* `CoreLean.GaugeGroup.finite_fundamentalGroup_of_isSimple`: Weyl's finiteness theorem
  for a simple Lie algebra, the input to compactness of the cover in [FV] `sec:flux`.

## Implementation notes

By Core `lem:logarithm`(ii), translated exponentials map neighbourhoods of zero onto
neighbourhoods of any group element. On a sufficiently small closed ball this continuous
map is injective, hence a homeomorphism onto its image by compactness.

The endpoint projection is therefore a covering. Its kernel is finitely generated and
every real character of the kernel extends continuously to the path cover. Simplicity
forces the extension to vanish, so the kernel is finite. Monodromy identifies the
fundamental group with the opposite group of the kernel.
-/

@[expose] public section

open Filter Metric Set Topology
open scoped Matrix.Norms.L2Operator

namespace CoreLean.GaugeGroup

open LieSpace

variable {N : ℕ} (G : GaugeGroup N) [CompactSpace G.carrier]

/-- Small exponential balls give a basis of contractible neighbourhoods, by Core
`lem:logarithm`(ii). In particular the group is locally path connected. -/
instance stronglyLocallyContractibleSpace : StronglyLocallyContractibleSpace G.carrier where
  contractible_basis k := by
    let hG := G.lieInput_of_compactSpace
    let f : LieSpace hG → G.carrier := fun X ↦ expChart X * k
    have hf : Continuous f := continuous_expChart.mul continuous_const
    have hm : map f (𝓝 0) = 𝓝 k := map_expChart_mul_nhds_zero k
    have hπ : {X : LieSpace hG | ‖val X‖ < Real.pi} ∈ 𝓝 0 :=
      (continuous_val.norm.continuousAt.eventually_lt continuousAt_const
        (by simpa using Real.pi_pos))
    rw [hasBasis_self]
    intro U hU
    rw [← hm, mem_map] at hU
    obtain ⟨r, hr, hsub⟩ := nhds_basis_closedBall.mem_iff.mp (inter_mem hU hπ)
    let B := closedBall (0 : LieSpace hG) r
    have hinj : InjOn f B := fun _ hx _ hy he ↦
      injOn_expChart (hsub hx).2 (hsub hy).2 (mul_right_cancel he)
    let e := Equiv.Set.imageOfInjOn f B hinj
    have he : Continuous e :=
      (hf.comp continuous_subtype_val).subtype_mk _
    have hc : ContractibleSpace B := contractibleSpace_closedBall hr.le
    refine ⟨f '' B, ?_, he.homeoOfEquivCompactToT2.contractibleSpace_iff.mp hc,
      image_subset_iff.mpr fun _ hx ↦ (hsub hx).1⟩
    rw [← hm]
    exact image_mem_map (closedBall_mem_nhds _ hr)

/-- **Weyl's theorem** for the groups of [FV] `sec:flux`. A compact connected matrix
group is a Lie group, and a simple Lie algebra is semisimple. See Knapp, *Lie Groups
Beyond an Introduction*, Chapter IV, on the fundamental group of a compact connected
semisimple group. -/
theorem finite_fundamentalGroup_of_isSimple [ConnectedSpace G.carrier] (hsimple : G.IsSimple) :
    Finite (FundamentalGroup G.carrier 1) := by
  have hp := PathCover.isCoveringMap_proj_of_stronglyLocallyContractibleSpace G.carrier
  have : PathConnectedSpace G.carrier := pathConnectedSpace_iff_connectedSpace.mpr inferInstance
  have hs := PathCover.surjective_proj G.carrier
  have := hp.finite_ker_of_forall_hom_real_eq_one hs
    (hsimple.hom_real_eq_one_of_isCoveringMap hp hs)
  have := PathCover.simplyConnectedSpace hp
  have e := (hp.isQuotientCoveringMap_ker hs).fundamentalGroupEquiv
    (⟨1, map_one _⟩ : PathCover.proj G.carrier ⁻¹' {1})
  exact Finite.of_equiv _ (MulOpposite.opEquiv.trans e.symm.toEquiv)

end CoreLean.GaugeGroup
