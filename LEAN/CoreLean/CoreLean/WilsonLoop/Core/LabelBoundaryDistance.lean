module

public import CoreLean.WilsonLoop.Core.LabelBoundaryRegion
public import CoreLean.WilsonLoop.Core.StepRegionDistance
public import CoreLean.WilsonLoop.Core.LabelBoundaryField
public import CoreLean.WilsonLoop.Core.CubeSystemSides

/-!
# The boundary region of a label near the domains of its minimal sequence
-/


@[expose] public section

open Finset

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ}


namespace BoundaryParams

variable {C : CubeSystem} {G : GaugeGroup N} (P : BoundaryParams C G)

end BoundaryParams


namespace Label

variable {C : CubeSystem} {G : GaugeGroup N} [CompactSpace G.carrier] {ord : ℕ}

variable (P : BoundaryParams C G) (ℓ : Label C ord) (n : ℕ) (hn : n + 1 ≤ C.k)

variable {P ℓ n hn}

/-! #### The collar of the new domain of a step in `𝖸` -/

omit [CompactSpace G.carrier] in
/-- **The collar of the new domain of a step lies deep in `𝖸`** (Core, `def:step-regions` and the
remark after it, as in the proofs of `lem:boundary-covariance`(i) and `prop:boundary-change`(iii)):
for a label formed by a step, a set of sites within `d` of `Ω_{n+1}` and within `d'` of its
complement is at the distance `D` from the complement of `𝖸 = (Λ_n ∩ Ω₁^∼) \ Λ_{n+1}`, if
`D + d ≤ M R_{n+1} a_{n+1}` and `D + d' ≤ 2 M R_{n+1} a_{n+1}`.  The new domain `Ω_{n+1}` is at
the distance `M R_{n+1} a_{n+1}` from the complement of `Λ_n ∩ Ω₁^∼`
(`distGE_compl_boundaryRegion_step`), and `Λ_{n+1} ⊆ Ω_{n+1}^{∼-2}` at the distance
`2 M R_{n+1} a_{n+1}` from the complement of `Ω_{n+1}` (`distGE_step_Λ_succ_compl_Ω_succ`). -/
theorem distGE_compl_boundaryRegion_of_subset_siteNbhd {ℓ₀ : Label C n} {hk : n < C.k}
    {σ : ℓ₀.StepChoice hk} {hLR : 27 < 8 * C.L * C.R (n + 1)} {D d d' : ℕ}
    (hd : D + d ≤ (C.r (n + 1) hk).side) (hd' : D + d' ≤ 2 * (C.r (n + 1) hk).side)
    {A : Finset (Site C.size)} (hA : A ⊆ siteNbhd ((ℓ₀.step σ hLR).Ω (n + 1)) d)
    (hA' : A ⊆ siteNbhd ((ℓ₀.step σ hLR).Ω (n + 1))ᶜ d') :
    DistGE D ((ℓ₀.step σ hLR).boundaryRegion n)ᶜ A :=
  distGE_compl_boundaryRegion_step hd hA
    ((distGE_step_Λ_succ_compl_Ω_succ.symm.mono hd' Subset.rfl Subset.rfl).siteNbhd.mono le_rfl
      hA' Subset.rfl)

omit [CompactSpace G.carrier] in
/-- **The collar of the new domain of a step lies in the domains of the minimal sequence of `𝖸`**
(Core, the remark after `def:minimal-sequence`, with `def:step-regions`(vi)): for a label formed by
a step, a site within `d` of `Ω_{n+1}` and within `d'` of its complement lies in `𝖸 ∩ Ω_m(𝖸)`, if
the depth `t_m` of `Ω_m(𝖸)` satisfies `t_m + d ≤ M R_{n+1} a_{n+1}` and
`t_m + d' ≤ 2 M R_{n+1} a_{n+1}`: it is at the distance `t_m` from `𝖸ᶜ`
(`distGE_compl_boundaryRegion_of_subset_siteNbhd`, `mem_minimalDomain_of_distGE`). -/
theorem mem_boundaryRegion_inter_minimalDomain_of_dinf_le {ℓ₀ : Label C n} {hk : n < C.k}
    {σ : ℓ₀.StepChoice hk} {hLR : 27 < 8 * C.L * C.R (n + 1)} {eMc M₁ m : ℕ}
    (hm : eMc + m ≤ C.mT + C.k) {d d' : ℕ}
    (hd : minimalDepth C.toScales eMc M₁ m + d ≤ (C.r (n + 1) hk).side)
    (hd' : minimalDepth C.toScales eMc M₁ m + d' ≤ 2 * (C.r (n + 1) hk).side)
    {x y y' : Site C.size} (hy : y ∈ (ℓ₀.step σ hLR).Ω (n + 1)) (hyx : Blocks.dinf y x ≤ d)
    (hy' : y' ∉ (ℓ₀.step σ hLR).Ω (n + 1)) (hy'x : Blocks.dinf y' x ≤ d') :
    x ∈ (ℓ₀.step σ hLR).boundaryRegion n ∩
      minimalDomain C.toScales eMc M₁ ((ℓ₀.step σ hLR).boundaryRegion n) m := by
  refine mem_inter.2 ⟨?_, mem_minimalDomain_of_distGE hm <|
    distGE_compl_boundaryRegion_of_subset_siteNbhd hd hd'
      (singleton_subset_iff.2 (mem_siteNbhd.2 ⟨y, hy, by rwa [Blocks.dinf_comm]⟩))
      (singleton_subset_iff.2 (mem_siteNbhd.2 ⟨y', mem_compl.2 hy', by rwa [Blocks.dinf_comm]⟩))⟩
  exact mem_boundaryRegion_step_of_dinf_le hy (by rw [Blocks.dinf_comm]; omega)
    (notMem_step_Λ_succ_of_dinf_le hy' (by rw [Blocks.dinf_comm]; omega))

/-! #### The set `𝖲` and the boundary field with values in `𝔤` -/

variable {P : BoundaryParams C G} {ℓ : Label C ord} {n : ℕ} {hn : n + 1 ≤ C.k}

end Label


namespace Label.Formation

variable {C : CubeSystem} {G : GaugeGroup N} [CompactSpace G.carrier]

variable (P : BoundaryParams C G)

variable {P}

end Label.Formation

end WilsonLoop

end CoreLean

end
