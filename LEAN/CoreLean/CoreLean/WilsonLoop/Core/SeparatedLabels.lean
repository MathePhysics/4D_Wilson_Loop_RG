module

public import CoreLean.WilsonLoop.Core.FreeDataRegion
public import CoreLean.WilsonLoop.Core.LabelGaugeGroup
public import CoreLean.WilsonLoop.Core.RLabel
public import CoreLean.WilsonLoop.Core.StepRegions

/-!
# The labels of the construction stay separated

The labels which the steps and the operations `𝐑` form from a label without large fields are
separated (Core, `lem:labels-separated`), have confined relic regions (Core, `lem:relic-reach`(i))
and have isolated relic regions: a relic region `(Y, m)` is far from the rest of `Z_m`.  The three
properties are put together in `Label.IsSpaced`, which every step and every operation preserves.

The isolation bounds the scales of the relic regions in a small and old component `X`: by the shape
of `X` (Core, `def:treated-components`(ii), (iii)) they are at most `h = n - N`.  In the Core this
is part of `def:treated-components`(iv), a condition on the formation of the term.

## Main definitions

* `Label.IsolatedRelics`: every relic region `(Y, m)` has the distance `M R_m a_m` from `Z_m \ Y`.
* `Label.IsSpaced`: a separated label with confined and isolated relic regions.

## Main statements

* `Label.rLabel_separated`: the new label of an operation on a separated label is separated.
* `Label.step_isolatedRelics`, `Label.rLabel_isolatedRelics`: steps and operations keep the relic
  regions isolated.
* `Label.isSpaced_zero`, `Label.IsSpaced.step`, `Label.IsSpaced.rLabel`.
* `Label.IsSmallOld.relic_scale_le_oldOrder`: a relic region in a small and old component of a label
  with isolated relic regions has a scale of at most `h`;
  `Label.IsSmallOld.stageBlockGauge_mem_gaugeGroup_of_isolatedRelics`: so the transformations of the
  stages of such a component belong to the group of the label.

## References

* Core, `def:label` and the paragraphs after it, `def:treated-components`, `lem:labels-separated`,
  `lem:relic-reach`(i), `lem:stage-invariance`.
-/

@[expose] public section

open Finset

namespace CoreLean

namespace WilsonLoop

open Blocks Cubes CubeGrid

namespace Label

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n}

/-! ### Isolated relic regions -/

variable (ℓ) in
/-- A label has *isolated relic regions*: every point of a relic region `(Y, m)` has an
`ℓ^∞`-distance of at least `M R_m a_m` from the rest of the region `Z_m` of large fields.  A relic
region is formed as a component of `Z_m` of the second class, which is free
(Core, `def:treated-components`(v)), and the region `Z_m` only shrinks afterwards. -/
def IsolatedRelics : Prop :=
  ∀ r ∈ ℓ.relics, DistGE (C.M * C.R r.1 * C.L ^ r.1) r.2 (ℓ.Z r.1 \ r.2)

/-- A step keeps isolated relic regions isolated: it adds no relic region and keeps the regions
`Z_m`, `m ≤ n`. -/
theorem step_isolatedRelics {hk : n < C.k} (σ : ℓ.StepChoice hk)
    (hLR : 27 < 8 * C.L * C.R (n + 1)) (h : ℓ.IsolatedRelics) :
    (ℓ.step σ hLR).IsolatedRelics := fun r hr ↦ by
  rw [Z, step_Λ_of_ne _ _ (by have := (ℓ.relic_scale r hr).2; omega)]
  exact h r hr

/-- **An operation keeps isolated relic regions isolated**: a new relic region is a treated
component, which is far from the rest of `Z_n` (`RChoice.distGE`), and the regions `Z_m` shrink. -/
theorem rLabel_isolatedRelics (ρ : ℓ.RChoice) (hLR : 27 < C.L * C.R n) (h : ℓ.IsolatedRelics) :
    (ℓ.rLabel ρ hLR).IsolatedRelics := fun r hr ↦ by
  have hZ {j : ℕ} (hj : j ≤ n) : (ℓ.rLabel ρ hLR).Z j ⊆ ℓ.Z j := by
    refine compl_subset_compl.2 ?_
    rcases hj.lt_or_eq with hj | rfl
    · rw [rLabel_Λ_of_lt _ _ hj]
      exact subset_union_left
    · rw [rLabel_Λ_self]
      exact subset_union_left
  rcases (mem_rLabel_relics ρ hLR).1 hr with ⟨X, hX, rfl⟩ | ⟨hr', -⟩
  · exact (ρ.distGE X (mem_sdiff.1 hX).1).mono le_rfl Subset.rfl
      (sdiff_subset_sdiff (hZ le_rfl) Subset.rfl)
  · exact (h r hr').mono le_rfl Subset.rfl
      (sdiff_subset_sdiff (hZ (ℓ.relic_scale r hr').2) Subset.rfl)

/-! ### The operations keep the labels separated -/

/-- **A treated component is as far from the rest of `Z_j`, `j < n`, as the domain `Ω_{j+1}`**
(Core, the proof of `lem:labels-separated`, (c)): between the two there is a point of the
complement of `Z_n`, which lies in `Ω_{j+1}`. -/
theorem RChoice.distGE_region_Z_sdiff (ρ : ℓ.RChoice) {j D : ℕ} (hj : j < n)
    (h : DistGE D (ℓ.Ω (j + 1)) (ℓ.Z j)) : DistGE D ρ.region (ℓ.Z j \ ρ.region) := by
  intro x hx y hy
  obtain ⟨hyZ, hyρ⟩ := mem_sdiff.1 hy
  obtain ⟨z, hz, hzZ⟩ : ∃ z ∈ siteBox y (dinf x y), z ∉ ℓ.Z n := by
    by_contra! hall
    rcases ρ.subset_or_disjoint_region (isDinfPreconnected_siteBox y (dinf x y)) hall with hs | hd
    · exact hyρ (hs (by simp [mem_siteBox]))
    · exact disjoint_left.1 hd (by simp [mem_siteBox]) hx
  have hzΩ : z ∈ ℓ.Ω (j + 1) :=
    ℓ.toDomainSeq.Ω_anti (by omega) (ℓ.Λ_subset_Ω n (by simpa [Z] using hzZ))
  have h1 := h z hzΩ y hyZ
  have h2 : dinf z y ≤ dinf x y := by simpa [mem_siteBox, dinf_comm] using hz
  omega

/-- **The operations keep the labels separated** (Core, `lem:labels-separated`): the new domains
are `Ω_{j+1} ∪ 𝒵`, and the new regions `Z_j`, `j < n`, are `Z_j \ 𝒵`. -/
theorem rLabel_separated (ρ : ℓ.RChoice) (hLR : 27 < C.L * C.R n) (h : ℓ.Separated) :
    (ℓ.rLabel ρ hLR).Separated := by
  intro j hj hjn
  have hZ : (ℓ.rLabel ρ hLR).Z j = ℓ.Z j \ ρ.region := by
    rw [Z, rLabel_Λ_of_lt _ _ hjn, compl_union, Z, sdiff_eq_inter_compl]
  rw [rLabel_Ω_of_le _ _ hjn, hZ]
  exact distGE_union_left.2 ⟨(h j hj hjn).mono le_rfl Subset.rfl sdiff_subset,
    ρ.distGE_region_Z_sdiff hjn (h j hj hjn)⟩

/-! ### The three properties together -/

variable (ℓ) in
/-- **The properties of the labels of the construction.**  "Spaced" is not a word of the Core: it
stands for "separated, with confined relic regions" (Core, the paragraphs after `def:label`; the
hypotheses of `lem:separated-count`) together with the isolation of the relic regions
(`Label.IsolatedRelics`), which the Core does not state. -/
structure IsSpaced : Prop where
  /-- The domain `Ω_{j+1}` is far from `Z_j`. -/
  separated : ℓ.Separated
  /-- The domains are far from the relic regions of the smaller scales. -/
  confinedRelics : ℓ.ConfinedRelics
  /-- The relic regions are far from the rest of the large fields of their scale. -/
  isolatedRelics : ℓ.IsolatedRelics

/-- The label of the order `0` is spaced. -/
theorem isSpaced_zero : (zero C).IsSpaced where
  separated j _ hj := absurd hj (Nat.not_lt_zero j)
  confinedRelics := ⟨fun j hj hj1 ↦ by omega, fun _ hr ↦ absurd hr (notMem_empty _)⟩
  isolatedRelics _ hr := absurd hr (notMem_empty _)

/-- **The labels which a step forms from a spaced label are spaced** (Core,
`lem:labels-separated`, `lem:relic-reach`(i)). -/
theorem IsSpaced.step (h : ℓ.IsSpaced) {hk : n < C.k} (σ : ℓ.StepChoice hk)
    (hLR : 27 < 8 * C.L * C.R (n + 1)) : (ℓ.step σ hLR).IsSpaced where
  separated := step_separated σ hLR h.separated
  confinedRelics := step_confinedRelics σ hLR h.confinedRelics
  isolatedRelics := step_isolatedRelics σ hLR h.isolatedRelics

/-- **The label which an operation forms from a spaced label is spaced** (Core,
`lem:labels-separated`, `lem:relic-reach`(i)). -/
theorem IsSpaced.rLabel (h : ℓ.IsSpaced) (ρ : ℓ.RChoice) (hLR : 27 < C.L * C.R n) :
    (ℓ.rLabel ρ hLR).IsSpaced where
  separated := rLabel_separated ρ hLR h.separated
  confinedRelics := rLabel_confinedRelics ρ hLR h.confinedRelics
  isolatedRelics := rLabel_isolatedRelics ρ hLR h.isolatedRelics

/-! ### The relic regions in a small and old component -/

/-- **The relic regions in a small and old component have scales of at most `h`** (the consequence
of Core, `def:treated-components`(iv) for the relic regions, here by (ii), (iii) and the isolation
of the relic regions): for `h < j ≤ n` the set `Z_j ∩ X = W_{j-1}^{∼10}` is connected, so an
isolated relic region of the scale `j` in `X` is all of it; but its part `W_{j-1}^{∼8}` lies
outside `Ω_j`, and a relic region lies in the domain of its scale. -/
theorem IsSmallOld.relic_scale_le_oldOrder {P : OperationParams}
    {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : ℓ.IsSmallOld P X) (hℓ : ℓ.IsolatedRelics)
    {r : ℕ × Finset (Site C.size)} (hr : r ∈ ℓ.relics)
    (hrX : r.2 ⊆ (C.pi n ℓ.ord_le).unionSites X) : r.1 ≤ P.oldOrder n := by
  by_contra! hlt
  obtain ⟨j, hj⟩ : ∃ j, r.1 = j + 1 := ⟨r.1 - 1, by omega⟩
  have hjn : j < n := by have := (ℓ.relic_scale r hr).2; omega
  have hhj : P.oldOrder n ≤ j := by omega
  have hZ := hX.Z_inter j hhj hjn
  have hrZ : r.2 ⊆ ℓ.Z (j + 1) ∩ (C.pi n ℓ.ord_le).unionSites X :=
    subset_inter (hj ▸ ℓ.relic_subset_Z hr) hrX
  obtain ⟨y, hy⟩ := (ℓ.relic_box r hr).nonempty
  -- the set `Z_{j+1} ∩ X` is connected
  have hconn : IsDinfPreconnected (ℓ.Z (j + 1) ∩ (C.pi n ℓ.ord_le).unionSites X) :=
    (C.isRelicBox_of_isBox (hjn.trans_le ℓ.ord_le) (hZ ▸ isUnion_oldNbhd hjn 10) ⟨y, hrZ hy⟩
      (hX.isBox_inter _ (by omega) hjn) (hX.inCube_inter _ (by omega) hjn)).isDinfPreconnected
  have hsub : ℓ.Z (j + 1) ∩ (C.pi n ℓ.ord_le).unionSites X ⊆ r.2 := by
    refine (hconn.subset_or_disjoint_of_distGE inter_subset_left
      (hj ▸ (hℓ r hr).mono (C.one_le_M_mul_R_mul_pow _) Subset.rfl Subset.rfl)).resolve_right
      fun hd ↦ disjoint_left.1 hd (hrZ hy) hy
  -- the part `W_j^{∼8}` of it is not empty and lies outside `Ω_{j+1}`
  obtain ⟨z, hz⟩ := (hX.inter_Z_nonempty hhj hjn.le).mono (inter_Z_subset_oldNbhd hjn 8)
  have hzΩ : z ∈ ℓ.Ω (j + 1) :=
    hj ▸ ℓ.relic_subset_Ω r hr (hsub (hZ ▸ oldNbhd_mono (by norm_num) hz))
  rw [← hX.sdiff_Ω j hhj hjn] at hz
  exact (mem_sdiff.1 hz).2 hzΩ

/-- **The transformations `ũ` of the stages of a small and old component belong to the group `𝒢(ℓ)`
of a label with isolated relic regions** (Core, the proof of `lem:stage-invariance`). -/
theorem IsSmallOld.stageBlockGauge_mem_gaugeGroup_of_isolatedRelics {N : ℕ} {G : GaugeGroup N}
    {P : OperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : ℓ.IsSmallOld P X)
    (hℓ : ℓ.IsolatedRelics) {j : ℕ} {hj : j < n} (u : ℓ.stageGaugeSites P X j hj → G.carrier) :
    ℓ.stageBlockGauge P X j hj u ∈ ℓ.gaugeGroup G :=
  hX.stageBlockGauge_mem_gaugeGroup (fun _ hr hrX ↦ hX.relic_scale_le_oldOrder hℓ hr hrX) u

end Label

end WilsonLoop

end CoreLean
