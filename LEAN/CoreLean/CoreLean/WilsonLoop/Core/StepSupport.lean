module

public import CoreLean.WilsonLoop.Core.Density
public import CoreLean.WilsonLoop.Core.EnlargeSites
public import CoreLean.WilsonLoop.Core.LabelBoundaryRegion
public import CoreLean.WilsonLoop.Core.SupportEnlarge

/-!
# The support of a step — `lem:step-term`, `thm:step-identity`

The Core (`Continuum Limit Drafts/BALABAN_CORE.tex`) applies `thm:step-identity` to a term of `ϱ_n`
with a support `W(Ω_{n+1})` of the sequence of each region `Ω_{n+1}` of the step.  In the proof of
`lem:step-term` it is the support `W⁺ = Ω₁^{∼2}` of the label (`def:density`(i)), on which the data
are regular by `prop:history-regular`(i) and "which contains `Ω^∼_{n+1}` and `Λ_n`".

At the order `0` the label has no domain `Ω₁` and `W⁺ = 𝕋`, while the data are the field `V₀` of
`ϱ₀`, which is regular only where the tests of the step pass.  There the Core takes `W = Ω₁^∼`,
"formed with the cubes of `𝗋₁`", on which `V₀` is regular by `lem:old-tests`(i) (the third remark
after that lemma, which adds that this set is larger than the support of the new label).  It is
empty for `Ω₁ = ∅`, the region of the fields none of whose tests need pass, so that nothing is asked
of them.

## Main definitions

* `Label.supportOfLayers`: `Ω₁^{∼k}`, `k ≥ 1`, as a support of the sequence of the label, for
  numbers `M₁ ≤ M L`, `R₂ M₁ a₁ ≤ M a₁`.
* `Label.stepSupport`: the set `W(Ω_{n+1})`: `Ω₁^∼` at the order `0` and `W⁺` at the orders `n ≥ 1`.

## Main statements

* `Label.Λ_subset_supportPlus`, `Label.unionSites_enlarge_subset_supportPlus`: `Λ_n ⊆ W⁺` and
  `Ω^∼_{n+1} ⊆ W⁺`.
* `Label.exists_support_toDomainSeq_eq_support_of_le`,
  `Label.exists_support_toDomainSeq_eq_supportPlus_of_le`: `W` and `W⁺` are supports of the
  sequence of the label, for numbers `M₁ ≤ M L`, `R₂ M₁ a₁ ≤ M a₁`.
* `Label.exists_support_toDomainSeq_eq_support`: `W` is a support of the sequence of the label, for
  the numbers of a density.
* `Label.exists_support_toDomainSeq_eq_supportPlus`,
  `Label.exists_support_stepSeq_eq_supportPlus_of_one_le`: `W⁺` is a support of the sequence of the
  label, and of that of a step at the orders `n ≥ 1`.
* `Label.exists_support_stepSeq_eq_stepSupport`: `stepSupport` is a support of the sequence of the
  step (`def:support`), for the numbers of a density; at the orders `n ≥ 1` since `W⁺` is a support
  of the sequence of the label (`Label.exists_support_toDomainSeq_eq_supportPlus`), which has the
  domain `Ω₁` of the step.
* `Label.unionSites_enlarge_subset_stepSupport`, `Label.Λ_subset_stepSupport`: it contains
  `Ω^∼_{n+1}`, and `Λ_n` at the orders `n ≥ 1`: the clauses of `lem:old-tests` and of
  `prop:boundary-change`.
* `Label.boundaryHull_subset_stepSupport`: it contains `Λ_n ∩ Ω₁^∼`, the region of the boundary
  field; at the order `0` the two are equal (`Label.boundaryHull_eq_stepSupport`).
* `Label.stepSupport_subset_supportPlus`: it lies in `W⁺`.
* `Label.supportPlus_step_subset_stepSupport`: it contains the support `W⁺` of the new label.
* `Label.stepSupport_zero_eq_empty`: the support of the first step to the region `Ω₁ = ∅`
  (`Label.empty_mem_newRegions`) is empty.

## References

* Core, `lem:step-term` and its proof ("The identity of the step"), `thm:step-identity`,
  `def:support`, `def:density`(i), `def:label`, `prop:boundary-change`, `lem:old-tests`,
  `eq:layer-condition`, `eq:block-size`.
-/

@[expose] public section

open Finset

noncomputable section

namespace CoreLean

namespace WilsonLoop

open Cubes CubeGrid

variable {N : ℕ} {C : CubeSystem} {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N]

/-! ### The numbers of a density -/

/-- **`R₂ M₁ a₁ ≤ M a₁`**, in units of `a₀`, from `L R₂ M₁ ≤ M_c` and `M_c ≤ L^{-2} M` (Core,
`eq:layer-condition`, `eq:block-size`), with `M₁ = L^{eM₁}` and `M_c = L^{eMc}`: the width of the
collar of a support (`def:support`) is at most the side of a cube of `π₁`. -/
theorem CubeSystem.R₂_mul_pow_mul_L_le_of_le (C : CubeSystem) {R₂ eM₁ eMc : ℕ}
    (h : C.L * R₂ * C.L ^ eM₁ ≤ C.L ^ eMc) (he : eMc + 2 ≤ C.eM) :
    R₂ * C.L ^ eM₁ * C.L ≤ C.L ^ (C.eM + 1) :=
  calc R₂ * C.L ^ eM₁ * C.L = C.L * R₂ * C.L ^ eM₁ := by ring
    _ ≤ C.L ^ eMc := h
    _ ≤ C.L ^ (C.eM + 1) := Nat.pow_le_pow_right C.L_pos (by omega)

namespace DensityConstants

variable (c : DensityConstants C G)

/-- `M₁ ≤ M_c` for the numbers of a density, as powers of `L` (Core, `eq:layer-condition`): the
exponent form of `DensityConstants.M₁_le`. -/
theorem eM₁_le_eMc : c.minimiser.eM₁ ≤ c.eMc :=
  (Nat.pow_le_pow_iff_right c.minimiser.one_lt_L).1 c.M₁_le

variable {c} in
/-- `M₁ ≤ L^{m_𝕋 + k}` for the numbers of a density: `M₁ ≤ M_c ≤ L^{m_𝕋}`. -/
theorem eM₁_le : c.minimiser.eM₁ ≤ C.mT + C.k :=
  c.eM₁_le_eMc.trans (c.heMc.trans (Nat.le_add_right _ _))

/-- `R₂ M₁ a₁ ≤ M a₁` for the numbers of a density, in units of `a₀`: the width of the collar of a
support (Core, `def:support`) is at most the side of a cube of `π₁`
(`CubeSystem.R₂_mul_pow_mul_L_le_of_le`). -/
theorem R₂_mul_pow_eM₁_mul_L_le :
    c.minimiser.R₂ * C.L ^ c.minimiser.eM₁ * C.L ≤ C.L ^ (C.eM + 1) :=
  C.R₂_mul_pow_mul_L_le_of_le c.L_mul_R₂_mul_M₁_le c.eMc_add_two_le

/-- `M₁ ≤ M L` for the numbers of a density, as powers of `L`: `M₁ ≤ M_c ≤ L^{-2} M`. -/
theorem eM₁_le_eM_add_one : c.minimiser.eM₁ ≤ C.eM + 1 := by
  have := c.eM₁_le_eMc; have := c.eMc_add_two_le; omega

end DensityConstants

namespace Label

variable {n : ℕ}

/-! ### The support `W⁺` and the regions of a label -/

/-- **`Λ_n ⊆ W⁺`** (Core, the proof of `lem:step-term`: "the support `W⁺`, which contains
`Ω^∼_{n+1}` and `Λ_n`"): `Λ_n ⊆ Ω_n ⊆ Ω₁ ⊆ W ⊆ W⁺` at the orders `n ≥ 1`, and `W⁺ = 𝕋` at the
order `0`. -/
theorem Λ_subset_supportPlus (ℓ : Label C n) : ℓ.Λ n ⊆ ℓ.supportPlus := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [ℓ.supportPlus_of_ord_eq_zero rfl]
    exact subset_univ _
  exact (ℓ.Λ_subset_Ω_one hn).trans <|
    (ℓ.Ω_one_subset_support (by omega)).trans ℓ.support_subset_supportPlus

/-- **`Ω^∼_{n+1} ⊆ W⁺`** for every region `Ω_{n+1}` of a step (Core, the proof of
`lem:step-term`): `Ω^∼_{n+1} ⊆ Λ_n` (`unionSites_enlarge_newΩ_subset_Λ`) and
`Λ_subset_supportPlus`. -/
theorem unionSites_enlarge_subset_supportPlus (ℓ : Label C n) {hk : n < C.k}
    (Ω : ℓ.newRegions hk) :
    (C.r (n + 1) hk).unionSites (Cubes.enlarge (Ω : Finset (C.r (n + 1) hk).Idx)) ⊆
      ℓ.supportPlus := by
  obtain ⟨P, -, Q, -, hPQ⟩ := mem_newRegions.1 Ω.2
  rw [← hPQ]
  exact (ℓ.unionSites_enlarge_newΩ_subset_Λ hk).trans ℓ.Λ_subset_supportPlus

/-! ### The supports of the sequences of a label and of a step -/

variable (c : DensityConstants C G) {hk : n < C.k}

/-- **`Ω₁^{∼k}`, `k ≥ 1`, is a support of the sequence of a label** of an order `n ≥ 1` (Core,
`def:support`, by the argument of `def:label` for `W = Ω₁^∼`), for numbers `M₁ = L^{eM₁}`, `R₂` with
`M₁ ≤ M L` and `R₂ M₁ a₁ ≤ M a₁`: `DomainSeq.Support.ofEnlargeIter` for the grid `π₁`.  A union
of cubes of `π₁` is one of cubes of `π^{M₁}_0`, and one layer is as wide as the collar.  `W` is the
case `k = 1` and `W⁺` the case `k = 2`.  The numbers of a density satisfy the two conditions
(`DensityConstants.eM₁_le_eM_add_one`, `DensityConstants.R₂_mul_pow_eM₁_mul_L_le`).  For a
sequence whose first domain lies in `Ω₁`, such as that of a step, use
`DomainSeq.Support.ofΩOneSubset`. -/
def supportOfLayers (ℓ : Label C n) (hn : 1 ≤ n) {eM₁ R₂ : ℕ} {heM₁ : eM₁ ≤ C.mT + C.k}
    (he : eM₁ ≤ C.eM + 1) (hR : R₂ * C.L ^ eM₁ * C.L ≤ C.L ^ (C.eM + 1)) {k : ℕ} (hk : 1 ≤ k) :
    ℓ.toDomainSeq.Support eM₁ heM₁ R₂ :=
  .ofEnlargeIter (C.pi 1 (hn.trans ℓ.ord_le)) (Scales.grid_side_dvd _ _ he)
    (ℓ.isUnion_Ω 1 hn).unionSites_inner.superset k (hR.trans (Nat.le_mul_of_pos_right _ hk))

@[simp]
theorem supportOfLayers_sites (ℓ : Label C n) (hn : 1 ≤ n) {eM₁ R₂ : ℕ} {heM₁ : eM₁ ≤ C.mT + C.k}
    (he : eM₁ ≤ C.eM + 1) (hR : R₂ * C.L ^ eM₁ * C.L ≤ C.L ^ (C.eM + 1)) {k : ℕ} (hk : 1 ≤ k) :
    (ℓ.supportOfLayers hn (heM₁ := heM₁) he hR hk).sites =
      (C.pi 1 (hn.trans ℓ.ord_le)).unionSites
        (Cubes.enlargeIter k ((C.pi 1 (hn.trans ℓ.ord_le)).inner (ℓ.Ω 1))) :=
  rfl

/-- **`W⁺` is a support of the sequence of the label** (Core, `def:density`(i), "which is a support
of the sequence of the label as well"), for numbers `M₁ = L^{eM₁}`, `R₂` with `M₁ ≤ M L` and
`R₂ M₁ a₁ ≤ M a₁`: at the order `0`, `W⁺ = 𝕋`; at the orders `n ≥ 1`, `W⁺ = Ω₁^{∼2}`
(`Label.supportOfLayers`). -/
theorem exists_support_toDomainSeq_eq_supportPlus_of_le (ℓ : Label C n) {eM₁ R₂ : ℕ}
    (heM₁ : eM₁ ≤ C.mT + C.k) (he : eM₁ ≤ C.eM + 1) (hR : R₂ * C.L ^ eM₁ * C.L ≤ C.L ^ (C.eM + 1)) :
    ∃ W : ℓ.toDomainSeq.Support eM₁ heM₁ R₂, W.sites = ℓ.supportPlus := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨DomainSeq.Support.univ _ _ _ _, (ℓ.supportPlus_of_ord_eq_zero rfl).symm⟩
  · exact ⟨ℓ.supportOfLayers hn he hR one_le_two, (ℓ.supportPlus_of_one_le hn).symm⟩

/-- **`W` is a support of the sequence of the label** (Core, `def:label`: "it is a support of the
sequence (ii) in the sense of `def:support`"), for numbers `M₁ = L^{eM₁}`, `R₂` with `M₁ ≤ M L` and
`R₂ M₁ a₁ ≤ M a₁`: at the order `0`, `W = 𝕋`; at the orders `n ≥ 1`, `W = Ω₁^∼`
(`Label.supportOfLayers` with one layer). -/
theorem exists_support_toDomainSeq_eq_support_of_le (ℓ : Label C n) {eM₁ R₂ : ℕ}
    (heM₁ : eM₁ ≤ C.mT + C.k) (he : eM₁ ≤ C.eM + 1) (hR : R₂ * C.L ^ eM₁ * C.L ≤ C.L ^ (C.eM + 1)) :
    ∃ W : ℓ.toDomainSeq.Support eM₁ heM₁ R₂, W.sites = ℓ.support := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨DomainSeq.Support.univ _ _ _ _, (ℓ.support_of_ord_eq_zero rfl).symm⟩
  · exact ⟨ℓ.supportOfLayers hn he hR le_rfl, by
      rw [supportOfLayers_sites, ℓ.support_of_one_le hn, Cubes.enlargeIter_one]⟩

/-- **`W⁺` is a support of the sequence of the label** (Core, `def:density`(i), "which is a support
of the sequence of the label as well"), for the numbers of a density
(`Label.exists_support_toDomainSeq_eq_supportPlus_of_le`).  The Core takes on it the minimal
configuration on `W⁺` of `def:density`(i); here the supports of the sequences of a step at the
orders `n ≥ 1` come from it (`Label.exists_support_stepSeq_eq_supportPlus_of_one_le`). -/
theorem exists_support_toDomainSeq_eq_supportPlus (ℓ : Label C n) :
    ∃ W : ℓ.toDomainSeq.Support c.minimiser.eM₁ c.eM₁_le c.minimiser.R₂,
      W.sites = ℓ.supportPlus :=
  ℓ.exists_support_toDomainSeq_eq_supportPlus_of_le _ c.eM₁_le_eM_add_one
    c.R₂_mul_pow_eM₁_mul_L_le

/-- **`W` is a support of the sequence of the label** (Core, `def:label`; the remark after
`def:chain-members` forms the operators of the outer part with the Dirichlet domain `𝒴 ∩ W`), for
the numbers of a density (`Label.exists_support_toDomainSeq_eq_support_of_le`). -/
theorem exists_support_toDomainSeq_eq_support (ℓ : Label C n) :
    ∃ W : ℓ.toDomainSeq.Support c.minimiser.eM₁ c.eM₁_le c.minimiser.R₂,
      W.sites = ℓ.support :=
  ℓ.exists_support_toDomainSeq_eq_support_of_le _ c.eM₁_le_eM_add_one c.R₂_mul_pow_eM₁_mul_L_le

/-- **`W⁺` is a support of the sequence of a step at the orders `n ≥ 1`** (Core, `def:support`,
`def:density`(i); the proof of `lem:step-term` takes the backgrounds and the regularity "on the
support `W⁺`"), for the numbers of a density: `W⁺` is a support of the sequence of the label
(`Label.exists_support_toDomainSeq_eq_supportPlus`), and the step keeps the domain `Ω₁` of the label
(`Label.stepSeq_Ω_of_ne`). -/
theorem exists_support_stepSeq_eq_supportPlus_of_one_le (ℓ : Label C n) (hn : 1 ≤ n)
    (hLR : 27 < 8 * C.L * C.R (n + 1)) (Ω : ℓ.newRegions hk) :
    ∃ W : (ℓ.stepSeq hLR Ω).Support c.minimiser.eM₁ c.eM₁_le c.minimiser.R₂,
      W.sites = ℓ.supportPlus :=
  let ⟨W, hW⟩ := ℓ.exists_support_toDomainSeq_eq_supportPlus c
  ⟨W.ofΩOneSubset (Label.stepSeq_Ω_of_ne Ω (by omega)).subset, hW⟩

/-! ### The support of a step -/

/-- **The support `W(Ω_{n+1})` of a step** of a label of the order `n` to a region `Ω_{n+1}`:
`Ω₁^∼`, formed with the cubes of `𝗋₁`, at the order `n = 0`, and the support `W⁺` of the label at
the orders `n ≥ 1` (Core, the proof of `lem:step-term`: "the support `W⁺`, which contains
`Ω^∼_{n+1}` and `Λ_n`"; for `n = 0` the third remark after `lem:old-tests`: the regularity of the
data "concerns the plaquettes of `V₀` in `W`, and by (i) it holds on `W = Ω₁^∼`, formed with the
cubes of `𝗋₁`").  At the order `0` the set `W⁺` is the torus, on which `V₀` need not be regular. -/
def stepSupport (ℓ : Label C n) (Ω : ℓ.newRegions hk) : Finset (Site C.size) :=
  if 1 ≤ n then ℓ.supportPlus
  else (C.r (n + 1) hk).enlargeSites 1 ((C.r (n + 1) hk).unionSites Ω)

/-- The support of a step of an order `n ≥ 1` is `W⁺`. -/
theorem stepSupport_of_one_le (ℓ : Label C n) (hn : 1 ≤ n) (Ω : ℓ.newRegions hk) :
    ℓ.stepSupport Ω = ℓ.supportPlus :=
  ite_eq_left hn

/-- The support of the first step is `Ω₁^∼`. -/
theorem stepSupport_zero {hk : 0 < C.k} (ℓ : Label C 0) (Ω : ℓ.newRegions hk) :
    ℓ.stepSupport Ω =
      (C.r (0 + 1) hk).unionSites (Cubes.enlarge (Ω : Finset (C.r (0 + 1) hk).Idx)) :=
  (enlargeSites_unionSites _ 1 _).trans (by rw [enlargeIter_one])

/-- **The support of the first step to the region `Ω₁ = ∅` is empty.** -/
theorem stepSupport_zero_eq_empty {hk : 0 < C.k} (ℓ : Label C 0) {Ω : ℓ.newRegions hk}
    (hΩ : (Ω : Finset (C.r (0 + 1) hk).Idx) = ∅) : ℓ.stepSupport Ω = ∅ := by
  simp [stepSupport_zero, hΩ]

/-- The support of a step lies in `W⁺`. -/
theorem stepSupport_subset_supportPlus (ℓ : Label C n) (Ω : ℓ.newRegions hk) :
    ℓ.stepSupport Ω ⊆ ℓ.supportPlus := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact (ℓ.stepSupport_zero Ω).trans_subset (ℓ.unionSites_enlarge_subset_supportPlus Ω)
  · exact (ℓ.stepSupport_of_one_le hn Ω).subset

/-- **`Ω^∼_{n+1} ⊆ W(Ω_{n+1})`**, the clause of `lem:old-tests` on the support
(`HistoryTests.OldTestsParams`); an equality at the order `0`. -/
theorem unionSites_enlarge_subset_stepSupport (ℓ : Label C n) (Ω : ℓ.newRegions hk) :
    (C.r (n + 1) hk).unionSites (Cubes.enlarge (Ω : Finset (C.r (n + 1) hk).Idx)) ⊆
      ℓ.stepSupport Ω := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact (ℓ.stepSupport_zero Ω).superset
  · exact (ℓ.unionSites_enlarge_subset_supportPlus Ω).trans
      (ℓ.stepSupport_of_one_le hn Ω).superset

/-- **`Λ_n ⊆ W(Ω_{n+1})` at the orders `n ≥ 1`**, the clause of `prop:boundary-change` (Core) on the
support (`Label.boundaryHull_subset_iff`).  At the order `0` it fails unless `Ω₁^∼ = 𝕋`. -/
theorem Λ_subset_stepSupport (ℓ : Label C n) (hn : 1 ≤ n) (Ω : ℓ.newRegions hk) :
    ℓ.Λ n ⊆ ℓ.stepSupport Ω :=
  ℓ.Λ_subset_supportPlus.trans (ℓ.stepSupport_of_one_le hn Ω).superset

/-- **`Λ_n ∩ Ω₁^∼ ⊆ W(Ω_{n+1})`** for every region `Ω_{n+1}` of a step (`Label.boundaryHull`): the
support of a step satisfies the clause of `prop:boundary-change`
(`unionSites_enlarge_subset_stepSupport`, `Λ_subset_stepSupport`). -/
theorem boundaryHull_subset_stepSupport (ℓ : Label C n) {hLR : 27 < 8 * C.L * C.R (n + 1)}
    (Ω : ℓ.newRegions hk) : ℓ.boundaryHull hLR Ω ⊆ ℓ.stepSupport Ω :=
  (boundaryHull_subset_iff (ℓ.unionSites_enlarge_subset_stepSupport Ω)).2 fun hn ↦
    ℓ.Λ_subset_stepSupport hn Ω

/-- **At the order `0` the region `Λ₀ ∩ Ω₁^∼` of the boundary field is the support of the step**:
both are `Ω₁^∼`. -/
theorem boundaryHull_eq_stepSupport {hk : 0 < C.k} (ℓ : Label C 0)
    {hLR : 27 < 8 * C.L * C.R (0 + 1)} (Ω : ℓ.newRegions hk) :
    ℓ.boundaryHull hLR Ω = ℓ.stepSupport Ω :=
  (boundaryHull_zero Ω).trans (ℓ.stepSupport_zero Ω).symm

/-- **The support of a step contains the support `W⁺` of the new label**, on which the background of
the new term lives, for `R_{n+1} ≥ 2`.  At the orders `n ≥ 1` the two are equal, since the step
keeps `Ω₁`.  At the order `0` it is the inclusion `W⁺ ⊆ Ω₁^∼` (Core, the proof of
`prop:history-regular`, "The first step": "This set contains `W⁺`, the side of the cubes of `𝗋₁`
being at least `2 M a₁`"). -/
theorem supportPlus_step_subset_stepSupport (ℓ : Label C n) {hLR : 27 < 8 * C.L * C.R (n + 1)}
    (hR : 2 ≤ C.R (n + 1)) (σ : ℓ.StepChoice hk) :
    (ℓ.step σ hLR).supportPlus ⊆ ℓ.stepSupport σ.region := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hpr : 2 * (C.pi 1 hk).side ≤ (C.r (0 + 1) hk).side := by
      rw [C.r_side, C.pi_side]
      calc 2 * (C.M * C.L ^ 1) ≤ C.R (0 + 1) * (C.M * C.L ^ 1) := Nat.mul_le_mul_right _ hR
        _ = _ := by ring
    have hdvd : (C.pi 1 hk).side ∣ (C.r (0 + 1) hk).side := CubeSystem.pi_side_dvd_r hk
    rw [stepSupport_zero, supportPlus_of_one_le _ (by omega), step_Ω_succ,
      inner_unionSites_of_dvd hdvd, unionSites_enlargeIter_refine hdvd]
    intro x hx
    obtain ⟨Q, hQ, hx⟩ := mem_biUnion.1 hx
    rw [mem_unionSites, mem_enlarge]
    refine ⟨Q, hQ, Near.symm (near_cubeOf_iff_dinf_centre_le.2 ((mem_siteBox.1 hx).trans ?_))⟩
    omega
  · rw [ℓ.stepSupport_of_one_le hn, supportPlus_of_one_le _ (by omega),
      supportPlus_of_one_le _ hn, step_Ω_of_ne _ _ (by omega)]

/-- **The support of a step is a support of its sequence** (Core, `def:support`,
`thm:step-identity`), for the numbers of a density.  At the orders `n ≥ 1` it is `W⁺`
(`exists_support_stepSeq_eq_supportPlus_of_one_le`).  At the order `0` it is `Ω₁^∼` with the cubes
of `𝗋₁`, which are unions of cubes of `π₁`, so that one layer is as wide as the collar
(`DomainSeq.Support.ofEnlargeIter`, `DensityConstants.R₂_mul_pow_eM₁_mul_L_le`); for `Ω₁ = ∅` the
empty set is a support, since the sequence has no domain. -/
theorem exists_support_stepSeq_eq_stepSupport (ℓ : Label C n)
    (hLR : 27 < 8 * C.L * C.R (n + 1)) (Ω : ℓ.newRegions hk) :
    ∃ W : (ℓ.stepSeq hLR Ω).Support c.minimiser.eM₁ c.eM₁_le c.minimiser.R₂,
      W.sites = ℓ.stepSupport Ω := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hπ : (C.pi (0 + 1) hk).side ∣ (C.r (0 + 1) hk).side := CubeSystem.pi_side_dvd_r hk
    refine ⟨.ofEnlargeIter (C.r (0 + 1) hk) ((Scales.grid_side_dvd _ _ ?_).trans hπ)
      (subset_unionSites_meeting ((ℓ.stepSeq hLR Ω).Ω 1)) 1 ?_, ?_⟩
    · have := c.eM₁_le_eMc; have := c.eMc_add_two_le; omega
    · rw [mul_one]
      exact c.R₂_mul_pow_eM₁_mul_L_le.trans (Nat.le_of_dvd (C.r (0 + 1) hk).side_pos hπ)
    · exact congrArg ((C.r (0 + 1) hk).enlargeSites 1) (stepSeq_Ω_succ Ω)
  · obtain ⟨W, hW⟩ := ℓ.exists_support_stepSeq_eq_supportPlus_of_one_le c hn hLR Ω
    exact ⟨W, hW.trans (ℓ.stepSupport_of_one_le hn Ω).symm⟩

end Label

end WilsonLoop

end CoreLean
