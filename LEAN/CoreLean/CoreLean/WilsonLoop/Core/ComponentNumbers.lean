module

public import CoreLean.WilsonLoop.Core.LabelNumbers
public import CoreLean.WilsonLoop.Core.OldRegionCollar
public import CoreLean.WilsonLoop.Core.SeparatedLabels
public import CoreLean.WilsonLoop.Core.SmallOldExample
public import CoreLean.WilsonLoop.Core.StepNumbersAdmissible

/-!
# The numbers `K'_X` of a treated component — `lem:component-cost`

The paragraph "The numbers `K'_X`" of the proof of `lem:component-cost` (Core,
`Continuum Limit Drafts/BALABAN_CORE.tex`).  An operation replaces the label `𝔥_t` of a term by the
label `𝔥` in which the treated components are regions of small fields, and the number of the term
changes by the sum of `e(i, □; 𝔥) - e(i, □; 𝔥_t)` over the pairs `(i, □)`.  The part `K'_X` of a
component `X` is the sum over the pairs attached to `X` with `h < i ≤ n` (`def:left-behind`(K0),
`def:component-cost`), and `|K'_X| ≤ C ℓ_n^{4r+1} N` for small `γ`.

## Main statements

* `Label.numberAt_rLabel_allFirst_sub`: the change of `e(i, □)` is that of `ε_i(□; Ω_i, Λ^♮_i)`, if
  no treated relic region contains `□`.
* `Label.IsSmallOld.numberAt_rLabel_allFirst_eq`: for `h < i` the number changes only if `□^{∼1}`
  meets `Z_i ∩ X`.
* `CubeSystem.InCube.sum_card_pointsIn_le`: the points of `T^{(i)}` in the cubes `□` of `𝗌_i` for
  which `□^{∼1}` meets a set in a cube of `w` cubes of `𝗋_i` per side.
* `Label.IsSmallOld.exists_eventually_abs_sum_numberAt_sub_le`: **the bound of `K'_X`**, for the
  pairs for which `□^{∼1}` meets no other treated component.
* `Label.IsSmallOld.exists_eventually_abs_sum_numberAt_sub_le_of_attached`: the same for the pairs
  attached to `X`.

## Implementation notes

* **The sum, not the number `K'_X`.**  The bound is stated for every finite set of pairs of orders
  `i > h`, as `def:component-cost` is not in the library; the pairs attached to `X` are those for
  which the enlargement of `□` by `w` layers of cubes of `𝗋_n` meets `X`.  By the freeness
  `def:treated-components`(v) the set `□^{∼1}` then meets no other component, for every
  `w ≤ 2c + 1`, in particular for the width `w = c`.
* **The relic regions.**  The shares `β(i, □)` do not change: a relic region in `X` has a scale of
  at most `h` (`Label.IsSmallOld.relic_scale_le_oldOrder`), if the relic regions of the label are
  isolated (`Label.IsolatedRelics`).  The labels of the terms of a
  run are (`RunData.isSpaced_label_run`, `Density.isSpaced_label_stepOpt` for the density to which
  an operation applies, with `Label.IsSpaced.isolatedRelics`).  So the constants `κ` of the relic
  regions are arbitrary and do not enter the bound.
* The number `C` is chosen before the constants `a` of `def:admissible`.

## References

* Core, `lem:component-cost` ("The numbers `K'_X`"), `def:component-cost`, `def:left-behind`(K0),
  `lem:numbers-form`, `eq:step-numbers-bound`, `def:treated-components`.
-/

@[expose] public section

open Filter Finset

open scoped Topology

noncomputable section

namespace CoreLean.WilsonLoop

open Cubes CubeGrid GaugeGroup

/-! ### The cubes near a set in a cube -/

namespace CubeSystem

variable {C : CubeSystem}

/-- **The set `□^{∼1}` on a coarser grid**: the cubes of a grid which the cubes of `𝗌_i` divide,
one of a point of `□^{∼1}` and one of a point of `□`, are neighbours or equal. -/
theorem HistorySlot.near_of_mem_nbhd {n : ℕ} {hn : n ≤ C.k} {q : C.HistorySlot n hn}
    {g : CubeGrid C.size} (hg : (C.s ((q.1 : ℕ) + 1) q.succ_le).side ∣ g.side) {x y : Site C.size}
    (hx : x ∈ q.sites) (hy : y ∈ q.nbhd 1) : Near 1 (g.cubeOf y) (g.cubeOf x) := by
  obtain ⟨d, hd, hdy⟩ := mem_enlargeIter.1 (mem_unionSites.1 hy)
  rw [mem_refine, mem_singleton] at hd
  have h := CubeGrid.Near.parent hg (CubeGrid.Near.parent (C.m_side_dvd_s q.succ_le) hdy)
  rw [hd, parent_cubeOf (C.m_side_dvd_s q.succ_le), parent_cubeOf hg, ← mem_sites.1 hx,
    parent_cubeOf hg] at h
  exact h.symm

/-- **The points of `T^{(i)}` in the cubes near a set** (Core, `lem:component-cost`, "The numbers
`K'_X`"): the cubes `□` of `𝗌_i` for which `□^{∼1}` meets a set in a cube of `w` cubes of `𝗋_i` per
side have together at most `((w + 2) L M R_i)⁴` points of `T^{(i)}`. -/
theorem InCube.sum_card_pointsIn_le {n : ℕ} {hn : n ≤ C.k} (i : Fin n) {w : ℕ}
    {A : Finset (Site C.size)} (hA : C.InCube (i + 1) w A)
    (B : Finset (C.s ((i : ℕ) + 1) (i.isLt.trans_le hn)).Idx)
    (hB : ∀ c ∈ B, ¬ Disjoint (HistorySlot.nbhd (hn := hn) ⟨i, c⟩ 1) A) :
    ∑ c ∈ B, (#((C.cells ((i : ℕ) + 1) (i.isLt.trans_le hn)).pointsIn
      ((C.s ((i : ℕ) + 1) (i.isLt.trans_le hn)).sites c)) : ℝ) ≤
        ((w + 2 : ℕ) * (C.L * C.M * C.R (i + 1)) : ℝ) ^ 4 := by
  have hi : (i : ℕ) + 1 ≤ C.k := i.isLt.trans_le hn
  obtain ⟨_, b, hb⟩ := hA
  obtain ⟨b', hb'⟩ := (isSmall_iff_exists_subset_box.2
    ⟨b, Subset.rfl⟩ : IsSmall w (box b fun _ ↦ w)).exists_enlargeIter_subset_box 1
  have hsub : (C.s _ hi).unionSites B ⊆ (C.r _ hi).unionSites (box b' fun _ ↦ w + 2) := by
    intro x hx
    obtain ⟨y, hy, hyA⟩ := not_disjoint_iff.1 (hB _ (mem_unionSites.1 hx))
    let q : C.HistorySlot n hn := ⟨i, (C.s _ hi).cubeOf x⟩
    have hx' : x ∈ q.sites := mem_sites.2 rfl
    have hnear := HistorySlot.near_of_mem_nbhd (q := q) (C.s_side_dvd_r hi) hx' hy
    exact mem_unionSites.2 (hb' (mem_enlargeIter.2 ⟨_, mem_unionSites.1 (hb hyA), hnear⟩))
  have hcube : C.InCube (i + 1) (w + 2) ((C.s _ hi).unionSites B) := ⟨hi, b', hsub⟩
  have hdvd : (C.cells _ hi).side ∣ (C.s _ hi).side :=
    ⟨C.L * C.M₂ * C.R (i + 1), by rw [C.s_side, Scales.cells_side, mul_comm]⟩
  refine le_trans (le_of_eq ?_) (hcube.card_pointsIn_le hi ((isUnion_unionSites _).of_dvd hdvd)
    le_rfl (Nat.le_succ _))
  rw [← Nat.cast_sum, Nat.cast_inj, card_pointsIn_unionSites hdvd, sum_congr rfl fun c _ ↦ by
    rw [← unionSites_singleton, card_pointsIn_unionSites hdvd, card_singleton, one_mul],
    sum_const, smul_eq_mul]

end CubeSystem

variable {N : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier] (hG : G.LieInput)

namespace Label

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} (g ε : ℕ → ℝ) (a b : ℝ)
  (κ : ℕ × Finset (Site C.size) → ℝ)

/-! ### The change of the numbers by an operation -/

/-- **The change of the number `e(i, □)`** when the treated components become regions of small
fields (Core, `def:left-behind`(K0), by `eq:numbers-form`), for a cube `□` in no relic region of the
scale `i` in the treated components: the share `β(i, □)` stays, and the regions `Ω_i`, `Λ^♮_i` are
filled in. -/
theorem numberAt_rLabel_allFirst_sub (ρ : ℓ.RChoice) (hLR : 27 < C.L * C.R n)
    (q : C.HistorySlot n ℓ.ord_le)
    (hq : ∀ r ∈ ℓ.relics, r.1 = (q.1 : ℕ) + 1 → q.sites ⊆ r.2 → ¬ r.2 ⊆ ρ.region) :
    (ℓ.rLabel ρ.allFirst hLR).numberAt hG g ε a b κ q - ℓ.numberAt hG g ε a b κ q =
      stepConstantAt hG q.succ_le (g q.1) (ε q.1) a b q.2 (ℓ.Ω (q.1 + 1) ∪ ρ.region)
          (ℓ.filledΛ (q.1 + 1) ∪ ρ.region) -
        stepConstantAt hG q.succ_le (g q.1) (ε q.1) a b q.2 (ℓ.Ω (q.1 + 1))
          (ℓ.filledΛ (q.1 + 1)) := by
  classical
  have hqn : (q.1 : ℕ) + 1 ≤ n := q.1.isLt
  have hreg : ρ.allFirst.region = ρ.region := rfl
  have hr : (ℓ.rLabel ρ.allFirst hLR).relics = ℓ.relics.filter fun r ↦ ¬ r.2 ⊆ ρ.region := by
    rw [rLabel_relics, hreg]
    simp
  have hβ : (ℓ.rLabel ρ.allFirst hLR).relicShare κ q = ℓ.relicShare κ q := by
    rw [relicShare, relicShare, hr, filter_filter]
    refine sum_congr (Finset.ext fun r ↦ ?_) fun _ _ ↦ rfl
    simp only [mem_filter]
    exact ⟨fun h ↦ ⟨h.1, h.2.2⟩, fun h ↦ ⟨h.1, hq r h.1 h.2.1 h.2.2, h.2⟩⟩
  rw [numberAt, numberAt, hβ, rLabel_Ω_of_le _ _ hqn, filledΛ_rLabel _ _ hqn, hreg,
    add_sub_add_right_eq_sub]

namespace IsSmallOld

variable {P : OperationParams} {ρ : ℓ.RChoice} {X : Finset (C.pi n ℓ.ord_le).Idx}

/-- A treated relic region which contains the cube `□` of a pair of an order `i > h` is not there,
if `□^{∼1}` meets no treated component other than the small and old component `X`: it would lie in
`X`, but the relic regions in `X` have scales of at most `h`. -/
theorem not_relic_subset_region (hX : ℓ.IsSmallOld P X) (hXρ : X ∈ ρ.treated)
    (hℓ : ℓ.IsolatedRelics) {q : C.HistorySlot n ℓ.ord_le} (hhq : P.oldOrder n ≤ q.1)
    (hq : ∀ X' ∈ ρ.treated, X' ≠ X → Disjoint (q.nbhd 1) ((C.pi n ℓ.ord_le).unionSites X'))
    {r : ℕ × Finset (Site C.size)} (hr : r ∈ ℓ.relics) (hrq : r.1 = (q.1 : ℕ) + 1)
    (hqr : q.sites ⊆ r.2) : ¬ r.2 ⊆ ρ.region := fun hrρ ↦ by
  obtain ⟨x, hx⟩ := q.sites_nonempty
  obtain ⟨X', hX', hxX'⟩ := ρ.mem_region.1 (hrρ (hqr hx))
  obtain rfl : X' = X := by_contra fun hne ↦
    disjoint_left.1 (hq X' hX' hne) (q.sites_subset_nbhd 1 hx) hxX'
  have hrX := (ρ.subset_or_disjoint_unionSites (ℓ.relic_box r hr).isDinfPreconnected
    (hrρ.trans ρ.region_subset_Z) hXρ).resolve_right fun hd ↦
      disjoint_left.1 hd (hqr hx) hxX'
  have := hX.relic_scale_le_oldOrder hℓ hr hrX
  omega

/-- **The numbers which change** (Core, `lem:component-cost`, "The numbers `K'_X`"): for a pair
`(i, □)` with `i > h` for which `□^{∼1}` meets no treated component other than `X`, the number
`e(i, □)` stays if `□^{∼1}` does not meet `Z_i ∩ X`. -/
theorem numberAt_rLabel_allFirst_eq (hX : ℓ.IsSmallOld P X) (hXρ : X ∈ ρ.treated)
    (hLR : 27 < C.L * C.R n) (hℓ : ℓ.IsolatedRelics) {q : C.HistorySlot n ℓ.ord_le}
    (hhq : P.oldOrder n ≤ q.1)
    (hq : ∀ X' ∈ ρ.treated, X' ≠ X → Disjoint (q.nbhd 1) ((C.pi n ℓ.ord_le).unionSites X'))
    (hqX : Disjoint (q.nbhd 1) (ℓ.Z (q.1 + 1) ∩ (C.pi n ℓ.ord_le).unionSites X)) :
    (ℓ.rLabel ρ.allFirst hLR).numberAt hG g ε a b κ q = ℓ.numberAt hG g ε a b κ q := by
  have hqn : (q.1 : ℕ) + 1 ≤ n := q.1.isLt
  have hΛ : ∀ x ∈ q.nbhd 1, x ∈ ρ.region → x ∈ ℓ.Λ (q.1 + 1) := fun x hx hxρ ↦ by
    obtain ⟨X', hX', hxX'⟩ := ρ.mem_region.1 hxρ
    obtain rfl : X' = X := by_contra fun hne ↦ disjoint_left.1 (hq X' hX' hne) hx hxX'
    by_contra hxΛ
    exact disjoint_left.1 hqX hx (mem_inter.2 ⟨mem_compl.2 hxΛ, hxX'⟩)
  have hcells := C.cells_side_dvd_pi q.succ_le
  have hρ : (C.cells (q.1 + 1) q.succ_le).IsUnion ρ.region :=
    ρ.isUnion_region.of_dvd (hcells.trans (C.pi_side_dvd_pi_of_le hqn ℓ.ord_le))
  have hΩ := (ℓ.isUnion_Ω _ hqn).of_dvd hcells
  have hΛ' := (ℓ.isUnion_filledΛ hqn).of_dvd hcells
  rw [← sub_eq_zero, numberAt_rLabel_allFirst_sub hG g ε a b κ ρ hLR q fun r hr hrq hqr ↦
    hX.not_relic_subset_region hXρ hℓ hhq hq hr hrq hqr, sub_eq_zero]
  refine stepConstantAt_congr hG q.succ_le _ _ a b (hΩ.union hρ) hΩ (hΛ'.union hρ) hΛ'
    (fun x hx ↦ ?_) fun x hx ↦ ?_
  · exact ⟨fun h ↦ (mem_union.1 h).elim id fun h ↦ ℓ.Λ_subset_Ω _ (hΛ x hx h),
      mem_union_left _⟩
  · exact ⟨fun h ↦ (mem_union.1 h).elim id fun h ↦ ℓ.Λ_subset_filledΛ _ (hΛ x hx h),
      mem_union_left _⟩

/-- **The pairs attached to `X`** (Core, `def:left-behind`(K0), by `def:treated-components`(v)): if
the enlargement of `□` by `w ≤ 2c + 1` layers of cubes of `𝗋_n` meets a small and old component `X`,
then `□^{∼1}` meets no other component. -/
theorem disjoint_nbhd_of_attached (hX : ℓ.IsSmallOld P X) {w : ℕ} (hw : w ≤ 2 * P.width + 1)
    {q : C.HistorySlot n ℓ.ord_le}
    (hq : q.parent ∈ enlargeIter w (cover (C.pi n ℓ.ord_le) (C.r n ℓ.ord_le) X))
    {X' : Finset (C.pi n ℓ.ord_le).Idx} (hX' : X' ∈ ℓ.largeComponents) (hne : X' ≠ X) :
    Disjoint (q.nbhd 1) ((C.pi n ℓ.ord_le).unionSites X') := by
  refine disjoint_left.2 fun y hy hyX' ↦ ?_
  obtain ⟨x, hx⟩ := q.sites_nonempty
  have hnear := CubeSystem.HistorySlot.near_of_mem_nbhd q.side_dvd hx hy
  have hxq : (C.r n ℓ.ord_le).cubeOf x = q.parent := by
    rw [CubeSystem.HistorySlot.parent, ← mem_sites.1 hx, parent_cubeOf q.side_dvd]
  rw [hxq] at hnear
  have h₁ : (C.r n ℓ.ord_le).cubeOf y ∈
      enlargeIter (w + 1) (cover (C.pi n ℓ.ord_le) (C.r n ℓ.ord_le) X) := by
    rw [← enlargeIter_enlargeIter]
    exact mem_enlargeIter.2 ⟨_, hq, hnear.symm⟩
  have h₂ := mem_unionSites.1 (unionSites_subset_cover (C.pi_side_dvd_r ℓ.ord_le) X' hyX')
  exact disjoint_left.1 (hX.free X' hX' hne) (enlargeIter_mono_left (by omega) _ h₁)
    (subset_enlargeIter _ _ h₂)

/-! ### The bound of the sum -/

variable [NeZero N]

/-- **The numbers `K'_X`** (Core, `lem:component-cost`): `|K'_X| ≤ C ℓ_n^{4r+1} N` for `γ` small,
with `ℓ_n = log ĝ_n⁻²` and the depth `N`.  The sum runs over a finite set of pairs `(i, □)` with
`h < i ≤ n` for which `□^{∼1}` meets no treated component other than `X`.

The number `C` depends on the group, `L`, `M`, and the numbers `a₀`, `b₀` of `eq:step-numbers` only:
it is chosen before the constants `a` of `def:admissible`, the bound `γ` of the couplings, the
system with its torus, the order `n`, the label, the component, the constants `κ` of the relic
regions and the set of the pairs. -/
theorem exists_eventually_abs_sum_numberAt_sub_le {L : ℕ} (hL : 1 < L) (M : ℕ) (a₀ b₀ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a : AdmissibleConstants, ∀ᶠ γ in 𝓝[>] (0 : ℝ),
      ∀ ⦃S : ParameterSystem⦄ ⦃ĝ : ℕ → ℝ⦄, S.IsAdmissible a ĝ → ĝ S.k ≤ γ → S.L = L → S.M = M →
      ∀ {n : ℕ} {ℓ : Label S.toCubeSystem n} {P : OperationParams} {ρ : ℓ.RChoice}
        {X : Finset (S.pi n ℓ.ord_le).Idx} (hLR : 27 < S.L * S.R n),
      ℓ.IsSmallOld P X → X ∈ ρ.treated → ℓ.IsolatedRelics → P.depth = S.depth a ĝ n →
      ∀ (κ : ℕ × Finset (Site S.size) → ℝ) (T : Finset (S.HistorySlot n ℓ.ord_le)),
      (∀ q ∈ T, P.oldOrder n ≤ q.1) →
      (∀ q ∈ T, ∀ X' ∈ ρ.treated, X' ≠ X →
        Disjoint (q.nbhd 1) ((S.pi n ℓ.ord_le).unionSites X')) →
      |∑ q ∈ T, ((ℓ.rLabel ρ.allFirst hLR).numberAt hG S.coupling S.ε a₀ b₀ κ q -
          ℓ.numberAt hG S.coupling S.ε a₀ b₀ κ q)| ≤
        C * Real.log (ĝ n ^ (-2 : ℤ)) ^ (4 * a.r + 1) * P.depth := by
  classical
  obtain ⟨Cε, hCε, hε⟩ := exists_eventually_abs_stepConstantAt_sub_le hG L a₀ b₀
  refine ⟨Cε * 2 * (102 * (L * M * L ^ 2)) ^ 4, by positivity, fun a ↦ ?_⟩
  filter_upwards [hε a, a.eventually_log_ref_le_two_mul hL, a.eventually_R_le_sq_mul_log_rpow hL,
    a.eventually_forall_log_ref (eventually_ge_atTop 1)]
    with γ hε hlog hR hx S ĝ h hg hSL hSM n ℓ P ρ X hLR hX hXρ hℓ hN κ T hT hTX
  have hn := ℓ.ord_le
  have hold : P.oldOrder n = n - S.depth a ĝ n := by rw [OperationParams.oldOrder, hN]
  obtain ⟨x, hx'⟩ : ∃ x, x = Real.log (ĝ n ^ (-2 : ℤ)) := ⟨_, rfl⟩
  have hx₁ : 1 ≤ x := hx' ▸ hx h hg n hn
  set F : S.HistorySlot n hn → ℝ := fun q ↦
    #((S.cells ((q.1 : ℕ) + 1) q.succ_le).pointsIn q.sites) with hF
  -- the pairs which contribute
  set T' := T.filter fun q ↦
    ¬ Disjoint (q.nbhd 1) (ℓ.Z (q.1 + 1) ∩ (S.pi n hn).unionSites X) with hT'
  have hterm : ∀ q ∈ T', |(ℓ.rLabel ρ.allFirst hLR).numberAt hG S.coupling S.ε a₀ b₀ κ q -
      ℓ.numberAt hG S.coupling S.ε a₀ b₀ κ q| ≤ Cε * (2 * x) * F q := fun q hq ↦ by
    have hq := (mem_filter.1 hq).1
    rw [numberAt_rLabel_allFirst_sub hG _ _ a₀ b₀ κ ρ hLR q fun r hr hrq hqr ↦
      hX.not_relic_subset_region hXρ hℓ (hT q hq) (hTX q hq) hr hrq hqr]
    refine (hε h hg hSL q.succ_le q.2 _ _ _ _).trans (mul_le_mul_of_nonneg_right ?_
      (Nat.cast_nonneg _))
    rw [hx']
    exact mul_le_mul_of_nonneg_left (hlog h hg hSL n hn q.1 q.1.isLt.le (hold ▸ hT q hq)) hCε
  have hzero : ∀ q ∈ T, q ∉ T' → (ℓ.rLabel ρ.allFirst hLR).numberAt hG S.coupling S.ε a₀ b₀ κ q -
      ℓ.numberAt hG S.coupling S.ε a₀ b₀ κ q = 0 := fun q hq hq' ↦
    sub_eq_zero.2 (hX.numberAt_rLabel_allFirst_eq hG _ _ a₀ b₀ κ hXρ hLR hℓ (hT q hq) (hTX q hq)
      (by_contra fun hd ↦ hq' (mem_filter.2 ⟨hq, hd⟩)))
  -- the number of the points of one order
  set K : ℝ := (102 * (L * M * (L ^ 2 * x ^ a.r))) ^ 4 with hK
  set B : ∀ i : Fin n, Finset (S.s ((i : ℕ) + 1) (i.isLt.trans_le hn)).Idx := fun i ↦
    univ.filter fun c ↦ (⟨i, c⟩ : S.HistorySlot n hn) ∈ T' with hB
  have hTB : T' = univ.sigma B := Finset.ext fun ⟨i, c⟩ ↦ by simp [hB]
  have hcount : ∀ i : Fin n, ∑ c ∈ B i, F ⟨i, c⟩ ≤ if P.oldOrder n ≤ i then K else 0 := fun i ↦ by
    split_ifs with hi
    · refine (CubeSystem.InCube.sum_card_pointsIn_le (hn := hn) i (hX.inCube_inter (i + 1)
        (hi.trans (Nat.le_succ _)) i.isLt) (B i) fun c hc ↦
          (mem_filter.1 (mem_filter.1 hc).2).2).trans ?_
      have hRi := hR h hg hSL n hn (i + 1) i.isLt (hold ▸ Nat.lt_succ_of_le hi)
      rw [← hx'] at hRi
      rw [hK, hSL, hSM]
      push_cast
      gcongr
    · refine (sum_eq_zero fun c hc ↦ absurd (hT _ (mem_filter.1 (mem_filter.1 hc).2).1) hi).le
  have hcard : #(univ.filter fun i : Fin n ↦ P.oldOrder n ≤ i) ≤ P.depth := by
    refine (card_le_card_of_injOn Fin.val (t := Ico (P.oldOrder n) n) (fun i hi ↦
      mem_coe.2 (mem_Ico.2 ⟨(mem_filter.1 hi).2, i.isLt⟩)) Fin.val_injective.injOn).trans ?_
    rw [Nat.card_Ico, OperationParams.oldOrder]
    omega
  have hsum : ∑ q ∈ T', F q ≤ P.depth * K := by
    rw [hTB, sum_sigma]
    refine (sum_le_sum fun i _ ↦ hcount i).trans ?_
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    gcongr
  rw [← sum_subset (filter_subset _ _) hzero]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum hterm).trans ?_)
  rw [← mul_sum, ← hx']
  have hpow : x ^ (4 * a.r + 1) = (x ^ a.r) ^ 4 * x := by
    rw [Real.rpow_add_one (by positivity), ← Real.rpow_mul_natCast (by positivity), mul_comm a.r]
    norm_num
  calc _ ≤ Cε * (2 * x) * (P.depth * K) := by gcongr
    _ = _ := by rw [hpow, hK]; ring

/-- **The numbers `K'_X`, over the pairs attached to `X`** (Core, `lem:component-cost`,
`def:left-behind`(K0)): the bound of `exists_eventually_abs_sum_numberAt_sub_le` for every finite
set of pairs `(i, □)`, `h < i ≤ n`, for which the enlargement of `□` by `w` layers of cubes of `𝗋_n`
meets `X`, for a width `w ≤ 2c + 1` with the width `c` of `def:treated-components`(v). -/
theorem exists_eventually_abs_sum_numberAt_sub_le_of_attached {L : ℕ} (hL : 1 < L) (M : ℕ)
    (a₀ b₀ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a : AdmissibleConstants, ∀ᶠ γ in 𝓝[>] (0 : ℝ),
      ∀ ⦃S : ParameterSystem⦄ ⦃ĝ : ℕ → ℝ⦄, S.IsAdmissible a ĝ → ĝ S.k ≤ γ → S.L = L → S.M = M →
      ∀ {n : ℕ} {ℓ : Label S.toCubeSystem n} {P : OperationParams} {ρ : ℓ.RChoice}
        {X : Finset (S.pi n ℓ.ord_le).Idx} (hLR : 27 < S.L * S.R n) {w : ℕ},
      ℓ.IsSmallOld P X → X ∈ ρ.treated → ℓ.IsolatedRelics → P.depth = S.depth a ĝ n →
      w ≤ 2 * P.width + 1 →
      ∀ (κ : ℕ × Finset (Site S.size) → ℝ) (T : Finset (S.HistorySlot n ℓ.ord_le)),
      (∀ q ∈ T, P.oldOrder n ≤ q.1) →
      (∀ q ∈ T, q.parent ∈ enlargeIter w (cover (S.pi n ℓ.ord_le) (S.r n ℓ.ord_le) X)) →
      |∑ q ∈ T, ((ℓ.rLabel ρ.allFirst hLR).numberAt hG S.coupling S.ε a₀ b₀ κ q -
          ℓ.numberAt hG S.coupling S.ε a₀ b₀ κ q)| ≤
        C * Real.log (ĝ n ^ (-2 : ℤ)) ^ (4 * a.r + 1) * P.depth := by
  obtain ⟨C, hC, H⟩ := exists_eventually_abs_sum_numberAt_sub_le hG hL M a₀ b₀
  refine ⟨C, hC, fun a ↦ ?_⟩
  filter_upwards [H a] with γ H S ĝ h hg hSL hSM n ℓ P ρ X hLR w hX hXρ hℓ hN hw κ T hT hTX
  exact H h hg hSL hSM hLR hX hXρ hℓ hN κ T hT fun q hq X' hX' hne ↦
    hX.disjoint_nbhd_of_attached hw (hTX q hq) (ρ.treated_subset hX') hne

end IsSmallOld

end Label

end CoreLean.WilsonLoop
