module

public import CoreLean.WilsonLoop.Core.CollectedRegroup
public import CoreLean.WilsonLoop.Core.DomainSum
public import CoreLean.WilsonLoop.Core.EnlargeCount
public import CoreLean.WilsonLoop.Core.NewBoundaryTerm
public import CoreLean.WilsonLoop.Core.RegionIndicatorComponents
public import CoreLean.WilsonLoop.Core.StepPolymerBounds
public import CoreLean.WilsonLoop.Core.StepRelativeCosts
public import CoreLean.WilsonLoop.Core.TrivialLabelAction
public import CoreLean.WilsonLoop.Proof.StoppedScale

/-!
# Changes of domain sums at the trivial pair

## Main statements

* `CubeGrid.norm_sum_domains_meeting_le` bounds a sum supported on domains meeting a union
  of cubes by the number of lattice points in the union.
* `RegularFamily.norm_sum_sumIn_sub_le` compares a restricted sum with the full sum.
* `TermAction.norm_sum_rDomains_sub_le_local` compares sums over the surviving domains
  using the large-field volume at the source or the collection order.
* `TermAction.norm_sum_rDomains_sub_le` gives the corresponding history volume bound.

## Implementation notes

Counting all points of each affected domain costs one unit of the decay rate. For the
regular families it suffices to enlarge the large-field region by one layer. For the
𝐑-terms we use that enlargement before the collection order is reached and the
large-field region at the collection order afterwards.

## References

[WL] `prop:large-field-weight`, `eq:constant-difference`, `eq:history-quantities`.
Core `lem:cube-count`, `eq:domain-sum`, `def:collection`, `eq:collection-depth`,
`def:local-density`.
Supplement `prop:two-run-stopping`, `eq:stopped-density`.
-/

@[expose] public section

open Finset

namespace CoreLean.WilsonLoop

variable {N m : ℕ} [NeZero m] {π c : CubeGrid m} {κ A : ℝ}

/-- Core `eq:domain-sum` with the number of points of the domain as a weight, summed
over domains meeting a union of cubes ([WL] `eq:constant-difference`). -/
theorem CubeGrid.norm_sum_domains_meeting_le {F : Finset π.Idx → ℂ}
    (hd : c.side ∣ π.side) {U : Finset (Site m)} (hU : π.IsUnion U)
    (hκ : kappaC + 1 ≤ κ) (hA : 0 ≤ A)
    (hF : ∀ X ∈ Cubes.domains π.num, ‖F X‖ ≤
      #(c.pointsIn (π.unionSites X)) * (A * Real.exp (-κ * π.linSize X)))
    (hz : ∀ X ∈ Cubes.domains π.num, Disjoint (π.unionSites X) U → F X = 0) :
    ‖∑ X ∈ Cubes.domains π.num, F X‖ ≤ 2 ^ 9 * PolymerGrid.D7 * A * #(c.pointsIn U) := by
  classical
  let W (X : Finset π.Idx) := Real.exp (-((κ - 1) * π.linSize X))
  let b : ℝ := 2 ^ 9 * ((π.side / c.side : ℕ) : ℝ) ^ 4 * A
  have hb : 0 ≤ b := by
    unfold b
    positivity
  let S := (Cubes.domains π.num).filter fun X ↦ ¬ Disjoint (π.unionSites X) U
  have hsum : ∑ X ∈ S, W X ≤ #(π.inner U) * PolymerGrid.D7 := by
    let t := fun q : π.Idx ↦ (Cubes.domains π.num).filter (q ∈ ·)
    calc
      _ ≤ ∑ q ∈ π.inner U, ∑ X ∈ t q, W X := by
        refine sum_le_sum_sum_of_cover (fun _ ↦ (Real.exp_pos _).le) fun X hX ↦ ?_
        obtain ⟨hX, hmeet⟩ := mem_filter.1 hX
        obtain ⟨x, hx, hu⟩ := not_disjoint_iff.1 hmeet
        exact ⟨π.cubeOf x, CubeGrid.mem_inner.2 (hU x hu),
          mem_filter.2 ⟨hX, CubeGrid.mem_unionSites.1 hx⟩⟩
      _ ≤ ∑ _q ∈ π.inner U, PolymerGrid.D7 :=
        sum_le_sum fun q _ ↦ π.sum_exp_neg_linSize_le_D7 (le_sub_iff_add_le.2 hκ) q
      _ = _ := by rw [sum_const, nsmul_eq_mul]
  have he : ∑ X ∈ S, F X = ∑ X ∈ Cubes.domains π.num, F X :=
    sum_filter_of_ne fun X hX hne hdj ↦ hne (hz X hX hdj)
  rw [← he]
  calc
    _ ≤ ∑ X ∈ S, b * W X := by
      refine norm_sum_le_of_le _ fun X hx ↦ ?_
      have hX := (mem_filter.1 hx).1
      have hp := card_pointsIn_mul_exp_le (S' := univ) (κE := κ) hd
        (Cubes.mem_domains.1 hX) hA
      rw [inter_univ] at hp
      exact (hF X hX).trans hp
    _ ≤ b * (#(π.inner U) * PolymerGrid.D7) := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left hsum hb
    _ = _ := by
      rw [hU.card_pointsIn hd, Nat.cast_mul, Nat.cast_pow]
      unfold b
      ring

/-- The change in a regular sum when its domains are restricted to `Λ` and its points
to `I ⊆ Λ` ([WL] `eq:constant-difference`, Core `eq:regular-sum`). -/
theorem RegularFamily.norm_sum_sumIn_sub_le {G : GaugeGroup N}
    (E : RegularFamily N π c) (a : ℂ) (hG : G.LieInput) (V : Config N m)
    (hd : c.side ∣ π.side) {I Λ : Finset (Site m)} (hi : π.IsUnion I) (hiΛ : I ⊆ Λ)
    (hκ : kappaC + 1 ≤ κ) (hA : 0 ≤ A)
    (hE : ∀ X ∈ Cubes.domains π.num, ∀ z ∈ c.pointsIn (π.unionSites X),
      ‖E X (PairOn.ofCurrent a hG _ V) z‖ ≤ A * Real.exp (-κ * π.linSize X)) :
    ‖(∑ z ∈ c.pointsIn I, E.sumIn a hG Λ V z) -
      ∑ z ∈ c.pointsIn univ, E.sumIn a hG univ V z‖ ≤
      2 ^ 9 * PolymerGrid.D7 * A * #(c.pointsIn Iᶜ) := by
  classical
  rw [E.sum_sumIn_eq, E.sum_sumIn_eq, ← sum_sub_distrib]
  refine CubeGrid.norm_sum_domains_meeting_le hd hi.compl hκ hA ?_ ?_
  · intro X hX
    rw [ite_eq_left (subset_univ _), inter_univ, norm_sub_rev]
    let s := c.pointsIn (π.unionSites X)
    have hbound : ∀ t ⊆ s, ‖∑ z ∈ t, E X (PairOn.ofCurrent a hG _ V) z‖ ≤
        (s.card : ℝ) * (A * Real.exp (-κ * π.linSize X)) := by
      intro t ht
      refine (norm_sum_le_of_le _ fun z hz ↦ hE X hX z (ht hz)).trans ?_
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (card_le_card ht)) (by positivity)
    split
    · rw [← sum_sdiff_eq_sub (CubeGrid.pointsIn_mono inter_subset_left)]
      exact hbound _ sdiff_subset
    · rw [sub_zero]
      exact hbound _ Subset.rfl
  · intro X _ hx
    have hi' := disjoint_compl_right_iff.1 hx
    rw [ite_eq_left (hi'.trans hiΛ), ite_eq_left (subset_univ _), inter_eq_left.2 hi', inter_univ,
      sub_self]

variable {C : CubeSystem} {n j : ℕ} {ℓ : Label C n}

/-- A layer of neighbours of `Z_j` costs at most `3⁴` times its point count
([WL] `eq:constant-difference`, Core `def:density`). -/
theorem Label.ConfinedRelics.pointCount_enlargedZ_le (h : ℓ.ConfinedRelics)
    (hj : j ≤ n) (h1 : 1 ≤ j) :
    C.pointCount j (ℓ.enlargedZ j (hj.trans ℓ.ord_le)) ≤ 81 * C.pointCount j (ℓ.Z j) := by
  have hk := hj.trans ℓ.ord_le
  have hu := h.isUnion_r_Z hj h1
  have he : (C.r j hk).IsUnion (ℓ.enlargedZ j hk) := CubeGrid.isUnion_unionSites _
  rw [← CubeSystem.rCubeCount_mul_eq_pointCount hk he,
    ← CubeSystem.rCubeCount_mul_eq_pointCount hk hu, CubeSystem.rCubeCount_of_le hk,
    CubeSystem.rCubeCount_of_le hk, Label.enlargedZ, CubeGrid.inner_unionSites,
    Label.Z, (h.1 j hj h1).inner_compl, ← mul_assoc]
  exact Nat.mul_le_mul_right _ (Cubes.card_enlargeIter_le_two_mul_add_one 1 _)

/-- Conversion of the point count in a union of coarse cells to a finer order
([WL] `eq:constant-difference`, Core `def:collection`). -/
theorem Scales.pointCount_eq_pow_mul_of_isUnion {S : Scales} {D : ℕ} (hm : j + D ≤ S.k)
    {U : Finset (Site S.size)} (hU : (S.cells (j + D) hm).IsUnion U) :
    S.pointCount j U = S.L ^ (4 * D) * S.pointCount (j + D) U := by
  have hj : j ≤ S.k := (Nat.le_add_right j D).trans hm
  have hd : (S.cells j hj).side ∣ (S.cells (j + D) hm).side := by
    rw [cells_side, cells_side]
    exact pow_dvd_pow _ (Nat.le_add_right j D)
  rw [pointCount_of_le hj, pointCount_of_le hm, hU.card_pointsIn hd,
    hU.card_pointsIn (dvd_refl (S.cells (j + D) hm).side), Nat.div_self (CubeGrid.side_pos _),
    one_pow, mul_one, cells_side, cells_side, pow_add,
    Nat.mul_div_cancel_left _ (pow_pos S.L_pos _),
    mul_comm 4 D, pow_mul, mul_comm]

/-- A single order of [WL] `eq:history-quantities` is paid for by the label volume. -/
theorem Label.pointCount_Z_le_historyVolume (ℓ : Label C n) (hj : j ≤ n) :
    C.pointCount j (ℓ.Z j) ≤ ℓ.historyVolume univ := by
  have h := single_le_sum (s := range (n + 1))
    (f := fun k ↦ C.L ^ 4 * C.pointCount k (ℓ.Z k ∩ univ))
    (fun _ _ ↦ Nat.zero_le _) (mem_range.2 (Nat.lt_succ_of_le hj))
  rw [inter_univ] at h
  exact (Nat.le_mul_of_pos_left _ (pow_pos C.L_pos 4)).trans h

/-- Passing from the local count in Supplement `eq:stopped-density` to the full
history volume of [WL] `eq:history-quantities`. -/
theorem Label.collectionVolume_le_historyVolume (ℓ : Label C n) (R : CollectionRadii)
    (hj : j ≤ n) :
    ℓ.collectionVolume R j ≤ 81 * C.L ^ (4 * R.depth C j) * ℓ.historyVolume univ := by
  rcases lt_or_ge n (R.collectScale C j) with hm | hm
  · rw [ℓ.collectionVolume_of_lt hm, mul_assoc]
    exact Nat.mul_le_mul_left _ ((ℓ.pointCount_Z_le_historyVolume hj).trans
      (Nat.le_mul_of_pos_left _ (pow_pos C.L_pos _)))
  · rw [ℓ.collectionVolume_of_le hm]
    exact Nat.mul_le_mul (Nat.le_mul_of_pos_left _ (by norm_num : 0 < 81))
      (ℓ.pointCount_Z_le_historyVolume hm)

namespace TermAction

variable {P P₀ : Type*} {T : TermAction N C P} {T₀ : TermAction N C P₀}
  {ℓ₀ : Label C n} {R : CollectionRadii}

/-- In Supplement `prop:two-run-stopping`, the uncollected domains agree with those
of the trivial label off the one-layer enlargement of `Z_j` when `n < m_j`, and off
`Z_{m_j}` otherwise. The latter volume is counted at order `j` using the depth of
Core `def:collection`, `eq:collection-depth`. -/
theorem exists_rDomains_agree_off_local
    (h : T.IsCollection ℓ R) (h₀ : T₀.IsCollection ℓ₀ R)
    (htop : ℓ₀.NoLargeFields) (hc : ℓ.ConfinedRelics) (i : Fin n) :
    ∃ U : Finset (Site C.size), (C.pi (i + 1) (ℓ.succ_le_k i)).IsUnion U ∧
      C.pointCount (i + 1) U ≤ ℓ.collectionVolume R (i + 1) ∧
      ∀ X ∈ Cubes.domains (C.pi (i + 1) (ℓ.succ_le_k i)).num,
        Disjoint ((C.pi (i + 1) (ℓ.succ_le_k i)).unionSites X) U →
          (X ∈ T.rDomains ℓ i ↔ X ∈ T₀.rDomains ℓ₀ i) := by
  classical
  have hj := ℓ.succ_le_k i
  rw [T.rDomains_eq h i, T₀.rDomains_of_noLargeFields htop h₀ i]
  split_ifs with hm
  · rw [ℓ.collectionVolume_of_lt hm]
    refine ⟨ℓ.enlargedZ (i + 1) hj, (CubeGrid.isUnion_unionSites _).of_dvd
      (C.pi_side_dvd_r hj), hc.pointCount_enlargedZ_le i.isLt (Nat.succ_pos _), ?_⟩
    intro X hX hd
    exact iff_of_true (mem_filter.2 ⟨hX, ℓ.subset_innerΛ_of_disjoint hd,
      Label.not_isCollected_of_lt hm⟩) hX
  · have hmn := le_of_not_gt hm
    rw [ℓ.collectionVolume_of_le hmn]
    have hmk := hmn.trans ℓ.ord_le
    have hjm := R.self_le_collectScale C (i + 1)
    have hu := ℓ.isUnion_Z hmn
    refine ⟨ℓ.Z (R.collectScale C (i + 1)), hu.of_dvd (C.pi_side_dvd_pi_of_le hjm hmk), ?_, ?_⟩
    · exact (Scales.pointCount_eq_pow_mul_of_isUnion (D := R.depth C (i + 1)) hmk
        (hu.of_dvd (C.cells_side_dvd_pi hmk))).le
    · intro X hX hd
      refine iff_of_false (fun hx ↦ ?_) (notMem_empty _)
      obtain ⟨x, hxX⟩ := (CubeGrid.unionSites_nonempty (g := C.pi (i + 1) hj)).2
        (Cubes.mem_domains.1 hX).nonempty
      exact (mem_filter.1 hx).2.2 ⟨hmn, not_disjoint_iff.2
        ⟨x, C.unionSites_subset_contractTo hjm hmk X hxX,
          ℓ.Λ_subset_Ω _ (disjoint_compl_right_iff.1 hd hxX)⟩⟩

/-- Outside a controlled union of cubes the two sets of surviving domains agree.
For `m_j ≤ n`, a domain surviving collection misses `Ω_{m_j}` even after contraction
(Core `def:collection`, [WL] `eq:constant-difference`). -/
theorem exists_rDomains_agree_off (h : T.IsCollection ℓ R) (h₀ : T₀.IsCollection ℓ₀ R)
    (htop : ℓ₀.NoLargeFields) (hc : ℓ.ConfinedRelics) (i : Fin n) :
    ∃ U : Finset (Site C.size), (C.pi (i + 1) (ℓ.succ_le_k i)).IsUnion U ∧
      C.pointCount (i + 1) U ≤ 81 * C.L ^ (4 * R.depth C (i + 1)) * ℓ.historyVolume univ ∧
      ∀ X ∈ Cubes.domains (C.pi (i + 1) (ℓ.succ_le_k i)).num,
        Disjoint ((C.pi (i + 1) (ℓ.succ_le_k i)).unionSites X) U →
          (X ∈ T.rDomains ℓ i ↔ X ∈ T₀.rDomains ℓ₀ i) := by
  obtain ⟨U, hU, hcount, hoff⟩ := exists_rDomains_agree_off_local h h₀ htop hc i
  exact ⟨U, hU, hcount.trans (ℓ.collectionVolume_le_historyVolume R i.isLt), hoff⟩

/-- The flat 𝐑-term sums of Core `def:local-density` at one order in Supplement
`eq:stopped-density`. Both sums use the same function, with exponential decay
assumed here (expected for the difference of transported flat values from
Supplement `prop:two-run-stopping`). Only the collection branch costs `L^{4D_j}`. -/
theorem norm_sum_rDomains_sub_le_local
    (h : T.IsCollection ℓ R) (h₀ : T₀.IsCollection ℓ₀ R)
    (htop : ℓ₀.NoLargeFields) (hc : ℓ.ConfinedRelics) (i : Fin n)
    (hκ : kappaC + 1 ≤ κ) (hA : 0 ≤ A)
    (f : Finset (C.pi (i + 1) (ℓ.succ_le_k i)).Idx → ℂ)
    (hf : ∀ X ∈ Cubes.domains (C.pi (i + 1) (ℓ.succ_le_k i)).num,
      ‖f X‖ ≤ A * Real.exp (-κ * (C.pi (i + 1) (ℓ.succ_le_k i)).linSize X)) :
    ‖(∑ X ∈ T.rDomains ℓ i, f X) - ∑ X ∈ T₀.rDomains ℓ₀ i, f X‖ ≤
      2 ^ 9 * PolymerGrid.D7 * A * ℓ.collectionVolume R (i + 1) := by
  classical
  obtain ⟨U, hU, hcount, hoff⟩ := exists_rDomains_agree_off_local h h₀ htop hc i
  have hj := ℓ.succ_le_k i
  let π := C.pi (i + 1) hj
  let c := C.cells (i + 1) hj
  have hsub : T.rDomains ℓ i ⊆ Cubes.domains π.num := filter_subset _ _
  have hsub₀ : T₀.rDomains ℓ₀ i ⊆ Cubes.domains π.num := filter_subset _ _
  have he (s : Finset (Finset π.Idx)) (hs : s ⊆ Cubes.domains π.num) :
      ∑ X ∈ s, f X = ∑ X ∈ Cubes.domains π.num, if X ∈ s then f X else 0 := by
    rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.2 hs]
  rw [he _ hsub, he _ hsub₀, ← sum_sub_distrib]
  refine (CubeGrid.norm_sum_domains_meeting_le (C.cells_side_dvd_pi hj) hU hκ hA ?_ ?_).trans ?_
  · intro X hX
    have hcard : (1 : ℝ) ≤ #(c.pointsIn (π.unionSites X)) := by
      exact_mod_cast CubeSystem.card_pointsIn_pos hj (Cubes.mem_domains.1 hX).nonempty
    refine le_trans ?_ (le_mul_of_one_le_left (by positivity) hcard)
    split_ifs <;> simp only [sub_self, sub_zero, zero_sub, norm_neg, norm_zero] <;>
      first | exact hf X hX | positivity
  · intro X hX hd
    simp only [hoff X hX hd, sub_self]
  · have hD := PolymerGrid.D7_pos
    rw [← Scales.pointCount_of_le hj]
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hcount) (by positivity)

/-- The difference of sums over uncollected domains of a single order in
[WL] `eq:constant-difference`. Both terms use the same summand. -/
theorem norm_sum_rDomains_sub_le (h : T.IsCollection ℓ R) (h₀ : T₀.IsCollection ℓ₀ R)
    (htop : ℓ₀.NoLargeFields) (hc : ℓ.ConfinedRelics) (i : Fin n)
    (hκ : kappaC + 1 ≤ κ) (hA : 0 ≤ A) (f : Finset (C.pi (i + 1) (ℓ.succ_le_k i)).Idx → ℂ)
    (hf : ∀ X ∈ Cubes.domains (C.pi (i + 1) (ℓ.succ_le_k i)).num,
      ‖f X‖ ≤ A * Real.exp (-κ * (C.pi (i + 1) (ℓ.succ_le_k i)).linSize X)) :
    ‖(∑ X ∈ T.rDomains ℓ i, f X) - ∑ X ∈ T₀.rDomains ℓ₀ i, f X‖ ≤
      2 ^ 9 * PolymerGrid.D7 * 81 * ((C.L : ℝ) ^ (4 * R.depth C (i + 1)) * A) *
        ℓ.historyVolume univ := by
  have hD := PolymerGrid.D7_pos
  have hvol := ℓ.collectionVolume_le_historyVolume R i.isLt
  refine (norm_sum_rDomains_sub_le_local h h₀ htop hc i hκ hA f hf).trans ?_
  calc
    _ ≤ 2 ^ 9 * PolymerGrid.D7 * A *
        (81 * (C.L : ℝ) ^ (4 * R.depth C (i + 1)) * ℓ.historyVolume univ) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact_mod_cast hvol
    _ = _ := by ring

end TermAction

end CoreLean.WilsonLoop
