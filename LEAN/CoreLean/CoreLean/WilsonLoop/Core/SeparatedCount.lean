module

public import CoreLean.WilsonLoop.Core.SeparatedLabels
public import CoreLean.WilsonLoop.Core.StepCounts

/-!
# The count of a separated label

Core (`BALABAN_CORE.tex`), `lem:separated-count`: the boundary terms and the relic terms of a term of a density whose label is separated are countable (`eq:countable`), whatever the terms are.

* `CoreTerm.boundaryCount_le_of_far_scales`: the count at the scale `i`, if the domains of the lower scales `j < i` which are counted there have the linear size `6L^{i-j}`.
* `CoreTerm.IsDensityTerm.hasCountableBoundaryTerms_of_separated`: the lemma.

At the scale `j = i` a domain is counted once, whether it carries a boundary term, a relic term, or both, so that the sum at this scale is at most `c_dom` and the bound `2c_dom` needs no separate count of the relic terms.
The Core assumes `L ≥ 11` and confined relic regions; here `R_i ≥ 11` for `i ≤ n` is used, and the separation contains what is needed of the confinement, because a relic region `(X, m)` lies in `Z_m`.
-/

@[expose] public section

open Finset

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks Cubes

/-- **The largest layer of a set is attained** if it is not the layer `0`. -/
theorem Label.not_disjoint_of_topLayer_eq {C : CubeSystem} {n : ℕ} (ℓ : Label C n) {A : Finset (Site C.size)} {i : ℕ} (hi : 0 < i) (h : ℓ.topLayer A = i) : ¬ Disjoint A (ℓ.Ω i) := by
  have hne : ((range (n + 1)).filter fun i ↦ ¬ Disjoint A (ℓ.Ω i)).Nonempty := by
    by_contra hne
    rw [Label.topLayer, not_nonempty_iff_eq_empty.1 hne, sup_empty] at h
    exact hi.ne h
  obtain ⟨m, hm, hs⟩ := exists_mem_eq_sup _ hne id
  have hmi : m = i := hs.symm.trans h
  exact hmi ▸ (mem_filter.1 hm).2

namespace CoreTerm

variable {N : ℕ} {C : CubeSystem} {G : GaugeGroup N} {n : ℕ}

open Classical in
/-- **The count at the scale `i`** (Core, the proof of `lem:separated-count`, "The count"): if the domains of the scales `j < i` which are counted there have the linear size `6L^{i-j}`, the count is at most `2c_dom`. -/
theorem boundaryCount_le_of_far_scales (t : CoreTerm C G n) {i : ℕ} (hi : i ≤ C.k) (Δ : (C.pi i hi).Idx)
    (hfar : ∀ (j : Fin n) (X : Finset (C.pi ((j : ℕ) + 1) (t.label.succ_le_k j)).Idx), IsConn X → (j : ℕ) + 1 < i →
      t.CountsBoundary i hi Δ j X ∨ t.CountsRelic i hi Δ j X → 6 * (C.L : ℝ) ^ (i - ((j : ℕ) + 1)) ≤ (C.pi _ (t.label.succ_le_k j)).linSize X) :
    t.boundaryCount i hi Δ ≤ 2 * PolymerGrid.D7 := by
  have hD7 := PolymerGrid.D7_pos
  -- one scale
  have hone : ∀ j : Fin n, ∑ X ∈ (Cubes.domains (C.pi ((j : ℕ) + 1) (t.label.succ_le_k j)).num).filter (fun X ↦ (j : ℕ) + 1 ≤ i ∧ (t.CountsBoundary i hi Δ j X ∨ t.CountsRelic i hi Δ j X)),
      Real.exp (-(kappaC + 1) * (C.pi ((j : ℕ) + 1) (t.label.succ_le_k j)).linSize X) ≤ if (j : ℕ) + 1 ≤ i then (1 / 2) ^ (i - ((j : ℕ) + 1)) * PolymerGrid.D7 else 0 := fun j ↦ by
    split_ifs with hji
    · have h1 := CubeGrid.sum_cover_mem_le (C.pi_side_dvd_pi_of_le hji hi) Δ (𝓕 := (Cubes.domains (C.pi ((j : ℕ) + 1) (t.label.succ_le_k j)).num).filter
        (fun X ↦ (j : ℕ) + 1 ≤ i ∧ (t.CountsBoundary i hi Δ j X ∨ t.CountsRelic i hi Δ j X))) fun X hX ↦ ⟨mem_domains.1 (mem_filter.1 hX).1, by
          rcases (mem_filter.1 hX).2.2 with h | ⟨r, hr, -, -, -, -, h⟩
          · exact h.2.2.2
          · exact h⟩
      rw [C.pi_side_div hji _ hi] at h1
      rcases hji.lt_or_eq with hlt | heq
      · have h2 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (-(6 * (C.L : ℝ) ^ (i - ((j : ℕ) + 1))))).le
        have h3 := mul_le_mul_of_nonneg_right (pow_mul_exp_le (L := C.L) (m := i - ((j : ℕ) + 1)) (by have := C.three_le_L; omega)) hD7.le
        refine le_trans ?_ (h2.trans (le_trans (le_of_eq (by ring)) h3))
        rw [mul_sum]
        refine sum_le_sum fun X hX ↦ ?_
        have h4 := hfar j X (mem_domains.1 (mem_filter.1 hX).1) hlt (mem_filter.1 hX).2.2
        rw [← Real.exp_add]
        exact Real.exp_le_exp.2 (by linarith only [h4])
      · have h0 : i - ((j : ℕ) + 1) = 0 := by omega
        rw [h0, pow_zero, Nat.cast_one, one_pow, one_mul] at h1
        rw [h0, pow_zero, one_mul]
        refine (sum_le_sum fun X _ ↦ Real.exp_le_exp.2 ?_).trans h1
        have h2 := (C.pi ((j : ℕ) + 1) (t.label.succ_le_k j)).linSize_nonneg X
        linarith only [h2]
    · exact (sum_eq_zero fun X hX ↦ absurd (mem_filter.1 hX).2.1 hji).le
  -- the sum over the scales
  refine (sum_le_sum fun j _ ↦ hone j).trans ?_
  rw [Fin.sum_univ_eq_sum_range (fun j ↦ if j + 1 ≤ i then (1 / 2 : ℝ) ^ (i - (j + 1)) * PolymerGrid.D7 else 0) n, ← sum_filter, ← sum_mul]
  refine mul_le_mul_of_nonneg_right ?_ hD7.le
  calc ∑ j ∈ range n with j + 1 ≤ i, (1 / 2 : ℝ) ^ (i - (j + 1))
      = ∑ m ∈ ((range n).filter fun j ↦ j + 1 ≤ i).image fun j ↦ i - (j + 1), (1 / 2 : ℝ) ^ m :=
        (sum_image fun a ha b hb hab ↦ by have h1 := (mem_filter.1 ha).2; have h2 := (mem_filter.1 hb).2; omega).symm
    _ ≤ ∑ m ∈ range (i + 1), (1 / 2 : ℝ) ^ m := sum_le_sum_of_subset_of_nonneg (fun m hm ↦ by
        obtain ⟨j, -, rfl⟩ := mem_image.1 hm
        exact mem_range.2 (by omega)) fun _ _ _ ↦ by positivity
    _ ≤ 2 := sum_geometric_two_le _

variable [CompactSpace G.carrier] [NeZero N] {t : CoreTerm C G n} {c : DensityConstants C G} {D : DensityCouplings N C} {Sp : DensitySpaces N C}

/-- **The count of a separated label** (Core, `lem:separated-count`): the boundary and relic terms of a term of a density with a separated label are countable, whatever the terms are. A domain of a scale `j < i` whose support has a site in `Ω_i`
has the linear size `6L^{i-j}` (`lem:boundary-geometry`(v), `Label.linSize_separated`). -/
theorem IsDensityTerm.hasCountableBoundaryTerms_of_separated (ht : t.IsDensityTerm c D Sp) (hsep : t.label.Separated) (hR : ∀ i ≤ n, 11 ≤ C.R i) : t.HasCountableBoundaryTerms := by
  intro i hi Δ
  have hsep' : ∀ i', 1 ≤ i' → i' < n → DistGE (8 * (C.M * C.R (i' + 1) * C.L ^ (i' + 1))) (t.label.Ω (i' + 1)) (t.label.Z i') := fun i' h1 h2 ↦ by
    have := hsep i' h1 h2
    rwa [mul_assoc 8, mul_assoc 8] at this
  have key : ∀ (m : ℕ) (hm : 1 ≤ m) (hmi : m < i) (hmk : m ≤ C.k) (X : Finset (C.pi m hmk).Idx) (w k : ℕ), IsConn X → w = 0 ∨ w = 3 → k ≤ C.R m / 8 + 4 →
      (∃ y ∈ (C.pi m hmk).unionSites X, ∃ z ∈ t.label.Z m, dinf y z ≤ 2 * (C.M * C.R m * C.L ^ m)) → t.label.layerIndex (t.label.boundarySupport m hmk w k X) m = i →
        6 * (C.L : ℝ) ^ (i - m) ≤ (C.pi m hmk).linSize X := by
    rintro m hm hmi hmk X w k hX hw hk ⟨y, hy, z, hz, hyz⟩ hl
    have h1 : t.label.topLayer (t.label.boundarySupport m hmk w k X) = i := by rw [Label.layerIndex] at hl; omega
    obtain ⟨x, hx, hxΩ⟩ := not_disjoint_iff.1 (t.label.not_disjoint_of_topLayer_eq (by omega) h1)
    exact t.label.linSize_separated hm hmi hi hX (by omega) hk (hR m (by omega)) (hR i hi) hsep' hy hz hyz hx hxΩ
  refine t.boundaryCount_le_of_far_scales _ Δ fun j X hX hji h ↦ ?_
  rcases h with ⟨h1, -, h3, -⟩ | ⟨⟨m, Y⟩, hr, h1, h2, -, h4, -⟩
  · obtain ⟨ρ', hb, -⟩ := ht.boundary j
    rw [hb.support_eq X h1] at h3
    obtain ⟨y, hy, hyZ⟩ := not_disjoint_iff.1 (mem_filter.1 h1).2.2
    obtain ⟨z, hz, hyz⟩ := t.label.exists_dinf_le_of_mem_enlargedZ hyZ
    exact key _ (Nat.succ_pos _) hji _ X _ _ hX hb.width_eq hb.range_le ⟨y, hy, z, hz, hyz⟩ h3
  · obtain rfl : m = (j : ℕ) + 1 := h1
    obtain ⟨ρ', hb, -⟩ := ht.relic _ hr
    have hcube := ht.relic_cube _ hr
    have hXc : X = {(t.relicTerm _ hr).cube} := CubeGrid.unionSites_injective (h2.symm.trans (CubeGrid.unionSites_singleton _).symm)
    rw [hb.support_eq _ (Set.mem_singleton _), ← hXc] at h4
    have hy : (C.pi ((j : ℕ) + 1) (t.label.relic_scale_le_k hr)).centre (t.relicTerm _ hr).cube ∈ (C.pi ((j : ℕ) + 1) (t.label.relic_scale_le_k hr)).sites (t.relicTerm _ hr).cube :=
      CubeGrid.centre_mem_sites _
    refine key _ (Nat.succ_pos _) hji _ X _ _ hX hb.width_eq hb.range_le ⟨_, h2 ▸ hy, _, mem_compl.2 fun hy' ↦ ?_, (dinf_self _).le.trans (Nat.zero_le _)⟩ h4
    exact disjoint_left.1 (t.label.relic_disjoint_Λ _ hr) (CubeGrid.mem_inner.1 hcube.1 hy) hy'

end CoreTerm

/-- **The boundary terms of a density whose labels are separated are countable** (Core, `lem:separated-count`, the last statement; the count of `thm:r-operation`(vii)). -/
theorem Density.hasCountableBoundaryTerms_of_separated {N : ℕ} {C : CubeSystem} {G : GaugeGroup N} {n : ℕ} [CompactSpace G.carrier] [NeZero N] {ϱ : Density C G n} {c : DensityConstants C G} {D : DensityCouplings N C}
    {Sp : DensitySpaces N C} (h : ∀ t, (ϱ.term t).IsDensityTerm c D Sp) (hsep : ∀ t, (ϱ.term t).label.Separated) (hR : ∀ i ≤ n, 11 ≤ C.R i) : ϱ.HasCountableBoundaryTerms :=
  fun t ↦ (h t).hasCountableBoundaryTerms_of_separated (hsep t) hR

end CoreLean.WilsonLoop

end
