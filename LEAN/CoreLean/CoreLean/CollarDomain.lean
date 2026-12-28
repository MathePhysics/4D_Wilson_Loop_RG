module

public import CoreLean.WalkSupport
public import CoreLean.RetainedUnitFormTrivialReblock

@[expose] public section

/-! # The Dirichlet domain of a step on a support

BALABAN_CORE.tex, after `def:step-setting` ("The support of the step"): the operators of the old sequence of a step on a support have the Dirichlet
domain which is `Ω₁` with cubes adjoined. Here these are the cubes of side `Ma₀` with a point within `Ma₀` of `Ω₁`; the core adjoins
`2(R_W + 12)` layers of cubes of side `M_wa₀`, which lie within `Ma₀` of `Ω₁`.

* `SeqDom.collarDomain`: the domain. It is wide (`collarDomain_isWide`), a union of cells of the walks (`collarDomain_grid`), and lies within
  `2Ma₀` of `Ω₁` (`exists_dist_le_of_mem_collarDomain`).
* `isWalkSupport_collarDomain`: a set which contains the points within `Ma₁` of `Ω₁` is a support of the walks. -/

open Set

noncomputable section

namespace CoreLean

open Lattices SeqDom SequenceAverages SequenceIndex RetainedUnit WalkFamilies WalkLocal

namespace Lattices.SeqDom

variable (S : SeqDom)

/-- The side `Ma₀` of the cubes of the domain. -/
abbrev collarSide : ℝ := ((S.L ^ S.mM : ℕ) : ℝ) * sp S.L S.k 0

/-- **The Dirichlet domain of a step on a support**: the union of the cubes of side `Ma₀` which have a point within `Ma₀` of `Ω₁`. -/
def collarDomain : Set (Tor (ellT S.L S.mT)) :=
  ⋃ c ∈ {c | c ∈ Lat (ellT S.L S.mT) S.collarSide ∧ ∃ v ∈ cell S.collarSide c, ∃ y ∈ S.Ω 1, dist v y ≤ S.collarSide}, cell S.collarSide c

theorem collarSide_pos : 0 < S.collarSide :=
  mul_pos (by exact_mod_cast pow_pos S.Lpos _) (Lattices.sp_pos S.Lpos 0)

variable {S}

/-- The domain contains the points within `Ma₀` of `Ω₁`. -/
theorem mem_collarDomain {z y : Tor (ellT S.L S.mT)} (hy : y ∈ S.Ω 1) (h : dist z y ≤ S.collarSide) : z ∈ S.collarDomain := by
  obtain ⟨c, hc, hz⟩ := cells_cover S.collarSide_pos z
  exact mem_iUnion₂.2 ⟨c, ⟨hc, z, hz, y, hy, h⟩, hz⟩

/-- The domain lies within `2Ma₀` of `Ω₁`. -/
theorem exists_dist_le_of_mem_collarDomain {z : Tor (ellT S.L S.mT)} (hz : z ∈ S.collarDomain) : ∃ y ∈ S.Ω 1, dist z y ≤ 2 * S.collarSide := by
  obtain ⟨c, ⟨-, v, hv, y, hy, h⟩, hzc⟩ := mem_iUnion₂.1 hz
  have h1 : dist z c ≤ S.collarSide / 2 := Metric.mem_closedBall.1 hzc
  have h2 : dist v c ≤ S.collarSide / 2 := Metric.mem_closedBall.1 hv
  refine ⟨y, hy, ?_⟩
  linarith only [dist_triangle z c y, dist_triangle c v y, h1, dist_comm c v ▸ h2, h]

/-- The domain contains `Ω₁`. -/
theorem Ω_one_subset_collarDomain : S.Ω 1 ⊆ S.collarDomain := fun z hz => mem_collarDomain hz (by rw [dist_self]; exact S.collarSide_pos.le)

/-- A point within `RMa_{j-1}` of `Ω_j`, `j ≥ 2`, lies in `Ω₁` (`eq:separation`). -/
theorem mem_Ω_one_of_dist {j : ℕ} (hj : 1 ≤ j) (hjk : j < S.k) {z y : Tor (ellT S.L S.mT)} (hy : y ∈ S.Ω (j + 1))
    (h : dist z y ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) * sp S.L S.k j) : z ∈ S.Ω 1 := by
  by_contra hz
  have hz' : z ∈ (S.Ω j)ᶜ := fun h' => hz (S.Ω_anti hj h')
  exact absurd ((S.sep j hj hjk ⟨z, hz'⟩ ⟨y, hy⟩).trans_le (setDist_le hz' hy)) (not_lt.2 h)

/-- The domain is wide, when `5L ≤ M`. -/
theorem collarDomain_isWide (hM : 5 * S.L ≤ S.L ^ S.mM) : S.IsWide S.collarDomain := by
  refine Or.inr fun z ⟨y, hy, h⟩ => mem_collarDomain hy (h.trans ?_)
  rw [sp_succ, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hM) (Lattices.sp_pos S.Lpos 0).le

/-- The domain contains the points within `3a_j` of `Ω_j`, `j ≥ 1`, when `5L ≤ M`. -/
theorem mem_collarDomain_of_dist {j : ℕ} (hj : 1 ≤ j) (hjk : j ≤ S.k) (hM : 5 * S.L ≤ S.L ^ S.mM) {z y : Tor (ellT S.L S.mT)} (hy : y ∈ S.Ω j)
    (h : dist z y ≤ 3 * sp S.L S.k j) : z ∈ S.collarDomain := by
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  have hs := Lattices.sp_pos (k := S.k) S.Lpos i
  have h3 : 3 * sp S.L S.k (i + 1) ≤ ((S.L ^ S.mM : ℕ) : ℝ) * sp S.L S.k i := by
    rw [sp_succ, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : 3 * S.L ≤ S.L ^ S.mM)) hs.le
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · exact mem_collarDomain hy (h.trans h3)
  · refine Ω_one_subset_collarDomain (mem_Ω_one_of_dist hi hjk hy (h.trans (h3.trans ?_)))
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_mul_of_pos_left _ S.one_le_R) hs.le

/-- The domain is a union of cells of side `Ma₀`. -/
theorem collarDomain_cells : S.collarDomain = univ ∨ ∃ C : Set (Tor (ellT S.L S.mT)),
    C ⊆ Lat (ellT S.L S.mT) (((S.L ^ S.mM : ℕ) : ℝ) * sp S.L S.k 0) ∧ S.collarDomain = ⋃ c ∈ C, cell (((S.L ^ S.mM : ℕ) : ℝ) * sp S.L S.k 0) c :=
  Or.inr ⟨{c | c ∈ Lat (ellT S.L S.mT) S.collarSide ∧ ∃ v ∈ cell S.collarSide c, ∃ y ∈ S.Ω 1, dist v y ≤ S.collarSide}, fun _ hc => hc.1, rfl⟩

end Lattices.SeqDom

/-- The domain is a Dirichlet domain of the walks of a step. -/
theorem collarDomain_grid (S : SeqDom) (n mw : ℕ) (hmw : mw ≤ (oldSeq S n).mM) (hC : RetainedBaseCells (oldSeq S n) mw)
    (hM : 12 ≤ (walkSeq S n mw hmw hC).L ^ (walkSeq S n mw hmw hC).mM) (hR : 12 * (walkSeq S n mw hmw hC).L ≤ (walkSeq S n mw hmw hC).R) :
    WalkBridge.GridDirichlet (walkSeq S n mw hmw hC) hM hR S.collarDomain :=
  gridDirichlet_reblock (oldSeq S n) mw hmw hmw le_rfl hC (collarDomain_cells (S := S)) hM hR

/-- **A set which contains the points within `3Ma₀` of `Ω₁` is a support of the walks of a step** with the Dirichlet domain `collarDomain`, when
`(24 + 2R_W)L·L^{m_w} ≤ M`: the points within `2(R_W + 12)M_wa_0` of the domain and those within `2(R_W + 12)M_wa_1` of `Ω₁` lie within `3Ma₀` of `Ω₁`,
and those within `2(R_W + 12)M_wa_j` of `Ω_j`, `j ≥ 2`, lie in `Ω₁`. -/
theorem isWalkSupport_collarDomain {S : SeqDom} {n mw RW : ℕ} (hn : n ≤ S.k) (hM : (24 + 2 * RW) * S.L ^ mw * S.L ≤ S.L ^ S.mM)
    {W : Set (Site (SequenceAverages.N0 S))} (hW : ∀ x, ∀ v ∈ S.Ω 1, dist (S.ef x) v ≤ 3 * S.collarSide → x ∈ W) :
    IsWalkSupport S n mw RW S.collarDomain W := by
  have hs := fun j => Lattices.sp_pos (k := S.k) S.Lpos j
  have hL3 : (3 : ℝ) ≤ S.L := by exact_mod_cast S.three_le_L
  have hMc : (24 + 2 * (RW : ℝ)) * ((S.L ^ mw : ℕ) : ℝ) * S.L ≤ ((S.L ^ S.mM : ℕ) : ℝ) := by exact_mod_cast hM
  have hb : 0 ≤ (24 + 2 * (RW : ℝ)) * ((S.L ^ mw : ℕ) : ℝ) := by positivity
  have hb1 : (24 + 2 * (RW : ℝ)) * ((S.L ^ mw : ℕ) : ℝ) ≤ ((S.L ^ S.mM : ℕ) : ℝ) :=
    (le_mul_of_one_le_right hb (by linarith only [hL3])).trans hMc
  have key : ∀ j, 2 * ((RW : ℝ) + 12) * (((S.L ^ mw : ℕ) : ℝ) * sp S.L S.k j) = (24 + 2 * (RW : ℝ)) * ((S.L ^ mw : ℕ) : ℝ) * sp S.L S.k j :=
    fun j => by ring
  refine ⟨fun x v hv h => ?_, fun j hj hjn x v hv h => ?_⟩
  · obtain ⟨y, hy, hvy⟩ := exists_dist_le_of_mem_collarDomain hv
    refine hW x y hy ((dist_triangle _ v _).trans ((add_le_add (h.trans ((key 0).le.trans (mul_le_mul_of_nonneg_right hb1 (hs 0).le))) hvy).trans ?_))
    exact le_of_eq (by unfold collarSide; ring)
  · rw [key] at h
    rcases Nat.eq_or_lt_of_le hj with rfl | hj2
    · refine hW x v hv (h.trans ?_)
      rw [sp_succ, ← mul_assoc]
      exact (mul_le_mul_of_nonneg_right hMc (hs 0).le).trans (le_mul_of_one_le_left S.collarSide_pos.le (by norm_num))
    · obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
      have h2 : S.ef x ∈ S.Ω 1 := by
        refine mem_Ω_one_of_dist (by omega) (by omega) hv (h.trans ?_)
        rw [sp_succ, ← mul_assoc]
        refine mul_le_mul_of_nonneg_right (hMc.trans ?_) (hs i).le
        exact_mod_cast Nat.le_mul_of_pos_left _ S.one_le_R
      exact hW x _ h2 (by rw [dist_self]; exact mul_nonneg (by norm_num) S.collarSide_pos.le)

end CoreLean

end
