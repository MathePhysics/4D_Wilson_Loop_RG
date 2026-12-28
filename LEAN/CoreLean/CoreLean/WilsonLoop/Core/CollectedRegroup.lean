module

public import CoreLean.WilsonLoop.Core.CollectedTotal

@[expose] public section

/-!
# The regrouping of the terms of the operation

Core, `def:collection` and the proof of `thm:step-density`, "The terms of the operation of the old scales": over the domains `X ⊂ Λ_j^{∼-1}` whose set
`X^{(D)}` meets `Ω_m`, `m = j + D`, the sum of the terms `𝐑^{(j)}(X, U)` is the sum over `z ∈ T^{(m)} ∩ Λ_m^{∼-1}` of the collected family `𝐄'_j(Λ_m, U, z)`
plus the sum of the collected boundary terms.

* `Label.collectedWeight_eq_zero`: the weight vanishes at the domains in `Λ_m^{∼-1}`.
* `RTermFamily.sum_collected_eq`: the regrouping.
-/

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Cubes

variable {N : ℕ} {G : GaugeGroup N} {C : CubeSystem} {n : ℕ}

/-- The number of the points of a domain is positive. -/
theorem CubeSystem.card_pointsIn_pos {m : ℕ} (hm : m ≤ C.k) {Xh : Finset (C.pi m hm).Idx} (h : Xh.Nonempty) :
    0 < ((C.cells m hm).pointsIn ((C.pi m hm).unionSites Xh)).card := by
  rw [CubeGrid.card_pointsIn_unionSites (C.cells_side_dvd_pi hm)]
  exact Nat.mul_pos (card_pos.2 h) (pow_pos (Nat.div_pos (Nat.le_of_dvd (C.pi m hm).side_pos (C.cells_side_dvd_pi hm)) (C.cells m hm).side_pos) 4)

/-- **The weight of a collected boundary term vanishes at the domains in `Λ_m^{∼-1}`** (Core, `def:collection`(ii)). -/
theorem Label.collectedWeight_eq_zero (ℓ : Label C n) (m : ℕ) (hm : m ≤ C.k) {Xh : Finset (C.pi m hm).Idx}
    (h : (C.pi m hm).unionSites Xh ⊆ ℓ.innerΛ m hm) : ℓ.collectedWeight m hm Xh = 0 := by
  have h1 : (C.pi m hm).unionSites Xh ⊆ ℓ.Λ m := h.trans (CubeGrid.shrinkSites_subset _ _)
  rw [collectedWeight, ite_eq_left h1, sdiff_eq_empty_iff_subset.2 h]
  simp [CubeGrid.pointsIn]

/-- **The share of the points in `Λ_m^{∼-1}` and the weight add up to one** at a domain in `Λ_m`. -/
theorem Label.card_mul_inv_add_collectedWeight (ℓ : Label C n) (m : ℕ) (hm : m ≤ C.k) {Xh : Finset (C.pi m hm).Idx} (hX : Xh.Nonempty)
    (h : (C.pi m hm).unionSites Xh ⊆ ℓ.Λ m) :
    ((((C.cells m hm).pointsIn (ℓ.innerΛ m hm)).filter fun z => z ∈ (C.cells m hm).pointsIn ((C.pi m hm).unionSites Xh)).card : ℝ) *
      ((((C.cells m hm).pointsIn ((C.pi m hm).unionSites Xh)).card : ℝ))⁻¹ + ℓ.collectedWeight m hm Xh = 1 := by
  classical
  have h0 : (((C.cells m hm).pointsIn ((C.pi m hm).unionSites Xh)).card : ℝ) ≠ 0 := by exact_mod_cast (CubeSystem.card_pointsIn_pos hm hX).ne'
  have h1 : (((C.cells m hm).pointsIn (ℓ.innerΛ m hm)).filter fun z => z ∈ (C.cells m hm).pointsIn ((C.pi m hm).unionSites Xh)).card +
      ((C.cells m hm).pointsIn ((C.pi m hm).unionSites Xh \ ℓ.innerΛ m hm)).card = ((C.cells m hm).pointsIn ((C.pi m hm).unionSites Xh)).card := by
    rw [← card_union_of_disjoint]
    · refine congrArg card ?_
      ext z
      simp only [mem_union, mem_filter, CubeGrid.mem_pointsIn, mem_sdiff]
      tauto
    · refine disjoint_left.2 fun z hz hz' => ?_
      rw [mem_filter, CubeGrid.mem_pointsIn] at hz
      rw [CubeGrid.mem_pointsIn, mem_sdiff] at hz'
      exact hz'.2 hz.1
  rw [collectedWeight, ite_eq_left h, ← div_eq_mul_inv, ← add_div, div_eq_one_iff_eq h0]
  exact_mod_cast h1

variable {j : ℕ} {hj : j ≤ C.k}

open Classical in
/-- **The regrouping of the terms of the operation** (Core, `def:collection`, the remark after it, and the proof of `thm:step-density`): the terms of
the domains `X ⊂ Λ_j^{∼-1}` with `X^{(D)}` meeting `Ω_m` are the terms of the collected family over the points of `Λ_m^{∼-1}` and the collected boundary
terms. -/
theorem RTermFamily.sum_collected_eq (R : RTermFamily N (C.pi j hj)) (ℓ : Label C n) {D : ℕ} (hw : R.width = 0 ∨ R.width ≤ 3 ∧ 2 ≤ D)
    (hm : j + D ≤ C.k) (hΛ : ℓ.Λ (j + D) ⊆ ℓ.innerΛ j hj) (a : ℂ) (hG : G.LieInput) (U : Config N C.size) :
    ∑ X ∈ (domains (C.pi j hj).num).filter fun X => (C.pi j hj).unionSites X ⊆ ℓ.innerΛ j hj ∧
        ¬ Disjoint ((C.pi (j + D) hm).unionSites (C.contractIter j D hm X)) (ℓ.Ω (j + D)), R X (PairOn.ofCurrent a hG (R.sites X) U) =
      ∑ z ∈ (C.cells (j + D) hm).pointsIn (ℓ.innerΛ (j + D) hm), (R.collectedFamily D hm).sumIn a hG (ℓ.Λ (j + D)) U z +
        ∑ Xh ∈ (domains (C.pi (j + D) hm).num).filter fun Xh => ¬ Disjoint ((C.pi (j + D) hm).unionSites Xh) (ℓ.Ω (j + D)),
          R.collectedBoundary ℓ D hm Xh (PairOn.ofCurrent a hG _ U) := by
  set T : Finset (C.pi (j + D) hm).Idx → ℂ := fun Xh =>
    ∑ X ∈ C.collectedFrom j D hm Xh, R.valueOn X (PairOn.ofCurrent a hG ((C.pi (j + D) hm).unionSites Xh) U) with hT
  set T' : Finset (C.pi (j + D) hm).Idx → ℂ := fun Xh =>
    ∑ X ∈ (C.collectedFrom j D hm Xh).filter fun X ↦ (C.pi j hj).unionSites X ⊆ ℓ.innerΛ j hj,
      R.valueOn X (PairOn.ofCurrent a hG ((C.pi (j + D) hm).unionSites Xh) U) with hT'
  -- in `Λ_m` the condition on the domain holds
  have hTT : ∀ Xh, (C.pi (j + D) hm).unionSites Xh ⊆ ℓ.Λ (j + D) → T' Xh = T Xh := fun Xh hXh =>
    congrArg (fun s : Finset _ => ∑ X ∈ s, R.valueOn X (PairOn.ofCurrent a hG ((C.pi (j + D) hm).unionSites Xh) U))
      (filter_true_of_mem fun X hX => by
        have h1 := (CubeSystem.mem_collectedFrom.1 hX).2
        exact ((CubeSystem.unionSites_subset_contractIter hm X).trans_eq (by rw [h1])).trans (hXh.trans hΛ))
  -- the left side, by the set `X^{(D)}`
  have hL : ∑ X ∈ (domains (C.pi j hj).num).filter (fun X => (C.pi j hj).unionSites X ⊆ ℓ.innerΛ j hj ∧
        ¬ Disjoint ((C.pi (j + D) hm).unionSites (C.contractIter j D hm X)) (ℓ.Ω (j + D))), R X (PairOn.ofCurrent a hG (R.sites X) U) =
      ∑ Xh ∈ (domains (C.pi (j + D) hm).num).filter (fun Xh => ¬ Disjoint ((C.pi (j + D) hm).unionSites Xh) (ℓ.Ω (j + D))), T' Xh := by
    rw [← sum_fiberwise_of_maps_to (g := fun X => C.contractIter j D hm X)
      (t := (domains (C.pi (j + D) hm).num).filter fun Xh => ¬ Disjoint ((C.pi (j + D) hm).unionSites Xh) (ℓ.Ω (j + D)))
      (fun X hX => mem_filter.2 ⟨mem_domains.2 (CubeSystem.IsConn.contractIter hm (mem_domains.1 (mem_filter.1 hX).1)), (mem_filter.1 hX).2.2⟩)]
    refine sum_congr rfl fun Xh hXh => ?_
    refine sum_congr ?_ fun X hX => ?_
    · ext X
      rw [mem_filter, mem_filter, mem_filter, CubeSystem.mem_collectedFrom, mem_domains]
      constructor
      · exact fun h => ⟨⟨h.1.1, h.2⟩, h.1.2.1⟩
      · exact fun h => ⟨⟨h.1.1, h.2, by rw [h.1.2]; exact (mem_filter.1 hXh).2⟩, h.1.2⟩
    · have h1 := (CubeSystem.mem_collectedFrom.1 (mem_filter.1 hX).1).2
      have hs : R.sites X ⊆ (C.pi (j + D) hm).unionSites Xh := (C.unionSites_enlargeIter_subset_contractIter hw hm X).trans_eq (by rw [h1])
      rw [R.valueOn_eq hs, PairOn.restrict_ofCurrent]
  -- the collected family
  have hE : ∑ z ∈ (C.cells (j + D) hm).pointsIn (ℓ.innerΛ (j + D) hm), (R.collectedFamily D hm).sumIn a hG (ℓ.Λ (j + D)) U z =
      ∑ Xh ∈ (domains (C.pi (j + D) hm).num).filter (fun Xh => (C.pi (j + D) hm).unionSites Xh ⊆ ℓ.Λ (j + D)),
        ((((C.cells (j + D) hm).pointsIn (ℓ.innerΛ (j + D) hm)).filter fun z =>
          z ∈ (C.cells (j + D) hm).pointsIn ((C.pi (j + D) hm).unionSites Xh)).card : ℂ) *
          ((((C.cells (j + D) hm).pointsIn ((C.pi (j + D) hm).unionSites Xh)).card : ℂ)⁻¹ * T Xh) := by
    have h2 : ∀ z, (R.collectedFamily D hm).sumIn a hG (ℓ.Λ (j + D)) U z =
        ∑ Xh ∈ (domains (C.pi (j + D) hm).num).filter (fun Xh => (C.pi (j + D) hm).unionSites Xh ⊆ ℓ.Λ (j + D)),
          if z ∈ (C.cells (j + D) hm).pointsIn ((C.pi (j + D) hm).unionSites Xh) then
            (((C.cells (j + D) hm).pointsIn ((C.pi (j + D) hm).unionSites Xh)).card : ℂ)⁻¹ * T Xh else 0 := fun z => by
      rw [← sum_filter, filter_filter]
      exact sum_congr (filter_congr fun X _ => and_comm) fun _ _ => rfl
    rw [sum_congr rfl fun z _ => h2 z, sum_comm]
    refine sum_congr rfl fun Xh _ => ?_
    rw [← sum_filter, sum_const, nsmul_eq_mul]
  -- the domains in `Λ_m` meet `Ω_m`
  have hsub : (domains (C.pi (j + D) hm).num).filter (fun Xh => (C.pi (j + D) hm).unionSites Xh ⊆ ℓ.Λ (j + D)) ⊆
      (domains (C.pi (j + D) hm).num).filter fun Xh => ¬ Disjoint ((C.pi (j + D) hm).unionSites Xh) (ℓ.Ω (j + D)) := fun Xh hXh => by
    obtain ⟨hd, hs⟩ := mem_filter.1 hXh
    refine mem_filter.2 ⟨hd, fun hdis => ?_⟩
    obtain ⟨c, hc⟩ := (mem_domains.1 hd).nonempty
    have hx : (C.pi (j + D) hm).centre c ∈ (C.pi (j + D) hm).unionSites Xh :=
      CubeGrid.mem_unionSites.2 ((CubeGrid.cubeOf_centre c).symm ▸ hc)
    exact disjoint_left.1 hdis hx (ℓ.Λ_subset_Ω _ (hs hx))
  rw [hL, hE, ← sum_filter_add_sum_filter_not _ (fun Xh => (C.pi (j + D) hm).unionSites Xh ⊆ ℓ.Λ (j + D)) T',
    ← sum_filter_add_sum_filter_not _ (fun Xh => (C.pi (j + D) hm).unionSites Xh ⊆ ℓ.Λ (j + D)) (fun Xh => R.collectedBoundary ℓ D hm Xh _), ← add_assoc]
  have hfil : ((domains (C.pi (j + D) hm).num).filter fun Xh => ¬ Disjoint ((C.pi (j + D) hm).unionSites Xh) (ℓ.Ω (j + D))).filter
      (fun Xh => (C.pi (j + D) hm).unionSites Xh ⊆ ℓ.Λ (j + D)) =
      (domains (C.pi (j + D) hm).num).filter fun Xh => (C.pi (j + D) hm).unionSites Xh ⊆ ℓ.Λ (j + D) := by
    ext Xh
    exact ⟨fun h => mem_filter.2 ⟨(mem_filter.1 (mem_filter.1 h).1).1, (mem_filter.1 h).2⟩, fun h => mem_filter.2 ⟨hsub h, (mem_filter.1 h).2⟩⟩
  refine congrArg₂ (fun x y : ℂ => x + y) ?_ ?_
  · rw [hfil, ← sum_add_distrib]
    refine sum_congr rfl fun Xh hXh => ?_
    obtain ⟨hd, hs⟩ := mem_filter.1 hXh
    have h1 := congrArg (fun r : ℝ => (r : ℂ)) (ℓ.card_mul_inv_add_collectedWeight (j + D) hm (mem_domains.1 hd).nonempty hs)
    push_cast at h1
    have h2 : R.collectedBoundary ℓ D hm Xh (PairOn.ofCurrent a hG _ U) = (ℓ.collectedWeight (j + D) hm Xh : ℂ) * T' Xh := rfl
    rw [h2, hTT Xh hs]
    linear_combination -(T Xh) * h1
  · refine sum_congr rfl fun Xh hXh => ?_
    have h2 : R.collectedBoundary ℓ D hm Xh (PairOn.ofCurrent a hG _ U) = (ℓ.collectedWeight (j + D) hm Xh : ℂ) * T' Xh := rfl
    rw [h2, Label.collectedWeight, ite_eq_right (mem_filter.1 hXh).2, Complex.ofReal_one, one_mul]

/-- The collected boundary term, read at the scale `m = j + D` (`RTermFamily.collectedInto`). -/
def RTermFamily.collectedBoundaryInto (R : RTermFamily N (C.pi j hj)) (ℓ : Label C n) {m D : ℕ} (h : j + D = m) (hm : m ≤ C.k)
    (Xh : Finset (C.pi m hm).Idx) (q : PairOn N ((C.pi m hm).unionSites Xh)) : ℂ :=
  match m, h, hm, Xh, q with
  | _, rfl, hm, Xh, q => R.collectedBoundary ℓ D hm Xh q

end CoreLean.WilsonLoop

end
