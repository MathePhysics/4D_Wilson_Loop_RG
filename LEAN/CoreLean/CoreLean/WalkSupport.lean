module

public import CoreLean.WalkSupportSet
public import CoreLean.SA1a
public import CoreLean.AA2d

@[expose] public section

/-! # The support of a step contains the neighbourhoods of the walk cubes

The paragraph "The support of the step" after `def:step-setting`: the points within `2(R_W + 12)M_wa_j` of the
Dirichlet domain `D` of the old sequence, for `j = 0`, and of `Ω_j`, for `1 ≤ j ≤ n`, lie in the support `W`
(`IsWalkSupport`, in `WalkSupportSet`). So `W` contains the points within `(R_W + 13)M_wa_j` of the centre of a walk cube of the scale `j`
(`IsWalkSupport.mem_of_near_cube`), and the neighbourhood of `lem:base-setting`
(`IsWalkSupport.neighbourhood`).
A Dirichlet domain of the walks is a union of cells of side `L^ma₀`, `m ≤ m_w` (`gridDirichlet_cells`). -/

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkLocal SFBounds BlockFormDirichlet WalkBridge PartitionUnity
  RetainedUnit RetainedGauge

/-- **The points within `(R_W + 13)M_wa_j` of the centre of a walk cube of the scale `j` lie in the support.** -/
theorem IsWalkSupport.mem_of_near_cube {S : SeqDom} {n mw RW : ℕ} {hmw : mw ≤ (oldSeq S n).mM}
    {hC : RetainedBaseCells (oldSeq S n) mw}
    {hM : 12 ≤ (walkSeq S n mw hmw hC).L ^ (walkSeq S n mw hmw hC).mM}
    {hR : 12 * (walkSeq S n mw hmw hC).L ≤ (walkSeq S n mw hmw hC).R}
    {ΩD : Set (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT))}
    {hD : GridDirichlet (walkSeq S n mw hmw hC) hM hR ΩD} {W : Set (Site (SequenceAverages.N0 S))}
    (h : IsWalkSupport S n mw RW ΩD W) {q : Cube (walkSeq S n mw hmw hC) hM hR}
    (hq : (toDomainsDirichlet _ hM hR hD).InD q) {x : Site (SequenceAverages.N0 S)}
    (hx : dist (S.ef x) (cubeC (S := walkSeq S n mw hmw hC) hM hR (q := q)) ≤ ((RW : ℝ) + 13) * sM (walkSeq S n mw hmw hC) q.1) : x ∈ W := by
  have hjn : (q.1 : ℕ) ≤ n := scale_le_of_InD hD hq
  obtain ⟨ε, h1, -, h0⟩ := hq
  obtain ⟨-, hball, hmem⟩ := walk_gridCell hM hR q ε
  set v := qT (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT)
    (gc (WalkBridge.toScales (walkSeq S n mw hmw hC) hM hR) q.1 q.2 ε) with hv
  have hself := mem_gcube_self (WalkBridge.toScales (walkSeq S n mw hmw hC) hM hR) q.1
    (gc (WalkBridge.toScales (walkSeq S n mw hmw hC) hM hR) q.1 q.2 ε)
  have hvc : dist v (cubeC (S := walkSeq S n mw hmw hC) hM hR (q := q)) ≤ sM (walkSeq S n mw hmw hC) q.1 := hball ((hmem _).2 hself)
  have hs := sM_pos (S := walkSeq S n mw hmw hC) q.1
  have hRW : (0 : ℝ) ≤ RW := Nat.cast_nonneg _
  have hd : dist (S.ef x) v ≤ 2 * ((RW : ℝ) + 12) * sM (walkSeq S n mw hmw hC) q.1 := by
    have h2 : dist (S.ef x) v ≤ dist (S.ef x) (cubeC (S := walkSeq S n mw hmw hC) hM hR (q := q)) + dist v (cubeC (S := walkSeq S n mw hmw hC) hM hR (q := q)) :=
      dist_triangle_right _ _ _
    have h3 : ((RW : ℝ) + 13) * sM (walkSeq S n mw hmw hC) q.1 + sM (walkSeq S n mw hmw hC) q.1 ≤
        2 * ((RW : ℝ) + 12) * sM (walkSeq S n mw hmw hC) q.1 := by
      rw [← add_one_mul]
      exact mul_le_mul_of_nonneg_right (by linarith only [hRW]) hs.le
    linarith only [h2, h3, hx, hvc]
  rcases Nat.eq_zero_or_pos (q.1 : ℕ) with hz | hpos
  · refine h.near_domain x v (h0 hz hself) ?_
    have e : sM (walkSeq S n mw hmw hC) q.1 = ((S.L ^ mw : ℕ) : ℝ) * sp S.L S.k 0 := by rw [hz]; rfl
    rwa [e] at hd
  · have hvΩ : v ∈ (walkSeq S n mw hmw hC).Ω (q.1 : ℕ) := h1 hself
    rw [walkSeq_Ω, oldSeq_Ω_le S hjn] at hvΩ
    exact h.near_layer q.1 hpos hjn x v hvΩ hd

/-- **The enlargements of the walk cubes lie in the support.** -/
theorem IsWalkSupport.enl_subset {S : SeqDom} {n mw RW : ℕ} {hmw : mw ≤ (oldSeq S n).mM}
    {hC : RetainedBaseCells (oldSeq S n) mw}
    {hM : 12 ≤ (walkSeq S n mw hmw hC).L ^ (walkSeq S n mw hmw hC).mM}
    {hR : 12 * (walkSeq S n mw hmw hC).L ≤ (walkSeq S n mw hmw hC).R}
    {ΩD : Set (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT))}
    {hD : GridDirichlet (walkSeq S n mw hmw hC) hM hR ΩD} {W : Set (Site (SequenceAverages.N0 S))}
    (h : IsWalkSupport S n mw RW ΩD W) {q : Cube (walkSeq S n mw hmw hC) hM hR}
    (hq : (toDomainsDirichlet _ hM hR hD).InD q) {r : ℕ} (hr : r ≤ RW) : enl q (r + 9) ⊆ W := fun x hx => by
  refine h.mem_of_near_cube hq ((show dist (S.ef x) (cubeC (S := walkSeq S n mw hmw hC) hM hR (q := q)) ≤
    (((r + 9 : ℕ) : ℝ) + 1) * sM (walkSeq S n mw hmw hC) q.1 from hx).trans
      (mul_le_mul_of_nonneg_right ?_ (sM_pos _).le))
  have : (r : ℝ) ≤ RW := by exact_mod_cast hr
  push_cast; linarith only [this]

/-- **An interior bond of `Y` is an interior bond of `Y ∩ W`**, if `W` contains the points within `a₀` of its ends. -/
theorem interior_inter_latSupport {S : SeqDom} {Y : Set (Tor (ellT S.L S.mT))} {W : Set (Site (SequenceAverages.N0 S))}
    {μ : Fin 4} {x : Site (SequenceAverages.N0 S)}
    (hI : RetainedSmallField.IsInteriorBond S (RetainedSmallField.fineSet S Y) μ x)
    (h : ∀ z, dist (S.ef z) (S.ef x) ≤ a0 S → z ∈ W) (h' : ∀ z, dist (S.ef z) (S.ef (x + unit _ μ)) ≤ a0 S → z ∈ W) :
    RetainedSmallField.IsInteriorBond S (RetainedSmallField.fineSet S (Y ∩ latSupport S W)) μ x := by
  have hself (y : Site (SequenceAverages.N0 S)) : dist (S.ef y) (S.ef y) ≤ a0 S := by
    rw [dist_self]; exact (a0_pos S).le
  have hnb (y : Site (SequenceAverages.N0 S)) (ν : Fin 4) : dist (S.ef (y + unit _ ν)) (S.ef y) ≤ a0 S :=
    RetainedVariational.support_neighbor_dist S y ν
  have hnb' (y : Site (SequenceAverages.N0 S)) (ν : Fin 4) : dist (S.ef (y - unit _ ν)) (S.ef y) ≤ a0 S := by
    have h := RetainedVariational.support_neighbor_dist S (y - unit _ ν) ν
    rw [sub_add_cancel, dist_comm] at h
    exact h
  have hx := h x (hself x)
  have hx' := h' _ (hself _)
  obtain ⟨⟨i1, i2⟩, i3⟩ := hI
  refine ⟨⟨⟨i1, ef_mem_latSupport.2 hx⟩, ⟨i2, ef_mem_latSupport.2 hx'⟩⟩, fun ν hν => ?_⟩
  obtain ⟨⟨p1, p2, p3, p4⟩, q1, q2, q3, q4⟩ := i3 ν hν
  have e : x - unit _ ν + unit _ μ = x + unit _ μ - unit _ ν := by abel
  refine ⟨⟨⟨p1, ef_mem_latSupport.2 hx⟩, ⟨p2, ef_mem_latSupport.2 hx'⟩, ⟨p3, ef_mem_latSupport.2 (h _ (hnb x ν))⟩,
    ⟨p4, ef_mem_latSupport.2 (h' _ (hnb _ ν))⟩⟩, ⟨q1, ef_mem_latSupport.2 (h _ (hnb' x ν))⟩,
    ⟨q2, ef_mem_latSupport.2 (by rw [e]; exact h' _ (hnb' _ ν))⟩,
    ⟨q3, ef_mem_latSupport.2 (by rw [sub_add_cancel]; exact hx)⟩,
    ⟨q4, ef_mem_latSupport.2 (by rw [e, sub_add_cancel]; exact hx')⟩⟩

/-- **The points within `a₀` of the enlargements of the walk cubes lie in the support.** -/
theorem IsWalkSupport.near_enl {S : SeqDom} {n mw RW : ℕ} {hmw : mw ≤ (oldSeq S n).mM}
    {hC : RetainedBaseCells (oldSeq S n) mw}
    {hM : 12 ≤ (walkSeq S n mw hmw hC).L ^ (walkSeq S n mw hmw hC).mM}
    {hR : 12 * (walkSeq S n mw hmw hC).L ≤ (walkSeq S n mw hmw hC).R}
    {ΩD : Set (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT))}
    {hD : GridDirichlet (walkSeq S n mw hmw hC) hM hR ΩD} {W : Set (Site (SequenceAverages.N0 S))}
    (h : IsWalkSupport S n mw RW ΩD W) {q : Cube (walkSeq S n mw hmw hC) hM hR}
    (hq : (toDomainsDirichlet _ hM hR hD).InD q) {r : ℕ} (hr : r ≤ RW) {y : Site (SequenceAverages.N0 S)}
    (hy : y ∈ enl q (r + 9)) (z : Site (SequenceAverages.N0 S)) (hz : dist (S.ef z) (S.ef y) ≤ a0 S) : z ∈ W := by
  refine h.mem_of_near_cube hq ?_
  have e1 : dist (S.ef y) (cubeC (S := walkSeq S n mw hmw hC) hM hR (q := q)) ≤ (((r + 9 : ℕ) : ℝ) + 1) * sM (walkSeq S n mw hmw hC) q.1 := hy
  have e2 : 12 * a0 S ≤ sM (walkSeq S n mw hmw hC) q.1 := a0_le_sM (S := walkSeq S n mw hmw hC) q.1 hM
  have e3 : dist (S.ef z) (cubeC (S := walkSeq S n mw hmw hC) hM hR (q := q)) ≤ dist (S.ef z) (S.ef y) + dist (S.ef y) (cubeC (S := walkSeq S n mw hmw hC) hM hR (q := q)) :=
    dist_triangle _ _ _
  have e4 : (((r + 9 : ℕ) : ℝ) + 1 + 1) * sM (walkSeq S n mw hmw hC) q.1 ≤
      ((RW : ℝ) + 13) * sM (walkSeq S n mw hmw hC) q.1 := by
    refine mul_le_mul_of_nonneg_right ?_ (sM_pos (S := walkSeq S n mw hmw hC) q.1).le
    have : (r : ℝ) ≤ RW := by exact_mod_cast hr
    push_cast; linarith only [this]
  have ha0 := a0_pos S
  linarith only [e1, e2, e3, e4, hz, ha0]

/-- The bounds of a regular field for the new sequence are bounds for the walk sequence. -/
theorem baseFieldBounds_walkSeq {N : ℕ} {G : GaugeGroup N} (hG : G.LieInput) (S : SeqDom) (n mw : ℕ)
    (hmw : mw ≤ (oldSeq S n).mM) (hC : RetainedBaseCells (oldSeq S n) mw) {W : Set (Site (SequenceAverages.N0 S))}
    {U : Config N (SequenceAverages.N0 S)} {α : ℝ} (hreg : RetainedBaseFieldBounds (S := S) hG W U α) :
    RetainedBaseFieldBounds (S := walkSeq S n mw hmw hC) hG W U α :=
  baseFieldBounds_oldSeq hG S n hreg

/-- **The support contains the neighbourhood of `lem:base-setting`** for the old sequence at a block size `L^{m₁}` with
`(24 + 5R₁)L^{m₁} ≤ M_w`. -/
theorem IsWalkSupport.neighbourhood {S : SeqDom} {n mw RW m₁ R₁ : ℕ} {ΩD : Set (Tor (ellT S.L S.mT))}
    {W : Set (Site (SequenceAverages.N0 S))} (h : IsWalkSupport S n mw RW ΩD W)
    (hm : (24 + 5 * R₁) * S.L ^ m₁ ≤ S.L ^ mw) : RetainedBaseNeighbourhood (oldSeq S n) m₁ R₁ ΩD W := by
  intro j _ y hy _ ⟨v, hv, hyv⟩ x hx
  have hm' : (24 + 5 * (R₁ : ℝ)) * (S.L : ℝ) ^ m₁ ≤ ((S.L ^ mw : ℕ) : ℝ) := by exact_mod_cast hm
  have h1 : (1 : ℝ) ≤ (S.L : ℝ) ^ m₁ := one_le_pow₀ (by exact_mod_cast S.Lpos)
  have hRW : (0 : ℝ) ≤ RW := Nat.cast_nonneg _
  have hs : ∀ i, 0 < sp S.L S.k i := Lattices.sp_pos S.Lpos
  have hx' : dist (S.ef x) y ≤ (20 + 5 * (R₁ : ℝ)) * (S.L : ℝ) ^ m₁ * sp S.L S.k j := hx
  have h2 : (20 + 5 * (R₁ : ℝ)) * (S.L : ℝ) ^ m₁ + 4 ≤ ((S.L ^ mw : ℕ) : ℝ) := by linarith only [hm', h1]
  have h3 : ((S.L ^ mw : ℕ) : ℝ) * sp S.L S.k j ≤ 2 * ((RW : ℝ) + 12) * (((S.L ^ mw : ℕ) : ℝ) * sp S.L S.k j) :=
    le_mul_of_one_le_left (mul_nonneg (Nat.cast_nonneg _) (hs j).le) (by linarith only [hRW])
  have h4 := mul_le_mul_of_nonneg_right h2 (hs j).le
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · have hyv' : @dist (Tor (ellT S.L S.mT)) _ y v ≤ 4 * sp S.L S.k 0 := hyv
    exact h.near_domain x v hv (by linarith only [h3, h4, hx', hyv', dist_triangle (α := Tor (ellT S.L S.mT)) (S.ef x) y v])
  · have hjn : j ≤ n := by
      by_contra hlt
      rw [oldSeq_Ω_gt S (by omega)] at hy
      exact hy
    rw [oldSeq_Ω_le S hjn] at hy
    exact h.near_layer j hj hjn x y hy (by linarith only [h3, h4, hx', hs j])

/-- **A Dirichlet domain of the walks is a union of cells of side `L^ma₀`**, `m ≤ m_M`: since `L` is odd, a cell of the
grid of scale zero is a union of cells of side `L^ma₀`. -/
theorem gridDirichlet_cells (T : SeqDom) {m : ℕ} (hm : m ≤ T.mM) {hM : 12 ≤ T.L ^ T.mM} {hR : 12 * T.L ≤ T.R}
    {ΩD : Set (Tor (ellT T.L T.mT))} (hD : GridDirichlet T hM hR ΩD) :
    ∃ C : Set (Tor (ellT T.L T.mT)), C ⊆ Lat (ellT T.L T.mT) (((T.L ^ m : ℕ) : ℝ) * sp T.L T.k 0) ∧
      ΩD = ⋃ x ∈ C, cell (((T.L ^ m : ℕ) : ℝ) * sp T.L T.k 0) x := by
  have hL : 0 < (T.L : ℝ) := by exact_mod_cast T.Lpos
  have ha : 0 < ((T.L ^ m : ℕ) : ℝ) * sp T.L T.k 0 := by
    push_cast; exact mul_pos (pow_pos hL _) (Lattices.sp_pos T.Lpos _)
  have hmT : m ≤ T.mT + (T.k - 0) := by have := T.mM_le; omega
  refine ⟨{x | x ∈ Lat (ellT T.L T.mT) (((T.L ^ m : ℕ) : ℝ) * sp T.L T.k 0) ∧
    cell (((T.L ^ m : ℕ) : ℝ) * sp T.L T.k 0) x ⊆ ΩD}, fun x hx => hx.1, Set.Subset.antisymm (fun y hy => ?_)
      (Set.iUnion₂_subset fun x hx => hx.2)⟩
  rcases hD with hD | hD
  · obtain ⟨x, hx, hyx⟩ := cells_cover ha y
    exact Set.mem_iUnion₂.2 ⟨x, ⟨hx, by rw [hD]; exact Set.subset_univ _⟩, hyx⟩
  · obtain ⟨g, hyc, hsub⟩ := hD y hy
    have hc : qT (ellT T.L T.mT) (fun i => (g i : ℝ) * (((T.L ^ T.mM : ℕ) : ℝ) * sp T.L T.k 0)) ∈
        Lat (ellT T.L T.mT) (((T.L ^ T.mM : ℕ) : ℝ) * sp T.L T.k 0) := fun ν => ⟨g ν, rfl⟩
    have hcell := Lattices.cell_eq_biUnion (M := 2 * T.L ^ (T.mT + (T.k - 0) - m))
      (H := Blocks.half T.L (T.mM - m)) (a := ((T.L ^ T.mM : ℕ) : ℝ) * sp T.L T.k 0)
      (a' := ((T.L ^ m : ℕ) : ℝ) * sp T.L T.k 0) ha
      (Nat.mul_pos (by decide) (pow_pos T.Lpos _)) (by
        rw [Lattices.ellT_eq (k := T.k) T.Lpos (Nat.zero_le _)]
        push_cast
        have hpow : (T.L : ℝ) ^ (T.mT + (T.k - 0) - m) * (T.L : ℝ) ^ m = (T.L : ℝ) ^ (T.mT + (T.k - 0)) := by
          rw [← pow_add, Nat.sub_add_cancel hmT]
        rw [← hpow]
        ring) (by
        rw [Blocks.two_half_add_one T.L_odd]
        push_cast
        have hpow : (T.L : ℝ) ^ (T.mM - m) * (T.L : ℝ) ^ m = (T.L : ℝ) ^ T.mM := by
          rw [← pow_add, Nat.sub_add_cancel hm]
        rw [← hpow]
        ring) hc
    have hyc' : y ∈ cell (((T.L ^ T.mM : ℕ) : ℝ) * sp T.L T.k 0)
        (qT (ellT T.L T.mT) (fun i => (g i : ℝ) * (((T.L ^ T.mM : ℕ) : ℝ) * sp T.L T.k 0))) := hyc
    rw [hcell] at hyc'
    obtain ⟨x, hx, hyx⟩ := Set.mem_iUnion₂.1 hyc'
    refine Set.mem_iUnion₂.2 ⟨x, ⟨hx.1, fun z hz => ?_⟩, hyx⟩
    exact hsub z (show z ∈ cell (((T.L ^ T.mM : ℕ) : ℝ) * sp T.L T.k 0)
      (qT (ellT T.L T.mT) (fun i => (g i : ℝ) * (((T.L ^ T.mM : ℕ) : ℝ) * sp T.L T.k 0))) by
        rw [hcell]; exact Set.mem_iUnion₂.2 ⟨x, hx, hz⟩)

end WalkFamilies
end CoreLean
