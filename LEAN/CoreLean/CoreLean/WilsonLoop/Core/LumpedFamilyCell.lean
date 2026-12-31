module

public import CoreLean.WilsonLoop.Core.LumpedFamilyGeometry
public import CoreLean.WilsonLoop.Core.LumpedOscillationTransport
public import CoreLean.WilsonLoop.Core.CellLayerSum

/-!
# Cells attached to the old region

Core (`BALABAN_CORE.tex`), `def:component-cost` and
`lem:lumped-oscillation`(4), (6). A cell based in a cell of a point
of the old region is contained in that region. Its reading cube lies
inside the comparison region. The weights of one layer are summed
over the finer scales before applying the disc estimate.
-/

@[expose] public section

open Finset
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks Cubes CubeGrid Label Metric

namespace LumpedOscillation

variable {C : CubeSystem} {n j : ℕ} {ℓ : Label C n} {P : OperationParams}
  {X : Finset (C.pi n ℓ.ord_le).Idx} {hj : j ≤ C.k}

/-- The cells of the layer points in `def:component-cost` lie in the
old region, since both sets in its intersection are unions of cells. -/
theorem mem_old_of_attached (hX : ℓ.IsSmallOld P X) {i : ℕ} (hi : i ≤ P.oldOrder n)
    {hi' : i ≤ C.k} {y : (C.cells i hi').Idx}
    (hy : (C.cells i hi').centre y ∈ ℓ.Z (P.oldOrder n) ∩ (C.pi n ℓ.ord_le).unionSites X) :
    (C.cells i hi').sites y ⊆ ℓ.Z (P.oldOrder n) ∩ (C.pi n ℓ.ord_le).unionSites X := by
  have h := hX.oldOrder_lt.le
  have hu := ((ℓ.isUnion_Z h).inter ((isUnion_unionSites X).of_dvd
    (C.pi_side_dvd_pi_of_le h ℓ.ord_le))).of_dvd
    ((C.cells_side_dvd_pi hi').trans (C.pi_side_dvd_pi_of_le hi (h.trans ℓ.ord_le)))
  have he := hu _ hy
  rwa [cubeOf_centre] at he

/-- Every cube of a lower domain meeting the old region, up to width
three, lies in the comparison region if the linear size is below the
far cutoff. This includes the regular and uncollected domains. -/
theorem inside_of_small_attached (hX : ℓ.IsSmallOld P X) (hjh : j ≤ P.oldOrder n)
    (hR : 16 ≤ C.R (P.oldOrder n)) {Y : Finset (C.pi j hj).Idx} (hY : IsConn Y)
    (ha : ¬ Disjoint ((C.pi j hj).unionSites Y)
      (ℓ.Z (P.oldOrder n) ∩ (C.pi n ℓ.ord_le).unionSites X))
    (hd : (C.pi j hj).linSize Y ≤ (C.R (P.oldOrder n) : ℝ) * C.L ^ (P.oldOrder n - j) / 2)
    {w : ℕ} (hw : w ≤ 3) :
    (C.pi j hj).unionSites (enlargeIter w Y) ⊆ ℓ.thirdInsideSites P X 8 := by
  obtain ⟨z,hz,hz'⟩ := not_disjoint_iff.1 ha
  intro x hx
  refine inside_of_old_distance hX hz' ?_
  have h₁ := Label.dist_le_linSize hY hw (z := z) hx hz
  rw [dinf_self,Nat.cast_zero,zero_add] at h₁
  have h₂ : 6 ≤ (C.R (P.oldOrder n) : ℝ) * C.L ^ (P.oldOrder n - j) / 2 := by
    have hL : (1 : ℝ) ≤ C.L := Nat.one_le_cast.2 C.L_pos
    have hr : (12 : ℝ) ≤ C.R (P.oldOrder n) := by exact_mod_cast (show 12 ≤ C.R _ by omega)
    exact (le_div_iff₀ two_pos).2 (by
      norm_num
      exact hr.trans (le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ hL)))
  have h₃ : (dinf x z : ℝ) ≤ (C.R (P.oldOrder n) : ℝ) * C.L ^ (P.oldOrder n - j) *
      (C.M * C.L ^ j : ℕ) := h₁.trans
    (mul_le_mul_of_nonneg_right (by linarith only [hd,h₂]) (Nat.cast_nonneg _))
  have h₄ : dinf x z ≤ C.R (P.oldOrder n) * C.L ^ (P.oldOrder n - j) * (C.M * C.L ^ j) := by
    exact_mod_cast h₃
  rw [mul_mul_mul_comm, ← pow_add, Nat.sub_add_cancel hjh, mul_comm (C.R _)] at h₄
  exact Nat.mul_le_mul (by decide) (h₄.trans (CubeSystem.M_mul_R_mul_pow_le (Nat.le_succ _)
    (hX.oldOrder_lt.trans_le ℓ.ord_le)))

/-- A cell of the old region has layer at most `h` and reads its
whole cube `Q_*` in `Y_h^-`. -/
theorem attached_cell_inside (hX : ℓ.IsSmallOld P X) (hjh : j ≤ P.oldOrder n)
    {b : (C.pi j hj).Idx} (hb : (C.pi j hj).centre b ∈
      ℓ.Z (P.oldOrder n) ∩ (C.pi n ℓ.ord_le).unionSites X) :
    ℓ.cellLayer hj b ≤ P.oldOrder n ∧ ℓ.lowerCellCube hj b ⊆ ℓ.thirdInsideSites P X 8 := by
  have hh := hX.oldOrder_lt
  have h₁ : ℓ.cellLayer hj b ≤ P.oldOrder n := by
    by_contra! hlt
    exact hX.notMem_Ω_of_mem_oldNbhd_three (inter_Z_subset_oldNbhd hh 3 hb)
      (antitone_nat_of_succ_le ℓ.Ω_succ_subset hlt (centre_mem_Ω_cellLayer (hj := hj)))
  refine ⟨h₁,fun x hx ↦ inside_of_old_distance hX hb ?_⟩
  have h₂ : ℓ.cellReach hj b + 2 ≤ 3 * C.L ^ (P.oldOrder n - j) := by
    have hp := Nat.pow_le_pow_right C.L_pos
      (show ℓ.cellLayer hj b - j - 1 ≤ P.oldOrder n - j by omega)
    have hpos : 0 < C.L ^ (P.oldOrder n - j) := pow_pos C.L_pos _
    unfold cellReach
    split_ifs <;> omega
  have h₃ := (mem_siteBox.1 hx).trans (Nat.mul_le_mul_right _ h₂)
  rw [C.pi_side, mul_mul_mul_comm, ← pow_add, Nat.sub_add_cancel hjh] at h₃
  refine (Nat.mul_le_mul_left 8 h₃).trans ?_
  rw [pow_succ', ← mul_assoc, ← mul_assoc, ← mul_assoc, ← mul_assoc]
  apply Nat.mul_le_mul_right
  have hL := C.three_le_L
  have hp : 0 < C.R (P.oldOrder n + 1) := pow_pos C.L_pos _
  calc
    _ = 24 * C.M := by ring
    _ ≤ 23 * C.M * C.R (P.oldOrder n + 1) * C.L := by
      have := Nat.le_mul_of_pos_right (23 * C.M) hp
      have := Nat.mul_le_mul_right (23 * C.M * C.R (P.oldOrder n + 1)) hL
      rw [mul_comm C.L] at this
      omega
    _ = _ := by ring

/-- The weight in the smooth cell estimate at order `j`, for a cell
of layer `l`. -/
def oldCellWeight (C : CubeSystem) (β : ℝ) (l j : ℕ) : ℝ :=
  (C.M : ℝ) ^ 4 * ((C.L : ℝ) ^ (l - j))⁻¹ ^ (4 + β)

/-- The cell count of one layer. The critical four powers of the
scale ratio cancel by volume, leaving a geometric series of ratio
`L^(-β)`. -/
theorem sum_cell_layer (hX : ℓ.IsSmallOld P X) {β : ℝ} (hβ : 0 < β)
    {l : ℕ} (hl : l ≤ P.oldOrder n)
    (S : ∀ i : Fin n, Finset (C.pi (i + 1) (ℓ.succ_le_k i)).Idx)
    (hS : ∀ i, ∀ b ∈ S i, i.val + 1 ≤ l ∧
      (C.pi (i + 1) (ℓ.succ_le_k i)).centre b ∈
        ℓ.Z (P.oldOrder n) ∩ (C.pi n ℓ.ord_le).unionSites X) :
    ∑ i, ∑ _b ∈ S i, oldCellWeight C β l (i + 1) ≤
      (100 * (C.L * C.R (P.oldOrder n + 1)) : ℝ) ^ 4 *
      (C.L : ℝ) ^ (4 * (P.oldOrder n - l)) * C.M ^ 4 * (1 / (1 - (C.L : ℝ) ^ (-β))) := by
  let A := (100 * (C.L * C.R (P.oldOrder n + 1)) : ℝ) ^ 4
  let B := A * (C.L : ℝ) ^ (4 * (P.oldOrder n - l)) * C.M ^ 4
  let r := (C.L : ℝ) ^ (-β)
  have hL : (1 : ℝ) < C.L := by exact_mod_cast (show 1 < C.L by have := C.three_le_L; omega)
  have hL₀ := one_pos.trans hL
  have hr : 0 < r := Real.rpow_pos_of_pos hL₀ _
  have hr₁ : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg hL (neg_lt_zero.2 hβ)
  let J := univ.filter fun i : Fin n ↦ i.val + 1 ≤ l
  have hu : ∑ i ∈ J, r ^ (l - (i.val + 1)) ≤ 1 / (1 - r) := by
    rw [← sum_image (f := fun k ↦ r ^ k) (g := fun i : Fin n ↦ l - (i.val + 1))
      (s := J) (by
        intro i hi j hj he
        have hi' := (mem_filter.1 hi).2
        have hj' := (mem_filter.1 hj).2
        change l - (i.val + 1) = l - (j.val + 1) at he
        exact Fin.ext (by omega))]
    refine (Summable.sum_le_tsum _ (fun _ _ ↦ by positivity)
      (summable_geometric_of_lt_one hr.le hr₁)).trans_eq ?_
    rw [tsum_geometric_of_lt_one hr.le hr₁, one_div]
  have hB : 0 ≤ B := by unfold B A; positivity
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hu hB)
  rw [mul_sum, sum_filter]
  refine sum_le_sum fun i _ ↦ ?_
  by_cases hi : i.val + 1 ≤ l
  swap
  · have he : S i = ∅ := eq_empty_iff_forall_notMem.2 fun b hb ↦ hi (hS i b hb).1
    rw [he,sum_empty,ite_eq_right hi]
  rw [ite_eq_left hi, sum_const, nsmul_eq_mul]
  have hjh := hi.trans hl
  have hc : (#(S i) : ℝ) ≤ A * (C.L : ℝ) ^ (4 * (P.oldOrder n - (i.val + 1))) := by
    have hs : S i ⊆ (C.pi (i + 1) (ℓ.succ_le_k i)).inner (ℓ.oldNbhd X (P.oldOrder n) 3) := by
      intro b hb
      have hm := inter_Z_subset_oldNbhd hX.oldOrder_lt 3 (hS i b hb).2
      have hg : (C.pi (i + 1) (ℓ.succ_le_k i)).IsUnion (ℓ.oldNbhd X (P.oldOrder n) 3) :=
        (isUnion_oldNbhd hX.oldOrder_lt 3).of_dvd
          ((C.pi_side_dvd_pi_of_le (hjh.trans (Nat.le_succ _))
            (hX.oldOrder_lt.trans_le ℓ.ord_le)).trans (C.pi_side_dvd_r _))
      have he := hg _ hm
      rw [cubeOf_centre] at he
      exact mem_inner.2 he
    unfold A
    exact_mod_cast (card_le_card hs).trans (card_old_blocks_le hX hjh)
  refine (mul_le_mul_of_nonneg_right hc (by unfold oldCellWeight; positivity)).trans_eq ?_
  let d := l - (i.val + 1)
  have he : 4 * (P.oldOrder n - (i.val + 1)) = 4 * (P.oldOrder n - l) + d * 4 := by
    unfold d
    omega
  have hp : (((C.L : ℝ) ^ d)⁻¹) ^ β = r ^ d := by
    unfold r
    rw [Real.inv_rpow (by positivity), Real.rpow_neg hL₀.le, inv_pow,
      ← Real.rpow_mul_natCast hL₀.le, mul_comm β, Real.rpow_natCast_mul hL₀.le]
  change _ * _ * ((C.M : ℝ) ^ 4 * ((C.L : ℝ) ^ d)⁻¹ ^ (4 + β)) = B * r ^ d
  rw [he, pow_add, pow_mul (C.L : ℝ) d, Real.rpow_add (by positivity), Real.rpow_ofNat, hp]
  unfold B
  field_simp

/-- The cells in (K1) and (K2) with their centres in the old region and
in the domain of their scale. -/
def bodyCellDomainsAt (ℓ : Label C n) (P : OperationParams) (X : Finset (C.pi n ℓ.ord_le).Idx)
    (i : Fin n) : Finset (C.pi (i + 1) (ℓ.succ_le_k i)).Idx :=
  (ℓ.cellsIn (ℓ.bodyDomain X 0) i).filter fun b ↦
    i.val + 1 ≤ P.oldOrder n ∧
    (C.pi (i + 1) (ℓ.succ_le_k i)).centre b ∈ ℓ.Ω (i + 1) ∧
    (C.pi (i + 1) (ℓ.succ_le_k i)).centre b ∈
      ℓ.Z (P.oldOrder n) ∩ (C.pi n ℓ.ord_le).unionSites X

/-- The same cells with their scale, for the sum over all orders. -/
def bodyCellDomains (ℓ : Label C n) (P : OperationParams) (X : Finset (C.pi n ℓ.ord_le).Idx) :
    Finset (Σ i : Fin n, (C.pi (i + 1) (ℓ.succ_le_k i)).Idx) :=
  univ.sigma (bodyCellDomainsAt ℓ P X)

/-- The sum of the individual cell changes of `exists_body_cell_disc`.
Here `B` bounds twice the constant there. Once the estimate on each
disc is available, the linear functions `z ↦ z ΔT` have the same
endpoint changes and satisfy the hypotheses of `forSmall_old_layers`. -/
theorem forSmall_body_cells (D : ThresholdData) {L : ℕ} (hL : 1 < L)
    (M : ℕ) {β B ε : ℝ} (hβ : 0 < β) (hB : 0 ≤ B) (hε : 0 < ε) :
    ForSmall D fun s C => C.L = L → C.M = M → ∀ {n : ℕ} {ℓ : Label C n} {P : OperationParams}
      {X : Finset (C.pi n ℓ.ord_le).Idx}, ℓ.IsSmallOld P X →
      ∀ N₀, s.IsDepth D C n N₀ P.depth →
      let S := bodyCellDomains ℓ P X
      let l := fun i : Σ j : Fin n, (C.pi (j + 1) (ℓ.succ_le_k j)).Idx ↦
        ℓ.cellLayer (ℓ.succ_le_k i.1) i.2
      let Z := fun i ↦ logInv (s.ĝ n) ^ (7 * D.r) * (C.L : ℝ) ^ (8 * (P.oldOrder n - l i))
      ∀ v : (Σ i : Fin n, (C.pi (i + 1) (ℓ.succ_le_k i)).Idx) → ℂ,
        (∀ i ∈ S, ‖v i‖ ≤ B * oldCellWeight C β (l i) (i.1 + 1) / Z i) →
        ‖∑ i ∈ S, v i‖ ≤ ε := by
  let A := B * 100 ^ 4 * (M : ℝ) ^ 4 * (1 / (1 - (L : ℝ) ^ (-β)))
  have hL' : (1 : ℝ) < L := by exact_mod_cast hL
  have hp := sub_pos.2 (Real.rpow_lt_one_of_one_lt_of_neg hL' (neg_lt_zero.2 hβ))
  have hA : 0 ≤ A := by unfold A; positivity
  refine (forSmall_old_layers D hL hA hε).mono ?_
  intro s C H hCL hM n ℓ P X hX N₀ hd S l Z v hv
  let T := fun i ↦ B * oldCellWeight C β (l i) (i.1 + 1)
  have H' := H hCL n ℓ.ord_le N₀ P.depth hd S l (fun i z ↦ z * v i) T
  rw [← hCL] at H'
  have hl : ∀ i ∈ S, l i ≤ P.oldOrder n := by
    intro i hi
    obtain ⟨_,hj,_,hc⟩ := mem_filter.1 (mem_sigma.1 hi).2
    exact (attached_cell_inside hX hj hc).1
  suffices ‖(∑ i ∈ S, (1 : ℂ) * v i) - ∑ i ∈ S, (0 : ℂ) * v i‖ ≤ ε by simpa using this
  refine H' hl ?_ (fun _ _ ↦ analyticOnNhd_id.mul analyticOnNhd_const) ?_
  · intro k hk
    have hJ : ∀ i ∈ S, i.1.val + 1 ≤ l i := fun i hi ↦
      ℓ.le_topLayer i.1.2 (not_disjoint_iff.2 ⟨_,mem_singleton_self _,
        (mem_filter.1 (mem_sigma.1 hi).2).2.2.1⟩)
    have hc := sum_cell_layer hX hβ hk
      (fun i ↦ (bodyCellDomainsAt ℓ P X i).filter fun b ↦ l ⟨i,b⟩ = k)
      (fun i b hb ↦ by
        obtain ⟨hm,he⟩ := mem_filter.1 hb
        exact ⟨(hJ ⟨i,b⟩ (mem_sigma.2 ⟨mem_univ _,hm⟩)).trans_eq he,(mem_filter.1 hm).2.2.2⟩)
    have h₁ : (1 : ℝ) ≤ C.L := hCL.symm ▸ hL'.le
    have h₂ : (1 : ℝ) ≤ C.L * (C.R (P.oldOrder n + 1) : ℝ) :=
      one_le_mul_of_one_le_of_one_le h₁ (Nat.one_le_cast.2 (pow_pos C.L_pos _))
    calc
      _ = B * ∑ i ∈ S with l i = k, oldCellWeight C β k (i.1 + 1) := by
            rw [mul_sum]
            exact sum_congr rfl fun i hi ↦ by unfold T; rw [(mem_filter.1 hi).2]
      _ ≤ B * ((100 * (C.L * C.R (P.oldOrder n + 1)) : ℝ) ^ 4 *
            (C.L : ℝ) ^ (4 * (P.oldOrder n - k)) * C.M ^ 4 * (1 / (1 - (C.L : ℝ) ^ (-β)))) := by
            unfold S
            rw [bodyCellDomains,filter_sigma,sum_sigma]
            exact mul_le_mul_of_nonneg_left hc hB
      _ = A * (C.L * C.R (P.oldOrder n + 1) : ℝ) ^ 4 *
            (C.L : ℝ) ^ (4 * (P.oldOrder n - k)) := by unfold A; rw [hM,hCL]; ring
      _ ≤ _ := by
        unfold OperationParams.oldOrder
        gcongr <;> omega
  · intro i hi z hz
    rw [zero_mul,sub_zero,norm_mul]
    have hz' : ‖z‖ < Z i := mem_ball_zero_iff.1 hz
    have hZ := (norm_nonneg z).trans_lt hz'
    refine (mul_le_mul_of_nonneg_left (hv i hi) (norm_nonneg _)).trans ?_
    change ‖z‖ * (T i / Z i) ≤ T i
    rw [← mul_div_assoc, div_le_iff₀ hZ, mul_comm]
    exact mul_le_mul_of_nonneg_left hz'.le (by unfold T oldCellWeight; positivity)

end LumpedOscillation

end CoreLean.WilsonLoop

end
