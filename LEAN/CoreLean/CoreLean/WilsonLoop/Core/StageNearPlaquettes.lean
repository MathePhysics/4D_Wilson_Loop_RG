module

public import CoreLean.WilsonLoop.Core.FarPlaquetteDistance
public import CoreLean.WilsonLoop.Core.OldRegionStageLayers
public import CoreLean.WilsonLoop.Core.OldRegionStages
public import CoreLean.WilsonLoop.Core.OldRegionWeight
public import CoreLean.WilsonLoop.Core.PlaquetteSummation
public import CoreLean.WilsonLoop.Core.StageCoercive
public import CoreLean.WilsonLoop.Core.WilsonTailAtData

/-!
# The plaquettes of a component near the old region and near its boundary

Core (`BALABAN_CORE.tex`), `lem:stage-test-action`, steps (2) and (3) of the proof: the configurations of two successive stages differ by an exponentially small amount on the plaquettes based in the old region `W_h` or within half a cube of `𝗋_n` of the complement of `X`, since the bonds of `𝖻(D_j)`, on which their data differ, are far from these plaquettes.  The layers of small indices, which have many sites in the unit of the layer, are at a larger distance.

* `Label.IsSmallOld.nearSites`: the sites of `X` in `W_h` and those which are not inner sites.
* `Label.IsSmallOld.nearDist`: a lower bound of the weighted distance of a plaquette based at `x ∈ nearSites` from `𝖻(D_j)` (`nearDist_le_siteDist`).
* `Label.IsSmallOld.sum_spacing_pow_mul_exp_nearDist_le`: the count of the near sites in the units of the layers, with the exponential of this distance.
* `Label.IsSmallOld.sum_near_plaquettes_le`: the same for the plaquettes, in the unit of the least layer of the corners.
-/

@[expose] public section

open Finset

noncomputable section

namespace CoreLean.WilsonLoop.Label.IsSmallOld

open Blocks Cubes CubeGrid Lattices SequenceIndex

variable {N : ℕ} {G : GaugeGroup N} {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : ROperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : ℓ.IsSmallOld P.toOperationParams X) (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G)

/-- **The layers of every stage in `W_h` are those of the label.** -/
theorem sc_stageLocalSeq_of_mem_oldLayer {j : ℕ} (hj : j ≤ P.oldOrder n) {x : Site C.size} (hx : x ∈ ℓ.oldLayer P.toOperationParams X j) (m : ℕ) : (hX.stageLocalSeq hL 𝔫 m).toDomSeq.sc x = j := by
  have hx₃ : x ∈ ℓ.oldNbhd X (P.oldOrder n) 3 := oldNbhd_mono (Nat.zero_le _) (mem_oldLayer.1 hx).1
  have h₀ := hX.sc_stageLocalSeq_zero_of_mem_oldLayer hL 𝔫 hj hx
  have hiff : ∀ i, x ∈ (hX.stageLocalSeq hL 𝔫 m).Ω i ↔ x ∈ (hX.stageLocalSeq hL 𝔫 0).Ω i := fun i ↦ by
    have h₁ := Finset.ext_iff.1 (hX.stageLocalSeq_agreeIn_depth hL 𝔫 m i) x
    have h₂ := Finset.ext_iff.1 (hX.stageLocalSeq_agreeIn_depth hL 𝔫 0 i) x
    simp only [mem_inter, hx₃, and_true] at h₁ h₂
    exact h₁.trans h₂.symm
  refine le_antisymm ((hX.stageLocalSeq hL 𝔫 m).sc_le_of_notMem fun h ↦ ?_) (((hX.stageLocalSeq hL 𝔫 m).toDomSeq.mem_iff x _).1 ((hiff j).2 (((hX.stageLocalSeq hL 𝔫 0).toDomSeq.mem_iff x _).2 h₀.ge)))
  have := ((hX.stageLocalSeq hL 𝔫 0).toDomSeq.mem_iff x _).1 ((hiff _).1 h)
  omega

variable (ℓ X) in
/-- **The near sites of a component**: the sites of `X` in the old region `W_h`, and those at a distance of less than half the side of the cubes of `𝗋_n` from the complement of `X`. -/
def _root_.CoreLean.WilsonLoop.Label.nearSites (P : OperationParams) : Finset (Site C.size) :=
  ((C.pi n ℓ.ord_le).unionSites X).filter fun x ↦ x ∈ ℓ.oldNbhd X (P.oldOrder n) 0 ∨ x ∉ ℓ.wilsonInnerSites X

open Classical in
/-- **The distance of a plaquette based at a near site from the sets `D_j`**, a lower bound: `L M R_{h+1} − 2` and `RM (h − i − 2)` for a site of the layer `i` of `W_h`, and `¼ M R_n + (1 − L⁻¹) RM (n − i − 2)` for one of the layer `i` near the complement of `X`. -/
def nearDist (m : ℕ) (x : Site C.size) : ℝ :=
  if x ∈ ℓ.oldNbhd X (P.oldOrder n) 0 then max (C.L * C.M * C.R (P.oldOrder n + 1) - 2 : ℝ) (((27 * C.L ^ 𝔫.cubeTest.eMc : ℕ) : ℝ) * ((P.oldOrder n - (hX.stageLocalSeq hL 𝔫 m).toDomSeq.sc x - 2 : ℕ) : ℝ))
  else (C.M * C.R n : ℝ) / 4 + (1 - (C.L : ℝ)⁻¹) * (((27 * C.L ^ 𝔫.cubeTest.eMc : ℕ) : ℝ) * ((n - (hX.stageLocalSeq hL 𝔫 m).toDomSeq.sc x - 2 : ℕ) : ℝ))

include hX hL 𝔫 in
/-- **The ends of the bonds of `𝖻(D_j)` lie outside `W_h^{∼2}`.** -/
theorem notMem_oldNbhd_two_of_mem_stageFineBonds {m : ℕ} (hm : P.oldOrder n + m < n) {b : Fin 4 × Site (C.cellNum (P.oldOrder n + m))} (hb : b ∈ ℓ.stageFineBonds P.toOperationParams X (P.oldOrder n + m) hm) {y : Site (C.cellNum (P.oldOrder n + m))} (hy : y ∈ bondEnds b) :
    (C.cells _ (hm.trans_le ℓ.ord_le).le).centre y ∉ ℓ.oldNbhd X (P.oldOrder n) 2 := by
  have hm' : m ≤ P.depth := by have := hm; unfold OperationParams.oldOrder at this; omega
  intro hyW
  rcases Nat.lt_or_ge 1 m with h1 | h1
  · -- the cells of the bond lie in `Ω_{j-1} ⊂ Ω_{h+1}`
    have hcell := (hX.stageLocalSeq hL 𝔫 m).bondCells_subset_Ω_pred 𝔫.two_mul_L_le_mul_pow_eMc (hm.trans_le ℓ.ord_le).le (hX.mem_layerBonds_of_mem_stageFineBonds hL 𝔫 hm hb).1
    have hyc : (C.cells _ (hm.trans_le ℓ.ord_le).le).centre y ∈ C.bondCells (hm.trans_le ℓ.ord_le).le b := by
      rcases mem_bondEnds.1 hy with rfl | rfl
      · exact C.centre_mem_bondCells_left _ b
      · exact C.centre_mem_bondCells_right _ b
    exact hX.notMem_stageLocalSeq_Ω_of_mem_oldNbhd hL 𝔫 hm' (oldNbhd_mono (by norm_num) hyW) (DomainSeq.Ω_anti _ (by omega) (hcell hyc))
  · -- one end lies in `D_j`, and the other within `a_j ≤ a_{h+1}` of it
    have hside : (C.cells _ (hm.trans_le ℓ.ord_le).le).side ≤ 2 * C.L ^ (P.oldOrder n + 1) :=
      (Nat.pow_le_pow_right C.L_pos (by omega)).trans (Nat.le_mul_of_pos_left _ two_pos)
    have hadj := (C.cells _ (hm.trans_le ℓ.ord_le).le).dinf_centre_add_unit_le b.2 b.1
    have hdisj := disjoint_left.1 (hX.disjoint_oldNbhd_stageDomain hL (Nat.le_add_right _ m))
    have hnear : ∀ {v w : Site C.size}, v ∈ ℓ.oldNbhd X (P.oldOrder n) 2 → dinf v w ≤ (C.cells _ (hm.trans_le ℓ.ord_le).le).side → w ∉ ℓ.stageDomain P.toOperationParams X (P.oldOrder n + m) := fun hv hvw ↦
      hdisj (mem_oldNbhd_succ_of_dinf_le_two_mul hX.oldOrder_lt hv (hvw.trans hside))
    have hself : ∀ v : Site C.size, dinf v v ≤ (C.cells _ (hm.trans_le ℓ.ord_le).le).side := fun v ↦ by rw [dinf_self]; exact Nat.zero_le _
    rcases Scales.mem_bondsMeeting.1 (mem_stageFineBonds.1 hb).1 with h | h <;> rcases mem_bondEnds.1 hy with rfl | rfl
    · exact hnear hyW (hself _) h
    · exact hnear hyW (by rwa [dinf_comm]) h
    · exact hnear hyW hadj h
    · exact hnear hyW (hself _) h

/-- **The distance of the near plaquettes from the sets `D_j`** (Core, `lem:stage-test-action`, step (2) of the proof). -/
theorem nearDist_le_siteDist {m m' : ℕ} (hmm : m' ≤ P.depth) (hm : P.oldOrder n + m < n) {p : Site C.size × Fin 4 × Fin 4} (hp : p ∈ plaquettesIn ((C.pi n ℓ.ord_le).unionSites X)) (hx : p.1 ∈ ℓ.nearSites X P.toOperationParams)
    {z : Site C.size} (hz : z ∈ plaqCorners p.1 p.2.1 p.2.2) {b : Fin 4 × Site (C.cellNum (P.oldOrder n + m))} (hb : b ∈ ℓ.stageFineBonds P.toOperationParams X (P.oldOrder n + m) hm) {y : Site (C.cellNum (P.oldOrder n + m))} (hy : y ∈ bondEnds b) :
    hX.nearDist hL 𝔫 m' p.1 ≤ (hX.stageLocalSeq hL 𝔫 m').siteDist (SmallFieldBlocks.bc (hX.stageLocalSeq hL 𝔫 m').toDomSeq z) ((C.cells _ (hm.trans_le ℓ.ord_le).le).centre y) := by
  have hpX := mem_plaquettesIn.1 hp
  have hpz : dinf p.1 z ≤ 1 := dinf_le_one_of_mem_plaqCorners hpX.1.ne (mem_plaqCorners_self _ _ _) hz
  have hsc := (hX.stageLocalSeq hL 𝔫 m').sc_le_succ_of_mem_plaqCorners hpX.1.ne (mem_plaqCorners_self _ _ _) hz
  have hRM : (0 : ℝ) ≤ ((27 * C.L ^ 𝔫.cubeTest.eMc : ℕ) : ℝ) := Nat.cast_nonneg _
  have hh := hX.oldOrder_lt
  have hy₂ := hX.notMem_oldNbhd_two_of_mem_stageFineBonds hL 𝔫 hm hb hy
  unfold nearDist
  split_ifs with hW
  · have hz₁ : z ∈ ℓ.oldNbhd X (P.oldOrder n) 1 := hX.mem_oldNbhd_succ_of_dinf_le_one hW hpz
    refine max_le ?_ ?_
    · -- in `W_h^{∼3}` the layers have indices of at most `h`
      have key := (hX.stageLocalSeq hL 𝔫 m').div_pow_le_siteDist_of_ball (m := P.oldOrder n) (r := C.M * C.R (P.oldOrder n + 1) * C.L ^ (P.oldOrder n + 1)) (x := (C.cells _ (hm.trans_le ℓ.ord_le).le).centre y) (y := z)
        (fun w hw ↦ hX.notMem_stageLocalSeq_Ω_of_mem_oldNbhd hL 𝔫 hmm (oldNbhd_mono (by norm_num) (Label.mem_oldNbhd_succ_of_dinf_le hh hz₁ hw))) (by
          have := distGE_oldNbhd (ℓ := ℓ) (X := X) hh 1 1 z hz₁ _ (mem_compl.2 hy₂)
          rw [dinf_comm]
          omega)
      have h₁ := (hX.stageLocalSeq hL 𝔫 m').siteDist_triangle z (SmallFieldBlocks.bc (hX.stageLocalSeq hL 𝔫 m').toDomSeq z) ((C.cells _ (hm.trans_le ℓ.ord_le).le).centre y)
      have h₂ := (hX.stageLocalSeq hL 𝔫 m').siteDist_bc_le z
      rw [DomainSeq.siteDist_comm] at key
      have hL₀ : (C.L : ℝ) ^ P.oldOrder n ≠ 0 := pow_ne_zero _ (by exact_mod_cast C.L_pos.ne')
      have h₃ : ((C.M * C.R (P.oldOrder n + 1) * C.L ^ (P.oldOrder n + 1) : ℕ) : ℝ) / (C.L : ℝ) ^ P.oldOrder n = C.L * C.M * C.R (P.oldOrder n + 1) := by
        push_cast
        rw [pow_succ, div_eq_iff hL₀]
        ring
      rw [h₃] at key
      linarith
    · -- a path out of `W_h^{∼2}` meets `Ω_h`
      have hpath : (hX.stageLocalSeq hL 𝔫 m').PathsMeet (P.oldOrder n) (SmallFieldBlocks.bc (hX.stageLocalSeq hL 𝔫 m').toDomSeq z) ((C.cells _ (hm.trans_le ℓ.ord_le).le).centre y) :=
        .of_neighbours (A := ℓ.oldNbhd X (P.oldOrder n) 2) (fun u hu v hv huv ↦ ((hX.stageLocalSeq hL 𝔫 m').toDomSeq.mem_iff v _).2
          (hX.le_sc_stageLocalSeq hL 𝔫 (hX.mem_oldNbhd_succ_of_dinf_le_one hu huv) fun h ↦ hv (oldNbhd_mono (Nat.zero_le _) h))) (hX.bc_stageLocalSeq_mem_oldNbhd hL 𝔫 hmm (by norm_num) hz₁) hy₂
      rcases Nat.lt_or_ge (P.oldOrder n) ((hX.stageLocalSeq hL 𝔫 m').toDomSeq.sc p.1 + 2) with h | h
      · rw [show P.oldOrder n - (hX.stageLocalSeq hL 𝔫 m').toDomSeq.sc p.1 - 2 = 0 by omega, Nat.cast_zero, mul_zero]
        exact DomainSeq.siteDist_nonneg _ _ _
      · refine le_trans ?_ (hpath.le_siteDist ((hX.stageLocalSeq hL 𝔫 m').bc_notMem_Ω_sc_succ z))
        refine mul_le_mul_of_nonneg_left ?_ hRM
        rw [Nat.sub_sub, Nat.cast_sub h]
        have : ((hX.stageLocalSeq hL 𝔫 m').toDomSeq.sc z : ℝ) ≤ (hX.stageLocalSeq hL 𝔫 m').toDomSeq.sc p.1 + 1 := by exact_mod_cast hsc
        push_cast
        linarith
  · have hin : p.1 ∉ ℓ.wilsonInnerSites X := (mem_filter.1 hx).2.resolve_left hW
    have hpX' := (mem_filter.1 hx).1
    have hz' : ∃ y ∉ (C.pi n ℓ.ord_le).unionSites X, 2 * dinf z y ≤ C.M * C.R n * C.L ^ n + 2 := by
      by_contra! h'
      refine hin (mem_wilsonInnerSites.2 ⟨hpX', fun w hw ↦ ?_⟩)
      have h₁ := h' w (mem_compl.1 hw)
      have h₂ := dinf_triangle z p.1 w
      rw [dinf_comm z p.1] at h₂
      omega
    have key := le_siteDist_of_collar (ℓ := ℓ) (X := X) (D := hX.stageLocalSeq hL 𝔫 m') (u := (C.cells _ (hm.trans_le ℓ.ord_le).le).centre y) hL (DomainSeq.localisedSeq_Ω_of_lt (Nat.lt_succ_self n)) (hX.mem_stageLocalSeq_Ω_of_collar hL 𝔫 m') hz' fun w hw ↦ by
      -- an end of the bond lies in `D_j ⊂ X^{∼-2}`, and the other within `a_j` of it
      have hside : (C.cells _ (hm.trans_le ℓ.ord_le).le).side ≤ C.M * C.R n * C.L ^ n :=
        (Nat.pow_le_pow_right C.L_pos hm.le).trans (Nat.le_mul_of_pos_left _ (Nat.mul_pos (pow_pos C.L_pos _) (pow_pos C.L_pos _)))
      have hadj : dinf ((C.cells _ (hm.trans_le ℓ.ord_le).le).centre b.2) ((C.cells _ (hm.trans_le ℓ.ord_le).le).centre (b.2 + unit (C.cellNum (P.oldOrder n + m)) b.1)) ≤ (C.cells _ (hm.trans_le ℓ.ord_le).le).side :=
        (C.cells _ (hm.trans_le ℓ.ord_le).le).dinf_centre_add_unit_le b.2 b.1
      have hfar : ∀ v ∈ ℓ.stageDomain P.toOperationParams X (P.oldOrder n + m), 2 * (C.M * C.R n * C.L ^ n) ≤ dinf v w := fun v hv ↦ by
        have := distGE_componentInterior X 2 v (hX.stageDomain_subset_componentInterior_two (Nat.le_add_right _ m) hm hv) w (mem_compl.2 hw)
        omega
      rcases Scales.mem_bondsMeeting.1 (mem_stageFineBonds.1 hb).1 with h | h <;> rcases mem_bondEnds.1 hy with rfl | rfl <;> have h₁ := hfar _ h
      · omega
      · have := dinf_triangle ((C.cells _ (hm.trans_le ℓ.ord_le).le).centre b.2) ((C.cells _ (hm.trans_le ℓ.ord_le).le).centre (b.2 + unit (C.cellNum (P.oldOrder n + m)) b.1)) w
        omega
      · have := dinf_triangle ((C.cells _ (hm.trans_le ℓ.ord_le).le).centre (b.2 + unit (C.cellNum (P.oldOrder n + m)) b.1)) ((C.cells _ (hm.trans_le ℓ.ord_le).le).centre b.2) w
        rw [dinf_comm ((C.cells _ (hm.trans_le ℓ.ord_le).le).centre (b.2 + unit (C.cellNum (P.oldOrder n + m)) b.1)) ((C.cells _ (hm.trans_le ℓ.ord_le).le).centre b.2)] at this
        omega
      · omega
    refine le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hRM) ?_)) key
    · exact_mod_cast (by omega : n - (hX.stageLocalSeq hL 𝔫 m').toDomSeq.sc p.1 - 2 ≤ n - (hX.stageLocalSeq hL 𝔫 m').toDomSeq.sc z - 1)
    · have : (1 : ℝ) ≤ C.L := by exact_mod_cast C.L_pos
      exact sub_nonneg.2 (inv_le_one_of_one_le₀ this)

/-- **The count of the near sites** (Core, `lem:stage-test-action`, step (3) of the proof; `lem:treated-coupling`(ii)): for `32 log L ≤ δ RM`, the sum of `(a₀/a_{i(x)})⁴ e^{-δ d(x)}` over the near sites is at most `C (L M R_{h+1})⁴ e^{-½ δ (L M R_{h+1} − 2)} + L⁸ (100 L M R_n)⁴ e^{-¼ δ M R_n}`. -/
theorem sum_spacing_pow_mul_exp_nearDist_le {δ : ℝ} (hδ : 32 * Real.log C.L ≤ δ * ((27 * C.L ^ 𝔫.cubeTest.eMc : ℕ) : ℝ)) (m : ℕ) :
    ∑ x ∈ ℓ.nearSites X P.toOperationParams, (C.spacing 0 / C.spacing ((hX.stageLocalSeq hL 𝔫 m).toDomSeq.sc x)) ^ 4 * Real.exp (-(δ * hX.nearDist hL 𝔫 m x)) ≤
      16 * 100 ^ 4 * (C.L : ℝ) ^ 8 * (C.L * C.M * C.R (P.oldOrder n + 1) : ℝ) ^ 4 * Real.exp (-(δ / 2 * (C.L * C.M * C.R (P.oldOrder n + 1) - 2))) +
        C.L ^ 8 * (100 * (C.L * C.M * C.R n)) ^ 4 * Real.exp (-(δ * (C.M * C.R n / 4))) := by
  classical
  have hL₁ : (1 : ℝ) ≤ C.L := by exact_mod_cast C.L_pos
  have hL₀ : (0 : ℝ) < C.L := by linarith
  have hlog : 0 ≤ Real.log C.L := Real.log_nonneg hL₁
  have hRM : (0 : ℝ) < ((27 * C.L ^ 𝔫.cubeTest.eMc : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos (by norm_num) (pow_pos C.L_pos _)
  have hδ₀ : 0 ≤ δ := nonneg_of_mul_nonneg_left (by linarith) hRM
  have hs : ∀ i, 0 ≤ C.spacing 0 / C.spacing i := fun i ↦ div_nonneg (C.spacing_pos _).le (C.spacing_pos _).le
  -- `e^{-t q} ≤ L^{-c q}`
  have hpow : ∀ {t : ℝ} (c q : ℕ), c * Real.log C.L ≤ t → Real.exp (-(t * q)) ≤ ((C.L : ℝ) ^ (c * q))⁻¹ := fun {t} c q ht ↦ by
    rw [← Real.exp_log (pow_pos hL₀ (c * q)), ← Real.exp_neg, Real.log_pow, Real.exp_le_exp, neg_le_neg_iff]
    push_cast
    calc (c : ℝ) * q * Real.log C.L = c * Real.log C.L * q := by ring
      _ ≤ t * q := mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg _)
  rw [← sum_filter_add_sum_filter_not _ (· ∈ ℓ.oldNbhd X (P.oldOrder n) 0)]
  refine add_le_add ?_ ?_
  · -- the old region, layer by layer
    have hterm : ∀ x ∈ ℓ.oldNbhd X (P.oldOrder n) 0, Real.exp (-(δ * hX.nearDist hL 𝔫 m x)) ≤
        Real.exp (-(δ / 2 * (C.L * C.M * C.R (P.oldOrder n + 1) - 2))) * oldLayerDecay C.L (P.oldOrder n) ((hX.stageLocalSeq hL 𝔫 m).toDomSeq.sc x) := fun x hx ↦ by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (hpow (t := δ / 2 * ((27 * C.L ^ 𝔫.cubeTest.eMc : ℕ) : ℝ)) 16 _ (by push_cast at hδ ⊢; linarith)) (Real.exp_pos _).le)
      rw [← Real.exp_add, nearDist, ite_eq_left hx]
      refine Real.exp_le_exp.2 ?_
      have h₁ := mul_le_mul_of_nonneg_left (le_max_left (C.L * C.M * C.R (P.oldOrder n + 1) - 2 : ℝ) (((27 * C.L ^ 𝔫.cubeTest.eMc : ℕ) : ℝ) * ((P.oldOrder n - (hX.stageLocalSeq hL 𝔫 m).toDomSeq.sc x - 2 : ℕ) : ℝ))) hδ₀
      have h₂ := mul_le_mul_of_nonneg_left (le_max_right (C.L * C.M * C.R (P.oldOrder n + 1) - 2 : ℝ) (((27 * C.L ^ 𝔫.cubeTest.eMc : ℕ) : ℝ) * ((P.oldOrder n - (hX.stageLocalSeq hL 𝔫 m).toDomSeq.sc x - 2 : ℕ) : ℝ))) hδ₀
      linarith
    calc _ ≤ ∑ x ∈ ℓ.oldNbhd X (P.oldOrder n) 0, (C.spacing 0 / C.spacing ((hX.stageLocalSeq hL 𝔫 m).toDomSeq.sc x)) ^ 4 *
          (Real.exp (-(δ / 2 * (C.L * C.M * C.R (P.oldOrder n + 1) - 2))) * oldLayerDecay C.L (P.oldOrder n) ((hX.stageLocalSeq hL 𝔫 m).toDomSeq.sc x)) := by
          refine (sum_le_sum fun x hx ↦ mul_le_mul_of_nonneg_left (hterm x (mem_filter.1 hx).2) (pow_nonneg (hs _) _)).trans (sum_le_sum_of_subset_of_nonneg (fun x hx ↦ (mem_filter.1 hx).2) fun x _ _ ↦ ?_)
          exact mul_nonneg (pow_nonneg (hs _) _) (mul_nonneg (Real.exp_pos _).le (oldLayerDecay_nonneg _ _ _))
      _ = ∑ j : Fin (P.oldOrder n + 1), (#(ℓ.oldLayer P.toOperationParams X j) : ℝ) * (C.spacing 0 / C.spacing j) ^ 4 * (Real.exp (-(δ / 2 * (C.L * C.M * C.R (P.oldOrder n + 1) - 2))) * oldLayerDecay C.L (P.oldOrder n) j) := by
          rw [← hX.biUnion_oldLayer, sum_biUnion (pairwiseDisjoint_oldLayer _)]
          refine sum_congr rfl fun j _ ↦ ?_
          refine Eq.trans (Eq.trans (sum_eq_card_nsmul fun x hx ↦ ?_) (nsmul_eq_mul _ _)) (mul_assoc _ _ _).symm
          rw [hX.sc_stageLocalSeq_of_mem_oldLayer hL 𝔫 (Nat.lt_succ_iff.1 j.2) hx m]
      _ ≤ ∑ j : Fin (P.oldOrder n + 1), (#(ℓ.oldLayerPoints P.toOperationParams X j) : ℝ) * oldLayerDecay C.L (P.oldOrder n) j * Real.exp (-(δ / 2 * (C.L * C.M * C.R (P.oldOrder n + 1) - 2))) := by
          refine sum_le_sum fun j _ ↦ (mul_le_mul_of_nonneg_right (hX.card_oldLayer_mul_le j) (mul_nonneg (Real.exp_pos _).le (oldLayerDecay_nonneg _ _ _))).trans_eq (by ring)
      _ ≤ _ := by
          rw [← sum_mul]
          exact mul_le_mul_of_nonneg_right hX.sum_card_oldLayerPoints_mul_decay_le (Real.exp_pos _).le
  · -- the sites near the complement of `X`
    have hinv : (C.L : ℝ)⁻¹ ≤ 1 / 2 := by
      rw [one_div]
      exact inv_anti₀ two_pos (by exact_mod_cast (by omega : 2 ≤ C.L))
    refine le_trans (sum_le_sum fun x hx ↦ ?_) ((sum_mul _ _ _).symm.trans_le (mul_le_mul_of_nonneg_right (hX.sum_spacing_pow_mul_inv_le (T := (ℓ.nearSites X P.toOperationParams).filter (¬ · ∈ ℓ.oldNbhd X (P.oldOrder n) 0))
      (fun x hx ↦ (mem_filter.1 (mem_filter.1 hx).1).1) (hX.stageLocalSeq hL 𝔫 m).toDomSeq.sc) (Real.exp_pos (-(δ * (C.M * C.R n / 4)))).le))
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (hs _) _)
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right (hpow (t := δ * ((1 - (C.L : ℝ)⁻¹) * ((27 * C.L ^ 𝔫.cubeTest.eMc : ℕ) : ℝ))) 4 (n - (hX.stageLocalSeq hL 𝔫 m).toDomSeq.sc x - 2) ?_) (Real.exp_pos _).le)
    · rw [← Real.exp_add, nearDist, ite_eq_right (mem_filter.1 hx).2]
      ring_nf
    · have := mul_le_mul_of_nonneg_right (by linarith : 1 / 2 ≤ 1 - (C.L : ℝ)⁻¹) (mul_nonneg hδ₀ hRM.le)
      push_cast at this hδ ⊢
      linarith

/-- **The count of the near plaquettes** of a component, in the unit of the least layer of the corners. -/
theorem sum_near_plaquettes_le {δ : ℝ} (hδ : 32 * Real.log C.L ≤ δ * ((27 * C.L ^ 𝔫.cubeTest.eMc : ℕ) : ℝ)) (m : ℕ) {Pl : Finset (Site C.size × Fin 4 × Fin 4)} (hPl : ∀ p ∈ Pl, p.2.1 < p.2.2) (hPl' : ∀ p ∈ Pl, p.1 ∈ ℓ.nearSites X P.toOperationParams) :
    ∑ p ∈ Pl, (C.spacing 0 / C.spacing ((hX.stageLocalSeq hL 𝔫 m).plaqMinLayer p)) ^ 4 * Real.exp (-(δ * hX.nearDist hL 𝔫 m p.1)) ≤
      6 * (C.L : ℝ) ^ 4 * (16 * 100 ^ 4 * (C.L : ℝ) ^ 8 * (C.L * C.M * C.R (P.oldOrder n + 1) : ℝ) ^ 4 * Real.exp (-(δ / 2 * (C.L * C.M * C.R (P.oldOrder n + 1) - 2))) +
        C.L ^ 8 * (100 * (C.L * C.M * C.R n)) ^ 4 * Real.exp (-(δ * (C.M * C.R n / 4)))) := by
  have hf : ∀ x : Site C.size, 0 ≤ (C.spacing 0 / C.spacing ((hX.stageLocalSeq hL 𝔫 m).toDomSeq.sc x)) ^ 4 * Real.exp (-(δ * hX.nearDist hL 𝔫 m x)) := fun x ↦ by positivity
  refine le_trans (b := ∑ p ∈ Pl, (C.L : ℝ) ^ 4 * ((C.spacing 0 / C.spacing ((hX.stageLocalSeq hL 𝔫 m).toDomSeq.sc p.1)) ^ 4 * Real.exp (-(δ * hX.nearDist hL 𝔫 m p.1)))) (sum_le_sum fun p hp ↦ ?_) ?_
  · rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right ((hX.stageLocalSeq hL 𝔫 m).spacing_div_plaqMinLayer_pow_le (hPl p hp).ne (mem_plaqCorners_self _ _ _)) (Real.exp_pos _).le
  · rw [← mul_sum, mul_comm (6 : ℝ), mul_assoc]
    refine mul_le_mul_of_nonneg_left ((sum_le_six_mul_sum_image_fst hPl hf).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))) (by positivity)
    exact (sum_le_sum_of_subset_of_nonneg (fun x hx ↦ by obtain ⟨p, hp, rfl⟩ := mem_image.1 hx; exact hPl' p hp) fun x _ _ ↦ hf x).trans (hX.sum_spacing_pow_mul_exp_nearDist_le hL 𝔫 hδ m)

end CoreLean.WilsonLoop.Label.IsSmallOld

end
