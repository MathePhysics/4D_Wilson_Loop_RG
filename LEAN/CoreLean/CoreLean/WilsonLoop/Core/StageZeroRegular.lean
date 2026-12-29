module

public import CoreLean.WilsonLoop.Core.CubeDataRegular
public import CoreLean.WilsonLoop.Core.LastStageRegular
public import CoreLean.WilsonLoop.Core.StageRegularStep
public import CoreLean.WilsonLoop.Proof.PlaquetteTest

/-!
# The regularity of the data of the first stage

Core (`BALABAN_CORE.tex`), `def:successive-sequences`(iii), the proof of `lem:untreated-factor`: if the data of a label are regular on `X ∩ W⁺`, for a small and old component `X`, then so are the data of `U^{(0)}_{n,X}`,
with the same constant. The two sequences differ near the boundary of `X` only, where the data of `U^{(0)}_{n,X}` are the averages of the straight extension of `V_n`.

* `Label.IsSmallOld.isRegularData_stageLocalData_zero`.
-/

@[expose] public section

open Finset

noncomputable section

namespace CoreLean.WilsonLoop.Label.IsSmallOld

open Blocks GaugeGroup

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : ROperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx}

/-- **The data of the first stage are regular if those of the label are** (Core, `def:successive-sequences`(iii)), on `X ∩ W⁺`. -/
theorem isRegularData_stageLocalData_zero (hX : ℓ.IsSmallOld P.toOperationParams X) (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G) {V : Data G C.toScales} {ε : ℝ} (hε : 0 ≤ ε)
    (h : IsRegularData 𝔫.cubeTest.hr ℓ.toDomainSeq (ℓ.componentSupport X) V ε) :
    IsRegularData 𝔫.cubeTest.hr (hX.stageLocalSeq hL 𝔫 0) (ℓ.componentSupport X) (hX.stageLocalData hL 𝔫 0 V) ε := by
  have hn := hX.one_le
  intro j hj p hp hpW
  obtain ⟨hlt, ⟨x₀, hx₀, hx₀Ω⟩, hno⟩ := (DomainSeq.mem_layerPlaquettes _).1 hp
  have hjn : j ≤ n := not_lt.1 fun hjn ↦ by
    rw [stageLocalSeq, DomainSeq.localisedSeq_Ω_of_lt hjn] at hx₀Ω
    exact notMem_empty _ hx₀Ω
  have hXu := (ℓ.isUnion_cells_unionSites X).of_dvd (Scales.cells_side_dvd_cells hj ℓ.ord_le hjn)
  have hcells : C.plaqCells hj p ⊆ (C.pi n ℓ.ord_le).unionSites X := (Scales.plaqCells_subset_iff hXu).2 fun x hx ↦ (mem_componentSupport.1 (hpW hx)).1
  have hbond : ∀ b ∈ bondsIn (plaqCorners p.1 p.2.1 p.2.2), C.bondCells hj b ⊆ C.plaqCells hj p := fun b hb ↦
    CubeGrid.unionSites_mono (insert_subset (mem_bondsIn.1 hb).1 (singleton_subset_iff.2 (mem_bondsIn.1 hb).2))
  have hends : ∀ b ∈ bondsIn (plaqCorners p.1 p.2.1 p.2.2), (C.cells j hj).centre b.2 ∈ C.plaqCells hj p ∧ (C.cells j hj).centre (b.2 + unit _ b.1) ∈ C.plaqCells hj p := fun b hb ↦
    ⟨C.plaqCornerSites_subset_plaqCells hj p (DomainSeq.centre_mem_plaqCornerSites_of_mem hj (mem_bondsIn.1 hb).1),
      C.plaqCornerSites_subset_plaqCells hj p (DomainSeq.centre_mem_plaqCornerSites_of_mem hj (mem_bondsIn.1 hb).2)⟩
  have hΩ₀ : ∀ i, (hX.stageSeq hL 0).Ω i = ℓ.Ω i := fun i ↦ by rw [stageSeq_Ω, stageΩ_zero]
  have hP := hX.containsPlaquetteBlocks_componentSupport hL 𝔫 0
  by_cases hall : C.plaqCells hj p ⊆ ℓ.Ω n
  · -- the plaquettes of the layer `n`, where the data are the averages of the straight extension
    have hU : (C.cells n ℓ.ord_le).IsUnion ((C.pi n ℓ.ord_le).unionSites X ∩ ℓ.Ω n) := (ℓ.isUnion_cells_unionSites X).inter (ℓ.toDomainSeq.isUnion_cells ℓ.ord_le)
    have hVn : ∀ q : Site (C.cellNum n) × Fin 4 × Fin 4, q.2.1 < q.2.2 → DomainSeq.plaqCornerSites n ℓ.ord_le q ⊆ (C.pi n ℓ.ord_le).unionSites X ∩ ℓ.Ω n → (plaqDev (V n) q : ℝ) ≤ ε := fun q hq hqU ↦ by
      have hqΩ := hqU.trans inter_subset_right
      have h1 := h n ℓ.ord_le q ((DomainSeq.mem_layerPlaquettes _).2 ⟨hq, ⟨_, (DomainSeq.centre_mem_plaqCornerSites ℓ.ord_le q.1 q.2.1 q.2.2).1, hqΩ (DomainSeq.centre_mem_plaqCornerSites ℓ.ord_le q.1 q.2.1 q.2.2).1⟩, fun x _ hx ↦ by
        have hx : x ∈ ℓ.Ω (n + 1) := hx
        rw [ℓ.Ω_of_lt (n + 1) n.lt_succ_self] at hx
        exact notMem_empty _ hx⟩) fun x hx ↦ mem_componentSupport.2 ⟨(mem_inter.1 (hqU hx)).1, ℓ.mem_supportPlus_of_dinf_le (ℓ.toDomainSeq.Ω_anti hn (hqΩ hx)) (by rw [dinf_self]; exact Nat.zero_le _)⟩
      rwa [plaqDev_dataPlaqField_of_subset _ _ _ ℓ.ord_le hqΩ] at h1
    have hcube := isRegularData_cubeData 𝔫.cubeTest.hr ℓ.ord_le (hX.stageLocalSeq hL 𝔫 0) (fun i hi ↦ DomainSeq.localisedSeq_Ω_of_lt hi) hU (V := V n) hε fun q hq hqU ↦ by
      rcases lt_or_gt_of_ne hq with hq | hq
      · exact hVn q hq hqU
      · obtain ⟨y, μ, ν⟩ := q
        rw [plaqDev_swap]
        exact hVn (y, ν, μ) hq (by rwa [DomainSeq.plaqCornerSites_swap])
    have heq : ∀ i (hi : i ≤ C.k) (c : Fin 4 × Site (C.cellNum i)), i ≤ n → (C.cells i hi).centre c.2 ∈ ℓ.Ω n → hX.stageLocalData hL 𝔫 0 V i c.1 c.2 = cubeData C 𝔫.cubeTest.hr n ℓ.ord_le (V n) i c.1 c.2 := fun i hi c hin hc ↦ by
      by_cases hb : (c.1, c.2) ∈ (hX.stageSeq hL 0).layerBonds i hi
      · rcases hin.lt_or_eq with hin | rfl
        · have h1 := ((DomainSeq.mem_layerBonds _).1 hb).2.1
          rw [hΩ₀] at h1
          exact absurd (ℓ.toDomainSeq.Ω_anti hin hc) h1
        · rw [hX.stageLocalData_of_mem hL 𝔫 hi hb, cubeData_self]
      · exact hX.stageLocalData_of_notMem hL 𝔫 hi hb
    refine (congrArg _ (plaqDev_congr (eqOnBondsIn_toConfig_iff.2 fun b hb ↦ ?_))).trans_le (hcube j hj p hp fun x hx ↦ mem_inter.2 ⟨(mem_componentSupport.1 (hpW hx)).1, hall (C.plaqCornerSites_subset_plaqCells hj p hx)⟩)
    exact dataPlaqField_apply_congr_of_eqOn_layerBonds 𝔫.two_mul_L_le_mul_pow_eMc hP hp hpW hb (fun _ ↦ heq j hj b hjn (hall (hends b hb).1)) fun i hi hij c _ _ hc ↦
      heq i hi c (hij.le.trans hjn) (hall (hbond b hb (Scales.mem_bondsWithin.1 hc).1))
  · -- the plaquettes near `X ∖ Ω_n`, where the two sequences have the same domains
    obtain ⟨y, hy, hyΩ⟩ := not_subset.1 hall
    have hI : ∀ x ∈ C.plaqCells hj p, x ∈ ℓ.componentInterior X := fun x hx ↦ hX.mem_componentInterior_of_dinf_lt (hcells hy) hyΩ (by
      have h1 := Scales.dinf_le_two_mul_of_mem_plaqCells hlt.ne hy hx
      have h2 : C.L ^ j ≤ C.L ^ n := Nat.pow_le_pow_right C.L_pos hjn
      have h3 : 3 ≤ C.M * C.R n := ((by omega : 3 ≤ C.L).trans (Nat.le_self_pow (by have := C.eM₂_add_two_le; omega) _)).trans (Nat.le_mul_of_pos_right _ (pow_pos C.L_pos _))
      have h4 := Nat.mul_le_mul_right (C.L ^ n) h3
      have h5 := pow_pos C.L_pos n
      omega)
    have hiff : ∀ i, ∀ x ∈ C.plaqCells hj p, x ∈ (hX.stageLocalSeq hL 𝔫 0).Ω i ↔ x ∈ ℓ.Ω i := fun i x hx ↦ by
      rcases le_or_gt i n with hi | hi
      · rw [hX.mem_stageLocalSeq_Ω_iff hL 𝔫 0 hi (hI x hx), stageΩ_zero]
      · rw [stageLocalSeq, DomainSeq.localisedSeq_Ω_of_lt hi, ℓ.Ω_of_lt i hi]
    have hcorner := C.plaqCornerSites_subset_plaqCells hj p
    have hp' : p ∈ ℓ.toDomainSeq.layerPlaquettes j hj := (DomainSeq.mem_layerPlaquettes _).2 ⟨hlt, ⟨x₀, hx₀, (hiff j x₀ (hcorner hx₀)).1 hx₀Ω⟩, fun x hx hxΩ ↦ hno x hx ((hiff (j + 1) x (hcorner hx)).2 hxΩ)⟩
    have heq : ∀ i (hi : i ≤ C.k), ∀ c ∈ (hX.stageLocalSeq hL 𝔫 0).layerBonds i hi, (C.cells i hi).centre c.2 ∈ C.plaqCells hj p → (C.cells i hi).centre (c.2 + unit _ c.1) ∈ C.plaqCells hj p →
        hX.stageLocalData hL 𝔫 0 V i c.1 c.2 = V i c.1 c.2 := fun i hi c hc h₁ h₂ ↦ hX.stageLocalData_of_mem hL 𝔫 hi (by
      rw [DomainSeq.mem_layerBonds] at hc ⊢
      simpa only [hiff _ _ h₁, hiff _ _ h₂, hΩ₀] using hc)
    refine (congrArg _ (plaqDev_congr (eqOnBondsIn_toConfig_iff.2 fun b hb ↦ ?_))).trans_le (h j hj p hp' hpW)
    refine (dataPlaqField_apply_congr_of_eqOn_layerBonds 𝔫.two_mul_L_le_mul_pow_eMc hP hp hpW hb (V' := V) (fun hb' ↦ heq j hj b hb' (hends b hb).1 (hends b hb).2) fun i hi hij c hc _ hcb ↦
      heq i hi c hc (hbond b hb (Scales.mem_bondsWithin.1 hcb).1) (hbond b hb (Scales.mem_bondsWithin.1 hcb).2)).trans ?_
    -- the same field for the two sequences
    have h₁ := hiff j _ (hends b hb).1
    have h₂ := hiff j _ (hends b hb).2
    cases j with
    | zero => rfl
    | succ i =>
      by_cases hbΩ : (C.cells (i + 1) hj).centre b.2 ∈ ℓ.toDomainSeq.Ω (i + 1) ∨ (C.cells (i + 1) hj).centre (b.2 + unit _ b.1) ∈ ℓ.toDomainSeq.Ω (i + 1)
      · rw [dataPlaqField_apply_of_mem _ _ _ hj hbΩ, dataPlaqField_apply_of_mem _ _ _ hj (hbΩ.imp h₁.2 h₂.2)]
      · rw [dataPlaqField_succ_apply_of_not_mem _ _ _ hj hbΩ, dataPlaqField_succ_apply_of_not_mem _ _ _ hj fun h' ↦ hbΩ (h'.imp h₁.1 h₂.1)]

end CoreLean.WilsonLoop.Label.IsSmallOld

end
