module

public import CoreLean.RetainedSupportRestriction
public import CoreLean.RetainedInteriorAveragesStep

@[expose] public section

/-! Locality and the two-scale collar for the supported variational problem. -/

namespace CoreLean.RetainedVariational

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths
  BlockFormDirichlet LayerBump RetainedGauge WalkLocal SFBounds SFLocality SmallFieldBlocks
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] (S : SeqDom)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "Form" => Form1 N (SequenceAverages.N0 S)

/-- Fine bonds on which the supported variational field can change. -/
def supportInteriorBonds : Set (Fin 4 × Fine) :=
  {b | b.2 ∈ S.toDomSeq.Ω 1 ∨ b.2 + unit _ b.1 ∈ S.toDomSeq.Ω 1}

theorem support_neighbor_dist (x : Fine) (i : Fin 4) :
    dist (S.ef (x + unit _ i)) (S.ef x) ≤ a0 S := by
  rw [ef_add_unit, dist_comm]
  simpa only [sp, pow_zero, one_mul] using S.dist_bend 0 (S.ef x) i

private theorem support_ef_injective : Function.Injective S.ef := by
  intro x y h
  exact (crd_zero_emb S x).symm.trans ((congrArg (crd S 0) h).trans (crd_zero_emb S y))

theorem support_active_subset {W : Set Fine} (hW : SupportCollar S W) :
    supportInteriorBonds S ⊆ supportBondSet S W := by
  rintro ⟨i, x⟩ hx
  have ha : 0 ≤ sp S.L S.k 1 := (Lattices.sp_pos S.Lpos _).le
  have h₀ : a0 S ≤ 2 * sp S.L S.k 1 := by
    have h := S.sp_mono (show 0 ≤ 1 by omega)
    rw [show sp S.L S.k 0 = a0 S by simp [sp, a0]] at h
    linarith
  have hdist := (support_neighbor_dist S x i).trans h₀
  rcases hx with h | h
  · have h' := S.mem_toDomSeq_Ω.mp h
    exact ⟨hW x (S.ef x) h' (by rw [dist_self]; positivity),
      hW _ (S.ef x) h' hdist⟩
  · have h' := S.mem_toDomSeq_Ω.mp h
    exact ⟨hW x _ h' (by rwa [dist_comm]),
      hW _ _ h' (by rw [dist_self]; positivity)⟩

/-- Every exterior fine bond has its exact scale-zero datum. -/
def supportZeroBond (i : Fin 4) (x : Fine) (hx : (i, x) ∉ supportInteriorBonds S) : LBond S := by
  have h : ¬(x ∈ S.toDomSeq.Ω 1 ∨ x + unit _ i ∈ S.toDomSeq.Ω 1) := hx
  refine ⟨(0, S.ef x, i), Nat.zero_le _, S.ef_mem_TL0 x, Or.inl ?_, ?_, ?_⟩
  · rw [S.Ω_zero]
    trivial
  · exact fun h' => h (Or.inl (S.mem_toDomSeq_Ω.mpr h'))
  · change S.ef x + step S 0 i ∉ S.Ω 1
    rw [← bend_eq_step, ← ef_add_unit]
    exact fun h' => h (Or.inr (S.mem_toDomSeq_Ω.mpr h'))

theorem support_layerData_zero (U : Cfg) (c : LBond S) (hc : c.scale = 0) :
    layerData S U c = U c.val.2.2 (initialFine S c) := by
  obtain ⟨⟨j, y, i⟩, h⟩ := c
  change j = 0 at hc
  subst j
  rfl

theorem support_layerData_exterior (U : Cfg) (i : Fin 4) (x : Fine)
    (hx : (i, x) ∉ supportInteriorBonds S) :
    layerData S U (supportZeroBond S i x hx) = U i x := by
  rw [support_layerData_zero S U _ rfl]
  exact congrArg (U i) (crd_zero_emb S x)

theorem support_Qseq_exterior (U : Cfg) (A : Form) (i : Fin 4) (x : Fine)
    (hx : (i, x) ∉ supportInteriorBonds S) :
    Qseq S (fun _ => True) (fun W => LogM (W : Mat)) U A (supportZeroBond S i x hx) = A i x := by
  rw [Qseq_scale_zero _ _ _ _ _ _ rfl]
  exact congrArg (A i) (crd_zero_emb S x)

theorem support_positive_row {W : Set Fine} (hW : SupportCollar S W)
    (hRM : 2 * S.L ≤ S.R * S.L ^ S.mM) (c : LBond S) (hc : 0 < c.scale) :
    c ∈ retainedLayerBonds S (S.ef '' W) := by
  let D : Set (Tor (ellT S.L S.mT)) :=
    {z | ∃ y ∈ S.Ω 1, dist z y ≤ 2 * sp S.L S.k 1}
  have h := retained_of_scale_pos S D hRM (fun y hy z hz => ⟨y, hy, hz⟩) c hc
  have h₀ : S.ef (initialFine S c) = c.val.2.1 := ef_initialFine S c
  have h₁ : S.ef (ynext S c.scale (initialFine S c) c.val.2.2) =
      S.bend c.scale c.val.2.1 c.val.2.2 := by rw [ef_ynext, ef_initialFine]; rfl
  obtain ⟨y, hy, hy'⟩ := h.1
  obtain ⟨z, hz, hz'⟩ := h.2
  exact ⟨⟨_, hW _ y hy (by rwa [h₀]), h₀⟩,
    ⟨_, hW _ z hz (by rwa [h₁]), h₁⟩⟩

theorem support_zero_row_bond (c : LBond S) (hc : c.scale = 0) :
    (c.val.2.2, initialFine S c) ∉ supportInteriorBonds S := by
  intro h
  have h₀ : S.ef (initialFine S c) = c.val.2.1 := ef_initialFine S c
  have h₁ : S.ef (initialFine S c + unit _ c.val.2.2) =
      c.val.2.1 + step S c.scale c.val.2.2 := by
    rw [ef_add_unit, h₀, hc, bend_eq_step]
  rcases h with h | h
  · apply c.property.2.2.2.1
    change c.val.2.1 ∈ S.Ω (c.scale + 1)
    rw [hc, ← h₀]
    exact S.mem_toDomSeq_Ω.mp h
  · apply c.property.2.2.2.2
    change c.val.2.1 + step S c.scale c.val.2.2 ∈ S.Ω (c.scale + 1)
    rw [← h₁, hc]
    exact S.mem_toDomSeq_Ω.mp h

theorem support_zero_row_retained {W : Set Fine} (c : LBond S) (hc : c.scale = 0) :
    c ∈ retainedLayerBonds S (S.ef '' W) ↔ (c.val.2.2, initialFine S c) ∈ supportBondSet S W := by
  have h₀ : S.ef (initialFine S c) = c.val.2.1 := ef_initialFine S c
  have h₁ : S.ef (initialFine S c + unit _ c.val.2.2) =
      S.bend c.scale c.val.2.1 c.val.2.2 := by rw [ef_add_unit, h₀, hc]
  change ((c.val.2.1 ∈ S.ef '' W) ∧ (S.bend c.scale c.val.2.1 c.val.2.2 ∈ S.ef '' W)) ↔
      initialFine S c ∈ W ∧ initialFine S c + unit _ c.val.2.2 ∈ W
  constructor
  · rintro ⟨⟨y, hy, he⟩, ⟨z, hz, hz'⟩⟩
    exact ⟨support_ef_injective S (he.trans h₀.symm) ▸ hy,
      support_ef_injective S (hz'.trans h₁.symm) ▸ hz⟩
  · exact fun h => ⟨⟨_, h.1, h₀⟩, ⟨_, h.2, h₁⟩⟩

/-- The whole averaging row of a retained bond lies in the support. -/
theorem support_row_inside {W : Set Fine} (hW : SupportCollar S W)
    (hRM : 2 * S.L ≤ S.R * S.L ^ S.mM)
    (c : LBond S) (hc : c ∈ retainedLayerBonds S (S.ef '' W)) {x : Fine}
    (hx : x ∈ Xc S c.scale (initialFine S c) c.val.2.2) : x ∈ W := by
  have hBox := (mem_Xc_iff S c.property.1 (initialFine_inLat S c) c.val.2.2 x).mp hx
  rw [ef_initialFine] at hBox
  by_cases hzero : c.scale = 0
  · have hsame {z : Fine} (hz : Blocks.InLat S.L c.scale z)
        (h : S.ef x ∈ S.Δy (c.scale, S.ef z)) : x = z := by
      have hh := (mem_Blk_iff S c.property.1 hz x).mpr h
      have he := (Finset.mem_filter.mp hh).2
      change Blocks.cen S.L c.scale x = z at he
      rw [hzero, cen_zero] at he
      exact he
    rcases hBox with h | h
    · have hs := hsame (initialFine_inLat S c) (by rwa [ef_initialFine])
      obtain ⟨y, hy, he⟩ := hc.1
      exact (support_ef_injective S (he.trans (ef_initialFine S c).symm) |>.trans hs.symm) ▸ hy
    · have hz : S.ef (ynext S c.scale (initialFine S c) c.val.2.2) =
          S.bend c.scale c.val.2.1 c.val.2.2 := by rw [ef_ynext, ef_initialFine]; rfl
      have hs := hsame (inLat_ynext S (initialFine_inLat S c) _) (by rwa [hz])
      obtain ⟨y, hy, he⟩ := hc.2
      exact (support_ef_injective S (he.trans hz.symm) |>.trans hs.symm) ▸ hy
  have hLayer : S.IsLayerBond c.scale c.val.2.1 c.val.2.2 := by
    unfold SeqDom.IsLayerBond
    rw [bend_eq_step]
    exact c.property.2
  by_cases hone : c.scale = 1
  · obtain ⟨y, hy, hd⟩ := S.near_end hLayer hBox
    rw [hone] at hy hd
    exact hW x y hy (by linarith [Lattices.sp_pos (k := S.k) S.Lpos 1])
  have hy : S.ef x ∈ S.Ω 1 :=
    S.Ω_anti (show 1 ≤ c.scale - 1 by omega) (S.layer_bonds_ii hRM hLayer hBox)
  exact hW x (S.ef x) hy (by simpa only [dist_self] using
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (Lattices.sp_pos S.Lpos 1).le))

private theorem support_level_size (l : ℕ) :
    4 * hS S + 2 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l := by
  have hp : S.L ≤ S.L ^ (S.mT + (S.k - l)) := by
    have hh := Nat.pow_le_pow_right S.Lpos (show 1 ≤ S.mT + (S.k - l) by have := S.one_le_mT; omega)
    simpa only [pow_one] using hh
  have hL := L_eq S
  rw [MultiscaleAverages.nn, ← L_eq S]
  omega

/-- The actual averaged link of a retained row depends only on the support. -/
theorem support_layerData_local {W : Set Fine} (hW : SupportCollar S W)
    (hRM : 2 * S.L ≤ S.R * S.L ^ S.mM) (U U' : Cfg)
    (hU : ∀ i x, x ∈ bondsOf W i → U i x = U' i x)
    (c : LBond S) (hc : c ∈ retainedLayerBonds S (S.ef '' W)) :
    layerData S U c = layerData S U' c := by
  have hCone := coneB_Xc_active S (fun _ hl => RetainedInteriorAveragesStep.level_size S hl)
    (P := fun i x => U i x = U' i x) (rowIndex_mem S c) fun i x hx hx' =>
      hU i x ⟨support_row_inside S hW hRM c hc hx, support_row_inside S hW hRM c hc hx'⟩
  rw [ef_initialFine S c] at hCone
  exact SFLocality.Mpow_local_small_dims (support_level_size S) U U' _ _ _ hCone

/-- The actual linearized average of a retained row depends only on the support. -/
theorem support_Qseq_local {W : Set Fine} (hW : SupportCollar S W)
    (hRM : 2 * S.L ≤ S.R * S.L ^ S.mM) (U U' : Cfg)
    (hU : ∀ i x, x ∈ bondsOf W i → U i x = U' i x)
    (A : Form) (c : LBond S) (hc : c ∈ retainedLayerBonds S (S.ef '' W)) :
    Qseq S (fun _ => True) (fun W => LogM (W : Mat)) U A c =
      Qseq S (fun _ => True) (fun W => LogM (W : Mat)) U' A c := by
  rw [qseq_rowIndex, qseq_rowIndex]
  apply Qat_congr_config_active S (fun _ hl => RetainedInteriorAveragesStep.level_size S hl) A (rowIndex_mem S c)
  intro e he
  have hh := (Finset.mem_filter.mp he).2
  exact hU _ _ ⟨support_row_inside S hW hRM c hc hh.1, support_row_inside S hW hRM c hc hh.2⟩

end

end CoreLean.RetainedVariational
