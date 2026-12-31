module

public import CoreLean.WilsonLoop.Core.ConnectedRefinement
public import CoreLean.WilsonLoop.Core.ShortBox
public import CoreLean.WilsonLoop.Core.DomainSites
public import CoreLean.WilsonLoop.Core.ChainFieldParameters
public import CoreLean.WilsonLoop.Core.ChainSecondSetting
public import CoreLean.WilsonLoop.Core.MinimalSequenceDepth

/-!
# Cutting the third domain of an operation

Core, `lem:chain-far`, the domain of the third link. Remove the interior
cubes of the components on the grid of the operation. The retained strip
is large enough to preserve the localised layers outside the components,
including at the second end of a bond whose first end lies outside.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks

namespace Cubes

variable {m : ℕ} [NeZero m] {X Y B : Finset (Fin 4 → ZMod m)}

private theorem plainFace {c : Fin 4 → ZMod m} {l : Fin 4 → ℕ}
    {u v : Fin 4 → ZMod m} (hu : u ∈ box c l) (hv : v ∈ box c l)
    {μ : Fin 4} (he : u μ = v μ) {p : ZMod m}
    (hp : p ∉ arc (c μ) (l μ)) (hd : cd (p - u μ) ≤ 1) :
    Linked (box c l \ Cubes.shrink 1 (box c l)) u v := by
  let F := box (Function.update c μ (u μ)) (Function.update l μ 1)
  have hf (x) : x ∈ F ↔ x ∈ box c l ∧ x μ = u μ := by
    unfold F
    rw [mem_box]
    constructor
    · intro hx
      have h : x μ = u μ := by
        simpa [mem_arc, Nat.lt_one_iff, ZMod.val_eq_zero, sub_eq_zero] using hx μ
      refine ⟨mem_box.2 fun ν ↦ ?_, h⟩
      rcases eq_or_ne ν μ with rfl | hν
      · rw [h]; exact mem_box.1 hu _
      · simpa [Function.update_of_ne hν] using hx ν
    · rintro ⟨hx, h⟩ ν
      rcases eq_or_ne ν μ with rfl | hν
      · simp [mem_arc, h]
      · simpa [Function.update_of_ne hν] using mem_box.1 hx ν
  have h₁ := (hf u).2 ⟨hu, rfl⟩
  refine ((isConn_box ⟨u, h₁⟩).linked h₁ ((hf v).2 ⟨hv, he.symm⟩)).mono ?_
  intro y hy
  obtain ⟨hy, heq⟩ := (hf y).1 hy
  refine mem_sdiff.2 ⟨hy, fun h ↦ hp ?_⟩
  have hnear : Near 1 y (Function.update y μ p) := near_iff'.2 fun ν ↦ by
    rcases eq_or_ne ν μ with rfl | hν
    · simpa [heq] using hd
    · simp [Function.update_of_ne hν, cd_zero]
  simpa using mem_box.1 (mem_shrink.1 h _ hnear) μ

/-- The outer layer of a nonempty short box is connected. From a cube
on a face first move along that face to an edge, then along another
face to the initial corner. -/
theorem IsBox.plainShell (h : IsBox X) (hs : InShortBox X) (hne : X.Nonempty) :
    IsConn (X \ Cubes.shrink 1 X) := by
  obtain ⟨c, l, hl, rfl⟩ := h.exists_eq_box_of_forall_ne hs.exists_forall_ne
  obtain ⟨y, hy⟩ := hne
  have hc : c ∈ box c l := mem_box.2 fun μ ↦ by
    have hpos := mem_arc.1 (mem_box.1 hy μ)
    simp only [mem_arc, sub_self, ZMod.val_zero]
    omega
  have hoff (ν) : c ν - 1 ∉ arc (c ν) (l ν) := by
    rw [mem_arc, sub_right_comm, sub_self, zero_sub]
    have hval : (-1 : ZMod m).val = m - 1 := by
      cases m with
      | zero => exact False.elim (NeZero.ne 0 rfl)
      | succ k => exact ZMod.val_neg_one k
    rw [hval]
    have := hl ν
    omega
  have hcorner : c ∉ Cubes.shrink 1 (box c l) := by
    intro hin
    have hnear : Near 1 c (Function.update c 0 (c 0 - 1)) := near_iff.2 fun ν ↦ by
      rcases eq_or_ne ν 0 with rfl | hn
      · simp [cd_one_le]
      · simp [Function.update_of_ne hn, cd_zero]
    exact hoff 0 (by simpa using mem_box.1 (mem_shrink.1 hin _ hnear) 0)
  refine isConn_of_linked (mem_sdiff.2 ⟨hc, hcorner⟩) fun z hz ↦ ?_
  obtain ⟨hz, hn⟩ := mem_sdiff.1 hz
  rw [mem_shrink] at hn
  push Not at hn
  obtain ⟨w, hw, hnot⟩ := hn
  rw [mem_box] at hnot
  push Not at hnot
  obtain ⟨μ, hμ⟩ := hnot
  let u := Function.update c μ (z μ)
  have hu : u ∈ box c l := mem_box.2 fun ν ↦ by
    rcases eq_or_ne ν μ with rfl | hν
    · simpa [u] using mem_box.1 hz ν
    · simpa [u, Function.update_of_ne hν] using mem_box.1 hc ν
  obtain ⟨ν, hν⟩ := exists_ne μ
  have h₁ := plainFace hc hu (μ := ν) (by simp [u, Function.update_of_ne hν])
    (hoff ν) (by rw [sub_right_comm, sub_self, zero_sub, cd_neg]; exact cd_one_le)
  exact h₁.trans (plainFace hz hu (μ := μ) (by simp [u]) hμ (near_iff'.1 hw μ)).symm

/-- Deleting a region leaves a domain connected if all its neighbours
lie in a connected part of the domain retained around it. -/
theorem IsConn.plainRemove (hY : IsConn Y) (hX : X ⊆ Y)
    (hconn : IsConn (X \ B))
    (hnear : ∀ u ∈ B, ∀ v, Near 1 u v → v ∈ X) : IsConn (Y \ B) := by
  obtain ⟨a, ha⟩ := hconn.nonempty
  have hsub : X \ B ⊆ Y \ B := sdiff_subset_sdiff hX subset_rfl
  have hstart (v) (hv : v ∈ X) (hn : v ∉ B) : Linked (Y \ B) a v :=
    (hconn.linked ha (mem_sdiff.2 ⟨hv, hn⟩)).mono hsub
  refine isConn_of_linked (hsub ha) fun v hv ↦ ?_
  have h : Linked Y a v := hY.linked (mem_sdiff.1 (hsub ha)).1 (mem_sdiff.1 hv).1
  suffices v ∉ B → Linked (Y \ B) a v from this (mem_sdiff.1 hv).2
  clear hv
  induction h with
  | refl => exact fun _ ↦ Relation.ReflTransGen.refl
  | @tail u v _ huv ih =>
    intro hv
    obtain ⟨adj, hu, hy⟩ := huv
    by_cases h : u ∈ B
    · exact hstart v (hnear u h v (touch_of_adj adj)) hv
    · exact Relation.ReflTransGen.tail (ih h) ⟨adj, mem_sdiff.2 ⟨hu, h⟩, mem_sdiff.2 ⟨hy, hv⟩⟩

end Cubes

namespace Label

open Blocks Cubes

variable {N : ℕ} {G : GaugeGroup N} {C : CubeSystem} {n : ℕ} {ℓ : Label C n}
  {P : OperationParams} {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)}
  {Y : Finset (Site C.size)} {x z : Site C.size} {𝔟 : BoundaryParams C G}

variable (ℓ 𝒳 Y) in
/-- The domain `Y₁°` in the proof of `lem:chain-far`. Components disjoint
from the original domain make no contribution to the difference. -/
def plainCut : Finset (Site C.size) :=
  Y \ 𝒳.biUnion fun X ↦ (C.pi n ℓ.ord_le).unionSites (shrink 1 X)

/-- The cut respects every subdivision of the operation grid, in
particular the grid of side `(M/L)a_n`. -/
theorem plainCut_isUnion {g : CubeGrid C.size} (hg : g.side ∣ (C.pi n ℓ.ord_le).side)
    (hY : g.IsUnion Y) : g.IsUnion (ℓ.plainCut 𝒳 Y) :=
  hY.sdiff (CubeGrid.IsUnion.biUnion fun X _ ↦ (CubeGrid.isUnion_unionSites (shrink 1 X)).of_dvd hg)

/-- The cut preserves all the bonds under comparison. -/
theorem plainCut_bonds : bondsIn (Y \ ℓ.treatedRegion 𝒳) ⊆ bondsIn (ℓ.plainCut 𝒳 Y) := by
  apply bondsIn_mono
  intro y hy
  obtain ⟨hy, hT⟩ := mem_sdiff.1 hy
  refine mem_sdiff.2 ⟨hy, fun h ↦ ?_⟩
  obtain ⟨X, hX, hx⟩ := mem_biUnion.1 h
  exact hT (unionSites_subset_treatedRegion hX
    (CubeGrid.unionSites_mono (shrink_subset 1 X) hx))

/-- Every deleted site is separated by at least one whole side from
the exterior, regardless of which grid was used for `Y`. -/
theorem plainCut_dist : DistGE (C.M * C.L ^ n) (Y \ ℓ.plainCut 𝒳 Y) (ℓ.treatedRegion 𝒳)ᶜ := by
  intro y hy z hz
  obtain ⟨hy, hcut⟩ := mem_sdiff.1 hy
  have h : y ∈ 𝒳.biUnion (fun X ↦ (C.pi n ℓ.ord_le).unionSites (shrink 1 X)) :=
    by_contra fun h ↦ hcut (mem_sdiff.2 ⟨hy, h⟩)
  obtain ⟨X, hX, hyX⟩ := mem_biUnion.1 h
  have hsep := CubeGrid.distGE_unionSites_shrink (C.pi n ℓ.ord_le) X 1 y hyX z
    (mem_compl.2 fun h ↦ mem_compl.1 hz (unionSites_subset_treatedRegion hX h))
  rwa [one_mul, C.pi_side] at hsep

/-- Localisation after the cut preserves the domains at the sites
within one lattice spacing of order `n` of the exterior. -/
theorem plainCut_mem_iff (hL : 28 ≤ C.L) (hx : x ∉ ℓ.treatedRegion 𝒳)
    (hz : dinf x z ≤ C.L ^ n) (i : ℕ) :
    z ∈ (ℓ.labelSeqOn 𝔟 (ℓ.plainCut 𝒳 Y)).Ω i ↔ z ∈ (ℓ.labelSeqOn 𝔟 Y).Ω i := by
  by_cases hi : i ≤ n
  swap
  · simp only [labelSeqOn, DomainSeq.localisedSeq_Ω_of_lt (not_le.1 hi)]
  have hmono : (ℓ.labelSeqOn 𝔟 (ℓ.plainCut 𝒳 Y)).Ω i ⊆ (ℓ.labelSeqOn 𝔟 Y).Ω i :=
    DomainSeq.localisedSeq_Ω_mono (D := ℓ.toDomainSeq) (D' := ℓ.toDomainSeq)
      (fun _ ↦ subset_rfl) sdiff_subset i
  refine ⟨fun h ↦ hmono h, ?_⟩
  simp only [labelSeqOn, DomainSeq.localisedSeq_Ω_of_le hi, mem_inter]
  rintro ⟨h₁, h₂⟩
  refine ⟨h₁, subset_minimalDomain_of_distGE_sdiff (singleton_subset_iff.2 h₂)
    ?_ (mem_singleton_self z)⟩
  intro y hy w hw
  have hw' := mem_singleton.1 hw
  subst w
  have hd := plainCut_dist y hy x (mem_compl.2 hx)
  have hm := 𝔟.twelve_mul_le_pi_side hL ℓ.ord_le
  rw [C.pi_side] at hm
  have hb := minimalDepth_le_four_mul (S := C.toScales) (by omega) 𝔟.M₁_le i
  have hs := Nat.mul_le_mul_left (4 * C.L ^ 𝔟.eMc) (Nat.pow_le_pow_right C.L_pos hi)
  have hl := Nat.le_mul_of_pos_left (C.L ^ n) (pow_pos C.L_pos 𝔟.eMc)
  have ht := dinf_triangle y z x
  rw [dinf_comm z x] at ht
  simp only [mul_assoc] at hm hs hb
  omega

/-- The cut does not change the unit of the localised sequence outside
the components. -/
theorem plainCut_spacing (hL : 28 ≤ C.L) (hx : x ∉ ℓ.treatedRegion 𝒳) :
    (ℓ.labelSeqOn 𝔟 (ℓ.plainCut 𝒳 Y)).spacingAt x = (ℓ.labelSeqOn 𝔟 Y).spacingAt x := by
  have h (i : ℕ) : i ≤ (ℓ.labelSeqOn 𝔟 (ℓ.plainCut 𝒳 Y)).toDomSeq.sc x ↔
      i ≤ (ℓ.labelSeqOn 𝔟 Y).toDomSeq.sc x := by
    rw [← DomSeq.mem_iff, ← DomSeq.mem_iff, DomainSeq.mem_toDomSeq_Ω, DomainSeq.mem_toDomSeq_Ω]
    exact plainCut_mem_iff hL hx (by simp) i
  exact congrArg C.spacing (le_antisymm ((h _).1 le_rfl) ((h _).2 le_rfl))

/-- The cut bonds of the proof of `lem:chain-far` start in the treated
region, as required by the row estimate. -/
theorem plainCut_layerBonds (hL : 28 ≤ C.L) {i : ℕ} {hi : i ≤ C.k}
    {b : Fin 4 × Site (C.cellNum i)} (hx : (C.cells i hi).centre b.2 ∉ ℓ.treatedRegion 𝒳) :
    b ∈ (ℓ.labelSeqOn 𝔟 (ℓ.plainCut 𝒳 Y)).layerBonds i hi ↔
      b ∈ (ℓ.labelSeqOn 𝔟 Y).layerBonds i hi := by
  by_cases hin : i ≤ n
  swap
  · have hn : ∀ A, b ∉ (ℓ.labelSeqOn 𝔟 A).layerBonds i hi := fun A hb ↦
      hin (DomainSeq.le_of_mem_layerBonds (DomainSeq.localisedSeq_Ω_of_lt n.lt_succ_self) hb)
    simp only [hn]
  have hz : dinf ((C.cells i hi).centre b.2)
      ((C.cells i hi).centre (b.2 + unit _ b.1)) ≤ C.L ^ n :=
    ((C.cells i hi).dinf_centre_add_unit_le b.2 b.1).trans
    (Nat.pow_le_pow_right C.L_pos hin)
  have hm {z} := plainCut_mem_iff (Y := Y) (𝔟 := 𝔟) (z := z) hL hx
  rw [DomainSeq.mem_layerBonds, DomainSeq.mem_layerBonds,
    hm (z := (C.cells i hi).centre b.2) (by simp) i,
    hm hz i, hm (z := (C.cells i hi).centre b.2) (by simp) (i + 1), hm hz (i + 1)]

/-- On the retained strip neither the old field nor any stage of a
component is used. The third datum is exactly the argument average. -/
theorem AreSmallOld.plainCut_data (h𝒳 : ℓ.AreSmallOld P 𝒳)
    {Z : ℓ.ChainCentre G} (A : ℓ.ChainArguments N)
    {i : ℕ} {hi : i ≤ C.k} {b : Fin 4 × Site (C.cellNum i)}
    (hb : b ∈ C.bondsWithin i hi (ℓ.plainCut 𝒳 Y)) :
    Z.pairLabelData P 𝒳 A Y i b.1 b.2 = C.complexAverages A.config i b.1 b.2 := by
  have hnot {y} (hy : y ∈ ℓ.plainCut 𝒳 Y) {X} (hX : X ∈ ℓ.componentsIn 𝒳 Y) :
      y ∉ ℓ.componentInterior X := fun h ↦ (mem_sdiff.1 hy).2
    (mem_biUnion.2 ⟨X, (mem_componentsIn.1 hX).1, componentInterior_subset_unionSites_shrink X h⟩)
  have hoff {y} (hy : y ∈ ℓ.plainCut 𝒳 Y) :
      y ∉ ℓ.chainNbhd P (ℓ.componentsIn 𝒳 Y) 1 := by
    intro h
    obtain ⟨X, hX, hyX⟩ := mem_chainNbhd.1 h
    have H := h𝒳 X (mem_componentsIn.1 hX).1
    exact hnot hy hX (H.oldNbhd_subset_componentInterior le_rfl H.oldOrder_lt (by decide) hyX)
  obtain ⟨hx, hy⟩ := Scales.mem_bondsWithin.1 hb
  exact gluedLabelData_of_notMem
    (fun h ↦ (Scales.mem_bondsMeeting.1 h).elim (hoff hx) (hoff hy))
    (fun X hX h ↦ hnot hx hX (Scales.mem_bondsWithin.1 h).1)

/-- The cut is a connected localisation domain on the original grid
of `Y`. The grid may be any refinement of the grid of the operation.
This is the first step of `lem:chain-far`. -/
theorem AreSmallOld.plainCut_domain {g : CubeGrid C.size}
    (h𝒳 : ℓ.AreSmallOld P 𝒳) (hg : g.side ∣ (C.pi n ℓ.ord_le).side)
    (hY : Y ∈ g.domainSites)
    (hall : ∀ X ∈ 𝒳, ((C.pi n ℓ.ord_le).unionSites X ∩ Y).Nonempty →
      (C.pi n ℓ.ord_le).unionSites X ⊆ Y) : ℓ.plainCut 𝒳 Y ∈ g.domainSites := by
  induction 𝒳 using Finset.induction_on with
  | empty => simpa [plainCut] using hY
  | @insert X s hx ih =>
    have H := h𝒳 X (mem_insert_self X s)
    have h₁ := ih (fun T hT ↦ h𝒳 T (mem_insert_of_mem hT))
      (fun T hT ↦ hall T (mem_insert_of_mem hT))
    let G := C.pi n ℓ.ord_le
    have he : ℓ.plainCut (insert X s) Y = ℓ.plainCut s Y \ G.unionSites (shrink 1 X) := by
      unfold plainCut G
      rw [biUnion_insert]
      ext z
      simp only [mem_sdiff, mem_union]
      tauto
    rw [he]
    by_cases hmeet : (G.unionSites X ∩ Y).Nonempty
    swap
    · have hd : Disjoint (ℓ.plainCut s Y) (G.unionSites (shrink 1 X)) := by
        refine disjoint_left.2 fun z hz hz' ↦ hmeet ⟨z, mem_inter.2
          ⟨CubeGrid.unionSites_mono (shrink_subset 1 X) hz', (mem_sdiff.1 hz).1⟩⟩
      rwa [sdiff_eq_self_of_disjoint hd]
    have hxy : G.unionSites X ⊆ ℓ.plainCut s Y := by
      intro z hz
      refine mem_sdiff.2 ⟨hall X (mem_insert_self _ _) hmeet hz, fun h ↦ ?_⟩
      obtain ⟨T, ht, hz'⟩ := mem_biUnion.1 h
      have H' := h𝒳 T (mem_insert_of_mem ht)
      exact disjoint_left.1 (disjoint_unionSites_of_mem_largeComponents H.mem_largeComponents
        H'.mem_largeComponents (by rintro rfl; contradiction)) hz
        (CubeGrid.unionSites_mono (shrink_subset 1 T) hz')
    have hbox := H.isBox_inter n H.oldOrder_lt.le le_rfl
    rw [inter_eq_right.2 H.unionSites_subset_Z] at hbox
    have hconn := (CubeGrid.isBox_of_isBox_unionSites hbox).plainShell
      (CubeGrid.inShortBox_of_inShortBox_unionSites H.inShortBox)
      (nonempty_of_mem_largeComponents H.mem_largeComponents)
    have hsub : CubeGrid.refine g G X ⊆ g.inner (ℓ.plainCut s Y) := by
      rw [← CubeGrid.inner_unionSites_of_dvd hg]
      exact CubeGrid.inner_mono hxy
    have hU : g.IsUnion (G.unionSites (shrink 1 X)) :=
      (CubeGrid.isUnion_unionSites _).of_dvd hg
    obtain ⟨hgrid, hreach⟩ := CubeGrid.mem_domainSites_iff_isUnion.1 h₁
    refine CubeGrid.mem_domainSites_iff_isUnion.2 ⟨hgrid.sdiff hU, ?_⟩
    rw [hU.inner_sdiff, CubeGrid.inner_unionSites_of_dvd hg]
    refine hreach.plainRemove hsub ?_ ?_
    · have eq : CubeGrid.refine g G X \ CubeGrid.refine g G (shrink 1 X) =
          CubeGrid.refine g G (X \ shrink 1 X) := by
        ext u
        simp only [CubeGrid.mem_refine, mem_sdiff]
      rw [eq]
      exact CubeGrid.IsConn.refine hg hconn
    · intro u hu v huv
      exact CubeGrid.mem_refine.2 (mem_shrink.1 (CubeGrid.mem_refine.1 hu) _
        (CubeGrid.Near.parent hg huv))

end Label

end CoreLean.WilsonLoop

end
