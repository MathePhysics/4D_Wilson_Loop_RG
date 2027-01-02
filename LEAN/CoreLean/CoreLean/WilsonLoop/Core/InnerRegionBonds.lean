module

public import CoreLean.WilsonLoop.Core.BoundaryBondDistance
public import CoreLean.WilsonLoop.Core.ChainSettingSupport
public import CoreLean.WilsonLoop.Core.OuterOperationMargins

@[expose] public section

/-!
# The bonds of the boundary fields which a piece reads in the treated components

Core, `def:term-pieces`, `lem:chain-boundary-fields`, hypothesis (a): the position of the bonds of `𝖲_{m+1}` and of the treated components in the first domain of a piece.

* `Label.Formation.exists_fineBond_of_mem_boundaryBonds`: a bond of `𝖲_{m+1}` starts in `𝖸` and in the support of the links.
* `Label.TermPieceChain.IsPieceGeometry.distGE_compl_outerPiece`: the treated components in `Y₁` have the distance of one cube from its complement.
-/

open Finset

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks Cubes CubeGrid

/-- **A bond of `𝖲_{m+1}` is a bond of `T^{(m)}` which starts in `𝖸`** (Core, `def:boundary-field`), and in the support of the links. -/
theorem Label.Formation.exists_fineBond_of_mem_boundaryBonds {C : CubeSystem} (hL : 28 ≤ C.L) (hM : (C.L + 9) * C.M₂ ≤ C.M) {n : ℕ} {ℓ : Label C n} (f : ℓ.Formation) {m : ℕ} (hmn : m + 1 ≤ n) (hm : m + 1 ≤ C.k) {d : Fin 4 × Site C.size} (hd : d ∈ f.boundaryBonds (m + 1)) :
    ∃ b : Fin 4 × Site (C.cellNum m), C.fineBond m (Nat.le_of_succ_le hm) b = d ∧ d.2 ∈ ℓ.boundaryRegion m ∧ d.2 ∈ ℓ.linkSupport := by
  obtain ⟨-, -, hk', b, hb, he⟩ := f.exists_of_mem_boundaryBonds hd
  have hd₂ : (C.cells m (Nat.le_of_succ_le hm)).centre b.2 = d.2 := congrArg Prod.snd he
  have hreg : d.2 ∈ ℓ.boundaryRegion m := by
    by_contra h
    have h₁ : (C.r (m + 1) hm).side ≤ dinf d.2 d.2 + 3 * (C.m (m + 1) hm).side + C.L ^ (m + 1) := f.side_le_dinf_add_of_mem_boundaryBonds hM hm hd h
    rw [C.r_side hm, C.m_side hm, dinf_self, zero_add] at h₁
    have hQ : 0 < C.L ^ (m + 1) := pow_pos C.L_pos _
    have hR : 0 < C.R (m + 1) := pow_pos C.L_pos _
    have hM₂ : 0 < C.M₂ := pow_pos C.L_pos _
    have h₂ : 4 * (C.M₂ * C.R (m + 1) * C.L ^ (m + 1)) < C.M * C.R (m + 1) * C.L ^ (m + 1) := by
      rw [← mul_assoc, ← mul_assoc]
      exact Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_right ((Nat.mul_lt_mul_of_pos_right (by omega) hM₂).trans_le hM) hR) hQ
    have h₃ : C.L ^ (m + 1) ≤ C.M₂ * C.R (m + 1) * C.L ^ (m + 1) := Nat.le_mul_of_pos_left _ (Nat.mul_pos hM₂ hR)
    omega
  refine ⟨b, he, hreg, ?_⟩
  have hn : 1 ≤ n := (Nat.succ_pos m).trans_le hmn
  rcases Nat.eq_zero_or_pos m with h | h
  · subst h
    have hstep : dinf ((C.cells 0 (Nat.le_of_succ_le hm)).centre b.2) ((C.cells 0 (Nat.le_of_succ_le hm)).centre (b.2 + unit _ b.1)) ≤ 1 :=
      ((C.cells 0 (Nat.le_of_succ_le hm)).dinf_centre_add_unit_le b.2 b.1).trans_eq (C.cells_side 0 (Nat.le_of_succ_le hm))
    have hpos : 1 ≤ C.L ^ C.eM * C.L := Nat.mul_pos (pow_pos C.L_pos _) C.L_pos
    rw [← hd₂]
    rcases Scales.mem_bondsMeeting.1 hb with h | h
    · exact ℓ.Ω_one_subset_linkSupport hn h
    · exact ℓ.mem_linkSupport_of_dinf_le hn h (hstep.trans hpos)
  · exact ℓ.Ω_one_subset_linkSupport hn (ℓ.Λ_subset_Ω_one h (ℓ.boundaryRegion_subset m hreg))

/-- **The treated components in the first domain of a piece have the distance of one cube from its complement** (Core, `def:term-pieces`(i)): a component which meets `Y₁` is a part of the base of the piece, and `Y₁` contains one layer of cubes about the base. -/
theorem Label.TermPieceChain.IsPieceGeometry.distGE_compl_outerPiece {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : ROperationParams} {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {A : TermPieceChain ℓ G P 𝒳} (hg : A.IsPieceGeometry) :
    DistGE (C.L ^ (C.eM - 1 + n)) (ℓ.treatedRegion 𝒳 ∩ A.Y₁) A.Y₁ᶜ := by
  intro x hx z hz
  obtain ⟨hxT, hxY⟩ := Finset.mem_inter.1 hx
  obtain ⟨X, hX, hxX⟩ : ∃ X ∈ 𝒳, (C.pi n ℓ.ord_le).cubeOf x ∈ X := Finset.mem_biUnion.1 (mem_unionSites.1 hxT)
  have hxB : (C.pi n ℓ.ord_le).cubeOf x ∈ enlarge (pieceBase (fun X : 𝒳 ↦ X.val) A.D) := mem_unionSites.1 (hg.subset hxY)
  obtain ⟨b, hb, hbx⟩ : ∃ b ∈ pieceBase (fun X : 𝒳 ↦ X.val) A.D, Touch b ((C.pi n ℓ.ord_le).cubeOf x) := mem_enlarge.1 hxB
  have hD : (X ∩ enlarge A.D).Nonempty := by
    rcases (mem_pieceBase (X := fun X : 𝒳 ↦ X.val) (D := A.D) (c := b)).1 hb with hd | ⟨k, hk, hbk⟩
    · exact ⟨(C.pi n ℓ.ord_le).cubeOf x, Finset.mem_inter.2 ⟨hxX, mem_enlarge.2 ⟨b, hd, hbx⟩⟩⟩
    have he : k = ⟨X, hX⟩ := by
      by_contra hne
      exact Finset.disjoint_left.1 (hg.separated hne) (mem_enlarge.2 ⟨b, subset_enlargeIter 3 k.val hbk, hbx⟩) (subset_enlargeIter 3 X hxX)
    rw [he] at hk
    exact hk
  have hxb : x ∈ (C.pi n ℓ.ord_le).unionSites (pieceBase (fun X : 𝒳 ↦ X.val) A.D) :=
    mem_unionSites.2 ((mem_pieceBase (X := fun X : 𝒳 ↦ X.val) (D := A.D) (c := (C.pi n ℓ.ord_le).cubeOf x)).2 (.inr ⟨⟨X, hX⟩, hD, hxX⟩))
  have hz' : z ∉ (C.grid (C.eM - 1 + n) (C.eM_sub_one_add_le ℓ.ord_le)).enlargeSites 1 ((C.pi n ℓ.ord_le).unionSites (pieceBase (fun X : 𝒳 ↦ X.val) A.D)) := fun h ↦ Finset.mem_compl.1 hz (hg.layer h)
  have h : 1 * (C.grid (C.eM - 1 + n) (C.eM_sub_one_add_le ℓ.ord_le)).side ≤ dinf x z - 1 := distGE_enlargeSites_compl (C.grid (C.eM - 1 + n) (C.eM_sub_one_add_le ℓ.ord_le)) 1 _ x hxb z (Finset.mem_compl.2 hz')
  exact (one_mul _).symm.trans_le h

end CoreLean.WilsonLoop

end
