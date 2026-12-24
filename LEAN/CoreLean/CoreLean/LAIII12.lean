module

public import CoreLean.LAIII3
public import CoreLean.LAIII9

@[expose] public section

/-! # `prop:localised-action`(iii): the base points of the terms

BALABAN_CORE.tex, proof of `prop:localised-action`(iii): "The domain `X` contains at most `(M + 1)⁴#(X)` points `z`".

* `card_lat_points_le`: the points of the lattice of the spacing `a` in a union of cells of side `Ba` centred at the
  points of `C` are at most `#(C)(B + 1)⁴` (the points are the centres of the cubes of the grid of side `a`,
  `card_centres_in_cell`).
* `card_points_domain_le`: the points of `T^{(j)}` in a domain `X ∈ 𝐃_j` are at most `#(X)(M + 1)⁴`, `#(X)` the number of
  its cubes of `π_j` (`M = L^{m_M}`).
* `card_points_union_le`: the points of `T^{(j)}` in the union `Y` of cubes of `π_n`, `j ⩽ n`, are at most
  `#(Y)(ML^{n−j} + 1)⁴`. -/

open Set
open scoped Classical

noncomputable section

namespace CoreLean

open Lattices DomainGrid

/-- **The lattice points in a union of cells** (see the module documentation). -/
theorem card_lat_points_le {a p : ℝ} {N : ℕ} [NeZero N] (ha : 0 < a) (h : a * N = p) (F C : Finset (Tor p))
    (B : ℕ) (hF : ∀ z ∈ F, z ∈ Lat p a ∧ ∃ c ∈ C, z ∈ cell ((B : ℝ) * a) c) : F.card ≤ C.card * (B + 1) ^ 4 := by
  choose f hf using fun z : Tor p => fun (hz : z ∈ Lat p a) => exists_castP_centre (N := N) h hz
  set g : Tor p → (Fin 4 → ZMod N) := fun z => if hz : z ∈ Lat p a then f z hz else 0 with hg
  have hinj : Set.InjOn g F := fun z hz z' hz' e => by
    have h1 := (hF z hz).1
    have h2 := (hF z' hz').1
    simp only [hg, dif_pos h1, dif_pos h2] at e
    rw [← hf z h1, ← hf z' h2, e]
  have hmaps : ∀ z ∈ F, g z ∈ C.biUnion fun c => Finset.univ.filter fun k : Fin 4 → ZMod N =>
      centre a N k ∈ cell ((B : ℝ) * a) (castP h.symm c) := fun z hz => by
    obtain ⟨hzL, c, hc, hzc⟩ := hF z hz
    refine Finset.mem_biUnion.2 ⟨c, hc, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩⟩
    have e : castP h (centre a N (g z)) = z := by simp only [hg, dif_pos hzL]; exact hf z hzL
    rw [← castP_mem_cell_iff h, e]
    exact hzc
  refine (Finset.card_le_card_of_injOn g hmaps hinj).trans (Finset.card_biUnion_le.trans ?_)
  calc ∑ c ∈ C, (Finset.univ.filter fun k : Fin 4 → ZMod N =>
        centre a N k ∈ cell ((B : ℝ) * a) (castP h.symm c)).card
      ≤ ∑ _c ∈ C, (B + 1) ^ 4 := Finset.sum_le_sum fun c _ => card_centres_in_cell ha _
    _ = C.card * (B + 1) ^ 4 := by rw [Finset.sum_const, smul_eq_mul]

namespace RetainedUnit

open SeqDom SequenceAverages WalkFamilies

variable (S : SeqDom) (n mw : ℕ) (hmw' : mw ≤ (oldSeq S n).mM) (hC : WalkLocal.RetainedBaseCells (oldSeq S n) mw)

local notation "TT" => WalkFamilies.walkSeq S n mw hmw' hC

/-- The lattice of `T^{(j)}` as the centres of the grid of side `a_j`. -/
theorem sp_period {j : ℕ} (hjk : j ≤ S.k) :
    RetainedSmallField.gridSide S (S.L ^ 0) j * ((2 * S.L ^ (S.mT + S.k - (0 + j)) : ℕ) : ℝ) = ellT S.L S.mT := by
  rw [RetainedSmallField.ellT_eq_gridSide S (m := 0) (j := j) (by omega), mul_comm]

theorem gridSide_zero (j : ℕ) : RetainedSmallField.gridSide S (S.L ^ 0) j = sp S.L S.k j := by
  unfold RetainedSmallField.gridSide; simp

/-- **The points of `T^{(j)}` in a domain of `𝐃_j`** (see the module documentation). -/
theorem card_points_domain_le {j : ℕ} (hjk : j ≤ S.k) {X : Set (Tor (ellT S.L S.mT))}
    (hX : RetainedSmallField.IsLocDomain S j X) (Z : Finset (Tor (ellT S.L S.mT)))
    (hZ : ∀ z ∈ Z, z ∈ S.TL j ∧ z ∈ X) :
    Z.card ≤ (cubesIn (RetainedSmallField.scale_period S hjk) X).card * (S.L ^ S.mM + 1) ^ 4 := by
  have : NeZero (2 * S.L ^ (S.mT + S.k - (0 + j))) := ⟨by have := S.Lpos; positivity⟩
  have ha : 0 < RetainedSmallField.gridSide S (S.L ^ 0) j := RetainedSmallField.gridSide_pos S 0 j
  have hs : 0 < RetainedSmallField.gridSide S (S.L ^ S.mM) j := RetainedSmallField.gridSide_pos S S.mM j
  set C := (cubesIn (RetainedSmallField.scale_period S hjk) X).image
    (fun k => castP (RetainedSmallField.scale_period S hjk) (centre _ _ k)) with hCdef
  have hside : RetainedSmallField.gridSide S (S.L ^ S.mM) j =
      ((S.L ^ S.mM : ℕ) : ℝ) * RetainedSmallField.gridSide S (S.L ^ 0) j := by
    rw [gridSide_zero]; rfl
  obtain ⟨Cs, hCs, hXC, -⟩ := hX
  have hXsub : X ⊆ castP (RetainedSmallField.scale_period S hjk) '' cubes _ _
      (cubesIn (RetainedSmallField.scale_period S hjk) X) := by
    rw [hXC]; exact union_sub_castP_cubes (RetainedSmallField.scale_period S hjk) hCs
  refine (card_lat_points_le ha (sp_period S hjk) Z C (S.L ^ S.mM) fun z hz => ⟨?_, ?_⟩).trans
    (Nat.mul_le_mul_right _ Finset.card_image_le)
  · rw [gridSide_zero]; exact (hZ z hz).1
  · obtain ⟨w, hw, hwz⟩ := hXsub (hZ z hz).2
    obtain ⟨k, hk, hwk⟩ := mem_iUnion₂.1 hw
    refine ⟨_, Finset.mem_image_of_mem _ hk, ?_⟩
    rw [← hside, ← castP_image_cube, ← hwz]
    exact mem_image_of_mem _ hwk

/-- **The points of `T^{(j)}` in a union of cubes of `π_n`** (see the module documentation). -/
theorem card_points_union_le {j : ℕ} (hjn : j ≤ n) (hnk : n ≤ S.k) (Y : Finset (Tor (ellT (TT).L (TT).mT)))
    (Z : Finset (Tor (ellT S.L S.mT))) (hZ : ∀ z ∈ Z, z ∈ S.TL j ∧ z ∈ centreYc S n mw hmw' hC Y) :
    Z.card ≤ Y.card * (S.L ^ S.mM * S.L ^ (n - j) + 1) ^ 4 := by
  have hjk : j ≤ S.k := le_trans hjn hnk
  have : NeZero (2 * S.L ^ (S.mT + S.k - (0 + j))) := ⟨by have := S.Lpos; positivity⟩
  have ha : 0 < RetainedSmallField.gridSide S (S.L ^ 0) j := RetainedSmallField.gridSide_pos S 0 j
  have hside : RetainedSmallField.gridSide S (S.L ^ S.mM) n =
      ((S.L ^ S.mM * S.L ^ (n - j) : ℕ) : ℝ) * RetainedSmallField.gridSide S (S.L ^ 0) j := by
    rw [GridMaps.gridSide_eq_piSide (S := S), GridMaps.gridSide_eq_piSide (S := S), WalkFamilies.piSide_eq (S := S),
      WalkFamilies.piSide_eq (S := S)]
    have e : S.mM + n = S.mM + (n - j) + (0 + j) := by omega
    rw [e, pow_add, pow_add]
    push_cast
    ring
  refine card_lat_points_le ha (sp_period S hjk) Z Y (S.L ^ S.mM * S.L ^ (n - j)) fun z hz => ⟨?_, ?_⟩
  · rw [gridSide_zero]; exact (hZ z hz).1
  · obtain ⟨c, hc, hzc⟩ := mem_iUnion₂.1 (hZ z hz).2
    refine ⟨c, hc, ?_⟩
    rw [← hside]
    exact hzc

end RetainedUnit

end CoreLean
