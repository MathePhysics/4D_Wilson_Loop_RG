module

public import CoreLean.LACritQuad
public import CoreLean.PairTerms10

@[expose] public section

/-! # `lem:pair-terms`(iii): the sets `X_c` under a grid map

BALABAN_CORE.tex, proof of `lem:pair-terms`(iii): "Let `c` be a positive bond with `X_c = X` […]. The ball of the
radius `Ma_n` about the lift of `c₋` in `X̃` is connected and lies in this preimage, so that it lies in `X̃`; its translate
by `v` is the ball about the lift of `τ(c₋)`, […] and the cubes of the preimage of `π'_{n+1}` which meet it are the
translates of those of the preimage of `π_{n+1}` which meet the first ball, `v` being a multiple of `Ma_{n+1}`. Hence
`X'_{τ(c)} = τ(X_c) = τ(X)`."

We argue with the fine sites. Two fine sites lie in a common cell of `π_{n+1}` (`SameCell`) iff the second lies within
`h` of a lattice point `y + u` with `|u|_∞ ≤ h`, the side being `(2h + 1)a₀` (`sameCell_iff_ofs`); the grid map keeps the
lattice points at a given offset from a site of its set (`WGrid.ofs_lat_iff_site`, as `ofs_lat_iff` does for the sites
of the cubes) and the distances of offsets (`dinf_ofs_ofs`), so that `y` and `y + w` lie in a common cell iff `τ(y)` and
`τ(y) + w` do (`WGrid.sameCell_ofs_map`). A fine site `z` lies in `X_c`, for `c₋` at the fine site `x₀`, iff it lies in a
common cell with a fine site `x₀ + v`, `|v|_∞ ≤ R = Ma_n/a₀` (`mem_Xc_iff`): a cell of `X_c` has its centre within
`h + R` of `x₀`, and the point of the offset of the centre clamped to `[-R, R]` lies in it. Two unions of cells with the
same fine sites agree (`cellUnion_eq_of_fine`). Hence, for `x₀ ∈ X̂`, `X_{x₀} = X` iff `X'_{τ(x₀)} = X'`
(`WGrid.Xc_map_iff`): in either case the fine sites of the ball of the radius `R` about `x₀` lie in `X̂`, and the fine
sites of `X_{x₀}` and `X'_{τ(x₀)}` correspond.
* `SameCell`, `sameCell_iff_ofs`, `dinf_ofs_ofs`, `mem_Xc_iff`, `cellUnion_eq_of_fine`, `WGrid.ofs_lat_iff_site`,
  `WGrid.sameCell_ofs_map`, `WGrid.Xc_map_iff`. -/

open Set
open scoped Classical

noncomputable section

namespace CoreLean
namespace PairTerms

open Lattices SeqDom SequenceAverages WalkLocal WalkFamilies LatticePaths GridMaps RetainedSmallField

section Gen

variable {S : SeqDom} {m n : ℕ}

local notation "Torus" => Tor (ellT S.L S.mT)

/-- **Two fine sites lie in a common cell** of the side `piSide m n`. -/
def SameCell (S : SeqDom) (m n : ℕ) (y z : Site (SequenceAverages.N0 S)) : Prop :=
  ∃ d ∈ Lat (ellT S.L S.mT) (piSide (S := S) m n),
    S.ef y ∈ cell (piSide (S := S) m n) d ∧ S.ef z ∈ cell (piSide (S := S) m n) d

/-- **Two fine sites lie in a common cell iff the second lies within `h` of a lattice point at an offset `|u|_∞ ≤ h`
from the first.** -/
lemma sameCell_iff_ofs (y z : Site (SequenceAverages.N0 S)) :
    SameCell S m n y z ↔ ∃ u : Fin 4 → ℤ, (∀ i, |u i| ≤ (Blocks.half S.L (m + n) : ℤ)) ∧
      S.ef (ofs y u) ∈ Lat (ellT S.L S.mT) (piSide (S := S) m n) ∧
      Blocks.dinf z (ofs y u) ≤ Blocks.half S.L (m + n) := by
  constructor
  · rintro ⟨d, hd, hy, hz⟩
    have hy' := (mem_cell_iff_dinf hd y).1 hy
    have hz' := (mem_cell_iff_dinf hd z).1 hz
    have he : ofs y (fun i => (crd S 0 d i - y i).valMinAbs) = crd S 0 d := (ofs_vma y _).symm
    refine ⟨fun i => (crd S 0 d i - y i).valMinAbs, fun i => ?_, ?_, ?_⟩
    · have h1 : Blocks.cd (crd S 0 d i - y i) ≤ Blocks.dinf (crd S 0 d) y := Blocks.cd_le_dinf _ _ i
      have h2 : ((Blocks.cd (crd S 0 d i - y i) : ℕ) : ℤ) = |(crd S 0 d i - y i).valMinAbs| := Int.natCast_natAbs _
      rw [Blocks.dinf_comm] at h1
      have h3 : ((Blocks.cd (crd S 0 d i - y i) : ℕ) : ℤ) ≤ (Blocks.half S.L (m + n) : ℤ) := by
        exact_mod_cast h1.trans hy'
      rw [← h2]; exact h3
    · rw [he, latPt_spec S hd]; exact hd
    · rw [he]; exact hz'
  · rintro ⟨u, hu, hl, hz⟩
    refine ⟨S.ef (ofs y u), hl, (mem_cell_iff_dinf hl y).2 ?_, (mem_cell_iff_dinf hl z).2 ?_⟩
    · rw [crd_ef0, Blocks.dinf_comm]
      exact dinf_ofs_le y (r := Blocks.half S.L (m + n)) hu
    · rw [crd_ef0]; exact hz

/-- A fine site lies in a common cell with itself. -/
lemma sameCell_refl (hmn : m + n ≤ S.mT + S.k) (y : Site (SequenceAverages.N0 S)) : SameCell S m n y y := by
  refine ⟨GridMaps.gpt S m n y, GridMaps.gpt_mem_lat y, ?_, ?_⟩ <;> exact GridMaps.mem_cell_gpt y

/-- Two fine sites in a common cell are within `2h`. -/
lemma dinf_le_of_sameCell {y z : Site (SequenceAverages.N0 S)} (h : SameCell S m n y z) :
    Blocks.dinf z y ≤ 2 * Blocks.half S.L (m + n) := by
  obtain ⟨d, hd, hy, hz⟩ := h
  have hy' := (mem_cell_iff_dinf hd y).1 hy
  have hz' := (mem_cell_iff_dinf hd z).1 hz
  have := Blocks.dinf_triangle z (crd S 0 d) y
  rw [Blocks.dinf_comm (crd S 0 d) y] at this
  omega

/-- **The distance of two offsets of a site** depends on the offsets only, when their difference is small. -/
lemma dinf_ofs_ofs {N₁ N₂ : ℕ} [NeZero N₁] [NeZero N₂] (σ : Equiv.Perm (Fin 4)) (p : Site N₁) (p' : Site N₂) (w u : Fin 4 → ℤ)
    (h : ∀ i, 2 * |(w - u) i| < (N₁ : ℤ)) (h' : ∀ i, 2 * |(w - u) i| < (N₂ : ℤ)) :
    Blocks.dinf (ofs p' (w ∘ σ.symm)) (ofs p' (u ∘ σ.symm)) = Blocks.dinf (ofs p w) (ofs p u) := by
  have e1 : ofs p w = ofs (ofs p u) (w - u) := by rw [LatticePaths.ofs_ofs, add_sub_cancel]
  have e2 : ofs p' (w ∘ σ.symm) = ofs (ofs p' (u ∘ σ.symm)) ((w - u) ∘ σ.symm) := by
    rw [LatticePaths.ofs_ofs]
    exact congrArg (ofs p') (funext fun i => (add_sub_cancel (u (σ.symm i)) (w (σ.symm i))).symm)
  rw [e1, e2]
  unfold Blocks.dinf
  conv_lhs => rw [← Finset.map_univ_equiv σ, Finset.sup_map]
  refine Finset.sup_congr rfl fun ν _ => ?_
  show Blocks.cd (ofs (ofs p' (u ∘ σ.symm)) ((w - u) ∘ σ.symm) (σ ν) - ofs p' (u ∘ σ.symm) (σ ν)) = _
  unfold Blocks.cd
  rw [vma_ofs_sub _ ((w - u) ∘ σ.symm) (fun i => h' _) (σ ν), vma_ofs_sub _ _ h ν]
  exact congrArg (fun i => ((w - u) i).natAbs) (σ.symm_apply_apply ν)

/-- The side of the cubes of `π_{n+1}` in the cells of the walk sequence: `Ma_{n+1} = piSide (m_M + 1) n`. -/
lemma gridSide_succ_eq (n : ℕ) : gridSide S (S.L ^ S.mM) (n + 1) = piSide (S := S) (S.mM + 1) n := by
  show ((S.L ^ S.mM : ℕ) : ℝ) * sp S.L S.k (n + 1) = ((S.L ^ (S.mM + 1) : ℕ) : ℝ) * sp S.L S.k n
  unfold sp
  push_cast
  ring

/-- The radius `Ma_n` of `X_c` in the unit `a₀`. -/
lemma gridSide_eq_a0 (n : ℕ) : gridSide S (S.L ^ S.mM) n = ((S.L ^ (S.mM + n) : ℕ) : ℝ) * SequenceAverages.a0 S := by
  show ((S.L ^ S.mM : ℕ) : ℝ) * sp S.L S.k n = _
  unfold sp
  push_cast
  rw [pow_add, mul_assoc]

/-- **The fine sites of `X_c`**: for `c₋` at the fine site `x₀`, a fine site `z` lies in `X_c` iff it lies in a common
cell of `π_{n+1}` with a fine site `x₀ + v`, `|v|_∞ ≤ Ma_n/a₀`. -/
theorem mem_Xc_iff (x₀ z : Site (SequenceAverages.N0 S)) :
    S.ef z ∈ Xc S n (S.ef x₀) ↔ ∃ v : Fin 4 → ℤ, (∀ i, |v i| ≤ ((S.L ^ (S.mM + n) : ℕ) : ℤ)) ∧
      SameCell S (S.mM + 1) n (ofs x₀ v) z := by
  have ha : 0 < SequenceAverages.a0 S := CoreLean.SequenceAverages.a0_pos S
  have hs := gridSide_succ_eq (S := S) n
  have hr := gridSide_eq_a0 (S := S) n
  constructor
  · intro hz
    obtain ⟨d, ⟨hd, p, hp, hpx⟩, hzd⟩ := Set.mem_iUnion₂.1 hz
    rw [hs] at hd hp hzd
    -- the centre lies within `h + R` of `x₀`
    have hK : Blocks.dinf (crd S 0 d) x₀ ≤ Blocks.half S.L (S.mM + 1 + n) + S.L ^ (S.mM + n) := by
      have h1 : ‖S.ef (crd S 0 d) - S.ef x₀‖ ≤ ‖S.ef (crd S 0 d) - p‖ + ‖p - S.ef x₀‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
      rw [norm_ef_sub, latPt_spec S hd] at h1
      have e1 : ‖d - p‖ = ‖p - d‖ := norm_sub_rev _ _
      have e2 : ‖p - S.ef x₀‖ = dist p (S.ef x₀) := (dist_eq_norm _ _).symm
      rw [e1, e2] at h1
      have h2 := mem_cell.1 hp
      rw [half_side_eq] at h2
      rw [hr] at hpx
      have h3 : (Blocks.dinf (crd S 0 d) x₀ : ℝ) * SequenceAverages.a0 S <
          ((Blocks.half S.L (S.mM + 1 + n) : ℝ) + (S.L ^ (S.mM + n) : ℕ) + 1) * SequenceAverages.a0 S := by
        linarith only [h1, h2, hpx, ha]
      have h4 := lt_of_mul_lt_mul_right h3 ha.le
      have h5 : Blocks.dinf (crd S 0 d) x₀ < Blocks.half S.L (S.mM + 1 + n) + S.L ^ (S.mM + n) + 1 := by
        exact_mod_cast h4
      omega
    -- the offset of the centre, clamped to `[-R, R]`
    obtain ⟨R, hR⟩ : ∃ R : ℤ, R = ((S.L ^ (S.mM + n) : ℕ) : ℤ) := ⟨_, rfl⟩
    have hR0 : 0 ≤ R := by rw [hR]; positivity
    obtain ⟨u, hu⟩ : ∃ u : Fin 4 → ℤ, u = fun i => (crd S 0 d i - x₀ i).valMinAbs := ⟨_, rfl⟩
    have he : ofs x₀ u = crd S 0 d := by rw [hu]; exact (ofs_vma x₀ _).symm
    have hub : ∀ i, |u i| ≤ (Blocks.half S.L (S.mM + 1 + n) : ℤ) + R := fun i => by
      have h1 : Blocks.cd (crd S 0 d i - x₀ i) ≤ Blocks.dinf (crd S 0 d) x₀ := Blocks.cd_le_dinf _ _ i
      have h2 : ((Blocks.cd (crd S 0 d i - x₀ i) : ℕ) : ℤ) = |u i| := by rw [hu]; exact Int.natCast_natAbs _
      have h3 : ((Blocks.cd (crd S 0 d i - x₀ i) : ℕ) : ℤ) ≤
          ((Blocks.half S.L (S.mM + 1 + n) + S.L ^ (S.mM + n) : ℕ) : ℤ) := by exact_mod_cast h1.trans hK
      rw [← h2, hR]; push_cast at h3 ⊢; exact h3
    refine ⟨fun i => max (-R) (min R (u i)), fun i => ?_, d, hd, (mem_cell_iff_dinf hd _).2 ?_, hzd⟩
    · rw [← hR, abs_le]; constructor
      · exact le_max_left _ _
      · exact max_le (by linarith only [hR0]) (min_le_left _ _)
    · rw [← he, Blocks.dinf_comm]
      have e : ofs x₀ u = ofs (ofs x₀ fun i => max (-R) (min R (u i))) (u - fun i => max (-R) (min R (u i))) := by
        rw [LatticePaths.ofs_ofs, add_sub_cancel]
      rw [e]
      refine dinf_ofs_le _ (r := Blocks.half S.L (S.mM + 1 + n)) fun i => ?_
      have h1 := abs_le.1 (hub i)
      rw [Pi.sub_apply, abs_le]
      constructor
      · rcases le_total (u i) R with h | h
        · rw [min_eq_right h]
          rcases le_total (-R) (u i) with h' | h'
          · rw [max_eq_right h']; linarith only
          · rw [max_eq_left h']; linarith only [h1.1]
        · rw [min_eq_left h, max_eq_right (by linarith only [hR0])]; linarith only [h]
      · rcases le_total (u i) R with h | h
        · rw [min_eq_right h]
          rcases le_total (-R) (u i) with h' | h'
          · rw [max_eq_right h']; linarith only
          · rw [max_eq_left h']; linarith only [h']
        · rw [min_eq_left h, max_eq_right (by linarith only [hR0])]; linarith only [h1.2]
  · rintro ⟨v, hv, d, hd, hy, hz⟩
    refine Set.mem_iUnion₂.2 ⟨d, ⟨by rw [hs]; exact hd, S.ef (ofs x₀ v), by rw [hs]; exact hy, ?_⟩, by rw [hs]; exact hz⟩
    rw [dist_eq_norm, norm_ef_sub, hr]
    have h1 : Blocks.dinf (ofs x₀ v) x₀ ≤ S.L ^ (S.mM + n) := dinf_ofs_le x₀ hv
    have h2 : (Blocks.dinf (ofs x₀ v) x₀ : ℝ) ≤ ((S.L ^ (S.mM + n) : ℕ) : ℝ) := by exact_mod_cast h1
    exact mul_le_mul_of_nonneg_right h2 ha.le

/-- **`X_c` as the union of its cells**, of the side `Ma_{n+1} = piSide (m_M + 1) n`. -/
lemma Xc_eq_union (x : Torus) : Xc S n x = ⋃ c ∈ nearCentres (ellT S.L S.mT) (piSide (S := S) (S.mM + 1) n)
    (gridSide S (S.L ^ S.mM) n) x, cell (piSide (S := S) (S.mM + 1) n) c := by
  unfold Xc cubesOf
  rw [gridSide_succ_eq]

/-- **Two unions of cells with the same fine sites agree.** -/
lemma cellUnion_eq_of_fine (hmn : m + n ≤ S.mT + S.k) {C C' : Set Torus}
    (hC : ∀ c ∈ C, c ∈ Lat (ellT S.L S.mT) (piSide (S := S) m n))
    (hC' : ∀ c ∈ C', c ∈ Lat (ellT S.L S.mT) (piSide (S := S) m n))
    (h : S.ef ⁻¹' (⋃ c ∈ C, cell (piSide (S := S) m n) c) = S.ef ⁻¹' (⋃ c ∈ C', cell (piSide (S := S) m n) c)) :
    (⋃ c ∈ C, cell (piSide (S := S) m n) c) = ⋃ c ∈ C', cell (piSide (S := S) m n) c := by
  have key : ∀ {A B : Set Torus}, (∀ c ∈ A, c ∈ Lat (ellT S.L S.mT) (piSide (S := S) m n)) →
      (∀ c ∈ B, c ∈ Lat (ellT S.L S.mT) (piSide (S := S) m n)) →
      S.ef ⁻¹' (⋃ c ∈ A, cell (piSide (S := S) m n) c) ⊆ S.ef ⁻¹' (⋃ c ∈ B, cell (piSide (S := S) m n) c) →
      (⋃ c ∈ A, cell (piSide (S := S) m n) c) ⊆ ⋃ c ∈ B, cell (piSide (S := S) m n) c := by
    intro A B hA hB hAB p hp
    obtain ⟨c, hc, hpc⟩ := Set.mem_iUnion₂.1 hp
    have hself : S.ef (crd S 0 c) ∈ cell (piSide (S := S) m n) c := by
      rw [latPt_spec S (hA c hc), mem_cell, sub_self, norm_zero]
      exact (div_pos (piSide_pos m n) two_pos).le
    have hin : crd S 0 c ∈ S.ef ⁻¹' (⋃ c ∈ B, cell (piSide (S := S) m n) c) :=
      hAB (Set.mem_iUnion₂.2 ⟨c, hc, hself⟩)
    obtain ⟨c', hc', hcc'⟩ := Set.mem_iUnion₂.1 hin
    rw [cell_unique hmn (hA c hc) (hB c' hc') hself hcc'] at hpc
    exact Set.mem_iUnion₂.2 ⟨c', hc', hpc⟩
  exact Set.Subset.antisymm (key hC hC' h.subset) (key hC' hC h.symm.subset)

end Gen

namespace WGrid

variable (G : WGrid) {m : ℕ}

/-- **A lattice point at the offset `u` from a site `x` of `X`** corresponds to the point at the offset `u` from `τ(x)`
(the statement `ofs_lat_iff` for an arbitrary site of `X` in the place of the site of a cube). -/
lemma ofs_lat_iff_site {n' : ℕ} (hv : G.τ.isId = false → ∀ μ, ((G.S.L ^ (m + n') : ℕ) : ℤ) ∣ G.τ.v μ)
    (hdN : G.S.L ^ (m + n') ∣ SequenceAverages.N0 G.T) (hdN' : G.S.L ^ (m + n') ∣ SequenceAverages.N0 G.T')
    {x : Site (SequenceAverages.N0 G.T)} (hx : x ∈ G.X) (u : Fin 4 → ℤ) :
    G.T'.ef (ofs (G.τ.map x) (u ∘ G.τ.σ.symm)) ∈ Lat (ellT G.T'.L G.T'.mT) (piSide (S := G.T') m n') ↔
      G.T.ef (ofs x u) ∈ Lat (ellT G.T.L G.T.mT) (piSide (S := G.T) m n') := by
  have key : ∀ μ, Blocks.IsMul (G.S.L ^ (m + n')) (ofs (G.τ.map x) (u ∘ G.τ.σ.symm) (G.τ.σ μ)) ↔
      Blocks.IsMul (G.S.L ^ (m + n')) (ofs x u μ) := by
    intro μ
    have e : ofs (G.τ.map x) (u ∘ G.τ.σ.symm) (G.τ.σ μ) = G.τ.map x (G.τ.σ μ) + ((u μ : ℤ) : ZMod _) :=
      congrArg (fun i => G.τ.map x (G.τ.σ μ) + ((u i : ℤ) : ZMod _)) (G.τ.σ.symm_apply_apply μ)
    rw [isMul_iff_dvd hdN', isMul_iff_dvd hdN, e]
    have h1 := val_add_intCast_modEq hdN' (G.τ.map x (G.τ.σ μ)) (u μ)
    have h2 := val_add_intCast_modEq hdN (x μ) (u μ)
    have h3 := G.τ.val_modEq' hv hdN hdN' hx μ
    exact Int.ModEq.dvd_iff (h1.trans ((h3.add_right _).trans h2.symm))
  have hL' : G.T'.L = G.S.L := G.hL
  constructor
  · intro h
    have hin := inLat_of_mem_lat G.T' h
    refine mem_lat_of_inLat G.T fun μ => (key μ).1 ?_
    have := hin (G.τ.σ μ)
    rw [hL'] at this
    exact this
  · intro h
    have hin := inLat_of_mem_lat G.T h
    refine mem_lat_of_inLat G.T' fun μ' => ?_
    obtain ⟨μ, rfl⟩ := G.τ.σ.surjective μ'
    rw [hL']
    exact (key μ).2 (hin μ)

/-- **A site of `X` and its offset by `w` lie in a common cell iff their images do**, for small offsets. -/
lemma sameCell_ofs_map (hmn : m + G.n ≤ G.T.mT + G.T.k) (hmn' : m + G.n ≤ G.T'.mT + G.T'.k)
    (hv : G.τ.isId = false → ∀ μ, ((G.S.L ^ (m + G.n) : ℕ) : ℤ) ∣ G.τ.v μ)
    (hN : 6 * G.S.L ^ (m + G.n) ≤ SequenceAverages.N0 G.T) (hN' : 6 * G.S.L ^ (m + G.n) ≤ SequenceAverages.N0 G.T')
    {x : Site (SequenceAverages.N0 G.T)} (hx : x ∈ G.X) (w : Fin 4 → ℤ)
    (hw : ∀ i, |w i| ≤ 2 * (Blocks.half G.S.L (m + G.n) : ℤ)) :
    SameCell G.T' m G.n (G.τ.map x) (ofs (G.τ.map x) (w ∘ G.τ.σ.symm)) ↔ SameCell G.T m G.n x (ofs x w) := by
  have hdN := G.dvd_N0 hmn
  have hdN' := G.dvd_N0' hmn'
  have hh : 2 * Blocks.half G.S.L (m + G.n) + 1 = G.S.L ^ (m + G.n) := Blocks.two_half_add_one G.S.L_odd _
  have hhT : Blocks.half G.T'.L (m + G.n) = Blocks.half G.S.L (m + G.n) := by
    rw [show G.T'.L = G.S.L from G.hL]
  have hsm : ∀ u : Fin 4 → ℤ, (∀ i, |u i| ≤ (Blocks.half G.S.L (m + G.n) : ℤ)) →
      (∀ i, 2 * |(w - u) i| < (SequenceAverages.N0 G.T : ℤ)) ∧
        (∀ i, 2 * |(w - u) i| < (SequenceAverages.N0 G.T' : ℤ)) := fun u hu => by
    have hN6 : ((6 * G.S.L ^ (m + G.n) : ℕ) : ℤ) ≤ (SequenceAverages.N0 G.T : ℤ) := by exact_mod_cast hN
    have hN6' : ((6 * G.S.L ^ (m + G.n) : ℕ) : ℤ) ≤ (SequenceAverages.N0 G.T' : ℤ) := by exact_mod_cast hN'
    have hhz : ((2 * Blocks.half G.S.L (m + G.n) + 1 : ℕ) : ℤ) = ((G.S.L ^ (m + G.n) : ℕ) : ℤ) := by rw [hh]
    push_cast at hN6 hN6' hhz
    refine ⟨fun i => ?_, fun i => ?_⟩ <;>
    · have h1 := abs_sub (w i) (u i)
      have h2 := hw i
      have h3 := hu i
      rw [Pi.sub_apply]
      omega
  rw [sameCell_iff_ofs, sameCell_iff_ofs, hhT]
  refine (Equiv.arrowCongr G.τ.σ (Equiv.refl ℤ)).exists_congr_right.symm.trans (exists_congr fun u => ?_)
  show (∀ i, |u (G.τ.σ.symm i)| ≤ (Blocks.half G.S.L (m + G.n) : ℤ)) ∧
    G.T'.ef (ofs (G.τ.map x) (u ∘ G.τ.σ.symm)) ∈ Lat (ellT G.T'.L G.T'.mT) (piSide (S := G.T') m G.n) ∧
    Blocks.dinf (ofs (G.τ.map x) (w ∘ G.τ.σ.symm)) (ofs (G.τ.map x) (u ∘ G.τ.σ.symm)) ≤ Blocks.half G.S.L (m + G.n) ↔ _
  refine (and_congr_left' (G.τ.σ.symm.surjective.forall
    (p := fun i => |u i| ≤ (Blocks.half G.S.L (m + G.n) : ℤ))).symm).trans (and_congr_right fun hu => ?_)
  rw [WGrid.ofs_lat_iff_site G hv hdN hdN' hx u]
  refine and_congr_right fun _ => ?_
  rw [dinf_ofs_ofs G.τ.σ x (G.τ.map x) w u (hsm u hu).1 (hsm u hu).2]
  rfl

omit G in
/-- Every offset is a permuted offset. -/
lemma exists_comp_symm (σ : Equiv.Perm (Fin 4)) (v' : Fin 4 → ℤ) : ∃ v : Fin 4 → ℤ, v' = v ∘ σ.symm :=
  ⟨v' ∘ σ, by rw [Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id]⟩

omit G in
/-- A bound of a permuted offset is a bound of the offset. -/
lemma bound_of_comp_symm (σ : Equiv.Perm (Fin 4)) {v : Fin 4 → ℤ} {r : ℤ} (h : ∀ i, |(v ∘ σ.symm) i| ≤ r) (i : Fin 4) :
    |v i| ≤ r := by
  have := h (σ i)
  rwa [Function.comp_apply, Equiv.symm_apply_apply] at this

/-- **`X_{x₀} = X` iff `X'_{τ(x₀)} = X'`**, for a fine site `x₀` of `X`, `X` and `X'` unions of cells of `π_{n+1}` whose
fine sites correspond (`X` the set of the grid map), the two settings having the same `M` (see the module
documentation). -/
theorem Xc_map_iff (hMM : G.S'.mM = G.S.mM) (hmn : G.S.mM + 1 + G.n ≤ G.T.mT + G.T.k)
    (hmn' : G.S.mM + 1 + G.n ≤ G.T'.mT + G.T'.k)
    (hv : G.τ.isId = false → ∀ μ, ((G.S.L ^ (G.S.mM + 1 + G.n) : ℕ) : ℤ) ∣ G.τ.v μ)
    (hN : 6 * G.S.L ^ (G.S.mM + 1 + G.n) ≤ SequenceAverages.N0 G.T)
    (hN' : 6 * G.S.L ^ (G.S.mM + 1 + G.n) ≤ SequenceAverages.N0 G.T')
    {C : Set (Tor (ellT G.T.L G.T.mT))}
    (hCL : ∀ c ∈ C, c ∈ Lat (ellT G.T.L G.T.mT) (piSide (S := G.T) (G.S.mM + 1) G.n))
    (hXX : G.X = G.T.ef ⁻¹' ⋃ c ∈ C, cell (piSide (S := G.T) (G.S.mM + 1) G.n) c)
    {C' : Set (Tor (ellT G.T'.L G.T'.mT))}
    (hC'L : ∀ c' ∈ C', c' ∈ Lat (ellT G.T'.L G.T'.mT) (piSide (S := G.T') (G.S.mM + 1) G.n))
    (hX' : G.τ.map '' G.X = G.T'.ef ⁻¹' ⋃ c' ∈ C', cell (piSide (S := G.T') (G.S.mM + 1) G.n) c')
    {x₀ : Site (SequenceAverages.N0 G.T)} (hx₀ : x₀ ∈ G.X) :
    Xc G.S' G.n (G.S'.ef (G.τ.map x₀)) = (⋃ c' ∈ C', cell (piSide (S := G.T') (G.S.mM + 1) G.n) c') ↔
      Xc G.S G.n (G.S.ef x₀) = ⋃ c ∈ C, cell (piSide (S := G.T) (G.S.mM + 1) G.n) c := by
  have hh : 2 * Blocks.half G.S.L (G.S.mM + 1 + G.n) + 1 = G.S.L ^ (G.S.mM + 1 + G.n) :=
    Blocks.two_half_add_one G.S.L_odd _
  have hRle : G.S.L ^ (G.S.mM + G.n) ≤ G.S.L ^ (G.S.mM + 1 + G.n) := Nat.pow_le_pow_right G.S.Lpos (by omega)
  have hN6 : ((6 * G.S.L ^ (G.S.mM + 1 + G.n) : ℕ) : ℤ) ≤ (SequenceAverages.N0 G.T : ℤ) := by exact_mod_cast hN
  have hN6' : ((6 * G.S.L ^ (G.S.mM + 1 + G.n) : ℕ) : ℤ) ≤ (SequenceAverages.N0 G.T' : ℤ) := by exact_mod_cast hN'
  have hRz : ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ) ≤ ((G.S.L ^ (G.S.mM + 1 + G.n) : ℕ) : ℤ) := by exact_mod_cast hRle
  have hhz : ((2 * Blocks.half G.S.L (G.S.mM + 1 + G.n) + 1 : ℕ) : ℤ) = ((G.S.L ^ (G.S.mM + 1 + G.n) : ℕ) : ℤ) := by
    rw [hh]
  push_cast at hN6 hN6' hRz hhz
  -- the offsets of the ball and of a cell are small compared with both tori
  have hsmR : ∀ v : Fin 4 → ℤ, (∀ i, |v i| ≤ ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ)) →
      (∀ i, 2 * |v i| < (SequenceAverages.N0 G.T : ℤ)) ∧ (∀ i, 2 * |v i| < (SequenceAverages.N0 G.T' : ℤ)) :=
    fun v hvb => ⟨fun i => by have := hvb i; push_cast at this; omega, fun i => by have := hvb i; push_cast at this; omega⟩
  have hsmK : ∀ w : Fin 4 → ℤ, (∀ i, |w i| ≤ 2 * (Blocks.half G.S.L (G.S.mM + 1 + G.n) : ℤ)) →
      (∀ i, 2 * |w i| < (SequenceAverages.N0 G.T : ℤ)) ∧ (∀ i, 2 * |w i| < (SequenceAverages.N0 G.T' : ℤ)) :=
    fun w hw => ⟨fun i => by have := hw i; omega, fun i => by have := hw i; omega⟩
  -- the offset of a site in a common cell with `y` is at most `2h`
  have hoff : ∀ {N₀ : ℕ} [NeZero N₀] (y z : Site N₀),
      Blocks.dinf z y ≤ 2 * Blocks.half G.S.L (G.S.mM + 1 + G.n) →
      ∀ i, |(fun i => (z i - y i).valMinAbs) i| ≤ 2 * (Blocks.half G.S.L (G.S.mM + 1 + G.n) : ℤ) := by
    intro N₀ _ y z hd i
    have h1 : Blocks.cd (z i - y i) ≤ Blocks.dinf z y := Blocks.cd_le_dinf z y i
    have h2 : ((Blocks.cd (z i - y i) : ℕ) : ℤ) = |(z i - y i).valMinAbs| := Int.natCast_natAbs _
    have h3 : ((Blocks.cd (z i - y i) : ℕ) : ℤ) ≤ ((2 * Blocks.half G.S.L (G.S.mM + 1 + G.n) : ℕ) : ℤ) := by
      exact_mod_cast h1.trans hd
    rw [← h2]; push_cast at h3; exact h3
  have hhalf' : Blocks.half G.T'.L (G.S.mM + 1 + G.n) = Blocks.half G.S.L (G.S.mM + 1 + G.n) := by
    rw [show G.T'.L = G.S.L from G.hL]
  -- the fine sites of `X_x` and of `X'_{x'}`
  have hF : ∀ x z : Site (SequenceAverages.N0 G.T), G.S.ef z ∈ Xc G.S G.n (G.S.ef x) ↔
      ∃ v : Fin 4 → ℤ, (∀ i, |v i| ≤ ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ)) ∧
        SameCell G.T (G.S.mM + 1) G.n (ofs x v) z := fun x z => mem_Xc_iff (S := G.S) x z
  have hF' : ∀ x z : Site (SequenceAverages.N0 G.T'), G.S'.ef z ∈ Xc G.S' G.n (G.S'.ef x) ↔
      ∃ v : Fin 4 → ℤ, (∀ i, |v i| ≤ ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ)) ∧
        SameCell G.T' (G.S.mM + 1) G.n (ofs x v) z := fun x z => by
    rw [mem_Xc_iff (S := G.S') x z, show G.S'.L ^ (G.S'.mM + G.n) = G.S.L ^ (G.S.mM + G.n) by rw [G.hL, hMM]]
    rw [hMM]
    rfl
  have hU : Xc G.S G.n (G.S.ef x₀) = ⋃ c ∈ nearCentres (ellT G.T.L G.T.mT) (piSide (S := G.T) (G.S.mM + 1) G.n)
      (gridSide G.S (G.S.L ^ G.S.mM) G.n) (G.S.ef x₀), cell (piSide (S := G.T) (G.S.mM + 1) G.n) c :=
    Xc_eq_union (S := G.S) _
  have hU' : Xc G.S' G.n (G.S'.ef (G.τ.map x₀)) = ⋃ c ∈ nearCentres (ellT G.T'.L G.T'.mT)
      (piSide (S := G.T') (G.S.mM + 1) G.n) (gridSide G.S' (G.S'.L ^ G.S'.mM) G.n) (G.S'.ef (G.τ.map x₀)),
      cell (piSide (S := G.T') (G.S.mM + 1) G.n) c := by
    rw [Xc_eq_union (S := G.S'), hMM]
    rfl
  have hXmem : ∀ z, z ∈ G.X ↔ G.T.ef z ∈ ⋃ c ∈ C, cell (piSide (S := G.T) (G.S.mM + 1) G.n) c := fun z => by
    rw [hXX]; rfl
  have hXmem' : ∀ z', z' ∈ G.τ.map '' G.X ↔
      G.T'.ef z' ∈ ⋃ c' ∈ C', cell (piSide (S := G.T') (G.S.mM + 1) G.n) c' := fun z' => by
    rw [hX']; rfl
  constructor
  · -- `X'_{τ(x₀)} = X'` gives `X_{x₀} = X`
    intro h'
    have hball : ∀ v : Fin 4 → ℤ, (∀ i, |v i| ≤ ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ)) → ofs x₀ v ∈ G.X := by
      intro v hvb
      have h1 : G.S'.ef (ofs (G.τ.map x₀) (v ∘ G.τ.σ.symm)) ∈ Xc G.S' G.n (G.S'.ef (G.τ.map x₀)) :=
        (hF' _ _).2 ⟨v ∘ G.τ.σ.symm, fun i => hvb _, sameCell_refl hmn' _⟩
      rw [h'] at h1
      have h2 := (hXmem' _).2 h1
      exact (G.τ.ofs_mem_image_iff subset_rfl hx₀ (hsmR v hvb).1 (hsmR v hvb).2).1 h2
    rw [hU]
    refine cellUnion_eq_of_fine hmn (fun c hc => hc.1) hCL (Set.ext fun z => ?_)
    rw [Set.mem_preimage, Set.mem_preimage, ← hU, ← hXmem z]
    constructor
    · intro hz
      obtain ⟨v, hvb, hsc⟩ := (hF x₀ z).1 hz
      have hy := hball v hvb
      have hw := hoff (ofs x₀ v) z (dinf_le_of_sameCell hsc)
      have hz' : ofs (ofs x₀ v) (fun i => (z i - ofs x₀ v i).valMinAbs) = z := (ofs_vma _ z).symm
      rw [← hz'] at hsc ⊢
      have h1 := (WGrid.sameCell_ofs_map G hmn hmn' hv hN hN' hy _ hw).2 hsc
      rw [G.τ.map_ofs hx₀ hy (hsmR v hvb).1 (hsmR v hvb).2] at h1
      have h2 : G.S'.ef (ofs (ofs (G.τ.map x₀) (v ∘ G.τ.σ.symm))
          ((fun i => (z i - ofs x₀ v i).valMinAbs) ∘ G.τ.σ.symm) : Site (SequenceAverages.N0 G.T')) ∈
          Xc G.S' G.n (G.S'.ef (G.τ.map x₀)) := (hF' _ _).2 ⟨v ∘ G.τ.σ.symm, fun i => hvb _, h1⟩
      rw [h'] at h2
      have h3 := (hXmem' _).2 h2
      rw [← G.τ.map_ofs hx₀ hy (hsmR v hvb).1 (hsmR v hvb).2] at h3
      exact (G.τ.ofs_mem_image_iff subset_rfl hy (hsmK _ hw).1 (hsmK _ hw).2).1 h3
    · intro hz
      have h1 : G.S'.ef (G.τ.map z) ∈ Xc G.S' G.n (G.S'.ef (G.τ.map x₀)) := by
        rw [h']; exact (hXmem' _).1 ⟨z, hz, rfl⟩
      obtain ⟨v', hvb', hsc⟩ := (hF' _ _).1 h1
      obtain ⟨v, rfl⟩ := exists_comp_symm G.τ.σ v'
      have hvb := bound_of_comp_symm G.τ.σ hvb'
      have hy := hball v hvb
      rw [← G.τ.map_ofs hx₀ hy (hsmR v hvb).1 (hsmR v hvb).2] at hsc
      have hw := hoff (G.τ.map (ofs x₀ v)) (G.τ.map z) (by rw [← hhalf']; exact dinf_le_of_sameCell hsc)
      have e1 : (fun i => (G.τ.map z i - G.τ.map (ofs x₀ v) i).valMinAbs) =
          (fun i => (z i - ofs x₀ v i).valMinAbs) ∘ G.τ.σ.symm := funext fun i' => by
        obtain ⟨i, rfl⟩ := G.τ.σ.surjective i'
        exact (G.τ.valMinAbs_sub hz hy i).trans
          (congrArg (fun i => (z i - ofs x₀ v i).valMinAbs) (G.τ.σ.symm_apply_apply i).symm)
      have hz' : ofs (G.τ.map (ofs x₀ v)) (fun i => (G.τ.map z i - G.τ.map (ofs x₀ v) i).valMinAbs) = G.τ.map z :=
        (ofs_vma _ _).symm
      rw [← hz', e1] at hsc
      rw [e1] at hw
      replace hw := bound_of_comp_symm G.τ.σ hw
      have h2 := (WGrid.sameCell_ofs_map G hmn hmn' hv hN hN' hy _ hw).1 hsc
      rw [← ofs_vma] at h2
      exact (hF x₀ z).2 ⟨v, hvb, h2⟩
  · -- `X_{x₀} = X` gives `X'_{τ(x₀)} = X'`
    intro h
    have hball : ∀ v : Fin 4 → ℤ, (∀ i, |v i| ≤ ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ)) → ofs x₀ v ∈ G.X := by
      intro v hvb
      have h1 : G.S.ef (ofs x₀ v) ∈ Xc G.S G.n (G.S.ef x₀) := (hF _ _).2 ⟨v, hvb, sameCell_refl hmn _⟩
      rw [h] at h1
      exact (hXmem _).2 h1
    rw [hU']
    refine cellUnion_eq_of_fine hmn' (fun c hc => hc.1) hC'L (Set.ext fun z' => ?_)
    rw [Set.mem_preimage, Set.mem_preimage, ← hU', ← hXmem' z']
    constructor
    · intro hz'
      obtain ⟨v', hvb', hsc⟩ := (hF' _ z').1 hz'
      obtain ⟨v, rfl⟩ := exists_comp_symm G.τ.σ v'
      have hvb := bound_of_comp_symm G.τ.σ hvb'
      have hy := hball v hvb
      rw [← G.τ.map_ofs hx₀ hy (hsmR v hvb).1 (hsmR v hvb).2] at hsc
      have hw := hoff (G.τ.map (ofs x₀ v)) z' (by rw [← hhalf']; exact dinf_le_of_sameCell hsc)
      have hz'' : ofs (G.τ.map (ofs x₀ v)) (fun i => (z' i - G.τ.map (ofs x₀ v) i).valMinAbs) = z' :=
        (ofs_vma _ z').symm
      obtain ⟨d, hd⟩ := exists_comp_symm G.τ.σ (fun i => (z' i - G.τ.map (ofs x₀ v) i).valMinAbs)
      rw [hd] at hw hz''
      replace hw := bound_of_comp_symm G.τ.σ hw
      rw [← hz''] at hsc ⊢
      have h1 := (WGrid.sameCell_ofs_map G hmn hmn' hv hN hN' hy _ hw).1 hsc
      have h2 : G.S.ef (ofs (ofs x₀ v) d :
          Site (SequenceAverages.N0 G.T)) ∈
          Xc G.S G.n (G.S.ef x₀) := (hF _ _).2 ⟨v, hvb, h1⟩
      rw [h] at h2
      have h3 := (hXmem _).2 h2
      exact ⟨_, h3, G.τ.map_ofs hy h3 (hsmK _ hw).1 (hsmK _ hw).2⟩
    · rintro ⟨z, hz, rfl⟩
      have h1 : G.S.ef z ∈ Xc G.S G.n (G.S.ef x₀) := by rw [h]; exact (hXmem z).1 hz
      obtain ⟨v, hvb, hsc⟩ := (hF x₀ z).1 h1
      have hy := hball v hvb
      have hw := hoff (ofs x₀ v) z (dinf_le_of_sameCell hsc)
      have hz' : ofs (ofs x₀ v) (fun i => (z i - ofs x₀ v i).valMinAbs) = z := (ofs_vma _ z).symm
      rw [← hz'] at hsc
      have h2 := (WGrid.sameCell_ofs_map G hmn hmn' hv hN hN' hy _ hw).2 hsc
      rw [← G.τ.map_ofs hy (by rw [hz']; exact hz) (hsmK _ hw).1 (hsmK _ hw).2, hz',
        G.τ.map_ofs hx₀ hy (hsmR v hvb).1 (hsmR v hvb).2] at h2
      exact (hF' _ _).2 ⟨v ∘ G.τ.σ.symm, fun i => hvb _, h2⟩

end WGrid

end PairTerms
end CoreLean
