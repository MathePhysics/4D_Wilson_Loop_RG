module

public import CoreLean.LAPairGeom
public import CoreLean.LAPairQY
public import CoreLean.LAVgCongr
public import CoreLean.GridDetLoc2
public import CoreLean.LAFieldRepCongr
public import CoreLean.LAStepCells
public import CoreLean.PairTerms6
public import CoreLean.PairTerms5

@[expose] public section

/-! # `lem:pair-terms`(iii): the cubes of `π_{n+1}` and the set `X⁻` under a grid map

BALABAN_CORE.tex, proof of `lem:pair-terms`(iii): "The grid map preserves the `ℓ^∞`-distances of the points of `X`,
and it carries the cubes of `π_{n+1}`, the blocks, the bonds […]". The first identity of (iii) is
`cor:determinant-locality` at the quadruple `q₁` of the pair, which `lem:space-admissible` makes admissible on the core's
set `X⁻` of the sites at the distance at least `a₀` from the complement of `X`; so besides the cubes we need that the
grid map carries `X⁻`.

* A fine site lies in the cell of a lattice point `c` of the side `L^{m+n}a₀ = (2h + 1)a₀` iff its `ℓ^∞`-distance from
  the fine site of `c` is at most `h` (`mem_cell_iff_dinf`).
* For a union `X` of such cells, a fine site lies in `X⁻` iff its `3⁴` neighbours `x + w`, `|w|_∞ ≤ 1`, lie in `X`
  (`mem_Xminus_iff`). If they do, a point `y` within `a₀` of `x` lies within `a₀/2` of a fine site `z` with
  `|z - x|_∞ ≤ 1` (`exists_fine_near`), whose cell `c` lies in `X`; the fine sites of a cell being within `h` of its centre,
  `‖y - c‖ ≤ a₀/2 + ha₀`, the half side. Conversely, if `x ∈ X⁻` and `|w|_∞ ≤ 1`, the point `y = x + (3/4)wa₀` lies within
  `(3/4)a₀` of `x`, hence in a cell `c` of `X`, and `x + w` lies within `a₀/4 + (h + 1/2)a₀` of `c`, hence within `ha₀`.
* For a grid map of the fine sites of a union of cells `C` of `X` onto those of a union of cells `C'`: `C' = τ(C)`
  (`WGrid.centres_eq_image`, by `mem_cell_map` and `cell_unique`), and `τ(X⁻) = X'⁻` (`WGrid.image_Xminus`, the
  neighbours corresponding by `GridMap.ofs_mem_image_iff`).
* `mem_cell_iff_dinf`, `mem_Xminus_iff`, `WGrid.centres_eq_image`, `WGrid.image_Xminus`. -/

open Set
open scoped Classical

noncomputable section

namespace CoreLean
namespace PairTerms

open Lattices SeqDom SequenceAverages WalkLocal WalkFamilies LatticePaths GridMaps

section Gen

variable {S : SeqDom} {m n : ℕ}

local notation "Torus" => Tor (ellT S.L S.mT)

/-- **A fine site lies in the cell of a lattice point iff it lies within `h` of its fine site**, the side being
`L^{m+n}a₀ = (2h + 1)a₀`. -/
lemma mem_cell_iff_dinf {c : Torus} (hc : c ∈ Lat (ellT S.L S.mT) (piSide (S := S) m n))
    (z : Site (SequenceAverages.N0 S)) :
    S.ef z ∈ cell (piSide (S := S) m n) c ↔ Blocks.dinf z (crd S 0 c) ≤ Blocks.half S.L (m + n) := by
  have hps : piSide (S := S) m n = ((S.L ^ (m + n) : ℕ) : ℝ) * SequenceAverages.a0 S := piSide_eq m n
  have hc' : c ∈ Lat (ellT S.L S.mT) (((S.L ^ (m + n) : ℕ) : ℝ) * SequenceAverages.a0 S) := by rw [← hps]; exact hc
  have ha : 0 < SequenceAverages.a0 S := CoreLean.SequenceAverages.a0_pos S
  have hh : 2 * Blocks.half S.L (m + n) + 1 = S.L ^ (m + n) := Blocks.two_half_add_one S.L_odd _
  rw [mem_cell, norm_ef_sub_lat hc' z, hps]
  rw [show ((S.L ^ (m + n) : ℕ) : ℝ) * SequenceAverages.a0 S / 2 =
      (((S.L ^ (m + n) : ℕ) : ℝ) / 2) * SequenceAverages.a0 S by ring, mul_le_mul_iff_of_pos_right ha,
    le_div_iff₀ two_pos]
  constructor
  · intro h
    have h' : Blocks.dinf z (crd S 0 c) * 2 ≤ S.L ^ (m + n) := by exact_mod_cast h
    omega
  · intro h
    have h' : Blocks.dinf z (crd S 0 c) * 2 ≤ S.L ^ (m + n) := by omega
    exact_mod_cast h'

/-- The `ℓ^∞`-distance of a fine site from a lattice point of the cells, in the unit `a₀`. -/
lemma norm_ef_sub_cell {c : Torus} (hc : c ∈ Lat (ellT S.L S.mT) (piSide (S := S) m n))
    (z : Site (SequenceAverages.N0 S)) :
    ‖S.ef z - c‖ = (Blocks.dinf z (crd S 0 c) : ℝ) * SequenceAverages.a0 S := by
  have hps : piSide (S := S) m n = ((S.L ^ (m + n) : ℕ) : ℝ) * SequenceAverages.a0 S := piSide_eq m n
  have hc' : c ∈ Lat (ellT S.L S.mT) (((S.L ^ (m + n) : ℕ) : ℝ) * SequenceAverages.a0 S) := by rw [← hps]; exact hc
  exact norm_ef_sub_lat hc' z

/-- The half side of the cells is `(h + 1/2)a₀`. -/
lemma half_side_eq : piSide (S := S) m n / 2 =
    ((Blocks.half S.L (m + n) : ℝ) + 1 / 2) * SequenceAverages.a0 S := by
  have hh : ((2 * Blocks.half S.L (m + n) + 1 : ℕ) : ℝ) = ((S.L ^ (m + n) : ℕ) : ℝ) := by
    rw [Blocks.two_half_add_one S.L_odd _]
  rw [piSide_eq, ← hh]
  push_cast
  ring

/-- **`X⁻` of a union of cells**: a fine site lies in `X⁻` iff its neighbours `x + w`, `|w|_∞ ≤ 1`, lie in `X` (see
the module documentation). -/
theorem mem_Xminus_iff {C : Set Torus} (hC : ∀ c ∈ C, c ∈ Lat (ellT S.L S.mT) (piSide (S := S) m n))
    (hN : 3 ≤ SequenceAverages.N0 S) (x : Site (SequenceAverages.N0 S)) :
    x ∈ Xminus S (⋃ c ∈ C, cell (piSide (S := S) m n) c) ↔
      ∀ w : Fin 4 → ℤ, (∀ i, |w i| ≤ 1) → S.ef (ofs x w) ∈ ⋃ c ∈ C, cell (piSide (S := S) m n) c := by
  have ha : 0 < SequenceAverages.a0 S := CoreLean.SequenceAverages.a0_pos S
  have hsmall : ∀ w : Fin 4 → ℤ, (∀ i, |w i| ≤ 1) → ∀ i, 2 * |w i| < (SequenceAverages.N0 S : ℤ) := fun w hw i => by
    have := hw i
    have : (3 : ℤ) ≤ (SequenceAverages.N0 S : ℤ) := by exact_mod_cast hN
    omega
  constructor
  · rintro ⟨-, hfar⟩ w hw
    by_contra hz
    -- the point `y = x + (3/4)wa₀`
    obtain ⟨y, hy⟩ : ∃ y : Torus,
        y = fun ν => S.ef x ν + ((3 / 4 * (w ν : ℝ) * SequenceAverages.a0 S : ℝ) : AddCircle (ellT S.L S.mT)) :=
      ⟨_, rfl⟩
    have hwr : ∀ ν, |(w ν : ℝ)| ≤ 1 := fun ν => by exact_mod_cast hw ν
    have hyx : dist (S.ef x) y < SequenceAverages.a0 S := by
      rw [dist_eq_norm]
      have h1 : ‖S.ef x - y‖ ≤ 3 / 4 * SequenceAverages.a0 S := by
        refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun ν => ?_
        have e : (S.ef x - y) ν = ((-(3 / 4 * (w ν : ℝ) * SequenceAverages.a0 S) : ℝ) : AddCircle (ellT S.L S.mT)) := by
          rw [Pi.sub_apply, hy]
          show S.ef x ν - (S.ef x ν + ((3 / 4 * (w ν : ℝ) * SequenceAverages.a0 S : ℝ) : AddCircle (ellT S.L S.mT))) = _
          rw [AddCircle.coe_neg]
          abel
        rw [e]
        refine (norm_coe_le _).trans ?_
        rw [abs_neg, abs_mul, abs_mul, abs_of_pos ha, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 4)]
        have := hwr ν
        have h2 : 3 / 4 * |(w ν : ℝ)| ≤ 3 / 4 * 1 := mul_le_mul_of_nonneg_left this (by norm_num)
        have h3 : 3 / 4 * |(w ν : ℝ)| * SequenceAverages.a0 S ≤ 3 / 4 * 1 * SequenceAverages.a0 S :=
          mul_le_mul_of_nonneg_right h2 ha.le
        linarith only [h3]
      linarith only [h1, ha]
    have hyX : y ∈ ⋃ c ∈ C, cell (piSide (S := S) m n) c := by
      by_contra h
      have := hfar y h
      linarith only [this, hyx]
    obtain ⟨c, hcC, hyc⟩ := Set.mem_iUnion₂.1 hyX
    apply hz
    refine Set.mem_iUnion₂.2 ⟨c, hcC, (mem_cell_iff_dinf (hC c hcC) _).2 ?_⟩
    -- `‖(x + w) - c‖ ≤ a₀/4 + (h + 1/2)a₀`
    have hzy : ‖S.ef (ofs x w) - y‖ ≤ 1 / 4 * SequenceAverages.a0 S := by
      refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun ν => ?_
      have e : (S.ef (ofs x w) - y) ν =
          ((1 / 4 * (w ν : ℝ) * SequenceAverages.a0 S : ℝ) : AddCircle (ellT S.L S.mT)) := by
        rw [Pi.sub_apply, hy]
        show S.ef (ofs x w) ν - (S.ef x ν + ((3 / 4 * (w ν : ℝ) * SequenceAverages.a0 S : ℝ) :
          AddCircle (ellT S.L S.mT))) = _
        rw [ef_ofs S x w (hsmall w hw) ν, add_sub_add_left_eq_sub, ← AddCircle.coe_sub]
        congr 1
        ring
      rw [e]
      refine (norm_coe_le _).trans ?_
      rw [abs_mul, abs_mul, abs_of_pos ha, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
      have h2 : 1 / 4 * |(w ν : ℝ)| ≤ 1 / 4 * 1 := mul_le_mul_of_nonneg_left (hwr ν) (by norm_num)
      have h3 : 1 / 4 * |(w ν : ℝ)| * SequenceAverages.a0 S ≤ 1 / 4 * 1 * SequenceAverages.a0 S :=
        mul_le_mul_of_nonneg_right h2 ha.le
      linarith only [h3]
    have hyc' : ‖y - c‖ ≤ ((Blocks.half S.L (m + n) : ℝ) + 1 / 2) * SequenceAverages.a0 S := by
      rw [← half_side_eq]; exact mem_cell.1 hyc
    have htri : ‖S.ef (ofs x w) - c‖ ≤ ‖S.ef (ofs x w) - y‖ + ‖y - c‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    rw [norm_ef_sub_cell (hC c hcC)] at htri
    have hlt : (Blocks.dinf (ofs x w) (crd S 0 c) : ℝ) < (Blocks.half S.L (m + n) : ℝ) + 1 := by
      have h4 : (Blocks.dinf (ofs x w) (crd S 0 c) : ℝ) * SequenceAverages.a0 S <
          ((Blocks.half S.L (m + n) : ℝ) + 1) * SequenceAverages.a0 S := by linarith only [htri, hzy, hyc', ha]
      exact lt_of_mul_lt_mul_right h4 ha.le
    have : Blocks.dinf (ofs x w) (crd S 0 c) < Blocks.half S.L (m + n) + 1 := by exact_mod_cast hlt
    omega
  · intro h
    have h0 := h 0 (fun i => by simp)
    rw [LatticePaths.ofs_zero] at h0
    refine ⟨h0, fun y hy => ?_⟩
    by_contra hlt
    push Not at hlt
    apply hy
    -- a fine site `z` within `a₀/2` of `y`
    obtain ⟨z, hz⟩ := exists_fine_near S y
    have hzx : Blocks.dinf z x ≤ 1 := by
      have h1 : ‖S.ef z - S.ef x‖ ≤ ‖S.ef z - y‖ + ‖y - S.ef x‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      rw [norm_ef_sub z x] at h1
      have h2 : ‖S.ef z - y‖ ≤ SequenceAverages.a0 S / 2 := by rw [norm_sub_rev]; exact hz
      have h3 : ‖y - S.ef x‖ < SequenceAverages.a0 S := by rw [← dist_eq_norm, dist_comm]; exact hlt
      have h4 : (Blocks.dinf z x : ℝ) * SequenceAverages.a0 S < 2 * SequenceAverages.a0 S := by
        linarith only [h1, h2, h3, ha]
      have h5 : (Blocks.dinf z x : ℝ) < 2 := lt_of_mul_lt_mul_right h4 ha.le
      have : Blocks.dinf z x < 2 := by exact_mod_cast h5
      omega
    have hw : ∀ i, |(fun i => (z i - x i).valMinAbs) i| ≤ 1 := fun i => by
      have h1 : Blocks.cd (z i - x i) ≤ Blocks.dinf z x := Blocks.cd_le_dinf z x i
      have h2 : ((Blocks.cd (z i - x i) : ℕ) : ℤ) = |(z i - x i).valMinAbs| := Int.natCast_natAbs _
      have h3 : ((Blocks.cd (z i - x i) : ℕ) : ℤ) ≤ 1 := by exact_mod_cast h1.trans hzx
      rw [← h2]; exact h3
    have hzX := h _ hw
    rw [← ofs_vma x z] at hzX
    obtain ⟨c, hcC, hzc⟩ := Set.mem_iUnion₂.1 hzX
    have hd := (mem_cell_iff_dinf (hC c hcC) z).1 hzc
    refine Set.mem_iUnion₂.2 ⟨c, hcC, mem_cell.2 ?_⟩
    rw [half_side_eq]
    have h1 : ‖y - c‖ ≤ ‖y - S.ef z‖ + ‖S.ef z - c‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    rw [norm_ef_sub_cell (hC c hcC)] at h1
    have h2 : (Blocks.dinf z (crd S 0 c) : ℝ) ≤ (Blocks.half S.L (m + n) : ℝ) := by exact_mod_cast hd
    have h3 : (Blocks.dinf z (crd S 0 c) : ℝ) * SequenceAverages.a0 S ≤
        (Blocks.half S.L (m + n) : ℝ) * SequenceAverages.a0 S := mul_le_mul_of_nonneg_right h2 ha.le
    linarith only [h1, h3, hz]

end Gen

namespace WGrid

variable (G : WGrid) {m : ℕ}

/-- **The cells of the image**: if the grid map carries the fine sites of the union of the cells `C` (the set of the
grid map) onto those of the union of the cells `C'`, then `C' = τ(C)`. -/
theorem centres_eq_image (hmn : m + G.n ≤ G.T.mT + G.T.k) (hmn' : m + G.n ≤ G.T'.mT + G.T'.k)
    (hv : G.τ.isId = false → ∀ μ, ((G.S.L ^ (m + G.n) : ℕ) : ℤ) ∣ G.τ.v μ)
    {C : Finset (Tor (ellT G.T.L G.T.mT))} (hCL : ∀ c ∈ C, c ∈ Lat (ellT G.T.L G.T.mT) (piSide (S := G.T) m G.n))
    (hXX : G.X = G.T.ef ⁻¹' ⋃ c ∈ C, cell (piSide (S := G.T) m G.n) c)
    {C' : Finset (Tor (ellT G.T'.L G.T'.mT))}
    (hC'L : ∀ c' ∈ C', c' ∈ Lat (ellT G.T'.L G.T'.mT) (piSide (S := G.T') m G.n))
    (hX' : G.τ.map '' G.X = G.T'.ef ⁻¹' ⋃ c' ∈ C', cell (piSide (S := G.T') m G.n) c') :
    C' = C.image G.cellMap := by
  have hps : piSide (S := G.T') m G.n = piSide (S := G.T) m G.n := by
    rw [WalkFamilies.piSide_eq, WalkFamilies.piSide_eq]
    show ((G.S'.L ^ (m + G.n) : ℕ) : ℝ) * eta G.S'.L G.S'.k = ((G.S.L ^ (m + G.n) : ℕ) : ℝ) * eta G.S.L G.S.k
    rw [G.hL, G.hk]
  have hcen : ∀ c ∈ C, G.T'.ef (G.τ.map (crd G.T 0 c)) = G.cellMap c := fun _ _ => rfl
  have hlat : ∀ c ∈ C, G.cellMap c ∈ Lat (ellT G.T'.L G.T'.mT) (piSide (S := G.T') m G.n) := fun c hc =>
    G.cellMap_lat hv (G.dvd_N0 hmn) (G.dvd_N0' hmn') (hCL c hc) (G.crd_mem hCL hXX hc)
  have hself : ∀ c' ∈ C', G.T'.ef (crd G.T' 0 c') ∈ cell (piSide (S := G.T') m G.n) c' := fun c' hc' => by
    rw [latPt_spec G.T' (hC'L c' hc'), mem_cell, sub_self, norm_zero]
    exact (div_pos (piSide_pos m G.n) two_pos).le
  ext c'
  rw [Finset.mem_image]
  constructor
  · intro hc'
    have hin : crd G.T' 0 c' ∈ G.τ.map '' G.X := by
      rw [hX']
      exact Set.mem_iUnion₂.2 ⟨c', hc', hself c' hc'⟩
    obtain ⟨x, hx, hxe⟩ := hin
    have hx' := hx
    rw [hXX] at hx'
    obtain ⟨c, hc, hxc⟩ := Set.mem_iUnion₂.1 hx'
    have h1 : G.T'.ef (G.τ.map x) ∈ cell (piSide (S := G.T') m G.n) (G.cellMap c) := by
      rw [hps]; exact (G.mem_cell_map (hCL c hc) (G.crd_mem hCL hXX hc) hx _).2 hxc
    refine ⟨c, hc, cell_unique hmn' (hlat c hc) (hC'L c' hc') h1 ?_⟩
    rw [hxe]; exact hself c' hc'
  · rintro ⟨c, hc, rfl⟩
    have hin : G.τ.map (crd G.T 0 c) ∈ G.τ.map '' G.X := ⟨_, G.crd_mem hCL hXX hc, rfl⟩
    rw [hX'] at hin
    obtain ⟨d', hd', hcd⟩ := Set.mem_iUnion₂.1 hin
    have hcc : G.T'.ef (G.τ.map (crd G.T 0 c)) ∈ cell (piSide (S := G.T') m G.n) (G.cellMap c) := by
      rw [hcen c hc, mem_cell, sub_self, norm_zero]
      exact (div_pos (piSide_pos m G.n) two_pos).le
    rw [cell_unique hmn' (hlat c hc) (hC'L d' hd') hcc hcd]
    exact hd'

/-- **The grid map carries `X⁻` onto `X'⁻`**, for unions `X`, `X'` of cells whose fine sites correspond (`X` the set of
the grid map). -/
theorem image_Xminus {C : Set (Tor (ellT G.T.L G.T.mT))}
    (hCL : ∀ c ∈ C, c ∈ Lat (ellT G.T.L G.T.mT) (piSide (S := G.T) m G.n))
    (hXX : G.X = G.T.ef ⁻¹' ⋃ c ∈ C, cell (piSide (S := G.T) m G.n) c)
    {C' : Set (Tor (ellT G.T'.L G.T'.mT))}
    (hC'L : ∀ c' ∈ C', c' ∈ Lat (ellT G.T'.L G.T'.mT) (piSide (S := G.T') m G.n))
    (hX' : G.τ.map '' G.X = G.T'.ef ⁻¹' ⋃ c' ∈ C', cell (piSide (S := G.T') m G.n) c') :
    G.τ.map '' Xminus G.T (⋃ c ∈ C, cell (piSide (S := G.T) m G.n) c) =
      Xminus G.T' (⋃ c' ∈ C', cell (piSide (S := G.T') m G.n) c') := by
  have hN := G.N3
  have hN' := G.N3'
  have hsm : ∀ w : Fin 4 → ℤ, (∀ i, |w i| ≤ 1) →
      (∀ i, 2 * |w i| < (SequenceAverages.N0 G.T : ℤ)) ∧ (∀ i, 2 * |w i| < (SequenceAverages.N0 G.T' : ℤ)) :=
    fun w hw => by
      have h3 : (3 : ℤ) ≤ (SequenceAverages.N0 G.T : ℤ) := by exact_mod_cast hN
      have h3' : (3 : ℤ) ≤ (SequenceAverages.N0 G.T' : ℤ) := by exact_mod_cast hN'
      exact ⟨fun i => by have := hw i; omega, fun i => by have := hw i; omega⟩
  -- the neighbours of `x ∈ X̂` and of `τx` correspond
  have hnb : ∀ x ∈ G.X, ∀ w : Fin 4 → ℤ, (∀ i, |w i| ≤ 1) →
      (G.T'.ef (ofs (G.τ.map x) (w ∘ G.τ.σ.symm)) ∈ ⋃ c' ∈ C', cell (piSide (S := G.T') m G.n) c' ↔
        G.T.ef (ofs x w) ∈ ⋃ c ∈ C, cell (piSide (S := G.T) m G.n) c) := fun x hx w hw => by
    have h := G.τ.ofs_mem_image_iff (A := G.X) subset_rfl hx (hsm w hw).1 (hsm w hw).2
    rw [hX'] at h
    have h2 : ofs x w ∈ G.X ↔ G.T.ef (ofs x w) ∈ ⋃ c ∈ C, cell (piSide (S := G.T) m G.n) c := by
      rw [hXX]; rfl
    exact h.trans h2
  ext y'
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hxX : x ∈ G.X := by rw [hXX]; exact hx.1
    refine (mem_Xminus_iff hC'L hN' _).2 fun w hw => ?_
    have h := (hnb x hxX (w ∘ G.τ.σ) fun i => hw _).2 ((mem_Xminus_iff hCL hN x).1 hx _ fun i => hw _)
    rwa [Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id] at h
  · intro hy'
    have hy0 : y' ∈ G.τ.map '' G.X := by rw [hX']; exact hy'.1
    obtain ⟨x, hxX, rfl⟩ := hy0
    refine ⟨x, (mem_Xminus_iff hCL hN x).2 fun w hw => ?_, rfl⟩
    exact (hnb x hxX w hw).1 ((mem_Xminus_iff hC'L hN' _).1 hy' (w ∘ G.τ.σ.symm) fun i => hw _)

end WGrid

end PairTerms
end CoreLean
