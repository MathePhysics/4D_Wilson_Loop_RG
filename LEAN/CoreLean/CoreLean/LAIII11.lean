module

public import CoreLean.TermGeometry2
public import CoreLean.GridDG3
public import CoreLean.LAIII3
public import CoreLean.LACentres
public import CoreLean.LAGoodCubes

@[expose] public section

/-! # `prop:localised-action`(iii): the weight `ϑ` of a term treated directly

BALABAN_CORE.tex, proof of `prop:localised-action`(iii): "Let `i ≔ i_X`, and let `i'` be the smallest index of a layer
of the new sequence which `X` meets. If `i' ⩽ i − 2`, the connected set `X` meets `Ω_i` and the complement of
`Ω_{i−1}`, whose distance exceeds `RMa_{i−1}`, so that `d_j(X) ⩾ (27/2)L^{i−1−j} − 2` by `eq:cube-count`. If
`i' ⩾ i − 1`, then `X ⊂ Ω_{i−1}` and `λ(X) ⩾ i − 2`, as in the proof of Lemma `lem:term-geometry`(iii), and by part (vi)
of that lemma `i − 2 ⩽ j + N_t` or `d_j(X) ⩾ ½L^{i−3−j} − 2`. In every case `e^{−κd_j(X)/20} ⩽ ϑ_{i−j}`."

* `lat_site`: a point of the lattice of `π_j` is the image of a site.
* `cell_sub_omega`: a cube of `π_j` with a site in `Ω_l`, `j < l ⩽ k`, lies in `Ω_l`; `omega_transfer` is the case of two
  sites.
* `theta_bound`: for a term `(j, X, z)` treated directly and a site of `X` in `Ω_i`, `i ⩽ n`,
  `e^{−κd_j(X)/20} ⩽ ϑ_{i−j}` for `κ ⩾ 0`. In the first case the separation `S.sep` and `dist_le_linearSize` give
  `d_j(X) > 27L^{i−1−j} − 2`; in the second `level_ge_of_sub` and `term_geometry_vi` give `d_j(X) ⩾ ½L^{i−3−j} − 2`. -/

open Set
open scoped Classical

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages StepCubes

variable (S : SeqDom)

/-- **A point of the lattice of `π_j` is the image of a site.** -/
theorem lat_site {j : ℕ} {c : Tor (ellT S.L S.mT)} (hc : c ∈ Lat (ellT S.L S.mT) (gridSide S (S.L ^ S.mM) j)) :
    ∃ x : Site (SequenceAverages.N0 S), S.ef x = c := by
  have hcT : c ∈ T S.L S.k S.mT 0 := fun ν => by
    obtain ⟨r, hr⟩ := hc ν
    refine ⟨r * ((S.L ^ (S.mM + j) : ℕ) : ℤ), ?_⟩
    rw [hr, GridMaps.gridSide_eq_piSide (S := S), WalkFamilies.piSide_eq (S := S)]
    unfold sp
    push_cast
    ring_nf
  rw [← range_emb (N := SequenceAverages.N0 S) S.Lpos (SequenceAverages.N0_eq S)] at hcT
  obtain ⟨x, hx⟩ := hcT
  exact ⟨x, hx⟩

/-- **A cube of `π_j` with a site in `Ω_l`, `j < l ⩽ k`, lies in `Ω_l`.** -/
theorem cell_sub_omega {j l : ℕ} (hjl : j < l) (hlk : l ≤ S.k) {c : Tor (ellT S.L S.mT)}
    (hc : c ∈ Lat (ellT S.L S.mT) (gridSide S (S.L ^ S.mM) j)) {x : Site (SequenceAverages.N0 S)}
    (hx : S.ef x ∈ cell (gridSide S (S.L ^ S.mM) j) c) (hxl : S.ef x ∈ S.Ω l) :
    cell (gridSide S (S.L ^ S.mM) j) c ⊆ S.Ω l := by
  intro y hy
  -- a point of the cube lies in the cube of `π_l` containing the cube
  obtain ⟨C, hCL, hΩ⟩ := S.cubes l (by omega) hlk
  rw [hΩ] at hxl ⊢
  obtain ⟨c', hc'C, hxc'⟩ := mem_iUnion₂.1 hxl
  have hs : 0 < gridSide S (S.L ^ S.mM) j := gridSide_pos S S.mM j
  have hmj : S.mM + j ≤ S.mT + S.k := by have := S.mM_le; omega
  have hml : S.mM + l ≤ S.mT + S.k := by have := S.mM_le; omega
  have hside : gridSide S (S.L ^ S.mM) l = ((S.L ^ (l - j) : ℕ) : ℝ) * gridSide S (S.L ^ S.mM) j := by
    rw [GridMaps.gridSide_eq_piSide (S := S), GridMaps.gridSide_eq_piSide (S := S), WalkFamilies.piSide_eq (S := S),
      WalkFamilies.piSide_eq (S := S)]
    have e : S.mM + l = (l - j) + (S.mM + j) := by omega
    rw [e, pow_add]
    push_cast
    ring
  have hp := ellT_eq_gridSide S hmj
  have hM : 0 < 2 * S.L ^ (S.mT + S.k - (S.mM + j)) := by have := S.Lpos; positivity
  obtain ⟨c₁, hc₁L, hcc₁⟩ := cells_cover (gridSide_pos S S.mM l) c
  have hc₁Lj : c₁ ∈ Lat (ellT S.L S.mT) (gridSide S (S.L ^ S.mM) j) := lat_subset hside hc₁L
  have hsub : cell (gridSide S (S.L ^ S.mM) j) c ⊆ cell (gridSide S (S.L ^ S.mM) l) c₁ := by
    rw [hside] at hcc₁ ⊢
    exact GridMaps.cell_sub_cell_of_mem hs hM hp S.L_odd.pow hc hc₁Lj hcc₁
  have hc'L : c' ∈ Lat (ellT S.L S.mT) (gridSide S (S.L ^ S.mM) l) := hCL hc'C
  have he : c₁ = c' := WalkFamilies.cell_unique (S := S) (m := S.mM) (n := l) hml
    (c := c₁) (c' := c') (x := x) hc₁L hc'L (hsub hx) hxc'
  exact mem_iUnion₂.2 ⟨c', hc'C, he ▸ hsub hy⟩

/-- **`e^{−κd_j(X)/20} ⩽ ϑ_{i−j}`** for a term treated directly (see the module documentation). -/
theorem theta_bound {n : ℕ} (hn : n + 1 ≤ S.k) (hR : 27 ≤ S.R) (D : OldTermData S n) {j : ℕ}
    {X : Set (Tor (ellT S.L S.mT))} {z : Tor (ellT S.L S.mT)} (hτ : (OldTerm.triple j X z).Mem D)
    (hnot : ¬ TreatedByBox S D (OldTerm.triple j X z)) {i : ℕ} (hin : i ≤ n) {x : Site (SequenceAverages.N0 S)}
    (hxX : S.ef x ∈ X) (hxi : S.ef x ∈ S.Ω i) {κ : ℝ} (hκ : 0 ≤ κ) :
    Real.exp (-(κ / 20 * linearSize S j X)) ≤ RetainedUnit.thetaW D.Nt κ S.L (i - j) := by
  have hτ' := hτ
  obtain ⟨hj1, hjn, -, hXl, -, hXΛ⟩ := hτ'
  have hjk : j ≤ S.k := by omega
  have hd0 : 0 ≤ linearSize S j X := by
    rw [linearSize_eq_size S hjk]; exact size_nonneg (gridSide_pos S S.mM j) _
  have hL3 : (3 : ℝ) ≤ S.L := by exact_mod_cast S.three_le_L
  have hL0 : (0 : ℝ) < S.L := by linarith
  have he1 : Real.exp (-(κ / 20 * linearSize S j X)) ≤ 1 :=
    Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg (by positivity) hd0))
  have hθ0 : 0 ≤ Real.exp (κ / 10) * Real.exp (-(κ * ((S.L : ℝ) ^ (i - j) / (S.L : ℝ) ^ 3) / 40)) := by positivity
  unfold RetainedUnit.thetaW
  by_cases hsmall : i - j ≤ D.Nt + 2
  · rw [if_pos hsmall]; linarith
  rw [if_neg hsmall, zero_add]
  push Not at hsmall
  -- the reduction to a lower bound of `d_j(X)`
  have hpow : (S.L : ℝ) ^ (i - j) / (S.L : ℝ) ^ 3 = (S.L : ℝ) ^ (i - j - 3) := by
    rw [div_eq_iff (by positivity), ← pow_add]; congr 1; omega
  rw [hpow]
  have key : ∀ D' : ℝ, (S.L : ℝ) ^ (i - j - 3) / 2 - 2 ≤ D' → D' ≤ linearSize S j X →
      Real.exp (-(κ / 20 * linearSize S j X)) ≤ Real.exp (κ / 10) * Real.exp (-(κ * (S.L : ℝ) ^ (i - j - 3) / 40)) := by
    intro D' h1 h2
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have h3 : κ * ((S.L : ℝ) ^ (i - j - 3) / 2 - 2) ≤ κ * linearSize S j X := mul_le_mul_of_nonneg_left (h1.trans h2) hκ
    linarith
  by_cases hA : ∃ x' : Site (SequenceAverages.N0 S), S.ef x' ∈ X ∧ S.ef x' ∉ S.Ω (i - 1)
  · -- the first case: `X` meets `Ω_i` and the complement of `Ω_{i−1}`
    obtain ⟨x', hx'X, hx'Ω⟩ := hA
    have hi1 : i - 1 + 1 = i := by omega
    have hsep := S.sep (i - 1) (by omega) (by omega) ⟨_, hx'Ω⟩ ⟨S.ef x, by rw [hi1]; exact hxi⟩
    rw [hi1] at hsep
    have hsd := setDist_le (A := (S.Ω (i - 1))ᶜ) (B := S.Ω i) hx'Ω hxi
    have hlin := dist_le_linearSize S hjk hXl hx'X hxX
    have hgs : gridSide S (S.L ^ S.mM) j = ((S.L ^ S.mM : ℕ) : ℝ) * sp S.L S.k j := rfl
    have hsp : sp S.L S.k (i - 1) = (S.L : ℝ) ^ (i - 1 - j) * sp S.L S.k j := by
      unfold sp; rw [← mul_assoc, ← pow_add]; congr 2; omega
    have hspj := Lattices.sp_pos (k := S.k) S.Lpos j
    have hM : (0 : ℝ) < ((S.L ^ S.mM : ℕ) : ℝ) := by have := S.Lpos; positivity
    have hR' : (27 : ℝ) ≤ ((S.R : ℕ) : ℝ) := by exact_mod_cast hR
    -- `27L^{i−1−j} < d + 2`
    have hlow : 27 * (S.L : ℝ) ^ (i - 1 - j) < linearSize S j X + 2 := by
      have h1 : ((S.R * S.L ^ S.mM : ℕ) : ℝ) * sp S.L S.k (i - 1) <
          ((S.L ^ S.mM : ℕ) : ℝ) * sp S.L S.k j * (linearSize S j X + 2) := by
        rw [← hgs]; linarith
      rw [hsp] at h1
      push_cast at h1
      have h2 : ((S.L : ℝ) ^ S.mM * sp S.L S.k j) * (S.R * (S.L : ℝ) ^ (i - 1 - j)) <
          ((S.L : ℝ) ^ S.mM * sp S.L S.k j) * (linearSize S j X + 2) := by
        push_cast at hM; linarith
      have h3 := lt_of_mul_lt_mul_left h2 (by positivity)
      have h4 : 27 * (S.L : ℝ) ^ (i - 1 - j) ≤ S.R * (S.L : ℝ) ^ (i - 1 - j) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hR) (by positivity)
      linarith
    refine key _ ?_ le_rfl
    have h5 : (S.L : ℝ) ^ (i - j - 3) ≤ (S.L : ℝ) ^ (i - 1 - j) := pow_le_pow_right₀ (by linarith) (by omega)
    have h6 : 0 ≤ (S.L : ℝ) ^ (i - j - 3) := by positivity
    linarith
  · -- the second case: `X ⊂ Ω_{i−1}`
    push Not at hA
    have hXsub : X ⊆ S.Ω (i - 2 + 1) := by
      obtain ⟨Cs, hCs, hXC, -⟩ := hXl
      intro y hy
      rw [hXC] at hy
      obtain ⟨c, hcC, hyc⟩ := mem_iUnion₂.1 hy
      have hcL := hCs hcC
      obtain ⟨xc, hxc⟩ := lat_site S hcL
      have hxcc : S.ef xc ∈ cell (gridSide S (S.L ^ S.mM) j) c := by
        rw [hxc]; exact mem_cell.2 (by rw [sub_self, norm_zero]; exact div_nonneg (gridSide_pos S S.mM j).le (by norm_num))
      have hxcX : S.ef xc ∈ X := by rw [hXC]; exact mem_iUnion₂.2 ⟨c, hcC, hxcc⟩
      rw [show i - 2 + 1 = i - 1 by omega]
      exact cell_sub_omega S (by omega) (by omega) hcL hxcc (hA xc hxcX) hyc
    have hlev := level_ge_of_sub (S := S) (n := n) hR (by omega) (by omega) (by omega) hXsub
    rcases (term_geometry_vi (S := S) hn hR D hτ).2 hnot with hle | hd
    · omega
    · refine key _ ?_ hd
      have h5 : (S.L : ℝ) ^ (i - j - 3) ≤ (S.L : ℝ) ^ (level S n X - 1 - j) :=
        pow_le_pow_right₀ (by linarith) (by omega)
      linarith

end RetainedSmallField
end CoreLean
