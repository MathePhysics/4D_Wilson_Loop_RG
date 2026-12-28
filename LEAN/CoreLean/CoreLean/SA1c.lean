module

public import CoreLean.RetainedPairSpace
public import CoreLean.SA1b
public import CoreLean.RetainedPairSpaceLayers

@[expose] public section

/-! # `lem:space-admissible`, SA1c: the box of the cells about a set of sites in `Z` is a box of `def:pair-space`(i)

Let `Z` be a union of cubes of the grid `π_j` (side `s = Ma_j`, cell width `w = L^{m_M + j}` in fine units, odd) and
`[lo, hi]` a box of `ℤ⁴` with sides less than `w` whose sites lie in `Z`. Then the box of the cells of the cover grid
which meet `[lo, hi]` (`boxOf`) is a box of the condition (i) of `def:pair-space` for `Z` (`PairBox`): it has at most
two cells in each direction, and every point of its real box is mapped into `Z`, since it lies in a closed cell which
contains a site of `Z` in its interior, and the cells of the torus which contain such a site are cells of `Z`.
* `norm_coe_le_abs`, `ef_proj`, `boxWidth_odd`, `ellT_eq_grid`, `pairBox_of_sites`, `boxSide_boxOf_le`. -/

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages RetainedGauge RetainedVariational RetainedSmallField Set

/-- `‖x mod p‖ ≤ |x|`. -/
lemma norm_coe_le_abs (p x : ℝ) : ‖(x : AddCircle p)‖ ≤ |x| := by
  have := QuotientAddGroup.norm_mk_le_norm (S := AddSubgroup.zmultiples p) (m := x)
  simpa using this

/-- The site of `ℤ⁴` reduced modulo the fine period. -/
def projZ (S : SeqDom) (Y : Fin 4 → ℤ) : Site (SequenceAverages.N0 S) := fun ν => (Y ν : ZMod (SequenceAverages.N0 S))

/-- **The point of the torus of a site of `ℤ⁴`** is `Ya₀` modulo the period. -/
lemma ef_proj (S : SeqDom) (Y : Fin 4 → ℤ) (ν : Fin 4) :
    S.ef (projZ S Y) ν = ((((Y ν : ℝ) * eta S.L S.k : ℝ)) : AddCircle (ellT S.L S.mT)) := by
  show ((((projZ S Y ν).val : ℝ) * eta S.L S.k : ℝ) : AddCircle (ellT S.L S.mT)) = _
  have hN := ellT_eq_N (k := S.k) (m := S.mT) S.Lpos (SequenceAverages.N0_eq S)
  obtain ⟨k, hk⟩ : ∃ k : ℤ, (((projZ S Y ν).val : ℕ) : ℤ) = Y ν + k * SequenceAverages.N0 S := by
    have h1 : ((((projZ S Y ν).val : ℕ) : ℤ) : ZMod (SequenceAverages.N0 S)) = ((Y ν : ℤ) : ZMod (SequenceAverages.N0 S)) := by
      simp [projZ]
    obtain ⟨k, hk⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 h1
    exact ⟨-k, by linarith⟩
  have hk' : (((projZ S Y ν).val : ℕ) : ℝ) = Y ν + k * SequenceAverages.N0 S := by exact_mod_cast hk
  rw [hk', add_mul, AddCircle.coe_add, mul_assoc, ← hN, coe_int_mul_period, add_zero]

lemma boxWidth_odd (S : SeqDom) (j : ℕ) : Odd (boxWidth S j) := by
  unfold boxWidth
  exact (Odd.pow S.L_odd).mul (Odd.pow S.L_odd)

/-- `ℓ_𝕋 = M s` with `s = Ma_j` the side of the grid `π_j`, `M = 2L^{m_𝕋 + k - m_M - j}`. -/
lemma ellT_eq_grid (S : SeqDom) {j : ℕ} (hj : j ≤ S.k) :
    ellT S.L S.mT = ((2 * S.L ^ (S.mT + S.k - (S.mM + j)) : ℕ) : ℝ) * gridSide S (S.L ^ S.mM) j := by
  rw [ellT_eq_N (k := S.k) (m := S.mT) S.Lpos (SequenceAverages.N0_eq S), SequenceAverages.N0_eq S]
  simp only [gridSide, sp]
  have hle : S.mM + j ≤ S.mT + S.k := by have := S.mM_le; omega
  have e : S.mT + S.k = (S.mT + S.k - (S.mM + j)) + S.mM + j := by omega
  push_cast
  conv_lhs => rw [e]
  rw [pow_add, pow_add]
  ring

/-- `s = wa₀`. -/
lemma gridSide_eq (S : SeqDom) (j : ℕ) : gridSide S (S.L ^ S.mM) j = (boxWidth S j : ℝ) * eta S.L S.k := by
  simp only [gridSide, sp, boxWidth]
  push_cast
  ring

/-- **The box of the cells which meet a box of sites of `Z` is a box of `def:pair-space`(i) for `Z`.** -/
theorem pairBox_of_sites (S : SeqDom) {j : ℕ} (hj : j ≤ S.k) {Z : Set (Tor (ellT S.L S.mT))}
    (hZ : IsCubeUnion S (gridSide S (S.L ^ S.mM) j) Z) {lo hi : Fin 4 → ℤ} (hle : ∀ ν, lo ν ≤ hi ν)
    (hs : ∀ ν, hi ν - lo ν < boxWidth S j) (hY : ∀ Y : Fin 4 → ℤ, (∀ ν, lo ν ≤ Y ν ∧ Y ν ≤ hi ν) → S.ef (projZ S Y) ∈ Z) :
    PairBox S Z j (boxOf (boxWidth S j) (boxWidth_odd S j).pos lo hi hle) := by
  have hw := boxWidth_odd S j
  set w := boxWidth S j with hwdef
  have heta := eta_pos (k := S.k) S.Lpos
  have hw0 : (0 : ℝ) < w := by exact_mod_cast hw.pos
  set s := gridSide S (S.L ^ S.mM) j with hsdef
  have hsw : s = (w : ℝ) * eta S.L S.k := gridSide_eq S j
  have hs0 : 0 < s := by rw [hsw]; positivity
  have hM0 : 0 < 2 * S.L ^ (S.mT + S.k - (S.mM + j)) := by have := S.Lpos; positivity
  have hp := ellT_eq_grid S hj
  -- `h a₀ < s / 2`
  have hhalf : (((w / 2 : ℕ) : ℤ) : ℝ) * eta S.L S.k < s / 2 := by
    obtain ⟨t, ht⟩ := hw
    have e : (w / 2 : ℕ) = t := by omega
    rw [hsw, e, ht]; push_cast; nlinarith
  refine ⟨fun μ => (boxOf_cells_le hw hle hs μ).trans (by have := S.three_le_L; omega), fun z hz => ?_⟩
  obtain ⟨i, Y, hzi, hYb, hYi⟩ := boxOf_cover hw (a0_pos S) hle hs hz
  have hYZ := hY Y hYb
  obtain ⟨C, hCsub, hZeq⟩ := hZ
  rw [hZeq] at hYZ ⊢
  obtain ⟨c', hc'C, hyc'⟩ := mem_iUnion₂.1 hYZ
  set P : Tor (ellT S.L S.mT) := fun ν => ((((i ν : ℝ) * s : ℝ)) : AddCircle (ellT S.L S.mT)) with hPdef
  have hPlat : P ∈ Lat (ellT S.L S.mT) s := fun ν => ⟨i ν, rfl⟩
  -- the site of `Y` lies within `h a₀` of `P`
  have hyP : ‖S.ef (projZ S Y) - P‖ ≤ (((w / 2 : ℕ) : ℤ) : ℝ) * eta S.L S.k := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun ν => ?_
    rw [Pi.sub_apply, ef_proj, hPdef, ← AddCircle.coe_sub]
    refine (norm_coe_le_abs _ _).trans ?_
    have e : (Y ν : ℝ) * eta S.L S.k - (i ν : ℝ) * s = ((Y ν - (w : ℤ) * i ν : ℤ) : ℝ) * eta S.L S.k := by
      rw [hsw]; push_cast; ring
    rw [e, abs_mul, abs_of_pos heta]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hYi ν) heta.le
  have hPc : P = c' := by
    by_contra hne
    have h1 := (cells_inter hs0 hM0 (by exact_mod_cast hp) hPlat (hCsub hc'C) hne
      (mem_cell.2 (hyP.trans hhalf.le)) hyc').1
    linarith
  refine mem_iUnion₂.2 ⟨c', hc'C, ?_⟩
  rw [← hPc, mem_cell]
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun ν => ?_
  show ‖(z ν : AddCircle (ellT S.L S.mT)) - (((i ν : ℝ) * s : ℝ) : AddCircle (ellT S.L S.mT))‖ ≤ s / 2
  rw [← AddCircle.coe_sub]
  refine (norm_coe_le_abs _ _).trans ?_
  have e1 : a0 S * ((w : ℝ) * i ν) = (i ν : ℝ) * s := by rw [hsw]; simp only [a0]; ring
  have e2 : a0 S * ((w : ℝ) / 2) = s / 2 := by rw [hsw]; simp only [a0]; ring
  have := hzi ν
  rwa [e1, e2] at this

/-- The longest side of the box is at most `2Ma_j`. -/
lemma boxSide_boxOf_le (S : SeqDom) (j : ℕ) {lo hi : Fin 4 → ℤ} (hle : ∀ ν, lo ν ≤ hi ν)
    (hs : ∀ ν, hi ν - lo ν < boxWidth S j) :
    boxSide S j (boxOf (boxWidth S j) (boxWidth_odd S j).pos lo hi hle) ≤ 2 * gridSide S (S.L ^ S.mM) j := by
  have hg : 0 ≤ gridSide S (S.L ^ S.mM) j := by
    rw [gridSide_eq]; have := eta_pos (k := S.k) S.Lpos; positivity
  unfold boxSide
  refine mul_le_mul_of_nonneg_right ?_ hg
  have : (Finset.univ.sup (boxOf (boxWidth S j) (boxWidth_odd S j).pos lo hi hle).cells) ≤ 2 :=
    Finset.sup_le fun μ _ => boxOf_cells_le (boxWidth_odd S j) hle hs μ
  exact_mod_cast this

end WalkFamilies
end CoreLean

end
