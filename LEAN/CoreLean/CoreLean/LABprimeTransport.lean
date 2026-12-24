module

public import CoreLean.LAChartWTransport
public import CoreLean.LADtTransport

@[expose] public section

/-! # The data `B'` of the unit form with a frame at corresponding bonds of two lattices

BALABAN_CORE.tex, proof of `prop:localised-action`(ii), the grid maps. The data of the unit maps of a frame are
`B' = C B − hL D̃(C B)` (`BprimeW`), with `D̃` at the coarse bonds of `𝖼'` (`DsetW`). The map `C` agrees at the sites of
a box of the radius `r` around corresponding sites when the configurations and forms agree on the box of the radius
`r + 8h + 2` and the frames correspond there (`CmapW_corr_box`, from `CmapW_corr` at each site). At a bond central for
a coarse bond `c` of `𝖼'` the step `D̃(C B)(c)` reads `C B` on the box of the radius `7h + 2` about `c₋ = z − he_μ`
(`Dt_agree`), and `q_c` agrees (`qc_agree`); so `B'` agrees at corresponding bonds for agreement on the box of the
radius `R ≥ 16h + 4` (`BprimeW_corr`).
* `CmapW_corr_box`, `BprimeW_corr`. -/

open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace GridMaps

open Lattices LatticePaths RelativeAverage RetainedUnit MultiscaleAverages SequenceAverages

variable {N : ℕ} [NeZero N] {h m k j m' k' : ℕ}

/-- **`C` of the frame on a box** of the radius `r` about corresponding sites. -/
theorem CmapW_corr_box {σ : Equiv.Perm (Fin 4)} (hj : j < k) (hj' : j < k') (cset : Finset (Fin 4 × CoarseL h m k j))
    (bset : Finset (Fin 4 × FineL h m k j)) (cset' : Finset (Fin 4 × CoarseL h m' k' j))
    (bset' : Finset (Fin 4 × FineL h m' k' j)) (W : Config N (nn h m k j)) (W' : Config N (nn h m' k' j))
    (B : Form1 N (nn h m k j)) (B' : Form1 N (nn h m' k' j)) (z : Site (nn h m k j))
    (z' : Site (nn h m' k' j)) (r R : ℕ) (hR : r + 8 * h + 2 ≤ R)
    (hRn : 2 * ((7 * h + 2 : ℕ) : ℤ) < (nn h m k j : ℤ)) (hRn' : 2 * ((7 * h + 2 : ℕ) : ℤ) < (nn h m' k' j : ℤ))
    (hV : AgreeP σ W W' z z' R)
    (hB : ∀ v : Fin 4 → ℤ, (∀ i, |v i| ≤ (R : ℤ)) → ∀ ν, B' (σ ν) (ofs z' (v ∘ σ.symm)) = B ν (ofs z v))
    (hstar : ∀ v : Fin 4 → ℤ, (∀ i, |v i| ≤ (R : ℤ)) → ∀ ν,
      ((σ ν, ofs z' (v ∘ σ.symm)) ∈ bStarW cset' bset' ↔ (ν, ofs z v) ∈ bStarW cset bset))
    (hcO : ∀ u : Fin 4 → ℤ, (∀ i, |u i| ≤ (r : ℤ)) → ∀ μ,
      (∃ c ∈ cset, cb h m k j c = (μ, ofs z u)) ↔ (∃ c' ∈ cset', cb h m' k' j c' = (σ μ, ofs z' (u ∘ σ.symm)))) :
    ∀ u : Fin 4 → ℤ, (∀ i, |u i| ≤ (r : ℤ)) → ∀ μ,
      CmapW cset' bset' W' B' (σ μ) (ofs z' (u ∘ σ.symm)) = CmapW cset bset W B μ (ofs z u) := by
  intro u hu μ
  have hsum : ∀ v : Fin 4 → ℤ, (∀ i, |v i| ≤ ((8 * h + 2 : ℕ) : ℤ)) → ∀ i, |(u + v) i| ≤ (R : ℤ) := fun v hv i => by
    have h1 := hu i
    have h2 := hv i
    rw [Pi.add_apply]
    exact (abs_add_le _ _).trans (by push_cast at h2 ⊢; omega)
  refine CmapW_corr hj hj' cset bset cset' bset' W W' B B' μ (ofs z u) (ofs z' (u ∘ σ.symm)) (8 * h + 2) le_rfl hRn hRn'
    (hV.shift u (8 * h + 2) fun i => by have := hu i; push_cast; omega) (fun v hv ν => ?_) (fun v hv ν => ?_)
    (hcO u hu μ)
  · rw [ofs_ofs, ofs_ofs]; exact hB _ (hsum v hv) ν
  · rw [ofs_ofs, ofs_ofs]; exact hstar _ (hsum v hv) ν

/-- **`B'` of the frame at corresponding bonds of two lattices** (see the module documentation). -/
theorem BprimeW_corr {σ : Equiv.Perm (Fin 4)} (hj : j < k) (hj' : j < k') (cset : Finset (Fin 4 × CoarseL h m k j))
    (bset : Finset (Fin 4 × FineL h m k j)) (cset' : Finset (Fin 4 × CoarseL h m' k' j))
    (bset' : Finset (Fin 4 × FineL h m' k' j)) (rM : ℝ) (W : Config N (nn h m k j)) (W' : Config N (nn h m' k' j))
    (B : Form1 N (nn h m k j)) (B' : Form1 N (nn h m' k' j)) (μ : Fin 4) (z : Site (nn h m k j))
    (z' : Site (nn h m' k' j)) (R : ℕ) (hR : 16 * h + 4 ≤ R)
    (hRn : 2 * ((7 * h + 2 : ℕ) : ℤ) < (nn h m k j : ℤ)) (hRn' : 2 * ((7 * h + 2 : ℕ) : ℤ) < (nn h m' k' j : ℤ))
    (hV : AgreeP σ W W' z z' R)
    (hB : ∀ v : Fin 4 → ℤ, (∀ i, |v i| ≤ (R : ℤ)) → ∀ ν, B' (σ ν) (ofs z' (v ∘ σ.symm)) = B ν (ofs z v))
    (hstar : ∀ v : Fin 4 → ℤ, (∀ i, |v i| ≤ (R : ℤ)) → ∀ ν,
      ((σ ν, ofs z' (v ∘ σ.symm)) ∈ bStarW cset' bset' ↔ (ν, ofs z v) ∈ bStarW cset bset))
    (hcO : ∀ u : Fin 4 → ℤ, (∀ i, |u i| ≤ ((8 * h + 2 : ℕ) : ℤ)) → ∀ μ,
      (∃ c ∈ cset, cb h m k j c = (μ, ofs z u)) ↔ (∃ c' ∈ cset', cb h m' k' j c' = (σ μ, ofs z' (u ∘ σ.symm)))) :
    BprimeW cset' bset' rM W' B' (σ μ) z' = BprimeW cset bset rM W B μ z := by
  have hbox := CmapW_corr_box hj hj' cset bset cset' bset' W W' B B' z z' (8 * h + 2) R (by omega) hRn hRn' hV hB
    hstar hcO
  have h0 := hbox 0 (fun i => by simp only [Pi.zero_apply, abs_zero]; positivity) μ
  have hz0 : (0 : Fin 4 → ℤ) ∘ σ.symm = 0 := rfl
  rw [hz0, ofs_zero, ofs_zero] at h0
  show (CmapW cset' bset' W' B' - hmapW cset' W' _) (σ μ) z' = (CmapW cset bset W B - hmapW cset W _) μ z
  rw [Pi.sub_apply, Pi.sub_apply, Pi.sub_apply, Pi.sub_apply, h0]
  congr 1
  have hc0 := hcO 0 (fun i => by simp only [Pi.zero_apply, abs_zero]; positivity) μ
  rw [hz0, ofs_zero, ofs_zero] at hc0
  by_cases hex : ∃ c ∈ cset, cb h m k j c = (μ, z)
  · obtain ⟨c, hc, hcb⟩ := hex
    obtain ⟨c', hc', hcb'⟩ := hc0.1 ⟨c, hc, hcb⟩
    rw [hmapW_at_of cset' W' _ hj' hc' (b := (σ μ, z')) hcb', hmapW_at_of cset W _ hj hc (b := (μ, z)) hcb]
    obtain ⟨ec, e1⟩ := cmW_of_cb hcb
    obtain ⟨ec', e2⟩ := cmW_of_cb hcb'
    obtain ⟨w₀, hw₀⟩ : ∃ w₀ : Fin 4 → ℤ, w₀ = -(Pi.single μ ((h : ℕ) : ℤ)) := ⟨_, rfl⟩
    rw [← hw₀] at e1
    have hw0 : ∀ i, |w₀ i| ≤ ((h : ℕ) : ℤ) := fun i => by
      rw [hw₀, Pi.neg_apply, abs_neg]
      by_cases hi : i = μ
      · subst hi; rw [Pi.single_eq_same, abs_of_nonneg (Int.natCast_nonneg _)]
      · rw [Pi.single_eq_of_ne hi, abs_zero]; positivity
    have hw : ∀ i, |w₀ i| + ((7 * h + 2 : ℕ) : ℤ) ≤ (R : ℤ) := fun i => by
      have := hw0 i; push_cast; omega
    have hws : w₀ ∘ σ.symm = -(Pi.single (σ μ) ((h : ℕ) : ℤ)) := by rw [hw₀]; exact neg_single_comp_symm σ μ _
    rw [← hws] at e2
    clear hws hw₀
    have hVs := hV.shift w₀ (7 * h + 2) hw
    have hRs : 2 * (((7 * h + 2 : ℕ) : ℕ) : ℤ) < (nn h m k j : ℤ) := hRn
    -- `C B` agrees on the box of the radius `7h + 2` about `c₋`
    have hCB : ∀ v : Fin 4 → ℤ, (∀ i, |v i| ≤ ((7 * h + 2 : ℕ) : ℤ)) → ∀ ν,
        CmapW cset' bset' W' B' (σ ν) (ofs (ofs z' (w₀ ∘ σ.symm)) (v ∘ σ.symm)) = CmapW cset bset W B ν (ofs (ofs z w₀) v) := fun v hv ν => by
      have e : w₀ ∘ σ.symm + v ∘ σ.symm = (w₀ + v) ∘ σ.symm := rfl
      rw [ofs_ofs, ofs_ofs, e]
      refine hbox (w₀ + v) (fun i => ?_) ν
      have h1 := hw0 i
      have h2 := hv i
      rw [Pi.add_apply]
      exact (abs_add_le _ _).trans (by push_cast at h2 ⊢; omega)
    have hD : Dt W' (cm h m' k' j c') c'.1 h (a7 h rM) (CmapW cset' bset' W' B') =
        Dt W (cm h m k j c) c.1 h (a7 h rM) (CmapW cset bset W B) := by
      rw [e1, e2, ec, ec']
      exact Dt_agreeP hVs h le_rfl hRn hRn' μ _ hCB
    have hq : qc W' (cm h m' k' j c') c'.1 h = qc W (cm h m k j c) c.1 h := by
      rw [e1, e2, ec, ec']
      exact qc_agreeP hVs h le_rfl hRn hRn' μ
    show qinvW W' c' (DsetW cset' W' (a7 h rM) (CmapW cset' bset' W' B') c') =
      qinvW W c (DsetW cset W (a7 h rM) (CmapW cset bset W B) c)
    unfold qinvW DsetW
    rw [if_pos hc', if_pos hc, hD, hq]
  · have hex' : ¬ ∃ c' ∈ cset', cb h m' k' j c' = (σ μ, z') := fun h' => hex (hc0.2 h')
    push_neg at hex hex'
    rw [hmapW_at_none cset' W' _ (b := (σ μ, z')) hex', hmapW_at_none cset W _ (b := (μ, z)) hex]

end GridMaps
end CoreLean
