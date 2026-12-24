module

public import CoreLean.RemChartW
public import CoreLean.GridU1

@[expose] public section

/-! # The map `C` of the unit form with a frame at corresponding bonds of two lattices

BALABAN_CORE.tex, proof of `prop:localised-action`(ii), the grid maps: "`V_g`, `V_J` are formed from the field, the unit
maps and `ζ_□`, carried". The data `𝔟` of the field are formed with the map `C` of the unit form of a frame `(𝖼', 𝖻')`
(`CmapW`: `C B = B|_{𝖻'^*} − hL Q̃(B|_{𝖻'^*})` with `hL` the sum over the coarse bonds of `𝖼'`). As for the frame of
`𝒪` (`CmapV_corr`): different coarse bonds have different central bonds (`cbW_injective`), so `hL D` at the central
bond of a coarse bond `c ∈ 𝖼'` is `q_c^{-1}D(c)` and vanishes at the bonds which are central for no coarse bond of
`𝖼'` (`hmapW_at_of`, `hmapW_at_none`); hence `C` at corresponding bonds of two lattices agrees for configurations and
forms agreeing on a box of the radius `R ≥ 8h + 2`, when the bonds of `𝖻'^*` in the box correspond and the bond is
central for `𝖼'` in both lattices or in neither (`CmapW_corr`; `q_c` and `Q̃` agree, `qc_agree`, `Qpl_agree`).
* `cbW_injective`, `hmapW_at_of`, `hmapW_at_none`, `cmW_of_cb`, `CmapW_corr`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace GridMaps

open Lattices LatticePaths RelativeAverage RetainedUnit MultiscaleAverages SequenceAverages

variable {N : ℕ}

section Central

variable {h m k j : ℕ}

/-- **Different coarse bonds have different central bonds.** -/
lemma cbW_injective (hj : j < k) : Function.Injective (cb h m k j) := by
  intro c₁ c₂ hc
  have h1 : c₁.1 = c₂.1 := by
    have := congrArg Prod.fst hc
    exact this
  have h2 := congrArg Prod.snd hc
  simp only [cb, bZero, cm, h1] at h2
  have h3 : up h m k j c₁.2 = up h m k j c₂.2 := by
    unfold ofs at h2
    exact add_right_cancel h2
  exact Prod.ext h1 (up_injective _ _ _ _ hj h3)

/-- The first end of a coarse bond with the central bond `(μ, z)` is `z − he_μ`. -/
lemma cmW_of_cb {c : Fin 4 × CoarseL h m k j} {μ : Fin 4} {z : FineL h m k j} (hc : cb h m k j c = (μ, z)) :
    c.1 = μ ∧ cm h m k j c = ofs z (-(Pi.single μ ((h : ℕ) : ℤ))) := by
  have h1 : c.1 = μ := by
    have := congrArg Prod.fst hc
    exact this
  have h2 := congrArg Prod.snd hc
  simp only [cb, bZero, h1] at h2
  refine ⟨h1, ?_⟩
  rw [← h2, ofs_ofs, add_neg_cancel, ofs_zero]

variable [NeZero N] (cset : Finset (Fin 4 × CoarseL h m k j)) (W : Config N (nn h m k j))
  (D : Fin 4 × CoarseL h m k j → Matrix (Fin N) (Fin N) ℂ)

/-- **`hL D` at the central bond of a coarse bond of `𝖼'`** is `q_c^{-1}D(c)`. -/
lemma hmapW_at_of (hj : j < k) {c : Fin 4 × CoarseL h m k j} (hc : c ∈ cset) {b : Fin 4 × FineL h m k j}
    (hb : cb h m k j c = b) : hmapW cset W D b.1 b.2 = qinvW W c (D c) := by
  classical
  unfold hmapW
  rw [Finset.sum_apply, Finset.sum_apply, Finset.sum_eq_single c]
  · subst hb
    simp only [deltaB_apply, and_self, ↓reduceIte]
  · intro c' _ hne
    rw [deltaB_apply, if_neg]
    rintro ⟨e1, e2⟩
    exact hne (cbW_injective hj ((Prod.ext e1 e2).symm.trans hb.symm))
  · intro hc'
    exact absurd hc hc'

/-- **`hL D` vanishes at a bond which is central for no coarse bond of `𝖼'`.** -/
lemma hmapW_at_none {b : Fin 4 × FineL h m k j} (hb : ∀ c ∈ cset, cb h m k j c ≠ b) :
    hmapW cset W D b.1 b.2 = 0 := by
  classical
  unfold hmapW
  rw [Finset.sum_apply, Finset.sum_apply]
  refine Finset.sum_eq_zero fun c hc => ?_
  rw [deltaB_apply, if_neg]
  rintro ⟨e1, e2⟩
  exact hb c hc (Prod.ext e1 e2).symm

end Central

section Corr

variable [NeZero N] {h m k j m' k' : ℕ}

/-- **`C` of the frame at corresponding bonds of two lattices** (see the module documentation). -/
theorem CmapW_corr {σ : Equiv.Perm (Fin 4)} (hj : j < k) (hj' : j < k') (cset : Finset (Fin 4 × CoarseL h m k j))
    (bset : Finset (Fin 4 × FineL h m k j)) (cset' : Finset (Fin 4 × CoarseL h m' k' j))
    (bset' : Finset (Fin 4 × FineL h m' k' j)) (W : Config N (nn h m k j)) (W' : Config N (nn h m' k' j))
    (B : Form1 N (nn h m k j)) (B' : Form1 N (nn h m' k' j)) (μ : Fin 4) (z : Site (nn h m k j))
    (z' : Site (nn h m' k' j)) (R : ℕ) (hR : 8 * h + 2 ≤ R)
    (hRn : 2 * ((7 * h + 2 : ℕ) : ℤ) < (nn h m k j : ℤ)) (hRn' : 2 * ((7 * h + 2 : ℕ) : ℤ) < (nn h m' k' j : ℤ))
    (hV : AgreeP σ W W' z z' R)
    (hB : ∀ v : Fin 4 → ℤ, (∀ i, |v i| ≤ (R : ℤ)) → ∀ ν, B' (σ ν) (ofs z' (v ∘ σ.symm)) = B ν (ofs z v))
    (hstar : ∀ v : Fin 4 → ℤ, (∀ i, |v i| ≤ (R : ℤ)) → ∀ ν,
      ((σ ν, ofs z' (v ∘ σ.symm)) ∈ bStarW cset' bset' ↔ (ν, ofs z v) ∈ bStarW cset bset))
    (hcO : (∃ c ∈ cset, cb h m k j c = (μ, z)) ↔ (∃ c' ∈ cset', cb h m' k' j c' = (σ μ, z'))) :
    CmapW cset' bset' W' B' (σ μ) z' = CmapW cset bset W B μ z := by
  classical
  -- the restrictions to `𝖻'^*` agree on the box
  have hBs : ∀ v : Fin 4 → ℤ, (∀ i, |v i| ≤ (R : ℤ)) → ∀ ν,
      restrictStarW cset' bset' B' (σ ν) (ofs z' (v ∘ σ.symm)) = restrictStarW cset bset B ν (ofs z v) := fun v hv ν => by
    show (if (σ ν, ofs z' (v ∘ σ.symm)) ∈ bStarW cset' bset' then B' (σ ν) (ofs z' (v ∘ σ.symm)) else 0) =
      (if (ν, ofs z v) ∈ bStarW cset bset then B ν (ofs z v) else 0)
    by_cases hb : (ν, ofs z v) ∈ bStarW cset bset
    · rw [if_pos ((hstar v hv ν).2 hb), if_pos hb, hB v hv ν]
    · rw [if_neg (fun h' => hb ((hstar v hv ν).1 h')), if_neg hb]
  show (restrictStarW cset' bset' B' - hmapW cset' W' _) (σ μ) z' = (restrictStarW cset bset B - hmapW cset W _) μ z
  rw [Pi.sub_apply, Pi.sub_apply, Pi.sub_apply, Pi.sub_apply]
  have h0 := hBs 0 (fun i => by simp) μ
  have hz0 : (0 : Fin 4 → ℤ) ∘ σ.symm = 0 := rfl
  rw [hz0, ofs_zero, ofs_zero] at h0
  rw [h0]
  congr 1
  by_cases hex : ∃ c ∈ cset, cb h m k j c = (μ, z)
  · obtain ⟨c, hc, hcb⟩ := hex
    obtain ⟨c', hc', hcb'⟩ := hcO.1 ⟨c, hc, hcb⟩
    rw [hmapW_at_of cset' W' _ hj' hc' (b := (σ μ, z')) hcb', hmapW_at_of cset W _ hj hc (b := (μ, z)) hcb]
    obtain ⟨ec, e1⟩ := cmW_of_cb hcb
    obtain ⟨ec', e2⟩ := cmW_of_cb hcb'
    set w₀ : Fin 4 → ℤ := -(Pi.single μ ((h : ℕ) : ℤ)) with hw₀
    have hw₀' : -(Pi.single (σ μ) ((h : ℕ) : ℤ)) = w₀ ∘ σ.symm := (neg_single_comp_symm σ μ _).symm
    rw [hw₀'] at e2
    have hw : ∀ i, |w₀ i| + ((7 * h + 2 : ℕ) : ℤ) ≤ (R : ℤ) := fun i => by
      have : |w₀ i| ≤ ((h : ℕ) : ℤ) := by
        rw [hw₀, Pi.neg_apply, abs_neg]
        by_cases hi : i = μ
        · subst hi; rw [Pi.single_eq_same, abs_of_nonneg (Int.natCast_nonneg _)]
        · rw [Pi.single_eq_of_ne hi, abs_zero]; positivity
      push_cast
      omega
    have hVs := hV.shift w₀ (7 * h + 2) hw
    have hBs' : ∀ v : Fin 4 → ℤ, (∀ i, |v i| ≤ ((7 * h + 2 : ℕ) : ℤ)) → ∀ ν,
        restrictStarW cset' bset' B' (σ ν) (ofs (ofs z' (w₀ ∘ σ.symm)) (v ∘ σ.symm)) =
          restrictStarW cset bset B ν (ofs (ofs z w₀) v) :=
      fun v hv ν => by
        rw [ofs_ofs, ofs_ofs]
        refine hBs (w₀ + v) (fun i => ?_) ν
        have h1 := hw i
        have h2 := hv i
        rw [Pi.add_apply]
        exact (abs_add_le _ _).trans (by omega)
    have hq : qc W' (cm h m' k' j c') c'.1 h = qc W (cm h m k j c) c.1 h := by
      rw [e1, e2, ec, ec']
      exact qc_agreeP hVs h le_rfl hRn hRn' μ
    have hQ : Qt W' (cm h m' k' j c') c'.1 h (restrictStarW cset' bset' B') =
        Qt W (cm h m k j c) c.1 h (restrictStarW cset bset B) := by
      rw [e1, e2, ec, ec']
      exact Qpl_agreeP hVs h le_rfl hRn hRn' hBs' μ
    show qinvW W' c' ((((2 * h + 1 : ℕ) : ℂ)) • Qt W' (cm h m' k' j c') c'.1 h (restrictStarW cset' bset' B')) =
      qinvW W c ((((2 * h + 1 : ℕ) : ℂ)) • Qt W (cm h m k j c) c.1 h (restrictStarW cset bset B))
    unfold qinvW
    rw [hq, hQ]
  · have hex' : ¬ ∃ c' ∈ cset', cb h m' k' j c' = (σ μ, z') := fun h' => hex (hcO.2 h')
    push_neg at hex hex'
    rw [hmapW_at_none cset' W' _ (b := (σ μ, z')) hex', hmapW_at_none cset W _ (b := (μ, z)) hex]

end Corr

end GridMaps
end CoreLean
