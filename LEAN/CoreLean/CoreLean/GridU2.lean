module

public import CoreLean.GridU1

@[expose] public section

/-! # The map `C` of the unit form at corresponding bonds of two sequences

`C B = B − h L Q̃ B` on `𝖻^*(𝒪)` (`CmapV`) at a bond `b` of `T^{(n)}`: the restriction of `B` to `𝖻^*(𝒪)` at `b`,
minus `q_c^{-1}((2h+1)Q̃(B|𝖻^*)(c))` for the coarse bond `c ∈ 𝖼(𝒪)` whose central bond is `b`, if there is one, since
the central bonds of different coarse bonds differ (`cb_injective`, `hmapV_at_of`, `hmapV_at_none`). So `C` at
corresponding bonds of two sequences agrees for configurations and forms agreeing on a box around them, when the
bonds of `𝖻^*(𝒪)` in the box correspond and the bond is central for `𝖼(𝒪)` in both sequences or in neither
(`CmapV_corr`; `q_c` and `Q̃` agree by `qc_agree` and `Qpl_agree` at the shifted centres).
* `cb_injective`, `hmapV_at_of`, `hmapV_at_none`, `cm_of_cb`, `CmapV_corr`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace GridMaps

open Lattices LatticePaths RelativeAverage RetainedUnit MultiscaleAverages SequenceAverages

variable {N : ℕ}

section Central

variable (S : SeqDom) (n : ℕ)

/-- **Different coarse bonds have different central bonds.** -/
lemma cb_injective (hn : n < S.k) : Function.Injective (cb (hS S) S.mT S.k n) := by
  intro c₁ c₂ h
  have h1 : c₁.1 = c₂.1 := by
    have := congrArg Prod.fst h
    exact this
  have h2 := congrArg Prod.snd h
  simp only [cb, bZero, cm, h1] at h2
  have h3 : up (hS S) S.mT S.k n c₁.2 = up (hS S) S.mT S.k n c₂.2 := by
    unfold ofs at h2
    exact add_right_cancel h2
  exact Prod.ext h1 (up_injective _ _ _ _ hn h3)

/-- The first end of a coarse bond with the central bond `(μ, z)` is `z − he_μ`. -/
lemma cm_of_cb {c : Fin 4 × Site (nn (hS S) S.mT S.k (n + 1))} {μ : Fin 4} {z : Site (nn (hS S) S.mT S.k n)}
    (h : cb (hS S) S.mT S.k n c = (μ, z)) :
    c.1 = μ ∧ cm (hS S) S.mT S.k n c = ofs z (-(Pi.single μ ((hS S : ℕ) : ℤ))) := by
  have h1 : c.1 = μ := by
    have := congrArg Prod.fst h
    exact this
  have h2 := congrArg Prod.snd h
  simp only [cb, bZero, h1] at h2
  refine ⟨h1, ?_⟩
  rw [← h2, ofs_ofs, add_neg_cancel, ofs_zero]

variable [NeZero N] (V : Config N (nn (hS S) S.mT S.k n)) (D : Fin 4 × Site (nn (hS S) S.mT S.k (n + 1)) →
  Matrix (Fin N) (Fin N) ℂ)

/-- **`hL D` at the central bond of a coarse bond of `𝖼(𝒪)`** is `q_c^{-1}(D(c))`. -/
lemma hmapV_at_of (hn : n < S.k) {c : Fin 4 × Site (nn (hS S) S.mT S.k (n + 1))} (hc : c ∈ cO S n)
    {b : Fin 4 × Site (nn (hS S) S.mT S.k n)} (hb : cb (hS S) S.mT S.k n c = b) :
    hmapV S n V D b.1 b.2 = Ring.inverse (((2 * hS S + 1 : ℕ) : ℂ) • qc V (cm (hS S) S.mT S.k n c) c.1 (hS S))
      (D c) := by
  classical
  unfold hmapV
  rw [Finset.sum_apply, Finset.sum_apply, Finset.sum_eq_single c]
  · subst hb
    simp only [deltaB_apply, and_self, ↓reduceIte]
  · intro c' _ hne
    rw [deltaB_apply, if_neg]
    rintro ⟨e1, e2⟩
    exact hne (cb_injective S n hn ((Prod.ext e1 e2).symm.trans hb.symm))
  · intro hc'
    exact absurd (Finset.mem_filter.2 ⟨Finset.mem_univ _, hc⟩) hc'

/-- **`hL D` vanishes at a bond which is not central for `𝖼(𝒪)`.** -/
lemma hmapV_at_none {b : Fin 4 × Site (nn (hS S) S.mT S.k n)}
    (hb : ∀ c ∈ cO S n, cb (hS S) S.mT S.k n c ≠ b) : hmapV S n V D b.1 b.2 = 0 := by
  classical
  unfold hmapV
  rw [Finset.sum_apply, Finset.sum_apply]
  refine Finset.sum_eq_zero fun c hc => ?_
  rw [deltaB_apply, if_neg]
  rintro ⟨e1, e2⟩
  exact hb c (Finset.mem_filter.1 hc).2 (Prod.ext e1 e2).symm

end Central

section Corr

variable [NeZero N]

/-- **`C` at corresponding bonds of two sequences**: for configurations and forms agreeing on the box of the radius
`R ≥ 8h + 2` around the sites, with the bonds of `𝖻^*(𝒪)` in the box corresponding, the bond central for `𝖼(𝒪)` in
both sequences or in neither, and `2(7h + 2) < N`. -/
theorem CmapV_corr {σ : Equiv.Perm (Fin 4)} (S S' : SeqDom) (n : ℕ) (hn : n < S.k) (hn' : n < S'.k) (hhh : hS S' = hS S)
    (V : Config N (nn (hS S) S.mT S.k n)) (V' : Config N (nn (hS S') S'.mT S'.k n))
    (B : Form1 N (nn (hS S) S.mT S.k n)) (B' : Form1 N (nn (hS S') S'.mT S'.k n)) (μ : Fin 4)
    (z : Site (nn (hS S) S.mT S.k n)) (z' : Site (nn (hS S') S'.mT S'.k n)) (R : ℕ) (hR : 8 * hS S + 2 ≤ R)
    (hRn : 2 * ((7 * hS S + 2 : ℕ) : ℤ) < (nn (hS S) S.mT S.k n : ℤ))
    (hRn' : 2 * ((7 * hS S + 2 : ℕ) : ℤ) < (nn (hS S') S'.mT S'.k n : ℤ))
    (hV : AgreeP σ V V' z z' R)
    (hB : ∀ v : Fin 4 → ℤ, (∀ i, |v i| ≤ (R : ℤ)) → ∀ ν, B' (σ ν) (ofs z' (v ∘ σ.symm)) = B ν (ofs z v))
    (hstar : ∀ v : Fin 4 → ℤ, (∀ i, |v i| ≤ (R : ℤ)) → ∀ ν,
      ((σ ν, ofs z' (v ∘ σ.symm)) ∈ bStarO S' n ↔ (ν, ofs z v) ∈ bStarO S n))
    (hcO : (∃ c ∈ cO S n, cb (hS S) S.mT S.k n c = (μ, z)) ↔ (∃ c' ∈ cO S' n, cb (hS S') S'.mT S'.k n c' = (σ μ, z'))) :
    CmapV S' n V' B' (σ μ) z' = CmapV S n V B μ z := by
  classical
  -- the restrictions to `𝖻^*(𝒪)` agree on the box
  have hBs : ∀ v : Fin 4 → ℤ, (∀ i, |v i| ≤ (R : ℤ)) → ∀ ν,
      restrictStarV S' n B' (σ ν) (ofs z' (v ∘ σ.symm)) = restrictStarV S n B ν (ofs z v) := fun v hv ν => by
    show (if (σ ν, ofs z' (v ∘ σ.symm)) ∈ bStarO S' n then B' (σ ν) (ofs z' (v ∘ σ.symm)) else 0) =
      (if (ν, ofs z v) ∈ bStarO S n then B ν (ofs z v) else 0)
    by_cases h : (ν, ofs z v) ∈ bStarO S n
    · rw [if_pos ((hstar v hv ν).2 h), if_pos h, hB v hv ν]
    · rw [if_neg (fun h' => h ((hstar v hv ν).1 h')), if_neg h]
  show (restrictStarV S' n B' - hmapV S' n V' _) (σ μ) z' = (restrictStarV S n B - hmapV S n V _) μ z
  rw [Pi.sub_apply, Pi.sub_apply, Pi.sub_apply, Pi.sub_apply]
  have h0 := hBs 0 (fun i => by simp) μ
  have hz0 : (0 : Fin 4 → ℤ) ∘ σ.symm = 0 := rfl
  rw [hz0, ofs_zero, ofs_zero] at h0
  rw [h0]
  congr 1
  by_cases hex : ∃ c ∈ cO S n, cb (hS S) S.mT S.k n c = (μ, z)
  · obtain ⟨c, hc, hcb⟩ := hex
    obtain ⟨c', hc', hcb'⟩ := hcO.1 ⟨c, hc, hcb⟩
    rw [hmapV_at_of S' n V' _ hn' hc' (b := (σ μ, z')) hcb', hmapV_at_of S n V _ hn hc (b := (μ, z)) hcb]
    obtain ⟨ec, e1⟩ := cm_of_cb S n hcb
    obtain ⟨ec', e2⟩ := cm_of_cb S' n hcb'
    have hhz : ((hS S' : ℕ) : ℤ) = ((hS S : ℕ) : ℤ) := by rw [hhh]
    rw [hhz] at e2
    set w₀ : Fin 4 → ℤ := -(Pi.single μ ((hS S : ℕ) : ℤ)) with hw₀
    have hw : ∀ i, |w₀ i| + ((7 * hS S + 2 : ℕ) : ℤ) ≤ (R : ℤ) := fun i => by
      have : |w₀ i| ≤ ((hS S : ℕ) : ℤ) := by
        rw [hw₀, Pi.neg_apply, abs_neg]
        by_cases hi : i = μ
        · subst hi; rw [Pi.single_eq_same, abs_of_nonneg (Int.natCast_nonneg _)]
        · rw [Pi.single_eq_of_ne hi, abs_zero]; positivity
      push_cast
      omega
    have hw₀' : -(Pi.single (σ μ) ((hS S : ℕ) : ℤ)) = w₀ ∘ σ.symm := (neg_single_comp_symm σ μ _).symm
    rw [hw₀'] at e2
    have hVs := hV.shift w₀ (7 * hS S + 2) hw
    have hBs' : ∀ v : Fin 4 → ℤ, (∀ i, |v i| ≤ ((7 * hS S + 2 : ℕ) : ℤ)) → ∀ ν,
        restrictStarV S' n B' (σ ν) (ofs (ofs z' (w₀ ∘ σ.symm)) (v ∘ σ.symm)) = restrictStarV S n B ν (ofs (ofs z w₀) v) := fun v hv ν => by
      rw [ofs_ofs, ofs_ofs]
      refine hBs (w₀ + v) (fun i => ?_) ν
      have h1 := hw i
      have h2 := hv i
      rw [Pi.add_apply]
      exact (abs_add_le _ _).trans (by omega)
    have hq : qc V' (cm (hS S') S'.mT S'.k n c') c'.1 (hS S') = qc V (cm (hS S) S.mT S.k n c) c.1 (hS S) := by
      rw [e1, e2, ec, ec']
      exact (congrArg (qc V' (ofs z' (w₀ ∘ σ.symm)) (σ μ)) hhh).trans (qc_agreeP hVs (hS S) le_rfl hRn hRn' μ)
    have hQ : Qt V' (cm (hS S') S'.mT S'.k n c') c'.1 (hS S') (restrictStarV S' n B') =
        Qt V (cm (hS S) S.mT S.k n c) c.1 (hS S) (restrictStarV S n B) := by
      rw [e1, e2, ec, ec']
      exact (congrArg (fun h => Qt V' (ofs z' (w₀ ∘ σ.symm)) (σ μ) h (restrictStarV S' n B')) hhh).trans
        (Qpl_agreeP hVs (hS S) le_rfl hRn hRn' hBs' μ)
    show Ring.inverse (((2 * hS S' + 1 : ℕ) : ℂ) • qc V' (cm (hS S') S'.mT S'.k n c') c'.1 (hS S'))
        ((((2 * hS S' + 1 : ℕ) : ℂ)) • Qt V' (cm (hS S') S'.mT S'.k n c') c'.1 (hS S') (restrictStarV S' n B')) =
      Ring.inverse (((2 * hS S + 1 : ℕ) : ℂ) • qc V (cm (hS S) S.mT S.k n c) c.1 (hS S))
        ((((2 * hS S + 1 : ℕ) : ℂ)) • Qt V (cm (hS S) S.mT S.k n c) c.1 (hS S) (restrictStarV S n B))
    rw [hq, hQ, hhh]
  · have hex' : ¬ ∃ c' ∈ cO S' n, cb (hS S') S'.mT S'.k n c' = (σ μ, z') := fun h => hex (hcO.2 h)
    push Not at hex hex'
    rw [hmapV_at_none S' n V' _ (b := (σ μ, z')) hex', hmapV_at_none S n V _ (b := (μ, z)) hex]

end Corr

end GridMaps
end CoreLean
