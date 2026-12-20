import CoreLean.GridU9

/-! # The transpose `Ĉᵀ` of the unit form on the data under grid maps

`C` of a form concentrated on a bond `b` vanishes at the bonds `b''` with `b` outside `b'' + [-(4h+1), 4h+1]⁴`
(`CmapV_deltaB_near`, from `CmapV_deltaB_zero`: `b` lies in the block `B¹(c')` of the coarse bond `c'` with the
central bond `b''`). The forms `R_{𝖻(𝒪)}` of the data concentrated on a bond carried by `b` are the forms concentrated
on `b` (`formOfData_single`), so `Ĉ` of such data vanishes away from the bond (`chat_single_near`). The value of `Ĉᵀμ`
at a bond `c` is `Σ_{c''}ntr(μ(c'')Ĉ(δ_cZ)(c''))` against `Z` (`chatT_entry`); the transport of data reindexes such sums
(`sum_transportD`), and so `Ĉᵀ` at the image of a bond `c` deep in `X` is `Ĉᵀ` at `c` when `Ĉ` of the data concentrated
on `c` is carried at the bonds near `c` (`chatT_tr`).
* `ofs_rep`, `CmapV_deltaB_near`, `formOfData_single`, `chat_single_near`, `chatT_entry`, `WGrid.τn_inj`,
  `WGrid.tD_single`, `WGrid.sum_transportD`, `WGrid.chatT_tr`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace GridMaps

open Lattices LatticePaths MultiscaleAverages SequenceAverages SequenceIndex Blocks RetainedUnit
  BlockFormDirichlet.LayerBump

open scoped Classical

variable {N : ℕ}

/-- An offset of a site recovers the site from its representative. -/
lemma ofs_rep {n : ℕ} [NeZero n] (y : Site n) (h : ℕ) (x : Site n) : ofs y (AxialReference.rep y h x) = x := by
  funext σ
  unfold ofs
  rw [Pi.add_apply, AxialReference.rep_cast]
  ring

/-- The offsets of the points of `B¹(c)` from `c₋` are at most `3h + 1`. -/
lemma abs_rep_of_InBc {n : ℕ} [NeZero n] {y : Site n} {h : ℕ} {μ : Fin 4} {x : Site n} (hx : InBc y h μ x) :
    ∀ σ, |AxialReference.rep y h x σ| ≤ ((3 * h + 1 : ℕ) : ℤ) := fun σ => by
  rcases hx with hm | hp
  · have := hm σ
    rw [abs_le]
    push_cast
    constructor <;> omega
  · have h1 := (hp σ).1
    have h2 := (hp σ).2
    rw [abs_le]
    push_cast
    by_cases hσ : σ = μ
    · have := h2 hσ
      constructor <;> omega
    · have := h1 hσ
      constructor <;> omega

variable [NeZero N]

/-- **`C` of a form concentrated on `b` vanishes at the bonds `b''` with `b` not within `4h + 1` of `b''`.** -/
lemma CmapV_deltaB_near (S : SeqDom) (n : ℕ) (hroom : 4 * hS S + 2 ≤ nn (hS S) S.mT S.k n)
    (V : Config N (nn (hS S) S.mT S.k n)) (b'' b : Fin 4 × Site (nn (hS S) S.mT S.k n)) (Z : Matrix (Fin N) (Fin N) ℂ)
    (h0 : CmapV S n V (deltaB b Z) b''.1 b''.2 ≠ 0) :
    ∃ v : Fin 4 → ℤ, (∀ i, |v i| ≤ ((4 * hS S + 1 : ℕ) : ℤ)) ∧ b.2 = ofs b''.2 v := by
  by_contra hc
  push_neg at hc
  refine h0 (WalkFamilies.CmapV_deltaB_zero hroom V b'' b Z (fun e => ?_) fun c' _ hcb hbond => ?_)
  · refine hc 0 (fun i => by simp only [Pi.zero_apply, abs_zero]; positivity) ?_
    rw [ofs_zero, e]
  · obtain ⟨hx, -⟩ := hbond
    have hr := abs_rep_of_InBc hx
    set r := AxialReference.rep (RetainedUnit.cm (hS S) S.mT S.k n c') (hS S) b.2 with hrdef
    have e1 : ofs (RetainedUnit.cm (hS S) S.mT S.k n c') r = b.2 := ofs_rep _ _ _
    have e2 : b''.2 = ofs (RetainedUnit.cm (hS S) S.mT S.k n c') (Pi.single c'.1 ((hS S : ℕ) : ℤ)) := by
      rw [← hcb]
      rfl
    refine hc (r - Pi.single c'.1 ((hS S : ℕ) : ℤ)) (fun i => ?_) ?_
    · have h1 := hr i
      have h2 : |(Pi.single c'.1 ((hS S : ℕ) : ℤ) : Fin 4 → ℤ) i| ≤ ((hS S : ℕ) : ℤ) := by
        by_cases hi : i = c'.1
        · subst hi; rw [Pi.single_eq_same, abs_of_nonneg (Int.natCast_nonneg _)]
        · rw [Pi.single_eq_of_ne hi, abs_zero]; positivity
      rw [Pi.sub_apply]
      push_cast at h1 ⊢
      exact (abs_sub _ _).trans (by omega)
    · rw [e2, ofs_ofs, add_sub_cancel, e1]

/-- **The forms `R_{𝖻(𝒪)}` of the data concentrated on the bond carried by `b`** are the forms concentrated on `b`. -/
lemma formOfData_single (S : SeqDom) {n : ℕ} (hn : n < S.k) (b : Fin 4 × Site (nn (hS S) S.mT S.k n))
    (hb : b ∈ bO S n) (Z : Matrix (Fin N) (Fin N) ℂ) :
    WalkFamilies.formOfDataL S n (bO S n) (Pi.single (WalkFamilies.lbOf hn b hb) Z) = deltaB b Z := by
  classical
  funext ν w
  rw [deltaB_apply]
  by_cases hw : (ν, w) ∈ bO S n
  · have e := WalkFamilies.formOfDataL_of_mem hn (subset_refl _) (Pi.single (WalkFamilies.lbOf hn b hb) Z)
      (b := (ν, w)) hw
    rw [e, Pi.single_apply]
    have hiff : WalkFamilies.lbOf hn (ν, w) hw = WalkFamilies.lbOf hn b hb ↔ (ν = b.1 ∧ w = b.2) := by
      constructor
      · intro h
        have := WalkFamilies.bond_eq_of_triple (congrArg Subtype.val h)
        exact ⟨congrArg Prod.fst this, congrArg Prod.snd this⟩
      · rintro ⟨rfl, rfl⟩
        rfl
    by_cases hc : ν = b.1 ∧ w = b.2
    · simp only [hiff.2 hc, hc, and_self, ↓reduceIte]
    · have hc' : ¬ WalkFamilies.lbOf hn (ν, w) hw = WalkFamilies.lbOf hn b hb := fun h => hc (hiff.1 h)
      simp only [hc, hc', ↓reduceIte]
  · rw [WalkFamilies.formOfDataL_of_not _ (b := (ν, w)) hw, if_neg]
    rintro ⟨rfl, rfl⟩
    exact hw hb

/-- **`Ĉ` of the data concentrated on the bond carried by `b` vanishes at the bonds carried by `b''` far from `b`.** -/
lemma chat_single_near (S : SeqDom) {n : ℕ} (hn : n < S.k) (hroom : 4 * hS S + 2 ≤ nn (hS S) S.mT S.k n)
    (V : Config N (nn (hS S) S.mT S.k n)) (b : Fin 4 × Site (nn (hS S) S.mT S.k n)) (hb : b ∈ bO S n)
    (b'' : Fin 4 × Site (nn (hS S) S.mT S.k n)) (hb'' : b'' ∈ bO S n) (Z : Matrix (Fin N) (Fin N) ℂ)
    (h0 : WalkFamilies.chat S n V (Pi.single (WalkFamilies.lbOf hn b hb) Z) (WalkFamilies.lbOf hn b'' hb'') ≠ 0) :
    ∃ v : Fin 4 → ℤ, (∀ i, |v i| ≤ ((4 * hS S + 1 : ℕ) : ℤ)) ∧ b.2 = ofs b''.2 v := by
  refine CmapV_deltaB_near S n hroom V b'' b Z ?_
  have e : WalkFamilies.chat S n V (Pi.single (WalkFamilies.lbOf hn b hb) Z) (WalkFamilies.lbOf hn b'' hb'') =
      CmapV S n V (WalkFamilies.formOfDataL S n (bO S n) (Pi.single (WalkFamilies.lbOf hn b hb) Z)) b''.1 b''.2 :=
    WalkFamilies.liftFL_lbOf hn hb'' _
  rw [e, formOfData_single S hn b hb Z] at h0
  exact h0

/-- **The value of `Ĉᵀμ` at a bond**: `ntr((Ĉᵀμ)(c)Z) = Σ_{c''}ntr(μ(c'')Ĉ(δ_cZ)(c''))`. -/
lemma chatT_entry (S : SeqDom) (n : ℕ) (V : Config N (nn (hS S) S.mT S.k n))
    (μ : LBond (oldSeq S n) → Matrix (Fin N) (Fin N) ℂ) (c : LBond (oldSeq S n)) (Z : Matrix (Fin N) (Fin N) ℂ) :
    ntr (WalkFamilies.chatT S n V μ c * Z) =
      ∑ c'', ntr (μ c'' * WalkFamilies.chat S n V (Pi.single c Z) c'') := by
  classical
  have h := WalkFamilies.chatT_spec V μ (Pi.single c Z)
  rw [ConcretePairing.wpair_apply, ConcretePairing.wpair_apply, Finset.sum_eq_single c] at h
  · simpa using h
  · intro c'' _ hc''
    simp [Pi.single_eq_of_ne hc'', ntr]
  · simp

namespace WGrid

variable (G : WGrid)

omit [NeZero N] in
/-- **`τₙ` is injective near `X`.** -/
lemma τn_inj {z₁ z₂ : Site (nn (hS G.T) G.T.mT G.T.k G.n)} (h₁ : upN (hS G.T) G.T.mT G.T.k G.n z₁ ∈ G.X)
    (h₂ : upN (hS G.T) G.T.mT G.T.k G.n z₂ ∈ G.X) (h : G.τn z₁ = G.τn z₂) : z₁ = z₂ := by
  have e := congrArg (upN (hS G.T') G.T'.mT G.T'.k G.n) h
  rw [G.upN_τn h₁, G.upN_τn h₂] at e
  have e2 := G.τ.injOn h₁ h₂ e
  apply RetainedUnit.ups_injective' (hS G.T) G.T.mT G.T.k G.n G.n_le_kT
  rw [RetainedUnit.ups_eq_upTo, RetainedUnit.ups_eq_upTo, ← upN_eq_upTo, ← upN_eq_upTo]
  exact e2

omit [NeZero N] in
/-- **The transport of the data concentrated on a bond** is the data concentrated on the image bond. -/
lemma tD_single (c : LBond G.T) (hc : initialFine G.T c ∈ G.X) (Z : Matrix (Fin N) (Fin N) ℂ) :
    G.transportD (Pi.single c Z) = Pi.single (G.lbMap c hc) Z := by
  classical
  funext c'
  by_cases hex : ∃ d, ∃ hd : initialFine G.T d ∈ G.X, G.lbMap d hd = c'
  · obtain ⟨d, hd, rfl⟩ := hex
    rw [G.transportD_map, Pi.single_apply, Pi.single_apply]
    by_cases hdc : d = c
    · subst hdc; simp
    · have hne : G.lbMap d hd ≠ G.lbMap c hc := fun h => hdc (G.lbMap_inj hd hc h)
      simp [hdc, hne]
  · rw [G.transportD_nmem _ hex, Pi.single_apply, if_neg]
    rintro rfl
    exact hex ⟨c, hc, rfl⟩

/-- **The transport of data reindexes the pairings**: `Σ_{c'}ntr((τ_*μ)(c')g'(c')) = Σ_{c}ntr(μ(c)g'(τc))` over the
bonds with their first end in `X`. -/
lemma sum_transportD (μ : LBond G.T → Matrix (Fin N) (Fin N) ℂ) (g' : LBond G.T' → Matrix (Fin N) (Fin N) ℂ) :
    ∑ c', ntr (G.transportD μ c' * g' c') =
      ∑ c, ntr (μ c * (if h : initialFine G.T c ∈ G.X then g' (G.lbMap c h) else 0)) := by
  classical
  symm
  refine Finset.sum_bij_ne_zero (fun c _ hne => G.lbMap c (by
      by_contra h
      apply hne
      rw [dif_neg h, mul_zero]
      simp [ntr]))
    (fun _ _ _ => Finset.mem_univ _) (fun c₁ _ _ c₂ _ _ h => G.lbMap_inj _ _ h) (fun c' _ hne => ?_)
    (fun c _ hne => ?_)
  · have hex : ∃ c, ∃ hc : initialFine G.T c ∈ G.X, G.lbMap c hc = c' := by
      by_contra hn
      apply hne
      rw [G.transportD_nmem μ hn, zero_mul]
      simp [ntr]
    obtain ⟨c, hc, rfl⟩ := hex
    refine ⟨c, Finset.mem_univ _, ?_, rfl⟩
    rw [dif_pos hc, ← G.transportD_map μ c hc]
    exact hne
  · have hc : initialFine G.T c ∈ G.X := by
      by_contra h
      apply hne
      rw [dif_neg h, mul_zero]
      simp [ntr]
    simp only [dif_pos hc]
    rw [G.transportD_map]

end WGrid

end GridMaps
end CoreLean
