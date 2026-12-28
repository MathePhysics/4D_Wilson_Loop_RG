module

public import CoreLean.UnitFormFamilies
public import CoreLean.GridU9
public import CoreLean.GridU10

@[expose] public section

/-! # `Ĉᵀ` at the image of a bond

At a bond `c` carried by `(μ, z)` whose box of the radius `4h + 1` (at the level `n`) has its fine sites in `X`, the
value of `Ĉᵀ(τ_*μ)` at `τc` is `Σ_{c''}ntr(μ(c'')Ĉ'(δ_{τc}Z)(τc''))` (`chatT_entry`, `sum_transportD`, `tD_single`).
At a bond `c''` carried by `(ν, w)` with `z = w + v`, `|v| ≤ 4h + 1`, the two values of `Ĉ` agree when `Ĉ` is carried
there (the hypothesis `hnear`, which `chat_tr` provides); at the other bonds both vanish, `Ĉ` of data concentrated on
a bond being supported near it (`chat_single_near`) in both settings, `τₙ` being injective near `X` (`τn_inj`). So
`Ĉᵀ` at `τc` is `Ĉᵀ` at `c` (`chatT_tr`).
* `fromBO_lbOf_eq`, `WGrid.chatT_tr`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace GridMaps

open Lattices LatticePaths MultiscaleAverages SequenceAverages SequenceIndex Blocks RetainedUnit
  BlockFormDirichlet.LayerBump

open scoped Classical

variable {N : ℕ}

/-- **A bond of the layers carried by a bond of `𝖻(𝒪)` is `lbOf` of it.** -/
lemma fromBO_lbOf_eq (S : SeqDom) {n : ℕ} (hn : n < S.k) {c : LBond (oldSeq S n)} (hc : FromBO S n c) :
    WalkFamilies.lbOf hn hc.choose hc.choose_spec.1 = c :=
  Subtype.ext hc.choose_spec.2

variable [NeZero N]

namespace WGrid

variable (G : WGrid)

/-- **`Ĉᵀ` at the image of a bond is `Ĉᵀ` at the bond** on the transported data, at a bond `c` with its first end in
`X` whose box of the radius `4h + 2` around the site of `T^{(n)}` under it has its fine sites in `X`, when `Ĉ` of the
data concentrated on `c` is carried at the bonds near `c` (`hnear`). -/
theorem chatT_tr {U : Config N (SequenceAverages.N0 G.T)} {U' : Config N (SequenceAverages.N0 G.T')}
    (μ : LBond G.T → Matrix (Fin N) (Fin N) ℂ) (c : LBond G.T) (hc : initialFine G.T c ∈ G.X)
    (hroom : 4 * hS G.T + 2 ≤ nn (hS G.T) G.T.mT G.T.k G.n)
    (hroom' : 4 * hS G.T' + 2 ≤ nn (hS G.T') G.T'.mT G.T'.k G.n)
    (hbox : ∀ z : Site (nn (hS G.T) G.T.mT G.T.k G.n), upN (hS G.T) G.T.mT G.T.k G.n z = initialFine G.T c →
      ∀ v : Fin 4 → ℤ, (∀ i, |v i| ≤ ((4 * hS G.T + 2 : ℕ) : ℤ)) → upN (hS G.T) G.T.mT G.T.k G.n (ofs z v) ∈ G.X)
    (hsm : ∀ v : Fin 4 → ℤ, (∀ i, |v i| ≤ ((4 * hS G.T + 2 : ℕ) : ℤ)) →
      (∀ i, 2 * |(((2 * hS G.T + 1) ^ G.n : ℕ) : ℤ) * v i| < (SequenceAverages.N0 G.T : ℤ)) ∧
      (∀ i, 2 * |(((2 * hS G.T + 1) ^ G.n : ℕ) : ℤ) * v i| < (SequenceAverages.N0 G.T' : ℤ)))
    (hnear : ∀ (c'' : LBond G.T) (hc'' : initialFine G.T c'' ∈ G.X) (z w : Site (nn (hS G.T) G.T.mT G.T.k G.n)),
      upN (hS G.T) G.T.mT G.T.k G.n z = initialFine G.T c → upN (hS G.T) G.T.mT G.T.k G.n w = initialFine G.T c'' →
      (∃ v : Fin 4 → ℤ, (∀ i, |v i| ≤ ((4 * hS G.T + 1 : ℕ) : ℤ)) ∧ w = ofs z v) → ∀ Z,
      WalkFamilies.chat G.S' G.n (Vq (hS G.T') G.T'.mT G.T'.k U' G.n) (G.transportD (Pi.single c Z))
        (G.lbMap c'' hc'') = WalkFamilies.chat G.S G.n (Vq (hS G.T) G.T.mT G.T.k U G.n) (Pi.single c Z) c'') :
    WalkFamilies.chatT G.S' G.n (Vq (hS G.T') G.T'.mT G.T'.k U' G.n) (G.transportD μ) (G.lbMap c hc) =
      WalkFamilies.chatT G.S G.n (Vq (hS G.T) G.T.mT G.T.k U G.n) μ c := by
  have hhh : hS G.T' = hS G.T := G.hS_eq
  have hbox1 : ∀ z : Site (nn (hS G.T) G.T.mT G.T.k G.n), upN (hS G.T) G.T.mT G.T.k G.n z = initialFine G.T c →
      ∀ v : Fin 4 → ℤ, (∀ i, |v i| ≤ ((4 * hS G.T + 1 : ℕ) : ℤ)) → upN (hS G.T) G.T.mT G.T.k G.n (ofs z v) ∈ G.X :=
    fun z hz v hv => hbox z hz v fun i => (hv i).trans (by push_cast; omega)
  have hsm1 : ∀ v : Fin 4 → ℤ, (∀ i, |v i| ≤ ((4 * hS G.T + 1 : ℕ) : ℤ)) →
      (∀ i, 2 * |(((2 * hS G.T + 1) ^ G.n : ℕ) : ℤ) * v i| < (SequenceAverages.N0 G.T : ℤ)) ∧
      (∀ i, 2 * |(((2 * hS G.T + 1) ^ G.n : ℕ) : ℤ) * v i| < (SequenceAverages.N0 G.T' : ℤ)) :=
    fun v hv => hsm v fun i => (hv i).trans (by push_cast; omega)
  -- the second end of the bond of `T^{(n)}` under `c` lies in `X`
  have hze : ∀ z : Site (nn (hS G.T) G.T.mT G.T.k G.n), upN (hS G.T) G.T.mT G.T.k G.n z = initialFine G.T c →
      upN (hS G.T) G.T.mT G.T.k G.n (ofs z (Pi.single c.1.2.2 1)) ∈ G.X := fun z hz =>
    hbox z hz _ fun i => (abs_single_le_one c.1.2.2 i (c := 1) (by simp)).trans (by push_cast; omega)
  have hcmap := G.fromBO_map_iff c hc hze
  refine mat_eq_of_ntr fun Z => ?_
  rw [ntr_mul_comm, ntr_mul_comm Z]
  -- the values of `Ĉ` of the concentrated data at the bonds
  have hterm : ∀ d : LBond G.T,
      (if h : initialFine G.T d ∈ G.X then WalkFamilies.chat G.S' G.n (Vq (hS G.T') G.T'.mT G.T'.k U' G.n)
        (Pi.single (G.lbMap c hc) Z) (G.lbMap d h) else 0) =
      WalkFamilies.chat G.S G.n (Vq (hS G.T) G.T.mT G.T.k U G.n) (Pi.single c Z) d := by
    intro d
    by_cases hcB : FromBO G.S G.n c
    swap
    · -- `c` carries no bond of `𝖻(𝒪)`, nor does its image: both sides vanish
      have hcB' : ¬ FromBO G.S' G.n (G.lbMap c hc) := fun h => hcB (hcmap.1 h)
      have hR : WalkFamilies.chat G.S G.n (Vq (hS G.T) G.T.mT G.T.k U G.n) (Pi.single c Z) d = 0 := by
        by_contra h0
        obtain ⟨h1, -⟩ := WalkFamilies.chat_single_support G.hn hroom _ c d Z h0
        exact hcB h1
      rw [hR]
      split_ifs with hd
      · by_contra h0
        obtain ⟨h1, -⟩ := WalkFamilies.chat_single_support G.hn' hroom' _ _ _ Z h0
        exact hcB' h1
      · rfl
    -- `c` carries the bond `(μ, z)` of `𝖻(𝒪)`, and its image the bond `(μ, τₙz)`
    have hsc := fromBO_scale (S := G.S) (n := G.n) (c := c) hcB
    obtain ⟨z, hz, hcz, hcz'⟩ := G.lbond_lbOf c hc hsc
    have hzX : upN (hS G.T) G.T.mT G.T.k G.n z ∈ G.X := by rw [hz]; exact hc
    have hb : (c.1.2.2, z) ∈ bO G.S G.n := (fromBO_iff (S := G.S) (n := G.n) (c := c) (b := (c.1.2.2, z)) hcz).1 hcB
    have hb' : (G.τ.σ c.1.2.2, G.τn z) ∈ bO G.S' G.n :=
      (fromBO_iff (S := G.S') (n := G.n) (c := G.lbMap c hc) (b := (G.τ.σ c.1.2.2, G.τn z)) hcz').1 (hcmap.2 hcB)
    have hcz0 : WalkFamilies.lbOf G.hn (c.1.2.2, z) hb = c := Subtype.ext hcz
    have hmap : G.lbMap c hc = WalkFamilies.lbOf G.hn' (G.τ.σ c.1.2.2, G.τn z) hb' := Subtype.ext hcz'.symm
    -- the bonds at which `Ĉ` of the concentrated data does not vanish lie near `z`
    have hfar : ∀ (c'' : LBond G.T), WalkFamilies.chat G.S G.n (Vq (hS G.T) G.T.mT G.T.k U G.n) (Pi.single c Z) c'' ≠ 0 →
        ∃ hb : FromBO G.S G.n c'', ∃ v : Fin 4 → ℤ, (∀ i, |v i| ≤ ((4 * hS G.T + 1 : ℕ) : ℤ)) ∧
          hb.choose.2 = ofs z v := by
      intro c'' h0
      obtain ⟨-, hc''B, -⟩ := WalkFamilies.chat_single_support G.hn hroom _ c c'' Z h0
      refine ⟨hc''B, ?_⟩
      have e'' := fromBO_lbOf_eq G.S G.hn hc''B
      have h1 : WalkFamilies.chat G.S G.n (Vq (hS G.T) G.T.mT G.T.k U G.n)
          (Pi.single (WalkFamilies.lbOf G.hn (c.1.2.2, z) hb) Z)
          (WalkFamilies.lbOf G.hn hc''B.choose hc''B.choose_spec.1) ≠ 0 := by
        rw [e'', hcz0]
        exact h0
      obtain ⟨v, hv, e⟩ := chat_single_near G.S G.hn hroom _ (c.1.2.2, z) hb _ hc''B.choose_spec.1 Z h1
      refine ⟨-v, fun i => by rw [Pi.neg_apply, abs_neg]; exact hv i, ?_⟩
      show hc''B.choose.2 = ofs z (-v)
      rw [show z = ofs hc''B.choose.2 v from e]
      exact (by rw [ofs_ofs, add_neg_cancel, ofs_zero] :
        ofs (ofs hc''B.choose.2 v) (-v) = hc''B.choose.2).symm
    -- a bond of `T^{(n)}` whose image is near `τₙz` is near `z`
    have hpre : ∀ (w : Site (nn (hS G.T) G.T.mT G.T.k G.n)), upN (hS G.T) G.T.mT G.T.k G.n w ∈ G.X →
        ∀ (ν : Fin 4) (hbw' : (ν, G.τn w) ∈ bO G.S' G.n),
        WalkFamilies.chat G.S' G.n (Vq (hS G.T') G.T'.mT G.T'.k U' G.n)
          (Pi.single (WalkFamilies.lbOf G.hn' (G.τ.σ c.1.2.2, G.τn z) hb') Z) (WalkFamilies.lbOf G.hn' (ν, G.τn w) hbw') ≠ 0 →
        ∃ v : Fin 4 → ℤ, (∀ i, |v i| ≤ ((4 * hS G.T + 1 : ℕ) : ℤ)) ∧ w = ofs z v := by
      intro w hwX ν hbw' h1
      obtain ⟨v, hv, e⟩ := chat_single_near G.S' G.hn' hroom' _ _ hb' _ hbw' Z h1
      have hv' : ∀ i, |(-(v ∘ G.τ.σ)) i| ≤ ((4 * hS G.T + 1 : ℕ) : ℤ) := fun i => by
        rw [Pi.neg_apply, abs_neg]
        have := hv (G.τ.σ i)
        have hSS : hS G.S' = hS G.T := G.hS_eq
        rw [hSS] at this
        exact this
      have hτ := G.τn_ofs (-(v ∘ G.τ.σ)) hzX (hbox1 z hz _ hv') (hsm1 _ hv').1 (hsm1 _ hv').2
      have e0 : (-(v ∘ G.τ.σ)) ∘ G.τ.σ.symm = -v := by
        funext i
        exact congrArg (fun j => -v j) (G.τ.σ.apply_symm_apply i)
      have e' : G.τn w = G.τn (ofs z (-(v ∘ G.τ.σ))) := by
        rw [hτ, e0]
        have h2 : G.τn z = ofs (G.τn w) v := e
        rw [h2]
        exact (by rw [ofs_ofs, add_neg_cancel, ofs_zero] : ofs (ofs (G.τn w) v) (-v) = G.τn w).symm
      exact ⟨-(v ∘ G.τ.σ), hv', G.τn_inj hwX (hbox1 z hz _ hv') e'⟩
    by_cases hd : initialFine G.T d ∈ G.X
    · rw [dif_pos hd]
      by_cases hdB : FromBO G.S G.n d
      · have hsd := fromBO_scale (S := G.S) (n := G.n) (c := d) hdB
        obtain ⟨w, hw, hdw, hdw'⟩ := G.lbond_lbOf d hd hsd
        have hwX : upN (hS G.T) G.T.mT G.T.k G.n w ∈ G.X := by rw [hw]; exact hd
        have hbd : (d.1.2.2, w) ∈ bO G.S G.n :=
          (fromBO_iff (S := G.S) (n := G.n) (c := d) (b := (d.1.2.2, w)) hdw).1 hdB
        by_cases hnr : ∃ v : Fin 4 → ℤ, (∀ i, |v i| ≤ ((4 * hS G.T + 1 : ℕ) : ℤ)) ∧ w = ofs z v
        · have hn' := hnear d hd z w hz hw hnr Z
          rw [G.tD_single c hc Z] at hn'
          exact hn'
        · have hR : WalkFamilies.chat G.S G.n (Vq (hS G.T) G.T.mT G.T.k U G.n) (Pi.single c Z) d = 0 := by
            by_contra h0
            obtain ⟨hb2, v, hv, e⟩ := hfar d h0
            refine hnr ⟨v, hv, ?_⟩
            have e1 := fromBO_lbOf_eq G.S G.hn hb2
            have e2 : WalkFamilies.lbOf G.hn (d.1.2.2, w) hbd = d := Subtype.ext hdw
            have e3 := WalkFamilies.bond_eq_of_triple (congrArg Subtype.val (e1.trans e2.symm))
            rw [← e]
            exact (congrArg Prod.snd e3).symm
          rw [hR]
          by_contra h0
          obtain ⟨-, hdB', -⟩ := WalkFamilies.chat_single_support G.hn' hroom' _ _ _ Z h0
          have hbd' : (G.τ.σ d.1.2.2, G.τn w) ∈ bO G.S' G.n :=
            (fromBO_iff (S := G.S') (n := G.n) (c := G.lbMap d hd) (b := (G.τ.σ d.1.2.2, G.τn w)) hdw').1 hdB'
          have hmapd : G.lbMap d hd = WalkFamilies.lbOf G.hn' (G.τ.σ d.1.2.2, G.τn w) hbd' := Subtype.ext hdw'.symm
          have h1 := h0
          rw [hmap, hmapd] at h1
          exact hnr (hpre w hwX (G.τ.σ d.1.2.2) hbd' h1)
      · -- `d` carries no bond of `𝖻(𝒪)`; if its image did, it would lie near `τₙz`, and `d` near `z`
        have hR : WalkFamilies.chat G.S G.n (Vq (hS G.T) G.T.mT G.T.k U G.n) (Pi.single c Z) d = 0 := by
          by_contra h0
          obtain ⟨-, h1, -⟩ := WalkFamilies.chat_single_support G.hn hroom _ c d Z h0
          exact hdB h1
        rw [hR]
        by_contra h0
        obtain ⟨-, hdB', -⟩ := WalkFamilies.chat_single_support G.hn' hroom' _ _ _ Z h0
        have hsd : d.1.1 = G.n := fromBO_scale (S := G.S') (n := G.n) (c := G.lbMap d hd) hdB'
        obtain ⟨w, hw, hdw, hdw'⟩ := G.lbond_lbOf d hd hsd
        have hwX : upN (hS G.T) G.T.mT G.T.k G.n w ∈ G.X := by rw [hw]; exact hd
        have hbd' : (G.τ.σ d.1.2.2, G.τn w) ∈ bO G.S' G.n :=
          (fromBO_iff (S := G.S') (n := G.n) (c := G.lbMap d hd) (b := (G.τ.σ d.1.2.2, G.τn w)) hdw').1 hdB'
        have hmapd : G.lbMap d hd = WalkFamilies.lbOf G.hn' (G.τ.σ d.1.2.2, G.τn w) hbd' := Subtype.ext hdw'.symm
        have h1 := h0
        rw [hmap, hmapd] at h1
        obtain ⟨v, hv, e⟩ := hpre w hwX (G.τ.σ d.1.2.2) hbd' h1
        -- the second end of `(μ_d, w)` lies in the box of the radius `4h + 2`, so `𝖻(𝒪)` corresponds there
        have hwe : upN (hS G.T) G.T.mT G.T.k G.n (ofs w (Pi.single d.1.2.2 1)) ∈ G.X := by
          rw [e, ofs_ofs]
          refine hbox z hz _ fun i => ?_
          have h2 := hv i
          have h3 : |(Pi.single d.1.2.2 (1 : ℤ) : Fin 4 → ℤ) i| ≤ 1 := abs_single_le_one d.1.2.2 i (c := 1) (by simp)
          rw [Pi.add_apply]
          push_cast at h2 ⊢
          exact (abs_add_le _ _).trans (by omega)
        exact hdB ((fromBO_iff (S := G.S) (n := G.n) (c := d) (b := (d.1.2.2, w)) hdw).2
          ((G.bO_corr hwX d.1.2.2 hwe).1 hbd'))
    · rw [dif_neg hd]
      symm
      by_contra h0
      obtain ⟨hb2, v, hv, e⟩ := hfar d h0
      apply hd
      have e1 := fromBO_lbOf_eq G.S G.hn hb2
      have e2 : initialFine G.T d = upN (hS G.T) G.T.mT G.T.k G.n hb2.choose.2 :=
        (congrArg (initialFine G.T) e1).symm.trans (initialFine_lbOf G.S G.hn hb2.choose hb2.choose_spec.1)
      rw [e2, e]
      exact hbox1 z hz v hv
  calc ntr (WalkFamilies.chatT G.S' G.n (Vq (hS G.T') G.T'.mT G.T'.k U' G.n) (G.transportD μ) (G.lbMap c hc) * Z)
      = ∑ d', ntr (G.transportD μ d' * WalkFamilies.chat G.S' G.n (Vq (hS G.T') G.T'.mT G.T'.k U' G.n)
          (Pi.single (G.lbMap c hc) Z) d') := chatT_entry G.S' G.n _ (G.transportD μ) (G.lbMap c hc) Z
    _ = ∑ d, ntr (μ d * (if h : initialFine G.T d ∈ G.X then
          WalkFamilies.chat G.S' G.n (Vq (hS G.T') G.T'.mT G.T'.k U' G.n) (Pi.single (G.lbMap c hc) Z)
            (G.lbMap d h) else 0)) := G.sum_transportD μ _
    _ = ∑ d, ntr (μ d * WalkFamilies.chat G.S G.n (Vq (hS G.T) G.T.mT G.T.k U G.n) (Pi.single c Z) d) :=
        Finset.sum_congr rfl fun d _ => by rw [hterm d]
    _ = ntr (WalkFamilies.chatT G.S G.n (Vq (hS G.T) G.T.mT G.T.k U G.n) μ c * Z) :=
        (chatT_entry G.S G.n _ μ c Z).symm

end WGrid

end GridMaps
end CoreLean
