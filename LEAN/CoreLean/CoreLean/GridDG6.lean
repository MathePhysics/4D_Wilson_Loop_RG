import CoreLean.GridDG5

/-! # `lem:derived-grid-maps`, DG4–DG5: the correspondence of the layer bonds and of the layer data

The image bonds `(j, τc₋, μ)` (`WGrid.minLbMap`) have the image first ends (`WGrid.initialFine_minLbMap`), the map is
injective (`WGrid.minLbMap_inj`), and every layer bond of the minimal sequence of `Z'` with both ends in `τ(X)` is an
image (`WGrid.minLbMap_surj`). The data of corresponding layer bonds agree for configurations which agree on the boxes
of the radius `radL_j 0` about the first ends (`WGrid.layerData_minLbMap`, from `Mpow_agree`).
-/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace GridMaps

open Lattices WalkFamilies SequenceAverages LatticePaths RetainedSmallField SequenceIndex RetainedUnit RetainedGauge
  BlockFormDirichlet.LayerBump Blocks MultiscaleAverages RetainedVariational

section Gen

variable (S : SeqDom) {m₁ mc m : ℕ} (hm : m ≤ S.k) (hmc : mc ≤ S.mT) (Z : Set (Tor (ellT S.L S.mT)))

/-- A layer bond of the minimal sequence of order `m` has a scale of at most `m`. -/
lemma minSeqG_scale_le (c : LBond (minimalSeq S m₁ mc Z m hm hmc)) : c.1.1 ≤ m := by
  by_contra h
  push Not at h
  obtain ⟨-, -, hΩ, -, -⟩ := c.property
  rw [minimalSeq_Ω_of_lt hm hmc h] at hΩ
  rcases hΩ with h' | h' <;> exact h'.elim

/-- The second end of a layer bond of the minimal sequence, as a shift of the first. -/
lemma minSeqG_end_ef {L : ℕ} (hL : S.L = L) (c : LBond (minimalSeq S m₁ mc Z m hm hmc)) :
    (minimalSeq S m₁ mc Z m hm hmc).ef (ofs (initialFine (minimalSeq S m₁ mc Z m hm hmc) c)
      (Pi.single c.1.2.2 ((L ^ c.1.1 : ℕ) : ℤ))) =
      c.1.2.1 + step (minimalSeq S m₁ mc Z m hm hmc) c.1.1 c.1.2.2 := by
  rw [ef_ofs_single (minimalSeq S m₁ mc Z m hm hmc) (L := L) hL, ef_initialFine]

end Gen

variable {N : ℕ}

namespace WGrid

variable (G : WGrid) {m₁ mc m : ℕ} (hm : m ≤ G.T.k) (hm' : m ≤ G.T'.k) (hmc : mc ≤ G.T.mT)
  (hmc' : mc ≤ G.T'.mT) (Z : Set (Tor (ellT G.T.L G.T.mT))) (Z' : Set (Tor (ellT G.T'.L G.T'.mT)))
  (hΩ : ∀ i, 1 ≤ i → i ≤ m → G.T'.ef ⁻¹' minimalDomain G.T' m₁ mc Z' i =
      G.τ.map '' (G.T.ef ⁻¹' minimalDomain G.T m₁ mc Z i))
  (hΩX : ∀ i, 1 ≤ i → i ≤ m → G.T.ef ⁻¹' minimalDomain G.T m₁ mc Z i ⊆ G.X)
  (hmM : m ≤ G.T.mM + G.n + 1) (hsm : 2 * G.S.L ^ m < SequenceAverages.N0 G.T)
  (hsm' : 2 * G.S.L ^ m < SequenceAverages.N0 G.T')

/-- The first end of the image bond is the image of the first end. -/
lemma initialFine_minLbMap (c : LBond (minimalSeq G.T m₁ mc Z m hm hmc))
    (hc : initialFine (minimalSeq G.T m₁ mc Z m hm hmc) c ∈ G.X)
    (hend : ofs (initialFine (minimalSeq G.T m₁ mc Z m hm hmc) c) (Pi.single c.1.2.2 ((G.S.L ^ c.1.1 : ℕ) : ℤ)) ∈
      G.X) :
    initialFine (minimalSeq G.T' m₁ mc Z' m hm' hmc')
        (G.minLbMap hm hm' hmc hmc' Z Z' hΩ hΩX hmM hsm hsm' c hc hend) =
      G.τ.map (initialFine (minimalSeq G.T m₁ mc Z m hm hmc) c) :=
  SequenceAverages.crd_zero_emb (minimalSeq G.T' m₁ mc Z' m hm' hmc') _

/-- **The image map of the layer bonds is injective.** -/
lemma minLbMap_inj {c d : LBond (minimalSeq G.T m₁ mc Z m hm hmc)}
    (hc : initialFine (minimalSeq G.T m₁ mc Z m hm hmc) c ∈ G.X)
    (hce : ofs (initialFine (minimalSeq G.T m₁ mc Z m hm hmc) c) (Pi.single c.1.2.2 ((G.S.L ^ c.1.1 : ℕ) : ℤ)) ∈
      G.X)
    (hd : initialFine (minimalSeq G.T m₁ mc Z m hm hmc) d ∈ G.X)
    (hde : ofs (initialFine (minimalSeq G.T m₁ mc Z m hm hmc) d) (Pi.single d.1.2.2 ((G.S.L ^ d.1.1 : ℕ) : ℤ)) ∈
      G.X)
    (h : G.minLbMap hm hm' hmc hmc' Z Z' hΩ hΩX hmM hsm hsm' c hc hce =
      G.minLbMap hm hm' hmc hmc' Z Z' hΩ hΩX hmM hsm hsm' d hd hde) : c = d := by
  have h1 := congrArg (initialFine (minimalSeq G.T' m₁ mc Z' m hm' hmc')) h
  rw [G.initialFine_minLbMap, G.initialFine_minLbMap] at h1
  have h2 := G.τ.injOn hc hd h1
  have hy : c.1.2.1 = d.1.2.1 := by rw [← ef_initialFine _ c, ← ef_initialFine _ d, h2]
  have hμ : c.1.2.2 = d.1.2.2 := congrArg (fun c' : LBond (minimalSeq G.T' m₁ mc Z' m hm' hmc') => c'.1.2.2) h
  have hj : c.1.1 = d.1.1 := congrArg (fun c' : LBond (minimalSeq G.T' m₁ mc Z' m hm' hmc') => c'.1.1) h
  exact Subtype.ext (Prod.ext hj (Prod.ext hy hμ))

end WGrid

namespace WGrid

variable (G : WGrid) {m₁ mc m : ℕ} (hm : m ≤ G.T.k) (hm' : m ≤ G.T'.k) (hmc : mc ≤ G.T.mT)
  (hmc' : mc ≤ G.T'.mT) (Z : Set (Tor (ellT G.T.L G.T.mT))) (Z' : Set (Tor (ellT G.T'.L G.T'.mT)))
  (hΩ : ∀ i, 1 ≤ i → i ≤ m → G.T'.ef ⁻¹' minimalDomain G.T' m₁ mc Z' i =
      G.τ.map '' (G.T.ef ⁻¹' minimalDomain G.T m₁ mc Z i))
  (hΩX : ∀ i, 1 ≤ i → i ≤ m → G.T.ef ⁻¹' minimalDomain G.T m₁ mc Z i ⊆ G.X)
  (hmM : m ≤ G.T.mM + G.n + 1) (hsm : 2 * G.S.L ^ m < SequenceAverages.N0 G.T)
  (hsm' : 2 * G.S.L ^ m < SequenceAverages.N0 G.T')

/-- **Every layer bond of the minimal sequence of `Z'` whose ends are images of sites of `X` is an image bond.** -/
theorem minLbMap_surj (c' : LBond (minimalSeq G.T' m₁ mc Z' m hm' hmc')) {x : Site (SequenceAverages.N0 G.T)}
    (hx : x ∈ G.X) (hxe : initialFine (minimalSeq G.T' m₁ mc Z' m hm' hmc') c' = G.τ.map x)
    {y : Site (SequenceAverages.N0 G.T)} (hy : y ∈ G.X)
    (hye : ofs (initialFine (minimalSeq G.T' m₁ mc Z' m hm' hmc') c')
      (Pi.single c'.1.2.2 ((G.S.L ^ c'.1.1 : ℕ) : ℤ)) = G.τ.map y) :
    ∃ c hc hend, G.minLbMap hm hm' hmc hmc' Z Z' hΩ hΩX hmM hsm hsm' c hc hend = c' := by
  have hj : c'.1.1 ≤ m := minSeqG_scale_le G.T' hm' hmc' Z' c'
  have hLj : G.S.L ^ c'.1.1 ≤ G.S.L ^ m := Nat.pow_le_pow_right G.S.Lpos hj
  have hw : ∀ i, 2 * |(Pi.single c'.1.2.2 ((G.S.L ^ c'.1.1 : ℕ) : ℤ) : Fin 4 → ℤ) i| <
      (SequenceAverages.N0 G.T : ℤ) := fun i => by
    by_cases hi : i = c'.1.2.2
    · subst hi; rw [Pi.single_eq_same, abs_of_nonneg (by positivity)]; exact_mod_cast (by omega)
    · rw [Pi.single_eq_of_ne hi, abs_zero, mul_zero]; exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
  have hw' : ∀ i, 2 * |(Pi.single c'.1.2.2 ((G.S.L ^ c'.1.1 : ℕ) : ℤ) : Fin 4 → ℤ) i| <
      (SequenceAverages.N0 G.T' : ℤ) := fun i => by
    by_cases hi : i = c'.1.2.2
    · subst hi; rw [Pi.single_eq_same, abs_of_nonneg (by positivity)]; exact_mod_cast (by omega)
    · rw [Pi.single_eq_of_ne hi, abs_zero, mul_zero]; exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
  -- the second end is the shift of the first
  have hyx : y = ofs x (Pi.single c'.1.2.2 ((G.S.L ^ c'.1.1 : ℕ) : ℤ)) := by
    have e1 : (fun i => (y i - x i).valMinAbs) = Pi.single c'.1.2.2 ((G.S.L ^ c'.1.1 : ℕ) : ℤ) := by
      funext i
      rw [← G.τ.valMinAbs_sub hy hx i, ← hye, ← hxe]
      exact vma_ofs_sub _ _ hw' i
    rw [ofs_vma x y, e1]
  have hdN : G.T.L ^ c'.1.1 ∣ SequenceAverages.N0 G.T := by
    rw [SequenceAverages.N0_eq]
    exact Dvd.dvd.mul_left (pow_dvd_pow _ (by have := hm; show c'.1.1 ≤ G.T.mT + G.T.k; omega)) _
  have hdN' : G.T.L ^ c'.1.1 ∣ SequenceAverages.N0 G.T' := by
    rw [SequenceAverages.N0_eq, show G.T'.L = G.T.L from G.hL]
    exact Dvd.dvd.mul_left (pow_dvd_pow _ (by have := hm'; show c'.1.1 ≤ G.T'.mT + G.T'.k; omega)) _
  have hlat : InLat G.T.L c'.1.1 x := G.τ.inLat_of_map rfl (pow_dvd_pow _ (le_trans hj hmM)) hdN hdN' G.hL hx
    (by rw [← hxe]; exact initialFine_inLat _ c')
  -- the points of the bond of the second sequence
  have e0 : G.T'.ef (G.τ.map x) = c'.1.2.1 := by
    have e := ef_initialFine (minimalSeq G.T' m₁ mc Z' m hm' hmc') c'
    rw [hxe] at e; exact e
  have e2 : G.T'.ef (G.τ.map y) = c'.1.2.1 + step (minimalSeq G.T' m₁ mc Z' m hm' hmc') c'.1.1 c'.1.2.2 := by
    have e := minSeqG_end_ef G.T' hm' hmc' Z' G.hL c'
    rw [hye] at e; exact e
  have e3 : (minimalSeq G.T m₁ mc Z m hm hmc).ef y =
      (minimalSeq G.T m₁ mc Z m hm hmc).ef x + step (minimalSeq G.T m₁ mc Z m hm hmc) c'.1.1 c'.1.2.2 := by
    rw [hyx]; exact ef_ofs_single (minimalSeq G.T m₁ mc Z m hm hmc) (L := G.S.L) rfl _ _ _
  obtain ⟨hk', -, hor', hn1', hn2'⟩ := c'.property
  have hiffx := G.minSeq_Ω_iff hm hm' hmc hmc' Z Z' hΩ hΩX hx
  have hiffy := G.minSeq_Ω_iff hm hm' hmc hmc' Z Z' hΩ hΩX hy
  refine ⟨⟨(c'.1.1, G.T.ef x, c'.1.2.2), ⟨?_, G.T.ef_mem_TL_of hlat, ?_, ?_, ?_⟩⟩, ?_, ?_, ?_⟩
  · show c'.1.1 ≤ G.S.k
    have : G.S'.k = G.S.k := G.hk
    have h' : c'.1.1 ≤ G.S'.k := hk'
    omega
  · rcases hor' with h | h
    · left; exact (hiffx _).2 (e0 ▸ h)
    · right
      have h1 := (hiffy _).2 (e2 ▸ h)
      exact e3 ▸ h1
  · intro h; exact hn1' (e0 ▸ (hiffx _).1 h)
  · intro h
    apply hn2'
    have h1 : (minimalSeq G.T m₁ mc Z m hm hmc).ef y ∈ (minimalSeq G.T m₁ mc Z m hm hmc).Ω (c'.1.1 + 1) := e3 ▸ h
    exact e2 ▸ (hiffy _).1 h1
  · show SequenceAverages.crd (minimalSeq G.T m₁ mc Z m hm hmc) 0 (G.T.ef x) ∈ G.X
    rw [show SequenceAverages.crd (minimalSeq G.T m₁ mc Z m hm hmc) 0 (G.T.ef x) = x from
      SequenceAverages.crd_zero_emb _ x]
    exact hx
  · show ofs (SequenceAverages.crd (minimalSeq G.T m₁ mc Z m hm hmc) 0 (G.T.ef x))
      (Pi.single c'.1.2.2 ((G.S.L ^ c'.1.1 : ℕ) : ℤ)) ∈ G.X
    rw [show SequenceAverages.crd (minimalSeq G.T m₁ mc Z m hm hmc) 0 (G.T.ef x) = x from
      SequenceAverages.crd_zero_emb _ x]
    exact hyx ▸ hy
  · refine Subtype.ext (Prod.ext rfl (Prod.ext ?_ rfl))
    show G.T'.ef (G.τ.map (SequenceAverages.crd (minimalSeq G.T m₁ mc Z m hm hmc) 0 (G.T.ef x))) = c'.1.2.1
    rw [show SequenceAverages.crd (minimalSeq G.T m₁ mc Z m hm hmc) 0 (G.T.ef x) = x from
      SequenceAverages.crd_zero_emb _ x]
    exact e0

end WGrid

namespace WGrid

variable (G : WGrid) {m₁ mc m : ℕ} (hm : m ≤ G.T.k) (hm' : m ≤ G.T'.k) (hmc : mc ≤ G.T.mT)
  (hmc' : mc ≤ G.T'.mT) (Z : Set (Tor (ellT G.T.L G.T.mT))) (Z' : Set (Tor (ellT G.T'.L G.T'.mT)))
  (hΩ : ∀ i, 1 ≤ i → i ≤ m → G.T'.ef ⁻¹' minimalDomain G.T' m₁ mc Z' i =
      G.τ.map '' (G.T.ef ⁻¹' minimalDomain G.T m₁ mc Z i))
  (hΩX : ∀ i, 1 ≤ i → i ≤ m → G.T.ef ⁻¹' minimalDomain G.T m₁ mc Z i ⊆ G.X)
  (hmM : m ≤ G.T.mM + G.n + 1) (hsm : 2 * G.S.L ^ m < SequenceAverages.N0 G.T)
  (hsm' : 2 * G.S.L ^ m < SequenceAverages.N0 G.T')

/-- **The data of corresponding layer bonds agree** for configurations which agree on the boxes of the radius
`radL_j 0` about the first ends. -/
theorem layerData_minLbMap (U : Config N (SequenceAverages.N0 (minimalSeq G.T m₁ mc Z m hm hmc)))
    (U' : Config N (SequenceAverages.N0 (minimalSeq G.T' m₁ mc Z' m hm' hmc')))
    (c : LBond (minimalSeq G.T m₁ mc Z m hm hmc))
    (hc : initialFine (minimalSeq G.T m₁ mc Z m hm hmc) c ∈ G.X)
    (hend : ofs (initialFine (minimalSeq G.T m₁ mc Z m hm hmc) c) (Pi.single c.1.2.2 ((G.S.L ^ c.1.1 : ℕ) : ℤ)) ∈
      G.X)
    (hA : AgreeOn U U' (initialFine (minimalSeq G.T m₁ mc Z m hm hmc) c)
      (initialFine (minimalSeq G.T' m₁ mc Z' m hm' hmc')
        (G.minLbMap hm hm' hmc hmc' Z Z' hΩ hΩX hmM hsm hsm' c hc hend))
      (radL (SequenceAverages.hS (minimalSeq G.T m₁ mc Z m hm hmc)) c.1.1 0)) :
    layerData (minimalSeq G.T' m₁ mc Z' m hm' hmc') U'
        (G.minLbMap hm hm' hmc hmc' Z Z' hΩ hΩX hmM hsm hsm' c hc hend) =
      layerData (minimalSeq G.T m₁ mc Z m hm hmc) U c := by
  have hj : c.1.1 ≤ m := G.minSeq_scale_le hm hmc Z c
  have hjk : c.1.1 ≤ (minimalSeq G.T m₁ mc Z m hm hmc).k := le_trans hj hm
  have hjk' : c.1.1 ≤ (minimalSeq G.T' m₁ mc Z' m hm' hmc').k := le_trans hj hm'
  have hsc : (G.minLbMap hm hm' hmc hmc' Z Z' hΩ hΩX hmM hsm hsm' c hc hend).1.1 = c.1.1 := rfl
  have hup : upN (SequenceAverages.hS (minimalSeq G.T m₁ mc Z m hm hmc)) (minimalSeq G.T m₁ mc Z m hm hmc).mT (minimalSeq G.T m₁ mc Z m hm hmc).k c.1.1 (SequenceAverages.crd (minimalSeq G.T m₁ mc Z m hm hmc) c.1.1 c.1.2.1) =
      initialFine (minimalSeq G.T m₁ mc Z m hm hmc) c := by
    have e : c.1.2.1 = (minimalSeq G.T m₁ mc Z m hm hmc).ef (initialFine (minimalSeq G.T m₁ mc Z m hm hmc) c) := (ef_initialFine _ c).symm
    rw [e]
    exact upN_crd (minimalSeq G.T m₁ mc Z m hm hmc) c.1.1 hjk _ (initialFine_inLat _ c)
  have hup' : upN (SequenceAverages.hS (minimalSeq G.T' m₁ mc Z' m hm' hmc')) (minimalSeq G.T' m₁ mc Z' m hm' hmc').mT (minimalSeq G.T' m₁ mc Z' m hm' hmc').k c.1.1 (SequenceAverages.crd (minimalSeq G.T' m₁ mc Z' m hm' hmc') c.1.1 (G.minLbMap hm hm' hmc hmc' Z Z' hΩ hΩX hmM hsm hsm' c hc hend).1.2.1) =
      initialFine (minimalSeq G.T' m₁ mc Z' m hm' hmc') (G.minLbMap hm hm' hmc hmc' Z Z' hΩ hΩX hmM hsm hsm' c hc hend) := by
    have e : (G.minLbMap hm hm' hmc hmc' Z Z' hΩ hΩX hmM hsm hsm' c hc hend).1.2.1 = (minimalSeq G.T' m₁ mc Z' m hm' hmc').ef (initialFine (minimalSeq G.T' m₁ mc Z' m hm' hmc') (G.minLbMap hm hm' hmc hmc' Z Z' hΩ hΩX hmM hsm hsm' c hc hend)) := (ef_initialFine _ (G.minLbMap hm hm' hmc hmc' Z Z' hΩ hΩX hmM hsm hsm' c hc hend)).symm
    rw [e]
    exact upN_crd (minimalSeq G.T' m₁ mc Z' m hm' hmc') c.1.1 hjk' _ (initialFine_inLat _ (G.minLbMap hm hm' hmc hmc' Z Z' hΩ hΩX hmM hsm hsm' c hc hend))
  have hM := Mpow_agree₂ (SequenceAverages.hS (minimalSeq G.T m₁ mc Z m hm hmc)) (SequenceAverages.hS (minimalSeq G.T' m₁ mc Z' m hm' hmc')) G.hS_eq (fun _ => True)
    (fun W : (Matrix (Fin N) (Fin N) ℂ)ˣ => LogM (W : Matrix (Fin N) (Fin N) ℂ)) U U'
    c.1.1 hjk hjk' (SequenceAverages.crd (minimalSeq G.T m₁ mc Z m hm hmc) c.1.1 c.1.2.1) (SequenceAverages.crd (minimalSeq G.T' m₁ mc Z' m hm' hmc') c.1.1 (G.minLbMap hm hm' hmc hmc' Z Z' hΩ hΩX hmM hsm hsm' c hc hend).1.2.1) 0
    (by rw [hup, hup']; exact hA)
  have h0 := hM 0 (fun i => by simp) c.1.2.2
  rw [GridMaps.ofs_zero, GridMaps.ofs_zero] at h0
  exact h0
end WGrid

end GridMaps
end CoreLean
