module

public import CoreLean.LALevelTransport
public import CoreLean.LABondSites

@[expose] public section

/-! # The frames and the forms of level `n` at corresponding sites

BALABAN_CORE.tex, proof of `prop:localised-action`(ii): the frames `cset ⊂ 𝖼`, `bset ⊂ 𝖻` of the two settings
correspond on the sites over `X̂` (`hbset`, `hcset`). Then the first ends of the central bonds correspond
(`cbImg_corr`), so do the bonds of `𝖻'^* = bset \ b₀(cset)` (`bStar_corr`), and the transported forms of level `n` agree
on the boxes about corresponding sites (`transportN_box`). These are the hypotheses `hB`, `hstar`, `hcO` of
`CmapW_corr_box` and `BprimeW_corr_box` (`frame_box`, `bprime_at`, `cmap_at`), so the Jacobian terms of a bond and
of its image agree at `B` and `τ_*B` (`jacRW_transport_inr`, `jacRW_transport_inl`), when the configurations agree on
the boxes of the radius `radL_n(16h + 4)` and the fine sites of the box of the radius `D ≥ 17h + 4` lie in `X̂`.
* `transportN_box`, `cbImg_corr`, `bStar_corr`, `CmapW_corr_box₂`, `jacRW_corr_inl₂`, `jacRW_corr_inr₂`, `small_mono`,
  `ofs_single_bound`, `frame_box`, `bprime_at`, `cmap_at`, `radL_mono`, `jacRW_transport_inr`, `jacRW_transport_inl`. -/

open Set
open scoped Classical

noncomputable section

namespace CoreLean
namespace GridMaps

open Lattices WalkFamilies SequenceAverages RetainedSmallField SequenceIndex LatticePaths StepCubes RetainedUnit

section TwoH

variable {N : ℕ} [NeZero N]

/-- **`CmapW_corr_box` for two numbers `h` equal as numbers.** -/
theorem CmapW_corr_box₂ {σ : Equiv.Perm (Fin 4)} {h h' m k j m' k' : ℕ} (hhh : h' = h) (hj : j < k) (hj' : j < k')
    (cs : Finset (Fin 4 × CoarseL h m k j)) (bs : Finset (Fin 4 × FineL h m k j))
    (cs' : Finset (Fin 4 × CoarseL h' m' k' j)) (bs' : Finset (Fin 4 × FineL h' m' k' j))
    (W : Config N (MultiscaleAverages.nn h m k j)) (W' : Config N (MultiscaleAverages.nn h' m' k' j))
    (B : Form1 N (MultiscaleAverages.nn h m k j)) (B' : Form1 N (MultiscaleAverages.nn h' m' k' j))
    (z : Site (MultiscaleAverages.nn h m k j)) (z' : Site (MultiscaleAverages.nn h' m' k' j)) (r R : ℕ)
    (hR : r + 8 * h + 2 ≤ R) (hRn : 2 * ((7 * h + 2 : ℕ) : ℤ) < (MultiscaleAverages.nn h m k j : ℤ))
    (hRn' : 2 * ((7 * h + 2 : ℕ) : ℤ) < (MultiscaleAverages.nn h' m' k' j : ℤ))
    (hV : AgreeP σ W W' z z' R)
    (hB : ∀ v : Fin 4 → ℤ, (∀ i, |v i| ≤ (R : ℤ)) → ∀ ν, B' (σ ν) (ofs z' (v ∘ σ.symm)) = B ν (ofs z v))
    (hstar : ∀ v : Fin 4 → ℤ, (∀ i, |v i| ≤ (R : ℤ)) → ∀ ν,
      ((σ ν, ofs z' (v ∘ σ.symm)) ∈ bStarW cs' bs' ↔ (ν, ofs z v) ∈ bStarW cs bs))
    (hcO : ∀ u : Fin 4 → ℤ, (∀ i, |u i| ≤ (r : ℤ)) → ∀ μ,
      (∃ c ∈ cs, cb h m k j c = (μ, ofs z u)) ↔ (∃ c' ∈ cs', cb h' m' k' j c' = (σ μ, ofs z' (u ∘ σ.symm)))) :
    ∀ u : Fin 4 → ℤ, (∀ i, |u i| ≤ (r : ℤ)) → ∀ μ,
      CmapW cs' bs' W' B' (σ μ) (ofs z' (u ∘ σ.symm)) = CmapW cs bs W B μ (ofs z u) := by
  subst hhh
  exact CmapW_corr_box hj hj' cs bs cs' bs' W W' B B' z z' r R hR hRn hRn' hV hB hstar hcO

/-- **`jacRW_corr_inl` for two numbers `h` equal as numbers.** -/
theorem jacRW_corr_inl₂ {σ : Equiv.Perm (Fin 4)} {GG : GaugeGroup N} (hG : GG.LieInput) {h h' m k j m' k' : ℕ} (hhh : h' = h)
    (cs : Finset (Fin 4 × CoarseL h m k j)) (bs : Finset (Fin 4 × FineL h m k j))
    (cs' : Finset (Fin 4 × CoarseL h' m' k' j)) (bs' : Finset (Fin 4 × FineL h' m' k' j)) (rM : ℝ)
    (W : Config N (MultiscaleAverages.nn h m k j)) (W' : Config N (MultiscaleAverages.nn h' m' k' j)) (g : ℝ)
    (c : Fin 4 × CoarseL h m k j) (c' : Fin 4 × CoarseL h' m' k' j) (hc1 : c'.1 = σ c.1) (hcs : c' ∈ cs' ↔ c ∈ cs)
    (hV : AgreeP σ W W' (cm h m k j c) (cm h' m' k' j c') (7 * h + 2))
    (hRn : 2 * ((7 * h + 2 : ℕ) : ℤ) < (MultiscaleAverages.nn h m k j : ℤ))
    (hRn' : 2 * ((7 * h + 2 : ℕ) : ℤ) < (MultiscaleAverages.nn h' m' k' j : ℤ))
    (A : Form1 N (MultiscaleAverages.nn h m k j)) (A' : Form1 N (MultiscaleAverages.nn h' m' k' j))
    (hC : ∀ v : Fin 4 → ℤ, (∀ i, |v i| ≤ ((7 * h + 2 : ℕ) : ℤ)) → ∀ ν,
      CmapW cs' bs' W' ((g : ℂ) • A') (σ ν) (ofs (cm h' m' k' j c') (v ∘ σ.symm)) =
        CmapW cs bs W ((g : ℂ) • A) ν (ofs (cm h m k j c) v)) :
    jacRW hG cs' bs' rM W' g (Sum.inl c') A' = jacRW hG cs bs rM W g (Sum.inl c) A := by
  subst hhh
  exact jacRW_corr_inl hG cs bs cs' bs' rM W W' g c c' hc1 hcs hV hRn hRn' A A' hC

/-- **`jacRW_corr_inr` for two numbers `h` equal as numbers.** -/
theorem jacRW_corr_inr₂ {GG : GaugeGroup N} (hG : GG.LieInput) {h h' m k j m' k' : ℕ} (hhh : h' = h)
    (cs : Finset (Fin 4 × CoarseL h m k j)) (bs : Finset (Fin 4 × FineL h m k j))
    (cs' : Finset (Fin 4 × CoarseL h' m' k' j)) (bs' : Finset (Fin 4 × FineL h' m' k' j)) (rM : ℝ)
    (W : Config N (MultiscaleAverages.nn h m k j)) (W' : Config N (MultiscaleAverages.nn h' m' k' j)) (g : ℝ)
    (b : Fin 4 × FineL h m k j) (b' : Fin 4 × FineL h' m' k' j) (A : Form1 N (MultiscaleAverages.nn h m k j))
    (A' : Form1 N (MultiscaleAverages.nn h' m' k' j))
    (hb : BprimeW cs' bs' rM W' ((g : ℂ) • A') b'.1 b'.2 = BprimeW cs bs rM W ((g : ℂ) • A) b.1 b.2) :
    jacRW hG cs' bs' rM W' g (Sum.inr b') A' = jacRW hG cs bs rM W g (Sum.inr b) A := by
  subst hhh
  exact jacRW_corr_inr hG cs bs cs' bs' rM W W' g b b' A A' hb

end TwoH

namespace WGrid

variable {G : WGrid}

/-- **The transported form agrees on the box about corresponding sites.** -/
lemma transportN_box {N : ℕ} [NeZero N] {z : Site (MultiscaleAverages.nn (hS G.T) G.T.mT G.T.k G.n)} (R : ℕ)
    (hzv : ∀ v : Fin 4 → ℤ, (∀ i, |v i| ≤ (R : ℤ)) → upN (hS G.T) G.T.mT G.T.k G.n (ofs z v) ∈ G.X)
    (hsm : 2 * ((((2 * hS G.T + 1) ^ G.n : ℕ) : ℤ) * (R : ℤ)) < (SequenceAverages.N0 G.T : ℤ))
    (hsm' : 2 * ((((2 * hS G.T + 1) ^ G.n : ℕ) : ℤ) * (R : ℤ)) < (SequenceAverages.N0 G.T' : ℤ))
    (B : Form1 N (MultiscaleAverages.nn (hS G.T) G.T.mT G.T.k G.n)) :
    ∀ v : Fin 4 → ℤ, (∀ i, |v i| ≤ (R : ℤ)) → ∀ ν,
      G.transportNL B (G.τ.σ ν) (ofs (G.τn z) (v ∘ G.τ.σ.symm)) = B ν (ofs z v) := fun v hv ν => by
  have hzX : upN (hS G.T) G.T.mT G.T.k G.n z ∈ G.X := by
    have := hzv 0 (fun i => by rw [Pi.zero_apply, abs_zero]; exact Int.natCast_nonneg _)
    rwa [GridMaps.ofs_zero] at this
  have hp : (0 : ℤ) ≤ (((2 * hS G.T + 1) ^ G.n : ℕ) : ℤ) := Int.natCast_nonneg _
  have hb : ∀ i, |(((2 * hS G.T + 1) ^ G.n : ℕ) : ℤ) * v i| ≤ (((2 * hS G.T + 1) ^ G.n : ℕ) : ℤ) * (R : ℤ) :=
    fun i => by rw [abs_mul, abs_of_nonneg hp]; exact mul_le_mul_of_nonneg_left (hv i) hp
  rw [← G.τn_ofs v hzX (hzv v hv) (fun i => by linarith only [hb i, hsm]) (fun i => by linarith only [hb i, hsm'])]
  exact transportN_τn B (hzv v hv) ν

variable (cset : Finset (Fin 4 × CoarseL (hS G.S) G.S.mT G.S.k G.n))
  (bset : Finset (Fin 4 × FineL (hS G.S) G.S.mT G.S.k G.n))
  (cset' : Finset (Fin 4 × CoarseL (hS G.S') G.S'.mT G.S'.k G.n))
  (bset' : Finset (Fin 4 × FineL (hS G.S') G.S'.mT G.S'.k G.n))
  (hbset : ∀ (μ : Fin 4) (z : Site (MultiscaleAverages.nn (hS G.T) G.T.mT G.T.k G.n)),
    upN (hS G.T) G.T.mT G.T.k G.n z ∈ G.X →
      (((μ, z) : Fin 4 × FineL (hS G.S) G.S.mT G.S.k G.n) ∈ bset ↔
        ((G.τ.σ μ, G.τn z) : Fin 4 × FineL (hS G.S') G.S'.mT G.S'.k G.n) ∈ bset'))
  (hcset : ∀ (μ : Fin 4) (y : Site (MultiscaleAverages.nn (hS G.T) G.T.mT G.T.k (G.n + 1)))
    (y' : Site (MultiscaleAverages.nn (hS G.T') G.T'.mT G.T'.k (G.n + 1))),
    upN (hS G.T) G.T.mT G.T.k G.n (MultiscaleAverages.up (hS G.T) G.T.mT G.T.k G.n y) ∈ G.X →
    MultiscaleAverages.up (hS G.T') G.T'.mT G.T'.k G.n y' = G.τn (MultiscaleAverages.up (hS G.T) G.T.mT G.T.k G.n y) →
      (((μ, y) : Fin 4 × CoarseL (hS G.S) G.S.mT G.S.k G.n) ∈ cset ↔
        ((G.τ.σ μ, y') : Fin 4 × CoarseL (hS G.S') G.S'.mT G.S'.k G.n) ∈ cset'))
  (hsN : 2 * ((((2 * hS G.T + 1) ^ G.n : ℕ) : ℤ) * ((hS G.T : ℕ) : ℤ)) < (SequenceAverages.N0 G.T : ℤ))
  (hsN' : 2 * ((((2 * hS G.T + 1) ^ G.n : ℕ) : ℤ) * ((hS G.T : ℕ) : ℤ)) < (SequenceAverages.N0 G.T' : ℤ))

include hcset hsN hsN' in
/-- **The first ends of the central bonds of the frames correspond.** -/
lemma cbImg_corr (ν : Fin 4) {w : Site (MultiscaleAverages.nn (hS G.T) G.T.mT G.T.k G.n)}
    (hw : upN (hS G.T) G.T.mT G.T.k G.n w ∈ G.X)
    (hw' : upN (hS G.T) G.T.mT G.T.k G.n (ofs w (Pi.single ν (-((hS G.T : ℕ) : ℤ)))) ∈ G.X) :
    (∃ c ∈ cset, RetainedUnit.cb (hS G.S) G.S.mT G.S.k G.n c = (ν, w)) ↔
      (∃ c' ∈ cset', RetainedUnit.cb (hS G.S') G.S'.mT G.S'.k G.n c' = (G.τ.σ ν, G.τn w)) := by
  set hT : ℤ := ((hS G.T : ℕ) : ℤ) with hhT
  have hT0 : (0 : ℤ) ≤ hT := Int.natCast_nonneg _
  set u := ofs w (Pi.single ν (-hT)) with hu
  have hu' : ofs u (Pi.single ν hT) = w := by
    rw [hu, ofs_ofs, ← Pi.single_add, neg_add_cancel, Pi.single_zero, GridMaps.ofs_zero]
  have hτu : G.τn u = ofs (G.τn w) (Pi.single (G.τ.σ ν) (-hT)) :=
    τn_central hsN hsN' ν (-hT) (by rw [abs_neg, abs_of_nonneg hT0]) hw hw'
  constructor
  · rintro ⟨⟨μ, y⟩, hc, e⟩
    have e' : ((μ, ofs (MultiscaleAverages.up (hS G.T) G.T.mT G.T.k G.n y) (Pi.single μ hT)) :
        Fin 4 × Site (MultiscaleAverages.nn (hS G.T) G.T.mT G.T.k G.n)) = (ν, w) := e
    obtain ⟨rfl, e2⟩ := Prod.ext_iff.1 e'
    simp only at e2
    have hyu : MultiscaleAverages.up (hS G.T) G.T.mT G.T.k G.n y = u := by
      rw [hu, ← e2, ofs_ofs, ← Pi.single_add, add_neg_cancel, Pi.single_zero, GridMaps.ofs_zero]
    have huX : upN (hS G.T) G.T.mT G.T.k G.n (MultiscaleAverages.up (hS G.T) G.T.mT G.T.k G.n y) ∈ G.X := by
      rw [hyu]; exact hw'
    have hspec := G.coarseImg_spec y huX
    refine ⟨(G.τ.σ μ, G.coarseImg y), (hcset μ y _ huX hspec).1 hc, ?_⟩
    show ((G.τ.σ μ, ofs (MultiscaleAverages.up (hS G.T') G.T'.mT G.T'.k G.n (G.coarseImg y))
      (Pi.single (G.τ.σ μ) ((hS G.S' : ℕ) : ℤ))) : Fin 4 × Site (MultiscaleAverages.nn (hS G.T') G.T'.mT G.T'.k G.n)) =
        (G.τ.σ μ, G.τn w)
    rw [hS_int, hspec, hyu, ← τn_central hsN hsN' μ hT (by rw [abs_of_nonneg hT0]) hw' (by rw [hu']; exact hw), hu']
  · rintro ⟨⟨μ, y'⟩, hc', e⟩
    have e' : ((μ, ofs (MultiscaleAverages.up (hS G.T') G.T'.mT G.T'.k G.n y') (Pi.single μ ((hS G.S' : ℕ) : ℤ))) :
        Fin 4 × Site (MultiscaleAverages.nn (hS G.T') G.T'.mT G.T'.k G.n)) = (G.τ.σ ν, G.τn w) := e
    rw [hS_int] at e'
    obtain ⟨rfl, e2⟩ := Prod.ext_iff.1 e'
    simp only at e2
    have hτu' : G.τn u = MultiscaleAverages.up (hS G.T') G.T'.mT G.T'.k G.n y' := by
      rw [hτu, ← e2, ofs_ofs, ← Pi.single_add, add_neg_cancel, Pi.single_zero, GridMaps.ofs_zero]
    obtain ⟨y, hy⟩ := (G.range_up_corr hw').2 ⟨y', hτu'.symm⟩
    have hyX : upN (hS G.T) G.T.mT G.T.k G.n (MultiscaleAverages.up (hS G.T) G.T.mT G.T.k G.n y) ∈ G.X := by
      rw [hy]; exact hw'
    refine ⟨(ν, y), (hcset ν y y' hyX (by rw [hy, hτu'])).2 hc', ?_⟩
    show ((ν, ofs (MultiscaleAverages.up (hS G.T) G.T.mT G.T.k G.n y) (Pi.single ν hT)) :
      Fin 4 × Site (MultiscaleAverages.nn (hS G.T) G.T.mT G.T.k G.n)) = (ν, w)
    rw [hy, hu']

include hbset hcset hsN hsN' in
/-- **The bonds of `𝖻'^*` correspond.** -/
lemma bStar_corr (ν : Fin 4) {w : Site (MultiscaleAverages.nn (hS G.T) G.T.mT G.T.k G.n)}
    (hw : upN (hS G.T) G.T.mT G.T.k G.n w ∈ G.X)
    (hw' : upN (hS G.T) G.T.mT G.T.k G.n (ofs w (Pi.single ν (-((hS G.T : ℕ) : ℤ)))) ∈ G.X) :
    ((G.τ.σ ν, G.τn w) ∈ bStarW cset' bset' ↔ (ν, w) ∈ bStarW cset bset) := by
  have h1 := hbset ν w hw
  have h2 := cbImg_corr cset cset' hcset hsN hsN' ν hw hw'
  unfold bStarW
  simp only [Set.mem_image, Finset.mem_coe]
  constructor
  · rintro ⟨hb, hn⟩
    exact ⟨h1.2 hb, fun h => hn (h2.1 h)⟩
  · rintro ⟨hb, hn⟩
    exact ⟨h1.1 hb, fun h => hn (h2.2 h)⟩

/-- A bound `2 P R < N₀` from `2 P D < N₀` and `R ≤ D`. -/
lemma small_mono {P R D N₀ : ℤ} (hP : 0 ≤ P) (hRD : R ≤ D) (h : 2 * (P * D) < N₀) : 2 * (P * R) < N₀ := by
  have := mul_le_mul_of_nonneg_left hRD hP
  linarith only [this, h]

/-- The offsets `v + s e_ν`, `|v| ≤ R`, `|s| ≤ h`, are bounded by `R + h`. -/
lemma ofs_single_bound {v : Fin 4 → ℤ} {R h s : ℤ} (hv : ∀ i, |v i| ≤ R) (hs : |s| ≤ h) (ν : Fin 4) :
    ∀ i, |(v + (Pi.single ν s : Fin 4 → ℤ)) i| ≤ R + h := fun i => by
  rw [Pi.add_apply]
  refine (abs_add_le _ _).trans (add_le_add (hv i) ?_)
  by_cases hi : i = ν
  · subst hi; rw [Pi.single_eq_same]; exact hs
  · rw [Pi.single_eq_of_ne hi, abs_zero]; exact (abs_nonneg s).trans hs

include hbset hcset hsN hsN' in
/-- **The frames correspond on the box of the radius `R` about corresponding sites** (`hstar`, `hcO`), when the fine
sites of the box of the radius `R + h` lie in `X̂`. -/
lemma frame_box {z : Site (MultiscaleAverages.nn (hS G.T) G.T.mT G.T.k G.n)} (D R : ℕ)
    (hz : ∀ v : Fin 4 → ℤ, (∀ i, |v i| ≤ (D : ℤ)) → upN (hS G.T) G.T.mT G.T.k G.n (ofs z v) ∈ G.X)
    (hsD : 2 * ((((2 * hS G.T + 1) ^ G.n : ℕ) : ℤ) * (D : ℤ)) < (SequenceAverages.N0 G.T : ℤ))
    (hsD' : 2 * ((((2 * hS G.T + 1) ^ G.n : ℕ) : ℤ) * (D : ℤ)) < (SequenceAverages.N0 G.T' : ℤ))
    (hRD : R + hS G.T ≤ D) :
    (∀ v : Fin 4 → ℤ, (∀ i, |v i| ≤ (R : ℤ)) → ∀ ν,
      ((G.τ.σ ν, ofs (G.τn z) (v ∘ G.τ.σ.symm)) ∈ bStarW cset' bset' ↔ (ν, ofs z v) ∈ bStarW cset bset)) ∧
    (∀ u : Fin 4 → ℤ, (∀ i, |u i| ≤ (R : ℤ)) → ∀ μ,
      (∃ c ∈ cset, RetainedUnit.cb (hS G.S) G.S.mT G.S.k G.n c = (μ, ofs z u)) ↔
        (∃ c' ∈ cset', RetainedUnit.cb (hS G.S') G.S'.mT G.S'.k G.n c' = (G.τ.σ μ, ofs (G.τn z) (u ∘ G.τ.σ.symm)))) := by
  have hp : (0 : ℤ) ≤ (((2 * hS G.T + 1) ^ G.n : ℕ) : ℤ) := Int.natCast_nonneg _
  have hRD' : (R : ℤ) ≤ (D : ℤ) := by exact_mod_cast (by omega : R ≤ D)
  have hRhD : (R : ℤ) + ((hS G.T : ℕ) : ℤ) ≤ (D : ℤ) := by exact_mod_cast hRD
  have hzX : upN (hS G.T) G.T.mT G.T.k G.n z ∈ G.X := by
    have := hz 0 (fun i => by rw [Pi.zero_apply, abs_zero]; exact Int.natCast_nonneg _)
    rwa [GridMaps.ofs_zero] at this
  -- the offsets of the box: `τ_n(z + v) = τ_n z + v ∘ σ⁻¹`, and `z + v − h e_ν` lies in the deep box
  have key : ∀ v : Fin 4 → ℤ, (∀ i, |v i| ≤ (R : ℤ)) → ∀ ν : Fin 4,
      G.τn (ofs z v) = ofs (G.τn z) (v ∘ G.τ.σ.symm) ∧ upN (hS G.T) G.T.mT G.T.k G.n (ofs z v) ∈ G.X ∧
      upN (hS G.T) G.T.mT G.T.k G.n (ofs (ofs z v) (Pi.single ν (-((hS G.T : ℕ) : ℤ)))) ∈ G.X := fun v hv ν => by
    have hvD : ∀ i, |v i| ≤ (D : ℤ) := fun i => (hv i).trans hRD'
    have hb : ∀ i, |(((2 * hS G.T + 1) ^ G.n : ℕ) : ℤ) * v i| ≤ (((2 * hS G.T + 1) ^ G.n : ℕ) : ℤ) * (D : ℤ) :=
      fun i => by rw [abs_mul, abs_of_nonneg hp]; exact mul_le_mul_of_nonneg_left (hvD i) hp
    refine ⟨G.τn_ofs v hzX (hz v hvD) (fun i => by linarith only [hb i, hsD]) (fun i => by linarith only [hb i, hsD']),
      hz v hvD, ?_⟩
    rw [ofs_ofs]
    refine hz _ fun i => ?_
    have := ofs_single_bound hv (s := -((hS G.T : ℕ) : ℤ)) (h := ((hS G.T : ℕ) : ℤ))
      (by rw [abs_neg, abs_of_nonneg (Int.natCast_nonneg _)]) ν i
    linarith only [this, hRhD]
  refine ⟨fun v hv ν => ?_, fun u hu μ => ?_⟩
  · obtain ⟨e, h1, h2⟩ := key v hv ν
    rw [← e]
    exact bStar_corr cset bset cset' bset' hbset hcset hsN hsN' ν h1 h2
  · obtain ⟨e, h1, h2⟩ := key u hu μ
    rw [← e]
    exact cbImg_corr cset cset' hcset hsN hsN' μ h1 h2

end WGrid

section Terms

variable {N : ℕ} [NeZero N] {G : WGrid}

variable (cset : Finset (Fin 4 × CoarseL (hS G.S) G.S.mT G.S.k G.n))
  (bset : Finset (Fin 4 × FineL (hS G.S) G.S.mT G.S.k G.n))
  (cset' : Finset (Fin 4 × CoarseL (hS G.S') G.S'.mT G.S'.k G.n))
  (bset' : Finset (Fin 4 × FineL (hS G.S') G.S'.mT G.S'.k G.n))
  (hbset : ∀ (μ : Fin 4) (z : Site (MultiscaleAverages.nn (hS G.T) G.T.mT G.T.k G.n)),
    upN (hS G.T) G.T.mT G.T.k G.n z ∈ G.X →
      (((μ, z) : Fin 4 × FineL (hS G.S) G.S.mT G.S.k G.n) ∈ bset ↔
        ((G.τ.σ μ, G.τn z) : Fin 4 × FineL (hS G.S') G.S'.mT G.S'.k G.n) ∈ bset'))
  (hcset : ∀ (μ : Fin 4) (y : Site (MultiscaleAverages.nn (hS G.T) G.T.mT G.T.k (G.n + 1)))
    (y' : Site (MultiscaleAverages.nn (hS G.T') G.T'.mT G.T'.k (G.n + 1))),
    upN (hS G.T) G.T.mT G.T.k G.n (MultiscaleAverages.up (hS G.T) G.T.mT G.T.k G.n y) ∈ G.X →
    MultiscaleAverages.up (hS G.T') G.T'.mT G.T'.k G.n y' = G.τn (MultiscaleAverages.up (hS G.T) G.T.mT G.T.k G.n y) →
      (((μ, y) : Fin 4 × CoarseL (hS G.S) G.S.mT G.S.k G.n) ∈ cset ↔
        ((G.τ.σ μ, y') : Fin 4 × CoarseL (hS G.S') G.S'.mT G.S'.k G.n) ∈ cset'))
  (hsN : 2 * ((((2 * hS G.T + 1) ^ G.n : ℕ) : ℤ) * ((hS G.T : ℕ) : ℤ)) < (SequenceAverages.N0 G.T : ℤ))
  (hsN' : 2 * ((((2 * hS G.T + 1) ^ G.n : ℕ) : ℤ) * ((hS G.T : ℕ) : ℤ)) < (SequenceAverages.N0 G.T' : ℤ))
  (rM g : ℝ) (U : Config N (SequenceAverages.N0 G.T)) (U' : Config N (SequenceAverages.N0 G.T'))
  (hRn : 2 * ((7 * hS G.S + 2 : ℕ) : ℤ) < (MultiscaleAverages.nn (hS G.S) G.S.mT G.S.k G.n : ℤ))
  (hRn' : 2 * ((7 * hS G.S + 2 : ℕ) : ℤ) < (MultiscaleAverages.nn (hS G.S') G.S'.mT G.S'.k G.n : ℤ))

include hbset hcset hsN hsN' hRn hRn' in
/-- **`B'` at the transported form on the box of the radius `r` about corresponding sites.** -/
lemma WGrid.bprime_at {z : Site (MultiscaleAverages.nn (hS G.T) G.T.mT G.T.k G.n)} (r D : ℕ)
    (hz : ∀ v : Fin 4 → ℤ, (∀ i, |v i| ≤ (D : ℤ)) → upN (hS G.T) G.T.mT G.T.k G.n (ofs z v) ∈ G.X)
    (hsD : 2 * ((((2 * hS G.T + 1) ^ G.n : ℕ) : ℤ) * (D : ℤ)) < (SequenceAverages.N0 G.T : ℤ))
    (hsD' : 2 * ((((2 * hS G.T + 1) ^ G.n : ℕ) : ℤ) * (D : ℤ)) < (SequenceAverages.N0 G.T' : ℤ))
    (hRD : r + 16 * hS G.S + 4 + hS G.T ≤ D)
    (hA : AgreeP G.τ.σ U U' (upN (hS G.T) G.T.mT G.T.k G.n z) (G.τ.map (upN (hS G.T) G.T.mT G.T.k G.n z))
      (radL (hS G.T) G.n (r + 16 * hS G.S + 4)))
    (B : Form1 N (MultiscaleAverages.nn (hS G.S) G.S.mT G.S.k G.n)) :
    ∀ u : Fin 4 → ℤ, (∀ i, |u i| ≤ (r : ℤ)) → ∀ μ,
      BprimeW cset' bset' rM (Vq (hS G.T') G.T'.mT G.T'.k U' G.n) ((g : ℂ) • G.transportNL B) (G.τ.σ μ) (ofs (G.τn z) (u ∘ G.τ.σ.symm)) =
        BprimeW cset bset rM (Vq (hS G.T) G.T.mT G.T.k U G.n) ((g : ℂ) • B) μ (ofs z u) := by
  have hp : (0 : ℤ) ≤ (((2 * hS G.T + 1) ^ G.n : ℕ) : ℤ) := Int.natCast_nonneg _
  set R := r + 16 * hS G.S + 4 with hR
  have hRD' : (R : ℤ) ≤ (D : ℤ) := by exact_mod_cast (by omega : R ≤ D)
  have hzX : upN (hS G.T) G.T.mT G.T.k G.n z ∈ G.X := by
    have := hz 0 (fun i => by rw [Pi.zero_apply, abs_zero]; exact Int.natCast_nonneg _)
    rwa [GridMaps.ofs_zero] at this
  obtain ⟨hstar, hcO⟩ := WGrid.frame_box cset bset cset' bset' hbset hcset hsN hsN' D R hz hsD hsD' (by omega)
  have hB := WGrid.transportN_box R (fun v hv => hz v fun i => (hv i).trans hRD') (small_mono hp hRD' hsD)
    (small_mono hp hRD' hsD') B
  have hj : G.n < G.S.k := G.hjk
  have hj' : G.n < G.S'.k := by have := G.hjk; rw [G.hk]; exact this
  exact BprimeW_corr_box₂ G.hS_eq hj hj' cset bset cset' bset' rM _ _ _ _ z (G.τn z) r R le_rfl hRn hRn'
    (G.Vq_agree hzX R hA) (fun v hv ν => congrArg (fun M => (g : ℂ) • M) (hB v hv ν))
    hstar (fun u hu μ => hcO u (fun i => (hu i).trans (by exact_mod_cast (by omega : r + 8 * hS G.S + 2 ≤ R))) μ)

include hbset hcset hsN hsN' hRn hRn' in
/-- **`C` at the transported form on the box of the radius `r` about corresponding sites.** -/
lemma WGrid.cmap_at {z : Site (MultiscaleAverages.nn (hS G.T) G.T.mT G.T.k G.n)} (r D : ℕ)
    (hz : ∀ v : Fin 4 → ℤ, (∀ i, |v i| ≤ (D : ℤ)) → upN (hS G.T) G.T.mT G.T.k G.n (ofs z v) ∈ G.X)
    (hsD : 2 * ((((2 * hS G.T + 1) ^ G.n : ℕ) : ℤ) * (D : ℤ)) < (SequenceAverages.N0 G.T : ℤ))
    (hsD' : 2 * ((((2 * hS G.T + 1) ^ G.n : ℕ) : ℤ) * (D : ℤ)) < (SequenceAverages.N0 G.T' : ℤ))
    (hRD : r + 8 * hS G.S + 2 + hS G.T ≤ D)
    (hA : AgreeP G.τ.σ U U' (upN (hS G.T) G.T.mT G.T.k G.n z) (G.τ.map (upN (hS G.T) G.T.mT G.T.k G.n z))
      (radL (hS G.T) G.n (r + 8 * hS G.S + 2)))
    (B : Form1 N (MultiscaleAverages.nn (hS G.S) G.S.mT G.S.k G.n)) :
    ∀ u : Fin 4 → ℤ, (∀ i, |u i| ≤ (r : ℤ)) → ∀ μ,
      CmapW cset' bset' (Vq (hS G.T') G.T'.mT G.T'.k U' G.n) ((g : ℂ) • G.transportNL B) (G.τ.σ μ) (ofs (G.τn z) (u ∘ G.τ.σ.symm)) =
        CmapW cset bset (Vq (hS G.T) G.T.mT G.T.k U G.n) ((g : ℂ) • B) μ (ofs z u) := by
  have hp : (0 : ℤ) ≤ (((2 * hS G.T + 1) ^ G.n : ℕ) : ℤ) := Int.natCast_nonneg _
  set R := r + 8 * hS G.S + 2 with hR
  have hRD' : (R : ℤ) ≤ (D : ℤ) := by exact_mod_cast (by omega : R ≤ D)
  have hzX : upN (hS G.T) G.T.mT G.T.k G.n z ∈ G.X := by
    have := hz 0 (fun i => by rw [Pi.zero_apply, abs_zero]; exact Int.natCast_nonneg _)
    rwa [GridMaps.ofs_zero] at this
  obtain ⟨hstar, hcO⟩ := WGrid.frame_box cset bset cset' bset' hbset hcset hsN hsN' D R hz hsD hsD' (by omega)
  have hB := WGrid.transportN_box R (fun v hv => hz v fun i => (hv i).trans hRD') (small_mono hp hRD' hsD)
    (small_mono hp hRD' hsD') B
  have hj : G.n < G.S.k := G.hjk
  have hj' : G.n < G.S'.k := by have := G.hjk; rw [G.hk]; exact this
  exact CmapW_corr_box₂ G.hS_eq hj hj' cset bset cset' bset' _ _ _ _ z (G.τn z) r R le_rfl hRn hRn'
    (G.Vq_agree hzX R hA) (fun v hv ν => congrArg (fun M => (g : ℂ) • M) (hB v hv ν))
    hstar (fun u hu μ => hcO u (fun i => (hu i).trans (by exact_mod_cast (by omega : r ≤ R))) μ)

end Terms

/-- `radL` is monotone in the radius. -/
lemma radL_mono (hh : ℕ) : ∀ l {R R' : ℕ}, R ≤ R' → radL hh l R ≤ radL hh l R'
  | 0, _, _, h => h
  | l + 1, R, R', h => by
    show radL hh l ((2 * hh + 1) * R + 5 * hh + (2 * hh + 1) + 1) ≤
      radL hh l ((2 * hh + 1) * R' + 5 * hh + (2 * hh + 1) + 1)
    have := Nat.mul_le_mul_left (2 * hh + 1) h
    exact radL_mono hh l (by omega)

section Jac

variable {N : ℕ} [NeZero N] {G : WGrid} {GG : GaugeGroup N} (hG : GG.LieInput)

variable (cset : Finset (Fin 4 × CoarseL (hS G.S) G.S.mT G.S.k G.n))
  (bset : Finset (Fin 4 × FineL (hS G.S) G.S.mT G.S.k G.n))
  (cset' : Finset (Fin 4 × CoarseL (hS G.S') G.S'.mT G.S'.k G.n))
  (bset' : Finset (Fin 4 × FineL (hS G.S') G.S'.mT G.S'.k G.n))
  (hbset : ∀ (μ : Fin 4) (z : Site (MultiscaleAverages.nn (hS G.T) G.T.mT G.T.k G.n)),
    upN (hS G.T) G.T.mT G.T.k G.n z ∈ G.X →
      (((μ, z) : Fin 4 × FineL (hS G.S) G.S.mT G.S.k G.n) ∈ bset ↔
        ((G.τ.σ μ, G.τn z) : Fin 4 × FineL (hS G.S') G.S'.mT G.S'.k G.n) ∈ bset'))
  (hcset : ∀ (μ : Fin 4) (y : Site (MultiscaleAverages.nn (hS G.T) G.T.mT G.T.k (G.n + 1)))
    (y' : Site (MultiscaleAverages.nn (hS G.T') G.T'.mT G.T'.k (G.n + 1))),
    upN (hS G.T) G.T.mT G.T.k G.n (MultiscaleAverages.up (hS G.T) G.T.mT G.T.k G.n y) ∈ G.X →
    MultiscaleAverages.up (hS G.T') G.T'.mT G.T'.k G.n y' = G.τn (MultiscaleAverages.up (hS G.T) G.T.mT G.T.k G.n y) →
      (((μ, y) : Fin 4 × CoarseL (hS G.S) G.S.mT G.S.k G.n) ∈ cset ↔
        ((G.τ.σ μ, y') : Fin 4 × CoarseL (hS G.S') G.S'.mT G.S'.k G.n) ∈ cset'))
  (hsN : 2 * ((((2 * hS G.T + 1) ^ G.n : ℕ) : ℤ) * ((hS G.T : ℕ) : ℤ)) < (SequenceAverages.N0 G.T : ℤ))
  (hsN' : 2 * ((((2 * hS G.T + 1) ^ G.n : ℕ) : ℤ) * ((hS G.T : ℕ) : ℤ)) < (SequenceAverages.N0 G.T' : ℤ))
  (rM g : ℝ) (U : Config N (SequenceAverages.N0 G.T)) (U' : Config N (SequenceAverages.N0 G.T'))
  (hRn : 2 * ((7 * hS G.S + 2 : ℕ) : ℤ) < (MultiscaleAverages.nn (hS G.S) G.S.mT G.S.k G.n : ℤ))
  (hRn' : 2 * ((7 * hS G.S + 2 : ℕ) : ℤ) < (MultiscaleAverages.nn (hS G.S') G.S'.mT G.S'.k G.n : ℤ))
  (D : ℕ) (hD : 17 * hS G.S + 4 ≤ D)
  (hsD : 2 * ((((2 * hS G.T + 1) ^ G.n : ℕ) : ℤ) * (D : ℤ)) < (SequenceAverages.N0 G.T : ℤ))
  (hsD' : 2 * ((((2 * hS G.T + 1) ^ G.n : ℕ) : ℤ) * (D : ℤ)) < (SequenceAverages.N0 G.T' : ℤ))

include hbset hcset hsN hsN' hRn hRn' hD hsD hsD' in
/-- **The Jacobian term of a bond of `T^{(n)}` and that of its image agree at `B` and `τ_*B`.** -/
theorem WGrid.jacRW_transport_inr {b : Fin 4 × FineL (hS G.S) G.S.mT G.S.k G.n}
    (hz : ∀ v : Fin 4 → ℤ, (∀ i, |v i| ≤ (D : ℤ)) → upN (hS G.T) G.T.mT G.T.k G.n (ofs b.2 v) ∈ G.X)
    (hA : AgreeP G.τ.σ U U' (upN (hS G.T) G.T.mT G.T.k G.n b.2) (G.τ.map (upN (hS G.T) G.T.mT G.T.k G.n b.2))
      (radL (hS G.T) G.n (16 * hS G.S + 4)))
    (B : Form1 N (MultiscaleAverages.nn (hS G.S) G.S.mT G.S.k G.n)) :
    jacRW hG cset' bset' rM (Vq (hS G.T') G.T'.mT G.T'.k U' G.n) g
        (Sum.inr ((G.τ.σ b.1, G.τn b.2) : Fin 4 × FineL (hS G.S') G.S'.mT G.S'.k G.n)) (G.transportNL B) =
      jacRW hG cset bset rM (Vq (hS G.T) G.T.mT G.T.k U G.n) g (Sum.inr b) B := by
  have hST : hS G.T = hS G.S := rfl
  have hb := WGrid.bprime_at cset bset cset' bset' hbset hcset hsN hsN' rM g U U' hRn hRn' (z := b.2) 0 D hz hsD hsD'
    (by omega) (by rw [Nat.zero_add]; exact hA) B 0 (fun i => by simp) b.1
  have hb' := (congrArg (fun w => BprimeW cset' bset' rM (Vq (hS G.T') G.T'.mT G.T'.k U' G.n)
    ((g : ℂ) • G.transportNL B) (G.τ.σ b.1) w) (GridMaps.ofs_zero (G.τn b.2))).symm.trans (hb.trans
      (congrArg (fun w => BprimeW cset bset rM (Vq (hS G.T) G.T.mT G.T.k U G.n) ((g : ℂ) • B) b.1 w)
        (GridMaps.ofs_zero _)))
  exact jacRW_corr_inr₂ hG G.hS_eq cset bset cset' bset' rM _ _ g b _ B (G.transportNL B) hb'

include hbset hcset hsN hsN' hRn hRn' hD hsD hsD' in
/-- **The Jacobian term of a bond of `T^{(n+1)}` and that of its image agree at `B` and `τ_*B`.** -/
theorem WGrid.jacRW_transport_inl {c : Fin 4 × CoarseL (hS G.S) G.S.mT G.S.k G.n}
    (hz : ∀ v : Fin 4 → ℤ, (∀ i, |v i| ≤ (D : ℤ)) →
      upN (hS G.T) G.T.mT G.T.k G.n (ofs (MultiscaleAverages.up (hS G.T) G.T.mT G.T.k G.n c.2) v) ∈ G.X)
    (hA : AgreeP G.τ.σ U U' (upN (hS G.T) G.T.mT G.T.k G.n (MultiscaleAverages.up (hS G.T) G.T.mT G.T.k G.n c.2))
      (G.τ.map (upN (hS G.T) G.T.mT G.T.k G.n (MultiscaleAverages.up (hS G.T) G.T.mT G.T.k G.n c.2)))
      (radL (hS G.T) G.n (16 * hS G.S + 4)))
    (B : Form1 N (MultiscaleAverages.nn (hS G.S) G.S.mT G.S.k G.n)) :
    jacRW hG cset' bset' rM (Vq (hS G.T') G.T'.mT G.T'.k U' G.n) g
        (Sum.inl ((G.τ.σ c.1, G.coarseImg c.2) : Fin 4 × CoarseL (hS G.S') G.S'.mT G.S'.k G.n)) (G.transportNL B) =
      jacRW hG cset bset rM (Vq (hS G.T) G.T.mT G.T.k U G.n) g (Sum.inl c) B := by
  set z : Site (MultiscaleAverages.nn (hS G.T) G.T.mT G.T.k G.n) :=
    MultiscaleAverages.up (hS G.T) G.T.mT G.T.k G.n c.2 with hzdef
  have hzX : upN (hS G.T) G.T.mT G.T.k G.n z ∈ G.X := by
    have := hz 0 (fun i => by rw [Pi.zero_apply, abs_zero]; exact Int.natCast_nonneg _)
    rwa [GridMaps.ofs_zero] at this
  have hspec := G.coarseImg_spec c.2 hzX
  have hST : hS G.T = hS G.S := rfl
  have hA' : AgreeP G.τ.σ U U' (upN (hS G.T) G.T.mT G.T.k G.n z) (G.τ.map (upN (hS G.T) G.T.mT G.T.k G.n z))
      (radL (hS G.T) G.n (7 * hS G.S + 2 + 8 * hS G.S + 2)) := hA.mono (radL_mono _ _ (by omega))
  have hC := WGrid.cmap_at cset bset cset' bset' hbset hcset hsN hsN' g U U' hRn hRn' (z := z) (7 * hS G.S + 2) D hz
    hsD hsD' (by omega) hA' B
  have hV0 := (G.Vq_agree hzX (16 * hS G.S + 4) hA).mono (R' := 7 * hS G.S + 2) (by omega)
  rw [← hspec] at hV0 hC
  refine jacRW_corr_inl₂ hG G.hS_eq cset bset cset' bset' rM _ _ g c
    ((G.τ.σ c.1, G.coarseImg c.2) : Fin 4 × CoarseL (hS G.S') G.S'.mT G.S'.k G.n) rfl ?_ hV0 hRn hRn' B (G.transportNL B) hC
  have h1 := hcset c.1 c.2 (G.coarseImg c.2) hzX hspec
  rw [Prod.mk.eta] at h1
  exact h1.symm

end Jac

end GridMaps
end CoreLean
