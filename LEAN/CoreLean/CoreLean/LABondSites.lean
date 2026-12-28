module

public import CoreLean.LAYSites

@[expose] public section

/-! # The bonds of the Jacobian terms with a given union, and their images

BALABAN_CORE.tex, proof of `lem:remainder-local` and `prop:localised-action`(ii): the Jacobian terms of `𝐕_J(Y)` are
indexed by the bonds `c = (μ, y)` of the frame `cset` of `T^{(n+1)}` and `b = (μ, z)` of `bset` of `T^{(n)}` whose
union (`rUnion`: the cells about the point of the first end of the central bond `b₀(c)`, respectively of `b`) is `Y`.
Under a grid map, `b ↦ (μ, τ_n z)` and `c ↦ (μ, y')` with `up y' = τ_n(up y)` (`range_up_corr`) carry these onto the
bonds of the second frames with the union `cellMap '' Y` (`rBondsEquiv`), when the frames correspond on the sites
over `X̂` (`hbset`, `hcset`: in the core, `τ` carries the bonds of `𝖻^*(Λ)` with both ends in `Z` onto those of
`𝖻^*(Λ')`), the union of a site deep in `X̂` being carried by `site_union`.
* `site_union`, `coarseImg`, `coarseImg_spec`, `site_deep`, `first_end_X`, `τn_central`, `cb_snd`, `rUnion_inr`,
  `rUnion_inl`, `union_eq'`, `union_eq`, `hS_int`, `rbMap`, `rb_inr_fwd`, `rb_inl_fwd`, `rb_inr_pre`, `rb_inl_pre`,
  `rbMap_mem`, `rbMap_inj`, `rbMap_surj`, `rBondsEquiv`, `rBondsEquiv_val`. -/

open Set
open scoped Classical

noncomputable section

namespace CoreLean
namespace GridMaps

open Lattices WalkFamilies SequenceAverages RetainedSmallField SequenceIndex LatticePaths StepCubes RetainedUnit

namespace WGrid

variable {G : WGrid} (hmM : G.S'.mM = G.S.mM) (hn : G.S.mM + G.n ≤ G.T.mT + G.T.k)
  (hn' : G.S.mM + G.n ≤ G.T'.mT + G.T'.k)
  (hvd : G.τ.isId = false → ∀ μ, ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ) ∣ G.τ.v μ)
  (hsm : 2 * (3 * G.S.L ^ (G.S.mM + G.n)) < SequenceAverages.N0 G.T)
  (hsm' : 2 * (3 * G.S.L ^ (G.S.mM + G.n)) < SequenceAverages.N0 G.T')
  (Y : Finset (Tor (ellT G.T.L G.T.mT)))
  (hreg : ∀ c ∈ Y, ∀ w : Fin 4 → ℤ, (∀ i, |w i| ≤ 3 * ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ)) →
    ofs (crd G.T 0 c) w ∈ G.X)

include hmM hn hn' hvd hsm hsm' in
/-- **The union of the image of a site of level `n` deep in `X̂` is the image of its union.** -/
lemma site_union (z : Site (MultiscaleAverages.nn (hS G.T) G.T.mT G.T.k G.n))
    (hX : ∀ w : Fin 4 → ℤ, (∀ i, |w i| ≤ 2 * ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ)) →
      ofs (upN (hS G.T) G.T.mT G.T.k G.n z) w ∈ G.X) :
    StepCubes.ballCells (((G.S'.L ^ G.S'.mM : ℕ) : ℝ) * sp G.S'.L G.S'.k G.n)
        (G.T'.ef (upN (hS G.T') G.T'.mT G.T'.k G.n (G.τn z))) =
      (StepCubes.ballCells (((G.S.L ^ G.S.mM : ℕ) : ℝ) * sp G.S.L G.S.k G.n)
        (G.T.ef (upN (hS G.T) G.T.mT G.T.k G.n z))).image G.cellMap := by
  have hzX : upN (hS G.T) G.T.mT G.T.k G.n z ∈ G.X := by
    have := hX 0 (fun i => by simp)
    rwa [GridMaps.ofs_zero] at this
  rw [G.upN_τn hzX]
  exact ballCells_map hn hn' hmM hvd hzX hX (by omega) (by omega)

variable (G) in
/-- **The image of a coarse site**: a site `y'` of `T'^{(n+1)}` with `up y' = τ_n(up y)` if there is one. -/
def coarseImg (y : Site (MultiscaleAverages.nn (hS G.T) G.T.mT G.T.k (G.n + 1))) :
    Site (MultiscaleAverages.nn (hS G.T') G.T'.mT G.T'.k (G.n + 1)) :=
  if h : ∃ y', MultiscaleAverages.up (hS G.T') G.T'.mT G.T'.k G.n y' =
      G.τn (MultiscaleAverages.up (hS G.T) G.T.mT G.T.k G.n y) then h.choose else 0

/-- `up (coarseImg y) = τ_n(up y)` when the fine site of `up y` lies in `X̂`. -/
lemma coarseImg_spec (y : Site (MultiscaleAverages.nn (hS G.T) G.T.mT G.T.k (G.n + 1)))
    (hy : upN (hS G.T) G.T.mT G.T.k G.n (MultiscaleAverages.up (hS G.T) G.T.mT G.T.k G.n y) ∈ G.X) :
    MultiscaleAverages.up (hS G.T') G.T'.mT G.T'.k G.n (G.coarseImg y) =
      G.τn (MultiscaleAverages.up (hS G.T) G.T.mT G.T.k G.n y) := by
  have hex := (G.range_up_corr hy).1 ⟨y, rfl⟩
  unfold coarseImg
  rw [dif_pos hex]
  exact hex.choose_spec

include hsm hreg in
/-- The fine site of a site of level `n` whose union is `Y` is deep in `X̂`. -/
lemma site_deep (z : Site (MultiscaleAverages.nn (hS G.T) G.T.mT G.T.k G.n))
    (hzY : StepCubes.ballCells (((G.S.L ^ G.S.mM : ℕ) : ℝ) * sp G.S.L G.S.k G.n)
      (RetainedGauge.levelPoint G.S G.n z) = Y) :
    ∀ w : Fin 4 → ℤ, (∀ i, |w i| ≤ 2 * ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ)) →
      ofs (upN (hS G.T) G.T.mT G.T.k G.n z) w ∈ G.X := by
  refine ysite_X Y hreg hsm _ ?_
  rw [← hzY, levelPoint_eq_ef G.S G.n_le_kT z]
  rfl

/-- **The first end of a coarse bond near a deep central site**: if `u + h e_μ` is deep in `X̂`, then the fine site of
`u` lies in `X̂`. -/
lemma first_end_X (hhP : (((2 * hS G.T + 1) ^ G.n : ℕ) : ℤ) * ((hS G.T : ℕ) : ℤ) ≤
      2 * ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ)) (μ : Fin 4)
    {u z₀ : Site (MultiscaleAverages.nn (hS G.T) G.T.mT G.T.k G.n)}
    (hu : ofs u (Pi.single μ ((hS G.T : ℕ) : ℤ)) = z₀)
    (hX : ∀ w : Fin 4 → ℤ, (∀ i, |w i| ≤ 2 * ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ)) →
      ofs (upN (hS G.T) G.T.mT G.T.k G.n z₀) w ∈ G.X) :
    upN (hS G.T) G.T.mT G.T.k G.n u ∈ G.X := by
  have e : u = ofs z₀ (-(Pi.single μ ((hS G.T : ℕ) : ℤ))) := by rw [← hu, ofs_ofs_neg']
  rw [e, upN_ofs _ _ _ _ G.n_le_kT]
  refine hX _ fun i => ?_
  have hp : (0 : ℤ) ≤ (((2 * hS G.T + 1) ^ G.n : ℕ) : ℤ) := Int.natCast_nonneg _
  have hh : (0 : ℤ) ≤ ((hS G.T : ℕ) : ℤ) := Int.natCast_nonneg _
  have h1 : |(-(Pi.single μ ((hS G.T : ℕ) : ℤ) : Fin 4 → ℤ)) i| ≤ ((hS G.T : ℕ) : ℤ) := by
    rw [Pi.neg_apply, abs_neg]
    by_cases hi : i = μ
    · subst hi; rw [Pi.single_eq_same, abs_of_nonneg hh]
    · rw [Pi.single_eq_of_ne hi, abs_zero]; exact hh
  show |(((2 * hS G.T + 1) ^ G.n : ℕ) : ℤ) * (-(Pi.single μ ((hS G.T : ℕ) : ℤ)) : Fin 4 → ℤ) i| ≤ _
  rw [abs_mul, abs_of_nonneg hp]
  exact (mul_le_mul_of_nonneg_left h1 hp).trans hhP

/-- **`τ_n` of the first end of a central bond.** -/
lemma τn_central (hsN : 2 * ((((2 * hS G.T + 1) ^ G.n : ℕ) : ℤ) * ((hS G.T : ℕ) : ℤ)) < (SequenceAverages.N0 G.T : ℤ))
    (hsN' : 2 * ((((2 * hS G.T + 1) ^ G.n : ℕ) : ℤ) * ((hS G.T : ℕ) : ℤ)) < (SequenceAverages.N0 G.T' : ℤ))
    (μ : Fin 4) (s : ℤ) (hs : |s| ≤ ((hS G.T : ℕ) : ℤ)) {u : Site (MultiscaleAverages.nn (hS G.T) G.T.mT G.T.k G.n)}
    (hu : upN (hS G.T) G.T.mT G.T.k G.n u ∈ G.X)
    (hus : upN (hS G.T) G.T.mT G.T.k G.n (ofs u (Pi.single μ s)) ∈ G.X) :
    G.τn (ofs u (Pi.single μ s)) = ofs (G.τn u) (Pi.single (G.τ.σ μ) s) := by
  have hp : (0 : ℤ) ≤ (((2 * hS G.T + 1) ^ G.n : ℕ) : ℤ) := Int.natCast_nonneg _
  have hb : ∀ i, |(((2 * hS G.T + 1) ^ G.n : ℕ) : ℤ) * (Pi.single μ s : Fin 4 → ℤ) i| ≤
      (((2 * hS G.T + 1) ^ G.n : ℕ) : ℤ) * ((hS G.T : ℕ) : ℤ) := fun i => by
    rw [abs_mul, abs_of_nonneg hp]
    refine mul_le_mul_of_nonneg_left ?_ hp
    by_cases hi : i = μ
    · subst hi; rw [Pi.single_eq_same]; exact hs
    · rw [Pi.single_eq_of_ne hi, abs_zero]; exact Int.natCast_nonneg _
  exact (G.τn_ofs _ hu hus (fun i => by linarith only [hb i, hsN]) (fun i => by linarith only [hb i, hsN'])).trans
    (congrArg (ofs _) (single_comp_symm G.τ.σ μ s))

/-- The first end of the central bond of `(μ, y)` is `up y + h e_μ`. -/
lemma cb_snd {S : SeqDom} {n : ℕ} (c : Fin 4 × CoarseL (hS S) S.mT S.k n) :
    (RetainedUnit.cb (hS S) S.mT S.k n c).2 = ofs (MultiscaleAverages.up (hS S) S.mT S.k n c.2) (Pi.single c.1 ((hS S : ℕ) : ℤ)) :=
  rfl

/-- The union of a bond of `T^{(n)}`. -/
lemma rUnion_inr {S : SeqDom} {n : ℕ} (b : Fin 4 × FineL (hS S) S.mT S.k n) :
    rUnion S n (Sum.inr b) = StepCubes.ballCells (((S.L ^ S.mM : ℕ) : ℝ) * sp S.L S.k n)
      (RetainedGauge.levelPoint S n b.2) := rfl

/-- The union of a bond of `T^{(n+1)}`. -/
lemma rUnion_inl {S : SeqDom} {n : ℕ} (c : Fin 4 × CoarseL (hS S) S.mT S.k n) :
    rUnion S n (Sum.inl c) = StepCubes.ballCells (((S.L ^ S.mM : ℕ) : ℝ) * sp S.L S.k n)
      (RetainedGauge.levelPoint S n (ofs (MultiscaleAverages.up (hS S) S.mT S.k n c.2)
        (Pi.single c.1 ((hS S : ℕ) : ℤ)))) := rfl

/-- The union of a site of level `n` of the second setting as a ball of cells about its fine site. -/
lemma union_eq' (z' : Site (MultiscaleAverages.nn (hS G.T') G.T'.mT G.T'.k G.n)) :
    StepCubes.ballCells (((G.S'.L ^ G.S'.mM : ℕ) : ℝ) * sp G.S'.L G.S'.k G.n) (RetainedGauge.levelPoint G.S' G.n z') =
      StepCubes.ballCells (((G.S'.L ^ G.S'.mM : ℕ) : ℝ) * sp G.S'.L G.S'.k G.n)
        (G.T'.ef (upN (hS G.T') G.T'.mT G.T'.k G.n z')) := by
  rw [levelPoint_eq_ef G.S' G.n_le_kT' z']; rfl

/-- The union of a site of level `n` as a ball of cells about its fine site. -/
lemma union_eq (z : Site (MultiscaleAverages.nn (hS G.T) G.T.mT G.T.k G.n)) :
    StepCubes.ballCells (((G.S.L ^ G.S.mM : ℕ) : ℝ) * sp G.S.L G.S.k G.n) (RetainedGauge.levelPoint G.S G.n z) =
      StepCubes.ballCells (((G.S.L ^ G.S.mM : ℕ) : ℝ) * sp G.S.L G.S.k G.n)
        (G.T.ef (upN (hS G.T) G.T.mT G.T.k G.n z)) := by
  rw [levelPoint_eq_ef G.S G.n_le_kT z]; rfl

/-- The numbers `h` of the two settings as integers. -/
lemma hS_int : ((hS G.S' : ℕ) : ℤ) = ((hS G.T : ℕ) : ℤ) := congrArg (fun m : ℕ => (m : ℤ)) G.hS_eq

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
  (hhP : (((2 * hS G.T + 1) ^ G.n : ℕ) : ℤ) * ((hS G.T : ℕ) : ℤ) ≤ 2 * ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ))
  (hsN : 2 * ((((2 * hS G.T + 1) ^ G.n : ℕ) : ℤ) * ((hS G.T : ℕ) : ℤ)) < (SequenceAverages.N0 G.T : ℤ))
  (hsN' : 2 * ((((2 * hS G.T + 1) ^ G.n : ℕ) : ℤ) * ((hS G.T : ℕ) : ℤ)) < (SequenceAverages.N0 G.T' : ℤ))
  (hYL : ∀ c ∈ Y, c ∈ Lat (ellT G.T.L G.T.mT) (piSide (S := G.T) G.S.mM G.n))

variable (G) in
/-- **The map of the bonds**: `(μ, y) ↦ (σμ, y')`, `up y' = τ_n(up y)`, and `(μ, z) ↦ (σμ, τ_n z)`. -/
def rbMap : (Fin 4 × CoarseL (hS G.S) G.S.mT G.S.k G.n) ⊕ (Fin 4 × FineL (hS G.S) G.S.mT G.S.k G.n) →
    (Fin 4 × CoarseL (hS G.S') G.S'.mT G.S'.k G.n) ⊕ (Fin 4 × FineL (hS G.S') G.S'.mT G.S'.k G.n) :=
  Sum.map (fun c => (G.τ.σ c.1, G.coarseImg c.2)) (fun b => (G.τ.σ b.1, G.τn b.2))

include hmM hn hn' hvd hsm hsm' hreg hbset in
lemma rb_inr_fwd {b : Fin 4 × FineL (hS G.S) G.S.mT G.S.k G.n} (hb : b ∈ bset) (hbY : rUnion G.S G.n (Sum.inr b) = Y) :
    ((G.τ.σ b.1, G.τn b.2) : Fin 4 × FineL (hS G.S') G.S'.mT G.S'.k G.n) ∈ bset' ∧
      rUnion G.S' G.n (Sum.inr ((G.τ.σ b.1, G.τn b.2) : Fin 4 × FineL (hS G.S') G.S'.mT G.S'.k G.n)) = Y.image G.cellMap ∧
      upN (hS G.T) G.T.mT G.T.k G.n b.2 ∈ G.X := by
  have hY2 : StepCubes.ballCells (((G.S.L ^ G.S.mM : ℕ) : ℝ) * sp G.S.L G.S.k G.n)
      (G.T.ef (upN (hS G.T) G.T.mT G.T.k G.n b.2)) = Y := (union_eq b.2).symm.trans hbY
  have hd := ysite_X Y hreg hsm _ hY2
  have hzX : upN (hS G.T) G.T.mT G.T.k G.n b.2 ∈ G.X := by
    have := hd 0 (fun i => by simp)
    rwa [GridMaps.ofs_zero] at this
  refine ⟨(hbset b.1 b.2 hzX).1 hb, ?_, hzX⟩
  exact (union_eq' (G.τn b.2)).trans ((site_union hmM hn hn' hvd hsm hsm' b.2 hd).trans
    (congrArg (Finset.image G.cellMap) hY2))

include hmM hn hn' hvd hsm hsm' hreg hcset hhP hsN hsN' in
lemma rb_inl_fwd {c : Fin 4 × CoarseL (hS G.S) G.S.mT G.S.k G.n} (hc : c ∈ cset) (hcY : rUnion G.S G.n (Sum.inl c) = Y) :
    ((G.τ.σ c.1, G.coarseImg c.2) : Fin 4 × CoarseL (hS G.S') G.S'.mT G.S'.k G.n) ∈ cset' ∧
      rUnion G.S' G.n (Sum.inl ((G.τ.σ c.1, G.coarseImg c.2) : Fin 4 × CoarseL (hS G.S') G.S'.mT G.S'.k G.n)) =
        Y.image G.cellMap ∧
      upN (hS G.T) G.T.mT G.T.k G.n (MultiscaleAverages.up (hS G.T) G.T.mT G.T.k G.n c.2) ∈ G.X := by
  set u : Site (MultiscaleAverages.nn (hS G.T) G.T.mT G.T.k G.n) :=
    MultiscaleAverages.up (hS G.T) G.T.mT G.T.k G.n c.2 with hu
  set z₀ := ofs u (Pi.single c.1 ((hS G.T : ℕ) : ℤ)) with hz₀
  have hY2 : StepCubes.ballCells (((G.S.L ^ G.S.mM : ℕ) : ℝ) * sp G.S.L G.S.k G.n)
      (G.T.ef (upN (hS G.T) G.T.mT G.T.k G.n z₀)) = Y := (union_eq z₀).symm.trans hcY
  have hd := ysite_X Y hreg hsm _ hY2
  have hz₀X : upN (hS G.T) G.T.mT G.T.k G.n z₀ ∈ G.X := by
    have := hd 0 (fun i => by simp)
    rwa [GridMaps.ofs_zero] at this
  have huX := first_end_X hhP c.1 hz₀.symm hd
  have hspec := G.coarseImg_spec c.2 huX
  refine ⟨(hcset c.1 c.2 _ huX hspec).1 hc, ?_, huX⟩
  have e1 : (ofs (MultiscaleAverages.up (hS G.T') G.T'.mT G.T'.k G.n (G.coarseImg c.2))
      (Pi.single (G.τ.σ c.1) ((hS G.S' : ℕ) : ℤ)) : Site (MultiscaleAverages.nn (hS G.T') G.T'.mT G.T'.k G.n)) = G.τn z₀ := by
    rw [hS_int, hspec]
    exact (τn_central hsN hsN' c.1 _ (by rw [abs_of_nonneg (Int.natCast_nonneg _)]) huX hz₀X).symm
  exact (congrArg (fun w => StepCubes.ballCells (((G.S'.L ^ G.S'.mM : ℕ) : ℝ) * sp G.S'.L G.S'.k G.n)
    (RetainedGauge.levelPoint G.S' G.n w)) e1).trans ((union_eq' (G.τn z₀)).trans
      ((site_union hmM hn hn' hvd hsm hsm' z₀ hd).trans (congrArg (Finset.image G.cellMap) hY2)))

include hmM hn hn' hvd hsm hsm' hreg hbset hYL in
lemma rb_inr_pre {b' : Fin 4 × FineL (hS G.S') G.S'.mT G.S'.k G.n} (hb' : b' ∈ bset')
    (hb'Y : rUnion G.S' G.n (Sum.inr b') = Y.image G.cellMap) :
    ∃ b ∈ bset, rUnion G.S G.n (Sum.inr b) = Y ∧
      ((G.τ.σ b.1, G.τn b.2) : Fin 4 × FineL (hS G.S') G.S'.mT G.S'.k G.n) = b' := by
  obtain ⟨z, hτz, hd, hY2⟩ := site_pre hmM hn hn' hvd hsm hsm' Y hreg hYL b'.2 ((union_eq' b'.2).symm.trans hb'Y)
  have hzX : upN (hS G.T) G.T.mT G.T.k G.n z ∈ G.X := by
    have := hd 0 (fun i => by simp)
    rwa [GridMaps.ofs_zero] at this
  refine ⟨(G.τ.σ.symm b'.1, z), (hbset _ z hzX).2 (by rw [Equiv.apply_symm_apply, hτz]; exact hb'), ?_, ?_⟩
  · exact (union_eq z).trans hY2
  · show ((G.τ.σ (G.τ.σ.symm b'.1), G.τn z) : Fin 4 × FineL (hS G.S') G.S'.mT G.S'.k G.n) = b'
    rw [Equiv.apply_symm_apply, hτz]

include hmM hn hn' hvd hsm hsm' hreg hcset hhP hsN hsN' hYL in
lemma rb_inl_pre {c' : Fin 4 × CoarseL (hS G.S') G.S'.mT G.S'.k G.n} (hc' : c' ∈ cset')
    (hc'Y : rUnion G.S' G.n (Sum.inl c') = Y.image G.cellMap) :
    ∃ c ∈ cset, rUnion G.S G.n (Sum.inl c) = Y ∧
      ((G.τ.σ c.1, G.coarseImg c.2) : Fin 4 × CoarseL (hS G.S') G.S'.mT G.S'.k G.n) = c' := by
  obtain ⟨μ, hμ⟩ := G.τ.σ.surjective c'.1
  set hT : ℤ := ((hS G.T : ℕ) : ℤ) with hhT
  set z₀' : Site (MultiscaleAverages.nn (hS G.T') G.T'.mT G.T'.k G.n) :=
    ofs (MultiscaleAverages.up (hS G.T') G.T'.mT G.T'.k G.n c'.2) (Pi.single (G.τ.σ μ) hT) with hz₀'
  have hY' : StepCubes.ballCells (((G.S'.L ^ G.S'.mM : ℕ) : ℝ) * sp G.S'.L G.S'.k G.n)
      (G.T'.ef (upN (hS G.T') G.T'.mT G.T'.k G.n z₀')) = Y.image G.cellMap := by
    have h1 := hc'Y
    rw [rUnion_inl, hS_int, ← hμ] at h1
    exact (union_eq' z₀').symm.trans h1
  obtain ⟨z₀, hτz, hd, hY2⟩ := site_pre hmM hn hn' hvd hsm hsm' Y hreg hYL z₀' hY'
  have hz₀X : upN (hS G.T) G.T.mT G.T.k G.n z₀ ∈ G.X := by
    have := hd 0 (fun i => by simp)
    rwa [GridMaps.ofs_zero] at this
  set u := ofs z₀ (Pi.single μ (-hT)) with hu
  have hu' : ofs u (Pi.single μ hT) = z₀ := by
    rw [hu, ofs_ofs, ← Pi.single_add, neg_add_cancel, Pi.single_zero, GridMaps.ofs_zero]
  have huX := first_end_X hhP μ hu' hd
  have hτu : G.τn u = MultiscaleAverages.up (hS G.T') G.T'.mT G.T'.k G.n c'.2 := by
    rw [hu, τn_central hsN hsN' μ (-hT) (by rw [abs_neg, abs_of_nonneg (Int.natCast_nonneg _)]) hz₀X (hu ▸ huX),
      hτz, hz₀', ofs_ofs, ← Pi.single_add, add_neg_cancel, Pi.single_zero, GridMaps.ofs_zero]
  obtain ⟨y, hy⟩ := (G.range_up_corr huX).2 ⟨c'.2, hτu.symm⟩
  have hyX : upN (hS G.T) G.T.mT G.T.k G.n (MultiscaleAverages.up (hS G.T) G.T.mT G.T.k G.n y) ∈ G.X := by
    rw [hy]; exact huX
  have hyy : MultiscaleAverages.up (hS G.T') G.T'.mT G.T'.k G.n c'.2 =
      G.τn (MultiscaleAverages.up (hS G.T) G.T.mT G.T.k G.n y) := by rw [hy, hτu]
  refine ⟨(μ, y), (hcset μ y c'.2 hyX hyy).2 (by rw [hμ]; exact hc'), ?_, ?_⟩
  · rw [rUnion_inl]
    show StepCubes.ballCells (((G.S.L ^ G.S.mM : ℕ) : ℝ) * sp G.S.L G.S.k G.n)
      (RetainedGauge.levelPoint G.S G.n (ofs (MultiscaleAverages.up (hS G.T) G.T.mT G.T.k G.n y) (Pi.single μ hT))) = Y
    rw [hy]
    exact (congrArg (fun w => StepCubes.ballCells (((G.S.L ^ G.S.mM : ℕ) : ℝ) * sp G.S.L G.S.k G.n)
      (RetainedGauge.levelPoint G.S G.n w)) hu').trans ((union_eq z₀).trans hY2)
  · have e : G.coarseImg y = c'.2 :=
      MultiscaleAverages.up_injective _ _ _ _ (by show G.n < G.S'.k; rw [G.hk]; exact G.hjk)
        ((G.coarseImg_spec y hyX).trans hyy.symm)
    show ((G.τ.σ μ, G.coarseImg y) : Fin 4 × CoarseL (hS G.S') G.S'.mT G.S'.k G.n) = c'
    rw [e, hμ]

include hmM hn hn' hvd hsm hsm' hreg hbset hcset hhP hsN hsN' in
lemma rbMap_mem {r} (hr : r ∈ (cset.disjSum bset).filter (fun r => rUnion G.S G.n r = Y)) :
    G.rbMap r ∈ (cset'.disjSum bset').filter (fun r' => rUnion G.S' G.n r' = Y.image G.cellMap) := by
  obtain ⟨hR, hY⟩ := Finset.mem_filter.1 hr
  cases r with
  | inl c =>
    obtain ⟨h1, h2, -⟩ := rb_inl_fwd hmM hn hn' hvd hsm hsm' Y hreg cset cset' hcset hhP hsN hsN'
      (Finset.inl_mem_disjSum.1 hR) hY
    exact Finset.mem_filter.2 ⟨Finset.inl_mem_disjSum.2 h1, h2⟩
  | inr b =>
    obtain ⟨h1, h2, -⟩ := rb_inr_fwd hmM hn hn' hvd hsm hsm' Y hreg bset bset' hbset
      (Finset.inr_mem_disjSum.1 hR) hY
    exact Finset.mem_filter.2 ⟨Finset.inr_mem_disjSum.2 h1, h2⟩

include hmM hn hn' hvd hsm hsm' hreg hbset hcset hhP hsN hsN' in
lemma rbMap_inj {r₁ r₂} (hr₁ : r₁ ∈ (cset.disjSum bset).filter (fun r => rUnion G.S G.n r = Y))
    (hr₂ : r₂ ∈ (cset.disjSum bset).filter (fun r => rUnion G.S G.n r = Y)) (h : G.rbMap r₁ = G.rbMap r₂) :
    r₁ = r₂ := by
  obtain ⟨hR₁, hY₁⟩ := Finset.mem_filter.1 hr₁
  obtain ⟨hR₂, hY₂⟩ := Finset.mem_filter.1 hr₂
  cases r₁ with
  | inl c₁ =>
    cases r₂ with
    | inl c₂ =>
      have h' : ((G.τ.σ c₁.1, G.coarseImg c₁.2) : Fin 4 × CoarseL (hS G.S') G.S'.mT G.S'.k G.n) =
          (G.τ.σ c₂.1, G.coarseImg c₂.2) := Sum.inl.inj h
      obtain ⟨-, -, hX₁⟩ := rb_inl_fwd hmM hn hn' hvd hsm hsm' Y hreg cset cset' hcset hhP hsN hsN'
        (Finset.inl_mem_disjSum.1 hR₁) hY₁
      obtain ⟨-, -, hX₂⟩ := rb_inl_fwd hmM hn hn' hvd hsm hsm' Y hreg cset cset' hcset hhP hsN hsN'
        (Finset.inl_mem_disjSum.1 hR₂) hY₂
      have e1 : c₁.1 = c₂.1 := G.τ.σ.injective (Prod.ext_iff.1 h').1
      have e2 : G.τn (MultiscaleAverages.up (hS G.T) G.T.mT G.T.k G.n c₁.2) =
          G.τn (MultiscaleAverages.up (hS G.T) G.T.mT G.T.k G.n c₂.2) := by
        rw [← G.coarseImg_spec c₁.2 hX₁, ← G.coarseImg_spec c₂.2 hX₂]
        exact congrArg (fun c => MultiscaleAverages.up (hS G.T') G.T'.mT G.T'.k G.n c.2) h'
      have e3 := MultiscaleAverages.up_injective _ _ _ _ G.hjk (G.τn_inj hX₁ hX₂ e2)
      exact congrArg Sum.inl (Prod.ext e1 e3)
    | inr b₂ => exact absurd h Sum.inl_ne_inr
  | inr b₁ =>
    cases r₂ with
    | inl c₂ => exact absurd h Sum.inr_ne_inl
    | inr b₂ =>
      have h' : ((G.τ.σ b₁.1, G.τn b₁.2) : Fin 4 × FineL (hS G.S') G.S'.mT G.S'.k G.n) =
          (G.τ.σ b₂.1, G.τn b₂.2) :=
        Sum.inr.inj h
      obtain ⟨-, -, hX₁⟩ := rb_inr_fwd hmM hn hn' hvd hsm hsm' Y hreg bset bset' hbset
        (Finset.inr_mem_disjSum.1 hR₁) hY₁
      obtain ⟨-, -, hX₂⟩ := rb_inr_fwd hmM hn hn' hvd hsm hsm' Y hreg bset bset' hbset
        (Finset.inr_mem_disjSum.1 hR₂) hY₂
      exact congrArg Sum.inr (Prod.ext (G.τ.σ.injective (Prod.ext_iff.1 h').1) (G.τn_inj hX₁ hX₂ (Prod.ext_iff.1 h').2))

include hmM hn hn' hvd hsm hsm' hreg hbset hcset hhP hsN hsN' hYL in
lemma rbMap_surj {r'} (hr' : r' ∈ (cset'.disjSum bset').filter (fun r' => rUnion G.S' G.n r' = Y.image G.cellMap)) :
    ∃ r ∈ (cset.disjSum bset).filter (fun r => rUnion G.S G.n r = Y), G.rbMap r = r' := by
  obtain ⟨hR, hY⟩ := Finset.mem_filter.1 hr'
  cases r' with
  | inl c' =>
    obtain ⟨c, hc, hcY, e⟩ := rb_inl_pre hmM hn hn' hvd hsm hsm' Y hreg cset cset' hcset hhP hsN hsN' hYL
      (Finset.inl_mem_disjSum.1 hR) hY
    exact ⟨Sum.inl c, Finset.mem_filter.2 ⟨Finset.inl_mem_disjSum.2 hc, hcY⟩, congrArg Sum.inl e⟩
  | inr b' =>
    obtain ⟨b, hb, hbY, e⟩ := rb_inr_pre hmM hn hn' hvd hsm hsm' Y hreg bset bset' hbset hYL
      (Finset.inr_mem_disjSum.1 hR) hY
    exact ⟨Sum.inr b, Finset.mem_filter.2 ⟨Finset.inr_mem_disjSum.2 hb, hbY⟩, congrArg Sum.inr e⟩

/-- **The bonds of the Jacobian terms with the union `Y` and those with the union `cellMap '' Y`.** -/
def rBondsEquiv : {r // r ∈ (cset.disjSum bset).filter (fun r => rUnion G.S G.n r = Y)} ≃
    {r' // r' ∈ (cset'.disjSum bset').filter (fun r' => rUnion G.S' G.n r' = Y.image G.cellMap)} :=
  Equiv.ofBijective
    (fun r => ⟨G.rbMap r.1, rbMap_mem hmM hn hn' hvd hsm hsm' Y hreg cset bset cset' bset' hbset hcset hhP hsN hsN' r.2⟩)
    ⟨fun r₁ r₂ e => Subtype.ext (rbMap_inj hmM hn hn' hvd hsm hsm' Y hreg cset bset cset' bset' hbset hcset hhP hsN hsN'
        r₁.2 r₂.2 (congrArg Subtype.val e)),
      fun r' => by
        obtain ⟨r, hr, e⟩ := rbMap_surj hmM hn hn' hvd hsm hsm' Y hreg cset bset cset' bset' hbset hcset hhP hsN hsN'
          hYL r'.2
        exact ⟨⟨r, hr⟩, Subtype.ext e⟩⟩

lemma rBondsEquiv_val (r) :
    (rBondsEquiv hmM hn hn' hvd hsm hsm' Y hreg cset bset cset' bset' hbset hcset hhP hsN hsN' hYL r).1 =
      G.rbMap r.1 := rfl

end WGrid
end GridMaps
end CoreLean
