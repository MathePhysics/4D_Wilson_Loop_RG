module

public import CoreLean.GridCubeIso
public import CoreLean.LABadFn
public import CoreLean.WilsonLoop.Core.FinerTerm
public import CoreLean.WilsonLoop.Core.ConstituentPotGrid

@[expose] public section

/-!
# The cubes, the domains of the terms, and the cubes of the step under a grid map

Core (`BALABAN_CORE.tex`), the step on the grid maps of the proof of `prop:r-potentials-pairs`: a grid map carries the cubes of the grids
`π_j`, `j ⩽ n`, with their sites, the sets `X̂`, `X^{∼3}`, and `X^♮` of a term of the scale `j`, and the cubes of the step with their functions
`ζ_□`.

* `cubeOf_map`: the cube of the image of a site is the image of its cube, at every scale; `exists_map_eq_of_cubeOf`: the sites of the
  image of a cube are the images of its sites.
* `FinerIdx.map`, `FinerIdx.hat_map`, `FinerIdx.natural_map`, `FinerIdx.mem_dom_map`: the sets of the image of a term.
* `exists_imgIdx_eq`, `stepZeta_imgIdx`: the cubes of the step near the image of a site are images, with the same functions `ζ_□`.
-/

open Set
open scoped Classical

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceIndex LatticePaths WalkFamilies RetainedSmallField RetainedUnit GridMaps StepCubes

variable {S S' : SeqDom} {n : ℕ} {X : Set (Site (SequenceAverages.N0 S))} (τ : GridMap S S' n X)
  (hk : S'.k = S.k) (hL : S'.L = S.L) (hM : S'.mM = S.mM) (hnk : n + 1 ≤ S.k)

/-- The centre of a cube of `π_i`, in the notation of the grids. -/
theorem centre_eq_refSite (S : SeqDom) {i : ℕ} (hi : i ≤ S.k) (c : (scaleGrid S i).Idx) :
    (stepGrid S hi).centre c = refSite (N := SequenceAverages.N0 S) S.L S.mM i c := funext fun μ => by
  show ((S.L ^ (S.mM + i) * (c μ).val : ℕ) : ZMod (SequenceAverages.N0 S)) = (((c μ).val * S.L ^ (S.mM + i) : ℕ) : ZMod (SequenceAverages.N0 S))
  rw [mul_comm]

/-- A site lies in the cube of `π_i` with the index `c` if and only if its distance from the centre is at most half the side. -/
theorem cubeOf_eq_iff_dinf (S : SeqDom) {i : ℕ} (hi : i ≤ S.k) (x : Site (SequenceAverages.N0 S)) (c : (scaleGrid S i).Idx) :
    (stepGrid S hi).cubeOf x = c ↔ Blocks.dinf x (refSite (N := SequenceAverages.N0 S) S.L S.mM i c) ≤ (S.L ^ (S.mM + i) - 1) / 2 := by
  rw [← centre_eq_refSite S hi c]
  exact (CubeGrid.mem_sites (g := stepGrid S hi) (c := c)).symm.trans mem_siteBox

include hk hL hM hnk in
/-- **The cube of the image of a site** is the image of its cube. -/
theorem cubeOf_map {i : ℕ} (hi : i ≤ n + 1) (hiS : i ≤ S.k) (hiS' : i ≤ S'.k) {x : Site (SequenceAverages.N0 S)} (hx : x ∈ X)
    {c : (scaleGrid S i).Idx} (hc : c ∈ cubeS S X i) :
    (stepGrid S' hiS').cubeOf (τ.map x) = cubeφ τ i c ↔ (stepGrid S hiS).cubeOf x = c := by
  rw [cubeOf_eq_iff_dinf, cubeOf_eq_iff_dinf, hL, hM, ref_cubeφ τ hk hL hM hnk hi hc, τ.dinf_map hx (Finset.mem_filter.1 hc).2]

variable (hw : 10 * S.L ^ S.mM < S.L ^ S.mT) (hw' : 10 * S'.L ^ S'.mM < S'.L ^ S'.mT)

include hk hL hM hnk hw hw' in
/-- **The operation `Y ↦ Y^{∼k}`** is carried. -/
theorem enlargeIter_cubeφ {i : ℕ} (hi : i ≤ n + 1) (l : ℕ) {A : Finset (scaleGrid S i).Idx}
    (hA : Cubes.enlargeIter l A ⊆ cubeS S X i) :
    Cubes.enlargeIter l (A.image (cubeφ τ i)) = (Cubes.enlargeIter l A).image (cubeφ τ i) := by
  have h := cubeIso τ hk hL hM hnk hw hw' hi
  haveI h0 : NeZero (scaleCells S i) := (scaleGrid S i).hn
  haveI h0' : NeZero (scaleCells S' i) := (scaleGrid S' i).hn
  induction l with
  | zero => rfl
  | succ l ih =>
    have h1 : Cubes.enlargeIter l A ⊆ Cubes.enlargeIter (l + 1) A := by
      rw [Cubes.enlargeIter_succ]; exact Cubes.subset_enlarge _
    rw [Cubes.enlargeIter_succ, Cubes.enlargeIter_succ, ih (h1.trans hA)]
    rw [Cubes.enlargeIter_succ] at hA
    exact (Contracted.Grid.enlarge_eq_tilde (g := scaleGrid S' i) _).trans
      ((h.tilde_image ((Contracted.Grid.enlarge_eq_tilde (g := scaleGrid S i) _).symm.subset.trans hA)).trans
        (congrArg (Finset.image (cubeφ τ i)) (Contracted.Grid.enlarge_eq_tilde (g := scaleGrid S i) _).symm))

include hk hL hM hnk in
/-- **The cubes of `π_n` which contain cubes of `π_j`** are carried. -/
theorem cover_cubeφ (hnS : n ≤ S.k) (hnS' : n ≤ S'.k) (a : Fin (n + 1)) {A : Finset (scaleGrid S a).Idx} (hA : A ⊆ cubeS S X a)
    (hA' : CubeGrid.cover (FinerIdx.grid hnS a) (stepGrid S hnS) A ⊆ cubeS S X n) :
    CubeGrid.cover (FinerIdx.grid hnS' a) (stepGrid S' hnS') (A.image (cubeφ τ a)) =
      (CubeGrid.cover (FinerIdx.grid hnS a) (stepGrid S hnS) A).image (cubeφ τ n) := by
  have ha : (a : ℕ) ≤ n + 1 := a.2.le
  have key : ∀ c ∈ A, CubeGrid.parent (FinerIdx.grid hnS' a) (stepGrid S' hnS') (cubeφ τ a c) =
      cubeφ τ n (CubeGrid.parent (FinerIdx.grid hnS a) (stepGrid S hnS) c) := fun c hc => by
    have hcX := (Finset.mem_filter.1 (hA hc)).2
    have h1 := hA' (CubeGrid.mem_cover.2 ⟨c, hc, rfl⟩)
    have h2 := (cubeOf_map τ hk hL hM hnk (Nat.le_succ n) hnS hnS' hcX h1).2 (by
      rw [← centre_eq_refSite S ((Nat.lt_succ_iff.1 a.2).trans hnS) c]
      exact CubeGrid.cubeOf_centre_eq_parent (side_dvd (hn := hnS) a) c)
    rw [← ref_cubeφ τ hk hL hM hnk ha (hA hc)] at h2
    have h3 := centre_eq_refSite S' ((Nat.lt_succ_iff.1 a.2).trans hnS') (cubeφ τ a c)
    rw [hL, hM] at h3
    rw [← h3] at h2
    exact (CubeGrid.cubeOf_centre_eq_parent (side_dvd (hn := hnS') a) (cubeφ τ a c)).symm.trans h2
  ext Q
  constructor
  · intro hQ
    obtain ⟨c', hc', rfl⟩ := CubeGrid.mem_cover.1 hQ
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hc'
    rw [key c hc]
    exact Finset.mem_image_of_mem _ (CubeGrid.mem_cover.2 ⟨c, hc, rfl⟩)
  · intro hQ
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hQ
    obtain ⟨c, hc, rfl⟩ := CubeGrid.mem_cover.1 hq
    exact CubeGrid.mem_cover.2 ⟨_, Finset.mem_image_of_mem _ hc, key c hc⟩

include hk hL hM hnk hw hw' in
/-- **The sites of the image of a cube** of `π_i` with all its sites in `X` are the images of its sites. -/
theorem exists_map_eq_of_cubeOf {i : ℕ} (hi : i ≤ n + 1) (hiS : i ≤ S.k) (hiS' : i ≤ S'.k) {c : (scaleGrid S i).Idx}
    (hc : ∀ x, (stepGrid S hiS).cubeOf x = c → x ∈ X) {y : Site (SequenceAverages.N0 S')} (hy : (stepGrid S' hiS').cubeOf y = cubeφ τ i c) :
    ∃ x, (stepGrid S hiS).cubeOf x = c ∧ τ.map x = y := by
  set z : Site (SequenceAverages.N0 S) := refSite (N := SequenceAverages.N0 S) S.L S.mM i c with hz
  have hzc : (stepGrid S hiS).cubeOf z = c := by
    rw [hz, ← centre_eq_refSite S hiS c]; exact CubeGrid.cubeOf_centre (g := stepGrid S hiS) c
  have hcX : c ∈ cubeS S X i := Finset.mem_filter.2 ⟨Finset.mem_univ _, hc z hzc⟩
  have h1 := side_lt_N0 S hw hiS
  have h2 := side_lt_N0 S' hw' hiS'
  rw [cubeOf_eq_iff_dinf] at hy
  rw [hL, hM] at hy h2
  rw [ref_cubeφ τ hk hL hM hnk hi hcX] at hy
  set P : ℕ := S.L ^ (S.mM + i)
  set w : Fin 4 → ℤ := fun ν => (y ν - τ.map z ν).valMinAbs with hwdef
  have hwb : ∀ ν, |w ν| ≤ (((P - 1) / 2 : ℕ) : ℤ) := fun ν => by
    have h3 : (w ν).natAbs ≤ (P - 1) / 2 :=
      (Finset.le_sup (f := fun ν => Blocks.cd (y ν - τ.map z ν)) (Finset.mem_univ ν)).trans hy
    rw [Int.abs_eq_natAbs]; exact_mod_cast h3
  have hP : (P - 1) / 2 ≤ P := by omega
  have hx1 : (stepGrid S hiS).cubeOf (ofs z (w ∘ τ.σ)) = c :=
    (cubeOf_eq_iff_dinf S hiS _ c).2 (GridMaps.dinf_ofs_le z fun ν => hwb (τ.σ ν))
  refine ⟨ofs z (w ∘ τ.σ), hx1, ?_⟩
  rw [τ.map_ofs (hc z hzc) (hc _ hx1) (fun ν => by have := hwb (τ.σ ν); simp only [Function.comp_apply]; omega)
    (fun ν => by have := hwb (τ.σ ν); simp only [Function.comp_apply]; omega), Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id]
  exact (GridMaps.ofs_vma (τ.map z) y).symm

include hk hL hM hnk hw hw' in
/-- The sites of the image of a union `B` of cubes of `π_n` with all sites in `X` are the images of the sites of `B`. -/
theorem exists_map_eq_of_mem_gset (hnS : n ≤ S.k) (hnS' : n ≤ S'.k) {B : Finset (scaleGrid S n).Idx} (hB : ∀ x, S.ef x ∈ gset S n B → x ∈ X)
    {y : Site (SequenceAverages.N0 S')} (hy : S'.ef y ∈ gset S' n (B.image (cubeφ τ n))) : ∃ x, S.ef x ∈ gset S n B ∧ τ.map x = y := by
  obtain ⟨c, hc, hce⟩ := Finset.mem_image.1 ((ef_mem_gset_iff hnS').1 hy)
  obtain ⟨x, hx, hxy⟩ := exists_map_eq_of_cubeOf τ hk hL hM hnk hw hw' (Nat.le_succ n) hnS hnS' (c := c)
    (fun x hx => hB x ((ef_mem_gset_iff hnS).2 (hx.symm ▸ hc))) hce.symm
  exact ⟨x, (ef_mem_gset_iff hnS).2 (hx.symm ▸ hc), hxy⟩

include hk hL hM hnk in
/-- The images of the sites of `B` lie in the image of `B`. -/
theorem map_mem_gset (hnS : n ≤ S.k) (hnS' : n ≤ S'.k) {B : Finset (scaleGrid S n).Idx} (hB : B ⊆ cubeS S X n)
    {x : Site (SequenceAverages.N0 S)} (hxX : x ∈ X) (hx : S.ef x ∈ gset S n B) : S'.ef (τ.map x) ∈ gset S' n (B.image (cubeφ τ n)) := by
  have h := (ef_mem_gset_iff hnS).1 hx
  exact (ef_mem_gset_iff hnS').2 (((cubeOf_map τ hk hL hM hnk (Nat.le_succ n) hnS hnS' hxX (hB h)).2 rfl).symm ▸ Finset.mem_image_of_mem _ h)

/-- **The image `(j, τ(X))` of the index `(j, X)` of a term.** -/
def FinerIdx.map (τ : GridMap S S' n X) {hnS : n ≤ S.k} {hnS' : n ≤ S'.k} (i : FinerIdx hnS) : FinerIdx hnS' :=
  ⟨i.1, i.2.image (cubeφ τ i.1)⟩

section Domain

variable {hnS : n ≤ S.k} {hnS' : n ≤ S'.k} {i : FinerIdx hnS} (hi : ∀ x, S.ef x ∈ gset S n i.natural → x ∈ X)
include hi

theorem FinerIdx.natural_subset_cubeS : i.natural ⊆ cubeS S X n := fun q hq =>
  Finset.mem_filter.2 ⟨Finset.mem_univ _, hi _ ((ef_mem_gset_iff hnS).2 (by
    have h1 : (stepGrid S hnS).cubeOf (refSite (N := SequenceAverages.N0 S) S.L S.mM n q) = q := by
      rw [← centre_eq_refSite S hnS q]; exact CubeGrid.cubeOf_centre (g := stepGrid S hnS) q
    exact h1.symm ▸ hq))⟩

theorem FinerIdx.enlarge_subset_cubeS : Cubes.enlargeIter 3 i.2 ⊆ cubeS S X i.1 := fun c hc =>
  Finset.mem_filter.2 ⟨Finset.mem_univ _, hi _ ((ef_mem_gset_iff hnS).2 (by
    rw [← centre_eq_refSite S ((Nat.lt_succ_iff.1 i.1.2).trans hnS) c]
    exact CubeGrid.mem_cover.2 ⟨c, hc, (CubeGrid.cubeOf_centre_eq_parent (side_dvd (hn := hnS) i.1) c).symm⟩))⟩

theorem FinerIdx.subset_cubeS : i.2 ⊆ cubeS S X i.1 :=
  (Cubes.subset_enlargeIter 3 i.2).trans (FinerIdx.enlarge_subset_cubeS hi)

include hk hL hM hnk in
/-- `X̂` is carried. -/
theorem FinerIdx.hat_map : (i.map τ : FinerIdx hnS').hat = i.hat.image (cubeφ τ n) :=
  cover_cubeφ τ hk hL hM hnk hnS hnS' i.1 (FinerIdx.subset_cubeS hi) (i.hat_subset.trans (FinerIdx.natural_subset_cubeS hi))

include hk hL hM hnk hw hw' in
/-- `X^♮` is carried. -/
theorem FinerIdx.natural_map : (i.map τ : FinerIdx hnS').natural = i.natural.image (cubeφ τ n) := by
  have h1 := FinerIdx.enlarge_subset_cubeS hi
  refine Eq.trans ?_ (cover_cubeφ τ hk hL hM hnk hnS hnS' i.1 h1 (FinerIdx.natural_subset_cubeS hi))
  exact congrArg (CubeGrid.cover (FinerIdx.grid hnS' i.1) (stepGrid S' hnS'))
    (enlargeIter_cubeφ τ hk hL hM hnk hw hw' (Nat.lt_succ_iff.1 i.1.2 |>.trans (Nat.le_succ n)) 3 h1)

include hk hL hM hnk hw hw' in
/-- A site of `X` lies in `X^{∼3}` if and only if its image lies in the set of the image. -/
theorem FinerIdx.mem_dom_map {x : Site (SequenceAverages.N0 S)} (hx : x ∈ X) :
    S'.ef (τ.map x) ∈ (i.map τ : FinerIdx hnS').dom ↔ S.ef x ∈ i.dom := by
  have h1 := FinerIdx.enlarge_subset_cubeS hi
  have ha : (i.1 : ℕ) ≤ n := Nat.lt_succ_iff.1 i.1.2
  have e : Cubes.enlargeIter 3 (i.map τ : FinerIdx hnS').2 = (Cubes.enlargeIter 3 i.2).image (cubeφ τ i.1) :=
    enlargeIter_cubeφ τ hk hL hM hnk hw hw' (ha.trans (Nat.le_succ n)) 3 h1
  refine ((i.map τ : FinerIdx hnS').mem_dom_iff (x := τ.map x)).trans (Iff.trans ?_ (i.mem_dom_iff (x := x)).symm)
  constructor
  · intro h
    obtain ⟨c, hc, hce⟩ := Finset.mem_image.1 (e ▸ h)
    have h2 := (cubeOf_map τ hk hL hM hnk (ha.trans (Nat.le_succ n)) (ha.trans hnS) (ha.trans hnS') hx (h1 hc)).1 hce.symm
    exact h2.symm ▸ hc
  · intro h
    have h2 := (cubeOf_map τ hk hL hM hnk (ha.trans (Nat.le_succ n)) (ha.trans hnS) (ha.trans hnS') hx (h1 h)).2 rfl
    exact e.symm ▸ Finset.mem_image.2 ⟨_, h, h2.symm⟩

end Domain

section StepCubes

open GridMaps.WGrid

variable {G : WGrid} (hmM : G.S'.mM = G.S.mM)
  (hvd : G.τ.isId = false → ∀ μ, ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ) ∣ G.τ.v μ)
  (hdN : G.S.L ^ (G.S.mM + G.n) ∣ SequenceAverages.N0 G.T) (hdN' : G.S.L ^ (G.S.mM + G.n) ∣ SequenceAverages.N0 G.T')
  (hab : G.S.mM + G.n ≤ G.T.mT + G.T.k) (hab' : G.S.mM + G.n ≤ G.T'.mT + G.T'.k)
  (hsm : 2 * (11 * (G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ) < (SequenceAverages.N0 G.T : ℤ))
  (hsm' : 2 * (11 * (G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ) < (SequenceAverages.N0 G.T' : ℤ))
  (h3 : 3 * stepSide (oldSeq G.S G.n) G.n ≤ ellT G.T.L G.T.mT) (h3' : 3 * stepSide (oldSeq G.S G.n) G.n ≤ ellT G.T'.L G.T'.mT)

include hmM hvd hdN hdN' hab hab' hsm hsm' in
/-- **A cube of the step of the second torus** whose function does not vanish at the image of a site deep in `X̂` is the image of a cube
of the step. -/
theorem exists_imgIdx_eq {x : Site (SequenceAverages.N0 G.T)} (hx : x ∈ G.X)
    (hdeep : ∀ w : Fin 4 → ℤ, (∀ ν, |w ν| ≤ 2 * ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ)) → ofs x w ∈ G.X)
    (k' : Fin 4 → Fin (stepQ G.S' G.n)) (hk' : stepZeta G.S' G.n k' (G.τ.map x) ≠ 0) :
    ∃ (k : Fin 4 → Fin (stepQ G.S G.n)) (hkX : crd G.T 0 (kPt G.S G.n k) ∈ G.X), imgIdx hmM hvd hdN hdN' k hkX = k' := by
  set P : ℕ := G.S.L ^ (G.S.mM + G.n) with hPdef
  have hP0 : (0 : ℤ) ≤ (P : ℤ) := Int.natCast_nonneg _
  have hm : G.n ≤ G.S.k := by have := G.hjk; omega
  have hm' : G.n ≤ G.S'.k := by have := G.hjk; rw [G.hk]; omega
  obtain ⟨w', hw', hkw'⟩ := corner_fine_near G.S' k' (x := G.τ.map x) hk'
  have hkw'' : crd G.T' 0 (kPt G.S' G.n k') = ofs (G.τ.map x) w' := hkw'
  have hP' : ((G.S'.L ^ (G.S'.mM + G.n) : ℕ) : ℤ) = (P : ℤ) := by rw [hmM, show G.S'.L = G.S.L from G.hL]
  rw [hP'] at hw'
  have hx₁ : ofs x (w' ∘ G.τ.σ) ∈ G.X := hdeep _ fun ν => hw' (G.τ.σ ν)
  have hsmall : ∀ i, 2 * |(w' ∘ G.τ.σ) i| < (SequenceAverages.N0 G.T : ℤ) ∧ 2 * |(w' ∘ G.τ.σ) i| < (SequenceAverages.N0 G.T' : ℤ) := fun i => by
    have h : |(w' ∘ G.τ.σ) i| ≤ 2 * (P : ℤ) := hw' (G.τ.σ i)
    exact ⟨by linarith only [h, hsm, hP0], by linarith only [h, hsm', hP0]⟩
  have hτx₁ : G.τ.map (ofs x (w' ∘ G.τ.σ)) = crd G.T' 0 (kPt G.S' G.n k') := by
    refine (G.τ.map_ofs hx hx₁ (fun i => (hsmall i).1) (fun i => (hsmall i).2)).trans ?_
    rw [Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id, hkw'']
  have hlat' : kPt G.S' G.n k' ∈ Lat (ellT G.T'.L G.T'.mT) (piSide (S := G.T') G.S.mM G.n) := by
    have e : piSide (S := G.T') G.S.mM G.n = stepSide G.S' G.n := by
      unfold piSide gridSide stepSide; rw [hmM]; push_cast; rfl
    rw [e]; exact kPt_lat G.S' G.n k'
  have hy' : G.T'.ef (crd G.T' 0 (kPt G.S' G.n k')) = kPt G.S' G.n k' := latPt_spec G.T' hlat'
  have hin' : Blocks.InLat G.T'.L (G.S.mM + G.n) (G.τ.map (ofs x (w' ∘ G.τ.σ))) := by
    rw [hτx₁]; exact inLat_of_mem_lat G.T' (by rw [hy']; exact hlat')
  have hin : Blocks.InLat G.T.L (G.S.mM + G.n) (ofs x (w' ∘ G.τ.σ)) := (G.inLat_map_iff (a := G.S.mM) (b := G.n) hab hab' hvd hx₁).2 hin'
  have hcL : G.T.ef (ofs x (w' ∘ G.τ.σ)) ∈ Lat (ellT G.S.L G.S.mT) (stepSide G.S G.n) := by
    have e : piSide (S := G.T) G.S.mM G.n = stepSide G.S G.n := by unfold piSide gridSide stepSide; push_cast; rfl
    have h := mem_lat_of_inLat G.T hin
    rw [e] at h; exact h
  have hkP : kPt G.S G.n (stepIdxOf G.S (G.T.ef (ofs x (w' ∘ G.τ.σ))) hcL) = G.T.ef (ofs x (w' ∘ G.τ.σ)) :=
    funext fun ν => (stepIdxOf_spec G.S hm _ hcL ν).symm
  have hkw : crd G.T 0 (kPt G.S G.n (stepIdxOf G.S (G.T.ef (ofs x (w' ∘ G.τ.σ))) hcL)) = ofs x (w' ∘ G.τ.σ) := by rw [hkP, crd_ef0]
  have hkX : crd G.T 0 (kPt G.S G.n (stepIdxOf G.S (G.T.ef (ofs x (w' ∘ G.τ.σ))) hcL)) ∈ G.X := by rw [hkw]; exact hx₁
  have e1 := kPt_imgIdx hmM hvd hdN hdN' hm' _ hkX
  have e2 : G.cellMap (kPt G.S G.n (stepIdxOf G.S (G.T.ef (ofs x (w' ∘ G.τ.σ))) hcL)) = kPt G.S' G.n k' := by
    unfold cellMap
    rw [hkw, hτx₁, hy']
  exact ⟨_, hkX, stepIdx_unique G.S' hm' _ _ fun ν => congrFun (e1.trans e2) ν⟩

include hmM hvd hdN hdN' h3 h3' in
/-- **The function `ζ_□` of the image of a cube of the step** at the image of a site. -/
theorem stepZeta_imgIdx (k : Fin 4 → Fin (stepQ G.S G.n)) (hkX : crd G.T 0 (kPt G.S G.n k) ∈ G.X) {x : Site (SequenceAverages.N0 G.T)}
    (hx : x ∈ G.X) : stepZeta G.S' G.n (imgIdx hmM hvd hdN hdN' k hkX) (G.τ.map x) = stepZeta G.S G.n k x := by
  have hm' : G.n ≤ G.S'.k := by have := G.hjk; rw [G.hk]; omega
  exact stepZeta_map hmM k (imgIdx hmM hvd hdN hdN' k hkX) (c₀ := kPt G.S G.n k) (kPt_lat_pi k) (fun ν => rfl)
    (fun ν => by rw [← kPt_imgIdx hmM hvd hdN hdN' hm' k hkX]; rfl) hkX h3 h3' hx

end StepCubes

end CoreLean.WilsonLoop

end
