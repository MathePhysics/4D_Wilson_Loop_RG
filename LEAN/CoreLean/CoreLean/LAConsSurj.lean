module

public import CoreLean.LACellPre
public import CoreLean.LAConsMapK12

@[expose] public section

/-! # The constituents of the first two kinds in `Y`: the surjectivity

BALABAN_CORE.tex, proof of `prop:localised-action`(ii): "in both settings the constituents with centres in `Y` are
indexed by …", so that the constituents of the second setting with centres in `τ(Y)` are the images of those of the
first. The index of the partition: if `ζ'_{i'}` does not vanish at the image `τx` of a deep site, then `i'` is `∅` or a
cube whose corner lies within `2L^{m_M+m}` of `τx` (`corner_fine_near`); this corner is the image of the lattice point
`x + w` (`cellMap_pre`), whose cube is deep, good iff the image cube is (`isGood_map`), and carried to `i'`; hence `i'` is
`gidxMap i` for an `i` with `ζ_i(x) ≠ 0` (`gidx_pre`).

The terms: a lattice point, or a fine site, of the second setting within `Ma_n/2` of the image of a centre of `Y` is the
image of a good one within `Ma_n/2` of the centre (`lat_pre`, `site_pre_Y`, from `cellMap_pre` and `fine_near`). For a
constituent of `F12'`, the centres of the cubes of its domain and its base point are such points, whose preimages give a
term with the same properties (`triple_core`, `pair_core`), with its centre in `Y` (`hatCells_map`, `hat_sub_of_image`),
and its index is an image by `gidx_pre` (`consMap_surj`). With `consMap_fwd` and `consMap_inj` this gives the bijection
`e12` of the constituents of the first two kinds with centres in `Y` and in `τ(Y)`.
* `gidx_pre`, `site_cell_of_hat_gen`, `hat_sub_of_image`, `lat_pre`, `site_pre_Y`, `consMap_surj`, `e12`, `e12_val`. -/

open Set
open scoped Classical

noncomputable section

namespace CoreLean
namespace GridMaps
namespace WGrid

open Lattices WalkFamilies SequenceAverages RetainedSmallField SequenceIndex LatticePaths StepCubes RetainedUnit

variable {G : WGrid}

variable (hmM : G.S'.mM = G.S.mM)
  (hvd : G.τ.isId = false → ∀ μ, ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ) ∣ G.τ.v μ)
  (hdN : G.S.L ^ (G.S.mM + G.n) ∣ SequenceAverages.N0 G.T)
  (hdN' : G.S.L ^ (G.S.mM + G.n) ∣ SequenceAverages.N0 G.T')
  (hab : G.S.mM + G.n ≤ G.T.mT + G.T.k) (hab' : G.S.mM + G.n ≤ G.T'.mT + G.T'.k)
  (hMs : ∀ m ≤ G.n, ∃ M : ℕ, 0 < M ∧ Even M ∧ ellT G.S.L G.S.mT = M * stepSide G.S m)
  (hMs' : ∀ m ≤ G.n, ∃ M : ℕ, 0 < M ∧ Even M ∧ ellT G.S'.L G.S'.mT = M * stepSide G.S' m)
  (hsm : 2 * (11 * (G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ) < (SequenceAverages.N0 G.T : ℤ))
  (hsm' : 2 * (11 * (G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ) < (SequenceAverages.N0 G.T' : ℤ))
  (h3s : ∀ m ≤ G.n, 3 * stepSide (oldSeq G.S G.n) m ≤ ellT G.T.L G.T.mT ∧
    3 * stepSide (oldSeq G.S G.n) m ≤ ellT G.T'.L G.T'.mT)

include hmM hvd hdN hdN' hab hab' hMs hMs' hsm hsm' h3s in
/-- **The preimage of an index of the partition** (see the module documentation). -/
theorem gidx_pre {x : Site (SequenceAverages.N0 G.T)}
    (hdeep : ∀ w : Fin 4 → ℤ, (∀ ν, |w ν| ≤ 12 * ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ)) → ofs x w ∈ G.X)
    (i' : GIdx G.S' G.n) (hζ' : zetaSite (S := G.S') (n := G.n) i' (G.τ.map x) ≠ 0) :
    ∃ i : GIdx G.S G.n, (∀ m k hk, i = some ⟨m, ⟨k, hk⟩⟩ → DeepCube G m k) ∧
      gidxMap hmM hvd hdN hdN' hMs hMs' hsm hsm' i = i' ∧ zetaSite (S := G.S) (n := G.n) i x ≠ 0 := by
  set P : ℕ := G.S.L ^ (G.S.mM + G.n) with hPdef
  have hP0 : (0 : ℤ) ≤ (P : ℤ) := Int.natCast_nonneg _
  have hd11 : ∀ w : Fin 4 → ℤ, (∀ ν, |w ν| ≤ 11 * (P : ℤ)) → ofs x w ∈ G.X :=
    fun w hw => hdeep w fun ν => (hw ν).trans (by linarith only [hP0])
  have hx : x ∈ G.X := by
    have := hdeep 0 fun ν => by rw [Pi.zero_apply, abs_zero]; positivity
    rwa [GridMaps.ofs_zero] at this
  rcases i' with _ | ⟨m, ⟨k', hk'⟩⟩
  · refine ⟨none, (fun _ _ _ e => by cases e), rfl, ?_⟩
    have e := gidxMap_zeta hmM hvd hdN hdN' hab hab' hMs hMs' hsm hsm' h3s hd11 none (fun _ _ _ e => by cases e)
    rw [← e]; exact hζ'
  · have hmn : (m : ℕ) ≤ G.n := Nat.lt_succ_iff.1 m.2
    obtain ⟨hpd, hple⟩ := pow_scale_le_n (G := G) hmn
    set Pm : ℕ := G.S.L ^ (G.S.mM + (m : ℕ)) with hPmdef
    have hPm0 : (0 : ℤ) ≤ (Pm : ℤ) := Int.natCast_nonneg _
    have hple' : (Pm : ℤ) ≤ (P : ℤ) := by exact_mod_cast hple
    have hm : (m : ℕ) ≤ G.S.k := by have := G.hjk; omega
    have hm' : (m : ℕ) ≤ G.S'.k := by have := G.hjk; rw [G.hk]; omega
    -- the corner of the image cube near `τx`
    have hs' : scaleZeta G.S' m k' (G.S'.ef (G.τ.map x)) ≠ 0 := fun h0 => hζ' (by
      show scaleZeta G.S' m k' (G.S'.ef (G.τ.map x)) * _ = 0
      rw [h0, zero_mul])
    obtain ⟨w₁, hw₁, hkw₁⟩ := corner_fine_near G.S' k' hs'
    obtain ⟨w, rfl⟩ : ∃ w : Fin 4 → ℤ, w₁ = w ∘ G.τ.σ.symm :=
      ⟨w₁ ∘ G.τ.σ, by rw [Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id]⟩
    have hw : ∀ ν, |w ν| ≤ 2 * ((G.S'.L ^ (G.S'.mM + m) : ℕ) : ℤ) := fun ν => by
      have := hw₁ (G.τ.σ ν); rwa [Function.comp_apply, Equiv.symm_apply_apply] at this
    have hPm' : ((G.S'.L ^ (G.S'.mM + (m : ℕ)) : ℕ) : ℤ) = (Pm : ℤ) := by
      rw [hmM, show G.S'.L = G.S.L from G.hL]
    rw [hPm'] at hw
    have hxw : ofs x w ∈ G.X := hdeep w fun ν => (hw ν).trans (by linarith only [hple', hPm0])
    have hsmw : ∀ i, 2 * |w i| < (SequenceAverages.N0 G.T : ℤ) := fun i => by linarith only [hw i, hsm, hple', hPm0]
    have hsmw' : ∀ i, 2 * |w i| < (SequenceAverages.N0 G.T' : ℤ) := fun i => by
      linarith only [hw i, hsm', hple', hPm0]
    have hstep' : stepSide G.S' m = piSide (S := G.T') G.S.mM m := by
      unfold piSide gridSide stepSide; rw [hmM]; push_cast; rfl
    have hstep : stepSide G.S m = piSide (S := G.T) G.S.mM m := by
      unfold piSide gridSide stepSide; push_cast; rfl
    have hlat' : kPt G.S' m k' ∈ Lat (ellT G.T'.L G.T'.mT) (piSide (S := G.T') G.S.mM m) := by
      rw [← hstep']; exact kPt_lat G.S' m k'
    have hcrd' : crd G.T' 0 (kPt G.S' m k') = ofs (G.τ.map x) (w ∘ G.τ.σ.symm) := hkw₁
    have hvdm : G.τ.isId = false → ∀ μ, ((G.S.L ^ (G.S.mM + (m : ℕ)) : ℕ) : ℤ) ∣ G.τ.v μ := fun h μ =>
      (Int.natCast_dvd_natCast.2 hpd).trans (hvd h μ)
    obtain ⟨c, hcL, hcc, hcm⟩ := cellMap_pre (a := G.S.mM) (b := m) (by omega) (by omega) hvdm hx hsmw hsmw' hxw
      hlat' hcrd'
    have hcL' : c ∈ Lat (ellT G.S.L G.S.mT) (stepSide G.S m) := by rw [hstep]; exact hcL
    set k := stepIdxOf G.S c hcL' with hkdef
    have hkP : kPt G.S m k = c := by
      funext ν; exact (stepIdxOf_spec G.S hm c hcL' ν).symm
    -- the cube is deep
    have hdc : DeepCube G m k := by
      intro w' hw'
      rw [hkP, hcc, GridMaps.ofs_ofs]
      refine hdeep _ fun ν => ?_
      rw [Pi.add_apply]
      have t := abs_add_le (w ν) (w' ν)
      linarith only [t, hw ν, hw' ν, hple', hPm0]
    have hkX : crd G.T 0 (kPt G.S m k) ∈ G.X := by
      have := hdc 0 fun ν => by rw [Pi.zero_apply, abs_zero]; positivity
      rwa [GridMaps.ofs_zero] at this
    -- it is carried to `k'`
    have himg : imgIdx hmM hvdm (hpd.trans hdN) (hpd.trans hdN') k hkX = k' := by
      refine stepIdx_unique G.S' hm' _ _ fun ν => ?_
      have e := kPt_imgIdx hmM hvdm (hpd.trans hdN) (hpd.trans hdN') hm' k hkX
      rw [hkP, hcm] at e
      exact congrFun e ν
    -- it is good
    obtain ⟨M, hM, hMe, hp⟩ := hMs m hmn
    obtain ⟨M', hM', hMe', hp'⟩ := hMs' m hmn
    have hmk : (m : ℕ) + 1 ≤ G.S.k := by have := G.hjk; omega
    have hmk' : (m : ℕ) + 1 ≤ G.S'.k := by have := G.hjk; rw [G.hk]; omega
    have hgood : IsGood G.S m k := by
      refine (isGood_map hmn hmk hmk' hmM hM hMe hp hM' hMe' hp' k k' (by rw [hkP, hcm]) ?_ ?_ ?_).2 hk'
      · linarith only [hsm, hple', hPm0]
      · linarith only [hsm', hple', hPm0]
      · intro t ht
        refine hdc _ fun ν => ?_
        rw [abs_mul, abs_of_nonneg hPm0]
        have h1 : |t ν| ≤ 9 := abs_le.2 ⟨by linarith only [(ht ν).1], (ht ν).2⟩
        calc (Pm : ℤ) * |t ν| ≤ (Pm : ℤ) * 9 := mul_le_mul_of_nonneg_left h1 hPm0
          _ = 9 * (Pm : ℤ) := mul_comm _ _
    have hi : ∀ m₁ k₁ hk₁, (some ⟨m, ⟨k, hgood⟩⟩ : GIdx G.S G.n) = some ⟨m₁, ⟨k₁, hk₁⟩⟩ → DeepCube G m₁ k₁ := by
      intro m₁ k₁ hk₁ e
      simp only [Option.some.injEq, Sigma.mk.inj_iff] at e
      obtain ⟨rfl, he⟩ := e
      have := congrArg Subtype.val (eq_of_heq he)
      subst this
      exact hdc
    have hmap : gidxMap hmM hvd hdN hdN' hMs hMs' hsm hsm' (some ⟨m, ⟨k, hgood⟩⟩) = some ⟨m, ⟨k', hk'⟩⟩ := by
      simp only [gidxMap, dif_pos hdc]
      congr 2
      exact Subtype.ext himg
    refine ⟨some ⟨m, ⟨k, hgood⟩⟩, hi, hmap, ?_⟩
    have e := gidxMap_zeta hmM hvd hdN hdN' hab hab' hMs hMs' hsm hsm' h3s hd11 _ hi
    rw [hmap] at e
    rw [← e]; exact hζ'


/-- **A fine site of a set whose centre lies in `Y` lies in a cube of `Y`** (any sequence). -/
lemma site_cell_of_hat_gen (S : SeqDom) (n mw : ℕ) (hmw' : mw ≤ (oldSeq S n).mM)
    (hC : WalkLocal.RetainedBaseCells (oldSeq S n) mw)
    (hmn : S.mM + n ≤ (walkSeq S n mw hmw' hC).mT + (walkSeq S n mw hmw' hC).k)
    {Y : Finset (Tor (ellT (walkSeq S n mw hmw' hC).L (walkSeq S n mw hmw' hC).mT))}
    {Xs : Set (Tor (ellT (walkSeq S n mw hmw' hC).L (walkSeq S n mw hmw' hC).mT))}
    (hsub : hatCells S n mw hmw' hC hmn Xs ⊆ Y) {x : Site (SequenceAverages.N0 (walkSeq S n mw hmw' hC))}
    (hx : (walkSeq S n mw hmw' hC).ef x ∈ Xs) :
    ∃ c ∈ Y, c ∈ Lat (ellT (walkSeq S n mw hmw' hC).L (walkSeq S n mw hmw' hC).mT)
        (piSide (S := walkSeq S n mw hmw' hC) S.mM n) ∧
      (walkSeq S n mw hmw' hC).ef x ∈ cell (piSide (S := walkSeq S n mw hmw' hC) S.mM n) c := by
  obtain ⟨c, hcL, hxc⟩ := cells_cover (piSide_pos (S := walkSeq S n mw hmw' hC) S.mM n)
    ((walkSeq S n mw hmw' hC).ef x)
  refine ⟨c, hsub ?_, hcL, hxc⟩
  exact Finset.mem_filter.2 ⟨(lat_piSide_finite hmn).mem_toFinset.2 hcL, x, hx, hxc⟩

/-- **The centre of a set with deep fine sites lies in `Y` if its image lies in the image of `Y`.** -/
lemma hat_sub_of_image (hab : G.S.mM + G.n ≤ G.T.mT + G.T.k) {Y : Finset (Tor (ellT G.T.L G.T.mT))}
    (hR : YRegion G Y) {Xs : Set (Tor (ellT G.T.L G.T.mT))}
    (hdeep : ∀ x ∈ fineSet G.T Xs, ∀ w : Fin 4 → ℤ, (∀ ν, |w ν| ≤ 12 * ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ)) →
      ofs x w ∈ G.X)
    (himg : (hatCells G.S G.n G.mw G.hmw G.hC hab Xs).image G.cellMap ⊆ Y.image G.cellMap) :
    hatCells G.S G.n G.mw G.hmw G.hC hab Xs ⊆ Y := by
  set P : ℕ := G.S.L ^ (G.S.mM + G.n) with hPdef
  have hP0 : (0 : ℤ) ≤ (P : ℤ) := Int.natCast_nonneg _
  have ha := CoreLean.SequenceAverages.a0_pos G.T
  intro c hc
  obtain ⟨hcL, x, hxX, hxc⟩ := Finset.mem_filter.1 hc
  have hcL' := (lat_piSide_finite hab).mem_toFinset.1 hcL
  -- the cube is good
  have h1 : ‖G.T.ef (crd G.T 0 c) - G.T.ef x‖ ≤ (P : ℝ) * SequenceAverages.a0 G.T := by
    rw [latPt_spec G.T hcL', norm_sub_rev]
    have hm := mem_cell.1 hxc
    have hs : piSide (S := G.T) G.S.mM G.n = (P : ℝ) * SequenceAverages.a0 G.T := by
      rw [WalkFamilies.piSide_eq]; rfl
    rw [hs] at hm
    have hpa : (0 : ℝ) ≤ (P : ℝ) * SequenceAverages.a0 G.T := by positivity
    linarith only [hm, hpa]
  obtain ⟨e, hw⟩ := fine_near G.T h1
  have hcX : crd G.T 0 c ∈ G.X := by
    rw [e]; exact hdeep x hxX _ fun ν => (hw ν).trans (by linarith only [hP0])
  obtain ⟨cY, hcY, ecY⟩ := Finset.mem_image.1 (himg (Finset.mem_image_of_mem G.cellMap hc))
  have hYg : GoodCell (G := G) cY := by
    refine ⟨latPt_spec G.T (hR.lat cY hcY), ?_⟩
    have := hR.deep cY hcY 0 fun ν => by rw [Pi.zero_apply, abs_zero]; positivity
    rwa [GridMaps.ofs_zero] at this
  rw [← cellMap_inj_good hYg ⟨latPt_spec G.T hcL', hcX⟩ ecY]
  exact hcY


/-- **A lattice point of the second setting near the image of a centre of `Y` is the image of a good lattice point
near the centre.** -/
lemma lat_pre {Y : Finset (Tor (ellT G.T.L G.T.mT))} (hR : YRegion G Y) {a b : ℕ} (hab0 : a + b ≤ G.S.mM + G.n)
    (hvd : G.τ.isId = false → ∀ μ, ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ) ∣ G.τ.v μ)
    (hsm : 2 * (11 * (G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ) < (SequenceAverages.N0 G.T : ℤ))
    (hsm' : 2 * (11 * (G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ) < (SequenceAverages.N0 G.T' : ℤ))
    (hab : G.S.mM + G.n ≤ G.T.mT + G.T.k) (hab' : G.S.mM + G.n ≤ G.T'.mT + G.T'.k)
    {c' : Tor (ellT G.T'.L G.T'.mT)} (hc' : c' ∈ Lat (ellT G.T'.L G.T'.mT) (piSide (S := G.T') a b))
    {cY : Tor (ellT G.T.L G.T.mT)} (hcY : cY ∈ Y)
    (hnear : ‖c' - G.cellMap cY‖ ≤ ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℝ) * SequenceAverages.a0 G.T / 2) :
    ∃ c ∈ Lat (ellT G.T.L G.T.mT) (piSide (S := G.T) a b), GoodCell (G := G) c ∧ G.cellMap c = c' ∧
      ‖c - cY‖ ≤ ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℝ) * SequenceAverages.a0 G.T / 2 := by
  set P : ℕ := G.S.L ^ (G.S.mM + G.n) with hPdef
  have hP0 : (0 : ℤ) ≤ (P : ℤ) := Int.natCast_nonneg _
  have ha := CoreLean.SequenceAverages.a0_pos G.T
  have hYg : GoodCell (G := G) cY := by
    refine ⟨latPt_spec G.T (hR.lat cY hcY), ?_⟩
    have := hR.deep cY hcY 0 fun ν => by rw [Pi.zero_apply, abs_zero]; positivity
    rwa [GridMaps.ofs_zero] at this
  have h1 : ‖G.T'.ef (crd G.T' 0 c') - G.T'.ef (G.τ.map (crd G.T 0 cY))‖ ≤ (P : ℝ) * SequenceAverages.a0 G.T' := by
    rw [latPt_spec G.T' hc', a0_eq_real]
    have hpa : (0 : ℝ) ≤ (P : ℝ) * SequenceAverages.a0 G.T := by positivity
    have : G.T'.ef (G.τ.map (crd G.T 0 cY)) = G.cellMap cY := rfl
    rw [this]; linarith only [hnear, hpa]
  obtain ⟨e, hw⟩ := fine_near G.T' h1
  set w : Fin 4 → ℤ := fun ν => (crd G.T' 0 c' ν - G.τ.map (crd G.T 0 cY) ν).valMinAbs with hwdef
  have hxw : ofs (crd G.T 0 cY) (w ∘ G.τ.σ) ∈ G.X :=
    hR.deep cY hcY (w ∘ G.τ.σ) fun ν => (hw (G.τ.σ ν)).trans (by linarith only [hP0])
  have hpd : G.S.L ^ (a + b) ∣ P := pow_dvd_pow _ hab0
  obtain ⟨c, hcL, hcc, hcm⟩ := cellMap_pre (a := a) (b := b) (by omega) (by omega)
    (fun h μ => (Int.natCast_dvd_natCast.2 hpd).trans (hvd h μ)) hYg.2
    (fun i => by show 2 * |w (G.τ.σ i)| < _; linarith only [hw (G.τ.σ i), hsm, hP0])
    (fun i => by show 2 * |w (G.τ.σ i)| < _; linarith only [hw (G.τ.σ i), hsm', hP0]) hxw hc'
    (by rw [Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id]; exact e)
  have hgc : GoodCell (G := G) c := ⟨latPt_spec G.T hcL, by rw [hcc]; exact hxw⟩
  refine ⟨c, hcL, hgc, hcm, ?_⟩
  rw [← norm_cellMap_sub hYg hgc, hcm]
  exact hnear

/-- **A fine site of the second setting near the image of a centre of `Y` is the image of a fine site near the
centre.** -/
lemma site_pre_Y {Y : Finset (Tor (ellT G.T.L G.T.mT))} (hR : YRegion G Y)
    (hsm : 2 * (11 * (G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ) < (SequenceAverages.N0 G.T : ℤ))
    (hsm' : 2 * (11 * (G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ) < (SequenceAverages.N0 G.T' : ℤ))
    {x' : Site (SequenceAverages.N0 G.T')} {cY : Tor (ellT G.T.L G.T.mT)} (hcY : cY ∈ Y)
    (hnear : ‖G.T'.ef x' - G.cellMap cY‖ ≤ ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℝ) * SequenceAverages.a0 G.T / 2) :
    ∃ x : Site (SequenceAverages.N0 G.T), x ∈ G.X ∧ G.τ.map x = x' ∧
      ‖G.T.ef x - cY‖ ≤ ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℝ) * SequenceAverages.a0 G.T / 2 := by
  set P : ℕ := G.S.L ^ (G.S.mM + G.n) with hPdef
  have hP0 : (0 : ℤ) ≤ (P : ℤ) := Int.natCast_nonneg _
  have ha := CoreLean.SequenceAverages.a0_pos G.T
  have hYg : GoodCell (G := G) cY := by
    refine ⟨latPt_spec G.T (hR.lat cY hcY), ?_⟩
    have := hR.deep cY hcY 0 fun ν => by rw [Pi.zero_apply, abs_zero]; positivity
    rwa [GridMaps.ofs_zero] at this
  have h1 : ‖G.T'.ef x' - G.T'.ef (G.τ.map (crd G.T 0 cY))‖ ≤ (P : ℝ) * SequenceAverages.a0 G.T' := by
    rw [a0_eq_real]
    have hpa : (0 : ℝ) ≤ (P : ℝ) * SequenceAverages.a0 G.T := by positivity
    have : G.T'.ef (G.τ.map (crd G.T 0 cY)) = G.cellMap cY := rfl
    rw [this]; linarith only [hnear, hpa]
  obtain ⟨e, hw⟩ := fine_near G.T' h1
  set w : Fin 4 → ℤ := fun ν => (x' ν - G.τ.map (crd G.T 0 cY) ν).valMinAbs with hwdef
  have hxw : ofs (crd G.T 0 cY) (w ∘ G.τ.σ) ∈ G.X :=
    hR.deep cY hcY (w ∘ G.τ.σ) fun ν => (hw (G.τ.σ ν)).trans (by linarith only [hP0])
  have hτ : G.τ.map (ofs (crd G.T 0 cY) (w ∘ G.τ.σ)) = x' := by
    refine (G.τ.map_ofs hYg.2 hxw (fun i => by show 2 * |w (G.τ.σ i)| < _; linarith only [hw (G.τ.σ i), hsm, hP0])
      (fun i => by show 2 * |w (G.τ.σ i)| < _; linarith only [hw (G.τ.σ i), hsm', hP0])).trans ?_
    rw [Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id]
    exact e.symm
  refine ⟨ofs (crd G.T 0 cY) (w ∘ G.τ.σ), hxw, hτ, ?_⟩
  rw [← norm_map_sub hxw hYg, hτ]
  exact hnear


include hmM hvd hdN hdN' hab hab' hMs hMs' hsm hsm' h3s in
/-- **Every constituent of the first two kinds of the second setting with centre in `τ(Y)` is an image**
(see the module documentation). -/
theorem consMap_surj (hmn' : G.S'.mM + G.n ≤ G.T'.mT + G.T'.k) {Y : Finset (Tor (ellT G.T.L G.T.mT))}
    (hR : YRegion G Y) (OD : OldTermData G.S G.n) (OD' : OldTermData G.S' G.n) (hNt : OD'.Nt = OD.Nt)
    (T : Finset (OldTerm G.S)) (T' : Finset (OldTerm G.S')) (hT : ∀ τ, τ ∈ T ↔ τ.Mem OD)
    (hT' : ∀ τ, τ ∈ T' ↔ τ.Mem OD') {k' : ConsIdx G.S' G.n}
    (hk' : k' ∈ F12 G.S' G.n G.mw G.hmw' G.hC' hmn' OD' T' (Y.image G.cellMap)) :
    ∃ k ∈ F12 G.S G.n G.mw G.hmw G.hC hab OD T Y, consMap hmM hvd hdN hdN' hMs hMs' hsm hsm' k = k' := by
  set P : ℕ := G.S.L ^ (G.S.mM + G.n) with hPdef
  have hP0 : (0 : ℤ) ≤ (P : ℤ) := Int.natCast_nonneg _
  have ha := CoreLean.SequenceAverages.a0_pos G.T
  have hsm2 : 2 * (P : ℤ) < (SequenceAverages.N0 G.T : ℤ) := by linarith only [hsm, hP0]
  have hsm2' : 2 * (P : ℤ) < (SequenceAverages.N0 G.T' : ℤ) := by linarith only [hsm', hP0]
  have hsn' : piSide (S := G.T') G.S'.mM G.n = (P : ℝ) * SequenceAverages.a0 G.T := by
    rw [hmM, piSide_corr, WalkFamilies.piSide_eq]; rfl
  obtain ⟨⟨hk12', hlive'⟩, hcc'⟩ := Finset.mem_filter.1 hk' |>.imp_left Finset.mem_filter.1
  rcases k' with ⟨τ', i'⟩ | c
  swap
  · exact absurd hk12' (not_inr_mem_consK12 OD' T' c)
  obtain ⟨hτT', hntb'⟩ := (mem_consK12 OD' T' τ' i').1 hk12'
  have hτ' := (hT' τ').1 hτT'
  -- a fine site of a set whose centre lies in `τ(Y)` lies near the image of a centre of `Y`
  have hsite' : ∀ {Xs' : Set (Tor (ellT G.T'.L G.T'.mT))},
      hatCells G.S' G.n G.mw G.hmw' G.hC' hmn' Xs' ⊆ Y.image G.cellMap →
      ∀ x' : Site (SequenceAverages.N0 G.T'), G.T'.ef x' ∈ Xs' →
        ∃ cY ∈ Y, ‖G.T'.ef x' - G.cellMap cY‖ ≤ (P : ℝ) * SequenceAverages.a0 G.T / 2 := by
    intro Xs' hsub x' hx'
    obtain ⟨c', hc'Y, -, hxc⟩ := site_cell_of_hat_gen G.S' G.n G.mw G.hmw' G.hC' hmn' hsub hx'
    obtain ⟨cY, hcY, rfl⟩ := Finset.mem_image.1 hc'Y
    refine ⟨cY, hcY, ?_⟩
    have := mem_cell.1 hxc
    rwa [hsn'] at this
  rcases τ' with ⟨j, X', z'⟩ | ⟨j, z'⟩
  · -- a term of the first kind
    have hcc0' : hatCells G.S' G.n G.mw G.hmw' G.hC' hmn' X' ⊆ Y.image G.cellMap := hcc'
    have hτ'₀ := hτ'
    obtain ⟨hj1, hjn, hzZs', hloc', hzX', -⟩ := hτ'
    obtain ⟨C'₀, hCL'₀, hXC'₀, -⟩ := hloc'
    set C' : Set (Tor (ellT G.T'.L G.T'.mT)) := C'₀ with hC'def
    have hCL' : C' ⊆ Lat (ellT G.T'.L G.T'.mT) (piSide (S := G.T') G.S.mM j) := fun c hc => by
      have := hCL'₀ hc; rwa [gridSide_eq_piSideT' hmM] at this
    have hXC' : X' = ⋃ c ∈ C', cell (piSide (S := G.T') G.S.mM j) c := by
      have := hXC'₀; rw [gridSide_eq_piSideT' hmM] at this; exact this
    have hmj : G.S.mM + j ≤ G.T.mT + G.T.k := by omega
    -- the centres of `X'` are images of good centres near `Y`
    have hcpre : ∀ c' ∈ C', ∃ c ∈ Lat (ellT G.T.L G.T.mT) (piSide (S := G.T) G.S.mM j), GoodCell (G := G) c ∧
        G.cellMap c = c' ∧ ∃ cY ∈ Y, ‖c - cY‖ ≤ (P : ℝ) * SequenceAverages.a0 G.T / 2 := fun c' hc' => by
      have e := latPt_spec G.T' (hCL' hc')
      have hcX : G.T'.ef (crd G.T' 0 c') ∈ X' := by
        rw [e, hXC']
        refine Set.mem_iUnion₂.2 ⟨c', hc', ?_⟩
        rw [mem_cell, sub_self, norm_zero]
        exact (div_pos (piSide_pos _ _) two_pos).le
      obtain ⟨cY, hcY, hn⟩ := hsite' hcc0' _ hcX
      rw [e] at hn
      obtain ⟨c, hcL, hgc, hcm, hcn⟩ := lat_pre hR (by omega) hvd hsm hsm' hab hab' (hCL' hc') hcY hn
      exact ⟨c, hcL, hgc, hcm, cY, hcY, hcn⟩
    set C : Set (Tor (ellT G.T.L G.T.mT)) := {c | c ∈ Lat (ellT G.T.L G.T.mT) (piSide (S := G.T) G.S.mM j) ∧
      GoodCell (G := G) c ∧ G.cellMap c ∈ C'} with hCdef
    have hCL : C ⊆ Lat (ellT G.T.L G.T.mT) (piSide (S := G.T) G.S.mM j) := fun c hc => hc.1
    have himg : G.cellMap '' C = C' := by
      ext c'
      constructor
      · rintro ⟨c, hc, rfl⟩; exact hc.2.2
      · intro hc'
        obtain ⟨c, hcL, hgc, hcm, -⟩ := hcpre c' hc'
        exact ⟨c, ⟨hcL, hgc, hcm ▸ hc'⟩, hcm⟩
    have hCnear : ∀ c ∈ C, ∃ cY ∈ Y, ‖c - cY‖ ≤ (P : ℝ) * SequenceAverages.a0 G.T / 2 := fun c hc => by
      obtain ⟨c₁, -, hg₁, hcm₁, cY, hcY, hn⟩ := hcpre (G.cellMap c) hc.2.2
      rw [cellMap_inj_good hg₁ hc.2.1 hcm₁] at hn
      exact ⟨cY, hcY, hn⟩
    -- the base point
    have hzT' : z' ∈ G.T'.TL j := (OD'.Zs_sub j hzZs').1
    have hzL' : z' ∈ Lat (ellT G.T'.L G.T'.mT) (piSide (S := G.T') 0 j) := by
      rw [lat_piSide_eq, zero_add]; exact hzT'
    have hz0' := latPt_spec G.T' hzL'
    obtain ⟨cZ, hcZ, hzn⟩ := hsite' hcc0' (crd G.T' 0 z') (by rw [hz0']; exact hzX')
    rw [hz0'] at hzn
    obtain ⟨z, hzL, hgz, hzm, hzcn⟩ := lat_pre hR (by omega) hvd hsm hsm' hab hab' hzL' hcZ hzn
    have hzT : z ∈ G.T.TL j := by rw [lat_piSide_eq, zero_add] at hzL; exact hzL
    -- the domain and its image
    set X : Set (Tor (ellT G.T.L G.T.mT)) := ⋃ c ∈ C, cell (piSide (S := G.T) G.S.mM j) c with hXdef
    have hdomX : G.domMap j X = X' := by rw [hXdef, domMap_cubes hmj hCL, himg, hXC']
    obtain ⟨hMemIff, hTr, hfine, hdeep⟩ := triple_core hmM hvd hdN hdN' hsm hsm' hab hab' hR.lat hR.deep hR.marg
      hR.marg' hR.half hR.half' OD OD' hNt hj1 hjn hCL hXdef hCnear hzT ⟨cZ, hcZ, hzcn⟩
    have eτ : OldTerm.triple (S := G.S') j (G.domMap j X) (G.cellMap z) = OldTerm.triple j X' z' := by
      rw [hdomX, hzm]
    have hMem : (OldTerm.triple (S := G.S) j X z).Mem OD := hMemIff.1 (eτ ▸ hτ'₀)
    have hntb : ¬ TreatedByBox G.S OD (OldTerm.triple (S := G.S) j X z) := fun h => hntb' (eτ ▸ hTr.2 h)
    -- the index
    obtain ⟨x', hx'X, hζ'⟩ := hlive'
    have hx'f : x' ∈ fineSet G.T' (G.domMap j X) := by rw [hdomX]; exact hx'X
    rw [← hfine] at hx'f
    obtain ⟨x, hxX, rfl⟩ := hx'f
    obtain ⟨i, -, hmap, hζ⟩ := gidx_pre hmM hvd hdN hdN' hab hab' hMs hMs' hsm hsm' h3s (hdeep x hxX) i' hζ'
    -- the centre
    have hhat : hatCells G.S G.n G.mw G.hmw G.hC hab X ⊆ Y := by
      refine hat_sub_of_image hab hR hdeep ?_
      rw [← hatCells_map hmM hvd hdN hdN' hsm2 hsm2' hab hmn' hfine
        fun x hx w hw => hdeep x hx w fun ν => (hw ν).trans (by linarith only [hP0]), hdomX]
      exact hcc0'
    refine ⟨Sum.inl (OldTerm.triple j X z, i), Finset.mem_filter.2 ⟨Finset.mem_filter.2
      ⟨(mem_consK12 OD T _ _).2 ⟨(hT _).2 hMem, hntb⟩, ⟨x, hxX, hζ⟩⟩, hhat⟩, ?_⟩
    show Sum.inl (OldTerm.triple (S := G.S') j (G.domMap j X) (G.cellMap z),
      gidxMap hmM hvd hdN hdN' hMs hMs' hsm hsm' i) = Sum.inl (OldTerm.triple j X' z', i')
    rw [eτ, hmap]
  · -- an action term
    have hcc0' : hatCells G.S' G.n G.mw G.hmw' G.hC' hmn' (actCube G.S' j z') ⊆ Y.image G.cellMap := hcc'
    have hτ'₀ := hτ'
    obtain ⟨hj1, hjn, -, -⟩ := hτ'
    have hzc' : z' ∈ DirectAction.cubeX G.T'.L j z' := fun μ => by
      rw [sub_self]; unfold Blocks.cd; simp
    obtain ⟨cZ, hcZ, hzn⟩ := hsite' hcc0' z' ⟨z', hzc', rfl⟩
    obtain ⟨z, hzX, hzm, hzcn⟩ := site_pre_Y hR hsm hsm' hcZ hzn
    subst hzm
    obtain ⟨hMemIff, hTr, hfine, hdeep⟩ := pair_core hmM hvd hsm hsm' hab hab' hR.lat hR.deep hR.marg hR.marg'
      hR.half hR.half' OD OD' hNt hj1 hjn ⟨cZ, hcZ, hzcn⟩
    have hMem := hMemIff.1 hτ'₀
    have hntb : ¬ TreatedByBox G.S OD (OldTerm.pair (S := G.S) j z) := fun h => hntb' (hTr.2 h)
    obtain ⟨x', hx'X, hζ'⟩ := hlive'
    have hx'f : x' ∈ fineSet G.T' (actCube G.S' j (G.τ.map z)) := ⟨x', hx'X, rfl⟩
    rw [← hfine] at hx'f
    obtain ⟨x, hxX, rfl⟩ := hx'f
    obtain ⟨i, -, hmap, hζ⟩ := gidx_pre hmM hvd hdN hdN' hab hab' hMs hMs' hsm hsm' h3s (hdeep x hxX) i' hζ'
    have hfa : fineSet G.T (actCube G.S j z) = DirectAction.cubeX G.T.L j z := fineSet_actCube G.S j z
    have hhat : hatCells G.S G.n G.mw G.hmw G.hC hab (actCube G.S j z) ⊆ Y := by
      refine hat_sub_of_image hab hR hdeep ?_
      rw [← hatCells_map hmM hvd hdN hdN' hsm2 hsm2' hab hmn' hfine
        fun x hx w hw => hdeep x hx w fun ν => (hw ν).trans (by linarith only [hP0])]
      exact hcc0'
    have hxc : x ∈ DirectAction.cubeX G.T.L j z := by rw [← hfa]; exact hxX
    refine ⟨Sum.inl (OldTerm.pair j z, i), Finset.mem_filter.2 ⟨Finset.mem_filter.2
      ⟨(mem_consK12 OD T _ _).2 ⟨(hT _).2 hMem, hntb⟩, ⟨x, hxc, hζ⟩⟩, hhat⟩, ?_⟩
    show Sum.inl (OldTerm.pair (S := G.S') j (G.τ.map z), gidxMap hmM hvd hdN hdN' hMs hMs' hsm hsm' i) =
      Sum.inl (OldTerm.pair (S := G.S') j (G.τ.map z), i')
    rw [hmap]


include hmM hvd hdN hdN' hab hab' hMs hMs' hsm hsm' h3s in
/-- **The constituents of the first two kinds with centres in `Y` and those with centres in `τ(Y)` correspond**
(the bijection `e₁` of `Vcons_transport`): `consMap` is injective on them and onto. -/
def e12 (hmn' : G.S'.mM + G.n ≤ G.T'.mT + G.T'.k) {Y : Finset (Tor (ellT G.T.L G.T.mT))} (hR : YRegion G Y)
    (OD : OldTermData G.S G.n) (OD' : OldTermData G.S' G.n) (hNt : OD'.Nt = OD.Nt)
    (T : Finset (OldTerm G.S)) (T' : Finset (OldTerm G.S')) (hT : ∀ τ, τ ∈ T ↔ τ.Mem OD)
    (hT' : ∀ τ, τ ∈ T' ↔ τ.Mem OD') :
    {k // k ∈ F12 G.S G.n G.mw G.hmw G.hC hab OD T Y} ≃
      {k' // k' ∈ F12 G.S' G.n G.mw G.hmw' G.hC' hmn' OD' T' (Y.image G.cellMap)} :=
  Equiv.ofBijective
    (fun k => ⟨consMap hmM hvd hdN hdN' hMs hMs' hsm hsm' k.1,
      (consMap_fwd hmM hvd hdN hdN' hab hab' hMs hMs' hsm hsm' h3s hmn' hR OD OD' hNt T T' hT hT' k.2).1⟩)
    ⟨fun k₁ k₂ e => Subtype.ext (consMap_inj hmM hvd hdN hdN' hab hab' hMs hMs' hsm hsm' hR OD OD' hNt T hT k₁.2 k₂.2
        (congrArg Subtype.val e)),
      fun k' => by
        obtain ⟨k, hk, e⟩ := consMap_surj hmM hvd hdN hdN' hab hab' hMs hMs' hsm hsm' h3s hmn' hR OD OD' hNt T T' hT
          hT' k'.2
        exact ⟨⟨k, hk⟩, Subtype.ext e⟩⟩

include hmM hvd hdN hdN' hab hab' hMs hMs' hsm hsm' h3s in
lemma e12_val (hmn' : G.S'.mM + G.n ≤ G.T'.mT + G.T'.k) {Y : Finset (Tor (ellT G.T.L G.T.mT))} (hR : YRegion G Y)
    (OD : OldTermData G.S G.n) (OD' : OldTermData G.S' G.n) (hNt : OD'.Nt = OD.Nt)
    (T : Finset (OldTerm G.S)) (T' : Finset (OldTerm G.S')) (hT : ∀ τ, τ ∈ T ↔ τ.Mem OD)
    (hT' : ∀ τ, τ ∈ T' ↔ τ.Mem OD') (k : {k // k ∈ F12 G.S G.n G.mw G.hmw G.hC hab OD T Y}) :
    (e12 hmM hvd hdN hdN' hab hab' hMs hMs' hsm hsm' h3s hmn' hR OD OD' hNt T T' hT hT' k).1 =
      consMap hmM hvd hdN hdN' hMs hMs' hsm hsm' k.1 := rfl

end WGrid
end GridMaps
end CoreLean
