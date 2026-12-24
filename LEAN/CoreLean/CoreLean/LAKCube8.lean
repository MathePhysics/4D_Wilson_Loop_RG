module

public import CoreLean.LAKCube6

@[expose] public section

/-! # Every contributing term of `𝖪_{□'}` is an image

BALABAN_CORE.tex, proof of `prop:localised-action`(ii): a contributing term of the image cube `□'` is the image of a
contributing term of `□`. Its set lies within `5s` of the corner of `□'` (`set_near_corner`), whose fine site is the image
of that of `□`; so its centres and base point are images of good lattice points within `5s` of the corner
(`lat_pre_gen`), resp. its base site the image of a site of `X̂` (`site_pre_k`); the preimage term lies in `𝒯` and is
treated by its box iff the image is (`triple_core`, `pair_core`), and its box carries a site where `ζ_□ ≠ 0`
(`box_cells_map`, `cubeStep_zeta_X`) (`termMap_surj`).
* `lat_pre_gen`, `site_pre_k`, `surj_triple`, `surj_pair`, `termMap_surj`. -/

open Set
open scoped Classical

noncomputable section

namespace CoreLean
namespace GridMaps

open Lattices WalkFamilies SequenceAverages LatticePaths RetainedSmallField SequenceIndex StepCubes RetainedUnit

namespace WGrid

variable {G : WGrid} {N : ℕ} [NeZero N]

variable (hmM : G.S'.mM = G.S.mM)
  (hvd : G.τ.isId = false → ∀ μ, ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ) ∣ G.τ.v μ)
  (hdN : G.S.L ^ (G.S.mM + G.n) ∣ SequenceAverages.N0 G.T)
  (hdN' : G.S.L ^ (G.S.mM + G.n) ∣ SequenceAverages.N0 G.T')
  (h10 : 10 * G.S.L ^ G.S.mM < G.S.L ^ G.S.mT) (h10' : 10 * G.S'.L ^ G.S'.mM < G.S'.L ^ G.S'.mT)
  (hab : G.S.mM + G.n ≤ G.T.mT + G.T.k) (hab' : G.S.mM + G.n ≤ G.T'.mT + G.T'.k)
  (hMs : ∀ m ≤ G.n, ∃ M : ℕ, 0 < M ∧ Even M ∧ ellT G.S.L G.S.mT = M * stepSide G.S m)
  (hMs' : ∀ m ≤ G.n, ∃ M : ℕ, 0 < M ∧ Even M ∧ ellT G.S'.L G.S'.mT = M * stepSide G.S' m)
  (h3s : ∀ m ≤ G.n, 3 * stepSide (oldSeq G.S G.n) m ≤ ellT G.T.L G.T.mT ∧
    3 * stepSide (oldSeq G.S G.n) m ≤ ellT G.T'.L G.T'.mT)
  {Y : Finset (Tor (ellT G.T.L G.T.mT))} (hR : YRegion G Y) (k : Fin 4 → Fin (stepQ G.S G.n))
  (hk : IsGood G.S G.n k) (hsub : hatCells G.S G.n G.mw G.hmw G.hC hab (cube0 G.S G.n k) ⊆ Y)
  (hkX : crd G.T 0 (kPt G.S G.n k) ∈ G.X) (hk' : IsGood G.S' G.n (imgIdx hmM hvd hdN hdN' k hkX))
  (OD : OldTermData G.S G.n) (OD' : OldTermData G.S' G.n) (hNt : OD'.Nt = OD.Nt)

include hmM hvd hdN hdN' h10 h10' hab hab' hR hsub hkX in
/-- **A lattice point of a grid `π_b` (`a + b ≤ m_M + n`) of the second setting within `Ra₀`, `R ⩽ 12P`, of the image of
the corner is the image of a good lattice point at the same distance from the corner.** -/
lemma lat_pre_gen {a b : ℕ} (hab0 : a + b ≤ G.S.mM + G.n) {d : Tor (ellT G.T'.L G.T'.mT)}
    (hd' : d ∈ Lat (ellT G.T'.L G.T'.mT) (piSide (S := G.T') a b)) {R : ℕ}
    (hR12 : R ≤ 12 * G.S.L ^ (G.S.mM + G.n))
    (hnear : ‖d - G.cellMap (G.T.ef (crd G.T 0 (kPt G.S G.n k)))‖ ≤ (R : ℝ) * SequenceAverages.a0 G.T) :
    ∃ c ∈ Lat (ellT G.T.L G.T.mT) (piSide (S := G.T) a b), GoodCell (G := G) c ∧ G.cellMap c = d ∧
      ‖c - G.T.ef (crd G.T 0 (kPt G.S G.n k))‖ ≤ (R : ℝ) * SequenceAverages.a0 G.T := by
  set P : ℕ := G.S.L ^ (G.S.mM + G.n) with hP
  have hd := deep_of_F3 hab hR k hsub
  have hkg := zp_good k hkX
  have hzm : G.cellMap (G.T.ef (crd G.T 0 (kPt G.S G.n k))) = G.T'.ef (G.τ.map (crd G.T 0 (kPt G.S G.n k))) := by
    unfold cellMap; rw [crd_ef0]
  have h60 : (60 * (P : ℤ)) < (SequenceAverages.N0 G.T : ℤ) := by exact_mod_cast sixtyP_lt h10
  have h60' : (60 * (P : ℤ)) < (SequenceAverages.N0 G.T' : ℤ) := by exact_mod_cast sixtyP_lt' hmM h10'
  have hP0 : (0 : ℤ) ≤ (P : ℤ) := Int.natCast_nonneg _
  have hR' : (R : ℤ) ≤ 12 * (P : ℤ) := by exact_mod_cast hR12
  have h1 : ‖G.T'.ef (crd G.T' 0 d) - G.T'.ef (G.τ.map (crd G.T 0 (kPt G.S G.n k)))‖ ≤
      (R : ℝ) * SequenceAverages.a0 G.T' := by
    rw [latPt_spec G.T' hd', a0_eq_real, ← hzm]; exact hnear
  obtain ⟨e, hw⟩ := fine_near G.T' h1
  have hxw : ofs (crd G.T 0 (kPt G.S G.n k)) ((fun ν => (crd G.T' 0 d ν - G.τ.map (crd G.T 0 (kPt G.S G.n k)) ν).valMinAbs) ∘ G.τ.σ)
      ∈ G.X := hd _ fun ν => (hw (G.τ.σ ν)).trans hR'
  have hpd : G.S.L ^ (a + b) ∣ P := pow_dvd_pow _ hab0
  obtain ⟨c, hcL, hcc, hcm⟩ := cellMap_pre (a := a) (b := b) (by omega) (by omega)
    (fun h μ => (Int.natCast_dvd_natCast.2 hpd).trans (hvd h μ)) hkX
    (fun i => by have := hw (G.τ.σ i); rw [Function.comp_apply]; linarith only [this, hR', h60, hP0])
    (fun i => by have := hw (G.τ.σ i); rw [Function.comp_apply]; linarith only [this, hR', h60', hP0]) hxw hd'
    (e.trans (by rw [Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id]))
  have hgc : GoodCell (G := G) c := ⟨latPt_spec G.T hcL, by rw [hcc]; exact hxw⟩
  refine ⟨c, hcL, hgc, hcm, ?_⟩
  rw [← norm_cellMap_sub hkg hgc, hcm]
  exact hnear

include hmM h10 h10' hab hR hsub hkX in
/-- **A fine site of the second setting within `Ra₀`, `R ⩽ 12P`, of the image of the corner is the image of a site of
`X̂` at the same distance from the corner.** -/
lemma site_pre_k {x' : Site (SequenceAverages.N0 G.T')} {R : ℕ} (hR12 : R ≤ 12 * G.S.L ^ (G.S.mM + G.n))
    (hnear : ‖G.T'.ef x' - G.cellMap (G.T.ef (crd G.T 0 (kPt G.S G.n k)))‖ ≤ (R : ℝ) * SequenceAverages.a0 G.T) :
    ∃ x : Site (SequenceAverages.N0 G.T), x ∈ G.X ∧ G.τ.map x = x' ∧
      ‖G.T.ef x - G.T.ef (crd G.T 0 (kPt G.S G.n k))‖ ≤ (R : ℝ) * SequenceAverages.a0 G.T := by
  set P : ℕ := G.S.L ^ (G.S.mM + G.n) with hP
  have hd := deep_of_F3 hab hR k hsub
  have hkg := zp_good k hkX
  have hzm : G.cellMap (G.T.ef (crd G.T 0 (kPt G.S G.n k))) = G.T'.ef (G.τ.map (crd G.T 0 (kPt G.S G.n k))) := by
    unfold cellMap; rw [crd_ef0]
  have h60 : (60 * (P : ℤ)) < (SequenceAverages.N0 G.T : ℤ) := by exact_mod_cast sixtyP_lt h10
  have h60' : (60 * (P : ℤ)) < (SequenceAverages.N0 G.T' : ℤ) := by exact_mod_cast sixtyP_lt' hmM h10'
  have hP0 : (0 : ℤ) ≤ (P : ℤ) := Int.natCast_nonneg _
  have hR' : (R : ℤ) ≤ 12 * (P : ℤ) := by exact_mod_cast hR12
  have h1 : ‖G.T'.ef x' - G.T'.ef (G.τ.map (crd G.T 0 (kPt G.S G.n k)))‖ ≤ (R : ℝ) * SequenceAverages.a0 G.T' := by
    rw [a0_eq_real, ← hzm]; exact hnear
  obtain ⟨e, hw₀⟩ := fine_near G.T' h1
  set w₀ : Fin 4 → ℤ := fun ν => (x' ν - G.τ.map (crd G.T 0 (kPt G.S G.n k)) ν).valMinAbs with hwdef
  obtain ⟨w, hww⟩ : ∃ w : Fin 4 → ℤ, w₀ = w ∘ G.τ.σ.symm :=
    ⟨w₀ ∘ G.τ.σ, by rw [Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id]⟩
  have hw₁ : ∀ ν, |w₀ ν| ≤ (R : ℤ) := hw₀
  replace e : x' = ofs (G.τ.map (crd G.T 0 (kPt G.S G.n k))) w₀ := e
  rw [hww] at e hw₁
  have hw : ∀ ν, |w ν| ≤ (R : ℤ) := fun ν => by
    have := hw₁ (G.τ.σ ν); rwa [Function.comp_apply, Equiv.symm_apply_apply] at this
  have hxw : ofs (crd G.T 0 (kPt G.S G.n k)) w ∈ G.X := hd w fun ν => (hw ν).trans hR'
  have hτ : G.τ.map (ofs (crd G.T 0 (kPt G.S G.n k)) w) = x' := by
    rw [G.τ.map_ofs hkX hxw (fun i => by linarith only [hw i, hR', h60, hP0])
      (fun i => by linarith only [hw i, hR', h60', hP0])]
    exact e.symm
  refine ⟨ofs (crd G.T 0 (kPt G.S G.n k)) w, hxw, hτ, ?_⟩
  rw [← norm_map_sub hxw hkg, hτ]
  exact hnear

include hmM hvd hdN hdN' h10 h10' hab hab' hMs hMs' h3s hR hsub hNt in
/-- **A contributing term of the first kind of `□'` is an image.** -/
theorem surj_triple {j : ℕ} {X' : Set (Tor (ellT G.T'.L G.T'.mT))} {z' : Tor (ellT G.T'.L G.T'.mT)}
    (hτ' : KCond OD' (Fin.last G.n) ⟨imgIdx hmM hvd hdN hdN' k hkX, hk'⟩ (OldTerm.triple (S := G.S') j X' z')) :
    ∃ τ, KCond OD (Fin.last G.n) ⟨k, hk⟩ τ ∧ G.termMap τ = OldTerm.triple (S := G.S') j X' z' := by
  set P : ℕ := G.S.L ^ (G.S.mM + G.n) with hP
  have hmk : G.n ≤ G.S.k := by have := G.hjk; omega
  have hmk' : G.n ≤ G.S'.k := by have := G.hjk; rw [G.hk]; omega
  have hs := stepSide_pos G.S G.n
  have ha0 := CoreLean.SequenceAverages.a0_pos G.T
  have hsP : stepSide G.S G.n = (P : ℝ) * SequenceAverages.a0 G.T := CoreLean.RetainedSmallField.stepSide_eq G.S G.n
  have h5 : ((5 * P : ℕ) : ℝ) * SequenceAverages.a0 G.T = 5 * stepSide G.S G.n := by rw [hsP]; push_cast; ring
  have hsm := cube_hsm11 (G := G) h10
  have hsm' := cube_hsm11' (G := G) hmM h10'
  have hP0 : (0 : ℤ) ≤ (P : ℤ) := Int.natCast_nonneg _
  have hd := deep_of_F3 hab hR k hsub
  have hz : G.T.ef (crd G.T 0 (kPt G.S G.n k)) = kPt G.S G.n k := by
    have hkL := kPt_lat G.S G.n k
    rw [CoreLean.RetainedSmallField.stepSide_eq] at hkL
    exact ef_crd_of_lat G.T hkL
  have hkk : kPt G.S' G.n (imgIdx hmM hvd hdN hdN' k hkX) = G.cellMap (G.T.ef (crd G.T 0 (kPt G.S G.n k))) := by
    rw [kPt_imgIdx hmM hvd hdN hdN' hmk' k hkX]; unfold cellMap; rw [crd_ef0]
  have hnear' : ∀ x ∈ X', ‖x - G.cellMap (G.T.ef (crd G.T 0 (kPt G.S G.n k)))‖ ≤ 5 * stepSide G.S G.n := by
    intro x hx
    have h := set_near_corner G.S' OD' _ hk' hτ' x hx
    rw [hkk, stepSide_corr hmM] at h
    exact h
  have hMem' := hτ'.1
  obtain ⟨hj1, hjn, hzZs', hloc', hzX', -⟩ := hMem'
  obtain ⟨C'₀, hCL'₀, hXC'₀, -⟩ := hloc'
  set C' : Set (Tor (ellT G.T'.L G.T'.mT)) := C'₀ with hC'def
  have hCL' : C' ⊆ Lat (ellT G.T'.L G.T'.mT) (piSide (S := G.T') G.S.mM j) := fun c hc => by
    have := hCL'₀ hc; rwa [gridSide_eq_piSideT' hmM] at this
  have hXC' : X' = ⋃ c ∈ C', cell (piSide (S := G.T') G.S.mM j) c := by
    have := hXC'₀; rw [gridSide_eq_piSideT' hmM] at this; exact this
  have hmj : G.S.mM + j ≤ G.T.mT + G.T.k := by omega
  -- the centres
  have hcX' : ∀ c' ∈ C', c' ∈ X' := fun c' hc' => by
    rw [hXC']
    refine Set.mem_iUnion₂.2 ⟨c', hc', ?_⟩
    rw [mem_cell, sub_self, norm_zero]
    exact (div_pos (piSide_pos _ _) two_pos).le
  have hpre : ∀ c' ∈ C', ∃ c ∈ Lat (ellT G.T.L G.T.mT) (piSide (S := G.T) G.S.mM j), GoodCell (G := G) c ∧
      G.cellMap c = c' ∧ ‖c - G.T.ef (crd G.T 0 (kPt G.S G.n k))‖ ≤ 5 * stepSide G.S G.n := fun c' hc' => by
    obtain ⟨c, hcL, hcg, hcm, hcn⟩ := lat_pre_gen hmM hvd hdN hdN' h10 h10' hab hab' hR k hsub hkX (a := G.S.mM) (b := j)
      (by omega) (hCL' hc') (R := 5 * P) (by omega) (by rw [h5]; exact hnear' c' (hcX' c' hc'))
    exact ⟨c, hcL, hcg, hcm, by rw [← h5]; exact hcn⟩
  set C : Set (Tor (ellT G.T.L G.T.mT)) := {c | c ∈ Lat (ellT G.T.L G.T.mT) (piSide (S := G.T) G.S.mM j) ∧
    GoodCell (G := G) c ∧ G.cellMap c ∈ C' ∧ ‖c - G.T.ef (crd G.T 0 (kPt G.S G.n k))‖ ≤ 5 * stepSide G.S G.n} with hCdef
  have hCL : C ⊆ Lat (ellT G.T.L G.T.mT) (piSide (S := G.T) G.S.mM j) := fun c hc => hc.1
  have himg : G.cellMap '' C = C' := by
    ext c'
    constructor
    · rintro ⟨c, hc, rfl⟩; exact hc.2.2.1
    · intro hc'
      obtain ⟨c, hcL, hcg, hcm, hcn⟩ := hpre c' hc'
      exact ⟨c, ⟨hcL, hcg, hcm ▸ hc', hcn⟩, hcm⟩
  have hnY : ∀ c : Tor (ellT G.T.L G.T.mT), GoodCell (G := G) c →
      ‖c - G.T.ef (crd G.T 0 (kPt G.S G.n k))‖ ≤ 5 * stepSide G.S G.n →
      ∃ cY ∈ Y, ‖c - cY‖ ≤ ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℝ) * SequenceAverages.a0 G.T / 2 := by
    intro c hcg hcn
    have hc0 : G.T.ef (crd G.T 0 c) ∈ cube0 G.S G.n k := by
      rw [hcg.1]
      refine near_cube0 G.S hmk k ?_
      have h := hcn
      rw [hz] at h
      exact h.trans (by linarith only [hs])
    obtain ⟨cY, hcY, h⟩ := site_near_Y hab k hsub hc0
    rw [hcg.1, hsP] at h
    exact ⟨cY, hcY, h⟩
  -- the base point
  have hzT' : z' ∈ G.T'.TL j := (OD'.Zs_sub j hzZs').1
  have hzL' : z' ∈ Lat (ellT G.T'.L G.T'.mT) (piSide (S := G.T') 0 j) := by
    rw [lat_piSide_eq, zero_add]; exact hzT'
  obtain ⟨z, hzL, hzg, hzm, hzn⟩ := lat_pre_gen hmM hvd hdN hdN' h10 h10' hab hab' hR k hsub hkX (a := 0) (b := j)
    (by omega) hzL' (R := 5 * P) (by omega) (by rw [h5]; exact hnear' z' hzX')
  rw [h5] at hzn
  have hzT : z ∈ G.T.TL j := by rw [lat_piSide_eq, zero_add] at hzL; exact hzL
  set X : Set (Tor (ellT G.T.L G.T.mT)) := ⋃ c ∈ C, cell (piSide (S := G.T) G.S.mM j) c with hXdef
  have hdomX : G.domMap j X = X' := by rw [hXdef, domMap_cubes hmj hCL, himg, hXC']
  obtain ⟨hMemIff, hTr, -, -⟩ := triple_core hmM hvd hdN hdN' hsm hsm' hab hab' hR.lat hR.deep hR.marg hR.marg'
    hR.half hR.half' OD OD' hNt hj1 hjn hCL hXdef (fun c hc => hnY c hc.2.1 hc.2.2.2) hzT (hnY z hzg hzn)
  have eτ : G.termMap (OldTerm.triple (S := G.S) j X z) = OldTerm.triple (S := G.S') j X' z' := by
    show OldTerm.triple (S := G.S') j (G.domMap j X) (G.cellMap z) = _
    rw [hdomX, hzm]
  have hM1 : (OldTerm.triple (S := G.S') j (G.domMap j X) (G.cellMap z)).Mem OD' := by
    rw [hdomX, hzm]; exact hτ'.1
  have hT1 : TreatedByBox G.S' OD' (OldTerm.triple (S := G.S') j (G.domMap j X) (G.cellMap z)) := by
    rw [hdomX, hzm]; exact hτ'.2.1
  -- the site of the box where `ζ_□ ≠ 0`
  have has : piSide (S := G.T) G.S.mM j ≤ stepSide G.S G.n := by
    rw [hsP, WalkFamilies.piSide_eq]
    have := (pow_scale_le_n (G := G) hjn).2
    have h1 : ((G.S.L ^ (G.S.mM + j) : ℕ) : ℝ) ≤ (P : ℝ) := by exact_mod_cast this
    exact mul_le_mul_of_nonneg_right h1 ha0.le
  obtain ⟨hbox, hbn⟩ := box_cells_map hmM hR hvd hdN hdN' h10 h10' hab hab' k hsub hkX (C := C) (fun c hc => hc.2.1)
    (fun c hc => hc.2.2.2) (piSide_pos _ _).le has
  have hX'' : (⋃ d ∈ G.cellMap '' C, cell (piSide (S := G.T) G.S.mM j) d) = X' := by
    rw [himg, hXC', piSide_corr]
  obtain ⟨-, -, -, x', hx', hζ'⟩ := hτ'
  have hx0 := hx'
  rw [← hX''] at hx0
  have hx'' : x' ∈ fineSet G.T' (Zl G.S' (level G.S' G.n (⋃ d ∈ G.cellMap '' C, cell (piSide (S := G.T) G.S.mM j) d))
      (⋃ d ∈ G.cellMap '' C, cell (piSide (S := G.T) G.S.mM j) d)) := hx0
  rw [← hbox] at hx''
  obtain ⟨x, hx, rfl⟩ := hx''
  obtain ⟨u, hu, hxu⟩ := hbn x hx
  have hxX : x ∈ G.X := by rw [hxu]; exact hd u fun ν => (hu ν).trans (by linarith only [hP0])
  refine ⟨OldTerm.triple (S := G.S) j X z, ⟨hMemIff.1 hM1, hTr.1 hT1, by show j ≤ G.S.k; omega, x, hx, ?_⟩, eτ⟩
  rw [← cubeStep_zeta_X hmM hvd hdN hdN' h10 h10' hab hab' hMs hMs' h3s hR k hsub hkX hk hk' hxX]
  exact hζ'

include hmM hvd hdN hdN' h10 h10' hab hab' hMs hMs' h3s hR hsub hNt in
/-- **A contributing action term of `□'` is an image.** -/
theorem surj_pair {j : ℕ} {z' : Site (SequenceAverages.N0 G.T')}
    (hτ' : KCond OD' (Fin.last G.n) ⟨imgIdx hmM hvd hdN hdN' k hkX, hk'⟩ (OldTerm.pair (S := G.S') j z')) :
    ∃ τ, KCond OD (Fin.last G.n) ⟨k, hk⟩ τ ∧ G.termMap τ = OldTerm.pair (S := G.S') j z' := by
  set P : ℕ := G.S.L ^ (G.S.mM + G.n) with hP
  have hmk : G.n ≤ G.S.k := by have := G.hjk; omega
  have hmk' : G.n ≤ G.S'.k := by have := G.hjk; rw [G.hk]; omega
  have hs := stepSide_pos G.S G.n
  have ha0 := CoreLean.SequenceAverages.a0_pos G.T
  have hsP : stepSide G.S G.n = (P : ℝ) * SequenceAverages.a0 G.T := CoreLean.RetainedSmallField.stepSide_eq G.S G.n
  have h5 : ((5 * P : ℕ) : ℝ) * SequenceAverages.a0 G.T = 5 * stepSide G.S G.n := by rw [hsP]; push_cast; ring
  have hsm := cube_hsm11 (G := G) h10
  have hsm' := cube_hsm11' (G := G) hmM h10'
  have hP0 : (0 : ℤ) ≤ (P : ℤ) := Int.natCast_nonneg _
  have hd := deep_of_F3 hab hR k hsub
  have hz : G.T.ef (crd G.T 0 (kPt G.S G.n k)) = kPt G.S G.n k := by
    have hkL := kPt_lat G.S G.n k
    rw [CoreLean.RetainedSmallField.stepSide_eq] at hkL
    exact ef_crd_of_lat G.T hkL
  have hkk : kPt G.S' G.n (imgIdx hmM hvd hdN hdN' k hkX) = G.cellMap (G.T.ef (crd G.T 0 (kPt G.S G.n k))) := by
    rw [kPt_imgIdx hmM hvd hdN hdN' hmk' k hkX]; unfold cellMap; rw [crd_ef0]
  have hMem' := hτ'.1
  obtain ⟨hj1, hjn, -, -⟩ := hMem'
  have hspj : sp G.S.L G.S.k j = ((G.S.L ^ j : ℕ) : ℝ) * SequenceAverages.a0 G.T := by
    have e := WalkFamilies.sp_eq_a0 (S := G.S) j
    push_cast at e ⊢
    exact e
  have hsp0 : 0 < sp G.S.L G.S.k j := by
    rw [hspj]; exact mul_pos (Nat.cast_pos.2 (pow_pos G.S.Lpos _)) ha0
  have hsp' : sp G.S'.L G.S'.k j = sp G.S.L G.S.k j := by rw [G.hL, G.hk]
  have hzc' : G.S'.ef z' ∈ (OldTerm.pair (S := G.S') j z').set := by
    show G.S'.ef z' ∈ cell (2 * sp G.S'.L G.S'.k j) (G.S'.ef z')
    exact mem_cell.2 (by rw [sub_self, norm_zero, hsp']; linarith only [hsp0])
  have hzn' : ‖G.T'.ef z' - G.cellMap (G.T.ef (crd G.T 0 (kPt G.S G.n k)))‖ ≤
      ((5 * P : ℕ) : ℝ) * SequenceAverages.a0 G.T := by
    have h := set_near_corner G.S' OD' _ hk' hτ' _ hzc'
    rw [hkk, stepSide_corr hmM, ← h5] at h
    exact h
  obtain ⟨z, hzX, hzm, hzn⟩ := site_pre_k hmM h10 h10' hab hR k hsub hkX (R := 5 * P) (by omega) hzn'
  rw [h5] at hzn
  subst hzm
  have hz0 : G.T.ef z ∈ cube0 G.S G.n k := by
    refine near_cube0 G.S hmk k ?_
    have h := hzn
    rw [hz] at h
    exact h.trans (by linarith only [hs])
  obtain ⟨cY, hcY, hzY⟩ := site_near_Y hab k hsub hz0
  rw [hsP] at hzY
  obtain ⟨hMemIff, hTr, -, -⟩ := pair_core hmM hvd hsm hsm' hab hab' hR.lat hR.deep hR.marg hR.marg'
    hR.half hR.half' OD OD' hNt hj1 hjn ⟨cY, hcY, hzY⟩
  -- the site of the box where `ζ_□ ≠ 0`
  set a : ℝ := 2 * sp G.S.L G.S.k j with hadef
  have hLj : 2 * G.S.L ^ j ≤ P := by
    have h1 := G.hMw
    have h2 : G.S.L ^ (G.S.mM + G.n) = G.S.L ^ G.S.mM * G.S.L ^ G.n := pow_add _ _ _
    have h3 : G.S.L ^ j ≤ G.S.L ^ G.n := Nat.pow_le_pow_right G.S.Lpos hjn
    have h5' : 80 ≤ G.S.L ^ G.S.mM := by have := Nat.one_le_pow (G.mw + 1) G.S.L G.S.Lpos; omega
    have h6 : 80 * G.S.L ^ G.n ≤ G.S.L ^ G.S.mM * G.S.L ^ G.n := Nat.mul_le_mul_right _ h5'
    rw [hP, h2]; omega
  have has : a ≤ stepSide G.S G.n := by
    rw [hadef, hsP, hspj]
    have : (2 * ((G.S.L ^ j : ℕ) : ℝ)) ≤ (P : ℝ) := by exact_mod_cast hLj
    have h' := mul_le_mul_of_nonneg_right this ha0.le
    linarith only [h']
  have hCg : ∀ c ∈ ({G.T.ef z} : Set (Tor (ellT G.T.L G.T.mT))), GoodCell (G := G) c := by
    intro c hc
    rw [Set.mem_singleton_iff] at hc
    subst hc
    exact ⟨by rw [crd_ef0], by rw [crd_ef0]; exact hzX⟩
  have hCn : ∀ c ∈ ({G.T.ef z} : Set (Tor (ellT G.T.L G.T.mT))),
      ‖c - G.T.ef (crd G.T 0 (kPt G.S G.n k))‖ ≤ 5 * stepSide G.S G.n := by
    intro c hc
    rw [Set.mem_singleton_iff] at hc
    subst hc
    exact hzn
  obtain ⟨hbox, hbn⟩ := box_cells_map hmM hR hvd hdN hdN' h10 h10' hab hab' k hsub hkX hCg hCn
    (by rw [hadef]; linarith only [hsp0]) has
  have hX'' : (⋃ d ∈ G.cellMap '' ({G.T.ef z} : Set (Tor (ellT G.T.L G.T.mT))), cell a d) =
      (OldTerm.pair (S := G.S') j (G.τ.map z)).set := by
    rw [Set.image_singleton, Set.biUnion_singleton]
    show cell a (G.cellMap (G.T.ef z)) = cell (2 * sp G.S'.L G.S'.k j) (G.S'.ef (G.τ.map z))
    have e1 : G.cellMap (G.T.ef z) = G.T'.ef (G.τ.map z) := by unfold cellMap; rw [crd_ef0]
    rw [e1, hadef, hsp']
    rfl
  have hX : (OldTerm.pair (S := G.S) j z).set = ⋃ c ∈ ({G.T.ef z} : Set (Tor (ellT G.T.L G.T.mT))), cell a c := by
    rw [Set.biUnion_singleton]; rfl
  have hM1 := hτ'.1
  have hT1 := hτ'.2.1
  obtain ⟨-, -, -, x', hx', hζ'⟩ := hτ'
  have hx0 : G.S'.ef x' ∈ Zl G.S' (level G.S' G.n (OldTerm.pair (S := G.S') j (G.τ.map z)).set)
      (OldTerm.pair (S := G.S') j (G.τ.map z)).set := hx'
  rw [← hX''] at hx0
  have hx'' : x' ∈ fineSet G.T' (Zl G.S' (level G.S' G.n
      (⋃ d ∈ G.cellMap '' ({G.T.ef z} : Set (Tor (ellT G.T.L G.T.mT))), cell a d))
      (⋃ d ∈ G.cellMap '' ({G.T.ef z} : Set (Tor (ellT G.T.L G.T.mT))), cell a d)) := hx0
  rw [← hbox] at hx''
  obtain ⟨x, hx, rfl⟩ := hx''
  obtain ⟨u, hu, hxu⟩ := hbn x hx
  have hxX : x ∈ G.X := by rw [hxu]; exact hd u fun ν => (hu ν).trans (by linarith only [hP0])
  refine ⟨OldTerm.pair (S := G.S) j z, ⟨hMemIff.1 hM1, hTr.1 hT1, by show j ≤ G.S.k; omega, x, ?_, ?_⟩, rfl⟩
  · show G.S.ef x ∈ Zl G.S (level G.S G.n (OldTerm.pair (S := G.S) j z).set) (OldTerm.pair (S := G.S) j z).set
    rw [hX]; exact hx
  · rw [← cubeStep_zeta_X hmM hvd hdN hdN' h10 h10' hab hab' hMs hMs' h3s hR k hsub hkX hk hk' hxX]
    exact hζ'

include hmM hvd hdN hdN' h10 h10' hab hab' hMs hMs' h3s hR hsub hNt in
/-- **Every contributing term of `𝖪_{□'}` is the image of a contributing term of `𝖪_□`** (see the module
documentation). -/
theorem termMap_surj {τ' : OldTerm G.S'}
    (hτ' : KCond OD' (Fin.last G.n) ⟨imgIdx hmM hvd hdN hdN' k hkX, hk'⟩ τ') :
    ∃ τ, KCond OD (Fin.last G.n) ⟨k, hk⟩ τ ∧ G.termMap τ = τ' := by
  rcases τ' with ⟨j, X', z'⟩ | ⟨j, z'⟩
  · exact surj_triple hmM hvd hdN hdN' h10 h10' hab hab' hMs hMs' h3s hR k hk hsub hkX hk' OD OD' hNt hτ'
  · exact surj_pair hmM hvd hdN hdN' h10 h10' hab hab' hMs hMs' h3s hR k hk hsub hkX hk' OD OD' hNt hτ'

end WGrid
end GridMaps
end CoreLean
