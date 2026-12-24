module

public import CoreLean.LAPairGeom
public import CoreLean.LAVgCongr
public import CoreLean.PairTerms6
public import CoreLean.SecondEntry22
public import CoreLean.LACellPre
public import CoreLean.PairTerms5
public import CoreLean.LAGeom1

@[expose] public section

/-! # The boxes `Z^{(l)}_X` of corresponding sets: cells and their centres

BALABAN_CORE.tex, `def:old-terms` (the box `Z_τ = Z^{(λ)}_{X_τ}`) and the proof of `prop:localised-action`(ii):
* a point of a cell of the side `a` about `c` lies within `r > 0` of `p` iff `|c − p| < r + a/2` (`cell_near_iff`; for
  the converse the point of the cell nearest to `p` in every coordinate), and so for a union of cells
  (`union_near_iff`);
* `Z^{(l)}_X` is the union of the cells of `π_{l−1}` with centres in `DZ l X` (`Zl_eq_cells`), the lattice points within
  `s` of a lattice point within `s/2` of `X`, `s = Ma_{l−1}`; for a union of cells of the side `a` about the points of
  `C`, the centres are the lattice points within `s` of a lattice point within `(s + a)/2` of a point of `C`
  (`mem_DZ_cells`).
* `cell_near_iff`, `union_near_iff`, `DZ`, `Zl_eq_cells`, `mem_DZ_cells`. -/

open Set
open scoped Classical

noncomputable section

namespace CoreLean
namespace GridMaps

open Lattices WalkFamilies SequenceAverages LatticePaths RetainedSmallField SequenceIndex StepCubes RetainedUnit

/-- **A point of the cell of the side `a` about `c` lies within `r > 0` of `p` iff `|c − p| < r + a/2`.** -/
lemma cell_near_iff {ℓ : ℝ} [Fact (0 < ℓ)] {a r : ℝ} (ha : 0 ≤ a) (hr : 0 < r) (c p : Tor ℓ) :
    (∃ x ∈ cell a c, ‖x - p‖ < r) ↔ ‖c - p‖ < r + a / 2 := by
  constructor
  · rintro ⟨x, hx, hxp⟩
    rw [mem_cell] at hx
    have e : c - p = -(x - c) + (x - p) := by abel
    rw [e]
    have t := norm_add_le (-(x - c)) (x - p)
    rw [norm_neg] at t
    linarith only [t, hx, hxp]
  · intro h
    have hℓ : (0 : ℝ) < ℓ := Fact.out
    -- in every coordinate a real offset within `a/2` whose distance to that of `p` is below `r`
    have hcoord : ∀ ν, ∃ t : ℝ, |t| ≤ a / 2 ∧ ‖(c ν + ((t : ℝ) : AddCircle ℓ)) - p ν‖ < r := by
      intro ν
      set θ := StepCubes.rep ℓ (p ν - c ν) with hθ
      have hcoe : ((θ : ℝ) : AddCircle ℓ) = p ν - c ν := StepCubes.coe_rep ℓ _
      have hθm := StepCubes.rep_mem ℓ (p ν - c ν)
      have hθn : ‖p ν - c ν‖ = |θ| := by
        rw [← hcoe]; exact (AddCircle.norm_coe_eq_abs_iff ℓ hℓ.ne').2
          (by rw [abs_of_pos hℓ]; exact abs_le.2 ⟨hθm.1, hθm.2.le⟩)
      have hθlt : |θ| < r + a / 2 := by
        rw [← hθn, ← norm_neg, neg_sub]
        exact (norm_le_pi_norm (c - p) ν).trans_lt h
      have key : ∀ t : ℝ, ‖(c ν + ((t : ℝ) : AddCircle ℓ)) - p ν‖ ≤ |t - θ| := fun t => by
        have e : (c ν + ((t : ℝ) : AddCircle ℓ)) - p ν = ((t - θ : ℝ) : AddCircle ℓ) := by
          rw [AddCircle.coe_sub, hcoe]; abel
        rw [e]; exact norm_coe_le _
      rcases le_or_gt (|θ|) (a / 2) with h1 | h1
      · refine ⟨θ, h1, (key θ).trans_lt ?_⟩
        rw [sub_self, abs_zero]; exact hr
      · rcases le_or_gt 0 θ with h2 | h2
        · refine ⟨a / 2, by rw [abs_of_nonneg (by linarith only [ha])], (key _).trans_lt ?_⟩
          rw [abs_of_nonneg h2] at h1 hθlt
          rw [abs_of_nonpos (by linarith only [h1])]
          linarith only [hθlt]
        · refine ⟨-(a / 2), by rw [abs_neg, abs_of_nonneg (by linarith only [ha])], (key _).trans_lt ?_⟩
          rw [abs_of_neg h2] at h1 hθlt
          rw [abs_of_nonneg (by linarith only [h1])]
          linarith only [hθlt]
    choose t ht using hcoord
    refine ⟨fun ν => c ν + ((t ν : ℝ) : AddCircle ℓ), ?_, ?_⟩
    · rw [mem_cell]
      refine (pi_norm_le_iff_of_nonneg (by linarith only [ha])).2 fun ν => ?_
      rw [Pi.sub_apply, add_sub_cancel_left]
      exact (norm_coe_le _).trans (ht ν).1
    · exact (pi_norm_lt_iff hr).2 fun ν => (ht ν).2

/-- **A point of a union of cells lies within `r > 0` of `p` iff a centre lies within `r + a/2`.** -/
lemma union_near_iff {ℓ : ℝ} [Fact (0 < ℓ)] {a r : ℝ} (ha : 0 ≤ a) (hr : 0 < r) (C : Set (Tor ℓ)) (p : Tor ℓ) :
    (∃ x ∈ ⋃ c ∈ C, cell a c, ‖x - p‖ < r) ↔ ∃ c ∈ C, ‖c - p‖ < r + a / 2 := by
  constructor
  · rintro ⟨x, hx, hxp⟩
    obtain ⟨c, hc, hxc⟩ := Set.mem_iUnion₂.1 hx
    exact ⟨c, hc, (cell_near_iff ha hr c p).1 ⟨x, hxc, hxp⟩⟩
  · rintro ⟨c, hc, hcp⟩
    obtain ⟨x, hxc, hxp⟩ := (cell_near_iff ha hr c p).2 hcp
    exact ⟨x, Set.mem_iUnion₂.2 ⟨c, hc, hxc⟩, hxp⟩

/-- **The centres of the cells of `Z^{(l)}_X`.** -/
def DZ (S : SeqDom) (l : ℕ) (X : Set (Tor (ellT S.L S.mT))) : Set (Tor (ellT S.L S.mT)) :=
  {c | c ∈ Lat (ellT S.L S.mT) (stepSide S (l - 1)) ∧
    ∃ c' ∈ Lat (ellT S.L S.mT) (stepSide S (l - 1)), ‖c - c'‖ ≤ stepSide S (l - 1) ∧
      ∃ x ∈ X, ‖x - c'‖ < stepSide S (l - 1) / 2}

/-- **`Z^{(l)}_X` is the union of the cells of `π_{l−1}` about the points of `DZ l X`.** -/
lemma Zl_eq_cells (S : SeqDom) (l : ℕ) (X : Set (Tor (ellT S.L S.mT))) :
    Zl S l X = ⋃ c ∈ DZ S l X, cell (stepSide S (l - 1)) c := by
  ext y
  simp only [Zl, DZ, Set.mem_setOf_eq, Set.mem_iUnion, mem_cell, exists_prop]
  constructor
  · rintro ⟨c, hc, hyc, c', hc', hcc', x, hx, hxc'⟩
    exact ⟨c, ⟨hc, c', hc', hcc', x, hx, hxc'⟩, hyc⟩
  · rintro ⟨c, ⟨hc, c', hc', hcc', x, hx, hxc'⟩, hyc⟩
    exact ⟨c, hc, hyc, c', hc', hcc', x, hx, hxc'⟩

/-- **The centres of the box of a union of cells of the side `a ≥ 0` about the points of `C`.** -/
lemma mem_DZ_cells (S : SeqDom) (l : ℕ) {a : ℝ} (ha : 0 ≤ a) (C : Set (Tor (ellT S.L S.mT)))
    (c : Tor (ellT S.L S.mT)) :
    c ∈ DZ S l (⋃ c₀ ∈ C, cell a c₀) ↔ c ∈ Lat (ellT S.L S.mT) (stepSide S (l - 1)) ∧
      ∃ c' ∈ Lat (ellT S.L S.mT) (stepSide S (l - 1)), ‖c - c'‖ ≤ stepSide S (l - 1) ∧
        ∃ c₀ ∈ C, ‖c₀ - c'‖ < stepSide S (l - 1) / 2 + a / 2 := by
  have hs : 0 < stepSide S (l - 1) / 2 := by have := stepSide_pos S (l - 1); linarith only [this]
  unfold DZ
  simp only [Set.mem_setOf_eq]
  refine and_congr Iff.rfl (exists_congr fun c' => and_congr Iff.rfl (and_congr Iff.rfl ?_))
  exact union_near_iff ha hs C c'

namespace WGrid

variable {G : WGrid}

/-- `Ma_n` as the side of the cells of `π_n` in the first setting. -/
lemma stepSide_eq_piSideS : stepSide G.S G.n = piSide (S := G.T) G.S.mM G.n := by
  rw [← gridSide_eq_stepSide]; rfl

/-- The same in the second setting. -/
lemma stepSide_eq_piSideS' (hmM : G.S'.mM = G.S.mM) : stepSide G.S' G.n = piSide (S := G.T') G.S.mM G.n := by
  rw [← gridSide_eq_stepSide, gridSide_eq_piSideT' hmM]

variable (hmM : G.S'.mM = G.S.mM)
  (hvd : G.τ.isId = false → ∀ μ, ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ) ∣ G.τ.v μ)
  (hdN : G.S.L ^ (G.S.mM + G.n) ∣ SequenceAverages.N0 G.T)
  (hdN' : G.S.L ^ (G.S.mM + G.n) ∣ SequenceAverages.N0 G.T')
  (h10 : 10 * G.S.L ^ G.S.mM < G.S.L ^ G.S.mT) (h10' : 10 * G.S'.L ^ G.S'.mM < G.S'.L ^ G.S'.mT)
  (hab : G.S.mM + G.n ≤ G.T.mT + G.T.k) (hab' : G.S.mM + G.n ≤ G.T'.mT + G.T'.k)
  (k : Fin 4 → Fin (stepQ G.S G.n))
  (hd : ∀ w : Fin 4 → ℤ, (∀ ν, |w ν| ≤ 12 * ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ)) →
    ofs (crd G.T 0 (kPt G.S G.n k)) w ∈ G.X)
  (hkX : crd G.T 0 (kPt G.S G.n k) ∈ G.X)

include hd in
/-- **A lattice point within `Ra₀`, `R ⩽ 12P`, of the corner `sk` is a good cell.** -/
lemma good_near_k {a b : ℕ} {c : Tor (ellT G.T.L G.T.mT)} (hc : c ∈ Lat (ellT G.T.L G.T.mT) (piSide (S := G.T) a b))
    {R : ℕ} (hR : R ≤ 12 * G.S.L ^ (G.S.mM + G.n))
    (hnear : ‖c - G.T.ef (crd G.T 0 (kPt G.S G.n k))‖ ≤ (R : ℝ) * SequenceAverages.a0 G.T) :
    GoodCell (G := G) c ∧ ∃ u : Fin 4 → ℤ, (∀ ν, |u ν| ≤ (R : ℤ)) ∧ crd G.T 0 c = ofs (crd G.T 0 (kPt G.S G.n k)) u := by
  have hz : G.T.ef (crd G.T 0 (kPt G.S G.n k)) = kPt G.S G.n k := by
    have hkL := kPt_lat G.S G.n k
    rw [CoreLean.RetainedSmallField.stepSide_eq] at hkL
    exact ef_crd_of_lat G.T hkL
  have e := latPt_spec G.T hc
  have h1 : ‖G.T.ef (crd G.T 0 c) - G.T.ef (crd G.T 0 (kPt G.S G.n k))‖ ≤ (R : ℝ) * SequenceAverages.a0 G.T := by
    rw [e]; exact hnear
  obtain ⟨e2, hw⟩ := fine_near G.T h1
  have hR' : (R : ℤ) ≤ 12 * ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ) := by exact_mod_cast hR
  refine ⟨⟨e, ?_⟩, _, hw, e2⟩
  rw [e2]
  exact hd _ fun ν => (hw ν).trans hR'

include hkX in
/-- The point of the fine site of the corner is a good cell. -/
lemma zp_good : GoodCell (G := G) (G.T.ef (crd G.T 0 (kPt G.S G.n k))) := by
  refine ⟨by rw [crd_ef0], ?_⟩
  rw [crd_ef0]; exact hkX

include hmM hvd hdN hdN' h10 h10' hab hab' hd hkX in
/-- **A lattice point of the second setting within `Ra₀`, `R ⩽ 12P`, of the image of the corner is the image of a
good lattice point at the same distance from the corner.** -/
lemma lat_pre_k {d : Tor (ellT G.T'.L G.T'.mT)}
    (hd' : d ∈ Lat (ellT G.T'.L G.T'.mT) (piSide (S := G.T') G.S.mM G.n)) {R : ℕ}
    (hR : R ≤ 12 * G.S.L ^ (G.S.mM + G.n))
    (hnear : ‖d - G.cellMap (G.T.ef (crd G.T 0 (kPt G.S G.n k)))‖ ≤ (R : ℝ) * SequenceAverages.a0 G.T) :
    ∃ c ∈ Lat (ellT G.T.L G.T.mT) (piSide (S := G.T) G.S.mM G.n), GoodCell (G := G) c ∧ G.cellMap c = d ∧
      ‖c - G.T.ef (crd G.T 0 (kPt G.S G.n k))‖ ≤ (R : ℝ) * SequenceAverages.a0 G.T := by
  set P : ℕ := G.S.L ^ (G.S.mM + G.n) with hP
  have hkg := zp_good k hkX
  have hzm : G.cellMap (G.T.ef (crd G.T 0 (kPt G.S G.n k))) = G.T'.ef (G.τ.map (crd G.T 0 (kPt G.S G.n k))) := by
    unfold cellMap; rw [crd_ef0]
  have h60 : (60 * (P : ℤ)) < (SequenceAverages.N0 G.T : ℤ) := by exact_mod_cast sixtyP_lt h10
  have h60' : (60 * (P : ℤ)) < (SequenceAverages.N0 G.T' : ℤ) := by exact_mod_cast sixtyP_lt' hmM h10'
  have hP0 : (0 : ℤ) ≤ (P : ℤ) := Int.natCast_nonneg _
  have hR' : (R : ℤ) ≤ 12 * (P : ℤ) := by exact_mod_cast hR
  have h1 : ‖G.T'.ef (crd G.T' 0 d) - G.T'.ef (G.τ.map (crd G.T 0 (kPt G.S G.n k)))‖ ≤
      (R : ℝ) * SequenceAverages.a0 G.T' := by
    rw [latPt_spec G.T' hd', a0_eq_real, ← hzm]; exact hnear
  obtain ⟨e, hw⟩ := fine_near G.T' h1
  have hxw : ofs (crd G.T 0 (kPt G.S G.n k)) ((fun ν => (crd G.T' 0 d ν - G.τ.map (crd G.T 0 (kPt G.S G.n k)) ν).valMinAbs) ∘ G.τ.σ)
      ∈ G.X := hd _ fun ν => (hw (G.τ.σ ν)).trans hR'
  obtain ⟨c, hcL, hcc, hcm⟩ := cellMap_pre (a := G.S.mM) (b := G.n) hab hab' hvd hkX
    (fun i => by have := hw (G.τ.σ i); rw [Function.comp_apply]; linarith only [this, hR', h60, hP0])
    (fun i => by have := hw (G.τ.σ i); rw [Function.comp_apply]; linarith only [this, hR', h60', hP0]) hxw hd'
    (e.trans (by rw [Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id]))
  have hgc : GoodCell (G := G) c := ⟨latPt_spec G.T hcL, by rw [hcc]; exact hxw⟩
  refine ⟨c, hcL, hgc, hcm, ?_⟩
  rw [← norm_cellMap_sub hkg hgc, hcm]
  exact hnear

include hmM hvd hdN hdN' h10 h10' hab hab' hd hkX in
/-- **The centres of the boxes of corresponding unions of cells correspond**: for a union of cells of the side
`a ≤ s` about good points within `5s` of the corner, the centres of the cells of the box `Z^{(n+1)}` of the image
union are the images of those of the box, which are good lattice points of `π_n` within `7s` of the corner
(`cell_near` reduces the conditions to lattice points, `norm_cellMap_sub`, `lat_pre_k`). -/
theorem DZ_map {C : Set (Tor (ellT G.T.L G.T.mT))} (hCg : ∀ c ∈ C, GoodCell (G := G) c)
    (hCn : ∀ c ∈ C, ‖c - G.T.ef (crd G.T 0 (kPt G.S G.n k))‖ ≤ 5 * stepSide G.S G.n) {a : ℝ} (ha : 0 ≤ a)
    (has : a ≤ stepSide G.S G.n) :
    G.cellMap '' DZ G.S (G.n + 1) (⋃ c ∈ C, cell a c) = DZ G.S' (G.n + 1) (⋃ d ∈ G.cellMap '' C, cell a d) ∧
      ∀ c : Tor (ellT G.T.L G.T.mT), c ∈ DZ G.S (G.n + 1) (⋃ c₀ ∈ C, cell a c₀) →
        c ∈ Lat (ellT G.T.L G.T.mT) (piSide (S := G.T) G.S.mM G.n) ∧ GoodCell (G := G) c ∧
          ‖c - G.T.ef (crd G.T 0 (kPt G.S G.n k))‖ ≤ 7 * stepSide G.S G.n := by
  set P : ℕ := G.S.L ^ (G.S.mM + G.n) with hP
  set s := stepSide G.S G.n with hsdef
  set zp : Tor (ellT G.T.L G.T.mT) := G.T.ef (crd G.T 0 (kPt G.S G.n k)) with hzp
  have ha0 := CoreLean.SequenceAverages.a0_pos G.T
  have hs : s = (P : ℝ) * SequenceAverages.a0 G.T := CoreLean.RetainedSmallField.stepSide_eq G.S G.n
  have hs' : stepSide G.S' G.n = s := stepSide_corr hmM G.n
  have hsP : s = piSide (S := G.T) G.S.mM G.n := stepSide_eq_piSideS
  have hsP' : stepSide G.S' G.n = piSide (S := G.T') G.S.mM G.n := stepSide_eq_piSideS' hmM
  have hspos : 0 < s := stepSide_pos G.S G.n
  have hzg : GoodCell (G := G) zp := zp_good k hkX
  have h6 : ((6 * P : ℕ) : ℝ) * SequenceAverages.a0 G.T = 6 * s := by rw [hs]; push_cast; ring
  have h7 : ((7 * P : ℕ) : ℝ) * SequenceAverages.a0 G.T = 7 * s := by rw [hs]; push_cast; ring
  have e1 : G.n + 1 - 1 = G.n := by omega
  -- the characterisation of the centres in both settings
  have hD : ∀ c : Tor (ellT G.T.L G.T.mT), c ∈ DZ G.S (G.n + 1) (⋃ c₀ ∈ C, cell a c₀) ↔
      c ∈ Lat (ellT G.S.L G.S.mT) s ∧
        ∃ c' : Tor (ellT G.T.L G.T.mT), c' ∈ Lat (ellT G.S.L G.S.mT) s ∧ ‖c - c'‖ ≤ s ∧
          ∃ c₀ ∈ C, ‖c₀ - c'‖ < s / 2 + a / 2 := fun c => by
    have := mem_DZ_cells G.S (G.n + 1) ha C c
    rw [e1] at this
    exact this
  have hD' := fun d => mem_DZ_cells G.S' (G.n + 1) ha (G.cellMap '' C) d
  simp only [e1, hs'] at hD'
  have toP : ∀ x : Tor (ellT G.T.L G.T.mT), x ∈ Lat (ellT G.S.L G.S.mT) s →
      x ∈ Lat (ellT G.T.L G.T.mT) (piSide (S := G.T) G.S.mM G.n) := fun x hx => by rw [← hsP]; exact hx
  have toP' : ∀ x : Tor (ellT G.T'.L G.T'.mT), x ∈ Lat (ellT G.S'.L G.S'.mT) s →
      x ∈ Lat (ellT G.T'.L G.T'.mT) (piSide (S := G.T') G.S.mM G.n) := fun x hx => by rw [← hsP', hs']; exact hx
  have ofP' : ∀ x : Tor (ellT G.T'.L G.T'.mT), x ∈ Lat (ellT G.T'.L G.T'.mT) (piSide (S := G.T') G.S.mM G.n) →
      x ∈ Lat (ellT G.S'.L G.S'.mT) s := fun x hx => by rw [← hs', hsP']; exact hx
  have ofP : ∀ x : Tor (ellT G.T.L G.T.mT), x ∈ Lat (ellT G.T.L G.T.mT) (piSide (S := G.T) G.S.mM G.n) →
      x ∈ Lat (ellT G.S.L G.S.mT) s := fun x hx => by rw [hsP]; exact hx
  -- the centres of the box are good lattice points near the corner
  have hgood : ∀ c : Tor (ellT G.T.L G.T.mT), c ∈ DZ G.S (G.n + 1) (⋃ c₀ ∈ C, cell a c₀) →
      c ∈ Lat (ellT G.T.L G.T.mT) (piSide (S := G.T) G.S.mM G.n) ∧ GoodCell (G := G) c ∧ ‖c - zp‖ ≤ 7 * s ∧
        ∃ c' ∈ Lat (ellT G.T.L G.T.mT) (piSide (S := G.T) G.S.mM G.n), GoodCell (G := G) c' ∧ ‖c - c'‖ ≤ s ∧
          ∃ c₀ ∈ C, ‖c₀ - c'‖ < s / 2 + a / 2 := by
    intro c hc
    obtain ⟨hcL0, c', hc'L0, hcc', c₀, hc₀, hc₀c'⟩ := (hD c).1 hc
    have hcL := toP c hcL0
    have hc'L := toP c' hc'L0
    have hn' : ‖c' - zp‖ ≤ 6 * s := by
      have e : c' - zp = -(c₀ - c') + (c₀ - zp) := by abel
      rw [e]
      have t := norm_add_le (-(c₀ - c')) (c₀ - zp)
      rw [norm_neg] at t
      linarith only [t, hc₀c', hCn c₀ hc₀, has]
    have hn : ‖c - zp‖ ≤ 7 * s := by
      have e : c - zp = (c - c') + (c' - zp) := by abel
      rw [e]
      have t := norm_add_le (c - c') (c' - zp)
      linarith only [t, hcc', hn']
    have hg : ∀ (x : Tor (ellT G.T.L G.T.mT)), x ∈ Lat (ellT G.T.L G.T.mT) (piSide (S := G.T) G.S.mM G.n) →
        ‖x - zp‖ ≤ 7 * s → GoodCell (G := G) x := fun x hx hxn =>
      (good_near_k k hd hx (R := 7 * P) (by omega) (by rw [← hzp, h7]; exact hxn)).1
    exact ⟨hcL, hg c hcL hn, hn, c', hc'L, hg c' hc'L (by linarith only [hn', hspos]), hcc', c₀, hc₀, hc₀c'⟩
  refine ⟨?_, fun c hc => ⟨(hgood c hc).1, (hgood c hc).2.1, (hgood c hc).2.2.1⟩⟩
  ext d
  constructor
  · rintro ⟨c, hc, rfl⟩
    obtain ⟨hcL, hcg, -, c', hc'L, hc'g, hcc', c₀, hc₀, hc₀c'⟩ := hgood c hc
    refine (hD' _).2 ⟨ofP' _ (G.cellMap_lat hvd hdN hdN' hcL hcg.2), G.cellMap c',
      ofP' _ (G.cellMap_lat hvd hdN hdN' hc'L hc'g.2), ?_, G.cellMap c₀, ⟨c₀, hc₀, rfl⟩, ?_⟩
    · exact (norm_cellMap_sub hc'g hcg).trans_le hcc'
    · exact (norm_cellMap_sub hc'g (hCg c₀ hc₀)).trans_lt hc₀c'
  · intro hdd
    obtain ⟨hdL0, d', hd'L0, hdd', c₀, hc₀, hc₀d'⟩ : d ∈ Lat (ellT G.S'.L G.S'.mT) s ∧
        ∃ d' : Tor (ellT G.T'.L G.T'.mT), d' ∈ Lat (ellT G.S'.L G.S'.mT) s ∧ ‖d - d'‖ ≤ s ∧
          ∃ c₀ ∈ C, ‖G.cellMap c₀ - d'‖ < s / 2 + a / 2 := by
      obtain ⟨h1, d', h2, h3, _, ⟨c₀, hc₀, rfl⟩, h4⟩ := (hD' d).1 hdd
      exact ⟨h1, d', h2, h3, c₀, hc₀, h4⟩
    have hdL := toP' d hdL0
    have hd'L := toP' d' hd'L0
    have hc₀z : ‖G.cellMap c₀ - G.cellMap zp‖ ≤ 5 * s := by
      rw [norm_cellMap_sub hzg (hCg c₀ hc₀)]; exact hCn c₀ hc₀
    have hn' : ‖d' - G.cellMap zp‖ ≤ ((6 * P : ℕ) : ℝ) * SequenceAverages.a0 G.T := by
      have e : d' - G.cellMap zp = -(G.cellMap c₀ - d') + (G.cellMap c₀ - G.cellMap zp) := by abel
      rw [e, h6]
      have t := norm_add_le (-(G.cellMap c₀ - d')) (G.cellMap c₀ - G.cellMap zp)
      rw [norm_neg] at t
      linarith only [t, hc₀d', hc₀z, has]
    obtain ⟨c', hc'L, hc'g, hc'm, hc'n⟩ := lat_pre_k hmM hvd hdN hdN' h10 h10' hab hab' k hd hkX hd'L
      (by omega) hn'
    have hn : ‖d - G.cellMap zp‖ ≤ ((7 * P : ℕ) : ℝ) * SequenceAverages.a0 G.T := by
      have e : d - G.cellMap zp = (d - d') + (d' - G.cellMap zp) := by abel
      rw [e, h7]
      have t := norm_add_le (d - d') (d' - G.cellMap zp)
      rw [h6] at hn'
      linarith only [t, hdd', hn']
    obtain ⟨c, hcL, hcg, hcm, -⟩ := lat_pre_k hmM hvd hdN hdN' h10 h10' hab hab' k hd hkX hdL (by omega) hn
    refine ⟨c, (hD c).2 ⟨ofP c hcL, c', ofP c' hc'L, ?_, c₀, hc₀, ?_⟩, hcm⟩
    · have h := norm_cellMap_sub hc'g hcg
      rw [hcm, hc'm] at h
      exact h.symm.trans_le hdd'
    · have h := norm_cellMap_sub hc'g (hCg c₀ hc₀)
      rw [hc'm] at h
      exact h.symm.trans_lt hc₀d'

include hmM hvd hdN hdN' h10 h10' hab hab' hd hkX in
/-- **The fine sites of the box `Z^{(n+1)}` of the image union are the images of those of the box**, which lie within
`8P` fine steps of the corner's fine site (`DZ_map`, `fineSet_domMap`). -/
theorem Zl_map {C : Set (Tor (ellT G.T.L G.T.mT))} (hCg : ∀ c ∈ C, GoodCell (G := G) c)
    (hCn : ∀ c ∈ C, ‖c - G.T.ef (crd G.T 0 (kPt G.S G.n k))‖ ≤ 5 * stepSide G.S G.n) {a : ℝ} (ha : 0 ≤ a)
    (has : a ≤ stepSide G.S G.n) :
    G.τ.map '' fineSet G.T (Zl G.S (G.n + 1) (⋃ c ∈ C, cell a c)) =
        fineSet G.T' (Zl G.S' (G.n + 1) (⋃ d ∈ G.cellMap '' C, cell a d)) ∧
      ∀ x ∈ fineSet G.T (Zl G.S (G.n + 1) (⋃ c ∈ C, cell a c)), ∃ u : Fin 4 → ℤ,
        (∀ ν, |u ν| ≤ 8 * ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ)) ∧ x = ofs (crd G.T 0 (kPt G.S G.n k)) u := by
  set P : ℕ := G.S.L ^ (G.S.mM + G.n) with hP
  set s := stepSide G.S G.n with hsdef
  have ha0 := CoreLean.SequenceAverages.a0_pos G.T
  have hs : s = (P : ℝ) * SequenceAverages.a0 G.T := CoreLean.RetainedSmallField.stepSide_eq G.S G.n
  have hs' : stepSide G.S' G.n = s := stepSide_corr hmM G.n
  have hsP : s = piSide (S := G.T) G.S.mM G.n := stepSide_eq_piSideS
  have hsP' : stepSide G.S' G.n = piSide (S := G.T') G.S.mM G.n := stepSide_eq_piSideS' hmM
  have hP0 : (0 : ℤ) ≤ (P : ℤ) := Int.natCast_nonneg _
  have h60 : (60 * (P : ℤ)) < (SequenceAverages.N0 G.T : ℤ) := by exact_mod_cast sixtyP_lt h10
  have h60' : (60 * (P : ℤ)) < (SequenceAverages.N0 G.T' : ℤ) := by exact_mod_cast sixtyP_lt' hmM h10'
  have e1 : G.n + 1 - 1 = G.n := by omega
  obtain ⟨hDm, hDg⟩ := DZ_map hmM hvd hdN hdN' h10 h10' hab hab' k hd hkX hCg hCn ha has
  set D : Set (Tor (ellT G.T.L G.T.mT)) := DZ G.S (G.n + 1) (⋃ c ∈ C, cell a c) with hDdef
  have hDL : D ⊆ Lat (ellT G.T.L G.T.mT) (piSide (S := G.T) G.S.mM G.n) := fun c hc => (hDg c hc).1
  have hZ : Zl G.S (G.n + 1) (⋃ c ∈ C, cell a c) = ⋃ c ∈ D, cell (piSide (S := G.T) G.S.mM G.n) c := by
    rw [Zl_eq_cells, e1, ← hsdef, hsP]
    rfl
  have hZ' : Zl G.S' (G.n + 1) (⋃ d ∈ G.cellMap '' C, cell a d) =
      G.domMap G.n (⋃ c ∈ D, cell (piSide (S := G.T) G.S.mM G.n) c) := by
    refine Eq.trans ?_ (domMap_cubes hab hDL).symm
    refine (Zl_eq_cells _ _ _).trans ?_
    ext x
    constructor
    · intro hx
      obtain ⟨c, hc, hxc⟩ := Set.mem_iUnion₂.1 hx
      refine Set.mem_iUnion₂.2 ⟨c, ?_, ?_⟩
      · rw [hDm]; exact hc
      · rw [e1, hsP'] at hxc; exact hxc
    · intro hx
      obtain ⟨c, hc, hxc⟩ := Set.mem_iUnion₂.1 hx
      refine Set.mem_iUnion₂.2 ⟨c, ?_, ?_⟩
      · rw [hDm] at hc; exact hc
      · rw [e1, hsP']; exact hxc
  -- the centres of the box are within `7P` of the corner
  have hDu : ∀ c ∈ D, ∃ u : Fin 4 → ℤ, (∀ ν, |u ν| ≤ ((7 * P : ℕ) : ℤ)) ∧
      crd G.T 0 c = ofs (crd G.T 0 (kPt G.S G.n k)) u := fun c hc =>
    (good_near_k k hd (hDg c hc).1 (R := 7 * P) (by omega)
      (by rw [show ((7 * P : ℕ) : ℝ) * SequenceAverages.a0 G.T = 7 * s by rw [hs]; push_cast; ring]
          exact (hDg c hc).2.2)).2
  have hdeep : ∀ c ∈ D, ∀ w : Fin 4 → ℤ, (∀ ν, |w ν| ≤ (P : ℤ)) → ofs (crd G.T 0 c) w ∈ G.X := by
    intro c hc w hw
    obtain ⟨u, hu, e⟩ := hDu c hc
    rw [e, ofs_ofs]
    refine hd _ fun ν => ?_
    rw [Pi.add_apply]
    have t := abs_add_le (u ν) (w ν)
    have h7 : ((7 * P : ℕ) : ℤ) = 7 * (P : ℤ) := by push_cast; ring
    linarith only [t, hu ν, hw ν, h7]
  refine ⟨?_, ?_⟩
  · rw [hZ, hZ']
    exact fineSet_domMap hab hDL hdeep (by linarith only [h60, hP0]) (by linarith only [h60', hP0])
  · intro x hx
    have hx' : G.T.ef x ∈ ⋃ c ∈ D, cell (piSide (S := G.T) G.S.mM G.n) c := by rw [← hZ]; exact hx
    obtain ⟨c, hc, hxc⟩ := Set.mem_iUnion₂.1 hx'
    obtain ⟨u, hu, e⟩ := hDu c hc
    have h1 : ‖G.T.ef x - G.T.ef (crd G.T 0 c)‖ ≤ ((P : ℕ) : ℝ) * SequenceAverages.a0 G.T := by
      have hm := mem_cell.1 hxc
      rw [latPt_spec G.T (hDL hc)]
      have hPa : (0 : ℝ) ≤ (P : ℝ) * SequenceAverages.a0 G.T := by positivity
      rw [← hsP, hs] at hm
      linarith only [hm, hPa]
    obtain ⟨e2, hw⟩ := fine_near G.T h1
    refine ⟨u + fun ν => (x ν - crd G.T 0 c ν).valMinAbs, fun ν => ?_, ?_⟩
    · rw [Pi.add_apply]
      have t := abs_add_le (u ν) ((x ν - crd G.T 0 c ν).valMinAbs)
      have h7 : ((7 * P : ℕ) : ℤ) = 7 * (P : ℤ) := by push_cast; ring
      have h8 : ((8 * P : ℕ) : ℤ) = 8 * (P : ℤ) := by push_cast; ring
      linarith only [t, hu ν, hw ν, h7]
    · rw [← ofs_ofs, ← e]; exact e2

end WGrid
end GridMaps
end CoreLean
