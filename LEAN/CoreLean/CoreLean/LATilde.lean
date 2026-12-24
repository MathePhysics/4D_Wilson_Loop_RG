module

public import CoreLean.LAVcons
public import CoreLean.NearCubeGeom
public import CoreLean.WilsonLoop.Core.TorusLatticeVectors
public import CoreLean.LATouch
public import CoreLean.LAStepSigma
public import CoreLean.LAYSites

@[expose] public section

/-! # The enlargement `∼` of a union of cells of the lattice

BALABAN_CORE.tex, `def:localisation`(ii): `X^∼` is `X` with the cubes of the grid which touch a cube of `X`. For a union
`⋃ W` of the cubes of a finite set `W` of points of the lattice of `π_n`, the cubes of the grid in `⋃ W` are those of `W`
(`gridCentres_cubesOf`), so `(⋃ W)^∼ = ⋃ W^∼`, `W^∼` the points of the lattice whose cubes touch one of `W`
(`touchCells`, `tilde_cubesOf`), and `(⋃ W)^{∼2} = ⋃ W^{∼∼}` (`touchFin`, `tilde2_cubesOf`); so `Y₀^{∼2}` as a set of
cells is `Y₀^{∼∼}` (`enl2Cells_eq`). Under a grid map, the enlargement of a set of good cells whose touching cells are
good is the image of the enlargement (`touchFin_image`: a touching cell differs by `s t`, `|t| ≤ 1`, `lat_touch`, and the
cell at the same lattice vector in the first setting is carried onto it, `ef_add_latVec`). The cells within two touching
steps of `Y` are good (`touch2_good`), so `Y₀ ↦ cellMap '' Y₀` is a bijection of the sets of cells with the enlargement
`Y` onto those with the enlargement `cellMap '' Y` (`enl2_image`, `sub_of_enl2`, `enlEquiv`).
* `gridCentres_cubesOf`, `touchCells`, `subset_touchCells`, `tilde_cubesOf`, `touchFin`, `coe_touchFin`, `touchFin_lat`,
  `tilde2_cubesOf`, `enl2Cells_eq`, `ef_add_latVec`, `touchFin_image`, `touchFin_mono`, `subset_touchFin`, `touch2_good`,
  `enl2_image`, `sub_of_enl2`, `enlEquiv`, `enlEquiv_val`. -/

open Set
open scoped Classical

noncomputable section

namespace CoreLean
namespace GridMaps

open Lattices WalkFamilies SequenceAverages RetainedSmallField SequenceIndex LatticePaths StepCubes RetainedUnit

variable {S : SeqDom} {m n : ℕ}

/-- **The cubes of the grid in a union of cubes of the grid are its cubes.** -/
lemma gridCentres_cubesOf (hmn : m + n ≤ S.mT + S.k) {W : Finset (Tor (ellT S.L S.mT))}
    (hW : ∀ c ∈ W, c ∈ Lat (ellT S.L S.mT) (piSide (S := S) m n)) :
    gridCentres S (piSide (S := S) m n) (cubesOf S (piSide (S := S) m n) (W : Set (Tor (ellT S.L S.mT)))) = W := by
  ext c
  constructor
  · rintro ⟨hc, hsub⟩
    have : cell (piSide (S := S) m n) c ⊆ ⋃ c' ∈ W, cell (piSide (S := S) m n) c' := by
      intro x hx
      obtain ⟨c', hc'⟩ := Set.mem_iUnion.1 (hsub hx)
      obtain ⟨hc'W, hxc'⟩ := Set.mem_iUnion.1 hc'
      exact Set.mem_biUnion (Finset.mem_coe.1 hc'W) hxc'
    exact (cell_sub_union_iff hmn hc hW).1 this
  · intro hc
    refine ⟨hW c hc, fun x hx => ?_⟩
    exact Set.mem_biUnion hc hx

/-- **`W^∼`**: the points of the lattice whose cubes touch a cube of `W`. -/
def touchCells (S : SeqDom) (s : ℝ) (W : Set (Tor (ellT S.L S.mT))) : Set (Tor (ellT S.L S.mT)) :=
  {c' | c' ∈ Lat (ellT S.L S.mT) s ∧ ∃ c ∈ W, Touch S s c c'}

lemma subset_touchCells {s : ℝ} (hs : 0 ≤ s) {W : Set (Tor (ellT S.L S.mT))} (hW : W ⊆ Lat (ellT S.L S.mT) s) :
    W ⊆ touchCells S s W := fun c hc =>
  ⟨hW hc, c, hc, ⟨c, Metric.mem_closedBall_self (by linarith), Metric.mem_closedBall_self (by linarith)⟩⟩

/-- **`(⋃ W)^∼ = ⋃ W^∼`.** -/
lemma tilde_cubesOf (hmn : m + n ≤ S.mT + S.k) {W : Finset (Tor (ellT S.L S.mT))}
    (hW : ∀ c ∈ W, c ∈ Lat (ellT S.L S.mT) (piSide (S := S) m n)) :
    tilde S (piSide (S := S) m n) (cubesOf S (piSide (S := S) m n) (W : Set (Tor (ellT S.L S.mT)))) =
      cubesOf S (piSide (S := S) m n) (touchCells S (piSide (S := S) m n) (W : Set (Tor (ellT S.L S.mT)))) := by
  unfold tilde
  rw [gridCentres_cubesOf hmn hW]
  have hsub := subset_touchCells (S := S) (piSide_pos m n).le (W := (W : Set _)) fun c hc => hW c hc
  refine Set.union_eq_right.2 fun x hx => ?_
  obtain ⟨c, hc⟩ := Set.mem_iUnion.1 hx
  obtain ⟨hcW, hxc⟩ := Set.mem_iUnion.1 hc
  exact Set.mem_biUnion (hsub hcW) hxc

/-- **`W^∼` as a finite set.** -/
def touchFin (hmn : m + n ≤ S.mT + S.k) (W : Finset (Tor (ellT S.L S.mT))) : Finset (Tor (ellT S.L S.mT)) :=
  (lat_piSide_finite (S := S) hmn).toFinset.filter fun c' => ∃ c ∈ W, Touch S (piSide (S := S) m n) c c'

lemma coe_touchFin (hmn : m + n ≤ S.mT + S.k) (W : Finset (Tor (ellT S.L S.mT))) :
    ((touchFin hmn W : Finset _) : Set (Tor (ellT S.L S.mT))) = touchCells S (piSide (S := S) m n) (W : Set _) := by
  ext c
  simp only [touchFin, Finset.coe_filter, Set.Finite.mem_toFinset, touchCells, Set.mem_setOf_eq, Finset.mem_coe]

lemma touchFin_lat (hmn : m + n ≤ S.mT + S.k) (W : Finset (Tor (ellT S.L S.mT))) :
    ∀ c ∈ touchFin hmn W, c ∈ Lat (ellT S.L S.mT) (piSide (S := S) m n) := fun c hc =>
  (lat_piSide_finite (S := S) hmn).mem_toFinset.1 (Finset.mem_filter.1 hc).1

/-- **`(⋃ W)^{∼2} = ⋃ W^{∼∼}`.** -/
lemma tilde2_cubesOf (hmn : m + n ≤ S.mT + S.k) {W : Finset (Tor (ellT S.L S.mT))}
    (hW : ∀ c ∈ W, c ∈ Lat (ellT S.L S.mT) (piSide (S := S) m n)) :
    tildeIter S (piSide (S := S) m n) 2 (cubesOf S (piSide (S := S) m n) (W : Set (Tor (ellT S.L S.mT)))) =
      cubesOf S (piSide (S := S) m n) ((touchFin hmn (touchFin hmn W) : Finset _) : Set (Tor (ellT S.L S.mT))) := by
  show tilde S _ (tilde S _ _) = _
  rw [tilde_cubesOf hmn hW, ← coe_touchFin hmn W, tilde_cubesOf hmn (touchFin_lat hmn W), ← coe_touchFin]

/-- **`Y₀^{∼2}` as a set of cells is `Y₀^{∼∼}`.** -/
lemma enl2Cells_eq (S : SeqDom) (n mw : ℕ) (hmw' : mw ≤ (oldSeq S n).mM) (hC : WalkLocal.RetainedBaseCells (oldSeq S n) mw)
    (hmn : S.mM + n ≤ (walkSeq S n mw hmw' hC).mT + (walkSeq S n mw hmw' hC).k)
    {Y₀ : Finset (Tor (ellT (walkSeq S n mw hmw' hC).L (walkSeq S n mw hmw' hC).mT))}
    (hY₀ : ∀ c ∈ Y₀, c ∈ Lat (ellT (walkSeq S n mw hmw' hC).L (walkSeq S n mw hmw' hC).mT)
      (piSide (S := walkSeq S n mw hmw' hC) S.mM n)) :
    enl2Cells S n mw hmw' hC hmn Y₀ = touchFin hmn (touchFin hmn Y₀) := by
  ext c
  unfold enl2Cells
  rw [Finset.mem_filter]
  have e : centreYc S n mw hmw' hC Y₀ = cubesOf (walkSeq S n mw hmw' hC) (piSide (S := walkSeq S n mw hmw' hC) S.mM n)
      (Y₀ : Set _) := rfl
  rw [e, tilde2_cubesOf hmn hY₀]
  constructor
  · rintro ⟨hc, hsub⟩
    have hcL := (lat_piSide_finite hmn).mem_toFinset.1 hc
    exact (cell_sub_union_iff hmn hcL (touchFin_lat hmn _)).1 hsub
  · intro hc
    refine ⟨(lat_piSide_finite hmn).mem_toFinset.2 (touchFin_lat hmn _ c hc), ?_⟩
    exact Set.subset_biUnion_of_mem (u := fun c' => cell (piSide (S := walkSeq S n mw hmw' hC) S.mM n) c') hc

/-- The point of a fine site shifted by `P t` is the point shifted by the lattice vector `(Pa₀) t`. -/
lemma ef_add_latVec (T : SeqDom) (y : Site (SequenceAverages.N0 T)) (P : ℕ) (t : Fin 4 → ℤ)
    (hw : ∀ i, 2 * |(P : ℤ) * t i| < (SequenceAverages.N0 T : ℤ)) :
    T.ef (ofs y (fun ν => (P : ℤ) * t ν)) =
      T.ef y + (latVec ((P : ℝ) * SequenceAverages.a0 T) t : Tor (ellT T.L T.mT)) := by
  funext ν
  rw [ef_ofs T y _ hw ν, Pi.add_apply, latVec_apply]
  congr 1
  push_cast
  ring_nf

namespace WGrid

variable {G : WGrid}

/-- **The enlargement `∼` of a set of good cells is carried**, when the cells touching its cells are good. -/
theorem touchFin_image (hmM : G.S'.mM = G.S.mM) {j : ℕ}
    (hmn : G.S.mM + j ≤ G.T.mT + G.T.k) (hmn' : G.S'.mM + j ≤ G.T'.mT + G.T'.k)
    (hvd : G.τ.isId = false → ∀ μ, ((G.S.L ^ (G.S.mM + j) : ℕ) : ℤ) ∣ G.τ.v μ)
    (hdN : G.S.L ^ (G.S.mM + j) ∣ SequenceAverages.N0 G.T) (hdN' : G.S.L ^ (G.S.mM + j) ∣ SequenceAverages.N0 G.T')
    (hP : 2 * ((G.S.L ^ (G.S.mM + j) : ℕ) : ℤ) < (SequenceAverages.N0 G.T : ℤ))
    (hP' : 2 * ((G.S.L ^ (G.S.mM + j) : ℕ) : ℤ) < (SequenceAverages.N0 G.T' : ℤ))
    {W : Finset (Tor (ellT G.T.L G.T.mT))}
    (hW : ∀ c ∈ W, c ∈ Lat (ellT G.T.L G.T.mT) (piSide (S := G.T) G.S.mM j))
    (hgood : ∀ c ∈ touchFin hmn W, GoodCell c) :
    touchFin hmn' (W.image G.cellMap) = (touchFin hmn W).image G.cellMap := by
  set P : ℕ := G.S.L ^ (G.S.mM + j) with hPdef
  have hP0 : 0 < P := pow_pos G.S.Lpos _
  have hsub : W ⊆ touchFin hmn W := fun c hc =>
    Finset.mem_filter.2 ⟨(lat_piSide_finite hmn).mem_toFinset.2 (hW c hc),
      c, hc, ⟨c, Metric.mem_closedBall_self (by linarith [piSide_pos (S := G.T) G.S.mM j]),
        Metric.mem_closedBall_self (by linarith [piSide_pos (S := G.T) G.S.mM j])⟩⟩
  have hs : piSide (S := G.T) G.S.mM j = (P : ℝ) * SequenceAverages.a0 G.T := piSide_eq_a0 G.T _ _
  have hs' : piSide (S := G.T') G.S'.mM j = (P : ℝ) * SequenceAverages.a0 G.T' := by
    rw [piSide_eq_a0 G.T' _ _, hmM, show G.T'.L = G.S.L from G.hL]
  have hlat' : ∀ c ∈ W, G.cellMap c ∈ Lat (ellT G.T'.L G.T'.mT) (piSide (S := G.T') G.S'.mM j) := fun c hc => by
    rw [hmM]; exact G.cellMap_lat hvd hdN hdN' (hW c hc) (hgood c (hsub hc)).2
  ext c'
  constructor
  · intro hc'
    obtain ⟨hc'L, e, he, hT'⟩ := Finset.mem_filter.1 hc'
    have hc'L' := (lat_piSide_finite hmn').mem_toFinset.1 hc'L
    obtain ⟨c, hcW, rfl⟩ := Finset.mem_image.1 he
    -- the lattice vector from `cellMap c` to `c'`
    obtain ⟨q, hq⟩ := hdN'
    have hp' : ellT G.T'.L G.T'.mT = (q : ℕ) * piSide (S := G.T') G.S'.mM j := by
      rw [hs', ellT_eq_N G.T'.Lpos (SequenceAverages.N0_eq G.T'), hq]; push_cast; ring
    have hq0 : 0 < q := by
      rcases Nat.eq_zero_or_pos q with h | h
      · rw [h, mul_zero] at hq; exact absurd hq (NeZero.ne _)
      · exact h
    obtain ⟨t', ht', rfl⟩ := RetainedSmallField.lat_touch G.T' (piSide_pos (S := G.T') G.S'.mM j) hq0 hp'
      (hlat' c hcW) hc'L' hT'
    obtain ⟨t, rfl⟩ : ∃ t : Fin 4 → ℤ, t' = t ∘ G.τ.σ.symm :=
      ⟨t' ∘ G.τ.σ, by rw [Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id]⟩
    have ht := fun ν => ht' (G.τ.σ ν)
    simp only [Function.comp_apply, Equiv.symm_apply_apply] at ht
    -- the cell of the first setting at the same lattice vector
    set d := c + (latVec (piSide (S := G.T) G.S.mM j) t : Tor (ellT G.T.L G.T.mT)) with hd
    have hdL : d ∈ Lat (ellT G.T.L G.T.mT) (piSide (S := G.T) G.S.mM j) := add_latVec_mem_lat (hW c hcW) t
    have hdT : RetainedSmallField.Touch G.T (piSide (S := G.T) G.S.mM j) c d := by
      unfold RetainedSmallField.Touch
      rw [CubeGeometry.cells_touch_iff, hd, add_sub_cancel_left]
      have := norm_latVec_le (p := ellT G.T.L G.T.mT) (piSide_pos (S := G.T) G.S.mM j).le (r := t) (k := 1)
        (fun ν => by exact_mod_cast ht ν)
      linarith only [this]
    have hdF : d ∈ touchFin hmn W := Finset.mem_filter.2 ⟨(lat_piSide_finite hmn).mem_toFinset.2 hdL, c, hcW, hdT⟩
    refine Finset.mem_image.2 ⟨d, hdF, ?_⟩
    -- `cellMap d = cellMap c + s' t`
    have hgc := hgood c (hsub hcW)
    have hgd := hgood d hdF
    have hw : ∀ i, 2 * |(P : ℤ) * t i| < (SequenceAverages.N0 G.T : ℤ) := fun i => by
      rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg _)]
      have := mul_le_mul_of_nonneg_left (ht i) (Int.natCast_nonneg P)
      linarith only [this, hP]
    have hw' : ∀ i, 2 * |(P : ℤ) * t i| < (SequenceAverages.N0 G.T' : ℤ) := fun i => by
      rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg _)]
      have := mul_le_mul_of_nonneg_left (ht i) (Int.natCast_nonneg P)
      linarith only [this, hP']
    have hdef : d = G.T.ef (ofs (crd G.T 0 c) (fun ν => (P : ℤ) * t ν)) := by
      rw [ef_add_latVec G.T _ P t hw, hgc.1, hd, hs]
    have hcrd : crd G.T 0 d = ofs (crd G.T 0 c) (fun ν => (P : ℤ) * t ν) := by rw [hdef, crd_ef0]
    have hdX : ofs (crd G.T 0 c) (fun ν => (P : ℤ) * t ν) ∈ G.X := hcrd ▸ hgd.2
    show G.T'.ef (G.τ.map (crd G.T 0 d)) = _
    rw [hcrd, G.τ.map_ofs hgc.2 hdX (fun i => hw i) (fun i => hw' i)]
    refine (ef_add_latVec G.T' _ P (t ∘ G.τ.σ.symm) fun i => hw' _).trans ?_
    rw [hs', a0_eq_real]
    rfl
  · intro hc'
    obtain ⟨d, hdF, rfl⟩ := Finset.mem_image.1 hc'
    obtain ⟨hdL, c, hcW, hT⟩ := Finset.mem_filter.1 hdF
    refine Finset.mem_filter.2 ⟨(lat_piSide_finite hmn').mem_toFinset.2 ?_, G.cellMap c,
      Finset.mem_image_of_mem _ hcW, ?_⟩
    · rw [hmM]; exact G.cellMap_lat hvd hdN hdN' ((lat_piSide_finite hmn).mem_toFinset.1 hdL) (hgood d hdF).2
    · rw [hs', a0_eq_real, ← hs]
      show RetainedSmallField.Touch G.T' (piSide (S := G.T) G.S.mM j) (G.cellMap c) (G.cellMap d)
      exact (touch_map_iff (hgood c (hsub hcW)) (hgood d hdF) _).2 hT

end WGrid

lemma touchFin_mono (hmn : m + n ≤ S.mT + S.k) {W W' : Finset (Tor (ellT S.L S.mT))} (h : W ⊆ W') :
    touchFin hmn W ⊆ touchFin hmn W' := fun c hc => by
  obtain ⟨h1, c₀, hc₀, hT⟩ := Finset.mem_filter.1 hc
  exact Finset.mem_filter.2 ⟨h1, c₀, h hc₀, hT⟩

lemma subset_touchFin (hmn : m + n ≤ S.mT + S.k) {W : Finset (Tor (ellT S.L S.mT))}
    (hW : ∀ c ∈ W, c ∈ Lat (ellT S.L S.mT) (piSide (S := S) m n)) : W ⊆ touchFin hmn W := fun c hc =>
  Finset.mem_filter.2 ⟨(lat_piSide_finite hmn).mem_toFinset.2 (hW c hc), c, hc,
    ⟨c, Metric.mem_closedBall_self (by linarith [piSide_pos (S := S) m n]),
      Metric.mem_closedBall_self (by linarith [piSide_pos (S := S) m n])⟩⟩

namespace WGrid

variable {G : WGrid}

/-- **The cells within two touching steps of `Y` are good**, when the fine sites within `3L^{m_M+n}` of the cells of `Y`
lie in `X̂`. -/
lemma touch2_good (hmn : G.S.mM + G.n ≤ G.T.mT + G.T.k)
    (hdN : G.S.L ^ (G.S.mM + G.n) ∣ SequenceAverages.N0 G.T)
    (hsm : 2 * (3 * G.S.L ^ (G.S.mM + G.n)) < SequenceAverages.N0 G.T)
    {Y : Finset (Tor (ellT G.T.L G.T.mT))}
    (hYL : ∀ c ∈ Y, c ∈ Lat (ellT G.T.L G.T.mT) (piSide (S := G.T) G.S.mM G.n))
    (hreg : ∀ c ∈ Y, ∀ w : Fin 4 → ℤ, (∀ i, |w i| ≤ 3 * ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ)) →
      ofs (crd G.T 0 c) w ∈ G.X) :
    ∀ c ∈ touchFin hmn (touchFin hmn Y), GoodCell c := by
  set P : ℕ := G.S.L ^ (G.S.mM + G.n) with hPdef
  have hs : piSide (S := G.T) G.S.mM G.n = (P : ℝ) * SequenceAverages.a0 G.T := piSide_eq_a0 G.T _ _
  obtain ⟨q, hq⟩ := hdN
  have hp : ellT G.T.L G.T.mT = (q : ℕ) * piSide (S := G.T) G.S.mM G.n := by
    rw [hs, ellT_eq_N G.T.Lpos (SequenceAverages.N0_eq G.T), hq]; push_cast; ring
  have hq0 : 0 < q := by
    rcases Nat.eq_zero_or_pos q with h | h
    · rw [h, mul_zero] at hq; exact absurd hq (NeZero.ne _)
    · exact h
  intro c hc
  have hcL := touchFin_lat hmn _ c hc
  obtain ⟨-, c₁, hc₁, hT₁⟩ := Finset.mem_filter.1 hc
  obtain ⟨-, c₀, hc₀, hT₀⟩ := Finset.mem_filter.1 hc₁
  have hc₁L := touchFin_lat hmn _ c₁ hc₁
  obtain ⟨t₀, ht₀, rfl⟩ := RetainedSmallField.lat_touch G.T (piSide_pos (S := G.T) G.S.mM G.n) hq0 hp
    (hYL c₀ hc₀) hc₁L hT₀
  obtain ⟨t₁, ht₁, rfl⟩ := RetainedSmallField.lat_touch G.T (piSide_pos (S := G.T) G.S.mM G.n) hq0 hp
    hc₁L hcL hT₁
  refine ⟨latPt_spec G.T hcL, ?_⟩
  have hw : ∀ i, 2 * |(P : ℤ) * (t₀ + t₁) i| < (SequenceAverages.N0 G.T : ℤ) := fun i => by
    have h3 : 2 * (3 * (P : ℤ)) < (SequenceAverages.N0 G.T : ℤ) := by exact_mod_cast hsm
    rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg _), Pi.add_apply]
    have hti : |t₀ i + t₁ i| ≤ 2 := (abs_add_le _ _).trans (by linarith only [ht₀ i, ht₁ i])
    have := mul_le_mul_of_nonneg_left hti (Int.natCast_nonneg P)
    linarith only [this, h3, Int.natCast_nonneg P]
  have hgc₀ : G.T.ef (crd G.T 0 c₀) = c₀ := latPt_spec G.T (hYL c₀ hc₀)
  have e : c₀ + latVec (piSide (S := G.T) G.S.mM G.n) t₀ + latVec (piSide (S := G.T) G.S.mM G.n) t₁ =
      G.T.ef (ofs (crd G.T 0 c₀) (fun ν => (P : ℤ) * (t₀ + t₁) ν)) := by
    rw [ef_add_latVec G.T _ P _ hw, hgc₀, map_add, hs, add_assoc]
  rw [e, crd_ef0]
  refine hreg c₀ hc₀ _ fun i => ?_
  rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg _), Pi.add_apply]
  have hti : |t₀ i + t₁ i| ≤ 2 := (abs_add_le _ _).trans (by linarith only [ht₀ i, ht₁ i])
  have := mul_le_mul_of_nonneg_left hti (Int.natCast_nonneg P)
  linarith only [this, Int.natCast_nonneg P]

end WGrid

namespace WGrid

variable {G : WGrid}

variable (hmM : G.S'.mM = G.S.mM)
  (hmn : G.S.mM + G.n ≤ G.T.mT + G.T.k) (hmn' : G.S'.mM + G.n ≤ G.T'.mT + G.T'.k)
  (hvd : G.τ.isId = false → ∀ μ, ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ) ∣ G.τ.v μ)
  (hdN : G.S.L ^ (G.S.mM + G.n) ∣ SequenceAverages.N0 G.T) (hdN' : G.S.L ^ (G.S.mM + G.n) ∣ SequenceAverages.N0 G.T')
  (hsm : 2 * (3 * G.S.L ^ (G.S.mM + G.n)) < SequenceAverages.N0 G.T)
  (hsm' : 2 * (3 * G.S.L ^ (G.S.mM + G.n)) < SequenceAverages.N0 G.T')
  (Y : Finset (Tor (ellT G.T.L G.T.mT)))
  (hYL : ∀ c ∈ Y, c ∈ Lat (ellT G.T.L G.T.mT) (piSide (S := G.T) G.S.mM G.n))
  (hreg : ∀ c ∈ Y, ∀ w : Fin 4 → ℤ, (∀ i, |w i| ≤ 3 * ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ)) →
    ofs (crd G.T 0 c) w ∈ G.X)

include hmM hvd hdN hdN' hsm hsm' hYL hreg in
/-- **The image of a set of cells with the enlargement `Y` has the enlargement `cellMap '' Y`.** -/
lemma enl2_image {Y₀ : Finset (Tor (ellT G.T.L G.T.mT))} (hY₀ : Y₀ ⊆ Y)
    (hW : ∀ c ∈ Y₀, c ∈ Lat (ellT G.T.L G.T.mT) (piSide (S := G.T) G.S.mM G.n)) :
    enl2Cells G.S' G.n G.mw G.hmw' G.hC' hmn' (Y₀.image G.cellMap) =
      (enl2Cells G.S G.n G.mw G.hmw G.hC hmn Y₀).image G.cellMap := by
  have hP : 2 * ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ) < (SequenceAverages.N0 G.T : ℤ) := by exact_mod_cast (by omega)
  have hP' : 2 * ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ) < (SequenceAverages.N0 G.T' : ℤ) := by exact_mod_cast (by omega)
  have hgood := touch2_good hmn hdN hsm hYL hreg
  have hYsub : Y ⊆ touchFin hmn (touchFin hmn Y) :=
    (subset_touchFin hmn hYL).trans (touchFin_mono hmn (subset_touchFin hmn hYL))
  have hg1 : ∀ c ∈ touchFin hmn Y₀, GoodCell c := fun c hc =>
    hgood c (touchFin_mono hmn (subset_touchFin hmn hYL) (touchFin_mono hmn hY₀ hc))
  have hg2 : ∀ c ∈ touchFin hmn (touchFin hmn Y₀), GoodCell c := fun c hc =>
    hgood c (touchFin_mono hmn (touchFin_mono hmn hY₀) hc)
  have hW' : ∀ c ∈ Y₀.image G.cellMap, c ∈ Lat (ellT G.T'.L G.T'.mT) (piSide (S := G.T') G.S'.mM G.n) := by
    intro c hc
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.1 hc
    rw [hmM]
    exact G.cellMap_lat hvd hdN hdN' (hW d hd) (hg1 d (subset_touchFin hmn hW hd)).2
  rw [enl2Cells_eq G.S' G.n G.mw G.hmw' G.hC' hmn' hW', enl2Cells_eq G.S G.n G.mw G.hmw G.hC hmn hW,
    touchFin_image hmM hmn hmn' hvd hdN hdN' hP hP' hW hg1,
    touchFin_image hmM hmn hmn' hvd hdN hdN' hP hP' (touchFin_lat hmn Y₀) hg2]

end WGrid

namespace WGrid

variable {G : WGrid}

variable (hmM : G.S'.mM = G.S.mM)
  (hmn : G.S.mM + G.n ≤ G.T.mT + G.T.k) (hmn' : G.S'.mM + G.n ≤ G.T'.mT + G.T'.k)
  (hvd : G.τ.isId = false → ∀ μ, ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ) ∣ G.τ.v μ)
  (hdN : G.S.L ^ (G.S.mM + G.n) ∣ SequenceAverages.N0 G.T) (hdN' : G.S.L ^ (G.S.mM + G.n) ∣ SequenceAverages.N0 G.T')
  (hsm : 2 * (3 * G.S.L ^ (G.S.mM + G.n)) < SequenceAverages.N0 G.T)
  (hsm' : 2 * (3 * G.S.L ^ (G.S.mM + G.n)) < SequenceAverages.N0 G.T')
  (Y : Finset (Tor (ellT G.T.L G.T.mT)))
  (hYL : ∀ c ∈ Y, c ∈ Lat (ellT G.T.L G.T.mT) (piSide (S := G.T) G.S.mM G.n))
  (hreg : ∀ c ∈ Y, ∀ w : Fin 4 → ℤ, (∀ i, |w i| ≤ 3 * ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ)) →
    ofs (crd G.T 0 c) w ∈ G.X)

include hmn in
/-- A set of cells with the enlargement `Y` lies in `Y`. -/
lemma sub_of_enl2 {Y₀ : Finset (Tor (ellT G.T.L G.T.mT))}
    (hW : ∀ c ∈ Y₀, c ∈ Lat (ellT G.T.L G.T.mT) (piSide (S := G.T) G.S.mM G.n))
    (hY : enl2Cells G.S G.n G.mw G.hmw G.hC hmn Y₀ = Y) : Y₀ ⊆ Y := by
  rw [← hY, enl2Cells_eq G.S G.n G.mw G.hmw G.hC hmn hW]
  exact (subset_touchFin hmn hW).trans (touchFin_mono hmn (subset_touchFin hmn hW))

include hmM hvd hdN hdN' hsm hsm' hYL hreg in
/-- **The sets of cells with the enlargement `Y` and those with the enlargement `cellMap '' Y`.** -/
def enlEquiv :
    {Y₀ // Y₀ ∈ (lat_piSide_finite (S := G.T) hmn).toFinset.powerset.filter
      (fun Y₀ => enl2Cells G.S G.n G.mw G.hmw G.hC hmn Y₀ = Y)} ≃
    {Y₀' // Y₀' ∈ (lat_piSide_finite (S := G.T') hmn').toFinset.powerset.filter
      (fun Y₀' => enl2Cells G.S' G.n G.mw G.hmw' G.hC' hmn' Y₀' = Y.image G.cellMap)} := by
  have hgood := touch2_good hmn hdN hsm hYL hreg
  have hYg : ∀ c ∈ Y, GoodCell c := fun c hc =>
    hgood c ((subset_touchFin hmn hYL).trans (touchFin_mono hmn (subset_touchFin hmn hYL)) hc)
  have hlatW : ∀ {Y₀}, Y₀ ∈ (lat_piSide_finite (S := G.T) hmn).toFinset.powerset.filter
      (fun Y₀ => enl2Cells G.S G.n G.mw G.hmw G.hC hmn Y₀ = Y) →
      ∀ c ∈ Y₀, c ∈ Lat (ellT G.T.L G.T.mT) (piSide (S := G.T) G.S.mM G.n) := fun {Y₀} h c hc =>
    (lat_piSide_finite hmn).mem_toFinset.1 (Finset.mem_powerset.1 (Finset.mem_filter.1 h).1 hc)
  refine Equiv.ofBijective (fun Y₀ => ⟨Y₀.1.image G.cellMap, ?_⟩) ⟨fun Y₁ Y₂ e => ?_, fun Y₀' => ?_⟩
  · have hW := hlatW Y₀.2
    have hsub := sub_of_enl2 hmn Y hW (Finset.mem_filter.1 Y₀.2).2
    refine Finset.mem_filter.2 ⟨Finset.mem_powerset.2 fun c' hc' => ?_, ?_⟩
    · obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hc'
      refine (lat_piSide_finite hmn').mem_toFinset.2 ?_
      rw [hmM]
      exact G.cellMap_lat hvd hdN hdN' (hW c hc) (hYg c (hsub hc)).2
    · rw [enl2_image hmM hmn hmn' hvd hdN hdN' hsm hsm' Y hYL hreg hsub hW, (Finset.mem_filter.1 Y₀.2).2]
  · have h1 := sub_of_enl2 hmn Y (hlatW Y₁.2) (Finset.mem_filter.1 Y₁.2).2
    have h2 := sub_of_enl2 hmn Y (hlatW Y₂.2) (Finset.mem_filter.1 Y₂.2).2
    exact Subtype.ext (cells_eq_of_image_eq (fun c hc => ⟨hlatW Y₁.2 c hc, (hYg c (h1 hc)).2⟩)
      (fun c hc => ⟨hlatW Y₂.2 c hc, (hYg c (h2 hc)).2⟩) (congrArg Subtype.val e))
  · obtain ⟨Y₀v, hY₀v⟩ := Y₀'
    obtain ⟨hY₀'U, hY₀'e⟩ := Finset.mem_filter.1 hY₀v
    have hW' : ∀ c ∈ Y₀v, c ∈ Lat (ellT G.T'.L G.T'.mT) (piSide (S := G.T') G.S'.mM G.n) := fun c hc =>
      (lat_piSide_finite hmn').mem_toFinset.1 (Finset.mem_powerset.1 hY₀'U hc)
    have hsub' : Y₀v ⊆ Y.image G.cellMap := by
      rw [← hY₀'e, enl2Cells_eq G.S' G.n G.mw G.hmw' G.hC' hmn' hW']
      exact (subset_touchFin hmn' hW').trans (touchFin_mono hmn' (subset_touchFin hmn' hW'))
    set Y₀ := Y.filter (fun c => G.cellMap c ∈ Y₀v) with hY₀
    have hY₀Y : Y₀ ⊆ Y := Finset.filter_subset _ _
    have hY₀L : ∀ c ∈ Y₀, c ∈ Lat (ellT G.T.L G.T.mT) (piSide (S := G.T) G.S.mM G.n) := fun c hc => hYL c (hY₀Y hc)
    have himg : Y₀.image G.cellMap = Y₀v := by
      ext c'
      constructor
      · intro hc'
        obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hc'
        exact (Finset.mem_filter.1 hc).2
      · intro hc'
        obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 (hsub' hc')
        exact Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨hc, hc'⟩)
    have he := enl2_image hmM hmn hmn' hvd hdN hdN' hsm hsm' Y hYL hreg hY₀Y hY₀L
    rw [himg, hY₀'e] at he
    have henl : enl2Cells G.S G.n G.mw G.hmw G.hC hmn Y₀ = Y := by
      refine (cells_eq_of_image_eq (fun c hc => ?_) (fun c hc => ⟨hYL c hc, (hYg c hc).2⟩) he.symm)
      rw [enl2Cells_eq G.S G.n G.mw G.hmw G.hC hmn hY₀L] at hc
      exact ⟨touchFin_lat hmn _ c hc, (hgood c (touchFin_mono hmn (touchFin_mono hmn hY₀Y) hc)).2⟩
    refine ⟨⟨Y₀, Finset.mem_filter.2 ⟨Finset.mem_powerset.2 fun c hc =>
      (lat_piSide_finite hmn).mem_toFinset.2 (hY₀L c hc), henl⟩⟩, Subtype.ext ?_⟩
    exact himg

lemma enlEquiv_val (Y₀) :
    (enlEquiv hmM hmn hmn' hvd hdN hdN' hsm hsm' Y hYL hreg Y₀).1 = Y₀.1.image G.cellMap := rfl

end WGrid

end GridMaps
end CoreLean
