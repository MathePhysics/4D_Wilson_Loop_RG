module

public import CoreLean.LAOldConstituents
public import CoreLean.LATermCorr
public import CoreLean.LAGIdxMap
public import CoreLean.LAActionMap

@[expose] public section

/-! # The old terms in a domain `Y` under a grid map

BALABAN_CORE.tex, proof of `prop:localised-action`(ii): "in both settings the constituents with centres in `Y` are
indexed by the terms with `X_τ ⊂ Y` … So the constituents of the first two kinds and their functions correspond." The
image of a term is `termMap`: `(j, X, z) ↦ (j, τ(X), τ(z))` with `τ(X) = domMap j X`, `τ(z) = cellMap z`, and
`(j, z) ↦ (j, τ(z))`; the image of a constituent `(τ, □)` of the first two kinds is `(termMap τ, gidxMap □)`
(`consMap`).

The domain `Y` is a set of centres of cubes of `π_n` whose fine sites within `13L^{m_M+n}` lie in `X̂`. The facts about
the region used below:
* a fine site within `Ma_n/2 = L^{m_M+n}a₀/2` of a centre of `Y` has its fine sites within `12L^{m_M+n}` in `X̂`
  (`near_deep`: it is the centre's fine site offset by at most `L^{m_M+n}`, `fine_near`);
* a fine site of a set `Xs` whose centre `Ŝ` lies in `Y` lies in a cube of `Y` (`site_cell_of_hat`);
* the distance of the image of a fine site of `X̂` to the image of a centre is the distance of the site to the centre
  (`norm_map_sub`, `GridMap.dinf_map`).
For a union `X` of cubes of `π_j` whose centres, and a base point, lie within `Ma_n/2` of centres of `Y`, the points of
`X` lie within `Ma_n` of `Y`, so that the margins of the domain give the level `n + 1` and `X ⊂ Ω_{j+1}` in both
settings; then the term lies in `𝒯` iff its image lies in `𝒯'`, it is treated by its box iff its image is, the fine
sites of `X` and `τ(X)` correspond, and those of `X` are deep (`triple_core`); likewise for an action term whose base
site lies within `Ma_n/2` of `Y`, `2a_j + 2a₀ ⩽ Ma_n` (`pair_core`). For a term of `𝒯` whose centre `Ŝ` lies in `Y`,
the hypotheses hold (`site_cell_of_hat`) (`triple_facts`, `pair_facts`).
* `termMap`, `consMap`, `near_deep`, `site_cell_of_hat`, `norm_map_sub`, `triple_core`, `triple_facts`, `pair_core`,
  `pair_facts`. -/

open Set
open scoped Classical

noncomputable section

namespace CoreLean
namespace GridMaps
namespace WGrid

open Lattices WalkFamilies SequenceAverages RetainedSmallField SequenceIndex LatticePaths StepCubes RetainedUnit

/-- **The image of a term** (see the module documentation). -/
def termMap (G : WGrid) : OldTerm G.S → OldTerm G.S'
  | .triple j X z => .triple j (G.domMap j X) (G.cellMap z)
  | .pair j z => .pair j (G.τ.map z)

variable {G : WGrid}

variable (hmM : G.S'.mM = G.S.mM)
  (hvd : G.τ.isId = false → ∀ μ, ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ) ∣ G.τ.v μ)
  (hdN : G.S.L ^ (G.S.mM + G.n) ∣ SequenceAverages.N0 G.T)
  (hdN' : G.S.L ^ (G.S.mM + G.n) ∣ SequenceAverages.N0 G.T')
  (hMs : ∀ m ≤ G.n, ∃ M : ℕ, 0 < M ∧ Even M ∧ ellT G.S.L G.S.mT = M * stepSide G.S m)
  (hMs' : ∀ m ≤ G.n, ∃ M : ℕ, 0 < M ∧ Even M ∧ ellT G.S'.L G.S'.mT = M * stepSide G.S' m)
  (hsm : 2 * (11 * (G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ) < (SequenceAverages.N0 G.T : ℤ))
  (hsm' : 2 * (11 * (G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ) < (SequenceAverages.N0 G.T' : ℤ))

include hmM hvd hdN hdN' hMs hMs' hsm hsm' in
/-- **The image of a constituent of the first two kinds** (see the module documentation); the constituents of the
third kind, which do not enter, are sent to a fixed index. -/
def consMap : ConsIdx G.S G.n → ConsIdx G.S' G.n
  | .inl (τ, i) => .inl (G.termMap τ, gidxMap hmM hvd hdN hdN' hMs hMs' hsm hsm' i)
  | .inr _ => .inl (.pair 0 0, none)

/-- **A fine site near a centre of the domain is deep** (see the module documentation). -/
lemma near_deep {c : Tor (ellT G.T.L G.T.mT)} (hcL : c ∈ Lat (ellT G.T.L G.T.mT) (piSide (S := G.T) G.S.mM G.n))
    (hcd : ∀ w : Fin 4 → ℤ, (∀ ν, |w ν| ≤ 13 * ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ)) → ofs (crd G.T 0 c) w ∈ G.X)
    {x : Site (SequenceAverages.N0 G.T)}
    (hx : ‖G.T.ef x - c‖ ≤ ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℝ) * SequenceAverages.a0 G.T) :
    ∀ w : Fin 4 → ℤ, (∀ ν, |w ν| ≤ 12 * ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ)) → ofs x w ∈ G.X := by
  intro w hw
  have hx' : ‖G.T.ef x - G.T.ef (crd G.T 0 c)‖ ≤ ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℝ) * SequenceAverages.a0 G.T := by
    rw [latPt_spec G.T hcL]; exact hx
  obtain ⟨e, hw0⟩ := fine_near G.T hx'
  rw [e, GridMaps.ofs_ofs]
  refine hcd _ fun ν => ?_
  rw [Pi.add_apply]
  have t := abs_add_le ((x ν - crd G.T 0 c ν).valMinAbs) (w ν)
  linarith only [t, hw0 ν, hw ν]

/-- **A fine site of a set whose centre lies in `Y` lies in a cube of `Y`.** -/
lemma site_cell_of_hat (hmn : G.S.mM + G.n ≤ G.T.mT + G.T.k) {Y : Finset (Tor (ellT G.T.L G.T.mT))}
    {Xs : Set (Tor (ellT G.T.L G.T.mT))} (hsub : hatCells G.S G.n G.mw G.hmw G.hC hmn Xs ⊆ Y)
    {x : Site (SequenceAverages.N0 G.T)} (hx : G.T.ef x ∈ Xs) :
    ∃ c ∈ Y, c ∈ Lat (ellT G.T.L G.T.mT) (piSide (S := G.T) G.S.mM G.n) ∧
      G.T.ef x ∈ cell (piSide (S := G.T) G.S.mM G.n) c := by
  obtain ⟨c, hcL, hxc⟩ := cells_cover (piSide_pos (S := G.T) G.S.mM G.n) (G.T.ef x)
  refine ⟨c, hsub ?_, hcL, hxc⟩
  exact Finset.mem_filter.2 ⟨(lat_piSide_finite hmn).mem_toFinset.2 hcL, x, hx, hxc⟩

/-- **The distance of an image site to an image centre.** -/
lemma norm_map_sub {x : Site (SequenceAverages.N0 G.T)} (hx : x ∈ G.X) {c : Tor (ellT G.T.L G.T.mT)}
    (hc : GoodCell (G := G) c) : ‖G.T'.ef (G.τ.map x) - G.cellMap c‖ = ‖G.T.ef x - c‖ := by
  unfold cellMap
  rw [norm_ef_sub, G.τ.dinf_map hx hc.2, a0_eq_real, ← norm_ef_sub, hc.1]


include hmM hvd hdN hdN' hsm hsm' in
/-- **A union of cubes of `π_j` near `Y` with a base point near `Y`, and its image**: the term lies in `𝒯` iff its image
lies in `𝒯'`, it is treated by its box iff its image is, the fine sites of the domains correspond, and those of `X` are
deep. -/
theorem triple_core (hmn : G.S.mM + G.n ≤ G.T.mT + G.T.k) (hmn' : G.S.mM + G.n ≤ G.T'.mT + G.T'.k)
    {Y : Finset (Tor (ellT G.T.L G.T.mT))}
    (hYL : ∀ c ∈ Y, c ∈ Lat (ellT G.T.L G.T.mT) (piSide (S := G.T) G.S.mM G.n))
    (hYd : ∀ c ∈ Y, ∀ w : Fin 4 → ℤ, (∀ ν, |w ν| ≤ 13 * ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ)) →
      ofs (crd G.T 0 c) w ∈ G.X)
    (hΛ : ∀ c ∈ Y, ∀ y : Tor (ellT G.T.L G.T.mT), ‖y - c‖ ≤ 3 * stepSide G.S G.n →
      ∀ w : Tor (ellT G.T.L G.T.mT), w ∉ G.S.Ω (G.n + 1) → 10 * stepSide G.S G.n ≤ ‖y - w‖)
    (hΛ' : ∀ c ∈ Y, ∀ y : Tor (ellT G.T'.L G.T'.mT), ‖y - G.cellMap c‖ ≤ 3 * stepSide G.S' G.n →
      ∀ w : Tor (ellT G.T'.L G.T'.mT), w ∉ G.S'.Ω (G.n + 1) → 10 * stepSide G.S' G.n ≤ ‖y - w‖)
    (hs : stepSide G.S G.n < ellT G.T.L G.T.mT / 2) (hs' : stepSide G.S G.n < ellT G.T'.L G.T'.mT / 2)
    (OD : OldTermData G.S G.n) (OD' : OldTermData G.S' G.n) (hNt : OD'.Nt = OD.Nt)
    {j : ℕ} (hj1 : 1 ≤ j) (hjn : j ≤ G.n) {C : Set (Tor (ellT G.T.L G.T.mT))}
    (hCL : C ⊆ Lat (ellT G.T.L G.T.mT) (piSide (S := G.T) G.S.mM j)) {X : Set (Tor (ellT G.T.L G.T.mT))}
    (hXC : X = ⋃ c ∈ C, cell (piSide (S := G.T) G.S.mM j) c)
    (hCnear : ∀ c ∈ C, ∃ cY ∈ Y, ‖c - cY‖ ≤ ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℝ) * SequenceAverages.a0 G.T / 2)
    {z : Tor (ellT G.T.L G.T.mT)} (hzT : z ∈ G.T.TL j)
    (hznear : ∃ cY ∈ Y, ‖z - cY‖ ≤ ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℝ) * SequenceAverages.a0 G.T / 2) :
    ((OldTerm.triple (S := G.S') j (G.domMap j X) (G.cellMap z)).Mem OD' ↔
      (OldTerm.triple (S := G.S) j X z).Mem OD) ∧
      (TreatedByBox G.S' OD' (OldTerm.triple (S := G.S') j (G.domMap j X) (G.cellMap z)) ↔
        TreatedByBox G.S OD (OldTerm.triple (S := G.S) j X z)) ∧
      G.τ.map '' fineSet G.T X = fineSet G.T' (G.domMap j X) ∧
      (∀ x ∈ fineSet G.T X, ∀ w : Fin 4 → ℤ, (∀ ν, |w ν| ≤ 12 * ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ)) →
        ofs x w ∈ G.X) := by
  set P : ℕ := G.S.L ^ (G.S.mM + G.n) with hPdef
  have hP0 : (0 : ℤ) ≤ (P : ℤ) := Int.natCast_nonneg _
  have ha := CoreLean.SequenceAverages.a0_pos G.T
  have hPa : (0 : ℝ) ≤ (P : ℝ) * SequenceAverages.a0 G.T := by positivity
  obtain ⟨hjd, hjle⟩ := pow_scale_le_n (G := G) hjn
  set Pj : ℕ := G.S.L ^ (G.S.mM + j) with hPjdef
  have hPjle : (Pj : ℝ) ≤ P := by exact_mod_cast hjle
  have hPjle' : (Pj : ℤ) ≤ P := by exact_mod_cast hjle
  have hmj : G.S.mM + j ≤ G.T.mT + G.T.k := by omega
  have hmj' : G.S.mM + j ≤ G.T'.mT + G.T'.k := by omega
  have hvdj : G.τ.isId = false → ∀ μ, ((G.S.L ^ (G.S.mM + j) : ℕ) : ℤ) ∣ G.τ.v μ := fun h μ =>
    (Int.natCast_dvd_natCast.2 hjd).trans (hvd h μ)
  have hsmj : 2 * ((G.S.L ^ (G.S.mM + j) : ℕ) : ℤ) < (SequenceAverages.N0 G.T : ℤ) := by
    linarith only [hsm, hPjle', hP0]
  have hsmj' : 2 * ((G.S.L ^ (G.S.mM + j) : ℕ) : ℤ) < (SequenceAverages.N0 G.T' : ℤ) := by
    linarith only [hsm', hPjle', hP0]
  have hsn : piSide (S := G.T) G.S.mM G.n = (P : ℝ) * SequenceAverages.a0 G.T := by
    rw [WalkFamilies.piSide_eq]; rfl
  have hsj : piSide (S := G.T) G.S.mM j = (Pj : ℝ) * SequenceAverages.a0 G.T := by
    rw [WalkFamilies.piSide_eq]; rfl
  have hstep : stepSide G.S G.n = (P : ℝ) * SequenceAverages.a0 G.T := CoreLean.RetainedSmallField.stepSide_eq G.S G.n
  have hstep' : stepSide G.S' G.n = (P : ℝ) * SequenceAverages.a0 G.T := by rw [stepSide_corr hmM, hstep]
  have hPj' : (Pj : ℝ) * SequenceAverages.a0 G.T ≤ (P : ℝ) * SequenceAverages.a0 G.T :=
    mul_le_mul_of_nonneg_right hPjle ha.le
  -- the cubes of `Y` are good
  have hYg : ∀ c ∈ Y, GoodCell (G := G) c := fun c hc => by
    refine ⟨latPt_spec G.T (hYL c hc), ?_⟩
    have := hYd c hc 0 fun ν => by rw [Pi.zero_apply, abs_zero]; positivity
    rwa [GridMaps.ofs_zero] at this
  -- the centres of the cubes of `X` are fine sites of `X`
  have hcen : ∀ c ∈ C, G.T.ef (crd G.T 0 c) = c ∧ G.T.ef (crd G.T 0 c) ∈ X := fun c hc => by
    have e := latPt_spec G.T (hCL hc)
    refine ⟨e, ?_⟩
    rw [e, hXC]
    refine Set.mem_iUnion₂.2 ⟨c, hc, ?_⟩
    rw [mem_cell, sub_self, norm_zero]
    exact (div_pos (piSide_pos _ _) two_pos).le
  -- the points of `X` lie within `Ma_n` of a centre of `Y`
  have hnearX : ∀ p : Tor (ellT G.T.L G.T.mT), p ∈ X → ∃ c ∈ Y, ‖p - c‖ ≤ (P : ℝ) * SequenceAverages.a0 G.T :=
    fun p hp => by
      rw [hXC] at hp
      obtain ⟨c, hc, hpc⟩ := Set.mem_iUnion₂.1 hp
      obtain ⟨cY, hcY, hccY⟩ := hCnear c hc
      refine ⟨cY, hcY, ?_⟩
      have h1 := mem_cell.1 hpc
      rw [hsj] at h1
      have e : p - cY = (p - c) + (c - cY) := by abel
      rw [e]
      have t := norm_add_le (p - c) (c - cY)
      linarith only [t, h1, hccY, hPj']
  have hdeepX : ∀ x ∈ fineSet G.T X, ∀ w : Fin 4 → ℤ, (∀ ν, |w ν| ≤ 12 * (P : ℤ)) → ofs x w ∈ G.X :=
    fun x hx => by
      obtain ⟨c, hcY, hxc⟩ := hnearX (G.T.ef x) hx
      exact near_deep (hYL c hcY) (hYd c hcY) hxc
  have hCdeep : ∀ c ∈ C, ∀ w : Fin 4 → ℤ, (∀ ν, |w ν| ≤ 12 * (P : ℤ)) → ofs (crd G.T 0 c) w ∈ G.X :=
    fun c hc => hdeepX _ (hcen c hc).2
  have hCX : ∀ c ∈ C, crd G.T 0 c ∈ G.X := fun c hc => by
    have := hCdeep c hc 0 fun ν => by rw [Pi.zero_apply, abs_zero]; positivity
    rwa [GridMaps.ofs_zero] at this
  -- the margins in the first setting
  have hlev : ∀ y : Tor (ellT G.T.L G.T.mT), (∃ x ∈ X, ‖y - x‖ ≤ 2 * stepSide G.S G.n) →
      ∀ w : Tor (ellT G.T.L G.T.mT), w ∉ G.S.Ω (G.n + 1) → 10 * stepSide G.S G.n ≤ ‖y - w‖ := by
    rintro y ⟨x, hx, hyx⟩ w hw
    obtain ⟨c, hcY, hxc⟩ := hnearX x hx
    refine hΛ c hcY y ?_ w hw
    have e : y - c = (y - x) + (x - c) := by abel
    rw [e]
    have t := norm_add_le (y - x) (x - c)
    rw [hstep] at hyx ⊢
    linarith only [t, hyx, hxc]
  have hXΩ : X ⊆ G.S.Ω (j + 1) := fun x hx => by
    refine G.S.Ω_anti (show j + 1 ≤ G.n + 1 by omega) ?_
    by_contra hxΩ
    have h := hlev x ⟨x, hx, by rw [sub_self, norm_zero]; exact mul_nonneg zero_le_two (stepSide_pos G.S G.n).le⟩
      x hxΩ
    rw [sub_self, norm_zero] at h
    linarith only [h, stepSide_pos G.S G.n]
  -- the image and its margins
  have hdom : G.domMap j X = ⋃ c' ∈ G.cellMap '' C, cell (piSide (S := G.T') G.S.mM j) c' := by
    rw [hXC]; exact domMap_cubes hmj hCL
  have hnearX' : ∀ p : Tor (ellT G.T'.L G.T'.mT), p ∈ G.domMap j X →
      ∃ c ∈ Y, ‖p - G.cellMap c‖ ≤ (P : ℝ) * SequenceAverages.a0 G.T := fun p hp => by
    rw [hdom] at hp
    obtain ⟨c', ⟨c, hc, rfl⟩, hpc⟩ := Set.mem_iUnion₂.1 hp
    obtain ⟨cY, hcY, hccY⟩ := hCnear c hc
    have hgc : GoodCell (G := G) c := ⟨(hcen c hc).1, hCX c hc⟩
    refine ⟨cY, hcY, ?_⟩
    have h1 := mem_cell.1 hpc
    rw [piSide_corr, hsj] at h1
    have h2 : ‖G.cellMap c - G.cellMap cY‖ = ‖c - cY‖ := norm_cellMap_sub (hYg cY hcY) hgc
    have e : p - G.cellMap cY = (p - G.cellMap c) + (G.cellMap c - G.cellMap cY) := by abel
    rw [e]
    have t := norm_add_le (p - G.cellMap c) (G.cellMap c - G.cellMap cY)
    linarith only [t, h1, h2, hccY, hPj']
  have hlev' : ∀ y : Tor (ellT G.T'.L G.T'.mT), (∃ x ∈ G.domMap j X, ‖y - x‖ ≤ 2 * stepSide G.S' G.n) →
      ∀ w : Tor (ellT G.T'.L G.T'.mT), w ∉ G.S'.Ω (G.n + 1) → 10 * stepSide G.S' G.n ≤ ‖y - w‖ := by
    rintro y ⟨x, hx, hyx⟩ w hw
    obtain ⟨c, hcY, hxc⟩ := hnearX' x hx
    refine hΛ' c hcY y ?_ w hw
    have e : y - G.cellMap c = (y - x) + (x - G.cellMap c) := by abel
    rw [e]
    have t := norm_add_le (y - x) (x - G.cellMap c)
    rw [hstep'] at hyx ⊢
    linarith only [t, hyx, hxc]
  have hXΩ' : G.domMap j X ⊆ G.S'.Ω (j + 1) := fun x hx => by
    refine G.S'.Ω_anti (show j + 1 ≤ G.n + 1 by omega) ?_
    by_contra hxΩ
    have h := hlev' x ⟨x, hx, by rw [sub_self, norm_zero]; exact mul_nonneg zero_le_two (stepSide_pos G.S' G.n).le⟩
      x hxΩ
    rw [sub_self, norm_zero] at h
    linarith only [h, stepSide_pos G.S' G.n]
  -- the base point
  have hz0 : G.T.ef (crd G.T 0 z) = z := by
    refine latPt_spec G.T (m := 0) (n := j) ?_
    rw [lat_piSide_eq, zero_add]; exact hzT
  have hzXX : crd G.T 0 z ∈ G.X := by
    obtain ⟨cY, hcY, hzc⟩ := hznear
    have := near_deep (hYL cY hcY) (hYd cY hcY) (x := crd G.T 0 z) (by rw [hz0]; linarith only [hzc, hPa]) 0
      fun ν => by rw [Pi.zero_apply, abs_zero]; positivity
    rwa [GridMaps.ofs_zero] at this
  refine ⟨(mem_triple_map hmM hvdj (hjd.trans hdN) (hjd.trans hdN') hsmj hsmj' hmj hmj' OD OD' hj1 hjn hCL hCX hXC
      hXΩ hXΩ' hz0 hzXX), ?_, ?_, hdeepX⟩
  · exact treated_triple_map hmM hmj (by have := G.hjk; omega) (by have := G.hjk; rw [G.hk]; omega) OD OD' hNt hCL
      hCX hXC hlev hlev' hs hs' z (G.cellMap z)
  · rw [hXC]
    exact fineSet_domMap hmj hCL (fun c hc w hw => hCdeep c hc w fun ν => (hw ν).trans (by linarith only [hPjle', hP0]))
      hsmj hsmj'


include hmM hvd hdN hdN' hsm hsm' in
/-- **A term of the first kind whose centre lies in `Y` and its image** (see the module documentation): the image lies
in `𝒯'`, it is treated by its box iff the term is, the fine sites of the domains correspond, and those of `X` are deep. -/
theorem triple_facts (hmn : G.S.mM + G.n ≤ G.T.mT + G.T.k) (hmn' : G.S.mM + G.n ≤ G.T'.mT + G.T'.k)
    {Y : Finset (Tor (ellT G.T.L G.T.mT))}
    (hYL : ∀ c ∈ Y, c ∈ Lat (ellT G.T.L G.T.mT) (piSide (S := G.T) G.S.mM G.n))
    (hYd : ∀ c ∈ Y, ∀ w : Fin 4 → ℤ, (∀ ν, |w ν| ≤ 13 * ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ)) →
      ofs (crd G.T 0 c) w ∈ G.X)
    (hΛ : ∀ c ∈ Y, ∀ y : Tor (ellT G.T.L G.T.mT), ‖y - c‖ ≤ 3 * stepSide G.S G.n →
      ∀ w : Tor (ellT G.T.L G.T.mT), w ∉ G.S.Ω (G.n + 1) → 10 * stepSide G.S G.n ≤ ‖y - w‖)
    (hΛ' : ∀ c ∈ Y, ∀ y : Tor (ellT G.T'.L G.T'.mT), ‖y - G.cellMap c‖ ≤ 3 * stepSide G.S' G.n →
      ∀ w : Tor (ellT G.T'.L G.T'.mT), w ∉ G.S'.Ω (G.n + 1) → 10 * stepSide G.S' G.n ≤ ‖y - w‖)
    (hs : stepSide G.S G.n < ellT G.T.L G.T.mT / 2) (hs' : stepSide G.S G.n < ellT G.T'.L G.T'.mT / 2)
    (OD : OldTermData G.S G.n) (OD' : OldTermData G.S' G.n) (hNt : OD'.Nt = OD.Nt)
    {j : ℕ} {X : Set (Tor (ellT G.T.L G.T.mT))} {z : Tor (ellT G.T.L G.T.mT)}
    (hτ : (OldTerm.triple (S := G.S) j X z).Mem OD) (hhat : hatCells G.S G.n G.mw G.hmw G.hC hmn X ⊆ Y) :
    (OldTerm.triple (S := G.S') j (G.domMap j X) (G.cellMap z)).Mem OD' ∧
      (TreatedByBox G.S' OD' (OldTerm.triple (S := G.S') j (G.domMap j X) (G.cellMap z)) ↔
        TreatedByBox G.S OD (OldTerm.triple (S := G.S) j X z)) ∧
      G.τ.map '' fineSet G.T X = fineSet G.T' (G.domMap j X) ∧
      (∀ x ∈ fineSet G.T X, ∀ w : Fin 4 → ℤ, (∀ ν, |w ν| ≤ 12 * ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ)) →
        ofs x w ∈ G.X) := by
  have hτ₀ := hτ
  obtain ⟨hj1, hjn, hzZs, hloc, hzX, -⟩ := hτ
  obtain ⟨C₀, hCL₀, hXC₀, -⟩ := hloc
  set C : Set (Tor (ellT G.T.L G.T.mT)) := C₀ with hCdef
  have hCL : C ⊆ Lat (ellT G.T.L G.T.mT) (piSide (S := G.T) G.S.mM j) := hCL₀
  have hXC : X = ⋃ c ∈ C, cell (piSide (S := G.T) G.S.mM j) c := hXC₀
  have hsn : piSide (S := G.T) G.S.mM G.n = ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℝ) * SequenceAverages.a0 G.T := by
    rw [WalkFamilies.piSide_eq]; rfl
  -- a fine site of `X` lies within `Ma_n/2` of a centre of `Y`
  have hsite : ∀ x : Site (SequenceAverages.N0 G.T), G.T.ef x ∈ X →
      ∃ c ∈ Y, ‖G.T.ef x - c‖ ≤ ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℝ) * SequenceAverages.a0 G.T / 2 := fun x hx => by
    obtain ⟨c, hcY, -, hxc⟩ := site_cell_of_hat hmn hhat hx
    refine ⟨c, hcY, ?_⟩
    have := mem_cell.1 hxc
    rwa [hsn] at this
  have hCnear : ∀ c ∈ C, ∃ cY ∈ Y, ‖c - cY‖ ≤ ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℝ) * SequenceAverages.a0 G.T / 2 :=
    fun c hc => by
      have e := latPt_spec G.T (hCL hc)
      have hcX : G.T.ef (crd G.T 0 c) ∈ X := by
        rw [e, hXC]
        refine Set.mem_iUnion₂.2 ⟨c, hc, ?_⟩
        rw [mem_cell, sub_self, norm_zero]
        exact (div_pos (piSide_pos _ _) two_pos).le
      obtain ⟨cY, hcY, h⟩ := hsite _ hcX
      rw [e] at h
      exact ⟨cY, hcY, h⟩
  have hzT : z ∈ G.T.TL j := (OD.Zs_sub j hzZs).1
  have hz0 : G.T.ef (crd G.T 0 z) = z := by
    refine latPt_spec G.T (m := 0) (n := j) ?_
    rw [lat_piSide_eq, zero_add]; exact hzT
  have hznear : ∃ cY ∈ Y, ‖z - cY‖ ≤ ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℝ) * SequenceAverages.a0 G.T / 2 := by
    obtain ⟨cY, hcY, h⟩ := hsite (crd G.T 0 z) (by rw [hz0]; exact hzX)
    rw [hz0] at h
    exact ⟨cY, hcY, h⟩
  obtain ⟨h1, h2, h3, h4⟩ := triple_core hmM hvd hdN hdN' hsm hsm' hmn hmn' hYL hYd hΛ hΛ' hs hs' OD OD' hNt hj1 hjn
    hCL hXC hCnear hzT hznear
  exact ⟨h1.2 hτ₀, h2, h3, h4⟩

include hmM hvd hsm hsm' in
/-- **An action term with its base site near `Y`, and its image**: the term lies in `𝒯` iff its image lies in `𝒯'`, it
is treated by its box iff its image is, the fine sites of the cubes `X'` correspond, and those of `X'` are deep. -/
theorem pair_core (hmn : G.S.mM + G.n ≤ G.T.mT + G.T.k) (hmn' : G.S.mM + G.n ≤ G.T'.mT + G.T'.k)
    {Y : Finset (Tor (ellT G.T.L G.T.mT))}
    (hYL : ∀ c ∈ Y, c ∈ Lat (ellT G.T.L G.T.mT) (piSide (S := G.T) G.S.mM G.n))
    (hYd : ∀ c ∈ Y, ∀ w : Fin 4 → ℤ, (∀ ν, |w ν| ≤ 13 * ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ)) →
      ofs (crd G.T 0 c) w ∈ G.X)
    (hΛ : ∀ c ∈ Y, ∀ y : Tor (ellT G.T.L G.T.mT), ‖y - c‖ ≤ 3 * stepSide G.S G.n →
      ∀ w : Tor (ellT G.T.L G.T.mT), w ∉ G.S.Ω (G.n + 1) → 10 * stepSide G.S G.n ≤ ‖y - w‖)
    (hΛ' : ∀ c ∈ Y, ∀ y : Tor (ellT G.T'.L G.T'.mT), ‖y - G.cellMap c‖ ≤ 3 * stepSide G.S' G.n →
      ∀ w : Tor (ellT G.T'.L G.T'.mT), w ∉ G.S'.Ω (G.n + 1) → 10 * stepSide G.S' G.n ≤ ‖y - w‖)
    (hs : stepSide G.S G.n < ellT G.T.L G.T.mT / 2) (hs' : stepSide G.S G.n < ellT G.T'.L G.T'.mT / 2)
    (OD : OldTermData G.S G.n) (OD' : OldTermData G.S' G.n) (hNt : OD'.Nt = OD.Nt)
    {j : ℕ} (hj1 : 1 ≤ j) (hjn : j ≤ G.n) {z : Site (SequenceAverages.N0 G.T)}
    (hznear : ∃ cY ∈ Y, ‖G.T.ef z - cY‖ ≤ ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℝ) * SequenceAverages.a0 G.T / 2) :
    ((OldTerm.pair (S := G.S') j (G.τ.map z)).Mem OD' ↔ (OldTerm.pair (S := G.S) j z).Mem OD) ∧
      (TreatedByBox G.S' OD' (OldTerm.pair (S := G.S') j (G.τ.map z)) ↔
        TreatedByBox G.S OD (OldTerm.pair (S := G.S) j z)) ∧
      G.τ.map '' fineSet G.T (actCube G.S j z) = fineSet G.T' (actCube G.S' j (G.τ.map z)) ∧
      (∀ x ∈ fineSet G.T (actCube G.S j z), ∀ w : Fin 4 → ℤ,
        (∀ ν, |w ν| ≤ 12 * ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ)) → ofs x w ∈ G.X) := by
  set P : ℕ := G.S.L ^ (G.S.mM + G.n) with hPdef
  have hP0 : (0 : ℤ) ≤ (P : ℤ) := Int.natCast_nonneg _
  have ha := CoreLean.SequenceAverages.a0_pos G.T
  have hPa : (0 : ℝ) ≤ (P : ℝ) * SequenceAverages.a0 G.T := by positivity
  have hsn : piSide (S := G.T) G.S.mM G.n = (P : ℝ) * SequenceAverages.a0 G.T := by
    rw [WalkFamilies.piSide_eq]; rfl
  have hstep : stepSide G.S G.n = (P : ℝ) * SequenceAverages.a0 G.T := CoreLean.RetainedSmallField.stepSide_eq G.S G.n
  have hstep' : stepSide G.S' G.n = (P : ℝ) * SequenceAverages.a0 G.T := by rw [stepSide_corr hmM, hstep]
  -- `2L^j ⩽ L^{m_M+n}`
  have hLj : 2 * G.S.L ^ j + 2 ≤ P := by
    have h80 : 80 * G.S.L ^ (G.mw + 1) ≤ G.S.L ^ G.S.mM := G.hMw
    have hL1 : 1 ≤ G.S.L ^ (G.mw + 1) := Nat.one_le_pow _ _ G.S.Lpos
    have hjn' : G.S.L ^ j ≤ G.S.L ^ G.n := Nat.pow_le_pow_right G.S.Lpos hjn
    have hLn : 1 ≤ G.S.L ^ G.n := Nat.one_le_pow _ _ G.S.Lpos
    have e : P = G.S.L ^ G.S.mM * G.S.L ^ G.n := by rw [hPdef, pow_add]
    rw [e]
    have h1 : 2 * G.S.L ^ j + 2 ≤ 4 * G.S.L ^ G.n := by omega
    have h2 : 4 ≤ G.S.L ^ G.S.mM := by omega
    have h3 : 4 * G.S.L ^ G.n ≤ G.S.L ^ G.S.mM * G.S.L ^ G.n := Nat.mul_le_mul_right _ h2
    omega
  have hLjR : 2 * ((G.S.L ^ j : ℕ) : ℝ) + 2 ≤ (P : ℝ) := by exact_mod_cast hLj
  have hLjZ : 2 * ((G.S.L ^ j : ℕ) : ℤ) + 2 ≤ (P : ℤ) := by exact_mod_cast hLj
  have hspj : sp G.S.L G.S.k j = ((G.S.L ^ j : ℕ) : ℝ) * SequenceAverages.a0 G.T := by
    unfold sp; push_cast; rfl
  have hspj' : sp G.S'.L G.S'.k j = sp G.S.L G.S.k j := by rw [G.hL, G.hk]
  have hsph : sp G.S.L G.S.k j ≤ (P : ℝ) * SequenceAverages.a0 G.T / 2 := by
    rw [hspj]
    have : ((G.S.L ^ j : ℕ) : ℝ) * SequenceAverages.a0 G.T * 2 + 2 * SequenceAverages.a0 G.T ≤
        (P : ℝ) * SequenceAverages.a0 G.T := by
      have := mul_le_mul_of_nonneg_right hLjR ha.le
      linarith only [this]
    linarith only [this, ha]
  -- the cubes of `Y` are good
  have hYg : ∀ c ∈ Y, GoodCell (G := G) c := fun c hc => by
    refine ⟨latPt_spec G.T (hYL c hc), ?_⟩
    have := hYd c hc 0 fun ν => by rw [Pi.zero_apply, abs_zero]; positivity
    rwa [GridMaps.ofs_zero] at this
  -- the sites of `X'` lie within `Ma_n` of a centre of `Y`, and are deep
  obtain ⟨cY, hcY, hzcY⟩ := hznear
  have hfa : fineSet G.T (actCube G.S j z) = DirectAction.cubeX G.T.L j z := fineSet_actCube G.S j z
  have hfa' : fineSet G.T' (actCube G.S' j (G.τ.map z)) = DirectAction.cubeX G.T'.L j (G.τ.map z) :=
    fineSet_actCube G.S' j (G.τ.map z)
  have hdeepX : ∀ x ∈ fineSet G.T (actCube G.S j z), ∀ w : Fin 4 → ℤ, (∀ ν, |w ν| ≤ 12 * (P : ℤ)) →
      ofs x w ∈ G.X := fun x hx => by
    rw [hfa] at hx
    have hd : Blocks.dinf x z ≤ G.S.L ^ j + 1 := Finset.sup_le fun μ _ => hx μ
    have hd' : (Blocks.dinf x z : ℝ) ≤ ((G.S.L ^ j : ℕ) : ℝ) + 1 := by exact_mod_cast hd
    have h1 : ‖G.T.ef x - G.T.ef z‖ ≤ (((G.S.L ^ j : ℕ) : ℝ) + 1) * SequenceAverages.a0 G.T := by
      rw [norm_ef_sub]; exact mul_le_mul_of_nonneg_right hd' ha.le
    refine near_deep (hYL cY hcY) (hYd cY hcY) ?_
    have e : G.T.ef x - cY = (G.T.ef x - G.T.ef z) + (G.T.ef z - cY) := by abel
    rw [e]
    have t := norm_add_le (G.T.ef x - G.T.ef z) (G.T.ef z - cY)
    have h2 : (((G.S.L ^ j : ℕ) : ℝ) + 1) * SequenceAverages.a0 G.T * 2 ≤ (P : ℝ) * SequenceAverages.a0 G.T := by
      have := mul_le_mul_of_nonneg_right hLjR ha.le
      linarith only [this]
    linarith only [t, h1, h2, hzcY]
  have hzc : z ∈ DirectAction.cubeX G.T.L j z := fun μ => by
    rw [sub_self]; unfold Blocks.cd; simp
  have hzdeep := hdeepX z (by rw [hfa]; exact hzc)
  have hzX : z ∈ G.X := by
    have := hzdeep 0 fun ν => by rw [Pi.zero_apply, abs_zero]; positivity
    rwa [GridMaps.ofs_zero] at this
  -- the margins in the first setting
  have hlev : ∀ y : Tor (ellT G.S.L G.S.mT), (∃ x ∈ cell (2 * sp G.S.L G.S.k j) (G.S.ef z),
      ‖y - x‖ ≤ 2 * stepSide G.S G.n) → ∀ w : Tor (ellT G.S.L G.S.mT), w ∉ G.S.Ω (G.n + 1) →
        10 * stepSide G.S G.n ≤ ‖y - w‖ := by
    rintro y ⟨x, hx, hyx⟩ w hw
    set c₀ : Tor (ellT G.S.L G.S.mT) := cY with hc₀
    have hzc₀ : ‖G.S.ef z - c₀‖ ≤ (P : ℝ) * SequenceAverages.a0 G.T / 2 := hzcY
    have hgoal : ‖y - c₀‖ ≤ 3 * stepSide G.S G.n := by
      have h1 := mem_cell.1 hx
      have e : y - c₀ = (y - x) + (x - G.S.ef z) + (G.S.ef z - c₀) := by abel
      rw [e]
      have t1 := norm_add_le ((y - x) + (x - G.S.ef z)) (G.S.ef z - c₀)
      have t2 := norm_add_le (y - x) (x - G.S.ef z)
      rw [hstep] at hyx ⊢
      have h1' : ‖x - G.S.ef z‖ ≤ sp G.S.L G.S.k j := by linarith only [h1]
      linarith only [t1, t2, hyx, h1', hsph, hzc₀]
    exact hΛ cY hcY y hgoal w hw
  have hzΩ : G.S.ef z ∈ G.S.Ω (j + 1) := by
    refine G.S.Ω_anti (show j + 1 ≤ G.n + 1 by omega) ?_
    by_contra hxΩ
    have hzz : G.S.ef z ∈ cell (2 * sp G.S.L G.S.k j) (G.S.ef z) := by
      rw [mem_cell, sub_self, norm_zero]; have := Lattices.sp_pos (k := G.S.k) G.S.Lpos j; positivity
    have h := hlev (G.S.ef z) ⟨G.S.ef z, hzz, by
      rw [sub_self, norm_zero]; exact mul_nonneg zero_le_two (stepSide_pos G.S G.n).le⟩ (G.S.ef z) hxΩ
    rw [sub_self, norm_zero] at h
    linarith only [h, stepSide_pos G.S G.n]
  -- the image and its margins
  have hzcY' : ‖G.T'.ef (G.τ.map z) - G.cellMap cY‖ ≤ (P : ℝ) * SequenceAverages.a0 G.T / 2 := by
    rw [norm_map_sub hzX (hYg cY hcY)]; exact hzcY
  have hlev' : ∀ y : Tor (ellT G.S'.L G.S'.mT), (∃ x ∈ cell (2 * sp G.S'.L G.S'.k j) (G.S'.ef (G.τ.map z)),
      ‖y - x‖ ≤ 2 * stepSide G.S' G.n) → ∀ w : Tor (ellT G.S'.L G.S'.mT), w ∉ G.S'.Ω (G.n + 1) →
        10 * stepSide G.S' G.n ≤ ‖y - w‖ := by
    rintro y ⟨x, hx, hyx⟩ w hw
    set c₀ : Tor (ellT G.S'.L G.S'.mT) := G.cellMap cY with hc₀
    have hzc₀ : ‖G.S'.ef (G.τ.map z) - c₀‖ ≤ (P : ℝ) * SequenceAverages.a0 G.T / 2 := hzcY'
    have hgoal : ‖y - c₀‖ ≤ 3 * stepSide G.S' G.n := by
      have h1 := mem_cell.1 hx
      have e : y - c₀ = (y - x) + (x - G.S'.ef (G.τ.map z)) + (G.S'.ef (G.τ.map z) - c₀) := by abel
      rw [e]
      have t1 := norm_add_le ((y - x) + (x - G.S'.ef (G.τ.map z))) (G.S'.ef (G.τ.map z) - c₀)
      have t2 := norm_add_le (y - x) (x - G.S'.ef (G.τ.map z))
      rw [hstep'] at hyx ⊢
      have h1' : ‖x - G.S'.ef (G.τ.map z)‖ ≤ sp G.S.L G.S.k j := by rw [hspj'] at h1; linarith only [h1]
      linarith only [t1, t2, hyx, h1', hsph, hzc₀]
    exact hΛ' cY hcY y hgoal w hw
  have hzΩ' : G.S'.ef (G.τ.map z) ∈ G.S'.Ω (j + 1) := by
    refine G.S'.Ω_anti (show j + 1 ≤ G.n + 1 by omega) ?_
    by_contra hxΩ
    have hzz : G.S'.ef (G.τ.map z) ∈ cell (2 * sp G.S'.L G.S'.k j) (G.S'.ef (G.τ.map z)) := by
      rw [mem_cell, sub_self, norm_zero]; have := Lattices.sp_pos (k := G.S'.k) G.S'.Lpos j; positivity
    have h := hlev' (G.S'.ef (G.τ.map z)) ⟨G.S'.ef (G.τ.map z), hzz, by
      rw [sub_self, norm_zero]; exact mul_nonneg zero_le_two (stepSide_pos G.S' G.n).le⟩ (G.S'.ef (G.τ.map z)) hxΩ
    rw [sub_self, norm_zero] at h
    linarith only [h, stepSide_pos G.S' G.n]
  -- the conclusions
  have hjd : G.S.L ^ (0 + j) ∣ G.S.L ^ (G.S.mM + G.n) := pow_dvd_pow _ (by omega)
  refine ⟨(mem_pair_map OD OD' (by omega) (by omega)
      (fun h μ => (Int.natCast_dvd_natCast.2 hjd).trans (hvd h μ)) hzX hzΩ hzΩ'),
    treated_pair_map hmM (by have := G.hjk; omega) (by have := G.hjk; rw [G.hk]; omega) OD OD' hNt z (G.τ.map z)
      hlev hlev' hs hs', ?_, hdeepX⟩
  rw [hfa, hfa']
  exact cubeX_map j (fun w hw => hzdeep w fun ν => (hw ν).trans (by linarith only [hLjZ, hP0]))
    (by linarith only [hsm, hLjZ, hP0]) (by linarith only [hsm', hLjZ, hP0])


include hmM hvd hsm hsm' in
/-- **An action term whose centre lies in `Y` and its image** (see the module documentation): the image lies in `𝒯'`,
it is treated by its box iff the term is, the fine sites of the cubes `X'` correspond, and those of `X'` are deep. -/
theorem pair_facts (hmn : G.S.mM + G.n ≤ G.T.mT + G.T.k) (hmn' : G.S.mM + G.n ≤ G.T'.mT + G.T'.k)
    {Y : Finset (Tor (ellT G.T.L G.T.mT))}
    (hYL : ∀ c ∈ Y, c ∈ Lat (ellT G.T.L G.T.mT) (piSide (S := G.T) G.S.mM G.n))
    (hYd : ∀ c ∈ Y, ∀ w : Fin 4 → ℤ, (∀ ν, |w ν| ≤ 13 * ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ)) →
      ofs (crd G.T 0 c) w ∈ G.X)
    (hΛ : ∀ c ∈ Y, ∀ y : Tor (ellT G.T.L G.T.mT), ‖y - c‖ ≤ 3 * stepSide G.S G.n →
      ∀ w : Tor (ellT G.T.L G.T.mT), w ∉ G.S.Ω (G.n + 1) → 10 * stepSide G.S G.n ≤ ‖y - w‖)
    (hΛ' : ∀ c ∈ Y, ∀ y : Tor (ellT G.T'.L G.T'.mT), ‖y - G.cellMap c‖ ≤ 3 * stepSide G.S' G.n →
      ∀ w : Tor (ellT G.T'.L G.T'.mT), w ∉ G.S'.Ω (G.n + 1) → 10 * stepSide G.S' G.n ≤ ‖y - w‖)
    (hs : stepSide G.S G.n < ellT G.T.L G.T.mT / 2) (hs' : stepSide G.S G.n < ellT G.T'.L G.T'.mT / 2)
    (OD : OldTermData G.S G.n) (OD' : OldTermData G.S' G.n) (hNt : OD'.Nt = OD.Nt)
    {j : ℕ} {z : Site (SequenceAverages.N0 G.T)}
    (hτ : (OldTerm.pair (S := G.S) j z).Mem OD) (hhat : hatCells G.S G.n G.mw G.hmw G.hC hmn (actCube G.S j z) ⊆ Y) :
    (OldTerm.pair (S := G.S') j (G.τ.map z)).Mem OD' ∧
      (TreatedByBox G.S' OD' (OldTerm.pair (S := G.S') j (G.τ.map z)) ↔
        TreatedByBox G.S OD (OldTerm.pair (S := G.S) j z)) ∧
      G.τ.map '' fineSet G.T (actCube G.S j z) = fineSet G.T' (actCube G.S' j (G.τ.map z)) ∧
      (∀ x ∈ fineSet G.T (actCube G.S j z), ∀ w : Fin 4 → ℤ,
        (∀ ν, |w ν| ≤ 12 * ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ)) → ofs x w ∈ G.X) := by
  have hτ₀ := hτ
  obtain ⟨hj1, hjn, -, -⟩ := hτ
  have hzc : z ∈ DirectAction.cubeX G.T.L j z := fun μ => by
    rw [sub_self]; unfold Blocks.cd; simp
  obtain ⟨cY, hcY, -, hzc'⟩ := site_cell_of_hat hmn hhat (x := z) ⟨z, hzc, rfl⟩
  have hznear : ∃ cY ∈ Y, ‖G.T.ef z - cY‖ ≤ ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℝ) * SequenceAverages.a0 G.T / 2 := by
    refine ⟨cY, hcY, ?_⟩
    have := mem_cell.1 hzc'
    have hsn : piSide (S := G.T) G.S.mM G.n = ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℝ) * SequenceAverages.a0 G.T := by
      rw [WalkFamilies.piSide_eq]; rfl
    rwa [hsn] at this
  obtain ⟨h1, h2, h3, h4⟩ := pair_core hmM hvd hsm hsm' hmn hmn' hYL hYd hΛ hΛ' hs hs' OD OD' hNt hj1 hjn hznear
  exact ⟨h1.2 hτ₀, h2, h3, h4⟩

end WGrid
end GridMaps
end CoreLean
