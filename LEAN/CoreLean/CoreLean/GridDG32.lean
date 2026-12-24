module

public import CoreLean.GridCellsMeet
public import CoreLean.GridDG31

@[expose] public section

/-! # `lem:derived-grid-maps`, DG12d: the points of `Z^{∼-n}` and the unions of cubes under `τ`

For the grid `π` of side `L^{a+b}a₀` with `a + b ≤ m_M + n + 1`:

* `WGrid.inLat_map_iff`: a site of `X` is on the lattice of the grid iff its image is (the coordinates differ by the
  multiples of `L^{m_M+n+1}` of the vector of `τ`);
* `WGrid.ef_tildeNeg_map`: a site of `X` lies in `Z^{∼-n}` iff its image lies in `Z'^{∼-n}`, for corresponding unions
  `Z`, `Z'` of cubes (a point of `Z^{∼-n}` lies in a cube of `Z^{∼-n}`, whose centre lies in `Z ⊆ X`, and
  `WGrid.cell_tildeNeg_map`);
* `WGrid.cubeUnion_pull`: a union `Z'` of cubes of the second grid whose fine sites are images of sites of `X` is the
  image of the union `Z` of the cubes of the first grid with the corresponding centres: the fine sites of `Z` lie in
  `X`, and those of `Z'` are their images.
-/

open Set
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace GridMaps

open Lattices WalkFamilies SequenceAverages RetainedSmallField SequenceIndex

namespace WGrid

variable (G : WGrid)

/-- **A site of `X` is on the lattice of the grid `π` iff its image is.** -/
lemma inLat_map_iff {a b : ℕ} (hab : a + b ≤ G.T.mT + G.T.k) (hab' : a + b ≤ G.T'.mT + G.T'.k)
    (hvd : G.τ.isId = false → ∀ μ, ((G.S.L ^ (a + b) : ℕ) : ℤ) ∣ G.τ.v μ) {x : Site (SequenceAverages.N0 G.T)} (hx : x ∈ G.X) :
    Blocks.InLat G.T.L (a + b) x ↔ Blocks.InLat G.T'.L (a + b) (G.τ.map x) := by
  have hv : G.τ.isId = false → ∀ μ, ((G.S.L ^ (a + b) : ℕ) : ℤ) ∣ G.τ.v μ := fun h μ =>
    hvd h μ
  have hdN : G.S.L ^ (a + b) ∣ SequenceAverages.N0 G.T := by
    rw [SequenceAverages.N0_eq]; exact Dvd.dvd.mul_left (pow_dvd_pow _ hab) _
  have hdN' : G.S.L ^ (a + b) ∣ SequenceAverages.N0 G.T' := by
    rw [SequenceAverages.N0_eq, show G.T'.L = G.S.L from G.hL]; exact Dvd.dvd.mul_left (pow_dvd_pow _ hab') _
  have key : ∀ μ, Blocks.IsMul (G.S.L ^ (a + b)) (x μ) ↔ Blocks.IsMul (G.S.L ^ (a + b)) (G.τ.map x (G.τ.σ μ)) := by
    intro μ
    rw [isMul_iff_dvd hdN, isMul_iff_dvd hdN']
    exact (G.τ.val_modEq' hv hdN hdN' hx μ).dvd_iff.symm
  have hL : G.T'.L = G.S.L := G.hL
  constructor
  · intro h μ'
    obtain ⟨μ, rfl⟩ := G.τ.σ.surjective μ'
    rw [hL]
    exact (key μ).1 (h μ)
  · intro h μ
    have := h (G.τ.σ μ)
    rw [hL] at this
    exact (key μ).2 this

/-- The centre of a cube of the grid `π` on the lattice of the grid. -/
lemma lat_iff_inLat (T : SeqDom) {a b : ℕ} (y : Site (SequenceAverages.N0 T)) :
    T.ef y ∈ Lat (ellT T.L T.mT) (piSide (S := T) a b) ↔ Blocks.InLat T.L (a + b) y :=
  ⟨inLat_of_mem_lat T, mem_lat_of_inLat T⟩

/-- A point of `Y^{∼-n}` lies in a cube of the grid contained in `Y^{∼-n}`. -/
lemma mem_tildeNeg_cell (T : SeqDom) {s : ℝ} {n : ℕ} {Y : Set (Tor (ellT T.L T.mT))} {z : Tor (ellT T.L T.mT)}
    (hz : z ∈ tildeNeg T s n Y) :
    ∃ c ∈ Lat (ellT T.L T.mT) s, z ∈ cell s c ∧ cell s c ⊆ tildeNeg T s n Y := by
  obtain ⟨c, hc, hzc⟩ := mem_iUnion₂.1 hz
  exact ⟨c, hc.1, hzc, subset_biUnion_of_mem (u := fun c => cell s c) hc⟩

/-- **A site of `X` lies in `Z^{∼-n}` iff its image lies in `Z'^{∼-n}`.** -/
theorem ef_tildeNeg_map {a b hZ : ℕ} (hZo : 2 * hZ + 1 = G.S.L ^ (a + b))
    (hab : a + b ≤ G.T.mT + G.T.k) (hab' : a + b ≤ G.T'.mT + G.T'.k) (hvd : G.τ.isId = false → ∀ μ, ((G.S.L ^ (a + b) : ℕ) : ℤ) ∣ G.τ.v μ)
    {C : Set (Tor (ellT G.T.L G.T.mT))} (hC : C ⊆ Lat (ellT G.T.L G.T.mT) (piSide (S := G.T) a b))
    {C' : Set (Tor (ellT G.T'.L G.T'.mT))} (hC' : C' ⊆ Lat (ellT G.T'.L G.T'.mT) (piSide (S := G.T') a b))
    (hZX : G.T.ef ⁻¹' cubesOf G.T (piSide (S := G.T) a b) C ⊆ G.X)
    (hZZ : G.T'.ef ⁻¹' cubesOf G.T' (piSide (S := G.T') a b) C' =
      G.τ.map '' (G.T.ef ⁻¹' cubesOf G.T (piSide (S := G.T) a b) C))
    (n : ℕ) (hR : 2 * ((2 * hZ + 1) * n + hZ) < SequenceAverages.N0 G.T)
    (hR' : 2 * ((2 * hZ + 1) * n + hZ) < SequenceAverages.N0 G.T')
    {x : Site (SequenceAverages.N0 G.T)} (hx : x ∈ G.X) :
    G.T.ef x ∈ tildeNeg G.T (piSide (S := G.T) a b) n (cubesOf G.T (piSide (S := G.T) a b) C) ↔
      G.T'.ef (G.τ.map x) ∈ tildeNeg G.T' (piSide (S := G.T') a b) n (cubesOf G.T' (piSide (S := G.T') a b) C') := by
  have hs : piSide (S := G.T) a b = ((2 * hZ + 1 : ℕ) : ℝ) * SequenceAverages.a0 G.T := by
    rw [piSide_eq_a0, hZo]; rfl
  have hs' : piSide (S := G.T') a b = ((2 * hZ + 1 : ℕ) : ℝ) * SequenceAverages.a0 G.T' := by
    rw [piSide_eq_a0, hZo, show G.T'.L = G.S.L from G.hL]
  have ha : SequenceAverages.a0 G.T' = SequenceAverages.a0 G.T := by
    show eta G.S'.L G.S'.k = eta G.S.L G.S.k
    rw [G.hL, G.hk]
  have hss : piSide (S := G.T') a b = piSide (S := G.T) a b := by rw [hs, hs', ha]
  have hpos : 0 < piSide (S := G.T) a b := by
    rw [hs]; have := CoreLean.SequenceAverages.a0_pos G.T; positivity
  have hpos' : 0 < piSide (S := G.T') a b := by
    rw [hs']; have := CoreLean.SequenceAverages.a0_pos G.T'; positivity
  have hM : 0 < 2 * G.T.L ^ (G.T.mT + G.T.k - (a + b)) := by have := G.T.Lpos; positivity
  have hM' : 0 < 2 * G.T'.L ^ (G.T'.mT + G.T'.k - (a + b)) := by have := G.T'.Lpos; positivity
  have hp := ellT_eq_piSide G.T hab
  have hp' := ellT_eq_piSide G.T' hab'
  -- a cube of `Y^{∼-n}` lies in `Y`
  have hsubZ : ∀ {T : SeqDom} {s : ℝ} {M : ℕ} (_ : 0 < s) (_ : 0 < M) (_ : ellT T.L T.mT = M * s)
      {Y : Set (Tor (ellT T.L T.mT))} {c : Tor (ellT T.L T.mT)} (_ : c ∈ Lat (ellT T.L T.mT) s),
      cell s c ⊆ tildeNeg T s n Y → cell s c ⊆ Y := by
    intro T s M hs0 hM0 hp0 Y c hc h
    have := (cell_sub_tildeNeg_iff T hs0 hM0 hp0 hc n).1 h 0 (fun ν => by simp)
    rwa [map_zero, add_zero] at this
  have hcc : ∀ {T : SeqDom} {s : ℝ} (c : Tor (ellT T.L T.mT)), 0 < s → c ∈ cell s c :=
    fun c hs0 => mem_cell.2 (by rw [sub_self, norm_zero]; positivity)
  constructor
  · intro hxZ
    obtain ⟨c, hcL, hxc, hcsub⟩ := mem_tildeNeg_cell G.T hxZ
    have hcZ := hsubZ hpos hM hp hcL hcsub
    have hcL0 : c ∈ Lat (ellT G.T.L G.T.mT) (((2 * hZ + 1 : ℕ) : ℝ) * SequenceAverages.a0 G.T) := hs ▸ hcL
    have hcZ' : G.T.ef (crd G.T 0 c) ∈ cubesOf G.T (piSide (S := G.T) a b) C := by
      rw [ef_crd_of_lat G.T hcL0]
      exact hcZ (hcc c hpos)
    have hcX : crd G.T 0 c ∈ G.X := hZX (Set.mem_preimage.2 hcZ')
    have h2 := (G.cell_tildeNeg_map hZo hab hab' hvd hC hC' hZX hZZ n hR hR' hcL hcX).1 hcsub
    refine h2 ((G.mem_cell_map hcL hcX hx _).2 ?_)
    rw [hss]; exact hxc
  · intro hxZ'
    obtain ⟨c', hc'L, hxc', hc'sub⟩ := mem_tildeNeg_cell G.T' hxZ'
    have hc'Z := hsubZ hpos' hM' hp' hc'L hc'sub
    have hc'L0 : c' ∈ Lat (ellT G.T'.L G.T'.mT) (((2 * hZ + 1 : ℕ) : ℝ) * SequenceAverages.a0 G.T') := hs' ▸ hc'L
    have hc'e : G.T'.ef (crd G.T' 0 c') = c' := ef_crd_of_lat G.T' hc'L0
    have hmem0 : G.T'.ef (crd G.T' 0 c') ∈ cubesOf G.T' (piSide (S := G.T') a b) C' := by
      rw [hc'e]; exact hc'Z (hcc c' hpos')
    have hmem : crd G.T' 0 c' ∈ G.T'.ef ⁻¹' cubesOf G.T' (piSide (S := G.T') a b) C' := Set.mem_preimage.2 hmem0
    rw [hZZ] at hmem
    obtain ⟨y, hyZ, hye⟩ := hmem
    have hyX : y ∈ G.X := hZX hyZ
    have hyL : G.T.ef y ∈ Lat (ellT G.T.L G.T.mT) (piSide (S := G.T) a b) := by
      rw [lat_iff_inLat, G.inLat_map_iff hab hab' hvd hyX, hye, ← lat_iff_inLat, hc'e]
      exact hc'L
    have hcm : G.cellMap (G.T.ef y) = c' := by
      unfold cellMap
      rw [crd_ef0 (S := G.T) y, hye, hc'e]
    have hyX' : crd G.T 0 (G.T.ef y) ∈ G.X := by rw [crd_ef0 (S := G.T) y]; exact hyX
    have h2 := (G.cell_tildeNeg_map hZo hab hab' hvd hC hC' hZX hZZ n hR hR' hyL hyX').2 (by rw [hcm]; exact hc'sub)
    refine h2 ?_
    have h3 := (G.mem_cell_map hyL hyX' hx (piSide (S := G.T') a b)).1 (by rw [hcm]; exact hxc')
    rw [hss] at h3
    exact h3

end WGrid

end GridMaps
end CoreLean
