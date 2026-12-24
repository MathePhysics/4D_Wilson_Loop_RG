module

public import CoreLean.GridDG32

@[expose] public section

/-! # `lem:derived-grid-maps`, DG12e: a union of cubes of `τ(X)` is the image of a union of cubes of `X`

Let `X_c` be a union of cubes of a grid of side `(2h_X + 1)a₀` with its fine sites in `X`, and let `Z'` be a union of
cubes of the second grid `π` of side `L^{a+b}a₀` inside the set whose fine sites are the images of those of `X_c`.
The cubes of the first grid whose centres have their fine sites in `X` and are carried to centres of `Z'` form a union
`Z ⊆ X_c` of cubes whose fine sites lie in `X` and are carried onto those of `Z'` (`WGrid.cubeUnion_pull`, the core's
`Z = τ^{-1}(Z')`). The fine sites of such a cube lie in `X_c` by the ball about the image of its centre
(`GridMap.ball_iff`), and its points lie in `X_c` by `mem_of_unit`.
-/

open Set
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace GridMaps

open Lattices WalkFamilies SequenceAverages RetainedSmallField SequenceIndex

namespace WGrid

variable (G : WGrid)

/-- **The union of cubes `τ^{-1}(Z')`** (see the module documentation). -/
theorem cubeUnion_pull {a b hZ : ℕ} (hZo : 2 * hZ + 1 = G.S.L ^ (a + b))
    (hab : a + b ≤ G.T.mT + G.T.k) (hab' : a + b ≤ G.T'.mT + G.T'.k) (hvd : G.τ.isId = false → ∀ μ, ((G.S.L ^ (a + b) : ℕ) : ℤ) ∣ G.τ.v μ)
    (hRZ : 2 * hZ < SequenceAverages.N0 G.T) (hRZ' : 2 * hZ < SequenceAverages.N0 G.T')
    {hX : ℕ} {CX : Set (Tor (ellT G.T.L G.T.mT))}
    (hCX : CX ⊆ Lat (ellT G.T.L G.T.mT) (((2 * hX + 1 : ℕ) : ℝ) * SequenceAverages.a0 G.T))
    (hXX : G.T.ef ⁻¹' cubesOf G.T (((2 * hX + 1 : ℕ) : ℝ) * SequenceAverages.a0 G.T) CX ⊆ G.X)
    {Xc' : Set (Tor (ellT G.T'.L G.T'.mT))}
    (hXX' : G.T'.ef ⁻¹' Xc' =
      G.τ.map '' (G.T.ef ⁻¹' cubesOf G.T (((2 * hX + 1 : ℕ) : ℝ) * SequenceAverages.a0 G.T) CX))
    {C' : Set (Tor (ellT G.T'.L G.T'.mT))} (hC' : C' ⊆ Lat (ellT G.T'.L G.T'.mT) (piSide (S := G.T') a b))
    (hZ'X : cubesOf G.T' (piSide (S := G.T') a b) C' ⊆ Xc') :
    ∃ C ⊆ Lat (ellT G.T.L G.T.mT) (piSide (S := G.T) a b),
      cubesOf G.T (piSide (S := G.T) a b) C ⊆ cubesOf G.T (((2 * hX + 1 : ℕ) : ℝ) * SequenceAverages.a0 G.T) CX ∧
      G.T.ef ⁻¹' cubesOf G.T (piSide (S := G.T) a b) C ⊆ G.X ∧
      G.T'.ef ⁻¹' cubesOf G.T' (piSide (S := G.T') a b) C' =
        G.τ.map '' (G.T.ef ⁻¹' cubesOf G.T (piSide (S := G.T) a b) C) := by
  set XcF := G.T.ef ⁻¹' cubesOf G.T (((2 * hX + 1 : ℕ) : ℝ) * SequenceAverages.a0 G.T) CX with hXcF
  have ha0 := CoreLean.SequenceAverages.a0_pos G.T
  have hs : piSide (S := G.T) a b = ((2 * hZ + 1 : ℕ) : ℝ) * SequenceAverages.a0 G.T := by
    rw [piSide_eq_a0, hZo]; rfl
  have hs' : piSide (S := G.T') a b = ((2 * hZ + 1 : ℕ) : ℝ) * SequenceAverages.a0 G.T' := by
    rw [piSide_eq_a0, hZo, show G.T'.L = G.S.L from G.hL]
  have ha : SequenceAverages.a0 G.T' = SequenceAverages.a0 G.T := by
    show eta G.S'.L G.S'.k = eta G.S.L G.S.k
    rw [G.hL, G.hk]
  have hss : piSide (S := G.T') a b = piSide (S := G.T) a b := by rw [hs, hs', ha]
  have hcc : ∀ {T : SeqDom} {s : ℝ} (c : Tor (ellT T.L T.mT)), 0 < s → c ∈ cell s c :=
    fun c hs0 => mem_cell.2 (by rw [sub_self, norm_zero]; positivity)
  set C : Set (Tor (ellT G.T.L G.T.mT)) := {c | c ∈ Lat (ellT G.T.L G.T.mT) (piSide (S := G.T) a b) ∧
    crd G.T 0 c ∈ G.X ∧ G.cellMap c ∈ C'} with hC_def
  -- the fine sites of a cube of `C` lie in `X_c`
  have hF : ∀ c ∈ C, ∀ y : Site (SequenceAverages.N0 G.T), G.T.ef y ∈ cell (piSide (S := G.T) a b) c → y ∈ XcF := by
    rintro c ⟨hcL, hcX, hcC'⟩ y hy
    have hcL0 : c ∈ Lat (ellT G.T.L G.T.mT) (((2 * hZ + 1 : ℕ) : ℝ) * SequenceAverages.a0 G.T) := hs ▸ hcL
    have hc'L := G.cellMap_lat (m := a) (n := b) (fun h μ =>
      hvd h μ)
      (by rw [SequenceAverages.N0_eq]; exact Dvd.dvd.mul_left (pow_dvd_pow _ hab) _)
      (by rw [SequenceAverages.N0_eq, show G.T'.L = G.S.L from G.hL]; exact Dvd.dvd.mul_left (pow_dvd_pow _ hab') _)
      hcL hcX
    have hc'L0 : G.cellMap c ∈ Lat (ellT G.T'.L G.T'.mT) (((2 * hZ + 1 : ℕ) : ℝ) * SequenceAverages.a0 G.T') :=
      hs' ▸ hc'L
    have hx0 : crd G.T' 0 (G.cellMap c) = G.τ.map (crd G.T 0 c) := crd_ef0 (S := G.T') _
    -- the ball about the image of the centre lies in the image of `X_c`
    have hball' : ∀ y', Blocks.dinf y' (G.τ.map (crd G.T 0 c)) ≤ hZ → y' ∈ G.τ.map '' XcF := by
      intro y' hy'
      rw [← hXX']
      refine Set.mem_preimage.2 (hZ'X (mem_biUnion hcC' (mem_cell.2 ?_)))
      rw [norm_ef_sub_lat hc'L0, hx0, hs']
      have : (Blocks.dinf y' (G.τ.map (crd G.T 0 c)) : ℝ) ≤ hZ := by exact_mod_cast hy'
      have := CoreLean.SequenceAverages.a0_pos G.T'
      push_cast
      nlinarith
    have hball := (G.τ.ball_iff hXX hcX hRZ hRZ').2 hball'
    refine hball y ?_
    have h1 := mem_cell.1 hy
    rw [norm_ef_sub_lat hcL0, hs] at h1
    have h2 : (Blocks.dinf y (crd G.T 0 c) : ℝ) < hZ + 1 := by
      have : (Blocks.dinf y (crd G.T 0 c) : ℝ) * SequenceAverages.a0 G.T <
          ((hZ : ℝ) + 1) * SequenceAverages.a0 G.T := by push_cast at h1; nlinarith
      exact lt_of_mul_lt_mul_right this ha0.le
    have h3 : Blocks.dinf y (crd G.T 0 c) < hZ + 1 := by exact_mod_cast h2
    omega
  refine ⟨C, fun c hc => hc.1, ?_, ?_, ?_⟩
  · -- the points of `Z` lie in `X_c`
    intro z hz
    obtain ⟨c, hc, hzc⟩ := mem_iUnion₂.1 hz
    have hcL0 : c ∈ Lat (ellT G.T.L G.T.mT) (((2 * hZ + 1 : ℕ) : ℝ) * SequenceAverages.a0 G.T) := hs ▸ hc.1
    have hN : (0 : ℕ) < SequenceAverages.N0 G.T := Nat.pos_of_ne_zero (NeZero.ne _)
    have hper : ellT G.T.L G.T.mT = (SequenceAverages.N0 G.T : ℝ) * SequenceAverages.a0 G.T :=
      ellT_eq_N G.T.Lpos (SequenceAverages.N0_eq G.T)
    have hzc0 : z ∈ cell (((2 * hZ + 1 : ℕ) : ℝ) * SequenceAverages.a0 G.T) c := hs ▸ hzc
    rw [cell_eq_biUnion ha0 hN hper rfl hcL0] at hzc0
    obtain ⟨p, ⟨hpl, hpc⟩, hzp⟩ := mem_iUnion₂.1 hzc0
    have hp1 : p ∈ Lat (ellT G.T.L G.T.mT) (((1 : ℕ) : ℝ) * SequenceAverages.a0 G.T) := by simpa using hpl
    have hpe := ef_crd_of_lat G.T hp1
    have hpF := hF c hc (crd G.T 0 p) (by rw [hpe, hs]; exact hpc)
    exact mem_of_unit hCX hpF (by rw [hpe]; exact mem_cell.1 hzp)
  · -- the fine sites of `Z` lie in `X`
    intro y hy
    obtain ⟨c, hc, hyc⟩ := mem_iUnion₂.1 hy
    exact hXX (hF c hc y hyc)
  · ext y'
    constructor
    · intro hy'
      obtain ⟨c', hc'C, hyc'⟩ := mem_iUnion₂.1 hy'
      -- the centre and the site are images
      have hc'L0 : c' ∈ Lat (ellT G.T'.L G.T'.mT) (((2 * hZ + 1 : ℕ) : ℝ) * SequenceAverages.a0 G.T') :=
        hs' ▸ hC' hc'C
      have hc'e : G.T'.ef (crd G.T' 0 c') = c' := ef_crd_of_lat G.T' hc'L0
      have hpos' : 0 < piSide (S := G.T') a b := by rw [hs']; have := CoreLean.SequenceAverages.a0_pos G.T'; positivity
      have hc'X : crd G.T' 0 c' ∈ G.τ.map '' XcF := by
        rw [← hXX']
        refine Set.mem_preimage.2 ?_
        rw [hc'e]; exact hZ'X (mem_biUnion hc'C (hcc c' hpos'))
      obtain ⟨xc, hxcF, hxce⟩ := hc'X
      have hy'X : y' ∈ G.τ.map '' XcF := by
        rw [← hXX']; exact Set.mem_preimage.2 (hZ'X (mem_biUnion hc'C hyc'))
      obtain ⟨y, hyF, rfl⟩ := hy'X
      have hxcX : xc ∈ G.X := hXX hxcF
      have hyX : y ∈ G.X := hXX hyF
      have hcL : G.T.ef xc ∈ Lat (ellT G.T.L G.T.mT) (piSide (S := G.T) a b) := by
        rw [lat_iff_inLat, G.inLat_map_iff hab hab' hvd hxcX, hxce, ← lat_iff_inLat, hc'e]
        exact hC' hc'C
      have hcm : G.cellMap (G.T.ef xc) = c' := by
        unfold cellMap; rw [crd_ef0 (S := G.T) xc, hxce, hc'e]
      have hxcX' : crd G.T 0 (G.T.ef xc) ∈ G.X := by rw [crd_ef0 (S := G.T) xc]; exact hxcX
      refine ⟨y, mem_biUnion (show G.T.ef xc ∈ C from ⟨hcL, hxcX', by rw [hcm]; exact hc'C⟩) ?_, rfl⟩
      have h3 := (G.mem_cell_map hcL hxcX' hyX (piSide (S := G.T') a b)).1 (by rw [hcm]; exact hyc')
      rw [hss] at h3
      exact h3
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨c, hc, hyc⟩ := mem_iUnion₂.1 hy
      have hyX : y ∈ G.X := hXX (hF c hc y hyc)
      refine mem_biUnion hc.2.2 ?_
      refine (G.mem_cell_map hc.1 hc.2.1 hyX _).2 ?_
      rw [hss]; exact hyc

end WGrid

end GridMaps
end CoreLean
