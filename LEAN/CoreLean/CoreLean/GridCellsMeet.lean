module

public import CoreLean.XPlus
public import CoreLean.GridSupTFam
public import CoreLean.GridCellsPi
public import CoreLean.WilsonLoop.Lattice.PlaqIn

@[expose] public section

/-! # The cells which meet `X⁺(ω)` under a grid map (`cor:determinant-locality`, D2)

A closed cell of the side `s` about `c` meets the closed ball of the radius `ρ` about the centre of a cube of a walk if
and only if the two centres are at most `ρ + s/2` apart (`exists_near_both_iff`); so a cell meets `X⁺(ω)` if and only if
its centre is near the centre of a cube of the walk (`meet_iff`). A grid map preserves the distances from the centres of
the cubes to the points of `X` (`GridMap.dist_cubeC_map`), so that a cell whose centre lies in `X` meets `X⁺(ω)` if and
only if its image meets `X⁺(τω)` (`meet_map`).
* `meet_iff`, `WGrid.meet_map`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace GridMaps

open Lattices WalkFamilies WalkBridge SequenceAverages WalkLocal LatticePaths

section Gen

variable {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R} {ΩD : Set (Tor (ellT S.L S.mT))}
  {hD : GridDirichlet S hM hR ΩD} {RW : ℕ}

/-- **A cell meets `X⁺(ω)` iff its centre is near the centre of a cube of the walk.** -/
lemma meet_iff (n : ℕ) (ω : RWalk hD RW) {s : ℝ} (hs : 0 ≤ s) (c : Tor (ellT S.L S.mT)) :
    (∃ y ∈ Xplus n ω, y ∈ cell s c) ↔
      ∃ q ∈ ω.cubes, dist (cubeC hM hR (q := q.1)) c ≤ ((q.2 : ℝ) + 10) * sM S q.1.1 + sp S.L S.k n + s / 2 := by
  have hρ : ∀ q : Cube S hM hR × ℕ, 0 ≤ ((q.2 : ℝ) + 10) * sM S q.1.1 + sp S.L S.k n := fun q => by
    have h1 : 0 ≤ sM S q.1.1 := by
      unfold sM; exact mul_nonneg (Nat.cast_nonneg _) (Lattices.sp_pos (k := S.k) S.Lpos _).le
    have h2 := (Lattices.sp_pos (k := S.k) S.Lpos n).le
    positivity
  constructor
  · rintro ⟨y, hy, hyc⟩
    obtain ⟨q, hq, hyq⟩ := Set.mem_iUnion₂.1 hy
    refine ⟨q, hq, (exists_near_both_iff (hρ q) (by linarith) _ c).1 ⟨y, Metric.mem_closedBall.1 hyq, ?_⟩⟩
    exact Metric.mem_closedBall.1 hyc
  · rintro ⟨q, hq, hd⟩
    obtain ⟨y, h1, h2⟩ := (exists_near_both_iff (hρ q) (by linarith) _ c).2 hd
    exact ⟨y, Set.mem_iUnion₂.2 ⟨q, hq, Metric.mem_closedBall.2 h1⟩, Metric.mem_closedBall.2 h2⟩

end Gen

namespace WGrid

variable (G : WGrid)

/-- **A cell whose centre lies in `X` meets `X⁺(ω)` iff its image meets `X⁺(τω)`**, for a walk in `X` and its image
walk. -/
theorem meet_map {RW : ℕ} {ω : RWalk G.hD RW} {ω' : RWalk G.hD' RW} (h : WalkImage G.τ G.hk ω ω') (hX : ω.X ⊆ G.X)
    {m n' : ℕ} {c : Tor (ellT G.T.L G.T.mT)} (hc : c ∈ Lat (ellT G.T.L G.T.mT) (piSide (S := G.T) m n'))
    (hcX : crd G.T 0 c ∈ G.X) {s : ℝ} (hs : 0 ≤ s) :
    (∃ y ∈ Xplus n' ω', y ∈ cell s (G.cellMap c)) ↔ ∃ y ∈ Xplus n' ω, y ∈ cell s c := by
  rw [meet_iff n' ω' hs, meet_iff n' ω hs]
  have hcubes : ω'.cubes = ω.cubes.map fun q => (G.cm q.1, q.2) := h
  rw [hcubes]
  have key : ∀ q ∈ ω.cubes, dist (cubeC G.hM' G.hR' (q := G.cm q.1)) (G.cellMap c) =
      dist (cubeC G.hM G.hR (q := q.1)) c ∧ sM G.T' (G.cm q.1).1 = sM G.T q.1.1 ∧
      sp G.T'.L G.T'.k n' = sp G.T.L G.T.k n' := by
    intro q hq
    have hsub : enl q.1 (q.2 + 9) ⊆ G.X := fun x hx => hX (Set.mem_iUnion₂.2 ⟨q, hq, hx⟩)
    have hg : G.Good q.1 := ⟨(ω.mem q hq).1, (enl_mono q.1 (by omega)).trans hsub⟩
    have hlev := G.good_level hg
    have href := hg.2 (refSite_mem_enl q.1 9)
    have hci := hg.2 (ciSite_mem_enl q.1 9)
    have hd := G.τ.dist_cubeC_map (hM' := G.hM') (hR' := G.hR') G.hk G.hL rfl q.1 (by omega) href hci hcX
    refine ⟨?_, ?_, ?_⟩
    · rw [dist_comm, dist_comm (cubeC _ _)]
      unfold cellMap
      rw [hd, latPt_spec G.T hc]
    · show ((G.S'.L ^ G.mw : ℕ) : ℝ) * sp G.S'.L G.S'.k (G.cm q.1).1 = ((G.S.L ^ G.mw : ℕ) : ℝ) * sp G.S.L G.S.k q.1.1
      have hl : ((G.cm q.1).1 : ℕ) = q.1.1 := rfl
      rw [G.hL, G.hk, hl]
    · show sp G.S'.L G.S'.k n' = sp G.S.L G.S.k n'
      rw [G.hL, G.hk]
  constructor
  · rintro ⟨q', hq', hd⟩
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hq'
    obtain ⟨k1, k2, k3⟩ := key q hq
    refine ⟨q, hq, ?_⟩
    rw [k1, k2, k3] at hd
    exact hd
  · rintro ⟨q, hq, hd⟩
    obtain ⟨k1, k2, k3⟩ := key q hq
    refine ⟨(G.cm q.1, q.2), List.mem_map.2 ⟨q, hq, rfl⟩, ?_⟩
    show dist (cubeC G.hM' G.hR' (q := G.cm q.1)) (G.cellMap c) ≤
      ((q.2 : ℝ) + 10) * sM G.T' (G.cm q.1).1 + sp G.T'.L G.T'.k n' + s / 2
    rw [k1, k2, k3]
    exact hd

end WGrid

section Gen2

variable {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}

/-- The coordinate distance from the centre of a cube, in the offset from its site. -/
lemma abs_vma_le (q : Cube S hM hR) (x : Site (SequenceAverages.N0 S)) (μ : Fin 4) :
    |(((x μ - ciSite q μ).valMinAbs : ℤ) : ℝ) - 1 / 2| * eta S.L S.k ≤ dist (S.ef x) (cubeC hM hR (q := q)) := by
  rw [dist_eq_norm]
  refine le_trans (le_of_eq ?_) (norm_le_pi_norm (S.ef x - cubeC hM hR (q := q)) μ)
  rw [Pi.sub_apply, cubeC_eq, norm_site_sub_half, ← ciSite_apply]

/-- An offset `u` with `|u - 1/2|η ≤ D` and `2D/η + 1 < N` has `2|u| < N`. -/
lemma two_abs_lt_of {u : ℤ} {D η : ℝ} {N : ℕ} (hη : 0 < η) (h : |(u : ℝ) - 1 / 2| * η ≤ D)
    (hN : 2 * (D / η) + 1 < N) : 2 * |u| < (N : ℤ) := by
  have h1 : |(u : ℝ) - 1 / 2| ≤ D / η := (le_div_iff₀ hη).2 h
  have h2 : |(u : ℝ)| ≤ |(u : ℝ) - 1 / 2| + 1 / 2 := by
    have := abs_sub_abs_le_abs_sub (u : ℝ) (1 / 2)
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at this
    linarith
  have h3 : 2 * |(u : ℝ)| < N := by linarith
  exact_mod_cast h3

/-- **A cell is contained in the cell of a second lattice point iff the two are the same.** -/
lemma not_cell_sub_iff {m n : ℕ} (hmn : m + n ≤ S.mT + S.k) {c kc : Tor (ellT S.L S.mT)}
    (hc : c ∈ Lat (ellT S.L S.mT) (piSide (S := S) m n)) (hkc : kc ∈ Lat (ellT S.L S.mT) (piSide (S := S) m n)) :
    ¬ cell (piSide (S := S) m n) c ⊆ cell (piSide (S := S) m n) kc ↔ c ≠ kc := by
  constructor
  · rintro h rfl
    exact h subset_rfl
  · intro hne hsub
    have hself : S.ef (crd S 0 c) ∈ cell (piSide (S := S) m n) c := by
      rw [latPt_spec S hc, mem_cell, sub_self, norm_zero]
      exact (div_pos (piSide_pos m n) two_pos).le
    exact hne (cell_unique hmn hc hkc hself (hsub hself))

/-- A lattice point is the point at the offset of its fine site from the site of a cube. -/
lemma eq_ef_ofs {m n : ℕ} {c : Tor (ellT S.L S.mT)} (hc : c ∈ Lat (ellT S.L S.mT) (piSide (S := S) m n))
    (y : Site (SequenceAverages.N0 S)) :
    c = S.ef (ofs y fun i => (crd S 0 c i - y i).valMinAbs) :=
  (latPt_spec S hc).symm.trans (congrArg S.ef (ofs_vma _ _))

end Gen2

/-- `IsMul d` through the value. -/
lemma isMul_iff_dvd {N d : ℕ} [NeZero N] (hd : d ∣ N) (x : ZMod N) :
    Blocks.IsMul d x ↔ (d : ℤ) ∣ (x.val : ℤ) :=
  ⟨fun h => Int.natCast_dvd_natCast.2 (dvd_val_of_isMul hd h), isMul_of_dvd_val⟩

lemma val_add_intCast_modEq {N d : ℕ} [NeZero N] (hd : d ∣ N) (a : ZMod N) (u : ℤ) :
    ((a + (u : ZMod N)).val : ℤ) ≡ (a.val : ℤ) + u [ZMOD d] := by
  have e : a + (u : ZMod N) = (((a.val : ℤ) + u : ℤ) : ZMod N) := by push_cast; simp
  rw [e, ZMod.val_intCast]
  exact Int.emod_emod_of_dvd _ (Int.natCast_dvd_natCast.2 hd)

namespace WGrid

variable (G : WGrid)

/-- A cube of a walk in `X` is good. -/
lemma good_of_mem {RW : ℕ} {ω : RWalk G.hD RW} (hX : ω.X ⊆ G.X) {q : Cube G.T G.hM G.hR × ℕ} (hq : q ∈ ω.cubes) :
    G.Good q.1 :=
  ⟨(ω.mem q hq).1, (enl_mono q.1 (by omega)).trans fun x hx => hX (Set.mem_iUnion₂.2 ⟨q, hq, hx⟩)⟩

/-- **The distance from the centre of a cube to the point at the offset `u` from its site** is that for the image
cube. -/
lemma dist_ofs_cubeC (q : Cube G.T G.hM G.hR) (u : Fin 4 → ℤ) (hu : ∀ i, 2 * |u i| < (SequenceAverages.N0 G.T : ℤ))
    (hu' : ∀ i, 2 * |u i| < (SequenceAverages.N0 G.T' : ℤ)) :
    dist (G.T'.ef (ofs (ciSite (G.cm q)) (u ∘ G.τ.σ.symm))) (cubeC G.hM' G.hR' (q := G.cm q)) =
      dist (G.T.ef (ofs (ciSite q) u)) (cubeC G.hM G.hR (q := q)) := by
  have he : eta G.T'.L G.T'.k = eta G.T.L G.T.k := by
    show eta G.S'.L G.S'.k = eta G.S.L G.S.k
    rw [G.hL, G.hk]
  rw [dist_eq_norm, dist_eq_norm]
  refine norm_eq_of_coord G.τ.σ fun μ => ?_
  rw [Pi.sub_apply, Pi.sub_apply, cubeC_eq, cubeC_eq, norm_site_sub_half, norm_site_sub_half, ← ciSite_apply,
    ← ciSite_apply, vma_ofs_sub _ (u ∘ G.τ.σ.symm) (fun i => hu' _) (G.τ.σ μ), vma_ofs_sub _ u hu μ, he,
    Function.comp_apply, Equiv.symm_apply_apply]

/-- **The point at the offset `u` from the site of a good cube is a cell centre iff that from the image cube is.** -/
lemma ofs_lat_iff {m n' : ℕ} (hv : G.τ.isId = false → ∀ μ, ((G.S.L ^ (m + n') : ℕ) : ℤ) ∣ G.τ.v μ)
    (hdN : G.S.L ^ (m + n') ∣ SequenceAverages.N0 G.T) (hdN' : G.S.L ^ (m + n') ∣ SequenceAverages.N0 G.T')
    {q : Cube G.T G.hM G.hR} (hg : G.Good q) (u : Fin 4 → ℤ) :
    G.T'.ef (ofs (ciSite (G.cm q)) (u ∘ G.τ.σ.symm)) ∈ Lat (ellT G.T'.L G.T'.mT) (piSide (S := G.T') m n') ↔
      G.T.ef (ofs (ciSite q) u) ∈ Lat (ellT G.T.L G.T.mT) (piSide (S := G.T) m n') := by
  have hlev := G.good_level hg
  have href := hg.2 (refSite_mem_enl q 9)
  have hci := hg.2 (ciSite_mem_enl q 9)
  have hcc := G.τ.ciSite_cubeMap (hM' := G.hM') (hR' := G.hR') G.hk G.hL rfl q (by omega) href hci
  have key : ∀ μ, Blocks.IsMul (G.S.L ^ (m + n')) (ofs (ciSite (G.cm q)) (u ∘ G.τ.σ.symm) (G.τ.σ μ)) ↔
      Blocks.IsMul (G.S.L ^ (m + n')) (ofs (ciSite q) u μ) := by
    intro μ
    have e : ofs (ciSite (G.cm q)) (u ∘ G.τ.σ.symm) (G.τ.σ μ) = ciSite (G.cm q) (G.τ.σ μ) + ((u μ : ℤ) : ZMod _) := by
      show ciSite (G.cm q) (G.τ.σ μ) + ((u (G.τ.σ.symm (G.τ.σ μ)) : ℤ) : ZMod _) = _
      rw [Equiv.symm_apply_apply]
    rw [e, isMul_iff_dvd hdN', isMul_iff_dvd hdN]
    have h1 := val_add_intCast_modEq hdN' (ciSite (G.cm q) (G.τ.σ μ)) (u μ)
    have h2 := val_add_intCast_modEq hdN (ciSite q μ) (u μ)
    have h3 := G.τ.val_modEq' hv hdN hdN' hci μ
    rw [← hcc] at h3
    exact Int.ModEq.dvd_iff (h1.trans ((h3.add_right _).trans h2.symm))
  have hL' : G.T'.L = G.S.L := G.hL
  constructor
  · intro h
    have hin := inLat_of_mem_lat G.T' h
    refine mem_lat_of_inLat G.T fun μ => (key μ).1 ?_
    have := hin (G.τ.σ μ)
    rw [hL'] at this
    exact this
  · intro h
    have hin := inLat_of_mem_lat G.T h
    refine mem_lat_of_inLat G.T' fun μ' => ?_
    obtain ⟨μ, rfl⟩ := G.τ.σ.surjective μ'
    rw [hL']
    exact (key μ).2 (hin μ)

/-- **A cell centre in `X` is at the offset `u` from the site of a good cube iff its image is at the offset `u` from
the site of the image cube.** -/
lemma cellMap_eq_ofs_iff {m n' : ℕ} {q : Cube G.T G.hM G.hR} (hg : G.Good q) {c₀ : Tor (ellT G.T.L G.T.mT)}
    (hc₀ : c₀ ∈ Lat (ellT G.T.L G.T.mT) (piSide (S := G.T) m n')) (hc₀X : crd G.T 0 c₀ ∈ G.X) (u : Fin 4 → ℤ)
    (hu : ∀ i, 2 * |u i| < (SequenceAverages.N0 G.T : ℤ)) (hu' : ∀ i, 2 * |u i| < (SequenceAverages.N0 G.T' : ℤ)) :
    G.cellMap c₀ = G.T'.ef (ofs (ciSite (G.cm q)) (u ∘ G.τ.σ.symm)) ↔ c₀ = G.T.ef (ofs (ciSite q) u) := by
  have hlev := G.good_level hg
  have href := hg.2 (refSite_mem_enl q 9)
  have hci := hg.2 (ciSite_mem_enl q 9)
  have hcc := G.τ.ciSite_cubeMap (hM' := G.hM') (hR' := G.hR') G.hk G.hL rfl q (by omega) href hci
  rw [hcc]
  constructor
  · intro h
    have h1 := ef_inj h
    have h2 : (fun i => (crd G.T 0 c₀ i - ciSite q i).valMinAbs) = u := by
      funext i
      rw [← G.τ.valMinAbs_sub hc₀X hci i, h1]
      exact (vma_ofs_sub _ (u ∘ G.τ.σ.symm) (fun i => hu' _) (G.τ.σ i)).trans (congrArg u (G.τ.σ.symm_apply_apply i))
    calc c₀ = G.T.ef (crd G.T 0 c₀) := (latPt_spec G.T hc₀).symm
      _ = G.T.ef (ofs (ciSite q) u) := by rw [← h2]; exact congrArg G.T.ef (ofs_vma _ _)
  · intro h
    have hx : crd G.T 0 c₀ = ofs (ciSite q) u := by rw [h, crd_ef0]
    have hxX : ofs (ciSite q) u ∈ G.X := hx ▸ hc₀X
    show G.T'.ef (G.τ.map (crd G.T 0 c₀)) = _
    rw [hx, G.τ.map_ofs hci hxX hu hu']

end WGrid

namespace WGrid

variable (G : WGrid)

/-- **The cells of `σ₀` which meet `X⁺(ω)` lie in a set `A` of cell centres in `X` iff the cells which meet `X⁺(τω)`
lie in its image**, for a walk in `X` and its image walk, the cell `k` and its image excluded. A cell may meet `X⁺(ω)`
along a face only; it is identified by its offset from the site of the cube whose ball it meets, which the grid map
keeps. -/
theorem cellsP_sub_iff {RW : ℕ} {ω : RWalk G.hD RW} {ω' : RWalk G.hD' RW} (h : WalkImage G.τ G.hk ω ω')
    (hX : ω.X ⊆ G.X) {m n' : ℕ} (hmn : m + n' ≤ G.T.mT + G.T.k) (hmn' : m + n' ≤ G.T'.mT + G.T'.k)
    (hv : G.τ.isId = false → ∀ μ, ((G.S.L ^ (m + n') : ℕ) : ℤ) ∣ G.τ.v μ)
    (hdN : G.S.L ^ (m + n') ∣ SequenceAverages.N0 G.T) (hdN' : G.S.L ^ (m + n') ∣ SequenceAverages.N0 G.T')
    {kc : Tor (ellT G.T.L G.T.mT)} (hkc : kc ∈ Lat (ellT G.T.L G.T.mT) (piSide (S := G.T) m n'))
    (hkX : crd G.T 0 kc ∈ G.X)
    (hsm : ∀ q ∈ ω.cubes, 2 * ((((q.2 : ℝ) + 10) * sM G.T q.1.1 + sp G.T.L G.T.k n' +
        piSide (S := G.T) m n' / 2) / eta G.T.L G.T.k) + 1 < (SequenceAverages.N0 G.T : ℝ) ∧
      2 * ((((q.2 : ℝ) + 10) * sM G.T q.1.1 + sp G.T.L G.T.k n' +
        piSide (S := G.T) m n' / 2) / eta G.T.L G.T.k) + 1 < (SequenceAverages.N0 G.T' : ℝ))
    (A : Set (Tor (ellT G.T.L G.T.mT)))
    (hA : ∀ c ∈ A, c ∈ Lat (ellT G.T.L G.T.mT) (piSide (S := G.T) m n') ∧ crd G.T 0 c ∈ G.X) :
    (↑(cellsP hmn (cell (piSide (S := G.T) m n') kc) ω) ⊆ A) ↔
      (↑(cellsP hmn' (cell (piSide (S := G.T') m n') (G.cellMap kc)) ω') ⊆ G.cellMap '' A) := by
  have hcubes : ω'.cubes = ω.cubes.map fun q => (G.cm q.1, q.2) := h
  have hps : piSide (S := G.T') m n' = piSide (S := G.T) m n' := by
    rw [WalkFamilies.piSide_eq, WalkFamilies.piSide_eq]
    show ((G.S'.L ^ (m + n') : ℕ) : ℝ) * eta G.S'.L G.S'.k = ((G.S.L ^ (m + n') : ℕ) : ℝ) * eta G.S.L G.S.k
    rw [G.hL, G.hk]
  have he : eta G.T'.L G.T'.k = eta G.T.L G.T.k := by
    show eta G.S'.L G.S'.k = eta G.S.L G.S.k
    rw [G.hL, G.hk]
  have hspn : sp G.T'.L G.T'.k n' = sp G.T.L G.T.k n' := by
    show sp G.S'.L G.S'.k n' = sp G.S.L G.S.k n'
    rw [G.hL, G.hk]
  have hsM : ∀ q : Cube G.T G.hM G.hR, sM G.T' (G.cm q).1 = sM G.T q.1 := fun q => by
    show ((G.S'.L ^ G.mw : ℕ) : ℝ) * sp G.S'.L G.S'.k (G.cm q).1 = ((G.S.L ^ G.mw : ℕ) : ℝ) * sp G.S.L G.S.k q.1
    have hl : ((G.cm q).1 : ℕ) = q.1 := rfl
    rw [G.hL, G.hk, hl]
  have hη : 0 < eta G.T.L G.T.k := eta_pos (k := G.T.k) G.T.Lpos
  have hkc' := G.cellMap_lat hv hdN hdN' hkc hkX
  -- the offsets of a cell which meets the ball of a cube of the walk are small in both tori
  have hsmall : ∀ q ∈ ω.cubes, ∀ u : Fin 4 → ℤ, (∀ i, |((u i : ℤ) : ℝ) - 1 / 2| * eta G.T.L G.T.k ≤
      ((q.2 : ℝ) + 10) * sM G.T q.1.1 + sp G.T.L G.T.k n' + piSide (S := G.T) m n' / 2) →
      (∀ i, 2 * |u i| < (SequenceAverages.N0 G.T : ℤ)) ∧ (∀ i, 2 * |u i| < (SequenceAverages.N0 G.T' : ℤ)) :=
    fun q hq u hu => ⟨fun i => two_abs_lt_of hη (hu i) (hsm q hq).1, fun i => two_abs_lt_of hη (hu i) (hsm q hq).2⟩
  constructor
  · intro hsub c' hc'
    obtain ⟨⟨hc'L, hc'k⟩, hmeet⟩ := mem_cellsP.1 hc'
    obtain ⟨q', hq', hd⟩ := (meet_iff n' ω' (piSide_pos m n').le c').1 hmeet
    rw [hcubes] at hq'
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hq'
    have hg := G.good_of_mem hX hq
    dsimp only at hd
    rw [hsM q.1, hspn, hps] at hd
    obtain ⟨u, hu_def⟩ : ∃ u : Fin 4 → ℤ, u = fun i => (crd G.T' 0 c' (G.τ.σ i) - ciSite (G.cm q.1) (G.τ.σ i)).valMinAbs := ⟨_, rfl⟩
    have hc'eq : c' = G.T'.ef (ofs (ciSite (G.cm q.1)) (u ∘ G.τ.σ.symm)) := by
      refine (eq_ef_ofs hc'L (ciSite (G.cm q.1))).trans (congrArg (fun w => G.T'.ef (ofs (ciSite (G.cm q.1)) w)) ?_)
      funext i
      rw [hu_def, Function.comp_apply, Equiv.apply_symm_apply]
    have hbd : ∀ i, |((u i : ℤ) : ℝ) - 1 / 2| * eta G.T.L G.T.k ≤
        ((q.2 : ℝ) + 10) * sM G.T q.1.1 + sp G.T.L G.T.k n' + piSide (S := G.T) m n' / 2 := fun i => by
      have h1 := abs_vma_le (G.cm q.1) (crd G.T' 0 c') (G.τ.σ i)
      rw [he, latPt_spec G.T' hc'L, dist_comm] at h1
      rw [hu_def]
      exact h1.trans hd
    obtain ⟨hu, hu'⟩ := hsmall q hq u hbd
    have hcL := (G.ofs_lat_iff hv hdN hdN' hg u).1 (hc'eq ▸ hc'L)
    have hcd : dist (cubeC G.hM G.hR (q := q.1)) (G.T.ef (ofs (ciSite q.1) u)) =
        dist (cubeC G.hM' G.hR' (q := G.cm q.1)) c' := by
      rw [dist_comm, ← G.dist_ofs_cubeC q.1 u hu hu', dist_comm, ← hc'eq]
    have hcmeet : ∃ y ∈ Xplus n' ω, y ∈ cell (piSide (S := G.T) m n') (G.T.ef (ofs (ciSite q.1) u)) :=
      (meet_iff n' ω (piSide_pos m n').le _).2 ⟨q, hq, by rw [hcd]; exact hd⟩
    by_cases hck : G.T.ef (ofs (ciSite q.1) u) = kc
    · exfalso
      have e := (G.cellMap_eq_ofs_iff hg hkc hkX u hu hu').2 hck.symm
      rw [e, ← hc'eq] at hc'k
      exact hc'k subset_rfl
    · have hcP : G.T.ef (ofs (ciSite q.1) u) ∈ cellsP hmn (cell (piSide (S := G.T) m n') kc) ω :=
        mem_cellsP.2 ⟨⟨hcL, (not_cell_sub_iff hmn hcL hkc).2 hck⟩, hcmeet⟩
      have hcA := hsub hcP
      obtain ⟨hcAL, hcAX⟩ := hA _ hcA
      exact ⟨_, hcA, ((G.cellMap_eq_ofs_iff hg hcAL hcAX u hu hu').2 rfl).trans hc'eq.symm⟩
  · intro hsub c hc
    obtain ⟨⟨hcL, hck⟩, hmeet⟩ := mem_cellsP.1 hc
    obtain ⟨q, hq, hd⟩ := (meet_iff n' ω (piSide_pos m n').le c).1 hmeet
    have hg := G.good_of_mem hX hq
    set u : Fin 4 → ℤ := fun i => (crd G.T 0 c i - ciSite q.1 i).valMinAbs with hu_def
    have hceq : c = G.T.ef (ofs (ciSite q.1) u) := eq_ef_ofs hcL _
    have hbd : ∀ i, |((u i : ℤ) : ℝ) - 1 / 2| * eta G.T.L G.T.k ≤
        ((q.2 : ℝ) + 10) * sM G.T q.1.1 + sp G.T.L G.T.k n' + piSide (S := G.T) m n' / 2 := fun i => by
      have h1 := abs_vma_le q.1 (crd G.T 0 c) i
      rw [latPt_spec G.T hcL, dist_comm] at h1
      exact h1.trans hd
    obtain ⟨hu, hu'⟩ := hsmall q hq u hbd
    have hc'L := (G.ofs_lat_iff hv hdN hdN' hg u).2 (hceq ▸ hcL)
    have hq' : (G.cm q.1, q.2) ∈ ω'.cubes := by rw [hcubes]; exact List.mem_map.2 ⟨q, hq, rfl⟩
    have hc'meet : ∃ y ∈ Xplus n' ω', y ∈ cell (piSide (S := G.T') m n')
        (G.T'.ef (ofs (ciSite (G.cm q.1)) (u ∘ G.τ.σ.symm))) := by
      refine (meet_iff n' ω' (piSide_pos m n').le _).2 ⟨_, hq', ?_⟩
      dsimp only
      rw [hsM q.1, hspn, hps, dist_comm, G.dist_ofs_cubeC q.1 u hu hu', dist_comm, ← hceq]
      exact hd
    have hc'k : G.T'.ef (ofs (ciSite (G.cm q.1)) (u ∘ G.τ.σ.symm)) ≠ G.cellMap kc := by
      intro heq
      have e := (G.cellMap_eq_ofs_iff hg hkc hkX u hu hu').1 heq.symm
      rw [← hceq] at e
      rw [e] at hck
      exact hck subset_rfl
    have hc'P : G.T'.ef (ofs (ciSite (G.cm q.1)) (u ∘ G.τ.σ.symm)) ∈ cellsP hmn' (cell (piSide (S := G.T') m n') (G.cellMap kc)) ω' :=
      mem_cellsP.2 ⟨⟨hc'L, (not_cell_sub_iff hmn' hc'L hkc').2 hc'k⟩, hc'meet⟩
    obtain ⟨c₀, hc₀A, hc₀eq⟩ := hsub hc'P
    obtain ⟨hc₀L, hc₀X⟩ := hA c₀ hc₀A
    have e := (G.cellMap_eq_ofs_iff hg hc₀L hc₀X u hu hu').1 hc₀eq
    rw [hceq, ← e]
    exact hc₀A

end WGrid

end GridMaps
end CoreLean
