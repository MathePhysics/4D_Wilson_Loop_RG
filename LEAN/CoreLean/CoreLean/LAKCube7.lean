module

public import CoreLean.LAKCube6

@[expose] public section

/-! # The map of the contributing terms of `𝖪_□` is injective

BALABAN_CORE.tex, proof of `prop:localised-action`(ii): two contributing terms with the same image are equal. For terms
of the first kind the domains are unions of cells of `π_j` with good centres (`cube_triple_data`), so equal images give equal
domains (`domMap_inj`) and equal base points (`cellMap_inj_good`); for action terms the base sites lie in `X̂`
(`cube_pair_data`), on which `τ` is injective (`termMap_injOn`).
* `cube_triple_data`, `cube_pair_data`, `termMap_injOn`. -/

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
  {Y : Finset (Tor (ellT G.T.L G.T.mT))} (hR : YRegion G Y) (k : Fin 4 → Fin (stepQ G.S G.n))
  (hk : IsGood G.S G.n k) (hsub : hatCells G.S G.n G.mw G.hmw G.hC hab (cube0 G.S G.n k) ⊆ Y)
  (OD : OldTermData G.S G.n) (OD' : OldTermData G.S' G.n) (hNt : OD'.Nt = OD.Nt)

include hmM hvd hdN hdN' h10 h10' hab hab' hR hsub hNt in
/-- **The domain of a contributing term of the first kind is a union of cells of `π_j` with centres in `X̂`, and its
base point is a good cell.** -/
theorem cube_triple_data {j : ℕ} {X : Set (Tor (ellT G.T.L G.T.mT))} {z : Tor (ellT G.T.L G.T.mT)}
    (hτ : KCond OD (Fin.last G.n) ⟨k, hk⟩ (OldTerm.triple (S := G.S) j X z)) :
    1 ≤ j ∧ j ≤ G.n ∧ ∃ C : Set (Tor (ellT G.T.L G.T.mT)), C ⊆ Lat (ellT G.T.L G.T.mT) (piSide (S := G.T) G.S.mM j) ∧
      X = (⋃ c ∈ C, cell (piSide (S := G.T) G.S.mM j) c) ∧ (∀ c ∈ C, crd G.T 0 c ∈ G.X) ∧ GoodCell (G := G) z := by
  have hmk : G.n ≤ G.S.k := by have := G.hjk; omega
  have hs := stepSide_pos G.S G.n
  have hsm := cube_hsm11 (G := G) h10
  have hsm' := cube_hsm11' (G := G) hmM h10'
  have hset0 : X ⊆ cube0 G.S G.n k := fun x hx =>
    near_cube0 G.S hmk k ((set_near_corner G.S OD k hk hτ x hx).trans (by linarith only [hs]))
  have hMem := hτ.1
  obtain ⟨hj1, hjn, hzZs, hloc, hzX, -⟩ := hMem
  obtain ⟨C₀, hCL₀, hXC₀, -⟩ := hloc
  set C : Set (Tor (ellT G.T.L G.T.mT)) := C₀ with hCdef
  have hCL : C ⊆ Lat (ellT G.T.L G.T.mT) (piSide (S := G.T) G.S.mM j) := hCL₀
  have hXC : X = ⋃ c ∈ C, cell (piSide (S := G.T) G.S.mM j) c := hXC₀
  have hhat := (hatCells_mono G.S G.n G.mw G.hmw G.hC hab hset0).trans hsub
  obtain ⟨-, -, -, hdeep⟩ := triple_facts hmM hvd hdN hdN' hsm hsm' hab hab' hR.lat hR.deep hR.marg hR.marg'
    hR.half hR.half' OD OD' hNt hτ.1 hhat
  have hX0 : ∀ x : Site (SequenceAverages.N0 G.T), G.T.ef x ∈ X → x ∈ G.X := fun x hx => by
    have := hdeep x hx 0 fun ν => by rw [Pi.zero_apply, abs_zero]; positivity
    rwa [GridMaps.ofs_zero] at this
  refine ⟨hj1, hjn, C, hCL, hXC, fun c hc => hX0 _ ?_, ?_⟩
  · rw [latPt_spec G.T (hCL hc), hXC]
    refine Set.mem_iUnion₂.2 ⟨c, hc, ?_⟩
    rw [mem_cell, sub_self, norm_zero]
    exact (div_pos (piSide_pos _ _) two_pos).le
  · have hzT : z ∈ G.T.TL j := (OD.Zs_sub j hzZs).1
    have hzL : z ∈ Lat (ellT G.T.L G.T.mT) (piSide (S := G.T) 0 j) := by
      rw [lat_piSide_eq, zero_add]; exact hzT
    have hz0 := latPt_spec G.T hzL
    refine ⟨hz0, hX0 _ ?_⟩
    rw [hz0]; exact hzX

include hmM hvd hdN hdN' h10 h10' hab hab' hR hsub hNt in
/-- **The base site of a contributing action term lies in `X̂`.** -/
theorem cube_pair_data {j : ℕ} {z : Site (SequenceAverages.N0 G.T)}
    (hτ : KCond OD (Fin.last G.n) ⟨k, hk⟩ (OldTerm.pair (S := G.S) j z)) : z ∈ G.X := by
  have hsm := cube_hsm11 (G := G) h10
  have hsm' := cube_hsm11' (G := G) hmM h10'
  have hP0 : (0 : ℤ) ≤ ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ) := Int.natCast_nonneg _
  -- the box contains the cell of `z`, whose box lies in `X̂` (`KCond_pair` through `cube0`)
  have hmk : G.n ≤ G.S.k := by have := G.hjk; omega
  have hs := stepSide_pos G.S G.n
  have hzc : G.S.ef z ∈ (OldTerm.pair (S := G.S) j z).set := by
    show G.S.ef z ∈ cell (2 * sp G.S.L G.S.k j) (G.S.ef z)
    have hsp0 : 0 < sp G.S.L G.S.k j := by
      have e := WalkFamilies.sp_eq_a0 (S := G.S) j
      rw [e]; exact mul_pos (pow_pos (by exact_mod_cast G.S.Lpos) _) (CoreLean.SequenceAverages.a0_pos G.S)
    exact mem_cell.2 (by rw [sub_self, norm_zero]; linarith only [hsp0])
  have hz0 : G.T.ef z ∈ cube0 G.S G.n k :=
    near_cube0 G.S hmk k ((set_near_corner G.S OD k hk hτ _ hzc).trans (by linarith only [hs]))
  have := deep_of_hat hab hR hsub hz0 0 fun ν => by rw [Pi.zero_apply, abs_zero]; positivity
  rwa [GridMaps.ofs_zero] at this

include hmM hvd hdN hdN' h10 h10' hab hab' hR hsub hNt in
/-- **The map of the terms is injective on the contributing terms** (see the module documentation). -/
theorem termMap_injOn {τ₁ τ₂ : OldTerm G.S} (h₁ : KCond OD (Fin.last G.n) ⟨k, hk⟩ τ₁)
    (h₂ : KCond OD (Fin.last G.n) ⟨k, hk⟩ τ₂) (e : G.termMap τ₁ = G.termMap τ₂) : τ₁ = τ₂ := by
  rcases τ₁ with ⟨j₁, X₁, z₁⟩ | ⟨j₁, z₁⟩ <;> rcases τ₂ with ⟨j₂, X₂, z₂⟩ | ⟨j₂, z₂⟩
  · simp only [termMap] at e
    obtain ⟨hj, hX, hz⟩ := OldTerm.triple.inj e
    subst hj
    obtain ⟨-, hjn, C₁, hC₁, hXC₁, hg₁, hz₁⟩ :=
      cube_triple_data hmM hvd hdN hdN' h10 h10' hab hab' hR k hk hsub OD OD' hNt h₁
    obtain ⟨-, -, C₂, hC₂, hXC₂, hg₂, hz₂⟩ :=
      cube_triple_data hmM hvd hdN hdN' h10 h10' hab hab' hR k hk hsub OD OD' hNt h₂
    have hd := (pow_scale_le_n (G := G) hjn).1
    have hXX : (⋃ c ∈ C₁, cell (piSide (S := G.T) G.S.mM j₁) c) = ⋃ c ∈ C₂, cell (piSide (S := G.T) G.S.mM j₁) c := by
      refine domMap_inj (fun h μ => (Int.natCast_dvd_natCast.2 hd).trans (hvd h μ)) (hd.trans hdN) (hd.trans hdN')
        (by omega) (by omega) hC₁ hg₁ hC₂ hg₂ ?_
      rw [← hXC₁, ← hXC₂]; exact hX
    have hzz := cellMap_inj_good hz₁ hz₂ hz
    rw [hXC₁, hXC₂, hXX, hzz]
  · simp [termMap] at e
  · simp [termMap] at e
  · simp only [termMap] at e
    obtain ⟨hj, hz⟩ := OldTerm.pair.inj e
    subst hj
    have hz₁ := cube_pair_data hmM hvd hdN hdN' h10 h10' hab hab' hR k hk hsub OD OD' hNt h₁
    have hz₂ := cube_pair_data hmM hvd hdN hdN' h10 h10' hab hab' hR k hk hsub OD OD' hNt h₂
    rw [G.τ.injOn hz₁ hz₂ hz]

end WGrid
end GridMaps
end CoreLean
