module

public import CoreLean.GridSupTFam
public import Mathlib.Analysis.CStarAlgebra.Unitary.Connected
public import Mathlib.MeasureTheory.Measure.Complex
public import Mathlib.MeasureTheory.VectorMeasure.WithDensity

@[expose] public section

/-! # Linked walks under grid maps

`GridMap.linked_iff'`: linked walks have linked images, and conversely, where `τ` carries the points of `𝐁` and the
enlarged last cube of the image lies in `τ(X)` (in place of the size of the torus in `GridMap.linked_iff`).
`WGrid.linked_corr`: for the walks of the walk sequences in `X` and their images in `τ(X)`. -/

noncomputable section

namespace CoreLean
namespace GridMaps

open Lattices WalkFamilies WalkBridge PartitionUnity WalkLocal SmallFieldBlocks

variable {N n : ℕ} {T T' : SeqDom} {hM : 12 ≤ T.L ^ T.mM} {hR : 12 * T.L ≤ T.R} {hM' : 12 ≤ T'.L ^ T'.mM}
  {hR' : 12 * T'.L ≤ T'.R} {X : Set (Site (SequenceAverages.N0 T))}
  {ΩD : Set (Tor (ellT T.L T.mT))} {ΩD' : Set (Tor (ellT T'.L T'.mT))} {RW : ℕ}
  {hD : GridDirichlet T hM hR ΩD} {hD' : GridDirichlet T' hM' hR' ΩD'}

/-- **A site of `X` is the centre of its block of the side `L^j` if and only if its image is**: the two centres are
the site and its image moved by the same vector, since `τ` keeps the residues modulo `L^j` (no centre need lie in
`X`). -/
theorem GridMap.cen_fix_iff {S S' : SeqDom} {n : ℕ} {X : Set (Site (SequenceAverages.N0 S))} (τ : GridMap S S' n X)
    {j : ℕ} (hjM : S.L ^ j ∣ S.L ^ (S.mM + n + 1)) (hjN : S.L ^ j ∣ SequenceAverages.N0 S)
    (hjN' : S.L ^ j ∣ SequenceAverages.N0 S')
    (hh : 2 * (Blocks.half S.L j : ℤ) < (SequenceAverages.N0 S : ℤ))
    (hh' : 2 * (Blocks.half S.L j : ℤ) < (SequenceAverages.N0 S' : ℤ))
    (hodd : 2 * Blocks.half S.L j + 1 = S.L ^ j) {x : Site (SequenceAverages.N0 S)} (hx : x ∈ X) :
    Blocks.cen S.L j x = x ↔ Blocks.cen S.L j (τ.map x) = τ.map x := by
  -- the common offset of the two centres, coordinate by coordinate
  have key : ∀ μ, ∃ t : ℤ, -(Blocks.half S.L j : ℤ) ≤ t ∧ t ≤ (Blocks.half S.L j : ℤ) ∧
      Blocks.cen S.L j x μ = x μ + (t : ZMod (SequenceAverages.N0 S)) ∧
      Blocks.cen S.L j (τ.map x) (τ.σ μ) = τ.map x (τ.σ μ) + (t : ZMod (SequenceAverages.N0 S')) := by
    intro μ
    have hmod := τ.val_modEq hjM hjN hjN' hx μ
    have hr : ((τ.map x (τ.σ μ)).val + Blocks.half S.L j) % S.L ^ j = ((x μ).val + Blocks.half S.L j) % S.L ^ j := by
      have h1 : (((τ.map x (τ.σ μ)).val + Blocks.half S.L j : ℕ) : ℤ) ≡ (((x μ).val + Blocks.half S.L j : ℕ) : ℤ)
          [ZMOD (S.L ^ j : ℕ)] := by
        push_cast
        exact Int.ModEq.add_right _ hmod
      exact Int.natCast_modEq_iff.1 h1
    obtain ⟨r, hrd⟩ : ∃ r, r = ((x μ).val + Blocks.half S.L j) % S.L ^ j := ⟨_, rfl⟩
    have hrlt : r < S.L ^ j := by rw [hrd]; exact Nat.mod_lt _ (by rw [← hodd]; omega)
    have hr2 : r ≤ 2 * Blocks.half S.L j := by rw [← hodd] at hrlt; omega
    obtain ⟨t, htd⟩ : ∃ t : ℤ, t = (Blocks.half S.L j : ℤ) - (r : ℤ) := ⟨_, rfl⟩
    refine ⟨t, by rw [htd]; omega, by rw [htd]; omega, ?_, ?_⟩
    · show Blocks.cen1 S.L j (x μ) = _
      rw [cen1_eq_add, ← hrd, htd]
      push_cast
      ring
    · show Blocks.cen1 S.L j (τ.map x (τ.σ μ)) = _
      rw [cen1_eq_add, hr, ← hrd, htd]
      push_cast
      ring
  -- an offset of the size at most `h_j` vanishes in a torus of the side more than `2h_j`
  have hz : ∀ (m : ℕ) (t : ℤ), 2 * (Blocks.half S.L j : ℤ) < (m : ℤ) → -(Blocks.half S.L j : ℤ) ≤ t →
      t ≤ (Blocks.half S.L j : ℤ) → (t : ZMod m) = 0 → t = 0 := fun m t hm h1 h2 h0 => by
    have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd t m).1 h0
    exact Int.eq_zero_of_abs_lt_dvd hd (abs_lt.2 ⟨by omega, by omega⟩)
  constructor
  · intro h
    funext μ'
    obtain ⟨μ, rfl⟩ := τ.σ.surjective μ'
    obtain ⟨t, ht1, ht2, h1, h2⟩ := key μ
    have h0 : (t : ZMod (SequenceAverages.N0 S)) = 0 := by
      have := congrFun h μ
      rw [h1] at this
      linear_combination this
    rw [h2, hz _ t hh ht1 ht2 h0, Int.cast_zero, add_zero]
  · intro h
    funext μ
    obtain ⟨t, ht1, ht2, h1, h2⟩ := key μ
    have h0 : (t : ZMod (SequenceAverages.N0 S')) = 0 := by
      have := congrFun h (τ.σ μ)
      rw [h2] at this
      linear_combination this
    rw [h1, hz _ t hh' ht1 ht2 h0, Int.cast_zero, add_zero]

/-- **Linked walks and their images**, with the enlarged last cube of the image in `τ(X)`. -/
theorem GridMap.linked_iff' (τ : GridMap T T' n X) (hk : T'.k = T.k) (hL : T'.L = T.L) (hmM : T'.mM = T.mM)
    {ω₁ ω₂ : RWalk hD RW} {ω₁' ω₂' : RWalk hD' RW} (h₁ : WalkImage τ hk ω₁ ω₁') (h₂ : WalkImage τ hk ω₂ ω₂')
    (hl₁ : (ω₁.last.1.1 : ℕ) ≤ n + 1) (hl₂ : (ω₂.first.1.1 : ℕ) ≤ n + 1)
    (hs₁ : enl ω₁.last.1 (ω₁.last.2 + 4) ⊆ X) (hs₂ : enl ω₂.first.1 (ω₂.first.2 + 4) ⊆ X)
    (hs₁' : enl (τ.cubeMap (hM' := hM') (hR' := hR') hk ω₁.last.1) (ω₁.last.2 + 4) ⊆ τ.map '' X)
    (hB : ∀ x ∈ enl ω₁.last.1 (ω₁.last.2 + 4), x ∈ SmallFieldBlocks.detB T.toDomSeq ↔
      τ.map x ∈ SmallFieldBlocks.detB T'.toDomSeq) :
    ω₁.Linked ω₂ ↔ ω₁'.Linked ω₂' := by
  have href₁ := hs₁ (refSite_mem_enl ω₁.last.1 (ω₁.last.2 + 4))
  have hci₁ := hs₁ (ciSite_mem_enl ω₁.last.1 (ω₁.last.2 + 4))
  have href₂ := hs₂ (refSite_mem_enl ω₂.first.1 (ω₂.first.2 + 4))
  have hci₂ := hs₂ (ciSite_mem_enl ω₂.first.1 (ω₂.first.2 + 4))
  unfold RWalk.Linked
  rw [h₁.last, h₂.first]
  constructor
  · rintro ⟨y, hy1, hy2⟩
    have hyX : y.1 ∈ X := hs₁ hy1
    refine ⟨⟨τ.map y.1, (hB y.1 hy1).1 y.2⟩, ?_, ?_⟩
    · exact (τ.mem_enl_map hk hL hmM ω₁.last.1 hl₁ href₁ hci₁ _ hyX).1 hy1
    · exact (τ.mem_enl_map hk hL hmM ω₂.first.1 hl₂ href₂ hci₂ _ hyX).1 hy2
  · rintro ⟨z, hz1, hz2⟩
    obtain ⟨x, hxX, hxz⟩ := hs₁' hz1
    have hx : x ∈ enl ω₁.last.1 (ω₁.last.2 + 4) :=
      (τ.mem_enl_map hk hL hmM ω₁.last.1 hl₁ href₁ hci₁ _ hxX).2 (hxz ▸ hz1)
    have hzB : τ.map x ∈ SmallFieldBlocks.detB T'.toDomSeq := by rw [hxz]; exact z.2
    have hz2' : τ.map x ∈ enl (τ.cubeMap (hM' := hM') (hR' := hR') hk ω₂.first.1) (ω₂.first.2 + 4) := by
      rw [hxz]; exact hz2
    exact ⟨⟨x, (hB x hx).2 hzB⟩, hx, (τ.mem_enl_map hk hL hmM ω₂.first.1 hl₂ href₂ hci₂ _ hxX).2 hz2'⟩

namespace WGrid

variable (G : WGrid)

/-- A cube of a walk in `X` is good, with its enlargement of the radius `r + 9` in `X`. -/
lemma walk_cube_good {RW : ℕ} {ω : RWalk G.hD RW} (hω : ω.X ⊆ G.X) {c : Cube G.T G.hM G.hR × ℕ}
    (hc : c ∈ ω.cubes) : G.Good c.1 ∧ enl c.1 (c.2 + 9) ⊆ G.X := by
  have hsub : enl c.1 (c.2 + 9) ⊆ G.X := fun x hx => hω (by
    show x ∈ ⋃ c ∈ ω.cubes, enl c.1 (c.2 + 9)
    exact Set.mem_iUnion₂.mpr ⟨c, hc, hx⟩)
  exact ⟨⟨(ω.mem c hc).1, fun x hx => hsub (enl_mono c.1 (by omega) hx)⟩, hsub⟩

/-- **The points of `𝐁` of the walk sequences correspond on `X`** (`GridMap.cen_fix_iff` at the scale of the site). -/
lemma mem_detB_iff {x : Site (SequenceAverages.N0 G.T)} (hx : x ∈ G.X) :
    x ∈ SmallFieldBlocks.detB G.T.toDomSeq ↔ G.τ.map x ∈ SmallFieldBlocks.detB G.T'.toDomSeq := by
  have hkT : G.n ≤ G.T.k := by have := G.hjk; show G.n ≤ G.S.k; omega
  have hsc : G.T.toDomSeq.sc x ≤ G.n := CoreLean.GridMaps.walkSeq_sc_le G.S G.mw G.hmw G.hC x
  have hodd : 2 * Blocks.half G.T.L (G.T.toDomSeq.sc x) + 1 = G.T.L ^ G.T.toDomSeq.sc x := Blocks.two_half_add_one G.T.L_odd _
  have hN := G.hsm40
  have hN0' := G.hsm40'
  have hLn : G.T.L ^ G.T.toDomSeq.sc x ≤ G.S.L ^ (G.mw + G.n) := Nat.pow_le_pow_right G.S.Lpos (by omega)
  have hN1 : 40 * G.T.L ^ G.T.toDomSeq.sc x < SequenceAverages.N0 G.T := by
    show 40 * G.T.L ^ G.T.toDomSeq.sc x < SequenceAverages.N0 (walkSeq G.S G.n G.mw G.hmw G.hC); omega
  have hN1' : 40 * G.T.L ^ G.T.toDomSeq.sc x < SequenceAverages.N0 G.T' := by
    show 40 * G.T.L ^ G.T.toDomSeq.sc x < SequenceAverages.N0 (walkSeq G.S' G.n G.mw G.hmw' G.hC'); omega
  have hdM : G.T.L ^ G.T.toDomSeq.sc x ∣ G.T.L ^ (G.T.mM + G.n + 1) := pow_dvd_pow _ (by omega)
  have hNk : G.T.L ^ G.T.k ∣ SequenceAverages.N0 G.T := by
    rw [SequenceAverages.N0_eq]; exact Dvd.dvd.mul_left (pow_dvd_pow _ (Nat.le_add_left _ _)) _
  have hNk' : G.T.L ^ G.T'.k ∣ SequenceAverages.N0 G.T' := by
    rw [SequenceAverages.N0_eq, show G.T'.L = G.T.L from G.hL]
    exact Dvd.dvd.mul_left (pow_dvd_pow _ (Nat.le_add_left _ _)) _
  have hkT' : G.n ≤ G.T'.k := by have := G.hjk; have := G.hk; show G.n ≤ G.S'.k; omega
  have hdN : G.T.L ^ G.T.toDomSeq.sc x ∣ SequenceAverages.N0 G.T := (pow_dvd_pow _ (by omega)).trans hNk
  have hdN' : G.T.L ^ G.T.toDomSeq.sc x ∣ SequenceAverages.N0 G.T' := (pow_dvd_pow _ (by omega)).trans hNk'
  have hhN : 2 * (Blocks.half G.T.L (G.T.toDomSeq.sc x) : ℤ) < (SequenceAverages.N0 G.T : ℤ) := by
    have : 2 * Blocks.half G.T.L (G.T.toDomSeq.sc x) < SequenceAverages.N0 G.T := by omega
    exact_mod_cast this
  have hhN' : 2 * (Blocks.half G.T.L (G.T.toDomSeq.sc x) : ℤ) < (SequenceAverages.N0 G.T' : ℤ) := by
    have : 2 * Blocks.half G.T.L (G.T.toDomSeq.sc x) < SequenceAverages.N0 G.T' := by omega
    exact_mod_cast this
  rw [mem_detB_iff_bc, mem_detB_iff_bc]
  show Blocks.cen G.T.L (G.T.toDomSeq.sc x) x = x ↔
    Blocks.cen G.T'.L (G.T'.toDomSeq.sc (G.τ.map x)) (G.τ.map x) = G.τ.map x
  rw [G.τ.sc_map G.hk G.hcorr hx, show G.T'.L = G.T.L from G.hL]
  exact G.τ.cen_fix_iff hdM hdN hdN' hhN hhN' hodd hx

/-- **Linked walks of the walk sequences correspond** for walks in `X` and their images in `τ(X)`. -/
theorem linked_corr {RW : ℕ} {ω₁ ω₂ : RWalk G.hD RW} {ω₁' ω₂' : RWalk G.hD' RW} (hω₁ : ω₁.X ⊆ G.X)
    (hω₂ : ω₂.X ⊆ G.X) (hω₁' : ω₁'.X ⊆ G.τ.map '' G.X) (h₁ : WalkImage G.τ G.hk ω₁ ω₁')
    (h₂ : WalkImage G.τ G.hk ω₂ ω₂') : ω₁.Linked ω₂ ↔ ω₁'.Linked ω₂' := by
  obtain ⟨hg₁, hs₁⟩ := G.walk_cube_good hω₁ ω₁.last_mem
  obtain ⟨hg₂, hs₂⟩ := G.walk_cube_good hω₂ ω₂.first_mem
  have hl₁ := G.good_level hg₁
  have hl₂ := G.good_level hg₂
  refine GridMap.linked_iff' G.τ G.hk G.hL rfl h₁ h₂ (by omega) (by omega)
    (fun x hx => hs₁ (enl_mono _ (by omega) hx)) (fun x hx => hs₂ (enl_mono _ (by omega) hx)) ?_ ?_
  · intro z hz
    have hlast := h₁.last
    have hmem : ω₁'.last ∈ ω₁'.cubes := ω₁'.last_mem
    refine hω₁' ?_
    show z ∈ ⋃ c ∈ ω₁'.cubes, enl c.1 (c.2 + 9)
    refine Set.mem_iUnion₂.mpr ⟨ω₁'.last, hmem, ?_⟩
    rw [hlast]
    exact enl_mono _ (by omega) hz
  · intro x hx
    exact G.mem_detB_iff (hs₁ (enl_mono _ (by omega) hx))

end WGrid

end GridMaps
end CoreLean
