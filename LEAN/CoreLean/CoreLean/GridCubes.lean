module

public import CoreLean.UnitFormLocal
public import CoreLean.GridMaps

@[expose] public section

/-! # `def:grid-maps`: grid maps carry the cubes of the grids

A cube of the grid of the side `s_i = L^{m}a_i` (`m ≤ m_M`, `i ≤ n + 1`) with the index `c ∈ (ℤ/P_i)⁴` has the corner
`s_i(c + ½)`; it is determined by its reference fine site `ref(c) = c·L^{m+i}` (in the unit `a₀`), the centre of the
cell next to the corner. A grid map keeps the coordinates modulo `L^{m+i}` (`val_modEq`), so the image of `ref(c)` is
the reference site of the index `c' = τ(ref(c))/L^{m+i}` (`refSite_cubeIdx`).
* `refSite`, `GridMap.cubeIdx`, `GridMap.refSite_cubeIdx`. -/

noncomputable section

namespace CoreLean
namespace GridMaps

open Lattices

variable {S S' : SeqDom} {n : ℕ} {X : Set (Site (SequenceAverages.N0 S))}

/-- The reference fine site `c·L^{m+i}` of the cube of the index `c`. -/
def refSite (L m i : ℕ) {N P : ℕ} (c : Fin 4 → ZMod P) : Site N := fun μ => (((c μ).val * L ^ (m + i) : ℕ) : ZMod N)

/-- **The index of the image cube**: `τ(ref(c))/L^{m+i}`. -/
def GridMap.cubeIdx (τ : GridMap S S' n X) (m i : ℕ) {P P' : ℕ} (c : Fin 4 → ZMod P) : Fin 4 → ZMod P' := fun μ =>
  (((τ.map (refSite S.L m i c) μ).val / S.L ^ (m + i) : ℕ) : ZMod P')

/-- **The image of the reference site is the reference site of the image cube.** -/
theorem GridMap.refSite_cubeIdx (τ : GridMap S S' n X) {m i : ℕ} {P P' : ℕ} [NeZero P'] (c : Fin 4 → ZMod P)
    (hmi : m + i ≤ S.mM + n + 1) (hN : S.L ^ (m + i) ∣ SequenceAverages.N0 S)
    (hP' : P' * S.L ^ (m + i) = SequenceAverages.N0 S') (href : refSite (N := SequenceAverages.N0 S) S.L m i c ∈ X) :
    refSite (N := SequenceAverages.N0 S') S.L m i (τ.cubeIdx m i (P' := P') c) = τ.map (refSite (N := SequenceAverages.N0 S) S.L m i c) := by
  funext ν
  obtain ⟨μ, rfl⟩ := τ.σ.surjective ν
  set d := S.L ^ (m + i) with hd
  have hd0 : 0 < d := pow_pos S.Lpos _
  have hdM : d ∣ S.L ^ (S.mM + n + 1) := pow_dvd_pow _ hmi
  have hdN' : d ∣ SequenceAverages.N0 S' := ⟨P', by rw [← hP', mul_comm]⟩
  set a := (τ.map (refSite (N := SequenceAverages.N0 S) S.L m i c) (τ.σ μ)).val with ha
  -- `d ∣ a`
  have hmod := τ.val_modEq hdM hN hdN' href μ
  have href0 : (((refSite (N := SequenceAverages.N0 S) S.L m i c μ).val : ℕ) : ℤ) ≡ 0 [ZMOD d] := by
    unfold refSite
    rw [ZMod.val_natCast]
    have : d ∣ (c μ).val * d % SequenceAverages.N0 S :=
      (Nat.dvd_mod_iff hN).2 (dvd_mul_left _ _)
    exact (Int.modEq_zero_iff_dvd).2 (Int.natCast_dvd_natCast.2 this)
  have hda : (d : ℤ) ∣ (a : ℤ) := (Int.modEq_zero_iff_dvd).1 (hmod.trans href0)
  have hda' : d ∣ a := Int.natCast_dvd_natCast.1 hda
  -- `a / d < P'`
  have halt : a < SequenceAverages.N0 S' := ZMod.val_lt _
  have hlt : a / d < P' := by
    rw [Nat.div_lt_iff_lt_mul hd0]
    rw [← hP'] at halt
    exact halt
  show ((((((τ.map (refSite S.L m i c) (τ.σ μ)).val / d : ℕ) : ZMod P').val * d : ℕ)) : ZMod (SequenceAverages.N0 S')) = _
  rw [ZMod.val_natCast_of_lt hlt, Nat.div_mul_cancel hda', ZMod.natCast_zmod_val]

end GridMaps
end CoreLean

namespace CoreLean
namespace GridMaps

open Lattices WalkFamilies RetainedUnit WalkLocal

variable {S S' : SeqDom} {n : ℕ} {X : Set (Site (SequenceAverages.N0 S))}

/-- **A grid map of the step settings is one of the walk settings** (the old sequences with the block size `M_w`): the
fine lattices are the same, and `L^{m_w+n+1}` divides `L^{m_M+n+1}`. -/
def GridMap.toWalk (τ : GridMap S S' n X) (mw mw' : ℕ) (hmw : mw ≤ (oldSeq S n).mM) (hC : RetainedBaseCells (oldSeq S n) mw)
    (hmw' : mw' ≤ (oldSeq S' n).mM) (hC' : RetainedBaseCells (oldSeq S' n) mw') :
    GridMap (walkSeq S n mw hmw hC) (walkSeq S' n mw' hmw' hC') n X where
  map := τ.map
  σ := τ.σ
  isId := τ.isId
  id_spec := τ.id_spec
  lift := τ.lift
  v := τ.v
  corner := τ.corner
  side := τ.side
  lift_spec := τ.lift_spec
  lift_box := τ.lift_box
  side_lt := τ.side_lt
  v_dvd h μ := (Int.natCast_dvd_natCast.2 (Nat.pow_dvd_pow S.L (by
    change mw + n + 1 ≤ S.mM + n + 1
    have : mw ≤ S.mM := hmw
    omega))).trans (τ.v_dvd h μ)
  map_spec := τ.map_spec

section CubeMap

variable {T T' : SeqDom} {hM : 12 ≤ T.L ^ T.mM} {hR : 12 * T.L ≤ T.R} {hM' : 12 ≤ T'.L ^ T'.mM}
  {hR' : 12 * T'.L ≤ T'.R} {X : Set (Site (SequenceAverages.N0 T))}

/-- **The map of the cubes of the grid of a sequence** `T` (side `L^{m_M}a_i`) along a grid map, at the same level. -/
def GridMap.cubeMap (τ : GridMap T T' n X) (hk : T'.k = T.k) (q : (WalkBridge.toScales T hM hR).Idx) :
    (WalkBridge.toScales T' hM' hR').Idx :=
  ⟨Fin.cast (by show T.k + 1 = T'.k + 1; rw [hk]) q.1, τ.cubeIdx T.mM q.1 q.2⟩

/-- The level of the image cube. -/
lemma GridMap.cubeMap_level (τ : GridMap T T' n X) (hk : T'.k = T.k) (q : (WalkBridge.toScales T hM hR).Idx) :
    ((τ.cubeMap (hM' := hM') (hR' := hR') hk q).1 : ℕ) = q.1 := rfl

/-- **The image of the reference site of a cube is the reference site of the image cube**, for a cube of level at most
`n + 1` whose reference site lies in `X`. -/
theorem GridMap.refSite_cubeMap (τ : GridMap T T' n X) (hk : T'.k = T.k) (hL : T'.L = T.L) (hmM : T'.mM = T.mM)
    (q : (WalkBridge.toScales T hM hR).Idx) (hq : (q.1 : ℕ) ≤ n + 1)
    (href : refSite (N := SequenceAverages.N0 T) T.L T.mM q.1 q.2 ∈ X) :
    refSite (N := SequenceAverages.N0 T') T.L T.mM (τ.cubeMap (hM' := hM') (hR' := hR') hk q).1
      (τ.cubeMap (hM' := hM') (hR' := hR') hk q).2 = τ.map (refSite (N := SequenceAverages.N0 T) T.L T.mM q.1 q.2) := by
  have hi : (q.1 : ℕ) ≤ T.k := Nat.lt_succ_iff.1 q.1.2
  have hmT : T.mM ≤ T.mT := T.mM_le
  have hmT' : T'.mM ≤ T'.mT := T'.mM_le
  have hP' : 2 * T'.L ^ (T'.mT - T'.mM + (T'.k - (q.1 : ℕ))) * T.L ^ (T.mM + q.1) = SequenceAverages.N0 T' := by
    rw [SequenceAverages.N0_eq, hL, mul_assoc, ← pow_add]
    congr 2
    omega
  have hN : T.L ^ (T.mM + q.1) ∣ SequenceAverages.N0 T := by
    rw [SequenceAverages.N0_eq]
    exact Dvd.dvd.mul_left (Nat.pow_dvd_pow _ (by omega)) _
  have : NeZero (2 * T'.L ^ (T'.mT - T'.mM + (T'.k - (q.1 : ℕ)))) := ⟨by have := T'.Lpos; positivity⟩
  exact τ.refSite_cubeIdx (P' := 2 * T'.L ^ (T'.mT - T'.mM + (T'.k - (q.1 : ℕ)))) q.2 (show T.mM + (q.1 : ℕ) ≤ T.mM + n + 1 by omega) hN hP' href

/-- The fine site `cubeCI` below the corner of a cube. -/
def ciSite {T : SeqDom} {hM : 12 ≤ T.L ^ T.mM} {hR : 12 * T.L ≤ T.R} (q : (WalkBridge.toScales T hM hR).Idx) :
    Site (SequenceAverages.N0 T) := fun ν => (WalkLocal.cubeCI hM hR q ν : ZMod (SequenceAverages.N0 T))

/-- `cubeCI` is the reference site plus `half`. -/
lemma ciSite_eq {T : SeqDom} {hM : 12 ≤ T.L ^ T.mM} {hR : 12 * T.L ≤ T.R} (q : (WalkBridge.toScales T hM hR).Idx) :
    ciSite q = fun ν => refSite (N := SequenceAverages.N0 T) T.L T.mM q.1 q.2 ν +
      ((Blocks.half T.L (T.mM + (q.1 : ℕ)) : ℕ) : ZMod (SequenceAverages.N0 T)) := by
  funext ν
  simp only [ciSite, WalkLocal.cubeCI, refSite]
  push_cast
  ring

/-- **The site below the corner of the image cube is the image of the site below the corner**, for a cube of level at
most `n + 1` whose reference site and corner site lie in `X`. -/
theorem GridMap.ciSite_cubeMap (τ : GridMap T T' n X) (hk : T'.k = T.k) (hL : T'.L = T.L) (hmM : T'.mM = T.mM)
    (q : (WalkBridge.toScales T hM hR).Idx) (hq : (q.1 : ℕ) ≤ n + 1)
    (href : refSite (N := SequenceAverages.N0 T) T.L T.mM q.1 q.2 ∈ X) (hci : ciSite q ∈ X) :
    ciSite (τ.cubeMap (hM' := hM') (hR' := hR') hk q) = τ.map (ciSite q) := by
  have hr := τ.refSite_cubeMap (hM' := hM') (hR' := hR') hk hL hmM q hq href
  have hhalf : 2 * Blocks.half T.L (T.mM + (q.1 : ℕ)) + 1 = T.L ^ (T.mM + (q.1 : ℕ)) :=
    Blocks.two_half_add_one T.L_odd _
  have hi : (q.1 : ℕ) ≤ T.k := Nat.lt_succ_iff.1 q.1.2
  have hmT : T.mM ≤ T.mT := T.mM_le
  have hNbig : T.L ^ (T.mM + (q.1 : ℕ)) < SequenceAverages.N0 T := by
    rw [SequenceAverages.N0_eq]
    have := Nat.pow_le_pow_right T.Lpos (show T.mM + (q.1 : ℕ) ≤ T.mT + T.k by omega)
    omega
  have hNbig' : T.L ^ (T.mM + (q.1 : ℕ)) < SequenceAverages.N0 T' := by
    rw [SequenceAverages.N0_eq, hL, show T'.mT + T'.k = T'.mT + T.k by rw [hk]]
    have hmT' : T'.mM ≤ T'.mT := T'.mM_le
    have := Nat.pow_le_pow_right T.Lpos (show T.mM + (q.1 : ℕ) ≤ T'.mT + T.k by omega)
    omega
  have hv1 : (((Blocks.half T.L (T.mM + (q.1 : ℕ)) : ℕ) : ℤ) : ZMod (SequenceAverages.N0 T)).valMinAbs =
      (Blocks.half T.L (T.mM + (q.1 : ℕ)) : ℕ) :=
    Blocks.valMinAbs_intCast (by omega) (by omega)
  push_cast at hv1
  funext ν'
  obtain ⟨ν, rfl⟩ := τ.σ.surjective ν'
  have hc : ciSite q ν - refSite (N := SequenceAverages.N0 T) T.L T.mM q.1 q.2 ν =
      ((Blocks.half T.L (T.mM + (q.1 : ℕ)) : ℕ) : ZMod (SequenceAverages.N0 T)) := by
    rw [ciSite_eq]; ring
  have hd := τ.valMinAbs_sub hci href ν
  rw [hc, hv1] at hd
  have he : τ.map (ciSite q) (τ.σ ν) - τ.map (refSite (N := SequenceAverages.N0 T) T.L T.mM q.1 q.2) (τ.σ ν) =
      ((Blocks.half T.L (T.mM + (q.1 : ℕ)) : ℕ) : ZMod (SequenceAverages.N0 T')) := by
    rw [← ZMod.coe_valMinAbs (τ.map (ciSite q) (τ.σ ν) - _), hd]
    push_cast; rfl
  rw [sub_eq_iff_eq_add] at he
  rw [he, ← congrFun hr (τ.σ ν), ciSite_eq]
  show refSite (N := SequenceAverages.N0 T') T'.L T'.mM _ _ (τ.σ ν) + _ = _
  rw [add_comm]
  congr 1
  · show _ = (((Blocks.half T.L (T.mM + (q.1 : ℕ)) : ℕ)) : ZMod (SequenceAverages.N0 T'))
    rw [hL, hmM]; rfl
  · unfold refSite; rw [hL, hmM]

/-- The membership in an enlarged cube through the difference from the site below its corner. -/
lemma mem_enl_iff_vma {T : SeqDom} {hM : 12 ≤ T.L ^ T.mM} {hR : 12 * T.L ≤ T.R} (q : (WalkBridge.toScales T hM hR).Idx)
    (r : ℕ) (x : Site (SequenceAverages.N0 T)) :
    x ∈ WalkFamilies.enl q r ↔ ∀ ν, -(((r + 1 : ℕ) : ℤ) * ((T.L ^ (T.mM + (q.1 : ℕ)) : ℕ) : ℤ)) + 1 ≤
      (x ν - ciSite q ν).valMinAbs ∧
      (x ν - ciSite q ν).valMinAbs < ((r + 1 : ℕ) : ℤ) * ((T.L ^ (T.mM + (q.1 : ℕ)) : ℕ) : ℤ) + 1 := by
  show x ∈ WalkLocal.tcube T q.1 (WalkLocal.cubeC hM hR (q := q)) r ↔ _
  rw [WalkLocal.mem_tcube_iff hM hR q r x]
  simp only [Blocks.Box, Set.mem_ofPred_eq, WalkLocal.liftZ, ciSite]
  refine forall_congr' fun ν => ?_
  constructor
  · rintro ⟨h1, h2⟩; constructor <;> push_cast at h1 h2 ⊢ <;> linarith
  · rintro ⟨h1, h2⟩; constructor <;> push_cast at h1 h2 ⊢ <;> linarith

/-- **A grid map carries the enlarged cubes**: for a cube of level at most `n + 1` whose reference site and corner site
lie in `X`, a point of `X` lies in `□̃^r` iff its image lies in `(τ□)̃^r`. -/
theorem GridMap.mem_enl_map (τ : GridMap T T' n X) (hk : T'.k = T.k) (hL : T'.L = T.L) (hmM : T'.mM = T.mM)
    (q : (WalkBridge.toScales T hM hR).Idx) (hq : (q.1 : ℕ) ≤ n + 1)
    (href : refSite (N := SequenceAverages.N0 T) T.L T.mM q.1 q.2 ∈ X) (hci : ciSite q ∈ X) (r : ℕ)
    {x : Site (SequenceAverages.N0 T)} (hx : x ∈ X) :
    x ∈ WalkFamilies.enl q r ↔ τ.map x ∈ WalkFamilies.enl (τ.cubeMap (hM' := hM') (hR' := hR') hk q) r := by
  rw [mem_enl_iff_vma, mem_enl_iff_vma, τ.ciSite_cubeMap hk hL hmM q hq href hci]
  have hlev : ((τ.cubeMap (hM' := hM') (hR' := hR') hk q).1 : ℕ) = q.1 := rfl
  rw [hlev, hL, hmM]
  refine Iff.trans (forall_congr' fun ν => ?_) τ.σ.forall_congr_right
  rw [τ.valMinAbs_sub hx hci ν]

end CubeMap

end GridMaps
end CoreLean
