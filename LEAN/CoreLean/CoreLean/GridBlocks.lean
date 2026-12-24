module

public import CoreLean.GridFam
public import CoreLean.GridLayerInD

@[expose] public section

/-! # The blocks of the walk sequence near the region of the step

The walk sequence of the step has the domains of the old sequence, `Ω_j` for `j ≤ n` and `∅` beyond; so a site over
`Ω_n` has the scale `n` (`sc_walkSeq_eq`), and its point of `𝐁` is the centre of its block of the scale `n`
(`bc_walkSeq_eq`). This is the first part of the statement that a grid map carries the points of `𝐁` near the region
(the remark after `def:grid-maps`).
A grid map commutes with the centres of the cells (`GridMap.map_cen`): the centre is the shift of the site by an
offset which depends on its coordinates modulo `L^j` only (`cen1_eq_add`), which the grid map keeps, and the grid map
keeps the differences of the sites of `X`.
The points of `𝐁` are the fixed points of `bc` (`mem_detB_iff_bc`), so a grid map carries them over `Ω_n`
(`GridMap.mem_detB_iff`).
* `sc_walkSeq_eq`, `bc_walkSeq_eq`, `cen1_eq_add`, `GridMap.map_cen`, `bc_bc`, `mem_detB_iff_bc`, `GridMap.mem_detB_iff`,
  `GridMap.map_add_unit`. -/

noncomputable section

namespace CoreLean
namespace GridMaps

open Lattices WalkFamilies RetainedUnit WalkLocal

/-- **The scale of a site over `Ω_n` is `n`** in the walk sequence of the step. -/
theorem sc_walkSeq_eq (S : SeqDom) {n : ℕ} (hn : n ≤ S.k) (mw : ℕ) (hmw : mw ≤ (oldSeq S n).mM)
    (hC : RetainedBaseCells (oldSeq S n) mw) {x : Site (SequenceAverages.N0 (walkSeq S n mw hmw hC))}
    (hx : (walkSeq S n mw hmw hC).ef x ∈ S.Ω n) :
    (walkSeq S n mw hmw hC).toDomSeq.sc x = n := by
  classical
  unfold Blocks.DomSeq.sc
  rw [Nat.findGreatest_eq_iff]
  refine ⟨hn, fun _ => ?_, fun m hm _ hmem => ?_⟩
  · show (walkSeq S n mw hmw hC).ef x ∈ (if n ≤ n then S.Ω n else ∅)
    rw [ite_eq_left_of_eq_true _ _ (eq_true le_rfl)]
    exact hx
  · have h : (walkSeq S n mw hmw hC).ef x ∈ (if m ≤ n then S.Ω m else ∅) := hmem
    rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega))] at h
    exact h

/-- **The point of `𝐁` of a site over `Ω_n`** is the centre of its block of the scale `n`. -/
theorem bc_walkSeq_eq (S : SeqDom) {n : ℕ} (hn : n ≤ S.k) (mw : ℕ) (hmw : mw ≤ (oldSeq S n).mM)
    (hC : RetainedBaseCells (oldSeq S n) mw) {x : Site (SequenceAverages.N0 (walkSeq S n mw hmw hC))}
    (hx : (walkSeq S n mw hmw hC).ef x ∈ S.Ω n) :
    SmallFieldBlocks.bc (walkSeq S n mw hmw hC).toDomSeq x = Blocks.cen S.L n x := by
  unfold SmallFieldBlocks.bc
  rw [sc_walkSeq_eq S hn mw hmw hC hx]
  rfl

/-- **The centre of a cell as a shift**: `cen₁(v) = v + h − r` with `h = (L^j − 1)/2` and `r = (v + h) mod L^j`. -/
lemma cen1_eq_add {N : ℕ} [NeZero N] (L j : ℕ) (v : ZMod N) :
    Blocks.cen1 L j v = v + ((Blocks.half L j : ℕ) : ZMod N) - (((v.val + Blocks.half L j) % L ^ j : ℕ) : ZMod N) := by
  unfold Blocks.cen1
  have hdm := Nat.div_add_mod (v.val + Blocks.half L j) (L ^ j)
  have hle : (v.val + Blocks.half L j) % L ^ j ≤ v.val + Blocks.half L j := Nat.mod_le _ _
  have e : L ^ j * ((v.val + Blocks.half L j) / L ^ j) = v.val + Blocks.half L j - (v.val + Blocks.half L j) % L ^ j := by
    omega
  rw [e, Nat.cast_sub hle, Nat.cast_add, ZMod.natCast_zmod_val]

/-- **A grid map commutes with the centres of the cells** of the side `L^j`, `L^j` dividing `L^{m_M + n + 1}` and the
sides of both tori, for `x` and its centre in `X`, the half side less than half the period. -/
theorem GridMap.map_cen {S S' : SeqDom} {n : ℕ} {X : Set (Site (SequenceAverages.N0 S))} (τ : GridMap S S' n X)
    {j : ℕ} (hjM : S.L ^ j ∣ S.L ^ (S.mM + n + 1)) (hjN : S.L ^ j ∣ SequenceAverages.N0 S)
    (hjN' : S.L ^ j ∣ SequenceAverages.N0 S')
    (hh : 2 * (Blocks.half S.L j : ℤ) < (SequenceAverages.N0 S : ℤ))
    (hodd : 2 * Blocks.half S.L j + 1 = S.L ^ j)
    {x : Site (SequenceAverages.N0 S)} (hx : x ∈ X) (hcx : Blocks.cen S.L j x ∈ X) :
    τ.map (Blocks.cen S.L j x) = Blocks.cen S.L j (τ.map x) := by
  funext ν
  obtain ⟨μ, rfl⟩ := τ.σ.surjective ν
  -- the two offsets agree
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
  have ht1 : -(Blocks.half S.L j : ℤ) ≤ t := by rw [htd]; omega
  have ht2 : t ≤ (Blocks.half S.L j : ℤ) := by rw [htd]; omega
  -- the centre of `x` is `x + t`, that of `τx` is `τx + t`
  have hcen : Blocks.cen S.L j x μ = x μ + (t : ZMod (SequenceAverages.N0 S)) := by
    show Blocks.cen1 S.L j (x μ) = _
    rw [cen1_eq_add, ← hrd, htd]
    push_cast
    ring
  have hcen' : Blocks.cen S.L j (τ.map x) (τ.σ μ) = τ.map x (τ.σ μ) + (t : ZMod (SequenceAverages.N0 S')) := by
    show Blocks.cen1 S.L j (τ.map x (τ.σ μ)) = _
    rw [cen1_eq_add, hr, ← hrd, htd]
    push_cast
    ring
  -- the grid map keeps the difference
  have hd := τ.valMinAbs_sub hcx hx μ
  rw [hcen, add_sub_cancel_left, Blocks.valMinAbs_intCast (by omega) (by omega)] at hd
  have he : τ.map (Blocks.cen S.L j x) (τ.σ μ) - τ.map x (τ.σ μ) = (t : ZMod (SequenceAverages.N0 S')) := by
    rw [← ZMod.coe_valMinAbs (τ.map (Blocks.cen S.L j x) (τ.σ μ) - τ.map x (τ.σ μ)), hd]
  rw [hcen', ← he]
  ring

/-- **`bc` is idempotent**: the point of `𝐁` of a point of `𝐁` is itself. -/
lemma bc_bc {m : ℕ} [NeZero m] (D : Blocks.DomSeq m) (x : Site m) :
    SmallFieldBlocks.bc D (SmallFieldBlocks.bc D x) = SmallFieldBlocks.bc D x := by
  have h := SmallFieldBlocks.inLat_bc (S := D) x
  show Blocks.cen D.L (D.sc (SmallFieldBlocks.bc D x)) (SmallFieldBlocks.bc D x) = SmallFieldBlocks.bc D x
  funext ν
  exact (Blocks.eq_cen1 D.L_odd (D.dvd_N (D.sc_le _)) (h ν) (by rw [sub_self, Blocks.cd_zero]; exact Nat.zero_le _)).symm

/-- **The points of `𝐁` are the fixed points of `bc`.** -/
lemma mem_detB_iff_bc {m : ℕ} [NeZero m] (D : Blocks.DomSeq m) (y : Site m) :
    y ∈ SmallFieldBlocks.detB D ↔ SmallFieldBlocks.bc D y = y := by
  refine ⟨fun h => ?_, fun h => Finset.mem_image.2 ⟨y, Finset.mem_univ _, h⟩⟩
  obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 h
  exact bc_bc D x

/-- **A grid map of the walk settings carries the points of `𝐁` over `Ω_n`**: for `y ∈ X` over `Ω_n` with `τy` over
`Ω'_n` and the centre of the block of `y` in `X`, `y ∈ 𝐁` if and only if `τy ∈ 𝐁'`. -/
theorem GridMap.mem_detB_iff (S S' : SeqDom) {n : ℕ} (hn : n ≤ S.k) (hn' : n ≤ S'.k) (mw : ℕ)
    (hmw : mw ≤ (oldSeq S n).mM) (hmw' : mw ≤ (oldSeq S' n).mM) (hC : RetainedBaseCells (oldSeq S n) mw)
    (hC' : RetainedBaseCells (oldSeq S' n) mw)
    {X : Set (Site (SequenceAverages.N0 (walkSeq S n mw hmw hC)))}
    (τ : GridMap (walkSeq S n mw hmw hC) (walkSeq S' n mw hmw' hC') n X) (hL : S'.L = S.L)
    (hjM : S.L ^ n ∣ S.L ^ (mw + n + 1)) (hjN : S.L ^ n ∣ SequenceAverages.N0 (walkSeq S n mw hmw hC))
    (hjN' : S.L ^ n ∣ SequenceAverages.N0 (walkSeq S' n mw hmw' hC'))
    (hh : 2 * (Blocks.half S.L n : ℤ) < (SequenceAverages.N0 (walkSeq S n mw hmw hC) : ℤ))
    (hodd : 2 * Blocks.half S.L n + 1 = S.L ^ n)
    {y : Site (SequenceAverages.N0 (walkSeq S n mw hmw hC))} (hy : y ∈ X) (hcy : Blocks.cen S.L n y ∈ X)
    (hyO : (walkSeq S n mw hmw hC).ef y ∈ S.Ω n) (hτyO : (walkSeq S' n mw hmw' hC').ef (τ.map y) ∈ S'.Ω n) :
    y ∈ SmallFieldBlocks.detB (walkSeq S n mw hmw hC).toDomSeq ↔
      τ.map y ∈ SmallFieldBlocks.detB (walkSeq S' n mw hmw' hC').toDomSeq := by
  rw [mem_detB_iff_bc, mem_detB_iff_bc, bc_walkSeq_eq S hn mw hmw hC hyO, bc_walkSeq_eq S' hn' mw hmw' hC' hτyO]
  have hcen := τ.map_cen hjM hjN hjN' hh hodd hy hcy
  have hLe : (walkSeq S' n mw hmw' hC').L = (walkSeq S n mw hmw hC).L := hL
  show Blocks.cen (walkSeq S n mw hmw hC).L n y = y ↔
    Blocks.cen (walkSeq S' n mw hmw' hC').L n (τ.map y) = τ.map y
  rw [hLe, ← hcen]
  exact ⟨fun h => by rw [h], fun h => τ.injOn hcy hy h⟩

/-- **A grid map carries the unit steps in `X`**: `τ(x + e_μ) = τ(x) + e_{σ(μ)}` for `x, x + e_μ ∈ X`, both tori of
side at least `3`. -/
theorem GridMap.map_add_unit {S S' : SeqDom} {n : ℕ} {X : Set (Site (SequenceAverages.N0 S))} (τ : GridMap S S' n X)
    (hN : 3 ≤ SequenceAverages.N0 S) (hN' : 3 ≤ SequenceAverages.N0 S') {x : Site (SequenceAverages.N0 S)} (μ : Fin 4)
    (hx : x ∈ X) (hxe : x + CoreLean.unit _ μ ∈ X) :
    τ.map (x + CoreLean.unit _ μ) = τ.map x + CoreLean.unit _ (τ.σ μ) := by
  funext ν'
  obtain ⟨ν, rfl⟩ := τ.σ.surjective ν'
  have hd := τ.valMinAbs_sub hxe hx ν
  rw [Pi.add_apply, add_sub_cancel_left] at hd
  -- the value of a unit vector and its minimal representative
  have hu : ∀ {m : ℕ} (μ ν : Fin 4), 3 ≤ m → ((CoreLean.unit m μ ν : ZMod m)).valMinAbs = if ν = μ then 1 else 0 := by
    intro m μ ν hm
    have : NeZero m := ⟨by omega⟩
    by_cases hνμ : ν = μ
    · subst hνμ
      simp only [CoreLean.unit, Pi.single_eq_same, ite_true]
      have : ((1 : ℤ) : ZMod m).valMinAbs = 1 := Blocks.valMinAbs_intCast (by omega) (by omega)
      simpa using this
    · simp only [CoreLean.unit, Pi.single_eq_of_ne hνμ, hνμ, ite_false, ZMod.valMinAbs_zero]
  have he : τ.map (x + CoreLean.unit _ μ) (τ.σ ν) - τ.map x (τ.σ ν) = CoreLean.unit (SequenceAverages.N0 S') (τ.σ μ) (τ.σ ν) := by
    rw [← ZMod.coe_valMinAbs (τ.map (x + CoreLean.unit _ μ) (τ.σ ν) - τ.map x (τ.σ ν)), hd, hu μ ν hN,
      ← ZMod.coe_valMinAbs (CoreLean.unit (SequenceAverages.N0 S') (τ.σ μ) (τ.σ ν)), hu (τ.σ μ) (τ.σ ν) hN']
    simp only [τ.σ.injective.eq_iff]
  rw [Pi.add_apply, ← he]
  ring

section Layers

variable {T T' : SeqDom} {n : ℕ} {X : Set (Site (SequenceAverages.N0 T))}

/-- **The scales correspond** (`lem:walk-locality-layers`): where the domains of the two settings correspond at a site
of the set of the grid map, the site and its image have the same scale. -/
theorem GridMap.sc_map (τ : GridMap T T' n X) (hk : T'.k = T.k) (hcorr : τ.LayersCorr)
    {x : Site (SequenceAverages.N0 T)} (hx : x ∈ X) : T'.toDomSeq.sc (τ.map x) = T.toDomSeq.sc x := by
  classical
  have h1 := T'.toDomSeq.mem_sc (τ.map x)
  have h2 := T.toDomSeq.mem_sc x
  have hk' : T'.toDomSeq.k = T.toDomSeq.k := hk
  refine le_antisymm ?_ ?_
  · show T'.toDomSeq.sc (τ.map x) ≤ Nat.findGreatest (fun j => x ∈ T.toDomSeq.Ω j) T.toDomSeq.k
    exact Nat.le_findGreatest ((T'.toDomSeq.sc_le _).trans_eq hk') ((hcorr x hx _).1 h1)
  · show T.toDomSeq.sc x ≤ Nat.findGreatest (fun j => τ.map x ∈ T'.toDomSeq.Ω j) T'.toDomSeq.k
    exact Nat.le_findGreatest ((T.toDomSeq.sc_le _).trans_eq hk'.symm) ((hcorr x hx _).2 h2)

/-- **The grid map carries the points of `𝐁`** (`lem:walk-locality-layers`): for a site whose centre of the block of
its scale lies in the set, the image of that centre is the centre of the block of the image. -/
theorem GridMap.bc_map (τ : GridMap T T' n X) (hk : T'.k = T.k) (hL : T'.L = T.L) (hcorr : τ.LayersCorr)
    {x : Site (SequenceAverages.N0 T)} (hx : x ∈ X)
    (hjM : T.L ^ T.toDomSeq.sc x ∣ T.L ^ (T.mM + n + 1)) (hjN : T.L ^ T.toDomSeq.sc x ∣ SequenceAverages.N0 T)
    (hjN' : T.L ^ T.toDomSeq.sc x ∣ SequenceAverages.N0 T')
    (hh : 2 * (Blocks.half T.L (T.toDomSeq.sc x) : ℤ) < (SequenceAverages.N0 T : ℤ))
    (hcx : SmallFieldBlocks.bc T.toDomSeq x ∈ X) :
    τ.map (SmallFieldBlocks.bc T.toDomSeq x) = SmallFieldBlocks.bc T'.toDomSeq (τ.map x) := by
  have hodd : 2 * Blocks.half T.L (T.toDomSeq.sc x) + 1 = T.L ^ T.toDomSeq.sc x := Blocks.two_half_add_one T.L_odd _
  have hLe : T'.toDomSeq.L = T.L := hL
  unfold SmallFieldBlocks.bc
  rw [τ.sc_map hk hcorr hx, hLe]
  exact τ.map_cen hjM hjN hjN' hh hodd hx hcx

/-- **The grid map carries the membership in `𝐁`** (`lem:walk-locality-layers`). -/
theorem GridMap.mem_detB_iff_of_corr (τ : GridMap T T' n X) (hk : T'.k = T.k) (hL : T'.L = T.L)
    (hcorr : τ.LayersCorr) {y : Site (SequenceAverages.N0 T)} (hy : y ∈ X)
    (hjM : T.L ^ T.toDomSeq.sc y ∣ T.L ^ (T.mM + n + 1)) (hjN : T.L ^ T.toDomSeq.sc y ∣ SequenceAverages.N0 T)
    (hjN' : T.L ^ T.toDomSeq.sc y ∣ SequenceAverages.N0 T')
    (hh : 2 * (Blocks.half T.L (T.toDomSeq.sc y) : ℤ) < (SequenceAverages.N0 T : ℤ))
    (hcy : SmallFieldBlocks.bc T.toDomSeq y ∈ X) :
    y ∈ SmallFieldBlocks.detB T.toDomSeq ↔ τ.map y ∈ SmallFieldBlocks.detB T'.toDomSeq := by
  rw [mem_detB_iff_bc, mem_detB_iff_bc, ← τ.bc_map hk hL hcorr hy hjM hjN hjN' hh hcy]
  exact ⟨fun h => by rw [h], fun h => τ.injOn hcy hy h⟩

end Layers

end GridMaps
end CoreLean
