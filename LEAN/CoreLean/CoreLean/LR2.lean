module

public import CoreLean.LR1
public import CoreLean.SA1c
public import CoreLean.ShortestPaths

@[expose] public section

/-! # `lem:restriction`, LR2: the shortest paths of the Hölder numbers run in their boxes

The Hölder numbers `‖f‖^{(j)}_{β,X}` of `def:local-divergence-form` are formed with the transports of `U` along the
shortest paths between the two sites of a pair whose box lies in `X`. A shortest path from `x` to `x'` runs between them
in each coordinate (`between_of_shortest`, `coord_between`); if `4|x − x'|₁` is less than the number of sites of a
coordinate circle, the coordinate offset of a point between them from `x` lies between `0` and the offset `d` of `x'`
(`valMinAbs_between`), so the point lies in the box `pairBox` of the pair (`shortest_pairBox`). Hence the transports
along the path read the field on the bonds of `X` only (`hol_of_pairBox`), and a field which agrees with `U` on the
bonds of `X` has the same Hölder numbers on `X`.
* `valMinAbs_between`, `shortest_pairBox`, `val_eq_of_ends`, `hol_of_pairBox`. -/

open Set

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceOperators RetainedGauge RetainedVariational

variable {N : ℕ}

/-- **A point between `x` and `x'` on a coordinate circle has its offset from `x` between `0` and that of `x'`.** -/
theorem valMinAbs_between {n : ℕ} [NeZero n] {x p x' : ZMod n}
    (hb : Blocks.cd (x - p) + Blocks.cd (p - x') = Blocks.cd (x - x')) (hn : 4 * Blocks.cd (x - x') < n) :
    min 0 (x' - x).valMinAbs ≤ (p - x).valMinAbs ∧ (p - x).valMinAbs ≤ max 0 (x' - x).valMinAbs := by
  set d := (x' - x).valMinAbs with hd'
  set δ := (p - x).valMinAbs with hδ'
  have hd : d.natAbs = Blocks.cd (x - x') := by rw [Blocks.cd_sub_comm]; rfl
  have hδ : δ.natAbs = Blocks.cd (x - p) := by rw [Blocks.cd_sub_comm]; rfl
  have ed : x' - x = (d : ZMod n) := (ZMod.coe_valMinAbs _).symm
  have eδ : p - x = (δ : ZMod n) := (ZMod.coe_valMinAbs _).symm
  have e2 : p - x' = ((δ - d : ℤ) : ZMod n) := by
    have : p - x' = (p - x) - (x' - x) := by ring
    rw [this, eδ, ed]; push_cast; ring
  have h2 : Blocks.cd (p - x') = (δ - d).natAbs := by
    rw [e2]; exact Blocks.cd_intCast_eq (by omega)
  rw [← hδ, h2, ← hd] at hb
  constructor <;> omega

variable (S : SeqDom)

/-- **A shortest path runs in the box of its ends.** -/
theorem shortest_pairBox {O : Finset (Fin 4 → ℤ)} (hO : O.Nonempty) (h0 : (0 : Fin 4 → ℤ) ∈ O)
    {x x' : Site (SequenceAverages.N0 S)} {γ : List (Bond (SequenceAverages.N0 S))}
    (hγ : Transports.IsShortest x x' γ) (hn : 4 * Blocks.d1 x x' < SequenceAverages.N0 S) :
    ∀ b ∈ γ, S.ef b.site ∈ pairBox S O hO x x' ∧ S.ef b.plus ∈ pairBox S O hO x x' := by
  have key : ∀ p, Blocks.d1 x p + Blocks.d1 p x' = Blocks.d1 x x' → S.ef p ∈ pairBox S O hO x x' := by
    intro p hp
    have hbet : ∀ ν, min 0 (x' ν - x ν).valMinAbs ≤ (p ν - x ν).valMinAbs ∧
        (p ν - x ν).valMinAbs ≤ max 0 (x' ν - x ν).valMinAbs := fun ν =>
      valMinAbs_between (Transports.coord_between hp ν)
        (lt_of_le_of_lt (Nat.mul_le_mul_left 4 (Blocks.cd_le_d1 x x' ν)) hn)
    have hinf : ∀ ν, O.inf' hO (fun o => o ν) ≤ 0 := fun ν => Finset.inf'_le (fun o => o ν) h0
    have hsup : ∀ ν, 0 ≤ O.sup' hO (fun o => o ν) := fun ν => Finset.le_sup' (fun o => o ν) h0
    set Y : Fin 4 → ℤ := fun ν => ((x ν).val : ℤ) + (p ν - x ν).valMinAbs with hY
    have hproj : WalkFamilies.projZ S Y = p := by
      funext ν
      simp only [WalkFamilies.projZ, hY]
      push_cast
      rw [ZMod.natCast_zmod_val]
      ring
    have ha := a0_pos S
    simp only [pairBox, mem_setOf_eq]
    refine ⟨fun ν => a0 S * (Y ν : ℝ), fun ν => ⟨?_, ?_⟩, ?_⟩
    · apply mul_le_mul_of_nonneg_left _ ha.le
      have h1 : min 0 (x' ν - x ν).valMinAbs + O.inf' hO (fun o => o ν) ≤ (p ν - x ν).valMinAbs := by
        linarith [(hbet ν).1, hinf ν]
      have h1' : ((min 0 (x' ν - x ν).valMinAbs + O.inf' hO (fun o => o ν) : ℤ) : ℝ) ≤
          ((p ν - x ν).valMinAbs : ℝ) := by exact_mod_cast h1
      simp only [hY]; push_cast at h1' ⊢; linarith
    · apply mul_le_mul_of_nonneg_left _ ha.le
      have h1 : (p ν - x ν).valMinAbs ≤ max 0 (x' ν - x ν).valMinAbs + O.sup' hO (fun o => o ν) := by
        linarith [(hbet ν).2, hsup ν]
      have h1' : ((p ν - x ν).valMinAbs : ℝ) ≤
          ((max 0 (x' ν - x ν).valMinAbs + O.sup' hO (fun o => o ν) : ℤ) : ℝ) := by exact_mod_cast h1
      simp only [hY]; push_cast at h1' ⊢; linarith
    · funext ν
      rw [← hproj, WalkFamilies.ef_proj]
      simp only [a0]
      ring_nf
  intro b hb
  obtain ⟨h1, h2⟩ := Transports.between_of_shortest hγ b hb
  exact ⟨key _ h1, key _ h2⟩

/-- The value of a configuration on a bond both of whose ends lie in `W` is read on a positive bond of `W`. -/
theorem val_eq_of_ends {W : Set (Site (SequenceAverages.N0 S))} {V V' : Config N (SequenceAverages.N0 S)}
    (hV : ∀ μ y, y ∈ bondsOf W μ → V μ y = V' μ y) {b : Bond (SequenceAverages.N0 S)} (h1 : b.site ∈ W)
    (h2 : b.plus ∈ W) : V.val b = V'.val b := by
  obtain ⟨y, μ, s⟩ := b
  cases s
  · have hp : Bond.plus ⟨y, μ, false⟩ = y - unit _ μ := by simp [Bond.plus]
    rw [hp] at h2
    simp only [Config.val, Bool.false_eq_true, ↓reduceIte]
    rw [hV μ (y - unit _ μ) ⟨h2, by simpa using h1⟩]
  · have hp : Bond.plus ⟨y, μ, true⟩ = y + unit _ μ := by simp [Bond.plus]
    rw [hp] at h2
    simp only [Config.val, ↓reduceIte]
    exact hV μ y ⟨h1, h2⟩

/-- **The transports along a shortest path whose box lies in `X` read the field on the bonds of `X` only.** -/
theorem hol_of_pairBox {O : Finset (Fin 4 → ℤ)} (hO : O.Nonempty) (h0 : (0 : Fin 4 → ℤ) ∈ O)
    {X : Set (Tor (ellT S.L S.mT))} {x x' : Site (SequenceAverages.N0 S)} {γ : List (Bond (SequenceAverages.N0 S))}
    (hγ : Transports.IsShortest x x' γ) (hn : 4 * Blocks.d1 x x' < SequenceAverages.N0 S)
    (hbox : pairBox S O hO x x' ⊆ X) {V V' : Config N (SequenceAverages.N0 S)}
    (hV : ∀ μ y, y ∈ bondsOf (fineSet S X) μ → V μ y = V' μ y) : V.hol γ = V'.hol γ := by
  unfold Config.hol
  congr 1
  refine List.map_congr_left fun b hb => ?_
  obtain ⟨h1, h2⟩ := shortest_pairBox S hO h0 hγ hn b hb
  exact val_eq_of_ends S hV (hbox h1) (hbox h2)

end RetainedSmallField
end CoreLean

end
