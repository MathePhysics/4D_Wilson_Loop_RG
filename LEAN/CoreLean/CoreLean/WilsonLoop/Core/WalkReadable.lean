module

public import CoreLean.WilsonLoop.Core.StepSet
public import CoreLean.WilsonLoop.Core.FinerCubes
public import CoreLean.WilsonLoop.Core.BoundarySupport

@[expose] public section

/-!
# The sets which the terms of a step read lie in the support

Core, `def:step-setting` and `prop:boundary-potentials-pairs`. The arguments of a step are admissible on the sets which lie, with their bonds, in the interior of a union of
cubes (`IsReadable`). A set within the distance `r` sides of a union `X` of cubes of `π_n` is readable in the enlargement of `X` by `r` layers. This applies to the interior
of a set, to the sets of cubes, and to the sets of the walks of a bounded range.

* `mem_gset_enlarge`: the sites close to a union of cubes lie in its enlargement.
* `ef_mem_gset_of_mem_Xminus`: the neighbours of a site of `X⁻` lie in `X`; `isReadable_of_neighbours`: a set is readable in a set which contains its sites and their neighbours.
* `isReadable_of_dinf`: the criterion; `isReadable_Xminus`, `isReadable_cubeSet`, `isReadable_nearX`: the sets of the walks.
-/

open Finset

open scoped Classical Matrix Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices Blocks SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal PartitionUnity MultiscaleAverages RetainedGauge RetainedUnit RetainedSmallField
open WalkFamilies WalkFamilies.ActStep GridMaps

variable {S : SeqDom} {n : ℕ} (hn : n ≤ S.k)

include hn

/-- **The sites within `r` sides of a union of cubes lie in its enlargement by `r` layers.** -/
theorem mem_gset_enlarge {F : Finset (scaleGrid S n).Idx} {r : ℕ} {x y : Site (SequenceAverages.N0 S)} (hy : S.ef y ∈ gset S n F)
    (h : dinf x y ≤ r * (S.L ^ S.mM * S.L ^ n)) : S.ef x ∈ gset S n (Cubes.enlargeIter r F) := by
  refine (ef_mem_gset_iff hn).2 (Cubes.mem_enlargeIter.2 ⟨_, (ef_mem_gset_iff hn).1 hy, CubeGrid.near_of_dinf_le (g := stepGrid S hn) ?_⟩)
  rw [dinf_comm, show (stepGrid S hn).side = S.L ^ S.mM * S.L ^ n from pow_add _ _ _]
  exact h

omit hn in
/-- A bond is an interior bond of a set which contains the sites within two sites of its first end. -/
theorem isInteriorBond_of_near_two {Z : Set (Site (SequenceAverages.N0 S))} {x : Site (SequenceAverages.N0 S)} (key : ∀ z, dinf z x ≤ 2 → z ∈ Z) (μ : Fin 4) :
    RetainedSmallField.IsInteriorBond S Z μ x := by
  have h0 := key x (by rw [dinf_self]; omega)
  have h1 : ∀ ν, x + unit _ ν ∈ Z := fun ν => key _ ((CoreLean.dinf_add_unit x ν).trans one_le_two)
  have h2 : ∀ ν, x + unit _ μ + unit _ ν ∈ Z := fun ν =>
    key _ ((dinf_triangle _ (x + unit _ μ) _).trans (Nat.add_le_add (CoreLean.dinf_add_unit _ ν) (CoreLean.dinf_add_unit x μ)))
  have h3 : ∀ ν, x - unit _ ν ∈ Z := fun ν => key _ ((CoreLean.dinf_sub_unit x ν).trans one_le_two)
  have h4 : ∀ ν, x - unit _ ν + unit _ μ ∈ Z := fun ν =>
    key _ ((dinf_triangle _ (x - unit _ ν) _).trans (Nat.add_le_add (CoreLean.dinf_add_unit _ μ) (CoreLean.dinf_sub_unit x ν)))
  refine ⟨⟨h0, h1 μ⟩, fun ν _ => ⟨⟨h0, h1 μ, h1 ν, h2 ν⟩, h3 ν, h4 ν, ?_, ?_⟩⟩
  · rw [sub_add_cancel]
    exact h0
  · rw [sub_add_eq_add_sub, sub_add_cancel]
    exact h1 μ

/-- **The neighbours of a site of the interior `X⁻` of a union `X` of cubes lie in `X`.** -/
theorem ef_mem_gset_of_mem_Xminus (hk : 1 ≤ S.k) {F : Finset (scaleGrid S n).Idx} {x z : Site (SequenceAverages.N0 S)} (hx : x ∈ Xminus S (gset S n F)) (hz : dinf z x ≤ 1) :
    S.ef z ∈ gset S n F := by
  have hN : 3 ≤ SequenceAverages.N0 S := by
    rw [N0_eq S]
    exact (S.three_le_L.trans (Nat.le_self_pow (by omega) _)).trans (Nat.le_mul_of_pos_left _ two_pos)
  rw [gset_eq_gcells] at hx ⊢
  have h1 := (PairTerms.mem_Xminus_iff (C := (gcells S n F : Set (Tor (ellT S.L S.mT)))) (fun c hc => gcells_subset_lat hn F hc) hN x).1 hx
    (fun i => (z i - x i).valMinAbs) (fun i => dinf_le_iff_vma.1 hz i)
  rwa [← ofs_vma x z] at h1

omit hn in
/-- **A set is readable** in a set which contains its sites and their neighbours. -/
theorem isReadable_of_neighbours {Y : Set (Tor (ellT S.L S.mT))} {X : Set (Site (SequenceAverages.N0 S))}
    (h : ∀ x ∈ X, ∀ z, dinf z x ≤ 1 → z ∈ RetainedSmallField.fineSet S Y) : IsReadable S Y X := by
  have h0 : ∀ x ∈ X, x ∈ RetainedSmallField.fineSet S Y := fun x hx => h x hx x (by rw [dinf_self]; exact Nat.zero_le 1)
  refine ⟨h0, fun μ x hx hx' => ⟨⟨h0 x hx, h0 _ hx'⟩, fun ν _ => ⟨⟨h0 x hx, h0 _ hx', h x hx _ (CoreLean.dinf_add_unit x ν), h _ hx' _ (CoreLean.dinf_add_unit _ ν)⟩,
    h x hx _ (CoreLean.dinf_sub_unit x ν), ?_, ?_, ?_⟩⟩⟩
  · rw [sub_add_eq_add_sub]
    exact h _ hx' _ (CoreLean.dinf_sub_unit _ ν)
  · rw [sub_add_cancel]
    exact h0 x hx
  · rw [sub_add_eq_add_sub, sub_add_cancel]
    exact h0 _ hx'

/-- **A set whose sites are, with a margin of two sites, within `r` sides of a union of cubes is readable** in its enlargement by `r` layers. -/
theorem isReadable_of_dinf {F : Finset (scaleGrid S n).Idx} {r : ℕ} {X : Set (Site (SequenceAverages.N0 S))}
    (h : ∀ x ∈ X, ∃ y, S.ef y ∈ gset S n F ∧ dinf x y + 2 ≤ r * (S.L ^ S.mM * S.L ^ n)) :
    IsReadable S (gset S n (Cubes.enlargeIter r F)) X := by
  have key : ∀ x ∈ X, ∀ z, dinf z x ≤ 2 → z ∈ RetainedSmallField.fineSet S (gset S n (Cubes.enlargeIter r F)) := fun x hx z hz => by
    obtain ⟨y, hy, hxy⟩ := h x hx
    exact mem_gset_enlarge hn hy ((dinf_triangle z x y).trans (by omega))
  exact ⟨fun x hx => key x hx x (by rw [dinf_self]; omega), fun μ x hx _ => isInteriorBond_of_near_two (key x hx) μ⟩

omit hn in
/-- A side has at least two sites. -/
theorem two_le_side (hM : 2 ≤ S.L ^ S.mM) (i : ℕ) : 2 ≤ S.L ^ S.mM * S.L ^ i := hM.trans (Nat.le_mul_of_pos_right _ (pow_pos S.Lpos i))

/-- **The interior of a set** in a union of cubes is readable in the enlargement by one layer. -/
theorem isReadable_Xminus (hM : 2 ≤ S.L ^ S.mM) {F : Finset (scaleGrid S n).Idx} {Z : Set (Tor (ellT S.L S.mT))} (hZ : Z ⊆ gset S n F) :
    IsReadable S (gset S n (Cubes.enlargeIter 1 F)) (Xminus S Z) :=
  isReadable_of_dinf hn fun x hx => ⟨x, hZ hx.1, by rw [dinf_self, one_mul]; exact two_le_side hM _⟩

/-- **The sites of cubes** which lie in a union of cubes of `π_n` form a readable set. -/
theorem isReadable_cubeSet (hM : 2 ≤ S.L ^ S.mM) {F : Finset (scaleGrid S n).Idx} {g : CubeGrid (SequenceAverages.N0 S)} {Y : Finset g.Idx}
    (hY : ∀ x, g.cubeOf x ∈ Y → S.ef x ∈ gset S n F) :
    IsReadable S (gset S n (Cubes.enlargeIter 1 F)) (CoreLean.WilsonLoop.cubeSet g Y) :=
  isReadable_of_dinf hn fun x hx => ⟨x, hY x hx, by rw [dinf_self, one_mul]; exact two_le_side hM _⟩

section Walks

omit hn

set_option hygiene false in
local notation "TT" => walkSeq S n mw hmw hC

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {hG : G.LieInput} {rM : ℝ} {F : ActNums} {hj : n + 1 ≤ S.k} {mw : ℕ} {hmw : mw ≤ (oldSeq S n).mM}
  {hC : RetainedBaseCells (oldSeq S n) mw} {γ CD : ℝ} {ΩD : Set (Tor (ellT S.L S.mT))} [Fact (S.IsWide ΩD)]
  {A : ActStep hG rM F hj hmw hC ΩD γ CD} {Sb : Set (Bd S n)}

/-- **The set `X^{(ρ)}`** of the walks of the range `ρ` is readable in the enlargement of `X` by `r` layers, if the range is less than `r` sides. -/
theorem isReadable_nearX (hM : 2 ≤ S.L ^ S.mM) {X : Finset (scaleGrid S (n + 1)).Idx} {rr : ℝ} {r : ℕ} (hr : 1 ≤ r)
    (h : (S.L : ℝ) ^ n * (rr + diamC (TT) F.RW) + 2 ≤ r * ((S.L : ℝ) ^ S.mM * (S.L : ℝ) ^ (n + 1))) :
    IsReadable S (gset S (n + 1) (Cubes.enlargeIter r X)) (A.nearX Sb rr X) := by
  refine isReadable_of_dinf hj fun x hx => ?_
  rcases hx with hx | ⟨b, hb, c, hc, hx⟩
  · exact ⟨x, hx.1, by rw [dinf_self]; exact (two_le_side hM _).trans (Nat.le_mul_of_pos_left _ hr)⟩
  · have h1 : (TT).Ω (n + 1) = ∅ := by
      show (if n + 1 ≤ n then S.Ω (n + 1) else ∅) = ∅
      simp
    have h0 : (TT).ef (BlockFormDirichlet.LayerBump.initialFine (TT) c) = levelPoint S n b.2 :=
      (BlockFormDirichlet.LayerBump.ef_initialFine _ c).trans (congrArg (fun q : ℕ × Tor (ellT S.L S.mT) × Fin 4 => q.2.1) hc).symm
    refine ⟨BlockFormDirichlet.LayerBump.initialFine (TT) c, Set.mem_of_eq_of_mem h0 hb.1.2.1, ?_⟩
    have h2 := ((TT).dF_ge_dinf h1 _ x).trans hx
    have h4 := (div_le_iff₀' (pow_pos (by exact_mod_cast S.Lpos) n : (0 : ℝ) < (S.L : ℝ) ^ n)).1 h2
    have h5 := h4.trans (by linarith only [h] : (S.L : ℝ) ^ n * (rr + diamC (TT) F.RW) ≤ r * ((S.L : ℝ) ^ S.mM * (S.L : ℝ) ^ (n + 1)) - 2)
    have h6 := le_sub_iff_add_le.1 h5
    have h7 : dinf (BlockFormDirichlet.LayerBump.initialFine (TT) c) x + 2 ≤ r * (S.L ^ S.mM * S.L ^ (n + 1)) := by exact_mod_cast h6
    exact (congrArg (· + 2) (dinf_comm _ _)).trans_le h7

end Walks

end CoreLean.WilsonLoop

end
