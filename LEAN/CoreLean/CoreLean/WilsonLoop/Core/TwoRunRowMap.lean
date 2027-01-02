module

public import CoreLean.BlockInverseIV
public import CoreLean.GridBIW1
public import CoreLean.ParametrixI
public import CoreLean.WilsonLoop.Core.BlockSeminormKinds
public import CoreLean.WilsonLoop.Core.TwoRunRowEquiv
public import CoreLean.WilsonLoop.Core.TwoRunWalkSetting

/-!
# The data of two runs on their common layers

The map `Π` on data (`SeqDom.IsLocalShift.rowMap`) is the identity, read on the common layers of the
two runs.  It is a linear equivalence, it preserves the block norms, and it carries the
multiplications by the partition functions, the restrictions to the bonds of a cube and the
complement terms of run B to those of run A.

## Main definitions

* `SeqDom.IsLocalShift.rowMapEquiv`: the map `Π` on data as a linear equivalence.

## Main statements

* `SeqDom.IsLocalShift.blk_rowMap`: `Π` preserves the block norms.
* `SeqDom.IsLocalShift.rowMap_hMul`, `rowMap_restrBonds`, `IsTorusStep.rowMap_zop`: the operators
  which correspond.
* `SeqDom.IsLocalShift.IsTorusStep.mem_sBonds_iff`: the bonds of the same cube correspond.
* `blk_hMul_le`: multiplications by numbers in `[-1, 1]` do not increase the block norms of the
  data.

## References

* Supplement `def:two-run-step`, `def:two-run-families`, `lem:two-run-calculus`(ii).
* Core `def:block-bounds`(iii), `lem:partition-of-unity`, `lem:block-inverse-walks`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal WalkFamilies WilsonLoop
  BlockFormDirichlet.LayerBump

variable {N : ℕ} [NeZero N]

/-! ### Contractions of the data of one run -/

namespace WilsonLoop

section OneRun

variable {S : SeqDom} {U : Config N (SequenceAverages.N0 S)} {h : LBond S → ℝ}
  (f : LBond S → Matrix (Fin N) (Fin N) ℂ) (y : Bp S) (X : Set (Site (SequenceAverages.N0 S)))

/-- Multiplications by numbers in `[-1, 1]` do not increase the block norms of the data (Core
`def:block-bounds`(iii)). -/
theorem blk_hMul_le (hh : ∀ c, |h c| ≤ 1) :
    (dataKind S).blk U (hMul h f) y ≤ (dataKind S).blk U f y :=
  dataKind_blk_le S U _ y (fun c hc ↦ by
    rw [hMul_apply, norm_smul, Complex.norm_real, Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hh c)).trans (le_dataKind_blk S U f hc))
    (dataKind_blk_nonneg S U f y)

theorem rest_hMul : (dataKind S).rest X (hMul h f) = hMul h ((dataKind S).rest X f) := by
  funext c
  simp only [dataKind, hMul_apply]
  split_ifs <;> simp

omit [NeZero N] in
/-- **The bonds of a cube** (the sets `S_□` of Core `lem:block-inverse-walks`(ii)) where all layers
have one positive scale: those with the first end in `□̃⁰`.  The ends of such bonds lie in the
Dirichlet domain. -/
theorem _root_.CoreLean.Lattices.SeqDom.IsFull.mem_sBonds_iff {n : ℕ} (h : S.IsFull n) (hn : 1 ≤ n)
    {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R} {ΩD : Set (Tor (ellT S.L S.mT))}
    [hW : Fact (S.IsWide ΩD)] {q : Cube S hM hR} {c : LBond S} :
    c ∈ sBonds (sq0 (ΩD := ΩD) q) ↔ initialFine S c ∈ enl q 0 := by
  classical
  exact ⟨fun h ↦ (mem_sBonds_sq0 h).2, fun hc ↦ ⟨GridMaps.WGrid.retained_of_isWide hR hW.out c
    ((h.isLayerBond_iff.1 c.2).1 ▸ hn : 1 ≤ c.1.1),
      Finset.mem_filter.2 ⟨Finset.mem_univ _, hc⟩⟩⟩

end OneRun

end WilsonLoop

/-! ### The two runs -/

namespace Lattices.SeqDom.IsLocalShift

variable {A : SeqDom} {sh : A.IsLocalShift} (hE : sh.E = Set.univ)

variable (sh) in
/-- **The map `Π` on data as a linear equivalence**: the two runs have the same bonds of the layers
(Supplement `def:two-run-families`). -/
def rowMapEquiv : (LBond sh.fine → Matrix (Fin N) (Fin N) ℂ) ≃ₗ[ℂ]
    (LBond A → Matrix (Fin N) (Fin N) ℂ) :=
  LinearEquiv.funCongrLeft ℂ _ (Equiv.ofBijective _ (sh.layerBond_bijective hE))

omit [NeZero N] in
@[simp]
theorem rowMapEquiv_apply (f : LBond sh.fine → Matrix (Fin N) (Fin N) ℂ) :
    sh.rowMapEquiv hE f = sh.rowMap hE f :=
  rfl

/-- The first end of a bond of the common layers is the same point in the two runs (Supplement
`def:two-run-step`). -/
theorem ef_initialFine_layerBond (c : LBond A) :
    sh.fine.ef (initialFine sh.fine (sh.layerBond hE c)) = A.ef (initialFine A c) := by
  rw [ef_initialFine, ef_initialFine]
  rfl

theorem layerBond_ac (c : LBond A) : (sh.layerBond hE c).ac = c.ac :=
  A.sp_shift c.1.1

/-- **The map `Π` preserves the block norms of the data** (Supplement `def:two-run-families`). -/
theorem blk_rowMap (hRM : A.L ≤ A.R * A.L ^ A.mM) {U : Config N (SequenceAverages.N0 A)}
    {U' : Config N (SequenceAverages.N0 sh.fine)} {y : Bp A} {z : Bp sh.fine}
    (hz : sh.fine.ef z.1 = A.ef y.1) (f : LBond sh.fine → Matrix (Fin N) (Fin N) ℂ) :
    (dataKind A).blk U (sh.rowMap hE f) y = (dataKind sh.fine).blk U' f z := by
  have hinj : Function.Injective A.ef := fun _ _ h ↦ GridMaps.ef_inj h
  have hinj' : Function.Injective sh.fine.ef := fun _ _ h ↦ GridMaps.ef_inj h
  have key (c : LBond A) : layerInitialCenter (sh.layerBond hE c) = z ↔
      layerInitialCenter c = y := by
    rw [Subtype.ext_iff, Subtype.ext_iff, layerInitialCenter_val A hRM,
      layerInitialCenter_val sh.fine hRM, ← hinj.eq_iff, ← hinj'.eq_iff,
      ef_initialFine_layerBond, hz]
  refine le_antisymm (dataKind_blk_le A U _ y (fun c hc ↦ ?_) (dataKind_blk_nonneg _ _ _ _))
    (dataKind_blk_le sh.fine U' _ z (fun c hc ↦ ?_) (dataKind_blk_nonneg _ _ _ _))
  · exact le_dataKind_blk sh.fine U' f ((key c).2 hc)
  · obtain ⟨c, rfl⟩ := sh.layerBond_surjective hE c
    exact le_dataKind_blk A U (sh.rowMap hE f) ((key c).1 hc)

/-- `Π` carries the multiplications by the same numbers to each other (Supplement
`lem:two-run-calculus`(ii)). -/
theorem rowMap_hMul {h : LBond A → ℝ} {h' : LBond sh.fine → ℝ}
    (hh : ∀ c, h' (sh.layerBond hE c) = h c) (f : LBond sh.fine → Matrix (Fin N) (Fin N) ℂ) :
    sh.rowMap hE (hMul h' f) = hMul h (sh.rowMap hE f) := by
  funext c
  rw [hMul_apply, rowMap, hMul_apply, hh]
  rfl

/-- `Π` carries the restrictions to the same bonds to each other (Supplement
`lem:two-run-calculus`(ii)). -/
theorem rowMap_restrBonds {T : Set (LBond A)} {T' : Set (LBond sh.fine)}
    (hT : ∀ c, sh.layerBond hE c ∈ T' ↔ c ∈ T) (f : LBond sh.fine → Matrix (Fin N) (Fin N) ℂ) :
    sh.rowMap hE (restrBonds T' f) = restrBonds T (sh.rowMap hE f) := by
  classical
  funext c
  rw [restr_apply, rowMap, restr_apply]
  exact if_congr (hT c) rfl rfl

namespace IsTorusStep

variable {n : ℕ} {hM : 12 ≤ A.L ^ A.mM} {hR : 12 * A.L ≤ A.R} {ΩD : Set (Tor (ellT A.L A.mT))}
  {hD : GridDirichlet A hM hR ΩD} {hD' : GridDirichlet sh.fine hM hR ΩD} {q : Cube A hM hR}
  {q' : Cube sh.fine hM hR}

/-- **The bonds of the same cube correspond** (Supplement `lem:two-run-calculus`(ii); the sets `S_□`
of Core `lem:block-inverse-walks`(ii)). -/
theorem mem_sBonds_iff [Fact (A.IsWide ΩD)] [Fact (sh.fine.IsWide ΩD)]
    (hn : sh.IsTorusStep n) (hqq : IsSameCube sh q q') (c : LBond A) :
    sh.layerBond hE c ∈ sBonds (sq0 (S := sh.fine) (ΩD := ΩD) q') ↔
      c ∈ sBonds (sq0 (ΩD := ΩD) q) := by
  rw [hn.isFull.mem_sBonds_iff hn.one_le, hn.isFull_fine.mem_sBonds_iff (Nat.succ_pos n)]
  exact hqq.mem_enl_iff_of_ef_eq 0 (ef_initialFine_layerBond hE c)

/-- The weights `h̄_□` of the bonds (Core `lem:block-inverse-walks`(iii)) of the same cube agree. -/
theorem biHbar_eq [Fact (A.IsWide ΩD)] [Fact (sh.fine.IsWide ΩD)] (hn : sh.IsTorusStep n)
    (hqq : IsSameCube sh q q') (c : LBond A) :
    biHbar hD' q' (sh.layerBond hE c) = biHbar hD q c :=
  hn.hWDir_eq hqq (ef_initialFine_layerBond hE c)

/-- **`Π` carries the complement terms of the same cube to each other** (Supplement
`lem:two-run-calculus`(ii); the terms `𝒵_□` of Core `lem:block-inverse-walks`): they have no
defect. -/
theorem rowMap_zop {G : GaugeGroup N} (hG : G.LieInput) (m : ℝ) (hn : sh.IsTorusStep n)
    (hqq : IsSameCube sh q q') (f : LBond sh.fine → Matrix (Fin N) (Fin N) ℂ) :
    sh.rowMap hE (zop hG m hD' q' f) = zop hG m hD q (sh.rowMap hE f) := by
  funext c
  rw [zop_apply, rowMap, zop_apply]
  have hz : zcoef m hD' q' (sh.layerBond hE c) = zcoef m hD q c := by
    rw [zcoef, zcoef, hn.hWDir_eq hqq (ef_initialFine_layerBond hE c), layerBond_ac]
  rw [hz]
  rfl

end IsTorusStep

end Lattices.SeqDom.IsLocalShift

end CoreLean
