module

public import CoreLean.RetainedCubePairOperatorLocality
public import CoreLean.RetainedTripleSetLocality
public import CoreLean.ParamLocA
public import CoreLean.RetainedBondProjection
public import CoreLean.WilsonLoop.Core.RetainedSupportUniv
public import CoreLean.P3B8

@[expose] public section

/-!
# `prop:parameter-field`(iv): the remainder of the constraint is local

The remainder `𝖢` at a row `b` reads the configuration on the bonds of the cube `C_{b₋}` of its initial point (through
the averaging cone, `row_cone`) and its argument on the support of the average of the row
(`layer_remMap_congr_support`, `Qat_congrB`): `remainder_row_congr`. If the cubes of the rows in `C` lie in `C` and those
of the other rows are disjoint from `C`, the remainders of two configurations which agree on the bonds of `C` agree at
the rows of `C` on arguments with equal `C`-parts (`remainder_rowP`), and the rest of the remainder reads the rest of
its argument (`remainder_rowQ`).
-/

open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators PairConcrete
  SmallFieldBlocks SFBounds SFLocality BlockFormDirichlet BlockFormDirichlet.LayerBump
  RetainedVariational MultiscaleAverages

variable {N : ℕ} [NeZero N] {S : SeqDom}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => Matˣ
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "Torus" => Tor (ellT S.L S.mT)
local notation "logUnit" => (fun W : GLN => LogM (W : Mat))

/-- **The averaging cone of a row lies on the bonds of the cube of its initial point.** -/
theorem row_cone {Z : Set Torus} (hn : ∀ l, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l)
    (hRM : 2 * S.L ≤ S.R * S.L ^ S.mM) (b : retainedTripleSetRows Z) {P : Fin 4 → Fine → Prop}
    (hP : ∀ i x, x ∈ bondsOf (S.ef ⁻¹' retainedTripleSetCube b.val.val.2.1) i → P i x) :
    ConeB (hS S) S.mT S.k P b.val.scale b.val.val.2.2 (crd S b.val.scale b.val.val.2.1) := by
  have hRegion (x : Fine) (hx : x ∈ rowBox S b.val) : S.ef x ∈ retainedTripleSetCube b.val.val.2.1 :=
    (retainedTripleSet_row_box hRM b hx).2
  have hCone := coneB_Xc S hn (rowIndex_mem S b.val)
    (fun i x hx hx' => hP i x
      ⟨hRegion x (Xc_subset_rowBox S b.val hx), hRegion _ (Xc_subset_rowBox S b.val hx')⟩)
  rwa [ef_initialFine] at hCone

/-- **The remainder at a row** reads the configuration on the cube of its initial point and its argument on the
support of the average of the row. -/
theorem remainder_row_congr {Z : Set Torus} (hn : ∀ l, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l)
    (hRM : 2 * S.L ≤ S.R * S.L ^ S.mM) (V V' : Cfg) (b : retainedTripleSetRows Z)
    (hV : ∀ i x, x ∈ bondsOf (S.ef ⁻¹' retainedTripleSetCube b.val.val.2.1) i → V i x = V' i x)
    (Y Y' : Forms) (hY : ∀ e ∈ layerAverageSupport S b.val, Y e.2 e.1 = Y' e.2 e.1) :
    retainedTripleSetRemainder Z V Y b = retainedTripleSetRemainder Z V' Y' b := by
  have hCone := row_cone hn hRM b hV
  have hRem : remMap S (fun _ => True) logUnit V b.val Y = remMap S (fun _ => True) logUnit V' b.val Y' := by
    have h1 : remMap S (fun _ => True) logUnit V b.val Y = remMap S (fun _ => True) logUnit V' b.val Y :=
      retained_pair_Bseq_local V V' (aC S • Y) hn _ _ _ hCone
    rw [h1]
    exact layer_remMap_congr_support S V' b.val hn Y Y' hY
  have hQ : Qseq S (fun _ => True) logUnit V Y b.val = Qseq S (fun _ => True) logUnit V' Y' b.val := by
    have h1 : Qseq S (fun _ => True) logUnit V Y b.val = Qseq S (fun _ => True) logUnit V' Y b.val := by
      rw [Qseq_apply, Qseq_apply]
      exact Qcomp_local hn V V' Y _ _ _ hCone
    rw [h1, qseq_rowIndex, qseq_rowIndex]
    exact Qat_congrB S hn V' Y Y' (rowIndex_mem S b.val) hY
  change (b.val.ac : ℂ)⁻¹ • (remMap S (fun _ => True) logUnit V b.val Y -
      RemainderLink.Lseq S (fun _ => True) logUnit V b.val Y) =
    (b.val.ac : ℂ)⁻¹ • (remMap S (fun _ => True) logUnit V' b.val Y' -
      RemainderLink.Lseq S (fun _ => True) logUnit V' b.val Y')
  rw [hRem, RemainderLink.Lseq_apply, RemainderLink.Lseq_apply, hQ]

/-- The support of the average of a row lies in the cube of its initial point. -/
theorem support_mem_cube {Z : Set Torus} (hRM : 2 * S.L ≤ S.R * S.L ^ S.mM) (b : retainedTripleSetRows Z)
    {e : Fine × Fin 4} (he : e ∈ layerAverageSupport S b.val) : S.ef e.1 ∈ retainedTripleSetCube b.val.val.2.1 :=
  (retainedTripleSet_row_box hRM b (Xc_subset_rowBox S b.val (Finset.mem_filter.1 he).2.1)).2

/-- **The remainder at the rows of `C`** is that of a configuration which agrees on the bonds of `C`, at arguments with
equal `C`-parts. -/
theorem remainder_rowP {Z C : Set Torus} (hn : ∀ l, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l)
    (hRM : 2 * S.L ≤ S.R * S.L ^ S.mM)
    (hcube : ∀ b : retainedTripleSetRows Z, b.val.val.2.1 ∈ C → ∀ z : Fine, S.ef z ∈ retainedTripleSetCube b.val.val.2.1 → S.ef z ∈ C)
    (V V' : Cfg) (hV : ∀ i x, S.ef x ∈ C → S.ef (x + unit _ i) ∈ C → V' i x = V i x)
    (Y Y' : Forms) (hY : WalkFamilies.formP C Y = WalkFamilies.formP C Y') :
    WalkFamilies.rowP Z C (retainedTripleSetRemainder Z V' Y') =
      WalkFamilies.rowP Z C (retainedTripleSetRemainder Z V Y) := by
  funext b
  by_cases hb : b.val.val.2.1 ∈ C
  · simp only [WalkFamilies.rowP, hb, ite_true]
    refine remainder_row_congr hn hRM V' V b (fun i x hx => hV i x (hcube b hb x hx.1) (hcube b hb _ hx.2)) Y' Y
      fun e he => ?_
    have hC := hcube b hb e.1 (support_mem_cube hRM b he)
    have := congrFun (congrFun hY e.2) e.1
    simp only [WalkFamilies.formP, hC, ite_true] at this
    exact this.symm
  · simp only [WalkFamilies.rowP, hb, ite_false]

/-- **The remainder at the other rows** reads the rest of its argument. -/
theorem remainder_rowQ {Z C : Set Torus} (hn : ∀ l, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l)
    (hRM : 2 * S.L ≤ S.R * S.L ^ S.mM)
    (hcube : ∀ b : retainedTripleSetRows Z, b.val.val.2.1 ∉ C → ∀ z : Fine, S.ef z ∈ retainedTripleSetCube b.val.val.2.1 → S.ef z ∉ C)
    (V : Cfg) (Y Y' : Forms) (hY : WalkFamilies.formQ C Y = WalkFamilies.formQ C Y') :
    WalkFamilies.rowQ Z C (retainedTripleSetRemainder Z V Y) =
      WalkFamilies.rowQ Z C (retainedTripleSetRemainder Z V Y') := by
  funext b
  by_cases hb : b.val.val.2.1 ∈ C
  · simp only [WalkFamilies.rowQ, hb, ite_true]
  · simp only [WalkFamilies.rowQ, hb, ite_false]
    refine remainder_row_congr hn hRM V V b (fun _ _ _ => rfl) Y Y' fun e he => ?_
    have hC : S.ef e.1 ∉ C := hcube b hb e.1 (support_mem_cube hRM b he)
    have := congrFun (congrFun hY e.2) e.1
    simp only [WalkFamilies.formQ, hC, ite_false] at this
    exact this

end CoreLean.WalkLocal
