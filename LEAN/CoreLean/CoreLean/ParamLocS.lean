module

public import CoreLean.KindsData
public import CoreLean.ParamLocA

@[expose] public section

/-!
# `prop:parameter-field`(iv): the projections of the inputs of the operators

The `C`-part of data on the bonds of the layers (`dataP`) and of sources in divergence form (`divP`), as continuous
linear maps, with the properties `opParam_formP` and `opParam_congr_C` require of them on the restrictions of the
kinds (`dataP_rest_in`, `dataP_rest_out`, `divP_rest_in`, `divP_rest_out`); the extension by zero of the `C`-part of
rows (`extRows_rowP`); and the `C`-part of a compression as the compression on `Z ∩ C` (`formP_compress`).
-/

open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkLocal SequenceOperators ConcretePairing PairConcrete
  MultiscaleAverages Filter Topology

variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Torus" => Tor (ellT S.L S.mT)
local notation "Src" => Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S)

/-- The `C`-part of data on the bonds of the layers. -/
def dataP (C : Set Torus) : (LBond S → Mat) →L[ℂ] (LBond S → Mat) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun ν c => if c.1.2.1 ∈ C then ν c else 0
      map_add' := fun ν ν' => by funext c; by_cases h : c.1.2.1 ∈ C <;> simp [h]
      map_smul' := fun a ν => by funext c; by_cases h : c.1.2.1 ∈ C <;> simp [h] }

theorem dataP_apply (C : Set Torus) (ν : LBond S → Mat) (c : LBond S) :
    dataP (N := N) C ν c = if c.1.2.1 ∈ C then ν c else 0 := rfl

theorem extRows_rowP (Z C : Set Torus) (ν : retainedTripleSetRows (S := S) Z → Mat) :
    extRows Z (rowP Z C ν) = dataP C (extRows Z ν) := by
  funext c
  rw [dataP_apply]
  unfold extRows rowP
  by_cases hZ : c ∈ retainedTripleSetRows (S := S) Z <;> by_cases hC : c.1.2.1 ∈ C <;> simp [hZ, hC]

theorem dataP_rest_in (C : Set Torus) (X : Set Fine) (hX : X ⊆ S.ef ⁻¹' C) (ν : LBond S → Mat) :
    (dataKind (N := N) S).rest X (dataP C ν) = (dataKind S).rest X ν := by
  funext c
  show (if BlockFormDirichlet.LayerBump.initialFine S c ∈ X then dataP C ν c else 0) =
    if BlockFormDirichlet.LayerBump.initialFine S c ∈ X then ν c else 0
  by_cases h : BlockFormDirichlet.LayerBump.initialFine S c ∈ X
  · have hC : c.1.2.1 ∈ C := by
      have := hX h
      rwa [Set.mem_preimage, BlockFormDirichlet.LayerBump.ef_initialFine] at this
    simp [h, dataP_apply, hC]
  · simp [h]

theorem dataP_rest_out (C : Set Torus) (X : Set Fine) (hX : Disjoint X (S.ef ⁻¹' C)) (ν : LBond S → Mat) :
    (dataKind (N := N) S).rest X (dataP C ν) = 0 := by
  funext c
  show (if BlockFormDirichlet.LayerBump.initialFine S c ∈ X then dataP C ν c else 0) = 0
  by_cases h : BlockFormDirichlet.LayerBump.initialFine S c ∈ X
  · have hC : c.1.2.1 ∉ C := by
      intro hc
      have hmem : BlockFormDirichlet.LayerBump.initialFine S c ∈ S.ef ⁻¹' C := by
        rw [Set.mem_preimage, BlockFormDirichlet.LayerBump.ef_initialFine]; exact hc
      exact Set.disjoint_left.1 hX h hmem
    simp [h, dataP_apply, hC]
  · simp [h]

/-- The `C`-part of a source in divergence form. -/
def divP (C : Set Torus) : Src →L[ℂ] Src :=
  LinearMap.toContinuousLinearMap
    { toFun := fun s => (fun μ ν x => if S.ef x ∈ C then s.1 μ ν x else 0,
        fun x => if S.ef x ∈ C then s.2.1 x else 0, formP C s.2.2)
      map_add' := fun s s' => by
        refine Prod.ext (funext fun μ => funext fun ν => funext fun x => ?_)
          (Prod.ext (funext fun x => ?_) (funext fun μ => funext fun x => ?_)) <;>
          by_cases h : S.ef x ∈ C <;> simp [h, formP]
      map_smul' := fun a s => by
        refine Prod.ext (funext fun μ => funext fun ν => funext fun x => ?_)
          (Prod.ext (funext fun x => ?_) (funext fun μ => funext fun x => ?_)) <;>
          by_cases h : S.ef x ∈ C <;> simp [h, formP] }

omit [NeZero N] in
theorem divP_apply (C : Set Torus) (s : Src) :
    divP (N := N) C s = (fun μ ν x => if S.ef x ∈ C then s.1 μ ν x else 0,
      fun x => if S.ef x ∈ C then s.2.1 x else 0, formP C s.2.2) := rfl

omit [NeZero N] in
theorem divP_zero_zero (C : Set Torus) (g : Forms) :
    divP (N := N) C ((0 : Form2 N (SequenceAverages.N0 S)), (0 : Form0 N (SequenceAverages.N0 S)), g) =
      (0, 0, formP C g) := by
  rw [divP_apply]
  refine Prod.ext (funext fun μ => funext fun ν => funext fun x => ?_) (Prod.ext (funext fun x => ?_) rfl) <;>
    by_cases h : S.ef x ∈ C <;> simp [h]

omit [NeZero N] in
theorem divP_rest_in (β : ℝ) (C : Set Torus) (X : Set Fine) (hX : X ⊆ S.ef ⁻¹' C) (s : Src) :
    (divKind (N := N) (S := S) β).rest X (divP C s) = (divKind β).rest X s := by
  show ((fun μ ν x => if x ∈ X then (divP C s).1 μ ν x else 0), (fun x => if x ∈ X then (divP C s).2.1 x else 0),
    fun μ x => if x ∈ X then (divP C s).2.2 μ x else 0) =
    ((fun μ ν x => if x ∈ X then s.1 μ ν x else 0), (fun x => if x ∈ X then s.2.1 x else 0),
    fun μ x => if x ∈ X then s.2.2 μ x else 0)
  rw [divP_apply]
  have hd : ∀ y ∈ X, S.ef y ∈ C := fun y hy => hX hy
  refine Prod.ext (funext fun μ => funext fun ν => funext fun x => ?_)
    (Prod.ext (funext fun x => ?_) (funext fun μ => funext fun x => ?_)) <;>
    by_cases h : x ∈ X <;> simp [h, formP, hd]

omit [NeZero N] in
theorem divP_rest_out (β : ℝ) (C : Set Torus) (X : Set Fine) (hX : Disjoint X (S.ef ⁻¹' C)) (s : Src) :
    (divKind (N := N) (S := S) β).rest X (divP C s) = 0 := by
  show ((fun μ ν x => if x ∈ X then (divP C s).1 μ ν x else 0), (fun x => if x ∈ X then (divP C s).2.1 x else 0),
    fun μ x => if x ∈ X then (divP C s).2.2 μ x else 0) = 0
  rw [divP_apply]
  have hd : ∀ y ∈ X, S.ef y ∉ C := fun y hy hC => Set.disjoint_left.1 hX hy hC
  refine Prod.ext (funext fun μ => funext fun ν => funext fun x => ?_)
    (Prod.ext (funext fun x => ?_) (funext fun μ => funext fun x => ?_)) <;>
    by_cases h : x ∈ X <;> simp [h, formP, hd]

omit [NeZero N] in
/-- **The `C`-part of a compression is the compression on `Z ∩ C`** when no bond of `Z` leaves `C`. -/
theorem formP_compress (hG : G.LieInput) {Z C : Set Torus}
    (hZC : ∀ (x : Fine) (μ : Fin 4), S.ef x ∈ Z → S.ef (x + unit _ μ) ∈ Z → S.ef x ∈ C → S.ef (x + unit _ μ) ∈ C)
    (X : Forms) : formP C (retainedTripleCompress hG Z X).val = (retainedTripleCompress hG (Z ∩ C) X).val := by
  funext μ x
  show formP C (piF1 hG (S.ef ⁻¹' Z) X) μ x = (bondsOf (S.ef ⁻¹' (Z ∩ C)) μ).indicator (fun y => piProj hG (X μ y)) x
  have hR : (piF1 hG (S.ef ⁻¹' Z) X) μ x = (bondsOf (S.ef ⁻¹' Z) μ).indicator (fun y => piProj hG (X μ y)) x := rfl
  by_cases hx : S.ef x ∈ C
  · simp only [formP, hx, ite_true]
    rw [hR]
    by_cases hb : x ∈ bondsOf (S.ef ⁻¹' Z) μ
    · have hb' : x ∈ bondsOf (S.ef ⁻¹' (Z ∩ C)) μ := ⟨⟨hb.1, hx⟩, ⟨hb.2, hZC x μ hb.1 hb.2 hx⟩⟩
      rw [Set.indicator_of_mem hb', Set.indicator_of_mem hb]
    · have hb' : x ∉ bondsOf (S.ef ⁻¹' (Z ∩ C)) μ := fun h => hb ⟨h.1.1, h.2.1⟩
      rw [Set.indicator_of_notMem hb', Set.indicator_of_notMem hb]
  · simp only [formP, hx, ite_false]
    have hb' : x ∉ bondsOf (S.ef ⁻¹' (Z ∩ C)) μ := fun h => hx h.1.2
    exact (Set.indicator_of_notMem hb' _).symm

end WalkFamilies
end CoreLean
