module

public import CoreLean.ParamLocH
public import CoreLean.ParamLocM

@[expose] public section

/-!
# `prop:parameter-field`(iv): helpers for the gradient on a component

The projections of the complement (`formP_compl`, `rowP_compl`, …), the lift of a triple with block-diagonal `H`
(`lift_formP`, `lift_formQ'`, `lift_rowP_congr`), the single forms at the bonds of `Z` as supported forms
(`single1_mem_space`), and the pairing of a lift of rows in `C` with currents whose compressions have equal `C`-parts
(`pair_lift_J`).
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
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "Torus" => Tor (ellT S.L S.mT)

omit [NeZero N] in
theorem formP_compl (C : Set Torus) (A : Forms) : formP Cᶜ A = formQ C A := by
  funext μ x; by_cases h : S.ef x ∈ C <;> simp [formP, formQ, h]

omit [NeZero N] in
theorem formQ_compl (C : Set Torus) (A : Forms) : formQ Cᶜ A = formP C A := by
  funext μ x; by_cases h : S.ef x ∈ C <;> simp [formP, formQ, h]

omit [NeZero N] in
theorem rowP_compl (Z C : Set Torus) (ν : retainedTripleSetRows (S := S) Z → Mat) :
    rowP Z Cᶜ ν = rowQ Z C ν := by
  funext c; by_cases h : c.val.1.2.1 ∈ C <;> simp [rowP, rowQ, h]

omit [NeZero N] in
theorem rowQ_compl (Z C : Set Torus) (ν : retainedTripleSetRows (S := S) Z → Mat) :
    rowQ Z Cᶜ ν = rowP Z C ν := by
  funext c; by_cases h : c.val.1.2.1 ∈ C <;> simp [rowP, rowQ, h]

/-- `π` on the rows commutes with the `C`-part. -/
theorem piFun_rowP (hG : G.LieInput) (Z C : Set Torus) (ν : retainedTripleSetRows (S := S) Z → Mat) :
    piFun hG (retainedTripleSetRows (S := S) Z) (rowP Z C ν) = rowP Z C (piFun hG (retainedTripleSetRows Z) ν) := by
  funext c
  show piProj hG (rowP Z C ν c) = rowP Z C (piFun hG (retainedTripleSetRows Z) ν) c
  by_cases h : c.val.1.2.1 ∈ C
  · simp only [rowP, h, ite_true]; rfl
  · simp only [rowP, h, ite_false]; simpa using proj_smul hG 0 (0 : Mat)

/-- **The lift of a triple with block-diagonal `H` is block-diagonal.** -/
theorem lift_formP (hG : G.LieInput) {Z C : Set Torus} (o : RetainedTripleSetOperators (S := S) hG Z)
    (hHb : ∀ ν, formP C (o.H ν).val = (o.H (rowP Z C ν)).val) (ν : retainedTripleSetRows (S := S) Z → Mat) :
    formP C (retainedTripleSetLift hG Z o ν) = retainedTripleSetLift hG Z o (rowP Z C ν) := by
  show formP C (o.H (piFun hG (retainedTripleSetRows Z) ν)).val =
    (o.H (piFun hG (retainedTripleSetRows Z) (rowP Z C ν))).val
  rw [hHb, piFun_rowP]

/-- **The lifts of rows in `C` of triples with equal `C`-blocks agree.** -/
theorem lift_rowP_congr (hG : G.LieInput) {Z C : Set Torus} (o o' : RetainedTripleSetOperators (S := S) hG Z)
    (hHC : ∀ ν, (o'.H (rowP Z C ν)).val = (o.H (rowP Z C ν)).val) (ν : retainedTripleSetRows (S := S) Z → Mat) :
    retainedTripleSetLift hG Z o' (rowP Z C ν) = retainedTripleSetLift hG Z o (rowP Z C ν) := by
  show (o'.H (piFun hG (retainedTripleSetRows Z) (rowP Z C ν))).val =
    (o.H (piFun hG (retainedTripleSetRows Z) (rowP Z C ν))).val
  rw [piFun_rowP, hHC]

/-- **A single form at a bond of `Z` with a value in `𝔤^c` is supported.** -/
theorem single1_mem_space (hG : G.LieInput) (Z : Set Torus) {μ : Fin 4} {z : Fine}
    (hz : z ∈ bondsOf (S.ef ⁻¹' Z) μ) {W : Mat} (hW : W ∈ G.lieC) :
    single1 μ z W ∈ retainedTripleFineSpace hG Z := by
  refine ⟨single1 μ z W, ?_⟩
  funext ν x
  show (bondsOf (S.ef ⁻¹' Z) ν).indicator (fun y => piProj hG (single1 μ z W ν y)) x = single1 μ z W ν x
  by_cases h : ν = μ ∧ x = z
  · obtain ⟨rfl, rfl⟩ := h
    rw [Set.indicator_of_mem hz]
    simp only [single1, Pi.single_eq_same]
    exact RelativeAverage.piProj_self hG hW
  · have h0 : single1 μ z W ν x = 0 := by
      unfold single1
      by_cases hν : ν = μ
      · subst hν
        have hx : x ≠ z := fun hx => h ⟨rfl, hx⟩
        simp [Pi.single_eq_of_ne hx]
      · simp [Pi.single_eq_of_ne hν]
    rw [h0]
    by_cases hb : x ∈ bondsOf (S.ef ⁻¹' Z) ν
    · rw [Set.indicator_of_mem hb, h0]; simpa using proj_smul hG 0 (0 : Mat)
    · exact Set.indicator_of_notMem hb _

/-- **The pairing of a lift of rows in `C` with the current** reads the `C`-part of its compression. -/
theorem pair_lift_J (hG : G.LieInput) {Z C : Set Torus} (o : RetainedTripleSetOperators (S := S) hG Z)
    (hHb : ∀ ν, formP C (o.H ν).val = (o.H (rowP Z C ν)).val) (J J' : Forms)
    (hJ : formP C (retainedTripleCompress hG Z J).val = formP C (retainedTripleCompress hG Z J').val)
    (ν : retainedTripleSetRows (S := S) Z → Mat) :
    pair1 (aC S) (retainedTripleSetLift hG Z o (rowP Z C ν)) J =
      pair1 (aC S) (retainedTripleSetLift hG Z o (rowP Z C ν)) J' := by
  have hrr : rowP Z C (rowP Z C ν) = rowP Z C ν := by
    funext c; by_cases h : c.val.1.2.1 ∈ C <;> simp [rowP, h]
  set W := o.H (piFun hG (retainedTripleSetRows Z) (rowP Z C ν))
  have hW : retainedTripleSetLift hG Z o (rowP Z C ν) = W.val := rfl
  have hfW : formP C W.val = W.val := by
    rw [← hW, lift_formP hG o hHb, hrr]
  rw [← pairForm1_apply, ← pairForm1_apply, hW, pairForm1_compress hG Z W J, pairForm1_compress hG Z W J',
    ← hfW, pairForm1_formP, pairForm1_formP, hJ]

end WalkFamilies
end CoreLean
