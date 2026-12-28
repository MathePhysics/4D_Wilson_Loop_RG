module

public import CoreLean.ParamFieldR
public import CoreLean.ParamLocG

@[expose] public section

/-!
# `prop:parameter-field`(iv): the operator `Δ^{(2)}` of a triple on a component

The value of `Δ^{(2)}A` at a bond is determined by its pairings with the single forms at the bond
(`pairForm1_single`, `proj_eq`), and by `symOp_spec` these are the values of the bilinear form at the single form. For a
bond starting in `C` the rows of the quadratic average with the single form lie in `C` (`quadRows_single`), the lifts
of such rows agree for triples with equal `C`-blocks, and their pairing with the current reads the `C`-part of the
compressed current. So the `C`-parts of the compressed values of `Δ^{(2)}` agree (`tripleSetQuadOp_formP`).
-/

open scoped Classical Matrix.Norms.L2Operator Matrix

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkLocal SequenceOperators ConcretePairing PairConcrete
  MultiscaleAverages Filter Topology

variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Torus" => Tor (ellT S.L S.mT)
local notation "logM" => fun W : (Matrix (Fin N) (Fin N) ℂ)ˣ => LogM (W : Matrix (Fin N) (Fin N) ℂ)

/-- The pairing with a single form is the trace at its bond. -/
theorem pairForm1_single (a : ℂ) (W : Forms) (μ : Fin 4) (z : Fine) (Y : Mat) :
    pairForm1 a (single1 μ z Y) W = a ^ 4 * ntr (Y * W μ z) := by
  rw [pairForm1_apply', Finset.sum_eq_single μ]
  · rw [wpair_apply, Finset.sum_eq_single z]
    · simp [single1]
    · intro w _ hw; simp [single1, Pi.single_eq_of_ne hw, ntr]
    · simp
  · intro ν _ hν
    rw [wpair_apply]
    refine Finset.sum_eq_zero fun w _ => ?_
    simp [single1, Pi.single_eq_of_ne hν, ntr]
  · simp

omit [NeZero N] in
/-- `formP` is self-adjoint for the pairing. -/
theorem pairForm1_formP (a : ℂ) (C : Set Torus) (A B : Forms) :
    pairForm1 a (formP C A) B = pairForm1 a A (formP C B) := by
  simp only [pairForm1_apply', wpair_apply]
  refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun x _ => ?_
  by_cases h : S.ef x ∈ C <;> simp [formP, h, ntr]

/-- A supported form pairs with a form as with its compression. -/
theorem pairForm1_compress (hG : G.LieInput) (Z : Set Torus) (A : retainedTripleFineSpace hG Z) (B : Forms) :
    pairForm1 (aC S) A.val B = pairForm1 (aC S) A.val (retainedTripleCompress hG Z B).val := by
  have h : piF1 hG (S.ef ⁻¹' Z) A.val = A.val := congrArg Subtype.val (retainedTripleCompress_self hG Z A)
  change _ = pairForm1 (aC S) A.val (piF1 hG (S.ef ⁻¹' Z) B)
  rw [← CriticalSequence.piF1_symm hG (S.ef ⁻¹' Z), h]

/-- **The `C`-parts of the compressed values of `Δ^{(2)}` agree** for configurations which agree on `C`, triples
with equal `C`-blocks, currents with equal `C`-parts of their compressions, and arguments with equal `C`-parts. -/
theorem tripleSetQuadOp_formP (hG : G.LieInput) {Z C : Set Torus}
    (hn : ∀ l, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l) (hRM : 2 * S.L ≤ S.R * S.L ^ S.mM)
    (hcubeP : ∀ b : retainedTripleSetRows Z, b.val.val.2.1 ∈ C → ∀ z : Fine, S.ef z ∈ retainedTripleSetCube b.val.val.2.1 → S.ef z ∈ C)
    (hcubeQ : ∀ b : retainedTripleSetRows Z, b.val.val.2.1 ∉ C → ∀ z : Fine, S.ef z ∈ retainedTripleSetCube b.val.val.2.1 → S.ef z ∉ C)
    (V V' : Config N (SequenceAverages.N0 S)) (hV : ∀ i x, S.ef x ∈ C → S.ef (x + unit _ i) ∈ C → V' i x = V i x)
    (h2 : ∀ b : retainedTripleSetRows Z, ContDiffAt ℂ 2 (remMap S (fun _ => True) logM V b.val) 0)
    (h2' : ∀ b : retainedTripleSetRows Z, ContDiffAt ℂ 2 (remMap S (fun _ => True) logM V' b.val) 0)
    {op op' : RetainedTripleSetOperators (S := S) hG Z}
    (hHb : ∀ ν, formP C (op.H ν).val = (op.H (rowP Z C ν)).val)
    (hHC : ∀ ν, (op'.H (rowP Z C ν)).val = (op.H (rowP Z C ν)).val)
    (J J' : Forms) (hJ : formP C (retainedTripleCompress hG Z J).val = formP C (retainedTripleCompress hG Z J').val)
    (x x' : Forms) (hxx : formP C x = formP C x') :
    formP C (retainedTripleCompress hG Z (retainedTripleSetQuadraticOperator hG Z V' J' op' x')).val =
      formP C (retainedTripleCompress hG Z (retainedTripleSetQuadraticOperator hG Z V J op x)).val := by
  -- the lifts of rows in `C` agree, and pair with the currents alike
  have hrowsP : ∀ y : Forms, ∀ {μ : Fin 4} {z : Fine}, S.ef z ∈ C → ∀ Y : Mat,
      rowP Z C (retainedTripleSetQuadratic Z V y (single1 μ z Y)) = retainedTripleSetQuadratic Z V y (single1 μ z Y) ∧
      rowP Z C (retainedTripleSetQuadratic Z V (single1 μ z Y) y) = retainedTripleSetQuadratic Z V (single1 μ z Y) y :=
    fun y μ z hz Y => by
      constructor <;> funext b <;> by_cases hb : b.val.val.2.1 ∈ C
      all_goals simp only [rowP, hb, ite_true, ite_false]
      · show 0 = C2 S (fun _ => True) logM V y (single1 μ z Y) b.val
        rw [C2_congr_support S V b.val hn (h2 b) y _ y 0 (fun _ _ => rfl) fun e he => by
          have hC : S.ef e.1 ∉ C := hcubeQ b hb e.1 (support_mem_cube hRM b he)
          exact single1_ne (fun h : e.1 = z => hC (by rw [h]; exact hz)) Y, map_zero]
        rfl
      · show 0 = C2 S (fun _ => True) logM V (single1 μ z Y) y b.val
        rw [C2_congr_support S V b.val hn (h2 b) _ y 0 y (fun e he => by
          have hC : S.ef e.1 ∉ C := hcubeQ b hb e.1 (support_mem_cube hRM b he)
          exact single1_ne (fun h : e.1 = z => hC (by rw [h]; exact hz)) Y) fun _ _ => rfl, map_zero]
        rfl
  have hlift : ∀ ν : retainedTripleSetRows Z → Mat, rowP Z C ν = ν →
      pairForm1 (aC S) (retainedTripleSetLift hG Z op' ν) J' = pairForm1 (aC S) (retainedTripleSetLift hG Z op ν) J := by
    intro ν hν
    have hp : piFun hG (retainedTripleSetRows Z) ν = rowP Z C (piFun hG (retainedTripleSetRows Z) ν) := by
      funext c
      show piProj hG (ν c) = rowP Z C (piFun hG (retainedTripleSetRows Z) ν) c
      by_cases hc : c.val.1.2.1 ∈ C
      · simp only [rowP, hc, ite_true]; rfl
      · have h0 : ν c = 0 := by rw [← hν]; simp [rowP, hc]
        simp only [rowP, hc, ite_false, h0]
        simpa using proj_smul hG 0 (0 : Mat)
    set μ₀ := piFun hG (retainedTripleSetRows Z) ν
    have e1 : retainedTripleSetLift hG Z op' ν = (op.H (rowP Z C μ₀)).val := by
      show (op'.H μ₀).val = _
      calc (op'.H μ₀).val = (op'.H (rowP Z C μ₀)).val := by rw [← hp]
        _ = _ := hHC _
    have e2 : retainedTripleSetLift hG Z op ν = (op.H (rowP Z C μ₀)).val := by
      show (op.H μ₀).val = _
      rw [← hp]
    have hrr : rowP Z C (rowP Z C μ₀) = rowP Z C μ₀ := by
      funext c; by_cases hc : c.val.1.2.1 ∈ C <;> simp [rowP, hc]
    have hfP : formP C (op.H (rowP Z C μ₀)).val = (op.H (rowP Z C μ₀)).val := by
      rw [hHb, hrr]
    rw [e1, e2, pairForm1_compress hG Z _ J', pairForm1_compress hG Z _ J, ← hfP, pairForm1_formP,
      pairForm1_formP, hJ]
  -- the bilinear forms agree at single forms at bonds of `C`
  have hβ : ∀ {μ : Fin 4} {z : Fine}, S.ef z ∈ C → ∀ Y : Mat,
      tripleSetQuadBilin hG Z V' J' op' x' (single1 μ z Y) = tripleSetQuadBilin hG Z V J op x (single1 μ z Y) ∧
      tripleSetQuadBilin hG Z V' J' op' (single1 μ z Y) x' = tripleSetQuadBilin hG Z V J op (single1 μ z Y) x := by
    intro μ z hz Y
    obtain ⟨q1, q2⟩ := quadRows_single hn hRM hcubeP hcubeQ V V' hV h2 h2' x x' hxx hz Y
    obtain ⟨r1, r2⟩ := hrowsP x hz Y
    rw [tripleSetQuadBilin_apply, tripleSetQuadBilin_apply, tripleSetQuadBilin_apply, tripleSetQuadBilin_apply,
      ← q1, ← q2, hlift _ r1, hlift _ r2]
    exact ⟨rfl, rfl⟩
  -- the compressed values at the bonds of `C`
  funext μ z
  by_cases hz : S.ef z ∈ C
  · simp only [formP, hz, ite_true]
    show (bondsOf (S.ef ⁻¹' Z) μ).indicator (fun y => piProj hG (retainedTripleSetQuadraticOperator hG Z V' J' op' x' μ y)) z =
      (bondsOf (S.ef ⁻¹' Z) μ).indicator (fun y => piProj hG (retainedTripleSetQuadraticOperator hG Z V J op x μ y)) z
    by_cases hb : z ∈ bondsOf (S.ef ⁻¹' Z) μ
    · rw [Set.indicator_of_mem hb, Set.indicator_of_mem hb]
      refine proj_eq hG (proj_mem hG _) fun W hW => ?_
      have hWs : Wᴴ ∈ G.lieC := GaugeGroup.conjTranspose_mem_lieC hW
      have ho := proj_orth hG (retainedTripleSetQuadraticOperator hG Z V J op x μ z) hW
      have hpair : ∀ (V₀ : Config N (SequenceAverages.N0 S)) (J₀ : Forms) (op₀ : RetainedTripleSetOperators hG Z)
          (y : Forms), (aC S) ^ 4 * ntr (Wᴴ * retainedTripleSetQuadraticOperator hG Z V₀ J₀ op₀ y μ z) =
          (2 : ℂ)⁻¹ * (tripleSetQuadBilin hG Z V₀ J₀ op₀ y (single1 μ z Wᴴ) +
            tripleSetQuadBilin hG Z V₀ J₀ op₀ (single1 μ z Wᴴ) y) := fun V₀ J₀ op₀ y => by
        rw [← pairForm1_single, pairForm1_symm, tripleSetQuadOp_eq, symOp_spec]
      have h4 : (aC S) ^ 4 ≠ 0 := pow_ne_zero 4 (aC_ne S)
      have heq : ntr (Wᴴ * retainedTripleSetQuadraticOperator hG Z V' J' op' x' μ z) =
          ntr (Wᴴ * retainedTripleSetQuadraticOperator hG Z V J op x μ z) := by
        apply mul_left_cancel₀ h4
        rw [hpair, hpair, (hβ hz Wᴴ).1, (hβ hz Wᴴ).2]
      rw [Matrix.mul_sub, ntr_sub, heq, ← ntr_sub, ← Matrix.mul_sub]
      exact ho
    · rw [Set.indicator_of_notMem hb, Set.indicator_of_notMem hb]
  · simp only [formP, hz, ite_false]

end WalkFamilies
end CoreLean
