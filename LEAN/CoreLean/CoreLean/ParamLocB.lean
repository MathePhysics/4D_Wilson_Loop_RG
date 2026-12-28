module

public import CoreLean.ParamCanonical
public import CoreLean.ParamLocA

@[expose] public section

/-!
# `prop:parameter-field`(iv): the linearising step is local

`tripleDcan_local`: two pairs whose lifts are block-diagonal with respect to `C` with equal `C`-blocks, and whose
remainders of the constraint at the rows of `C` agree on arguments with equal `C`-parts, while at the other rows the
remainder of the second pair reads the rest of its argument: their canonical linearising steps agree at the rows of
`C` for arguments with equal `C`-parts.
-/

open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkLocal SequenceOperators ConcretePairing PairConcrete
  MultiscaleAverages Filter Topology

variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Torus" => Tor (ellT S.L S.mT)
local notation "u[" A "]" => landauValueNorm (fun _ => 1) (-1) A

omit [NeZero N] in
theorem formP_sub (C : Set Torus) (A B : Forms) : formP C (A - B) = formP C A - formP C B := by
  funext μ x; by_cases h : S.ef x ∈ C <;> simp [formP, h]

omit [NeZero N] in
theorem formQ_sub (C : Set Torus) (A B : Forms) : formQ C (A - B) = formQ C A - formQ C B := by
  funext μ x; by_cases h : S.ef x ∈ C <;> simp [formQ, h]

omit [NeZero N] in
theorem rowP_glue (Z C : Set Torus) (ν ν' : retainedTripleSetRows (S := S) Z → Mat) :
    rowP Z C (rowP Z C ν + rowQ Z C ν') = rowP Z C ν := by
  funext c; by_cases h : c.val.1.2.1 ∈ C <;> simp [rowP, rowQ, h]

omit [NeZero N] in
theorem rowQ_glue (Z C : Set Torus) (ν ν' : retainedTripleSetRows (S := S) Z → Mat) :
    rowQ Z C (rowP Z C ν + rowQ Z C ν') = rowQ Z C ν' := by
  funext c; by_cases h : c.val.1.2.1 ∈ C <;> simp [rowP, rowQ, h]

omit [NeZero N] in
theorem rowP_rowQ (Z C : Set Torus) (ν : retainedTripleSetRows (S := S) Z → Mat) :
    rowP Z C (rowQ Z C ν) = 0 := by
  funext c; by_cases h : c.val.1.2.1 ∈ C <;> simp [rowP, rowQ, h]

omit [NeZero N] in
theorem formQ_eq_sub (C : Set Torus) (A : Forms) : formQ C A = A - formP C A := by
  rw [← formP_add_formQ C A]; funext μ x; by_cases h : S.ef x ∈ C <;> simp [formP, formQ, h]

/-- A lift which is block-diagonal: the `C`-part of `Hν` is `H` of the `C`-part of `ν`, and the rest of `Hν` is `H`
of the rest of `ν`. -/
theorem lift_formQ {hG : G.LieInput} {Z C : Set Torus}
    (H : (retainedTripleSetRows (S := S) Z → Mat) →ₗ[ℂ] retainedTripleFineSpace hG Z)
    (hH : ∀ ν, formP C (H ν).val = (H (rowP Z C ν)).val) (ν : retainedTripleSetRows (S := S) Z → Mat) :
    formQ C (H ν).val = (H (rowQ Z C ν)).val := by
  rw [formQ_eq_sub, hH]
  have e := congrArg (fun x => (H x).val) (rowP_add_rowQ Z C ν)
  simp only [map_add, Submodule.coe_add] at e
  rw [← e]
  abel

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {hG : G.LieInput} {Z : Set (Tor (ellT S.L S.mT))}
  {q₀ : E} {V V' : E → Config N (SequenceAverages.N0 S)}
  {s s' : E → Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S)}
  {op op' : E → RetainedTripleSetOperators hG Z}
  {β B θ γ c₄ κ κ' a₅ C₇ : ℝ}
  {D D' : E × retainedTripleFineSpace hG Z → (retainedTripleSetRows Z → Matrix (Fin N) (Fin N) ℂ)}

/-- **The canonical linearising step is local.** -/
theorem tripleDcan_local (C : Set Torus)
    (hFP : RetainedTripleSetFixedPointsAtD hG Z q₀ V s op β B θ γ c₄ κ κ' a₅ C₇ D)
    (hFP' : RetainedTripleSetFixedPointsAtD hG Z q₀ V' s' op' β B θ γ c₄ κ κ' a₅ C₇ D')
    (hHb : ∀ ν, formP C ((op q₀).H ν).val = ((op q₀).H (rowP Z C ν)).val)
    (hHb' : ∀ ν, formP C ((op' q₀).H ν).val = ((op' q₀).H (rowP Z C ν)).val)
    (hHC : ∀ ν, ((op' q₀).H (rowP Z C ν)).val = ((op q₀).H (rowP Z C ν)).val)
    (hRemP : ∀ Y Y' : Forms, formP C Y = formP C Y' →
      rowP Z C (retainedTripleSetRemainder Z (V' q₀) Y') = rowP Z C (retainedTripleSetRemainder Z (V q₀) Y))
    (hRemQ : ∀ Y Y' : Forms, formQ C Y = formQ C Y' →
      rowQ Z C (retainedTripleSetRemainder Z (V' q₀) Y) = rowQ Z C (retainedTripleSetRemainder Z (V' q₀) Y'))
    (A A' : retainedTripleFineSpace hG Z) (hAA : formP C A.val = formP C A'.val)
    (hA : u[A.val] ≤ retainedLinearisingRadius S.L c₄ κ κ' B)
    (hA' : u[A'.val] ≤ retainedLinearisingRadius S.L c₄ κ κ' B) :
    rowP Z C (tripleDcan hG Z (V' q₀) (op' q₀) (retainedLinearisingRadius S.L c₄ κ κ' B) A') =
      rowP Z C (tripleDcan hG Z (V q₀) (op q₀) (retainedLinearisingRadius S.L c₄ κ κ' B) A) := by
  set a₃ := retainedLinearisingRadius S.L c₄ κ κ' B
  rw [tripleDcan_eq_base hFP hA, tripleDcan_eq_base hFP' hA']
  have hFP0 := hFP
  have hFP0' := hFP'
  unfold RetainedTripleSetFixedPointsAtD RetainedTripleFixedPointsForAtD at hFP0 hFP0'
  obtain ⟨-, hEq, hLie, hb, -⟩ := hFP0.1 A hA
  obtain ⟨-, hEq', hLie', hb', hUni'⟩ := hFP0'.1 A' hA'
  set ν := D (q₀, A)
  set ν' := D' (q₀, A')
  have he : ν = retainedTripleSetRemainder Z (V q₀) (A - (op q₀).H ν).val := hEq.self_of_nhds
  have he' : ν' = retainedTripleSetRemainder Z (V' q₀) (A' - (op' q₀).H ν').val := hEq'.self_of_nhds
  set ν₁ := rowP Z C ν + rowQ Z C ν'
  -- the glued candidate solves the second problem
  have hP : formP C (A' - (op' q₀).H ν₁).val = formP C (A - (op q₀).H ν).val := by
    rw [Submodule.coe_sub, Submodule.coe_sub, formP_sub, formP_sub, hHb', rowP_glue, hHC, ← hHb, hAA]
  have hQ : formQ C (A' - (op' q₀).H ν₁).val = formQ C (A' - (op' q₀).H ν').val := by
    rw [Submodule.coe_sub, Submodule.coe_sub, formQ_sub, formQ_sub, lift_formQ _ hHb', lift_formQ _ hHb',
      rowQ_glue]
  have hfix : ν₁ = retainedTripleSetRemainder Z (V' q₀) (A' - (op' q₀).H ν₁).val := by
    rw [← rowP_add_rowQ Z C (retainedTripleSetRemainder Z (V' q₀) (A' - (op' q₀).H ν₁).val),
      hRemP _ _ hP.symm, hRemQ _ _ hQ, ← he, ← he']
  have hLie₁ : ∀ c, ν₁ c ∈ G.lieC := fun c => by
    by_cases h : c.val.1.2.1 ∈ C
    · simpa [ν₁, rowP, rowQ, h] using hLie c
    · simpa [ν₁, rowP, rowQ, h] using hLie' c
  have hb₁ : retainedTripleSetLayerNorm Z (fun _ => 1) ν₁ ≤ a₃ :=
    (layerNorm_glue_le Z C _ (fun _ => zero_le_one) ν ν').trans (max_le hb hb')
  have hν₁ := hUni' ν₁ hLie₁ hb₁ hfix
  rw [← hν₁, rowP_glue]

end WalkFamilies
end CoreLean
