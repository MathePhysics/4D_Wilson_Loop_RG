module

public import CoreLean.RetainedTripleSetTransposeRows
public import Mathlib.Tactic.Monotonicity.Lemmas
public import HaarChartDensity
public import HaarChartDensity.ChangeOfVariables
public import Mathlib.Algebra.Order.Archimedean.Real.Hom
public import Mathlib.MeasureTheory.Integral.TorusIntegral
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.RingTheory.Etale.Weakly
public import Mathlib.RingTheory.PicardGroup
public import Mathlib.Topology.Algebra.Star.Unitary

@[expose] public section

/-!
# `prop:parameter-field`(iv): the projections onto a component and the linearising step

For a set `C` of points of the torus: `formP C` keeps the bonds which start in `C`, `rowP C` the rows whose initial
point lies in `C`, `spaceP` is `formP` on the supported space. A form glued from the `C`-part of one form and the rest
of another has its value norm at most the larger of the two (`landauValueNorm_glue_le`), and so has a glued row
function (`layerNorm_glue_le`). If the remainder of the constraint at the rows of `C` reads the `C`-part of its argument
and the pair near `C`, and at the other rows the rest of its argument, and the lifts are block-diagonal with equal
`C`-blocks, then the canonical linearising steps of two pairs agree at the rows of `C` for arguments with equal
`C`-parts (`tripleDcan_local`): the glued candidate solves the second problem and is unique in its ball.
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

/-- The `C`-part of a form: the bonds which start in `C`. -/
def formP (C : Set Torus) (A : Forms) : Forms := fun μ x => if S.ef x ∈ C then A μ x else 0

/-- The rest of a form: the bonds which do not start in `C`. -/
def formQ (C : Set Torus) (A : Forms) : Forms := fun μ x => if S.ef x ∈ C then 0 else A μ x

/-- The `C`-part of a function on the rows of `Z`. -/
def rowP (Z C : Set Torus) (ν : retainedTripleSetRows (S := S) Z → Mat) : retainedTripleSetRows (S := S) Z → Mat :=
  fun c => if c.val.1.2.1 ∈ C then ν c else 0

/-- The rest of a function on the rows of `Z`. -/
def rowQ (Z C : Set Torus) (ν : retainedTripleSetRows (S := S) Z → Mat) : retainedTripleSetRows (S := S) Z → Mat :=
  fun c => if c.val.1.2.1 ∈ C then 0 else ν c

omit [NeZero N] in
theorem formP_add_formQ (C : Set Torus) (A : Forms) : formP C A + formQ C A = A := by
  funext μ x; by_cases h : S.ef x ∈ C <;> simp [formP, formQ, h]

omit [NeZero N] in
theorem rowP_add_rowQ (Z C : Set Torus) (ν : retainedTripleSetRows (S := S) Z → Mat) :
    rowP Z C ν + rowQ Z C ν = ν := by
  funext c; by_cases h : c.val.1.2.1 ∈ C <;> simp [rowP, rowQ, h]

/-- The `C`-part commutes with the compression. -/
theorem piF1_formP (hG : G.LieInput) (D : Set (Site (SequenceAverages.N0 S))) (C : Set Torus) (B : Forms) :
    piF1 hG D (formP C B) = formP C (piF1 hG D B) := by
  funext μ x
  by_cases hx : S.ef x ∈ C
  · simp only [formP, hx, ite_true]
    show (bondsOf D μ).indicator (fun y => piProj hG ((formP C B) μ y)) x =
      (bondsOf D μ).indicator (fun y => piProj hG (B μ y)) x
    by_cases hb : x ∈ bondsOf D μ
    · rw [Set.indicator_of_mem hb, Set.indicator_of_mem hb]
      simp only [formP, hx, ite_true]
    · rw [Set.indicator_of_notMem hb, Set.indicator_of_notMem hb]
  · simp only [formP, hx, ite_false]
    show (bondsOf D μ).indicator (fun y => piProj hG ((formP C B) μ y)) x = 0
    by_cases hb : x ∈ bondsOf D μ
    · rw [Set.indicator_of_mem hb]
      simp only [formP, hx, ite_false]
      simpa using proj_smul hG 0 (0 : Mat)
    · exact Set.indicator_of_notMem hb _

/-- The `C`-part of a supported form is supported. -/
theorem formP_mem (hG : G.LieInput) (Z C : Set Torus) (A : retainedTripleFineSpace hG Z) :
    formP C A.val ∈ retainedTripleFineSpace hG Z := by
  obtain ⟨B, hB⟩ := A.property
  exact ⟨formP C B, by rw [piF1_formP, hB]⟩

/-- `formP` on the supported space. -/
def spaceP (hG : G.LieInput) (Z C : Set Torus) (A : retainedTripleFineSpace hG Z) : retainedTripleFineSpace hG Z :=
  ⟨formP C A.val, formP_mem hG Z C A⟩

/-- The glued form: the `C`-part of `A` and the rest of `B`. -/
def glue (hG : G.LieInput) (Z C : Set Torus) (A B : retainedTripleFineSpace hG Z) : retainedTripleFineSpace hG Z :=
  spaceP hG Z C A + (B - spaceP hG Z C B)

theorem glue_val (hG : G.LieInput) (Z C : Set Torus) (A B : retainedTripleFineSpace hG Z) :
    (glue hG Z C A B).val = formP C A.val + formQ C B.val := by
  show formP C A.val + (B.val - formP C B.val) = _
  congr 1
  funext μ x; by_cases h : S.ef x ∈ C <;> simp [formP, formQ, h]

/-- **The value norm of a glued form** is at most the larger of the two. -/
theorem landauValueNorm_glue_le (C : Set Torus) (A B : Forms) :
    u[formP C A + formQ C B] ≤ max u[A] u[B] := by
  refine landauValueNorm_le (fun _ => 1) (-1) _ fun i x => ?_
  by_cases h : S.ef x ∈ C
  · have e : (formP C A + formQ C B) i x = A i x := by simp [formP, formQ, h]
    rw [e]
    exact (landauValue_sample_le _ _ A i x).trans (le_max_left _ _)
  · have e : (formP C A + formQ C B) i x = B i x := by simp [formP, formQ, h]
    rw [e]
    exact (landauValue_sample_le _ _ B i x).trans (le_max_right _ _)

/-- **The layer norm of a glued row function** is at most the larger of the two. -/
theorem layerNorm_glue_le (Z C : Set Torus) (w : Bp S → ℝ) (hw : ∀ p, 0 ≤ w p)
    (ν ν' : retainedTripleSetRows (S := S) Z → Mat) :
    retainedTripleSetLayerNorm Z w (rowP Z C ν + rowQ Z C ν') ≤
      max (retainedTripleSetLayerNorm Z w ν) (retainedTripleSetLayerNorm Z w ν') := by
  have h1 := retainedTripleSetLayerNorm_nonneg Z w hw ν
  refine (retainedTripleSetLayerNorm_le Z w _ (h1.trans (le_max_left _ _))).2 fun c => ?_
  by_cases h : c.val.1.2.1 ∈ C
  · have e : (rowP Z C ν + rowQ Z C ν') c = ν c := by simp [rowP, rowQ, h]
    rw [e]
    exact ((retainedTripleSetLayerNorm_le Z w ν h1).1 le_rfl c).trans (le_max_left _ _)
  · have e : (rowP Z C ν + rowQ Z C ν') c = ν' c := by simp [rowP, rowQ, h]
    rw [e]
    have h2 := retainedTripleSetLayerNorm_nonneg Z w hw ν'
    exact ((retainedTripleSetLayerNorm_le Z w ν' h2).1 le_rfl c).trans (le_max_right _ _)

end WalkFamilies
end CoreLean
