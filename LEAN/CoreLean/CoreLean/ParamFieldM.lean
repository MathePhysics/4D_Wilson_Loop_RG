module

public import CoreLean.ParamFieldL

@[expose] public section

/-!
# `prop:parameter-field`(viii): the transpose of `H₀(s)`

`tripleSetLift0` is the lift `ν ↦ H₀(πν)` of the `𝔤^c`-valued data, `tripleSetLift0T` its transpose with respect to
the pairings of `def:landau-operators`(ii). For a triple with (T1) and a configuration whose bonds with an end in `Z`
change the norm under `Ad^{-1}` by at most `2`, `tripleSetLift0T_bound` bounds `a_c³‖(H₀ᵀf_𝔰)(c)‖` by the sizes of
the forms of the source (`tripleSet_lift_transpose_bound`, `eq:minimiser-transpose` with `H₀` in the place of `H`).
-/

open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceIndex SequenceAverages SequenceOperators PairConcrete Transports Filter Topology
  ConcretePairing SmallFieldBlocks SFBounds BlockFormDirichlet

variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Tensors" => Form2 N (SequenceAverages.N0 S)
local notation "Scalars" => Form0 N (SequenceAverages.N0 S)
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "Torus" => Tor (ellT S.L S.mT)
local notation "Rows[" Z "]" => (retainedTripleSetRows Z → Mat)
local notation "Space[" hG "," Z "]" => retainedTripleFineSpace hG Z
local notation "spc[" x "]" => vectorBlockSpacing S x
local notation "RM" => ((S.R * S.L ^ S.mM : ℕ) : ℝ)

/-- The lift `ν ↦ H₀(πν)` of a triple. -/
def tripleSetLift0 (hG : G.LieInput) (Z : Set Torus) (op : RetainedTripleSetOperators hG Z) :
    Rows[Z] →ₗ[ℂ] Forms :=
  (Space[hG,Z]).subtype ∘ₗ op.H₀ ∘ₗ piFun hG (retainedTripleSetRows Z)

/-- **`H₀ᵀ`**: the transpose of the lift `H₀` with respect to the pairings of `def:landau-operators`(ii). -/
def tripleSetLift0T (hG : G.LieInput) (Z : Set Torus) (op : RetainedTripleSetOperators hG Z) :
    Forms →ₗ[ℂ] Rows[Z] :=
  transpose (wpair fun c : retainedTripleSetRows Z => (c.val.ac : ℂ) ^ 4) (pairForm1 (aC S))
    (by simpa only [Complex.ofReal_pow] using
      (wpair_nondegenerate (N := N) (fun c : retainedTripleSetRows Z => c.val.ac ^ 4)
        fun c => pow_pos c.val.ac_pos 4)) (tripleSetLift0 hG Z op)

theorem tripleSetLift0T_pair (hG : G.LieInput) (Z : Set Torus) (op : RetainedTripleSetOperators hG Z)
    (W : Forms) (ν : Rows[Z]) :
    wpair (fun c : retainedTripleSetRows Z => c.val.ac ^ 4) ν (tripleSetLift0T hG Z op W) =
      pair1 (aC S) (tripleSetLift0 hG Z op ν) W := by
  rw [wpair_symm]
  change wpair (fun c : retainedTripleSetRows Z => (c.val.ac : ℂ) ^ 4) (tripleSetLift0T hG Z op W) ν =
    pairForm1 (aC S) (tripleSetLift0 hG Z op ν) W
  rw [pairForm1_symm]
  exact transpose_spec _ _ _ _ _ _

/-- A form of the fine space of `Z` vanishes at the bonds which do not start in `Z`. -/
theorem space_ne_zero_mem {hG : G.LieInput} {Z : Set Torus} (A : Space[hG,Z]) {i : Fin 4} {z : Fine}
    (h : (A : Forms) i z ≠ 0) : S.ef z ∈ Z := by
  obtain ⟨X, hX⟩ := A.2
  by_contra hz
  apply h
  rw [← hX]
  show (bondsOf (S.ef ⁻¹' Z) i).indicator (fun x => piProj hG (X i x)) z = 0
  exact Set.indicator_of_notMem (s := bondsOf (S.ef ⁻¹' Z) i) (fun hb : z ∈ bondsOf (S.ef ⁻¹' Z) i => hz hb.1) _

/-- **`prop:parameter-field`(viii), second bound**: `a_c³‖(H₀ᵀf_𝔰)(c)‖` for a source whose forms are bounded by
`γ'` in the norms of `eq:minimiser-transpose`. -/
theorem tripleSetLift0T_bound (hG : G.LieInput) (Z : Set Torus) (V : Cfg) (op : RetainedTripleSetOperators hG Z)
    {β B θ : ℝ} (hOps : RetainedTripleSetOperatorBounds hG Z V op β B θ) (hB : 0 ≤ B) (hθ : 0 ≤ θ)
    (hRM : 8 * (S.L : ℝ) ^ 2 ≤ RM) {Csum : ℝ} (hCsum : 0 ≤ Csum)
    (hSum : ∀ c : Bp S, (∑ y : Bp S, Real.exp (-(θ * dB S y c))) ≤ Csum)
    (hTrV : ∀ (i : Fin 4) (z : Fine), (S.ef z ∈ Z ∨ S.ef (z + unit _ i) ∈ Z) → ∀ X : Mat,
      ‖Ad (V i z)⁻¹ X‖ ≤ 2 * ‖X‖)
    (K : Tensors) (ψ : Scalars) (p : Forms) (hKanti : ∀ i j x, K i j x = -K j i x) {γ' : ℝ} (hγ' : 0 ≤ γ')
    (hK : ∀ i j x, spc[x] ^ 2 * ‖K i j x‖ ≤ γ') (hψ : ∀ x, spc[x] ^ 2 * ‖ψ x‖ ≤ γ')
    (hp : ∀ i x, spc[x] ^ 3 * ‖p i x‖ ≤ γ') (c : retainedTripleSetRows Z) :
    c.val.ac ^ 3 * ‖tripleSetLift0T hG Z op (landauDivergenceCurrent V K ψ p) c‖ ≤
      (N : ℝ) * (B * Real.sqrt N * Csum * (32 * γ' + 8 * (S.L : ℝ) ^ 2 * Real.exp (6 * θ) * γ' + 4 * γ')) := by
  refine tripleSet_lift_transpose_bound Z V (tripleSetLift0 hG Z op) (tripleSetLift0T hG Z op)
    (tripleSetLift0T_pair hG Z op) hRM (mul_nonneg hB (Real.sqrt_nonneg _)) hθ hCsum hSum ?_ ?_ K ψ p hKanti
    hγ' hγ' hγ' hK hψ hp c
  · intro w hw ν
    have hL : ∀ c, piFun hG (retainedTripleSetRows Z) ν c ∈ G.lieC := fun c => proj_mem hG _
    have h1 := (hOps.lift w hw _ hL).2
    have h2 := retainedTripleResponseNorm_field_le V w hw.1 β (op.H₀ (piFun hG (retainedTripleSetRows Z) ν)).val
    have h3 := retainedTripleSetLayerNorm_pi_le hG Z w hw.1 ν
    calc landauFieldNorm V w (tripleSetLift0 hG Z op ν)
        ≤ B * retainedTripleSetLayerNorm Z w (piFun hG (retainedTripleSetRows Z) ν) := h2.trans h1
      _ ≤ B * (Real.sqrt N * retainedTripleSetLayerNorm Z w ν) := mul_le_mul_of_nonneg_left h3 hB
      _ = B * Real.sqrt N * retainedTripleSetLayerNorm Z w ν := by ring
  · intro ν i x
    set A : Space[hG,Z] := op.H₀ (piFun hG (retainedTripleSetRows Z) ν)
    by_cases hd : Dfw (aC S) V i ((A : Forms) i) (x - unit _ i) = 0
    · show ‖Ad (V i (x - unit _ i))⁻¹ (Dfw (aC S) V i ((A : Forms) i) (x - unit _ i))‖ ≤
        2 * ‖Dfw (aC S) V i ((A : Forms) i) (x - unit _ i)‖
      rw [hd]; simp [Ad]
    · have hz : S.ef (x - unit _ i) ∈ Z ∨ S.ef (x - unit _ i + unit _ i) ∈ Z := by
        by_contra hno
        push Not at hno
        apply hd
        have h1 : (A : Forms) i (x - unit _ i) = 0 := by
          by_contra h; exact hno.1 (space_ne_zero_mem A h)
        have h2 : (A : Forms) i (x - unit _ i + unit _ i) = 0 := by
          by_contra h; exact hno.2 (space_ne_zero_mem A h)
        simp only [Dfw, h1, h2]
        simp [Ad]
      exact hTrV i (x - unit _ i) hz _

end CoreLean.WalkLocal
