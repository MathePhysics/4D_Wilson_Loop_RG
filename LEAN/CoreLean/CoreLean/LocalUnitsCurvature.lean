module

public import CoreLean.RetainedVectorCommutatorCurvature

@[expose] public section

/-! The curvature row of `lem:vector-commutator` at a bond, with the hypotheses on the links, the field, and the
variation of `h` only on the bonds of the plaquettes through the bond (`retained_vector_curvature_commutator_bound`
asks for them everywhere). The proof is that of the global lemma. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceAverages PairConcrete SFBounds SFBox WalkCommutators
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {S : SeqDom} {N : ℕ} [NeZero N]
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Forms" => Form1 N (SequenceAverages.N0 S)

omit [NeZero N] in
/-- The scale arithmetic of the curvature row: `252N√N a₀⁻²ω·2a₀mM ≤ C_Δ m a_j⁻¹ M` for `ω = (a₀/a_j)²/16`. -/
theorem curvature_scale_le {aj m M CΔ : ℝ} (haj : a0 S ≤ aj) (hm : 0 ≤ m) (hM : 0 ≤ M)
    (hCΔ : 252 * (N * Real.sqrt N) ≤ CΔ) :
    252 * ((N : ℝ) * Real.sqrt N) * ((a0 S) ^ 2)⁻¹ * (1 / 16 * (a0 S / aj)^2) * (2 * a0 S * m * M) ≤
      CΔ * m * aj⁻¹ * M := by
  have ha := a0_pos S
  have hp := ha.trans_le haj
  have hC : 0 ≤ 252 * ((N : ℝ) * Real.sqrt N) := by positivity
  have hFactor : ((a0 S)^2)⁻¹ * (1 / 16 * (a0 S / aj)^2) * (2 * a0 S * m * M) ≤ m * aj⁻¹ * M := by
    have hEq : ((a0 S)^2)⁻¹ * (1 / 16 * (a0 S / aj)^2) * (2 * a0 S * m * M) =
        (a0 S / aj) / 8 * (m * aj⁻¹ * M) := by
      field_simp [ha.ne', hp.ne']; ring
    rw [hEq]
    apply mul_le_of_le_one_left (by positivity)
    have h := (div_le_one hp).2 haj
    linarith only [h]
  calc
    _ = (252 * ((N : ℝ) * Real.sqrt N)) *
        (((a0 S)^2)⁻¹ * (1 / 16 * (a0 S / aj)^2) * (2 * a0 S * m * M)) := by ring
    _ ≤ (252 * ((N : ℝ) * Real.sqrt N)) * (m * aj⁻¹ * M) := mul_le_mul_of_nonneg_left hFactor hC
    _ ≤ CΔ * (m * aj⁻¹ * M) := mul_le_mul_of_nonneg_right hCΔ (by positivity)
    _ = _ := by ring

/-- **The curvature row of `lem:vector-commutator` at the bond `(x, μ)`, with the data near the bond**:
`‖h(x)(Δ'A)(x, μ) − (Δ'(hA))(x, μ)‖ ≤ C_Δ m a_j⁻¹ M`, given `‖A‖ ≤ M` and `|h(x) − h(z)| ≤ 2a₀m` for
`|z − x|_∞ ≤ 2`, the link bound `‖Ad(U)‖ ≤ 2` at the starts within `|·|_∞ ≤ 1`, and the plaquette bound
`(a₀/a_j)²/16` on the plaquettes through the bond. -/
theorem retained_vector_curvature_commutator_bound_loc {G : GaugeGroup N} (hG : G.LieInput)
    (hn : 1 < SequenceAverages.N0 S) (U : Config N (SequenceAverages.N0 S))
    (h : Fine → ℝ) (A : Forms) (μ : Fin 4) (x : Fine) {aj m M CΔ : ℝ}
    (haj : a0 S ≤ aj) (hm : 0 ≤ m) (hM : 0 ≤ M) (hCΔ : 252 * (N * Real.sqrt N) ≤ CΔ)
    (hVal : ∀ ν z, Blocks.dinf z x ≤ 2 → ‖A ν z‖ ≤ M)
    (hVar : ∀ z, Blocks.dinf z x ≤ 2 → |h x - h z| ≤ 2 * a0 S * m)
    (hLink : ∀ ν z (Z : Mat), Blocks.dinf z x ≤ 1 → ‖Ad (U ν z) Z‖ ≤ 2 * ‖Z‖)
    (hP : ∀ i k y, i < k → Contains i k y μ x →
      ‖((plaq U i k y : Matˣ) : Mat) - 1‖ ≤ 1 / 16 * (a0 S / aj)^2) :
    ‖(h x : ℂ) • hessOp' (aC S) hG U A μ x - hessOp' (aC S) hG U (HL h A) μ x‖ ≤
      CΔ * m * aj⁻¹ * M := by
  let ω := 1 / 16 * (a0 S / aj)^2
  have ha := a0_pos S
  have hp := ha.trans_le haj
  have hω : ω ≤ 1 / 2 := by
    have h := (div_le_one hp).2 haj
    have h0 := div_nonneg ha.le hp.le
    dsimp only [ω]
    nlinarith only [h, h0, mul_nonneg h0 (show 0 ≤ 1 - a0 S / aj by linarith)]
  have hNorm : ‖aC S‖ = a0 S := by
    rw [aC, Complex.norm_real, Real.norm_of_nonneg ha.le]
  have hnear (z : Fine) (hz : Blocks.dinf z x ≤ 2) :
      ‖(h x : ℂ) - (h z : ℂ)‖ ≤ 2 * ‖aC S‖ * m := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, hNorm]
    exact hVar z hz
  have hCurv := comm_curv_bound (aC S) hG (aC_ne S) hn U (fun z => (h z : ℂ)) A μ x hm
    (fun i k y hi hxy => ⟨(hP i k y hi hxy).trans hω,
      (hs_le_opNorm (NeZero.pos N) _).trans (hP i k y hi hxy)⟩)
    (fun i k y _ hxy Z => by
      have hy := (retained_vector_plaquette_starts_near hxy).1
      exact ⟨hLink i y Z hy, hLink k y Z hy⟩)
    (fun i k y _ hxy => by
      obtain ⟨hy, hi, hk⟩ := retained_vector_plaquette_starts_near hxy
      exact ⟨hnear y (hy.trans (by decide)), hnear _ hi, hnear _ hk⟩)
    (fun i k y _ hxy => by
      obtain ⟨hy, hi, hk⟩ := retained_vector_plaquette_starts_near hxy
      exact ⟨hVal i y (hy.trans (by decide)), hVal k _ hi, hVal i _ hk, hVal k y (hy.trans (by decide))⟩)
  change ‖(h x : ℂ) • hessOp' (aC S) hG U A μ x - hessOp' (aC S) hG U (HL h A) μ x‖ ≤ _ at hCurv
  rw [hNorm] at hCurv
  exact hCurv.trans (curvature_scale_le haj hm hM hCΔ)

end

end CoreLean.WalkLocal
