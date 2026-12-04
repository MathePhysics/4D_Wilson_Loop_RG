import CoreLean.PairDirichletVertexWeighted

/-! The current vertex with only the gauge-function derivative controlled. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceAverages SequenceOperators PairConcrete SmallFieldBlocks SFBounds
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "logM" => fun W : Matˣ => LogM (W : Mat)
local notation "RM" => ((S.R * S.L ^ S.mM : ℕ) : ℝ)
local notation "spacing[" p "]" => (a0 S * aB S p)
local notation "wt[" ρ "," y "," p "]" => Real.exp (ρ * dB S y p)
set_option quotPrecheck false in
local notation "block[" p "]" => Blk S.toDomSeq (S.toDomSeq.sc (p : Bp S).1) p.1

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
-- Feed the three quantities of the manuscript's rough input norm to the existing vertex source bound.
/-- At an unsplit current the weighted scalar-potential and vector-source
estimates use the field, the gauge function and its derivative alone. -/
theorem retained_landau_current_vertex_of_rough_input {G : GaugeGroup N} (hG : G.LieInput)
    {ΩD : Set (Tor (ellT S.L S.mT))} {U V : Config N (SequenceAverages.N0 S)}
    {r ρ β β₀ ε B₀ Bβ B'₀ B'β c C Z₀ Zβ M γ : ℝ}
    (hProp : PhysicalPropagatorBounds hG ΩD U V r β₀ ε B₀ Bβ B'₀ B'β)
    (hr : 0 ≤ r) (hρ : 0 ≤ ρ) (hρr : ρ ≤ (r / 2) / 8)
    (hScale : 4 * Real.log S.L ≤ ((r / 2) / 8) * RM)
    (hSum : ∀ y : Bp S, (∑ p : Bp S, Real.exp (-((r / 2 - 2 * ((r / 2) / 8)) * dB S y p))) ≤ c)
    (hRM : 8 * (S.L : ℝ)^2 ≤ RM) (hTrans : ∀ p : Bp S, VectorBlockTransports S V p C)
    (hC : 1 ≤ C) (hB₀ : 0 ≤ B₀) (hBβ : 0 ≤ Bβ)
    (hβ : 0 ≤ β) (hβ₀ : β ≤ β₀) (hβ₁ : β ≤ 1) (y base : Bp S) (ζ : Fine → ℝ)
    (hZ₀ : 0 ≤ Z₀) (hZβ : 0 ≤ Zβ) (hζ : BlockHolderCutoff S y β ζ Z₀ Zβ)
    (A J : Forms) (hM : 0 ≤ M) (hγ : 0 ≤ γ)
    (hV : ∀ i x, V i x ∈ G.complexified) (hA : ∀ i x, A i x ∈ G.lieC)
    (hJ : ∀ i x, J i x ∈ G.lieC)
    (hAw : ∀ (p : Bp S) i x, x ∈ block[p] → wt[ρ,p,base] * spacing[p] * ‖A i x‖ ≤ M)
    (hJw : ∀ (p : Bp S) i x, x ∈ block[p] → spacing[p]^3 * ‖J i x‖ ≤ γ) :
    let d : Data S N := ⟨fun _ => True, logM, V, J, 1, S.ef ⁻¹' ΩD⟩
    let l := dirichletGaugeFunction S hG d A
    let B := (S.L : ℝ) ^ (4 : ℝ) * B₀ * c
    let Bcut := (Z₀ + C * Zβ) * (S.L : ℝ)^2 + Z₀ * C^2 * (S.L : ℝ)^3
    let H := (S.L : ℝ) ^ (4 : ℝ) * (Bβ * (Z₀ + Zβ)) * c
    let M' := 24 * γ * M
    (∀ x, l x ∈ G.lieC) →
    (∀ (p : Bp S) x, x ∈ block[p] → wt[ρ,p,base] * ‖l x‖ ≤ M) →
    (∀ (p : Bp S) i x, x ∈ block[p] → wt[ρ,p,base] * spacing[p] * ‖Dfw (aC S) V i l x‖ ≤ M) →
    let ψ := RsD S hG d.inN d.log V 1 d.ΩD
      (Gp S hG d.inN d.log V 1 d.ΩD (currentVertexSource S d A l))
    (scalarCutoffNorm V y β ζ ψ ≤ (spacing[y] ^ (-2 : ℤ) / wt[ρ,y,base]) *
      (Real.exp (ρ * (8 * S.L + 2)) * Bcut * (B * M' + B^2 * (M' + M')) + H * M')) ∧
    ∀ (p : Bp S) i x, x ∈ block[p] →
      wt[ρ,p,base] * ‖mVert (aC S) V J l i x‖ ≤ spacing[p] ^ (-3 : ℤ) * (6 * γ * M) := by
  intro d l B Bcut H M' hLie hL hDL ψ
  let centre (x : Fine) : Bp S := ⟨bc S.toDomSeq x, bc_mem_detB S x⟩
  let w (x : Fine) := wt[ρ,centre x,base]
  let f := currentVertexValueSource S d A l
  let g := currentVertexGradientSource S d A l
  have hM' : 0 ≤ M' := by dsimp only [M']; positivity
  have hs (p : Bp S) : 0 < spacing[p] := mul_pos (a0_pos S) (aB_pos S p)
  have hcentre (p : Bp S) (x : Fine) (hx : x ∈ block[p]) : centre x = p :=
    Subtype.ext (bc_of_mem_blk S.toDomSeq p.2 hx)
  have hsp (x : Fine) : vectorBlockSpacing S x = spacing[centre x] := by
    simp only [vectorBlockSpacing, aB, centre, sc_bc]
  have hA' (i : Fin 4) (x : Fine) : w x * vectorBlockSpacing S x * ‖A i x‖ ≤ M := by
    rw [hsp x]
    exact hAw (centre x) i x (mem_blk_bc S x)
  have hL' (x : Fine) : w x * ‖l x‖ ≤ M := hL (centre x) x (mem_blk_bc S x)
  have hDL' (i : Fin 4) (x : Fine) : w x * vectorBlockSpacing S x * ‖Dfw (aC S) V i l x‖ ≤ M := by
    rw [hsp x]
    exact hDL (centre x) i x (mem_blk_bc S x)
  have hJ' (i : Fin 4) (x : Fine) : vectorBlockSpacing S x ^ 3 * ‖J i x‖ ≤ γ := by
    rw [hsp x]
    exact hJw (centre x) i x (mem_blk_bc S x)
  have hSizes (x : Fine) := currentVertex_weighted_sizes_for S d A l w (fun _ => (Real.exp_pos _).le)
    hM hγ hA' hL' hDL' hJ' x
  have hfW (p : Bp S) (x : Fine) (hx : x ∈ block[p]) : wt[ρ,p,base] * ‖f x‖ ≤ spacing[p]^(-4 : ℤ) * M' := by
    have h := (hSizes x).2.1
    rw [hsp x, hcentre p x hx] at h
    rw [zpow_neg]
    apply (le_inv_mul_iff₀ (pow_pos (hs p) 4)).2
    rw [mul_left_comm]
    simpa only [w, hcentre p x hx, f, M', mul_assoc] using h
  have hgW (p : Bp S) (i : Fin 4) (x : Fine) (hx : x ∈ block[p]) :
      wt[ρ,p,base] * ‖g i x‖ ≤ spacing[p]^(-3 : ℤ) * M' := by
    have h := (hSizes x).2.2 i
    rw [hsp x, hcentre p x hx] at h
    rw [zpow_neg]
    apply (le_inv_mul_iff₀ (pow_pos (hs p) 3)).2
    rw [mul_left_comm]
    exact (by simpa only [w, hcentre p x hx, mul_assoc] using h :
      wt[ρ,p,base] * (spacing[p]^3 * ‖g i x‖) ≤ 4 * γ * M).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) hγ) hM)
  let Lie := GaugeGroup.lieCSubmodule hG
  have hDLie (i : Fin 4) (x : Fine) : Dfw (aC S) V i l x ∈ Lie :=
    Lie.smul_mem _ (Lie.sub_mem (GaugeGroup.Ad_mem_lieC hG (hV i x) (hLie _)) (hLie x))
  have hf (x : Fine) : f x ∈ G.lieC := by
    change (∑ i, brk (Xv (aC S) V A l i x) (J i x)) ∈ Lie
    refine Lie.sum_mem fun i _ => GaugeGroup.commutator_mem_lieC hG ?_ (hJ i x)
    exact Lie.sub_mem (Lie.smul_mem _ (hA i x)) (Lie.smul_mem _ (hDLie i x))
  have hg (i : Fin 4) (x : Fine) : g i x ∈ G.lieC := by
    change brk (Yv (aC S) A l i x) (J i x) ∈ G.lieC
    exact GaugeGroup.commutator_mem_lieC hG
      (Lie.add_mem (Lie.smul_mem _ (hA i x)) (Lie.smul_mem _ (hLie x))) (hJ i x)
  refine ⟨retained_dirichlet_scalar_response_weighted_holder hG hProp hr hρ hρr hScale hSum hRM hTrans
    hC hB₀ hBβ hβ hβ₀ hβ₁ y base ζ hZ₀ hZβ hζ f g hM' hM' hf hg hfW hgW, ?_⟩
  intro p i x hx
  have h := (hSizes x).1 i
  rw [hsp x, hcentre p x hx] at h
  rw [zpow_neg]
  apply (le_inv_mul_iff₀ (pow_pos (hs p) 3)).2
  rw [mul_left_comm]
  simpa only [w, hcentre p x hx, mul_assoc] using h

end

end CoreLean.WalkLocal
