module

public import CoreLean.WalkFirstFactor

@[expose] public section

/-!
# The First Factor of a Walk at a Frame

At a configuration `V` with the retained scalar walk data (the frames of all cubes of the Dirichlet domains), the
first factor `F_q = h_qG_qh_q` of the walks of `G′` satisfies the three hypotheses of `first_factor_fieldNorm`: the
value bound of `scalar_dirichlet_walk_block_factors`, the gradient bound of
`scalar_dirichlet_walk_first_and_lap_pointwise` and the Hölder bound of `scalar_dirichlet_walk_holder_bounds`, each
for walks of length zero. So the block norm `N_y` of `F_qf` is bounded by a sum over the blocks of `f` with the decay
`e^{-r d(y, z)}`, `r = 3/8 δ_sf`.
-/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceAverages WalkBridge PartitionUnity SmallFieldBlocks SmallFieldDecay SFBounds SFBox
  CompressedInverse
open scoped Matrix.Norms.L2Operator

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- `Cuw1` is a constant times `L^j`. -/
lemma Cuw1_eq (T S : SeqDom) (N : ℕ) (δ α₁ C1 : ℝ) (j : ℕ) :
    Cuw1 T S N δ α₁ C1 j = Cuw1 T S N δ α₁ C1 0 * (T.L : ℝ) ^ j := by
  simp only [Cuw1, pow_zero, mul_one]

/-- **The first factor at a frame.** -/
theorem first_factor_frame (R : SeqDom) {C₁ C₂ C_w : ℝ} (hC₁ : 0 ≤ C₁)
    (hLip : ∀ x y, |prof x - prof y| ≤ C₁ * |x - y|) (hC₂ : 0 ≤ C₂)
    (hSecond : ∀ x a b, |prof (x + a + b) - prof (x + a) - prof (x + b) + prof x| ≤ C₂ * (|a| * |b|))
    (hC_w : 0 < C_w) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    ∃ B₁ : ℝ, 0 ≤ B₁ ∧
      ∀ S : SeqDom, S.L = R.L → ∀ (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
        {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM), 3 ≤ S.mM →
        ∀ {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD),
          WideDom S (S.ef ⁻¹' ΩD) →
        ∀ (V : Config N (SequenceAverages.N0 S)) (α : ℝ), RetainedScalarWalkData S hM hR hme heM hD V α →
          Cw S N (dsf0 S) α C₁ C₂ * S.toContSeq.c1 (7 / 16) (dsf0 S) ≤ C_w →
          Cw S N (dsf0 S) α C₁ C₂ * S.toContSeq.c1 (3 / 8) (dsf0 S) ≤ C_w →
          bSE S S N (dsf0 S) C₁ C₂ * (S.L : ℝ) ^ S.mM * S.toContSeq.c1 (3 / 8) (dsf0 S) ≤ C_w →
          10 < S.L ^ S.mT → 8 * (S.L : ℝ) ^ 3 ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) →
          (S.toContSeq).r1 (7 / 16) (dsf0 S) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) →
        ∀ (q : (WalkBridge.toScales S hM hR).Idx), (toDomainsDirichlet S hM hR hD).InD q →
        ∀ (y : Bp S), VectorBlockTransports S V y 2 → ∀ f : Site (SequenceAverages.N0 S) → Mat,
          let H := hCDir (N := N) S hM hR hD
          let G := fun r => cinv (piD (scalarCubeDir (S := S) hM hR hme heM hD r))
            (scalarCubeOp hM hR hme heM hD V r)
          let cv := max 0 (scalarValueCoeff S N (dsf0 S))
          let cg := max 0 (Real.sqrt N * Cuw1 S S N (dsf0 S) α C₁ 0)
          let ch := B₁ * (1 + 2 ^ 15 * (S.L : ℝ) ^ 2)
          let ρ := 7 / 8 * dsf0 S
          let r := 3 / 8 * dsf0 S
          retainedBlockNorm V β (.field 1) (fun _ => (H q * G q * H q) f) y ≤
            (SequenceAverages.a0 S)⁻¹ * ((cv + cg * (S.L : ℝ) ^ 2 * Real.exp (4 * ρ * (S.L : ℝ) ^ 3) +
              96 * (S.L : ℝ) ^ 2 * (4 * ch * (S.L : ℝ) ^ 2 * Real.exp (8 * r * (S.L : ℝ) ^ 3) +
                257 * (cg * (S.L : ℝ) ^ 2 * Real.exp (4 * ρ * (S.L : ℝ) ^ 3)))) *
              aB S y * ∑ z : Bp S, Real.exp (-(r * S.dF y.1 z.1)) * nrmB S f z) := by
  obtain ⟨B₁, B₂, hB₁, -, hHol⟩ :=
    scalar_dirichlet_walk_holder_bounds (N := N) R C₁ C₂ C_w hC₁ hLip hC₂ hSecond hC_w β 1 hβ0 hβ1 one_pos
  refine ⟨B₁, hB₁, ?_⟩
  intro S hSL hM hR e m' hme heM hM₃ ΩD hD hWD V α hdat hc1 hc2 hc3 hLT hRM hsum q hq y hVT f
  intro H G cv cg ch ρ r
  have hds : 0 ≤ dsf0 S := by unfold dsf0; positivity
  have hdsR : dsf0 S = dsf0 R := by unfold dsf0; rw [hSL]
  have hL1 : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hRM8 : 8 * (S.L : ℝ) ^ 2 ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by nlinarith
  -- the frames of the cubes
  have hframeN : ∀ q (hq : (toDomainsDirichlet S hM hR hD).InD q),
      Nonempty (ClippedScalarFrame (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM)
        (scalarCubeDir (S := S) hM hR hme heM hD q) V α (dsf0 S)) := by
    intro q hq
    obtain ⟨-, -, F, -⟩ := hdat.cubes q hq
    exact ⟨F⟩
  have hframe : ∀ q (hq : (toDomainsDirichlet S hM hR hD).InD q),
      let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      let D := scalarCubeDir (S := S) hM hR hme heM hD q
      ∃ F : ClippedScalarFrame T D V α (dsf0 S), ∀ μ z, z ∈ nearD T D →
        V μ z = (cfgX (truncD T D F.field)).gauge F.gauge μ z := by
    intro q hq
    exact (hdat.cubes q hq).2.2
  have hW : ∀ q (hq : (toDomainsDirichlet S hM hR hD).InD q),
      WideDom (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM)
        (scalarCubeDir (S := S) hM hR hme heM hD q) := fun q hq => (hdat.cubes q hq).1
  have hwt : WalksG.walkTerm (DeltaS S.toDomSeq V (Wf S V)) H G q [] = H q * G q * H q := by
    simp [WalksG.walkTerm]
  refine first_factor_fieldNorm hLT hRM V hβ0 hβ1.le (H q * G q * H q) (le_max_left _ _) (le_max_left _ _)
    (mul_nonneg hB₁ (by positivity)) (by positivity) (by dsimp only [r, ρ]; linarith) ?_ ?_ ?_ y hVT f
  · -- the values
    intro f y
    have hbf := scalar_dirichlet_walk_block_factors hM hR hme heM hD V hM₃ hC₁ hLip hC₂ hSecond hframeN
      (le_max_left 0 (Cw S N (dsf0 S) α C₁ C₂)) (le_max_right 0 _)
    obtain ⟨h1, -⟩ := hbf q
    have hS0 : 0 ≤ ∑ z : Bp S, Real.exp (-(ρ * S.dF y.1 z.1)) * nrmB S f z :=
      Finset.sum_nonneg fun z _ => mul_nonneg (Real.exp_pos _).le (nrmB_nonneg _ _)
    have hcv : 0 ≤ cv * aB S y ^ 2 := mul_nonneg (le_max_left _ _) (by positivity)
    have haB : aB S y ^ 2 = (S.L : ℝ) ^ (2 * S.toDomSeq.sc y.1) := by
      simp only [aB]; rw [← pow_mul, mul_comm]
    by_cases hy : y ∈ ptsB hM hR q
    · refine ((h1 f y).2 hy).trans ?_
      beta_reduce
      rw [← haB]
      refine mul_le_mul_of_nonneg_left ?_ hcv
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        fun z _ _ => mul_nonneg (Real.exp_pos _).le (nrmB_nonneg _ _)
    · rw [(h1 f y).1 hy]
      exact mul_nonneg hcv hS0
  · -- the gradients
    intro μ f w z hf A hA hfA
    have hpt := scalar_dirichlet_walk_first_and_lap_pointwise (hM := hM) (hR := hR) (hme := hme) (heM := heM)
      (hD := hD) V hM₃ hdat.strength_nonneg hC₁ hLip hC₂ hSecond hframe hW
      (le_max_left 0 (Cw S N (dsf0 S) α C₁ C₂)) (le_max_right 0 _) hsum true μ q [] w z f hf hA hfA
      (S.dF w.1 z.1) (by show S.dF w.1 z.1 ≤ S.dF w.1 z.1; exact le_rfl)
    have h1 := hpt.1
    simp only [List.length_nil, pow_zero, one_mul] at h1
    rw [hwt] at h1
    have hE : 0 ≤ aB S w * Real.exp (-(ρ / 2 * S.dF w.1 z.1)) * A :=
      mul_nonneg (mul_nonneg (aB_pos S w).le (Real.exp_pos _).le) hA
    have hmx := mul_le_mul_of_nonneg_right (le_max_right 0 (Real.sqrt N * Cuw1 S S N (dsf0 S) α C₁ 0)) hE
    refine h1.trans ?_
    calc _ = (Real.sqrt N * Cuw1 S S N (dsf0 S) α C₁ 0) *
            (aB S w * Real.exp (-(ρ / 2 * S.dF w.1 z.1)) * A) := by
          rw [Cuw1_eq]; simp only [aB, ρ]; ring_nf
      _ ≤ cg * (aB S w * Real.exp (-(ρ / 2 * S.dF w.1 z.1)) * A) := hmx
      _ = _ := by ring
  · -- the Hölder moduli
    intro μ f p z hf A hA hfA
    have hcl := hHol S hSL hM hR hme heM hM₃ hD hWD V α hdat hc1 hc2 hc3 r (by dsimp only [r]; rw [hdsR])
    have hcut := determiningCutoff_holder (S := S) hRM8 p hβ0 hβ1.le
    have h := (hcl q [] hq hq β hβ0 le_rfl p z (determiningCutoff p) zero_le_one (by positivity) hcut
      true μ true μ f hA le_rfl hf hfA (S.dF p.1 z.1) (S.dF_nonneg _ _)).1
      (by show S.dF p.1 z.1 ≤ S.dF p.1 z.1; exact le_rfl)
    rw [hwt] at h
    refine h.trans (le_of_eq ?_)
    simp only [List.length_nil, pow_zero, mul_one, r]
    ring

end CoreLean.WalkLocal
