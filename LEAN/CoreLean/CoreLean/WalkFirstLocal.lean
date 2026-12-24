module

public import CoreLean.WalkFirstFrame
public import CoreLean.WalkScalarDirichletLocality

@[expose] public section

/-!
# The First Factor of a Walk at a Configuration Small on the Walk Cubes

The first factor `F_q = h_qG_qh_q` reads the configuration only on the bonds of `□̃⁵` (`scalar_dirichlet_factor_local`).
Its block norm `N_y` at a point `y` whose closed ball of radius `a_{j(y)}` meets the support of `h_q` reads the
configuration only on bonds inside `□̃⁵` (`near_of_close`), and at the other points it vanishes. So the bound of
`first_factor_frame` at a frame `V` which agrees with `U` on the bonds of `□̃⁵` holds at `U`.
-/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceAverages WalkBridge PartitionUnity SmallFieldBlocks SmallFieldDecay SFBounds SFBox
  CompressedInverse SequenceOperators
open scoped Matrix.Norms.L2Operator

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

section near

variable {S : SeqDom} (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R) {q : (WalkBridge.toScales S hM hR).Idx}
  (hq : (WalkBridge.toDomains S hM hR).InD q)

include hq in
/-- **The sites within `3a_{j(y')}` of a point `y'` whose closed ball of radius `a_{j(y')}` contains a site within the
distance `1` of the support of `h_□` lie within `3sM` of the centre** (the closed-ball form of `near_of_ptsQt`). -/
lemma near_of_close (hM3 : 3 ≤ S.mM) {y' x2 x' : Site (SequenceAverages.N0 S)}
    (hx2y : (Blocks.dinf x2 y' : ℝ) ≤ (S.L : ℝ) ^ (S.toDomSeq).sc y') (hx'x2 : Blocks.dinf x' x2 ≤ 1)
    (hh : hW S hM hR q x' ≠ 0)
    {p : Site (SequenceAverages.N0 S)} (hp : (Blocks.dinf p y' : ℝ) ≤ 3 * (S.L : ℝ) ^ (S.toDomSeq).sc y') :
    dist (S.ef p) (cubeC hM hR (q := q)) ≤ 3 * sM S q.1 := by
  have heta := eta_pos (k := S.k) S.Lpos
  have hL : (3 : ℝ) ≤ S.L := by exact_mod_cast S.three_le_L
  have hsM : sM S q.1 = ((S.L : ℝ) ^ S.mM * (S.L : ℝ) ^ (q.1 : ℕ)) * eta S.L S.k := by
    simp only [sM, sp]; push_cast; ring
  have hLM12 : (12 : ℝ) ≤ (S.L : ℝ) ^ S.mM := by exact_mod_cast hM
  have hL3 : (S.L : ℝ) ^ 3 ≤ (S.L : ℝ) ^ S.mM := pow_le_pow_right₀ (by linarith) hM3
  have hj1 : (1 : ℝ) ≤ (S.L : ℝ) ^ (q.1 : ℕ) := one_le_pow₀ (by linarith)
  have h1 := dist_lt_of_hW_ne hM hR (q := q) hh
  have hd2 : ‖S.ef x2 - S.ef x'‖ ≤ eta S.L S.k := by
    rw [norm_emb_sub S.Lpos (SequenceAverages.N0_eq S), Blocks.dinf_comm]
    have : (Blocks.dinf x' x2 : ℝ) ≤ 1 := by exact_mod_cast hx'x2
    nlinarith
  have h2 : dist (S.ef x2) (cubeC hM hR (q := q)) ≤ eta S.L S.k + 2 / 3 * sM S q.1 :=
    LocalSpec.dist_le_of_close hd2 h1.le
  have hsMpos := sM_pos (S := S) q.1
  have heta12 : eta S.L S.k * 12 ≤ sM S q.1 := by
    rw [hsM]
    have h12 : (12 : ℝ) ≤ (S.L : ℝ) ^ S.mM * (S.L : ℝ) ^ (q.1 : ℕ) := by nlinarith
    nlinarith
  have hsc := sc_le_of_near hM hR hq (x := x2) (by linarith)
  have hRM8 : 8 * (S.L : ℝ) ^ 2 ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by
    have hR' : 12 * (S.L : ℝ) ≤ S.R := by exact_mod_cast hR
    push_cast
    have h4 : 12 * (S.L : ℝ) * (S.L : ℝ) ^ 3 ≤ (S.R : ℝ) * (S.L : ℝ) ^ S.mM :=
      mul_le_mul hR' hL3 (by positivity) (by positivity)
    nlinarith
  have hns := near_scale_two S hRM8 (y' := y') (z := x2) (by
    have : (0 : ℝ) ≤ (S.L : ℝ) ^ (S.toDomSeq).sc y' := by positivity
    linarith)
  have hpow : (S.L : ℝ) ^ (S.toDomSeq).sc y' ≤ (S.L : ℝ) ^ 2 * (S.L : ℝ) ^ (q.1 : ℕ) := by
    rw [← pow_add]; exact pow_le_pow_right₀ (by linarith) (by omega)
  have hpx2 : (Blocks.dinf p x2 : ℝ) ≤ 4 * (S.L : ℝ) ^ (S.toDomSeq).sc y' := by
    have t := Blocks.dinf_triangle p y' x2
    have t' : (Blocks.dinf p x2 : ℝ) ≤ Blocks.dinf p y' + Blocks.dinf y' x2 := by exact_mod_cast t
    rw [Blocks.dinf_comm y' x2] at t'
    linarith
  have hd3 : ‖S.ef p - S.ef x2‖ ≤ 4 * ((S.L : ℝ) ^ 2 * (S.L : ℝ) ^ (q.1 : ℕ)) * eta S.L S.k := by
    rw [norm_emb_sub S.Lpos (SequenceAverages.N0_eq S)]
    exact mul_le_mul_of_nonneg_right (by linarith) heta.le
  have h3 := LocalSpec.dist_le_of_close hd3 h2
  have hL2 : 3 * ((S.L : ℝ) ^ 2 * (S.L : ℝ) ^ (q.1 : ℕ)) * eta S.L S.k ≤ sM S q.1 := by
    rw [hsM]
    have h33 : 3 * (S.L : ℝ) ^ 2 ≤ (S.L : ℝ) ^ 3 := by
      have : (S.L : ℝ) ^ 3 = S.L * (S.L : ℝ) ^ 2 := by ring
      rw [this]; exact mul_le_mul_of_nonneg_right hL (by positivity)
    have : 3 * (S.L : ℝ) ^ 2 ≤ (S.L : ℝ) ^ S.mM := h33.trans hL3
    have hq0 : (0 : ℝ) ≤ (S.L : ℝ) ^ (q.1 : ℕ) * eta S.L S.k := by positivity
    nlinarith [mul_le_mul_of_nonneg_right this hq0]
  nlinarith

end near

variable [NeZero N]

/-- **The first factor at a configuration with a frame of its cube.** If `V` agrees with `U` on the bonds of `□̃⁵`,
the first factor at `U` has the bound of `first_factor_frame` at `V`. -/
theorem first_factor_local (R : SeqDom) {C₁ C₂ C_w : ℝ} (hC₁ : 0 ≤ C₁)
    (hLip : ∀ x y, |prof x - prof y| ≤ C₁ * |x - y|) (hC₂ : 0 ≤ C₂)
    (hSecond : ∀ x a b, |prof (x + a + b) - prof (x + a) - prof (x + b) + prof x| ≤ C₂ * (|a| * |b|))
    (hC_w : 0 < C_w) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    ∃ B₁ : ℝ, 0 ≤ B₁ ∧
      ∀ S : SeqDom, S.L = R.L → ∀ (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
        {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM), 3 ≤ S.mM → 2 ≤ m' → 2 ≤ e →
          21 * S.L ≤ S.L ^ (e - m') →
        ∀ {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD),
          WideDom S (S.ef ⁻¹' ΩD) →
        ∀ (U V : Config N (SequenceAverages.N0 S)) (α : ℝ), RetainedScalarWalkData S hM hR hme heM hD V α →
          Cw S N (dsf0 S) α C₁ C₂ * S.toContSeq.c1 (7 / 16) (dsf0 S) ≤ C_w →
          Cw S N (dsf0 S) α C₁ C₂ * S.toContSeq.c1 (3 / 8) (dsf0 S) ≤ C_w →
          bSE S S N (dsf0 S) C₁ C₂ * (S.L : ℝ) ^ S.mM * S.toContSeq.c1 (3 / 8) (dsf0 S) ≤ C_w →
          10 < S.L ^ S.mT → 8 * (S.L : ℝ) ^ 3 ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) →
          (S.toContSeq).r1 (7 / 16) (dsf0 S) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) →
        ∀ (q : (WalkBridge.toScales S hM hR).Idx), (toDomainsDirichlet S hM hR hD).InD q →
          (∀ μ x, x ∈ tcube S q.1 (cubeC hM hR (q := q)) 5 →
            x + unit _ μ ∈ tcube S q.1 (cubeC hM hR (q := q)) 5 → U μ x = V μ x) →
        ∀ (y : Bp S), VectorBlockTransports S V y 2 → ∀ f : Site (SequenceAverages.N0 S) → Mat,
          let H := hCDir (N := N) S hM hR hD
          let G := fun r => cinv (piD (scalarCubeDir (S := S) hM hR hme heM hD r))
            (scalarCubeOp hM hR hme heM hD U r)
          let cv := max 0 (scalarValueCoeff S N (dsf0 S))
          let cg := max 0 (Real.sqrt N * Cuw1 S S N (dsf0 S) α C₁ 0)
          let ch := B₁ * (1 + 2 ^ 15 * (S.L : ℝ) ^ 2)
          let ρ := 7 / 8 * dsf0 S
          let r := 3 / 8 * dsf0 S
          retainedBlockNorm U β (.field 1) (fun _ => (H q * G q * H q) f) y ≤
            (SequenceAverages.a0 S)⁻¹ * ((cv + cg * (S.L : ℝ) ^ 2 * Real.exp (4 * ρ * (S.L : ℝ) ^ 3) +
              96 * (S.L : ℝ) ^ 2 * (4 * ch * (S.L : ℝ) ^ 2 * Real.exp (8 * r * (S.L : ℝ) ^ 3) +
                257 * (cg * (S.L : ℝ) ^ 2 * Real.exp (4 * ρ * (S.L : ℝ) ^ 3)))) *
              aB S y * ∑ z : Bp S, Real.exp (-(r * S.dF y.1 z.1)) * nrmB S f z) := by
  obtain ⟨B₁, hB₁, hF⟩ := first_factor_frame (N := N) R hC₁ hLip hC₂ hSecond hC_w hβ0 hβ1
  refine ⟨B₁, hB₁, ?_⟩
  intro S hSL hM hR e m' hme heM hM₃ hm he hR₀ ΩD hD hWD U V α hdat hc1 hc2 hc3 hLT hRM hsum q hq hUV y hVT f
  intro H G cv cg ch ρ r
  have hFV := hF S hSL hM hR hme heM hM₃ hD hWD V α hdat hc1 hc2 hc3 hLT hRM hsum q hq y hVT f
  have hK := (scalar_dirichlet_factor_local hM hR hme heM hD U V hM₃ hm he hR₀ hWD q hUV).1
  have hGU : G q = cinv (piD (scalarCubeDir (S := S) hM hR hme heM hD q)) (scalarCubeOp hM hR hme heM hD V q) :=
    hK
  rw [hGU]
  have hq' := inD_of_inDdir S hM hR hD hq
  by_cases hnear : ∃ x2 : Site (SequenceAverages.N0 S),
      (Blocks.dinf x2 y.1 : ℝ) ≤ (S.L : ℝ) ^ (S.toDomSeq).sc y.1 ∧ hWDir S hM hR hD q x2 ≠ 0
  · obtain ⟨x2, hx2, hh⟩ := hnear
    have hh' := dir_cutoff_ne_zero hM hR hD hh
    have hin : ∀ x : Site (SequenceAverages.N0 S), Blocks.dinf x y.1 ≤ S.L ^ S.toDomSeq.sc y.1 →
        x ∈ tcube S q.1 (cubeC hM hR (q := q)) 5 := by
      intro x hx
      have hx' : (Blocks.dinf x y.1 : ℝ) ≤ 3 * (S.L : ℝ) ^ (S.toDomSeq).sc y.1 := by
        have : (Blocks.dinf x y.1 : ℝ) ≤ (S.L : ℝ) ^ (S.toDomSeq).sc y.1 := by exact_mod_cast hx
        have h0 : (0 : ℝ) ≤ (S.L : ℝ) ^ (S.toDomSeq).sc y.1 := by positivity
        linarith
      have hd := near_of_close hM hR hq' hM₃ hx2 (by rw [SFBounds.dinf_self'' S]; omega) hh' hx'
      show dist (S.ef x) (cubeC hM hR (q := q)) ≤ ((5 : ℕ) + 1 : ℝ) * sM S q.1
      have := sM_pos (S := S) q.1
      push_cast; linarith
    rw [fieldNorm_congr hLT β y _ (V := V) fun μ x h1 h2 => hUV μ x (hin x h1) (hin _ h2)]
    exact hFV
  · push_neg at hnear
    refine (fieldNorm_of_vanish β y _ fun x hx => ?_).trans ?_
    · have h0 := hnear x (by exact_mod_cast hx)
      simp only [H, Module.End.mul_apply, hCDir, LinearMap.coe_mk, AddHom.coe_mk, h0, Complex.ofReal_zero,
        zero_smul]
    · have hcv : 0 ≤ cv := le_max_left _ _
      have hcg : 0 ≤ cg := le_max_left _ _
      have hch : 0 ≤ ch := mul_nonneg hB₁ (by positivity)
      have hS0 : 0 ≤ ∑ z : Bp S, Real.exp (-(r * S.dF y.1 z.1)) * nrmB S f z :=
        Finset.sum_nonneg fun z _ => mul_nonneg (Real.exp_pos _).le (nrmB_nonneg _ _)
      have ha0 : 0 ≤ (SequenceAverages.a0 S)⁻¹ := inv_nonneg.mpr (SequenceAverages.a0_pos S).le
      have := aB_pos S y
      positivity

end CoreLean.WalkLocal
