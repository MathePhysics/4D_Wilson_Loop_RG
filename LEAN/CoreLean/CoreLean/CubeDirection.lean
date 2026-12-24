module

public import CoreLean.CubeChartData
public import CoreLean.RetainedSupportedBackgroundDirection

@[expose] public section

/-! # `prop:cube-gauge`, CG4e: the Hölder bound of the comparison solution at the trivial configuration

Proof of `prop:cube-gauge`, "The data and the form": "For the Hölder norm we write `𝔥 = ∫₀¹K(s) ds`, where `K(s)` is the
derivative of `𝓗(𝔟_B)` at `B = sB''` in the direction `B''`; this holds because `𝓗(𝔟₀) = 0`. [...] Lemma
`lem:background-direction` applies to `𝖲` [...] because `27M_c ≥ r₁(½, ⅛δ_⋆) ≥ r₁(½, δ₂)` by `eq:layer-condition`, the
number `r₁(α, δ)` being decreasing in `δ` and `⅛δ_⋆ ≤ δ₂`. Its part (iii), with the exponential bounded by `1`, bounds the
Hölder quotient of the first differences of `K(s)` [...] by `C_K‖B''‖_∞`; the same bound holds for `𝔥`."

The two conditions of `lem:background-direction` on the reblocked minimal sequence `T_□` of `□₀`: `L² ≤ RM = 27M_c`
(`cube_partition`, from `M_c ≥ LR₂M₁` and `R₂ ≥ L`) and `r₁(½, δ) ≤ 27M_c` (`cube_r1_le`, from the third condition of
`eq:layer-condition` with `δ_⋆ > 0` from its second, `⅛δ_⋆ ≤ δ₂ = δ` by `PairSetting.layer_δ₂`, and `r₁` decreasing in `δ`).
In place of the integral, the mean-value inequality is applied to `s ↦ w(∇φ(sb)(x') − ∇φ(sb)(x))`, `φ` the comparison
solution at the trivial configuration (where `∇` is the difference quotient and the transports are `id`), `w` the weight
of the Hölder quotient: its derivative is `w(∇K(s)(x') − ∇K(s)(x))`, `K(s) = Dφ(sb)b`, bounded by `C_K‖b‖` by part (iii)
of the lemma (`retained_supported_background_direction`, the exponential at most `1`), and its value at `s = 0` is `0`
because `φ(0) = 0` (`comparison_holder`).
* `cube_partition`, `cube_r1_le`, `comparison_holder`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete
  RetainedVariational RetainedGauge WalkLocal StepCubes BlockFormDirichlet Transports

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

variable (S : SeqDom)

/-- **`L² ≤ RM`** on the reblocked minimal sequence of `□₀`. -/
theorem cube_partition {hG : G.LieInput} (Q : PairSetting hG S) (R₀ : SeqDom) (P₀ : DerivedConstants hG R₀.L)
    (hP₀ : P₀.Good) (hSL : S.L = R₀.L) (hSame : Q.P.SameNumbers P₀) {n : ℕ} (hn : n + 1 ≤ S.k)
    (k : Fin 4 → Fin (stepQ S n)) : ((cubeT S Q n hn k).L : ℝ) ^ 2 ≤ (cubeT S Q n hn k).toDomSeq.RM := by
  rw [toDomSeq_RM]
  have hcond := Q.isMc.1.1
  rw [Q.layer_R₂, Q.layer_M₁] at hcond
  obtain ⟨-, -, hR₂, -⟩ := hP₀
  have e_R₂ : Q.P.R₂ = P₀.R₂ := hSame.2.2.1
  have hL : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hR₂L : (S.L : ℝ) ≤ Q.P.R₂ := by
    rw [e_R₂, hSL]
    have : R₀.L ≤ P₀.R₂ := by nlinarith only [hR₂]
    exact_mod_cast this
  have hM₁ : (1 : ℝ) ≤ (S.L : ℝ) ^ Q.P.m₁ := one_le_pow₀ hL
  have hRM : (((cubeT S Q n hn k).R * (cubeT S Q n hn k).L ^ (cubeT S Q n hn k).mM : ℕ) : ℝ) =
      27 * (S.L : ℝ) ^ Q.mc := by
    change ((27 * S.L ^ (Q.mc - Q.P.m₁) * S.L ^ Q.P.m₁ : ℕ) : ℝ) = _
    rw [mul_assoc, ← pow_add, Nat.sub_add_cancel Q.m₁_le]
    push_cast; ring
  rw [hRM]
  change (S.L : ℝ) ^ 2 ≤ _
  have h1 : (S.L : ℝ) ^ 2 ≤ (S.L : ℝ) * (Q.P.R₂ : ℝ) * (S.L : ℝ) ^ Q.P.m₁ := by
    have := mul_le_mul_of_nonneg_left hR₂L (by positivity : (0 : ℝ) ≤ S.L)
    nlinarith only [this, hM₁, (by positivity : (0 : ℝ) ≤ S.L * Q.P.R₂)]
  linarith only [h1, hcond, (by positivity : (0 : ℝ) ≤ (S.L : ℝ) ^ Q.mc)]

/-- **`r₁(½, δ) ≤ 27M_c`** on the reblocked minimal sequence of `□₀`, `δ` the rate of `thm:background-field`. -/
theorem cube_r1_le {hG : G.LieInput} (Q : PairSetting hG S) {n : ℕ} (hn : n + 1 ≤ S.k)
    (k : Fin 4 → Fin (stepQ S n)) :
    ((cubeT S Q n hn k).toContSeq).r1 (1 / 2) Q.P.δ ≤
      (((cubeT S Q n hn k).R * (cubeT S Q n hn k).L ^ (cubeT S Q n hn k).mM : ℕ) : ℝ) := by
  obtain ⟨-, hlog, hr1, -⟩ := Q.isMc.1
  have hL3 : (3 : ℝ) ≤ S.L := by exact_mod_cast S.three_le_L
  have hlogL : 0 < Real.log S.L := Real.log_pos (by linarith only [hL3])
  have hMc : 0 < (S.L : ℝ) ^ Q.mc := by positivity
  -- `δ_⋆ > 0`
  have hstar : 0 < Q.layer.δStar := by
    by_contra h
    push_neg at h
    have : 27 * Q.layer.δStar * (S.L : ℝ) ^ Q.mc ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith only [h]) hMc.le
    linarith only [hlog, this, hlogL]
  -- `⅛δ_⋆ ≤ δ₂ = δ`
  have hδ₂ : (1 / 8) * Q.layer.δStar ≤ Q.P.δ := by
    rw [← Q.layer_δ₂]
    unfold LayerConditionData.δStar
    have h1 : min Q.layer.δ₀ (min Q.layer.δ₁ Q.layer.δ₂) ≤ Q.layer.δ₂ := (min_le_right _ _).trans (min_le_right _ _)
    have h2 : 0 < min Q.layer.δ₀ (min Q.layer.δ₁ Q.layer.δ₂) := by
      unfold LayerConditionData.δStar at hstar; linarith only [hstar]
    linarith only [h1, h2]
  have hanti := blockR1_anti S.Lpos (by norm_num : (0 : ℝ) < 1 / 2) (mul_pos (by norm_num) hstar) le_rfl hδ₂
  have hRM : (((cubeT S Q n hn k).R * (cubeT S Q n hn k).L ^ (cubeT S Q n hn k).mM : ℕ) : ℝ) =
      27 * (S.L : ℝ) ^ Q.mc := by
    change ((27 * S.L ^ (Q.mc - Q.P.m₁) * S.L ^ Q.P.m₁ : ℕ) : ℝ) = _
    rw [mul_assoc, ← pow_add, Nat.sub_add_cancel Q.m₁_le]
    push_cast; ring
  rw [hRM]
  exact hanti.trans hr1

variable {S}

/-- **The Hölder quotient of the gradient of the comparison solution at the trivial configuration** (see the module
documentation). -/
theorem comparison_holder {T : SeqDom} (hG : G.LieInput) (Ω : Set (Tor (ellT T.L T.mT))) (V₀ : LBond T → Matˣ)
    (D : Form1 N (SequenceAverages.N0 T) → retainedLayerBonds T Ω → Mat)
    (F₀ : lieForms (n := SequenceAverages.N0 T) hG → Form1 N (SequenceAverages.N0 T))
    {r δ βb B₆ B₆' : ℝ} (hδ : 0 < δ) (hB₆ : 0 ≤ B₆) (hB₆' : 0 ≤ B₆') (hβb1 : βb ≤ 1)
    (hPartition : (T.L : ℝ) ^ 2 ≤ T.toDomSeq.RM)
    (hSum : (T.toContSeq).r1 (1 / 2) δ ≤ ((T.R * T.L ^ T.mM : ℕ) : ℝ))
    (hInner : RetainedSupportedInnerBackgroundAt (S := T) hG Ω RelativeAverage.oneC V₀ D F₀ r δ βb B₆ B₆')
    (b : LBond T → Mat) (hb : ∀ c, b c ∈ G.lieC) (hbr : ‖b‖ ≤ r)
    (x x' : Site (SequenceAverages.N0 T)) (hxx : x ≠ x') (hsc : T.toDomSeq.sc x = T.toDomSeq.sc x')
    (hd : Blocks.d1 x x' ≤ T.L ^ T.toDomSeq.sc x) (γ : List (Bond (SequenceAverages.N0 T))) (hγ : IsShortest x x' γ)
    (β : ℝ) (hβ0 : 0 ≤ β) (hβ : β ≤ βb) (i : Fin 4 × Fin 4) :
    sp T.L T.k (T.toDomSeq.sc x) ^ 2 * ((Blocks.d1 x x' : ℝ) / (T.L : ℝ) ^ (T.toDomSeq.sc x)) ^ (-β) *
      ‖retainedBackgroundGradient RelativeAverage.oneC
          (retainedSupportedComparisonSolution hG Ω RelativeAverage.oneC V₀ D F₀ b) i x' -
        retainedBackgroundGradient RelativeAverage.oneC
          (retainedSupportedComparisonSolution hG Ω RelativeAverage.oneC V₀ D F₀ b) i x‖ ≤
      768 * (T.L : ℝ) ^ 3 * B₆' * (2 ^ 15 * (T.L : ℝ) ^ 2 + 1) * (T.toContSeq).c1 (1 / 2) δ * ‖b‖ := by
  classical
  set φ := retainedSupportedComparisonSolution hG Ω RelativeAverage.oneC V₀ D F₀ with hφ
  set w : ℝ := sp T.L T.k (T.toDomSeq.sc x) ^ 2 * ((Blocks.d1 x x' : ℝ) / (T.L : ℝ) ^ (T.toDomSeq.sc x)) ^ (-β)
    with hw
  set CK : ℝ := 768 * (T.L : ℝ) ^ 3 * B₆' * (2 ^ 15 * (T.L : ℝ) ^ 2 + 1) * (T.toContSeq).c1 (1 / 2) δ with hCK
  have hw0 : 0 ≤ w := by
    rw [hw]
    exact mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (by positivity) _)
  -- the difference of the gradients at `x'` and `x` as a continuous linear map
  let ev : Site (SequenceAverages.N0 T) → Form1 N (SequenceAverages.N0 T) →L[ℂ] Mat := fun y =>
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Site (SequenceAverages.N0 T) => Mat) y).comp
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 4 => Site (SequenceAverages.N0 T) → Mat) i.2)
  let Ψ : Form1 N (SequenceAverages.N0 T) →L[ℂ] Mat := (aC T)⁻¹ •
    (ev (x' + unit _ i.1) - ev x' - (ev (x + unit _ i.1) - ev x))
  have hΨ : ∀ A : Form1 N (SequenceAverages.N0 T),
      retainedBackgroundGradient RelativeAverage.oneC A i x' - retainedBackgroundGradient RelativeAverage.oneC A i x =
        Ψ A := fun A => by
    simp only [retainedBackgroundGradient, Dfw, RelativeAverage.oneC, Ad_one, Ψ, ev, ContinuousLinearMap.coe_smul',
      ContinuousLinearMap.coe_sub', Pi.smul_apply, Pi.sub_apply, ContinuousLinearMap.coe_comp', Function.comp_apply,
      ContinuousLinearMap.proj_apply, smul_sub]
  -- the function of the mean-value inequality
  let f : ℝ → Mat := fun s => w • Ψ (φ ((s : ℂ) • b))
  have hsmall : ∀ s ∈ Icc (0 : ℝ) 1, (∀ c, ((s : ℂ) • b) c ∈ G.lieC) ∧ ‖(s : ℂ) • b‖ ≤ r := fun s hs => by
    refine ⟨fun c => (G.lieCSubmodule hG).smul_mem _ (hb c), ?_⟩
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hs.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) hs.2).trans hbr
  have hderiv : ∀ s ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt f (w • Ψ (fderiv ℂ φ ((s : ℂ) • b) b)) (Icc 0 1) s := fun s hs => by
    obtain ⟨hlie, hr⟩ := hsmall s hs
    have hA := ((hInner.2 _ hlie hr).1).differentiableAt.hasFDerivAt
    have hpath : HasDerivAt (fun t : ℝ => (t : ℂ) • b) ((1 : ℂ) • b) s :=
      ((hasDerivAt_id s).ofReal_comp).smul_const b
    have h1 := (hA.restrictScalars ℝ).comp_hasDerivAt s hpath
    have h2 := ((Ψ.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt s h1).const_smul w
    rw [one_smul] at h2
    exact h2.hasDerivWithinAt
  have hbound : ∀ s ∈ Ico (0 : ℝ) 1, ‖w • Ψ (fderiv ℂ φ ((s : ℂ) • b) b)‖ ≤ CK * ‖b‖ := fun s hs => by
    obtain ⟨hlie, hr⟩ := hsmall s (Ico_subset_Icc_self hs)
    obtain ⟨-, -, h3⟩ := retained_supported_background_direction hG Ω RelativeAverage.oneC V₀ D F₀ hδ hB₆ hB₆'
      hβb1 hPartition hSum hInner ((s : ℂ) • b) hlie hr Finset.univ b hb
      (fun c hc => absurd (Finset.mem_univ c) hc)
    have h := h3 x x' hxx hsc hd γ hγ β hβ0 hβ i
    simp only [RelativeAverage.hol_oneC, Ad_one] at h
    rw [hΨ] at h
    have hexp : Real.exp (-(δ / 2) * retainedDirectionPairDistance T Finset.univ x x') ≤ 1 := by
      rw [Real.exp_le_one_iff]
      have : 0 ≤ retainedDirectionPairDistance T Finset.univ x x' := by
        refine Real.sInf_nonneg ?_
        rintro _ ⟨y, -, rfl⟩
        refine Real.sInf_nonneg ?_
        rintro _ ⟨c, -, rfl⟩
        exact ENNReal.toReal_nonneg
      nlinarith only [this, hδ]
    rw [norm_smul, Real.norm_of_nonneg hw0]
    calc w * ‖Ψ (fderiv ℂ φ ((s : ℂ) • b) b)‖ ≤ CK * Real.exp (-(δ / 2) *
          retainedDirectionPairDistance T Finset.univ x x') * ‖b‖ := by
          rw [hw, hCK]; exact h
      _ ≤ CK * 1 * ‖b‖ := by
          have hCK0 : 0 ≤ CK := by
            rw [hCK]
            unfold Summation.ContSeq.c1
            positivity
          gcongr
      _ = CK * ‖b‖ := by ring
  have hmvt := norm_image_sub_le_of_norm_deriv_le_segment' hderiv hbound 1 ⟨zero_le_one, le_rfl⟩
  have hφ0 : φ 0 = 0 := hInner.1
  have hf0 : f 0 = 0 := by
    simp only [f, Complex.ofReal_zero, zero_smul, hφ0, map_zero, smul_zero]
  rw [hf0, sub_zero, sub_zero, mul_one] at hmvt
  have hf1 : f 1 = w • Ψ (φ b) := by simp only [f, Complex.ofReal_one, one_smul]
  rw [hf1, norm_smul, Real.norm_of_nonneg hw0, ← hΨ] at hmvt
  exact hmvt

end RetainedSmallField
end CoreLean

end
