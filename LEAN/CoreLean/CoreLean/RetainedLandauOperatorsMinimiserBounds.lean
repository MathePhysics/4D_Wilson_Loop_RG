import CoreLean.PairDirichletG1Layer
import CoreLean.RetainedLandauOperatorsStatement

/-! Conversion of the weighted layer response to physical minimiser kernels. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceAverages SequenceIndex SmallFieldBlocks SFBounds
  BlockFormDirichlet BlockFormDirichlet.LayerBump PairConcrete
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "logM" => fun W : Matˣ => LogM (W : Mat)
local notation "spacing[" y "]" => (a0 S * aB S y)
local notation "RM" => ((S.R * S.L ^ S.mM : ℕ) : ℝ)
set_option quotPrecheck false in
local notation "block[" y "]" => Blk S.toDomSeq (S.toDomSeq.sc (y : Bp S).1) y.1

omit [NeZero N] in
/-- The layer spacing differs from that of its initial determining block by at most one upward scale. -/
theorem retained_landau_layerSpacing_le (hRM : 2 * (S.L : ℝ) ≤ RM) (p : LBond S) :
    p.ac ≤ S.L * spacing[layerInitialCenter p] := by
  let x := initialFine S p
  have hx : x ∈ Blk S.toDomSeq p.scale x := by
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
    funext i
    have hDist : Blocks.cd (x i - x i) ≤ Blocks.half S.L p.scale := by
      rw [sub_self, Blocks.cd_zero]
      exact Nat.zero_le _
    exact (Blocks.eq_cen1 S.L_odd (S.toDomSeq.dvd_N p.property.1) (initialFine_inLat S p i) hDist).symm
  have hs := Xc_scale S hRM (rowIndex_mem S p) (Finset.mem_union.2 (Or.inl hx))
  have hL : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hp := pow_le_pow_right₀ hL hs
  change (S.L : ℝ) ^ p.scale * a0 S ≤ S.L * (a0 S * (S.L : ℝ) ^ S.toDomSeq.sc (bc S.toDomSeq x))
  rw [sc_bc]
  rw [pow_succ'] at hp
  convert mul_le_mul_of_nonneg_right hp (a0_pos S).le using 1 <;> ring

omit [NeZero N] in
/-- The initial determining block has no larger spacing than the layer bond. -/
theorem retained_landau_layerSpacing_ge (p : LBond S) : spacing[layerInitialCenter p] ≤ p.ac := by
  let x := initialFine S p
  have hs : S.toDomSeq.sc x ≤ p.scale := by
    by_contra hn
    have h := (S.toDomSeq.mem_iff x (p.scale + 1)).2 (by omega)
    have hh := S.mem_toDomSeq_Ω.1 h
    rw [show S.ef x = p.1.2.1 from ef_initialFine S p] at hh
    exact p.property.2.2.2.1 hh
  have hL : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  change a0 S * (S.L : ℝ)^S.toDomSeq.sc (bc S.toDomSeq x) ≤ (S.L : ℝ)^p.scale * a0 S
  rw [sc_bc, mul_comm (a0 S)]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hL hs) (a0_pos S).le

open scoped Classical in
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2900000 in
-- Convert the scaled point source and spend half the decay on the spacing ratio.
/-- The physical inverse layer kernel has the Landau spacings `a_c⁻² a_p⁻⁴`. -/
theorem retained_landau_layer_kernel_inv_bound {G : GaugeGroup N} (hG : G.LieInput)
    {ΩD : Set (Tor (ellT S.L S.mT))} (V : Config N (SequenceAverages.N0 S))
    (F : Module.End ℂ Forms) {θ C : ℝ} (hC : 0 ≤ C)
    (hScale : Real.log S.L / RM ≤ θ / 2) (hRM : 2 * (S.L : ℝ) ≤ RM) :
    let T := kerLin (ι := retainedLayerBonds S ΩD) (V := lieCE hG)
      (retainedLayerGreenKernel hG V F (ΩD := ΩD))
    (∀ (b p : retainedLayerBonds S ΩD) (Y : lieCE hG),
      ‖(Ring.inverse T (single p Y)).ofLp b‖ ≤ C *
        Real.exp (-θ * dB S (layerInitialCenter b.val) (layerInitialCenter p.val)) * ‖Y‖) →
    RetainedLandauLayerKernelBounds hG ΩD V F (θ / 2) (C * Real.sqrt N * (S.L : ℝ)^2) := by
  classical
  intro T hEntry
  intro c p Z _
  let ν : retainedLayerBonds S ΩD → Mat := Pi.single p ((↑(p.val.ac ^ 4) : ℂ)⁻¹ • Z)
  let μ := retainedLayerScale hG ν
  let x := Ring.inverse T μ
  let d := dB S (layerInitialCenter c.val) (layerInitialCenter p.val)
  let a := c.val.ac
  let b := p.val.ac
  have ha : 0 < a := c.val.ac_pos
  have hb : 0 < b := p.val.ac_pos
  have hμ : μ = single p (μ.ofLp p) := by
    apply PiLp.ext
    intro q
    by_cases hqp : q = p
    · subst q
      simp [single]
    · apply Subtype.ext
      change flat (piProj hG ((q.val.ac : ℂ) • ν q)) = ((single p (μ.ofLp p)).ofLp q : _)
      have h0 : piProj hG (0 : Mat) = 0 :=
        RelativeAverage.piProj_self hG (GaugeGroup.lieCSubmodule hG).zero_mem
      rw [show ν q = 0 from Pi.single_eq_of_ne hqp _, smul_zero, h0, map_zero]
      simp [single, hqp]
  have hpν : ‖μ.ofLp p‖ ≤ Real.sqrt N * b⁻¹ ^ 3 * ‖Z‖ := by
    refine (retainedLayerScale_norm_le hG ν p).trans_eq ?_
    rw [show ν p = ((↑(b ^ 4) : ℂ)⁻¹ • Z) by simp [ν, b], norm_smul,
      norm_inv, Complex.norm_real, Real.norm_of_nonneg (pow_nonneg hb.le _)]
    field_simp [hb.ne'] <;> ring
  have hx : ‖x.ofLp c‖ ≤ C * Real.exp (-θ * d) * (Real.sqrt N * b⁻¹ ^ 3 * ‖Z‖) := by
    have h := hEntry c p (μ.ofLp p)
    rw [← hμ] at h
    exact h.trans (mul_le_mul_of_nonneg_left hpν (mul_nonneg hC (Real.exp_pos _).le))
  have hWeighted : a^3 * ‖retainedLayerGreenSolve hG V F ν c‖ ≤
      C * Real.exp (-θ * d) * (Real.sqrt N * b⁻¹ ^ 3 * ‖Z‖) :=
    (retainedLayerUnscale_norm_le hG x c).trans hx
  have hRatio : b / a ≤ (S.L : ℝ) * (S.L : ℝ) * Real.exp (θ / 2 * d) := by
    let y := layerInitialCenter c.val
    let z := layerInitialCenter p.val
    have hExp := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hScale (dB_nonneg S y z))
    have hL : 0 ≤ (S.L : ℝ) := Nat.cast_nonneg _
    have hCM : 0 ≤ (S.L : ℝ) * aB S y := mul_nonneg hL (aB_pos S y).le
    apply (div_le_iff₀ ha).2
    calc
      _ ≤ S.L * (a0 S * aB S z) := retained_landau_layerSpacing_le hRM p.val
      _ ≤ S.L * (a0 S * (S.L * aB S y * Real.exp (Real.log S.L / RM * d))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (aB_up S y z) (a0_pos S).le) hL
      _ ≤ S.L * (a0 S * (S.L * aB S y * Real.exp (θ / 2 * d))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hExp hCM)
          (a0_pos S).le) hL
      _ = (S.L : ℝ) * (S.L : ℝ) * Real.exp (θ / 2 * d) * spacing[y] := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (retained_landau_layerSpacing_ge c.val) (by positivity)
  have hPhys : ‖retainedLayerGreenSolve hG V F ν c‖ ≤
      (C * Real.exp (-θ * d) * (Real.sqrt N * b⁻¹ ^ 3 * ‖Z‖)) / a^3 :=
    (le_div_iff₀ (pow_pos ha 3)).2 (by rwa [mul_comm ‖retainedLayerGreenSolve hG V F ν c‖])
  refine hPhys.trans ?_
  have hExp : Real.exp (-θ * d) * Real.exp (θ / 2 * d) = Real.exp (-(θ / 2 * d)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  calc
    _ = (C * Real.sqrt N * a⁻¹ ^ 2 * b⁻¹ ^ 4 * ‖Z‖ * Real.exp (-θ * d)) * (b / a) := by
      field_simp [ha.ne', hb.ne'] <;> ring
    _ ≤ (C * Real.sqrt N * a⁻¹ ^ 2 * b⁻¹ ^ 4 * ‖Z‖ * Real.exp (-θ * d)) *
        ((S.L : ℝ) * (S.L : ℝ) * Real.exp (θ / 2 * d)) := mul_le_mul_of_nonneg_left hRatio (by positivity)
    _ = C * Real.sqrt N * (S.L : ℝ)^2 * a⁻¹ ^ 2 * b⁻¹ ^ 4 * Real.exp (-(θ / 2 * d)) * ‖Z‖ := by
      rw [← hExp]
      ring

open scoped Classical in
set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
-- Apply the weighted response to a point source and absorb one spacing ratio in the decay.
/-- The pointwise value and gradient bounds for either retained minimiser kernel. -/
theorem retained_landau_minimiser_kernel_pointwise {G : GaugeGroup N} (hG : G.LieInput)
    {ΩD : Set (Tor (ellT S.L S.mT))} (V : Config N (SequenceAverages.N0 S))
    (F : Module.End ℂ Forms) (p : retainedLayerBonds S ΩD) (Z : Mat)
    {ρ θ C K B : ℝ} (hρ : 0 ≤ ρ) (hθ : 0 < θ) (hρt : ρ ≤ θ / 2)
    (hScale : Real.log S.L / RM ≤ ρ / 2) (hC : 0 ≤ C) (hK : 0 ≤ K) (hB : 0 ≤ B)
    (hRM : 18 * (S.L : ℝ) ≤ RM) (hSum : S.toContSeq.r1 1 (θ / 2) ≤ RM) :
    let T := kerLin (ι := retainedLayerBonds S ΩD) (V := lieCE hG)
      (retainedLayerGreenKernel hG V F (ΩD := ΩD))
    let base := layerInitialCenter p.val
    (∀ (A : Forms) (q : ℕ × Fine × Fin 4), q ∈ QB S →
      ‖Qat S V A q‖ ≤ K * (((S.L : ℝ)^q.1)^4)⁻¹ * ∑ b ∈ Bq S q.1 q.2.1 q.2.2, ‖A b.2 b.1‖) →
    IsUnit T →
    (∀ (b q : retainedLayerBonds S ΩD) (Y : lieCE hG),
      ‖(Ring.inverse T (single q Y)).ofLp b‖ ≤ C *
        Real.exp (-θ * dB S (layerInitialCenter b.val) (layerInitialCenter q.val)) * ‖Y‖) →
    (∀ (A : Forms) (M' : ℝ), 0 ≤ M' →
      (∀ i x, fineAveragingWeight S ρ 3 base x * ‖A i x‖ ≤ M') →
      dirichletWeightedFieldNorm V ρ base (F A) ≤ B * M') →
    let c₁ := 8 * Real.exp ((θ / 2) * (S.L + 2)) * S.toContSeq.c1 1 (θ / 2)
    let c₂ := 2 * (S.L : ℝ)^2 * B * (24 * (N : ℝ) * K * averagingWeightLoss S ρ) * (C * c₁ * Real.sqrt N)
    let ν := Pi.single p.val ((↑(p.val.ac ^ 4) : ℂ)⁻¹ • Z)
    let H := F (QseqStar S (fun _ => True) logM V (retainedLayerInverseL hG ΩD V F ν))
    ∀ (y : Bp S) (x : Fine), x ∈ block[y] → ∀ (i κ : Fin 4) (b : Bool),
      ‖H i x‖ + spacing[y] * ‖vectorSignedDiff b (aC S) V κ H i x‖ ≤
        c₂ * p.val.ac⁻¹ ^ 4 * Real.exp (-(ρ / 2 * dB S y base)) * ‖Z‖ := by
  classical
  intro T base hRow hT hEntry hGreen c₁ c₂ ν H y x hx i κ b
  let sc := p.val.ac
  let M := sc⁻¹ ^ 3 * ‖Z‖
  let C₀ := B * (24 * (N : ℝ) * K * averagingWeightLoss S ρ) * (C * c₁ * Real.sqrt N)
  let d := dB S y base
  let w := Real.exp (ρ * d)
  let s := spacing[y]
  have hsc : 0 < sc := p.val.ac_pos
  have hs : 0 < s := mul_pos (a0_pos S) (aB_pos S y)
  have hw : 0 < w := Real.exp_pos _
  have hC₀ : 0 ≤ C₀ := by dsimp only [C₀, c₁, averagingWeightLoss, Summation.ContSeq.c1]; positivity
  have hν (q : LBond S) : layerAveragingWeight S ρ 1 base q * ‖ν q‖ ≤ M := by
    by_cases h : q = p.val
    · subst q
      rw [show ν p.val = ((↑(sc ^ 4) : ℂ)⁻¹ • Z) by simp [ν, sc]]
      change Real.exp (ρ * dB S base base) * sc ^ (1 : ℝ) * ‖((↑(sc ^ 4) : ℂ)⁻¹ • Z)‖ ≤ _
      rw [Real.rpow_one, show dB S base base = 0 from S.dF_self _, mul_zero, Real.exp_zero,
        one_mul, norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (pow_nonneg hsc.le _)]
      dsimp only [M]
      exact le_of_eq (by field_simp [hsc.ne'] <;> ring)
    · rw [show ν q = 0 by exact Pi.single_eq_of_ne h _, norm_zero, mul_zero]
      dsimp only [M]; positivity
  have hNorm : dirichletWeightedFieldNorm V ρ base H ≤ C₀ * M := by
    have hr := retained_layer_response_weighted hG V F base hρ hθ hρt hC (by dsimp [M]; positivity)
      hK hRM hSum hRow ν hν hT hEntry hGreen
    exact hr.trans_eq (by dsimp only [C₀] <;> ring)
  obtain ⟨hv, hg⟩ := (dirichletWeightedFieldNorm_le_iff V ρ base H).mp hNorm
  have hLoc : ‖H i x‖ + s * ‖vectorSignedDiff b (aC S) V κ H i x‖ ≤ 2 * C₀ * M / (w * s) := by
    apply (le_div_iff₀ (mul_pos hw hs)).2
    have h := add_le_add (hv y i x hx) (hg y b i κ x hx)
    change w * s * ‖H i x‖ + w * s^2 * ‖vectorSignedDiff b (aC S) V κ H i x‖ ≤ _ at h
    convert h using 1 <;> ring
  have hRM₂ : 2 * (S.L : ℝ) ≤ RM := by linarith [(show (0 : ℝ) ≤ S.L by positivity)]
  have hRatio : sc / s ≤ (S.L : ℝ)^2 * Real.exp (ρ / 2 * d) := by
    have hAc := retained_landau_layerSpacing_le hRM₂ p.val
    have hScale' := aB_up S y base
    have hD := dB_nonneg S y base
    have hExp := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hScale hD)
    apply (div_le_iff₀ hs).2
    calc
      _ ≤ (S.L : ℝ) * (a0 S * aB S base) := hAc
      _ ≤ (S.L : ℝ) * (a0 S * (S.L * aB S y * Real.exp (Real.log S.L / RM * d))) := by
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hScale' (a0_pos S).le) (by positivity)
      _ ≤ (S.L : ℝ) * (a0 S * (S.L * aB S y * Real.exp (ρ / 2 * d))) := by
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hExp (mul_nonneg (Nat.cast_nonneg _) (aB_pos S y).le))
          (a0_pos S).le) (Nat.cast_nonneg _)
      _ = _ := by dsimp only [s]; ring
  have hwExp : Real.exp (ρ / 2 * d) / w = Real.exp (-(ρ / 2 * d)) := by
    dsimp only [w]
    rw [← Real.exp_sub]
    congr 1
    ring
  refine hLoc.trans ?_
  calc
    _ = (2 * C₀ * sc⁻¹ ^ 4 * ‖Z‖ / w) * (sc / s) := by dsimp only [M]; field_simp [hsc.ne', hw.ne', hs.ne'] <;> ring
    _ ≤ (2 * C₀ * sc⁻¹ ^ 4 * ‖Z‖ / w) * ((S.L : ℝ)^2 * Real.exp (ρ / 2 * d)) :=
      mul_le_mul_of_nonneg_left hRatio (by positivity)
    _ = c₂ * sc⁻¹ ^ 4 * (Real.exp (ρ / 2 * d) / w) * ‖Z‖ := by
      dsimp only [c₂, C₀]
      ring
    _ = _ := by rw [hwExp]

end

end CoreLean.WalkLocal
