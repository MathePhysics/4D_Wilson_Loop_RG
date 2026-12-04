import CoreLean.RetainedLandauOperatorsMinimiserBounds
import CoreLean.PropagatorsCorScalarWeighted
import CoreLean.QLieC
import CoreLean.RetainedLandauDivergenceRecoverHolder
import CoreLean.RetainedFluctuationPropagatorC5

/-! The physical cutoff estimates for the two retained minimisers. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceAverages SequenceIndex SmallFieldBlocks SFBounds
  BlockFormDirichlet BlockFormDirichlet.LayerBump PairConcrete SequenceOperators RelativeAverage Transports
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "logM" => fun W : Matˣ => LogM (W : Mat)
local notation "spacing[" y "]" => (a0 S * aB S y)
local notation "RM" => ((S.R * S.L ^ S.mM : ℕ) : ℝ)

open scoped Classical in
/-- The minimiser cutoff estimate of clause (iii), with the physical
factor a_y⁻¹ in the rescaled Hölder norm and decay δ / 2. -/
def RetainedLandauMinimiserCutoffClaim {G : GaugeGroup N}
    (ΩD : Set (Tor (ellT S.L S.mT))) (U V : Config N (SequenceAverages.N0 S))
    (H : (LBond S → Mat) →ₗ[ℂ] Forms) (δ : ℝ) (Bβ : ℝ → ℝ) : Prop :=
  ∀ (y : Bp S) (p : retainedLayerBonds S ΩD) (Z : Mat), Z ∈ G.lieC →
    let W := H (Pi.single p.val ((↑(p.val.ac ^ 4) : ℂ)⁻¹ • Z))
    ∀ β β₀ : ℝ, 0 ≤ β → β ≤ β₀ → β₀ < 1 →
      ∀ (ζ : Fine → ℝ) (Z₀ Zβ : ℝ), 0 ≤ Z₀ → 0 ≤ Zβ →
        BlockHolderCutoff S y β ζ Z₀ Zβ → ∀ (i κ : Fin 4) (b : Bool),
        ScalarCutoffHolderBound U V y β
          (fun x => (ζ x : ℂ) • vectorSignedDiff b (aC S) V κ W i x)
          (Bβ β₀ * spacing[y]⁻¹ * ((Z₀ + Zβ) * p.val.ac⁻¹ ^ 4) *
            Real.exp (-(δ / 2 * dB S y (layerInitialCenter p.val))) * ‖Z‖)

/-- The physical cutoff estimates of clause (iii) for Hπ and H₁. -/
def RetainedLandauOperatorsCutoffClaims {G : GaugeGroup N} (hG : G.LieInput)
    (ΩD : Set (Tor (ellT S.L S.mT))) (U V : Config N (SequenceAverages.N0 S))
    (J : Forms) (δ : ℝ) (Bβ : ℝ → ℝ) : Prop :=
  RetainedLandauMinimiserCutoffClaim (G := G) ΩD U V (dirichletHpi hG ΩD V J) δ Bβ ∧
  RetainedLandauMinimiserCutoffClaim (G := G) ΩD U V (dirichletH1 hG ΩD V J) δ Bβ

/-- The arbitrary-cutoff Green gradient estimate on order-minus-three
weighted sources used in the minimiser proof. -/
def RetainedLandauWeightedGreenCutoff (U V : Config N (SequenceAverages.N0 S))
    (F : Module.End ℂ Forms) (ρ β₀ B : ℝ) : Prop :=
  ∀ (base : Bp S) (f : Forms) (M : ℝ), 0 ≤ M →
    (∀ i x, fineAveragingWeight S ρ 3 base x * ‖f i x‖ ≤ M) →
    ∀ (y : Bp S) (β : ℝ), 0 ≤ β → β ≤ β₀ →
      ∀ (ζ : Fine → ℝ) (Z₀ Zβ : ℝ), 0 ≤ Z₀ → 0 ≤ Zβ →
        BlockHolderCutoff S y β ζ Z₀ Zβ → ∀ (i κ : Fin 4) (b : Bool),
        ScalarCutoffHolderBound U V y β
          (fun x => (ζ x : ℂ) • vectorSignedDiff b (aC S) V κ (F f) i x)
          (B * (Z₀ + Zβ) * spacing[y]⁻¹ ^ 2 *
            Real.exp (-(ρ * dB S y base)) * M)

private theorem retainedMinimiserCutoff_mono {U V : Config N (SequenceAverages.N0 S)}
    {y : Bp S} {β M M' : ℝ} {f : Fine → Mat}
    (h : ScalarCutoffHolderBound U V y β f M) (hM : M ≤ M') :
    ScalarCutoffHolderBound U V y β f M' :=
  ⟨h.1.trans hM, h.2.trans (mul_le_mul_of_nonneg_left hM
    (Real.rpow_nonneg (mul_pos (a0_pos S) (aB_pos S y)).le _))⟩

/-- The stated kernel constant after the inverse layer weight, transpose
average, weighted Green bound, and conversion of one spacing ratio. -/
def retainedLandauMinimiserCutoffConstant (S : SeqDom) (N : ℕ) (ρ θ C K B : ℝ) : ℝ :=
  (S.L : ℝ)^2 * B * (24 * (N : ℝ) * K * averagingWeightLoss S ρ) *
    (C * (8 * Real.exp ((θ / 2) * (S.L + 2)) * S.toContSeq.c1 1 (θ / 2)) * Real.sqrt N)

open scoped Classical in
set_option maxRecDepth 4096 in
set_option maxHeartbeats 3400000 in
-- Pass a normalized layer point source through the inverse and transpose average.
/-- The minimiser cutoff bound follows from the weighted arbitrary-cutoff
estimate for its fine Green operator. -/
theorem retained_landau_minimiser_cutoff_of_weighted {G : GaugeGroup N} (hG : G.LieInput)
    {ΩD : Set (Tor (ellT S.L S.mT))} (U V : Config N (SequenceAverages.N0 S))
    (F : Module.End ℂ Forms) {ρ θ C K : ℝ} (B : ℝ → ℝ)
    (hρ : 0 ≤ ρ) (hθ : 0 < θ) (hρt : ρ ≤ θ / 2)
    (hScale : Real.log S.L / RM ≤ ρ / 2) (hC : 0 ≤ C) (hK : 0 ≤ K)
    (hB : ∀ β₀, 0 ≤ β₀ → β₀ < 1 → 0 ≤ B β₀)
    (hRM : 18 * (S.L : ℝ) ≤ RM) (hSum : S.toContSeq.r1 1 (θ / 2) ≤ RM)
    (hRow : ∀ (A : Forms) (q : ℕ × Fine × Fin 4), q ∈ QB S →
      ‖Qat S V A q‖ ≤ K * (((S.L : ℝ)^q.1)^4)⁻¹ *
        ∑ b ∈ Bq S q.1 q.2.1 q.2.2, ‖A b.2 b.1‖)
    (hGreen : ∀ β₀, 0 ≤ β₀ → β₀ < 1 → RetainedLandauWeightedGreenCutoff U V F ρ β₀ (B β₀)) :
    let T := kerLin (ι := retainedLayerBonds S ΩD) (V := lieCE hG)
      (retainedLayerGreenKernel hG V F (ΩD := ΩD))
    IsUnit T →
    (∀ (b p : retainedLayerBonds S ΩD) (Z : lieCE hG),
      ‖(Ring.inverse T (single p Z)).ofLp b‖ ≤ C *
        Real.exp (-θ * dB S (layerInitialCenter b.val) (layerInitialCenter p.val)) * ‖Z‖) →
    RetainedLandauMinimiserCutoffClaim (G := G) ΩD U V
      (F ∘ₗ QseqStar S (fun _ => True) logM V ∘ₗ retainedLayerInverseL hG ΩD V F)
      ρ (fun β₀ => retainedLandauMinimiserCutoffConstant S N ρ θ C K (B β₀)) := by
  intro T hT hEntry y p Z _ W β β₀ hβ hβ₀ hβ₁ ζ Z₀ Zβ hZ₀ hZβ hCut i κ b
  let a := p.val.ac
  let base := layerInitialCenter p.val
  let M := a⁻¹ ^ 3 * ‖Z‖
  let ν : LBond S → Mat := Pi.single p.val ((↑(a ^ 4) : ℂ)⁻¹ • Z)
  let μ := retainedLayerInverseL hG ΩD V F ν
  let f := QseqStar S (fun _ => True) logM V μ
  let c₁ := 8 * Real.exp ((θ / 2) * (S.L + 2)) * S.toContSeq.c1 1 (θ / 2)
  let CInv := C * c₁ * (Real.sqrt N * M)
  let CQ := 24 * (N : ℝ) * K * averagingWeightLoss S ρ
  let d := dB S y base
  let s := spacing[y]
  have ha : 0 < a := p.val.ac_pos
  have hs : 0 < s := mul_pos (a0_pos S) (aB_pos S y)
  have hM : 0 ≤ M := by dsimp only [M]; positivity
  have hc₁ : 0 ≤ c₁ := by dsimp only [c₁, Summation.ContSeq.c1]; positivity
  have hCInv : 0 ≤ CInv := by dsimp only [CInv]; positivity
  have hCQ : 0 ≤ CQ := by dsimp only [CQ, averagingWeightLoss]; positivity
  have hν (q : LBond S) : layerAveragingWeight S ρ 1 base q * ‖ν q‖ ≤ M := by
    by_cases h : q = p.val
    · subst q
      rw [show ν p.val = ((↑(a ^ 4) : ℂ)⁻¹ • Z) by simp [ν]]
      change Real.exp (ρ * dB S base base) * a ^ (1 : ℝ) * ‖((↑(a ^ 4) : ℂ)⁻¹ • Z)‖ ≤ _
      rw [Real.rpow_one, show dB S base base = 0 from S.dF_self _, mul_zero, Real.exp_zero,
        one_mul, norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (pow_nonneg ha.le _)]
      dsimp only [M]
      exact le_of_eq (by field_simp [ha.ne'] <;> ring)
    · simpa only [ν, Pi.single_eq_of_ne h, norm_zero, mul_zero] using hM
  have hRM₂ : 2 * (S.L : ℝ) ≤ RM :=
    (mul_le_mul_of_nonneg_right (by norm_num : (2 : ℝ) ≤ 18) (Nat.cast_nonneg S.L)).trans hRM
  have hLayer (q : LBond S) : layerAveragingWeight S ρ 3 base q * ‖μ q‖ ≤ CInv :=
    retainedLayerInverseL_weighted hG ΩD V F base hρ hθ hρt hC hM hRM₂ hSum ν hν hT hEntry q
  have hSource := (qseq_weighted_bounds_of_rows S V hK hRow hRM hρ
    (σ := 3) (by norm_num) base).2 μ CInv hCInv hLayer
  have hRatio : a / s ≤ (S.L : ℝ)^2 * Real.exp (ρ / 2 * d) := by
    have hAc := retained_landau_layerSpacing_le hRM₂ p.val
    have hSpacing := aB_up S y base
    have hExp := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hScale (dB_nonneg S y base))
    apply (div_le_iff₀ hs).2
    calc
      _ ≤ (S.L : ℝ) * (a0 S * aB S base) := hAc
      _ ≤ (S.L : ℝ) * (a0 S * (S.L * aB S y * Real.exp (Real.log S.L / RM * d))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hSpacing (a0_pos S).le) (by positivity)
      _ ≤ (S.L : ℝ) * (a0 S * (S.L * aB S y * Real.exp (ρ / 2 * d))) := by
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hExp (mul_nonneg (Nat.cast_nonneg _) (aB_pos S y).le))
          (a0_pos S).le) (Nat.cast_nonneg _)
      _ = _ := by dsimp only [s]; ring
  have hF : F f = W := rfl
  rw [← hF]
  refine retainedMinimiserCutoff_mono ((hGreen β₀ (hβ.trans hβ₀) hβ₁)
    base f (CQ * CInv) (mul_nonneg hCQ hCInv) hSource y β hβ hβ₀
    ζ Z₀ Zβ hZ₀ hZβ hCut i κ b) ?_
  let A := B β₀ * (Z₀ + Zβ) * s⁻¹ * (CQ * (C * c₁ * Real.sqrt N)) * a⁻¹ ^ 4 * ‖Z‖
  have hBβ := hB β₀ (hβ.trans hβ₀) hβ₁
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have hDecay : Real.exp (-(ρ * d)) * Real.exp (ρ / 2 * d) =
      Real.exp (-(ρ / 2 * d)) := by rw [← Real.exp_add]; congr 1; ring
  change B β₀ * (Z₀ + Zβ) * s⁻¹ ^ 2 * Real.exp (-(ρ * d)) * (CQ * CInv) ≤ _
  calc
    _ = (A * Real.exp (-(ρ * d))) * (a / s) := by
      dsimp only [A, CInv, M, d]
      field_simp [ha.ne', hs.ne']
      <;> ring
    _ ≤ (A * Real.exp (-(ρ * d))) * ((S.L : ℝ)^2 * Real.exp (ρ / 2 * d)) :=
      mul_le_mul_of_nonneg_left hRatio (mul_nonneg hA (Real.exp_pos _).le)
    _ = _ := by
      rw [show (A * Real.exp (-(ρ * d))) * ((S.L : ℝ)^2 * Real.exp (ρ / 2 * d)) =
        (S.L : ℝ)^2 * A * (Real.exp (-(ρ * d)) * Real.exp (ρ / 2 * d)) by ring, hDecay]
      dsimp only [retainedLandauMinimiserCutoffConstant, s, A, CQ, c₁, d, a, base]
      ring

open scoped Classical in
set_option maxRecDepth 4096 in
/-- The cutoff estimates on both physical minimisers, from their signed
weighted Green estimates and retained layer inverse kernels. -/
theorem retained_landau_operators_cutoff_of_weighted {G : GaugeGroup N} (hG : G.LieInput)
    {ΩD : Set (Tor (ellT S.L S.mT))} (U V : Config N (SequenceAverages.N0 S)) (J : Forms)
    {ρ θ C K : ℝ} (B : ℝ → ℝ)
    (hρ : 0 ≤ ρ) (hθ : 0 < θ) (hρt : ρ ≤ θ / 2)
    (hScale : Real.log S.L / RM ≤ ρ / 2) (hC : 0 ≤ C) (hK : 0 ≤ K)
    (hB : ∀ β₀, 0 ≤ β₀ → β₀ < 1 → 0 ≤ B β₀)
    (hRM : 18 * (S.L : ℝ) ≤ RM) (hSum : S.toContSeq.r1 1 (θ / 2) ≤ RM)
    (hRow : ∀ (A : Forms) (q : ℕ × Fine × Fin 4), q ∈ QB S →
      ‖Qat S V A q‖ ≤ K * (((S.L : ℝ)^q.1)^4)⁻¹ *
        ∑ b ∈ Bq S q.1 q.2.1 q.2.2, ‖A b.2 b.1‖) :
    let Fπ := dirichletGpi S hG (⟨fun _ => True, logM, V, J, 1, S.ef ⁻¹' ΩD⟩ : Data S N)
    let F₁ := dirichletG1 hG ΩD V J
    (∀ (F : Module.End ℂ Forms), F = Fπ ∨ F = F₁ →
      let T := kerLin (ι := retainedLayerBonds S ΩD) (V := lieCE hG)
        (retainedLayerGreenKernel hG V F (ΩD := ΩD))
      IsUnit T ∧
      (∀ (b p : retainedLayerBonds S ΩD) (Z : lieCE hG),
        ‖(Ring.inverse T (single p Z)).ofLp b‖ ≤ C *
          Real.exp (-θ * dB S (layerInitialCenter b.val) (layerInitialCenter p.val)) * ‖Z‖) ∧
      (∀ β₀, 0 ≤ β₀ → β₀ < 1 → RetainedLandauWeightedGreenCutoff U V F ρ β₀ (B β₀))) →
    RetainedLandauOperatorsCutoffClaims hG ΩD U V J ρ
      (fun β₀ => retainedLandauMinimiserCutoffConstant S N ρ θ C K (B β₀)) := by
  intro Fπ F₁ hInput
  have hLift (F : Module.End ℂ Forms) (hF : F = Fπ ∨ F = F₁) :=
    retained_landau_minimiser_cutoff_of_weighted hG U V F B hρ hθ hρt hScale hC hK hB hRM hSum
      hRow (hInput F hF).2.2 (hInput F hF).1 (hInput F hF).2.1
  exact ⟨hLift Fπ (Or.inl rfl), hLift F₁ (Or.inr rfl)⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2600000 in
-- Sum the arbitrary output cutoff estimates of the operator over determining blocks.
/-- The weighted arbitrary-cutoff input follows from the corrected
Green operator's physical cutoff rows. -/
theorem retained_landau_weighted_green_cutoff_of_rows {G : GaugeGroup N} (hG : G.LieInput)
    (U V : Config N (SequenceAverages.N0 S)) (F : Module.End ℂ Forms)
    {r ρ β₀ ε B₀ Bβ B'₀ B'β c : ℝ}
    (hRows : RetainedLandauGreenBounds U V F r β₀ ε B₀ Bβ B'₀ B'β)
    (hProject : ∀ f, F (piF1 hG Set.univ f) = F f)
    (hr : 0 ≤ r) (hρ : 0 ≤ ρ) (hρr : ρ ≤ r / 8) (hScale : 4 * Real.log S.L ≤ (r / 8) * RM)
    (hBβ : 0 ≤ Bβ)
    (hSum : ∀ y : Bp S, (∑ p : Bp S, Real.exp (-((r - 2 * (r / 8)) * dB S y p))) ≤ c) :
    RetainedLandauWeightedGreenCutoff U V F ρ β₀
      ((S.L : ℝ)^(4 : ℝ) * Bβ * c * Real.sqrt N) := by
  intro base f M hM hf y β hβ hβ₀ ζ Z₀ Zβ hZ₀ hZβ hζ i κ b
  let f' := piF1 hG Set.univ f
  let M' := Real.sqrt N * M
  let T : Forms →ₗ[ℂ] (Fine → Mat) := LinearMap.proj i ∘ₗ vectorSignedDiff b (aC S) V κ ∘ₗ F
  have hWeight (p : Bp S) (j : Fin 4) (x : Fine) (hx : x ∈
      Blk S.toDomSeq (S.toDomSeq.sc p.val) p.val) :
      Real.exp (ρ * dB S p base) * ‖f' j x‖ ≤ spacing[p]^(-3 : ℝ) * M' := by
    have hf' := hf j x
    rw [fineAveragingWeight_eq_of_mem_block hx] at hf'
    have hs : 0 < spacing[p] := mul_pos (a0_pos S) (aB_pos S p)
    have hUnweighted : Real.exp (ρ * dB S p base) * ‖f j x‖ ≤ spacing[p]^(-3 : ℝ) * M := by
      calc
        _ = spacing[p]^(-3 : ℝ) * (Real.exp (ρ * dB S p base) * spacing[p]^(3 : ℝ) * ‖f j x‖) := by
          rw [show spacing[p]^(-3 : ℝ) * (Real.exp (ρ * dB S p base) * spacing[p]^(3 : ℝ) * ‖f j x‖) =
            (spacing[p]^(-3 : ℝ) * spacing[p]^(3 : ℝ)) *
              (Real.exp (ρ * dB S p base) * ‖f j x‖) by ring,
            ← Real.rpow_add hs, show (-3 : ℝ) + 3 = 0 by norm_num, Real.rpow_zero, one_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_left hf' (Real.rpow_nonneg hs.le _)
    have hProj : ‖f' j x‖ ≤ Real.sqrt N * ‖f j x‖ := by
      change ‖piF1 hG Set.univ f j x‖ ≤ _
      rw [piF1_univ_apply S hG]
      exact opNorm_proj_le hG _
    exact (mul_le_mul_of_nonneg_left hProj (Real.exp_pos _).le).trans
      (by
        have h := mul_le_mul_of_nonneg_left hUnweighted (Real.sqrt_nonneg N)
        convert h using 1 <;> (try dsimp only [M']) <;> ring)
  have hCut := weighted_scalar_cutoff_holder_of_blocks hG T y base ζ
    (U := U) (V := V) (β := β) (σ := -3) (q := 1) hr hρ hρr hScale (by norm_num) (hSum y)
    (mul_nonneg hBβ (add_nonneg hZ₀ hZβ)) (mul_nonneg (Real.sqrt_nonneg _) hM) ?_
    f' (QLieC.piF1_mem hG Set.univ f) hWeight
  · change ScalarCutoffHolderBound U V y β
      (fun x => (ζ x : ℂ) • vectorSignedDiff b (aC S) V κ (F f') i x) _ at hCut
    rw [show F f' = F f from hProject f] at hCut
    convert hCut using 1
    rw [show (-3 : ℝ) + 1 = -(2 : ℕ) by norm_num, Real.rpow_neg_natCast, zpow_neg,
      zpow_natCast, ← inv_pow, div_eq_mul_inv, ← Real.exp_neg]
    try dsimp only [M']
    ring
  · intro p f₀ A hA _ hSupp hNorm
    have h := hRows.outputHolder y p β hβ hβ₀ ζ Z₀ Zβ hZ₀ hZβ hζ b i κ f₀ A hA hSupp hNorm
    convert h using 1
    · rfl
    · rw [Real.rpow_one]
      ring

/-- The signed weighted Green estimate with the determining partition
used to localize its output. -/
def RetainedLandauDeterminingGreenCutoff (V : Config N (SequenceAverages.N0 S))
    (F : Module.End ℂ Forms) (ρ β₀ B : ℝ) : Prop :=
  ∀ (base : Bp S) (f : Forms) (M : ℝ), 0 ≤ M →
    (∀ i x, fineAveragingWeight S ρ 3 base x * ‖f i x‖ ≤ M) →
    ∀ (y : Bp S) (β : ℝ), 0 ≤ β → β ≤ β₀ → ∀ (i κ : Fin 4) (b : Bool),
      Real.exp (ρ * dB S y base) * scalarCutoffNorm V y β (determiningCutoff y)
        (vectorSignedDiff b (aC S) V κ (F f) i) ≤ spacing[y]⁻¹ ^ 2 * (B * M)

/-- Read the signed determining-cutoff estimate in the fine-weight
form used for sources obtained from the transpose layer average. -/
theorem retained_landau_determining_cutoff_of_blocks
    (V : Config N (SequenceAverages.N0 S)) (F : Module.End ℂ Forms) {ρ β₀ B : ℝ}
    (hBlock : ∀ (base : Bp S) (f : Forms) (M : ℝ), 0 ≤ M →
      (∀ (p : Bp S) i x, x ∈ Blk S.toDomSeq (S.toDomSeq.sc p.val) p.val →
        Real.exp (ρ * dB S p base) * ‖f i x‖ ≤ spacing[p]^(-3 : ℝ) * M) →
      ∀ (y : Bp S) (β : ℝ), 0 ≤ β → β ≤ β₀ → ∀ (i κ : Fin 4) (b : Bool),
      Real.exp (ρ * dB S y base) * scalarCutoffNorm V y β (determiningCutoff y)
        (vectorSignedDiff b (aC S) V κ (F f) i) ≤ spacing[y]^(-2 : ℝ) * (B * M)) :
    RetainedLandauDeterminingGreenCutoff V F ρ β₀ B := by
  intro base f M hM hf y β hβ hβ₀ i κ b
  have h := hBlock base f M hM
    (retainedFluctuation_block_source_of_fine_weight ρ M base f hf) y β hβ hβ₀ i κ b
  rw [show (-2 : ℝ) = -(2 : ℕ) by norm_num, Real.rpow_neg_natCast,
    zpow_neg, zpow_natCast, ← inv_pow] at h
  exact h

/-- The loss from the determining partition and the two cutoff norms. -/
def retainedLandauArbitraryCutoffLoss (S : SeqDom) (ρ : ℝ) : ℝ :=
  8 * ((48 + 288 * (S.L : ℝ)) * ((S.L : ℝ)^2 * Real.exp (ρ * (16 * S.L))))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3800000 in
-- Recover the local norm before imposing the requested output cutoff.
/-- Transfer a weighted family of determining-cutoff estimates for one
scalar field to an arbitrary cutoff in the two physical Hölder norms. -/
theorem retained_landau_scalar_cutoff_of_determining {G : GaugeGroup N}
    {D : Set Fine} (hWide : WideDom S D) (U V : Config N (SequenceAverages.N0 S))
    (X : Forms) {α ρ β M : ℝ} (hU : LatticeKappa.IsGField G U) (hα : 0 ≤ α)
    (hαs : 32 * (S.L : ℝ) * α ≤ 1) (hReg : RegCovFieldOn S (nearD S D) U X α)
    (hMove : V = AverageHolo.moveC U (truncD S D X))
    (hRM : 8 * (S.L : ℝ)^2 ≤ RM) (hρ : 0 ≤ ρ) (hβ : 0 ≤ β) (hβ₁ : β ≤ 1) (hM : 0 ≤ M)
    (hTrans : ∀ y : Bp S, VectorBlockTransports S V y 2)
    (y base : Bp S) (g : Fine → Mat) (ζ : Fine → ℝ) {Z₀ Zβ : ℝ}
    (hZ₀ : 0 ≤ Z₀) (hZβ : 0 ≤ Zβ) (hζ : BlockHolderCutoff S y β ζ Z₀ Zβ)
    (hFixed : ∀ p : Bp S, Real.exp (ρ * dB S p base) * scalarCutoffNorm V p β (determiningCutoff p) g ≤
      spacing[p]⁻¹ ^ 2 * M) :
    ScalarCutoffHolderBound U V y β (fun x => (ζ x : ℂ) • g x)
      (retainedLandauArbitraryCutoffLoss S ρ * (Z₀ + Zβ) * spacing[y]⁻¹ ^ 2 *
        Real.exp (-(ρ * dB S y base)) * M) := by
  let w (p : Bp S) := Real.exp (ρ * dB S p base)
  let k := (48 + 288 * (S.L : ℝ)) * ((S.L : ℝ)^2 * Real.exp (ρ * (16 * S.L)))
  have hw : landauWeightOfRate ρ w := by
    refine ⟨fun _ => Real.exp_pos _, fun p q => ?_⟩
    dsimp only [w]
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have h := mul_le_mul_of_nonneg_left (S.dF_triangle p.val q.val base.val) hρ
    simpa only [dB, mul_add] using h
  have hk : 0 ≤ k := by dsimp only [k]; positivity
  have hwCut (p : Bp S) : w p * spacing[p]^2 * scalarCutoffNorm V p β (determiningCutoff p) g ≤ M := by
    let s := spacing[p]
    have hs : 0 < s := mul_pos (a0_pos S) (aB_pos S p)
    have h := hFixed p
    change w p * scalarCutoffNorm V p β (determiningCutoff p) g ≤ s⁻¹ ^ 2 * M at h
    calc
      _ = s^2 * (w p * scalarCutoffNorm V p β (determiningCutoff p) g) := by
        change w p * s^2 * scalarCutoffNorm V p β (determiningCutoff p) g = _
        ring
      _ ≤ s^2 * (s⁻¹ ^ 2 * M) := mul_le_mul_of_nonneg_left h (sq_nonneg _)
      _ = _ := by field_simp [hs.ne']
  have hRecovered := retained_landau_localHolder_of_cutoffs V hρ hβ hβ₁
    hM hRM w hw hTrans g hwCut
  have hPow : spacing[y]^(-2 : ℝ) = spacing[y]⁻¹ ^ 2 := by
    rw [show (-2 : ℝ) = -(2 : ℕ) by norm_num, Real.rpow_neg_natCast, zpow_neg, zpow_natCast, inv_pow]
  have hTransport (x x' : Fine) (path : List (Bond (SequenceAverages.N0 S)))
      (hx' : Blocks.dinf x' y.1 < S.L ^ S.toDomSeq.sc y.1)
      (hlen : Blocks.d1 x x' ≤ S.L ^ S.toDomSeq.sc y.1) (hPath : IsShortest x x' path) :
      ‖Ad (V.hol path) (g x')‖ ≤ 2 * ‖g x'‖ :=
    hTrans y x path (Or.inr (by rwa [hPath.2.1])) hPath.1 (hPath.2.2.le.trans hlen) (g x')
  let A := (2 * k) * (Z₀ + Zβ) * spacing[y]⁻¹ ^ 2 * Real.exp (-(ρ * dB S y base)) * M
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have hSize : scalarCutoffNorm V y β ζ g ≤ A := by
    have h := landauScalarCutoffNorm_le_localHolder V w (fun p => (hw.1 p).le) y β (-2) ζ
      (fun (_ : Unit) => g) () hζ hZ₀ hZβ (by norm_num) hTransport
    rw [hPow] at h
    have hbound := h.trans (mul_le_mul_of_nonneg_left hRecovered
      (mul_nonneg (by positivity) (sq_nonneg _)))
    apply (mul_le_mul_iff_right₀ (hw.1 y)).mp
    rw [mul_comm (w y) A]
    refine hbound.trans ?_
    change (Z₀ + Zβ * 2) * spacing[y]⁻¹ ^ 2 * (k * M) ≤ A * w y
    have hZ : Z₀ + Zβ * 2 ≤ 2 * (Z₀ + Zβ) := by linarith
    refine (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hZ (sq_nonneg _)) (by positivity)).trans_eq ?_
    dsimp only [A, w]
    rw [Real.exp_neg]
    field_simp [(Real.exp_pos (ρ * dB S y base)).ne'] <;> ring
  have hRM' : 3 * (S.L : ℝ) ≤ RM := by
    have hL : (3 : ℝ) ≤ S.L := by exact_mod_cast S.three_le_L
    nlinarith only [hRM, hL]
  have hReal := scalarCutoffNorm_background_le G hWide hRM' U hU X hα hαs hReg y hβ₁ ζ hζ g
  rw [← hMove] at hReal
  have hLoss : 1 + 12 * (S.L : ℝ) * α ≤ 2 := by nlinarith only [hαs]
  have hRealSize : scalarCutoffNorm U y β ζ g ≤ 2 * A :=
    hReal.trans ((mul_le_mul_of_nonneg_right hLoss (by
      unfold scalarCutoffNorm
      exact add_nonneg holderNorm_nonneg (norm_nonneg _))).trans
      (mul_le_mul_of_nonneg_left hSize (by norm_num)))
  let v : Fine → Mat := fun x => (ζ x : ℂ) • g x
  have hLocV : holderNorm S.L (S.toDomSeq.sc y.1) V β (fun (_ : Unit) => v) + ‖v‖ ≤ A := hSize
  have hLocU : holderNorm S.L (S.toDomSeq.sc y.1) U β (fun (_ : Unit) => v) ≤ 2 * A :=
    (le_add_of_nonneg_right (norm_nonneg v)).trans hRealSize
  have hSup (x : Fine) : ‖v x‖ ≤ A :=
    (norm_le_pi_norm v x).trans ((le_add_of_nonneg_left holderNorm_nonneg).trans hLocV)
  have hUG (μ x) : (U μ x : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ := G.unitary _ (hU μ x)
  have hPath (path : List (Bond (SequenceAverages.N0 S))) (Z : Mat) :
      ‖Ad (U.hol path) Z‖ ≤ ‖Z‖ :=
    (SupportCont.opNorm_Ad_unitary (hol_unitary U hUG path) _).le
  have hGlobal := holderNorm_global_of_block U S.L (S.toDomSeq.sc y.1) S.k S.Lpos
    hβ (by positivity : 0 ≤ 2 * A) hA hPath (fun (_ : Unit) => v) hLocU (fun _ => hSup)
  change holderNorm S.L S.k U β (fun (_ : Unit) => v) ≤
    (((S.L : ℝ) ^ S.k) / aB S y) ^ β * (2 * A + 2 * A) at hGlobal
  rw [holder_global_spacing_factor] at hGlobal
  apply retainedMinimiserCutoff_mono (M := 4 * A)
  · exact ⟨hLocV.trans (by linarith), hGlobal.trans_eq (by ring)⟩
  · exact le_of_eq (by dsimp only [retainedLandauArbitraryCutoffLoss, A, k]; ring)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
/-- Transfer signed determining-cutoff estimates to an arbitrary cutoff,
in the complex local and real largest-scale Hölder norms. -/
theorem retained_landau_weighted_green_cutoff_of_determining {G : GaugeGroup N}
    {D : Set Fine} (hWide : WideDom S D) (U V : Config N (SequenceAverages.N0 S))
    (F : Module.End ℂ Forms) (X : Forms) {α ρ β₀ B : ℝ}
    (hU : LatticeKappa.IsGField G U) (hα : 0 ≤ α) (hαs : 32 * (S.L : ℝ) * α ≤ 1)
    (hReg : RegCovFieldOn S (nearD S D) U X α)
    (hMove : V = AverageHolo.moveC U (truncD S D X))
    (hRM : 8 * (S.L : ℝ)^2 ≤ RM) (hρ : 0 ≤ ρ) (hβ₀ : β₀ ≤ 1) (hB : 0 ≤ B)
    (hTrans : ∀ y : Bp S, VectorBlockTransports S V y 2)
    (hFixed : RetainedLandauDeterminingGreenCutoff V F ρ β₀ B) :
    RetainedLandauWeightedGreenCutoff U V F ρ β₀ (retainedLandauArbitraryCutoffLoss S ρ * B) := by
  intro base f M hM hf y β hβ hβmax ζ Z₀ Zβ hZ₀ hZβ hζ i κ b
  apply retainedMinimiserCutoff_mono
    (retained_landau_scalar_cutoff_of_determining hWide U V X hU hα hαs hReg hMove
      hRM hρ hβ (hβmax.trans hβ₀) (mul_nonneg hB hM) hTrans y base
      (vectorSignedDiff b (aC S) V κ (F f) i) ζ hZ₀ hZβ hζ
      (fun p => hFixed base f M hM hf p β hβ hβmax i κ b))
  exact le_of_eq (by ring)

open scoped Classical in
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2300000 in
-- Use the same cutoff transfer on both physical corrected Green inverses.
/-- Clause (iii)'s arbitrary-cutoff minimiser estimates follow from
the signed determining-cutoff estimates of the two corrected Greens. -/
theorem retained_landau_operators_cutoff_of_determining {G : GaugeGroup N} (hG : G.LieInput)
    {ΩD : Set (Tor (ellT S.L S.mT))} (U V : Config N (SequenceAverages.N0 S)) (J X : Forms)
    {α ρ θ C K : ℝ} (B : ℝ → ℝ)
    (hWide : WideDom S (S.ef ⁻¹' ΩD)) (hU : LatticeKappa.IsGField G U)
    (hα : 0 ≤ α) (hαs : 32 * (S.L : ℝ) * α ≤ 1)
    (hReg : RegCovFieldOn S (nearD S (S.ef ⁻¹' ΩD)) U X α)
    (hMove : V = AverageHolo.moveC U (truncD S (S.ef ⁻¹' ΩD) X))
    (hρ : 0 ≤ ρ) (hθ : 0 < θ) (hρt : ρ ≤ θ / 2)
    (hScale : Real.log S.L / RM ≤ ρ / 2) (hC : 0 ≤ C) (hK : 0 ≤ K)
    (hB : ∀ β₀, 0 ≤ β₀ → β₀ < 1 → 0 ≤ B β₀)
    (hRM : 18 * (S.L : ℝ) ≤ RM) (hRM' : 8 * (S.L : ℝ)^2 ≤ RM)
    (hTrans : ∀ y : Bp S, VectorBlockTransports S V y 2)
    (hSum : S.toContSeq.r1 1 (θ / 2) ≤ RM)
    (hRow : ∀ (A : Forms) (q : ℕ × Fine × Fin 4), q ∈ QB S →
      ‖Qat S V A q‖ ≤ K * (((S.L : ℝ)^q.1)^4)⁻¹ *
        ∑ b ∈ Bq S q.1 q.2.1 q.2.2, ‖A b.2 b.1‖) :
    let Fπ := dirichletGpi S hG (⟨fun _ => True, logM, V, J, 1, S.ef ⁻¹' ΩD⟩ : Data S N)
    let F₁ := dirichletG1 hG ΩD V J
    (∀ (F : Module.End ℂ Forms), F = Fπ ∨ F = F₁ →
      let T := kerLin (ι := retainedLayerBonds S ΩD) (V := lieCE hG)
        (retainedLayerGreenKernel hG V F (ΩD := ΩD))
      IsUnit T ∧
      (∀ (b p : retainedLayerBonds S ΩD) (Z : lieCE hG),
        ‖(Ring.inverse T (single p Z)).ofLp b‖ ≤ C *
          Real.exp (-θ * dB S (layerInitialCenter b.val) (layerInitialCenter p.val)) * ‖Z‖) ∧
      (∀ β₀, 0 ≤ β₀ → β₀ < 1 → RetainedLandauDeterminingGreenCutoff V F ρ β₀ (B β₀))) →
    RetainedLandauOperatorsCutoffClaims hG ΩD U V J ρ
      (fun β₀ => retainedLandauMinimiserCutoffConstant S N ρ θ C K
        (retainedLandauArbitraryCutoffLoss S ρ * B β₀)) := by
  intro Fπ F₁ hInput
  have hLoss : 0 ≤ retainedLandauArbitraryCutoffLoss S ρ := by
    unfold retainedLandauArbitraryCutoffLoss
    positivity
  apply retained_landau_operators_cutoff_of_weighted hG U V J _
    hρ hθ hρt hScale hC hK (fun β₀ hβ hβ₁ => mul_nonneg hLoss (hB β₀ hβ hβ₁))
    hRM hSum hRow
  intro F hF
  obtain ⟨hUnit, hEntry, hCut⟩ := hInput F hF
  exact ⟨hUnit, hEntry, fun β₀ hβ hβ₁ =>
    retained_landau_weighted_green_cutoff_of_determining hWide U V F X hU hα hαs hReg hMove
      hRM' hρ hβ₁.le (hB β₀ hβ hβ₁) hTrans (hCut β₀ hβ hβ₁)⟩

end

end CoreLean.WalkLocal
