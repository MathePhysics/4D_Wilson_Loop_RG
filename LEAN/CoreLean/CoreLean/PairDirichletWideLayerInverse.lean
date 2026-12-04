import CoreLean.PairDirichletReferenceLayer
import CoreLean.PairDirichletBackgroundDisc

/-! The layer inverse with the real reference and background disc supplied by wide-field regularity. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SmallFieldBlocks SFBounds WalkBridge MultiscaleAverages
  SequenceAverages SequenceIndex SequenceOperators ConcretePairing PairConcrete
  BlockFormDirichlet BlockHolonomies
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "logM" => fun W : Matˣ => LogM (W : Mat)

open scoped Classical in
set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
-- Choose the disc and real block parameters before the sequence and the perturbation.
/-- On a wide background disc, a sufficiently small weighted Green
difference gives the decaying inverse of the retained layer block.
The real reference coercivity and the disc bounds follow from the
wide-field hypotheses. -/
theorem retainedLayerGreenInverse_of_wide_disc (S₀ : SeqDom) (G : GaugeGroup N)
    (hGc : IsClosed G.mats) (hG : G.LieInput) (hconn : IsConnected (G.carrier : Set Matˣ))
    {Cn a_sf δ_base B_base c_f : ℝ}
    (hCn : 1 ≤ Cn) (ha_sf : 0 < a_sf) (hδ_base : 0 < δ_base) (hc_f : 0 < c_f) :
    ∃ mW : ℕ, ∃ a c_b γ r B₀ : ℝ,
      0 < a ∧ a ≤ a_sf ∧ 0 < c_b ∧ c_b ≤ c_f ∧ 0 < γ ∧ γ ≤ 1 ∧
      0 < r ∧ r ≤ δ_base ∧ 0 ≤ B₀ ∧ B_base ≤ B₀ ∧
      ∀ β₀ : ℝ, 0 ≤ β₀ → β₀ < 1 → ∃ Bβ : ℝ, 0 ≤ Bβ ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∃ B'₀ B'β : ℝ, 0 ≤ B'₀ ∧ 0 ≤ B'β ∧
      ∀ S : SeqDom, S.L = S₀.L → mW ≤ S.mM → 21 * S.L ≤ S.R →
        10 * S.L ^ S.mM < S.L ^ S.mT →
        (∀ l, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l) →
      ∀ ΩD : Set (Tor (ellT S.L S.mT)),
        (∀ (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R), GridDirichlet S hM hR ΩD) →
        WideDom S (S.ef ⁻¹' ΩD) →
        (∀ z ∈ S.Ω 1, ∀ x, dist x z ≤ 2 * sp S.L S.k 1 → x ∈ ΩD) →
      ∀ (U : Config N (SequenceAverages.N0 S)) (α₀ : ℝ), 0 ≤ α₀ →
        LatticeKappa.IsGField G U →
        S.toDomSeq.RegWide G S.mM U α₀ Set.univ →
      ∀ εp : ℝ, 0 ≤ εp → εp ≤ c_b →
        (∀ j ≤ S.k, PlaqBoundHS U ((S.toDomSeq).Ω j)
          (εp * (a0 S / sp S.L S.k j)^2)) →
      ∀ (X : Form1 N (SequenceAverages.N0 S)),
        (∀ i x, x ∈ nearD S (S.ef ⁻¹' ΩD) → X i x ∈ G.lieC) →
      ∀ α : ℝ, 0 ≤ α → RegCovFieldOn S (nearD S (S.ef ⁻¹' ΩD)) U X α →
      ∀ R : ℝ, 1 < R → (S.L : ℝ)^S.mM * α₀ + R * α ≤ a →
      let RM := ((S.R * S.L^S.mM : ℕ) : ℝ)
      let V (z : ℂ) := AverageHolo.moveC U (truncD S (S.ef ⁻¹' ΩD) (z • X))
      let Green (z : ℂ) := GsD S hG (fun _ => True) logM (V z) 1 (S.ef ⁻¹' ΩD) (aC_ne S)
      ∀ (F : Module.End ℂ (Form1 N (SequenceAverages.N0 S))) {ρ δ BΔ : ℝ},
        0 < δ → δ ≤ r / 8 → δ ≤ ρ → 0 ≤ BΔ →
        3 * (Real.log S.L / RM) ≤ r / 2 →
        S.toContSeq.r1 1 (r / 4) ≤ RM →
        S.toContSeq.r1 1 (δ / 4) ≤ RM →
        (∀ (base : Bp S) (A : Form1 N (SequenceAverages.N0 S)) (M : ℝ), 0 ≤ M →
          (∀ i x, fineAveragingWeight S ρ 3 base x * ‖A i x‖ ≤ M) →
          dirichletWeightedFieldNorm (V 1) ρ base (F A - Green 1 A) ≤ BΔ * M) →
        let B := B₀ * (S.L : ℝ)^3 * S.toContSeq.c1 1 (r / 4)
        let E := 192 * (N : ℝ) * 2^2 * averagingWeightLoss S (r / 8)^2 * B
        let CΔ := 192 * (N : ℝ) * 2^2 * averagingWeightLoss S ρ ^ 2 * BΔ
        Real.sqrt N * (CΔ + 2 * E / R) * layerKernelSummationConstant S δ ≤ γ / 4 →
        let H := retainedLayerGreenKernel hG (V 1) F (ΩD := ΩD)
        IsUnit (kerLin H) ∧
        ∀ (b p : retainedLayerBonds S ΩD) (Z : lieCE hG),
          ‖(Ring.inverse (kerLin H) (single p Z)).ofLp b‖ ≤
            2 / γ * Real.exp (-(min (δ / 2)
              (γ * δ / (6 * (Real.sqrt N * (E + 1)) * layerKernelSummationConstant S δ))) *
              dB S (layerInitialCenter b.val) (layerInitialCenter p.val)) * ‖Z‖ := by
  obtain ⟨mD, aD, r, B₀, haD, haDsf, hr, hrδ, hB₀, hBbase, hDisc⟩ :=
    retained_background_disc_claims S₀ G hGc hG hconn (B_base := B_base) hCn ha_sf hδ_base
  obtain ⟨mR, mSf, aR, c_b, γ, haR, hc_b, hc_bf, hγ, hγ₁, hReference⟩ :=
    retained_layer_reference_of_gauge G hGc hG hconn S₀.L S₀.three_le_L c_f hc_f
  let a := min aD aR
  refine ⟨max mD mR, a, c_b, γ, r, B₀, lt_min haD haR, (min_le_left _ _).trans haDsf,
    hc_b, hc_bf, hγ, hγ₁, hr, hrδ, hB₀, hBbase, ?_⟩
  intro β₀ hβ₀ hβ₁
  obtain ⟨Bβ, hBβ, hDisc⟩ := hDisc β₀ hβ₀ hβ₁
  refine ⟨Bβ, hBβ, ?_⟩
  intro ε hε₀ hε₁
  obtain ⟨B'₀, B'β, hB'₀, hB'β, hDisc⟩ := hDisc ε hε₀ hε₁
  refine ⟨B'₀, B'β, hB'₀, hB'β, ?_⟩
  intro S hSL hm hR hTor hn ΩD hGrid hWide hMargin U α₀ hα₀ hU hReg εp hεp hεpc hPlaq
    X hX α hα hRegX R hR₁ hSmall RM V Green F ρ δ BΔ hδ hδr hδρ hΔ
    hSpacing hSum hSumδ hDiff B E CΔ hSmallInv H
  have hRegD : S.toDomSeq.RegWide G S.mM U α₀ (dirichletRegularSites S ΩD) :=
    fun j hj c s hCube _ => hReg j hj c s hCube (fun _ _ => Set.mem_univ _)
  have hWideDisc := hDisc S hSL ((le_max_left _ _).trans hm) hR hTor hn ΩD hGrid hWide
    U α₀ hα₀ hU hRegD X hX α hα hRegX R (hSmall.trans (min_le_left _ _))
  have hZero : V 0 = U := by
    have ht : truncD S (S.ef ⁻¹' ΩD) (0 : Form1 N (SequenceAverages.N0 S)) = 0 := by
      funext i x
      simp [truncD]
    simp only [V, zero_smul, ht, RelativeAverage.moveC_zero]
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) R := Metric.mem_ball_self (by linarith)
  have h1 : (1 : ℂ) ∈ Metric.ball (0 : ℂ) R := by
    rwa [Metric.mem_ball, dist_zero_right, norm_one]
  have hRM₄ : 4 * S.L ≤ S.R * S.L^S.mM :=
    (show 4 * S.L ≤ S.R by omega).trans (Nat.le_mul_of_pos_right _ (pow_pos S.Lpos _))
  have hRM₁₈ : 18 * (S.L : ℝ) ≤ RM := by
    change 18 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ)
    exact_mod_cast (show 18 * S.L ≤ S.R by omega).trans
      (Nat.le_mul_of_pos_right _ (pow_pos S.Lpos S.mM))
  have hSmallRef : (S.L : ℝ)^S.mM * α₀ ≤ aR :=
    (le_add_of_nonneg_right (mul_nonneg (by linarith) hα)).trans
      (hSmall.trans (min_le_right _ _))
  have hReference' := hReference S hSL hR hRM₄ hn U hU α₀ hα₀ hReg hSmallRef
    (Or.inl ⟨(le_max_right _ _).trans hm, hTor⟩) εp hεp hεpc hPlaq ΩD hMargin
    (hZero ▸ (hWideDisc 0 h0).1)
  have hCΔ : 0 ≤ CΔ := by dsimp only [CΔ]; positivity
  refine retainedLayerGreenInverse_of_disc hG V F hR₁ hr hδ hδr hγ hB₀ (by norm_num)
    hCΔ hRM₁₈ hSpacing hSum hSumδ (fun z hz => (hWideDisc z hz).2.1.vector)
    (fun z hz => (hWideDisc z hz).2.2.2.2)
    (fun z hz => (hWideDisc z hz).2.2.1)
    (fun z hz => (hWideDisc z hz).2.2.2.1) ?_ ?_ ?_ hSmallInv
  · rw [hZero]
    exact fun ν hν => (hReference' ν hν).1
  · rw [hZero]
    exact fun ν hν => (hReference' ν hν).2
  · intro b p Z
    have h := retained_scaled_layer_entry_sub_le_of_weighted_diff (V 1) F (Green 1)
      (hδ.le.trans hδρ) (by norm_num) hΔ hRM₁₈ (hWideDisc 1 h1).2.2.2.2 hDiff
      b.val p.val Z
    refine h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr ?_) hCΔ) (norm_nonneg Z))
    rw [neg_mul]
    exact neg_le_neg (mul_le_mul_of_nonneg_right hδρ (dB_nonneg S _ _))

open scoped Classical in
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4500000 in
-- Fix the radius and both kernel rates before the sequence and the Green perturbation.
/-- Common wide-field parameters for the retained layer inverses.
The uncorrected Green and all corrected Green operators satisfying the
same weighted difference threshold can use these parameters. -/
theorem retainedLayerGreenInverse_of_small_wide_pair (S₀ : SeqDom) (G : GaugeGroup N)
    (hGc : IsClosed G.mats) (hG : G.LieInput) (hconn : IsConnected (G.carrier : Set Matˣ))
    {Cn a_sf δ_base B_base c_f : ℝ}
    (hCn : 1 ≤ Cn) (ha_sf : 0 < a_sf) (hδ_base : 0 < δ_base) (hc_f : 0 < c_f) :
    ∃ mW : ℕ, ∃ a a_rel c_b ρ θ ϱ C η : ℝ,
      0 < a ∧ a ≤ a_sf ∧ 0 < a_rel ∧ 0 < c_b ∧ c_b ≤ c_f ∧ 0 < ρ ∧ ρ ≤ δ_base / 16 ∧
      0 < θ ∧ θ ≤ ρ / 2 ∧ 0 < C ∧ 0 < η ∧
      max (4 * (S₀.L : ℝ)^2) (12 * θ⁻¹ * Real.log S₀.L) ≤ ϱ ∧
      ∀ S : SeqDom, S.L = S₀.L → mW ≤ S.mM → 21 * S.L ≤ S.R →
        10 * S.L ^ S.mM < S.L ^ S.mT →
        ϱ ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) →
        (∀ l, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l) →
      ∀ ΩD : Set (Tor (ellT S.L S.mT)),
        (∀ (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R), GridDirichlet S hM hR ΩD) →
        WideDom S (S.ef ⁻¹' ΩD) →
        (∀ z ∈ S.Ω 1, ∀ x, dist x z ≤ 2 * sp S.L S.k 1 → x ∈ ΩD) →
      ∀ (U : Config N (SequenceAverages.N0 S)) (α₀ : ℝ), 0 ≤ α₀ →
        (S.L : ℝ)^S.mM * α₀ ≤ a / 2 →
        LatticeKappa.IsGField G U →
        S.toDomSeq.RegWide G S.mM U α₀ Set.univ →
      ∀ εp : ℝ, 0 ≤ εp → εp ≤ c_b →
        (∀ j ≤ S.k, PlaqBoundHS U ((S.toDomSeq).Ω j)
          (εp * (a0 S / sp S.L S.k j)^2)) →
      ∀ (X : Form1 N (SequenceAverages.N0 S)),
        (∀ i x, x ∈ nearD S (S.ef ⁻¹' ΩD) → X i x ∈ G.lieC) →
      ∀ α : ℝ, 0 ≤ α → RegCovFieldOn S (nearD S (S.ef ⁻¹' ΩD)) U X α →
      α ≤ a_rel →
      let V := AverageHolo.moveC U (truncD S (S.ef ⁻¹' ΩD) X)
      let Green := GsD S hG (fun _ => True) logM V 1 (S.ef ⁻¹' ΩD) (aC_ne S)
      S.toContSeq.r1 1 (θ / 2) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) ∧
      ∀ (F : Module.End ℂ (Form1 N (SequenceAverages.N0 S))),
        (∀ (base : Bp S) (A : Form1 N (SequenceAverages.N0 S)) (M : ℝ), 0 ≤ M →
          (∀ i x, fineAveragingWeight S ρ 3 base x * ‖A i x‖ ≤ M) →
          dirichletWeightedFieldNorm V ρ base (F A - Green A) ≤ η * M) →
        let Y := retainedLayerGreenKernel hG V F (ΩD := ΩD)
        IsUnit (kerLin Y) ∧ ∀ (b p : retainedLayerBonds S ΩD) (Z : lieCE hG),
          ‖(Ring.inverse (kerLin Y) (single p Z)).ofLp b‖ ≤
            C * Real.exp (-θ * dB S (layerInitialCenter b.val) (layerInitialCenter p.val)) * ‖Z‖ := by
  obtain ⟨mW, a, c_b, γ, r, B₀, ha, ha_sf', hcb, hcbf, hγ, _, hr, hr_base, hB₀, _, hInverse⟩ :=
    retainedLayerGreenInverse_of_wide_disc S₀ G hGc hG hconn
      (B_base := B_base) hCn ha_sf hδ_base hc_f
  obtain ⟨Bβ, _, hInverse⟩ := hInverse (1 / 2) (by norm_num) (by norm_num)
  obtain ⟨B'₀, B'β, _, _, hInverse⟩ := hInverse (1 / 4) (by norm_num) (by norm_num)
  let ρ := r / 16
  let B := B₀ * (S₀.L : ℝ)^3 * S₀.toContSeq.c1 1 (r / 4)
  let E := 192 * (N : ℝ) * 2^2 * averagingWeightLoss S₀ (r / 8)^2 * B
  let W := Real.sqrt N * layerKernelSummationConstant S₀ ρ
  let K := 192 * (N : ℝ) * 2^2 * averagingWeightLoss S₀ ρ ^ 2
  let R := 2 + 16 * (W + 1) * (E + 1) / γ
  let η := γ / (8 * ((W + 1) * (K + 1)))
  let θ := min (ρ / 2)
    (γ * ρ / (6 * (Real.sqrt N * (E + 1) * layerKernelSummationConstant S₀ ρ)))
  let ϱ' := max (64 * Real.log S₀.L / r)
    (max (S₀.toContSeq.r1 1 (r / 4)) (max (S₀.toContSeq.r1 1 (ρ / 4)) (S₀.toContSeq.r1 1 (θ / 2))))
  let ϱ := max (max (4 * (S₀.L : ℝ)^2) (12 * θ⁻¹ * Real.log S₀.L)) ϱ'
  have hρ : 0 < ρ := by dsimp only [ρ]; positivity
  have hN : 0 < (N : ℝ) := by exact_mod_cast NeZero.pos N
  have hRowPos : 0 < layerKernelSummationConstant S₀ ρ := by
    dsimp only [layerKernelSummationConstant, Summation.ContSeq.c1]
    have hL : 0 < (S₀.toContSeq.L : ℝ) := by exact_mod_cast S₀.toContSeq.L_pos
    positivity
  have hW : 0 < W := mul_pos (Real.sqrt_pos.2 hN) hRowPos
  have hE : 0 ≤ E := by dsimp only [E, B, averagingWeightLoss, Summation.ContSeq.c1]; positivity
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  have hR : 1 < R := by
    dsimp only [R]
    have hAdd : 0 ≤ 16 * (W + 1) * (E + 1) / γ := by positivity
    linarith
  have hRpos : 0 < R := zero_lt_one.trans hR
  have hη : 0 < η := by dsimp only [η]; positivity
  have hθ : 0 < θ := lt_min (by positivity) (by positivity)
  have hPerturb : W * (K * η + 2 * E / R) ≤ γ / 4 := by
    have hA : W * (K * η) ≤ γ / 8 := by
      calc
        _ ≤ ((W + 1) * (K + 1)) * η := by
          rw [← mul_assoc]
          gcongr <;> linarith
        _ = _ := by dsimp only [η]; field_simp
    have hB : W * (2 * E / R) ≤ γ / 8 := by
      rw [← mul_div_assoc]
      apply (div_le_iff₀ hRpos).2
      have hWE : W * E ≤ (W + 1) * (E + 1) :=
        mul_le_mul (by linarith) (by linarith) hE (by positivity)
      calc
        W * (2 * E) = 2 * (W * E) := by ring
        _ ≤ 2 * ((W + 1) * (E + 1)) := by gcongr
        _ = γ / 8 * (16 * (W + 1) * (E + 1) / γ) := by field_simp [hγ.ne'] <;> ring
        _ ≤ γ / 8 * R := mul_le_mul_of_nonneg_left
          (le_add_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 2)) (by positivity)
    rw [mul_add]
    linarith
  refine ⟨mW, a, a / (2 * R), c_b, ρ, θ, ϱ, 2 / γ, η, ha, ha_sf', by positivity, hcb, hcbf, hρ,
    div_le_div_of_nonneg_right hr_base (by norm_num), hθ, min_le_left _ _, by positivity, hη,
    le_max_left _ _, ?_⟩
  intro S hSL hm hSR hTor hLarge hn ΩD hGrid hWide hMargin U α₀ hα₀ hSmallRef hU hReg
    εp hεp hεpb hPlaq X hX α hα hRegX hSmall V Green
  have hLarge' : ϱ' ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) := (le_max_right _ _).trans hLarge
  have hRM : 0 < ((S.R * S.L ^ S.mM : ℕ) : ℝ) := S.RMS_pos
  have hc1 (t : ℝ) : S.toContSeq.c1 1 t = S₀.toContSeq.c1 1 t := by
    simp only [Summation.ContSeq.c1, SeqDom.toContSeq, hSL]
  have hr1 (t : ℝ) : S.toContSeq.r1 1 t = S₀.toContSeq.r1 1 t := by
    simp only [Summation.ContSeq.r1, SeqDom.toContSeq, hSL]
  have hSum : S.toContSeq.r1 1 (r / 4) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by
    rw [hr1]
    exact ((le_max_left _ _).trans (le_max_right _ _)).trans hLarge'
  have hSumρ : S.toContSeq.r1 1 (ρ / 4) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by
    rw [hr1]
    exact (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hLarge'
  have hSumθ : S.toContSeq.r1 1 (θ / 2) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by
    rw [hr1]
    exact (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hLarge'
  have hLog : 0 ≤ Real.log S.L := Real.log_nonneg (by exact_mod_cast S.Lpos)
  have hScale : 64 * Real.log S.L ≤ r * ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by
    rw [mul_comm r]
    apply (div_le_iff₀ hr).1
    rw [show 64 * Real.log S.L / r = 64 * Real.log S₀.L / r by rw [hSL]]
    exact (le_max_left _ _).trans hLarge'
  have hSpacing : 3 * (Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ)) ≤ r / 2 := by
    rw [← mul_div_assoc]
    apply (div_le_iff₀ hRM).2
    nlinarith only [hScale, hLog]
  have hSmallDisc : (S.L : ℝ)^S.mM * α₀ + R * α ≤ a := by
    have hScaled : R * α ≤ a / 2 :=
      (mul_le_mul_of_nonneg_left hSmall hRpos.le).trans_eq (by field_simp [hRpos.ne'])
    linarith only [hSmallRef, hScaled]
  refine ⟨hSumθ, fun F hDiff => ?_⟩
  have hDiff' (base : Bp S) (A : Form1 N (SequenceAverages.N0 S)) (M : ℝ) (hM : 0 ≤ M)
      (hA : ∀ i x, fineAveragingWeight S ρ 3 base x * ‖A i x‖ ≤ M) :
      dirichletWeightedFieldNorm (AverageHolo.moveC U (truncD S (S.ef ⁻¹' ΩD) ((1 : ℂ) • X)))
        ρ base (F A - GsD S hG (fun _ => True) logM
          (AverageHolo.moveC U (truncD S (S.ef ⁻¹' ΩD) ((1 : ℂ) • X))) 1 (S.ef ⁻¹' ΩD) (aC_ne S) A) ≤
        η * M := by
    simpa only [one_smul, V, Green] using hDiff base A M hM hA
  have hLoss (t : ℝ) : averagingWeightLoss S t = averagingWeightLoss S₀ t := by
    simp only [averagingWeightLoss, hSL]
  have hSumConst : layerKernelSummationConstant S ρ = layerKernelSummationConstant S₀ ρ := by
    simp only [layerKernelSummationConstant, hc1, hSL]
  have hReady := hInverse S hSL hm hSR hTor hn ΩD hGrid hWide hMargin U α₀ hα₀ hU hReg
    εp hεp hεpb hPlaq X hX α hα hRegX R hR hSmallDisc F
    (ρ := ρ) (δ := ρ) (BΔ := η) hρ (by dsimp only [ρ]; linarith) le_rfl hη.le
    hSpacing hSum hSumρ hDiff'
  simp only [hc1, hSumConst, hLoss, hSL, one_smul] at hReady
  have h := hReady (by simpa only [W, K, E, B, mul_right_comm (Real.sqrt N)] using hPerturb)
  refine ⟨h.1, fun b p Z => ?_⟩
  simpa only [θ, E, B, V, mul_assoc] using h.2 b p Z

end

end CoreLean.WalkLocal
