module

public import CoreLean.RetainedPairOperatorsCoerciveInverse
public import CoreLean.RetainedPairOperatorsGreen
public import CoreLean.RetainedPairOperatorsMinimiser
public import CoreLean.RetainedPairOperatorsQuadratic
public import CoreLean.RetainedPairOperatorsAnalytic

@[expose] public section

/-! The four pair-operator estimates with a common choice of constants. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceIndex SequenceAverages SequenceOperators
  BlockFormDirichlet PairConcrete CompressedInverse SFBounds SmallFieldBlocks ConcretePairing
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "Torus" => Tor (ellT S.L S.mT)
local notation "RM" => ((S.R * S.L ^ S.mM : ℕ) : ℝ)
local notation "logM" => fun W : Matˣ => LogM (W : Mat)
local notation "Q[" U "]" => Qseq S (fun _ => True) logM U
local notation "Qs[" U "]" => QseqStar S (fun _ => True) logM U
local notation "Green[" hG "," ΩD "," U "]" =>
  GsD S hG (fun _ => True) logM U 1 (S.ef ⁻¹' ΩD) (aC_ne S)

/-- The coefficients chosen before the pair or its domain. -/
structure RetainedPairEstimateConstants (S : SeqDom) (N : ℕ) (δ₀ CQ θ γb Bg CK CP CT : ℝ)
    (CJ : ℝ := Bg) where
  BInv : ℝ := 4 * S.toContSeq.c1 (1 / 2) θ * ((2 / γb) * Real.sqrt N)
  CH : ℝ := 32 * (N : ℝ) * CQ * retainedAverageWeightLoss S δ₀ * BInv * Bg
  Cm : ℝ := 4 * retainedAverageWeightLoss S δ₀ * CJ * BInv
  CD : ℝ := 32 * (N : ℝ) * CQ * Cm
  C2 : ℝ := (Bg + CP * CT) * CD * retainedAverageWeightLoss S δ₀ ^ 2
  C1 : ℝ := CK + C2
  Bb : ℝ := max BInv (max CH (max (2 * Cm) (max CD (2 * C1 * Bg))))

private theorem retainedPairGreenValue (V : Cfg) (F : Module.End ℂ Forms) {r B : ℝ} (hB : 0 ≤ B)
    (h : ∀ w : Bp S → ℝ, landauWeightOfRate (r / 8) w → ∀ f : Forms,
      landauFieldNorm V w (F f) ≤ B * landauValueNorm w (-3) f) :
    RetainedAverageGreenBound S r F B := by
  refine ⟨hB, fun w hw f M _ hf i x => ?_⟩
  have hM := landauValueNorm_le w (-3) f hf
  exact (landauValue_sample_le w (-1) (F f) i x).trans
    ((le_max_left _ _).trans ((h w hw f).trans (mul_le_mul_of_nonneg_left hM hB)))

omit [NeZero N] in
private theorem retainedPairBlockInverse_mono (hG : G.LieInput) {ΩD : Set Torus} {V : Cfg}
    {F : Module.End ℂ Forms} {θ B B' : ℝ} (hB : B ≤ B')
    (h : RetainedPairBlockInverse hG ΩD V F θ B) : RetainedPairBlockInverse hG ΩD V F θ B' := by
  refine ⟨h.unit, ?_, ?_⟩
  · intro c p Z hZ
    have hc := c.val.ac_pos
    have hp := p.val.ac_pos
    exact (h.entry c p Z hZ).trans (by gcongr)
  · intro w r hr hrθ hw ν M hM hν c
    exact (h.weighted w r hr hrθ hw ν M hM hν c).trans (mul_le_mul_of_nonneg_right hB hM)

omit [NeZero N] in
private theorem retainedPairValue_nonneg (w : Bp S → ℝ) (hw : ∀ p, 0 ≤ w p)
    (σ : ℝ) (A : Forms) : 0 ≤ landauValueNorm w σ A := by
  apply Real.sSup_nonneg
  rintro y ⟨i, x, rfl⟩
  exact mul_nonneg
    (mul_nonneg (hw _) (Real.rpow_nonneg (vectorBlockSpacing_pos S x).le _)) (norm_nonneg _)

/-- The two second-order contractions from the common weighted
quadratic bound and the projection estimates. -/
private theorem retained_pair_second_contractions (hG : G.LieInput) (ΩD : Set Torus)
    (V : Cfg) (J : Forms) {δ₀ CQ θ γb Bg CK CP CT CJ γ : ℝ}
    (hBg : 0 ≤ Bg) (hCP : 0 ≤ CP) (hCT : 0 ≤ CT) (hγ : 0 ≤ γ) :
    let D := S.ef ⁻¹' ΩD
    let d : Data S N := ⟨fun _ => True, logM, V, J, 1, D⟩
    let F := Green[hG,ΩD,V]
    let P := piF1 hG D
    let Δπ := dirichletDeltaPi S hG d
    let Δ₂ := dirichletDelta2 hG ΩD V J
    let Δ₂π := dirichletDelta2pi hG ΩD V J
    let sc : RetainedPairEstimateConstants S N δ₀ CQ θ γb Bg CK CP CT CJ := {}
    0 ≤ sc.CD → RetainedPairQuadraticBounds ΩD Δ₂ δ₀ sc.CD γ →
    (∀ w : Bp S → ℝ, landauWeightOfRate (δ₀ / 8) w → ∀ A : Forms, P A = A →
      landauFieldNorm V w (F (Δπ A)) ≤ CK * γ * landauFieldNorm V w A) →
    (∀ w : Bp S → ℝ, landauWeightOfRate (δ₀ / 8) w → ∀ f : Forms,
      landauFieldNorm V w (F f) ≤ Bg * landauValueNorm w (-3) f) →
    (∀ w : Bp S → ℝ, landauWeightOfRate (δ₀ / 8) w → ∀ A : Forms, P A = A →
      landauValueNorm w (-1) (dirichletPcal hG d A) ≤ CP * landauFieldNorm V w A) →
    (∀ w : Bp S → ℝ, landauWeightOfRate (δ₀ / 8) w → ∀ f : Forms,
      landauFieldNorm V w (F (dirichletPcalT hG d f)) ≤ CT * landauValueNorm w (-3) f) →
    (∀ w : Bp S → ℝ, landauWeightOfRate (δ₀ / 8) w → ∀ A : Forms, P A = A →
      landauFieldNorm V w (F (Δ₂ A)) ≤ sc.C2 * γ * landauFieldNorm V w A) ∧
    (∀ w : Bp S → ℝ, landauWeightOfRate (δ₀ / 8) w → ∀ A : Forms, P A = A →
      landauFieldNorm V w (F ((Δπ + Δ₂π) A)) ≤ sc.C1 * γ * landauFieldNorm V w A) := by
  intro D d F P Δπ Δ₂ Δ₂π sc hCD hΔ₂ hπ hGreen hPre hPost
  let E := retainedAverageWeightLoss S δ₀
  have hE : 0 ≤ E := by dsimp only [E, retainedAverageWeightLoss]; positivity
  have hGcC (w : Bp S → ℝ) (hw : landauWeightOfRate (δ₀ / 8) w) (A : Forms) (_ : P A = A) :
      landauFieldNorm V w (F (Δ₂ A)) ≤ sc.C2 * γ * landauFieldNorm V w A := by
    have hn := landauFieldNorm_nonneg V w (fun p => (hw.1 p).le) A
    calc
      _ ≤ Bg * (sc.CD * E ^ 2 * γ * landauValueNorm w (-1) A) :=
        (hGreen w hw _).trans (mul_le_mul_of_nonneg_left (hΔ₂.2 w hw A) hBg)
      _ ≤ Bg * sc.CD * E ^ 2 * γ * landauFieldNorm V w A := by
        have h := mul_le_mul_of_nonneg_left (le_max_left _ _ : landauValueNorm w (-1) A ≤ landauFieldNorm V w A)
          (show 0 ≤ Bg * sc.CD * E^2 * γ by positivity)
        exact (le_of_eq (by ring)).trans h
      _ ≤ _ := by
        change _ ≤ (Bg + CP * CT) * sc.CD * E^2 * γ * landauFieldNorm V w A
        gcongr
        exact le_add_of_nonneg_right (mul_nonneg hCP hCT)
  have hG₁C (w : Bp S → ℝ) (hw : landauWeightOfRate (δ₀ / 8) w) (A : Forms) (hPA : P A = A) :
      landauFieldNorm V w (F ((Δπ + Δ₂π) A)) ≤ sc.C1 * γ * landauFieldNorm V w A := by
    let n := landauFieldNorm V w A
    have hn : 0 ≤ n := landauFieldNorm_nonneg V w (fun p => (hw.1 p).le) A
    have hp := hPre w hw A hPA
    have hpost := hPost w hw (Δ₂ (dirichletPcal hG d A))
    have hquad := hΔ₂.2 w hw (dirichletPcal hG d A)
    have h₂ : landauFieldNorm V w (F (Δ₂π A)) ≤ sc.C2 * γ * n := by
      change landauFieldNorm V w (F (dirichletPcalT hG d (Δ₂ (dirichletPcal hG d A)))) ≤ _
      calc
        _ ≤ CT * (sc.CD * E^2 * γ) * (CP * n) :=
          hpost.trans ((mul_le_mul_of_nonneg_left (hquad.trans
            (mul_le_mul_of_nonneg_left hp (by positivity))) hCT).trans_eq (by ring))
        _ = (CP * CT) * sc.CD * E^2 * γ * n := by ring
        _ ≤ _ := by
          change _ ≤ (Bg + CP * CT) * sc.CD * E^2 * γ * n
          gcongr
          exact le_add_of_nonneg_left hBg
    change landauFieldNorm V w (F (Δπ A + Δ₂π A)) ≤ _
    rw [map_add]
    exact (landauFieldNorm_add_le V w (fun p => (hw.1 p).le) _ _).trans
      ((add_le_add (hπ w hw A hPA) h₂).trans_eq (by change _ = (CK + sc.C2) * γ * n; ring))
  exact ⟨hGcC, hG₁C⟩

private theorem retained_pair_current_from_response (hG : G.LieInput) {ΩD : Set Torus}
    (V : Cfg) (F H : Module.End ℂ Forms) (J : Forms) (μ : LBond S → Mat)
    {δ θ CQ CJ BInv γ : ℝ}
    (hδ : 0 ≤ δ) (hθ : 0 ≤ θ) (hInv : 0 ≤ BInv) (hCJ : 0 ≤ CJ) (hγ : 0 ≤ γ)
    (hAvg : RetainedAverageWeighted S hG V δ CQ)
    (hY : RetainedPairBlockInverse hG ΩD V H θ BInv)
    (hId : μ = retainedLayerInverseL hG ΩD V H (Q[V] (H J)))
    (hResp : landauFieldNorm V (fun _ => 1) (H J) ≤ 2 * landauFieldNorm V (fun _ => 1) (F J))
    (hGreen : landauFieldNorm V (fun _ => 1) (F J) ≤ CJ * γ) :
    (∀ c : LBond S, c ∉ retainedLayerBonds S ΩD → μ c = 0) ∧
    retainedPairLayerCurrentNorm ΩD μ ≤ 4 * retainedAverageWeightLoss S δ * CJ * BInv * γ := by
  have hBound : landauFieldNorm V (fun _ => 1) (H J) ≤ (2 * CJ) * γ :=
    hResp.trans ((mul_le_mul_of_nonneg_left hGreen (by norm_num)).trans_eq (by ring))
  obtain ⟨_, hOff, hSize⟩ := retained_pair_transpose_current_bound hG V H J hδ hθ hInv
    (mul_nonneg (by norm_num) hCJ) hγ hAvg hY hBound
  rw [hId]
  exact ⟨hOff, hSize.trans_eq (by ring)⟩

/-- Assemble the inverse, analytic, and weighted conclusions at the
same physical pair once their estimates have been proved. -/
private theorem retained_pair_finish (hG : G.LieInput) (ΩD : Set Torus) (U : Cfg) (X J : Forms)
    {δ₀ Bg θ κ γb CT₀ α₁ γ CQ CK CP CT CJ : ℝ}
    (hδ₀ : 0 < δ₀) (hBg : 0 ≤ Bg) (hCQ : 0 ≤ CQ) (hγ : 0 ≤ γ)
    (hθrate : θ ≤ δ₀ / 16) :
    let D := S.ef ⁻¹' ΩD
    let V := AverageHolo.moveC U (truncD S D X)
    let d : Data S N := ⟨fun _ => True, logM, V, J, 1, D⟩
    let F := Green[hG,ΩD,V]
    let F₀ := Green[hG,ΩD,U]
    let P := piF1 hG D
    let T := DeltaAD S hG (fun _ => True) logM V 1 D (aC_ne S)
    let sc : RetainedPairEstimateConstants S N δ₀ CQ θ γb Bg CK CP CT CJ := {}
    let Δπ := dirichletDeltaPi S hG d
    let Δ₂ := dirichletDelta2 hG ΩD V J
    let Δ₂π := dirichletDelta2pi hG ΩD V J
    let Fπ := dirichletGpi S hG d
    let F₁ := dirichletG1 hG ΩD V J
    let Fc := dirichletGc hG ΩD V J
    0 ≤ sc.BInv → CK ≤ sc.C1 → sc.C2 ≤ sc.C1 →
    RetainedPropagatorInvertible hG ΩD V →
    RetainedPropagatorAnalyticity hG ΩD U X →
    RetainedPairAverageAnalytic ΩD U X →
    RetainedAverageWeighted S hG V δ₀ CQ →
    RetainedPairReferenceBlock hG ΩD U V F₀ F δ₀ κ γb CT₀ α₁ →
    RetainedPairBlockInverse hG ΩD V F θ sc.BInv →
    RetainedPairBlockInverse hG ΩD V Fπ θ sc.BInv →
    RetainedPairBlockInverse hG ΩD V F₁ θ sc.BInv →
    RetainedPairBlockInverse hG ΩD V Fc θ sc.BInv →
    IsUnit (ckern P (T - Δπ)) → IsUnit (ckern P (T - (Δπ + Δ₂π))) → IsUnit (ckern P (T - Δ₂)) →
    (∀ f : Forms, HasSum (fun n : ℕ => (F * (Δπ * F)^n) f) (Fπ f)) →
    (∀ f : Forms, HasSum (fun n : ℕ => (F * ((Δπ + Δ₂π) * F)^n) f) (F₁ f)) →
    (∀ f : Forms, HasSum (fun n : ℕ => ((F * Δ₂)^n) (F f)) (Fc f)) →
    RetainedPairGreenBound V F Fπ δ₀ Bg (2 * CK * Bg) γ →
    RetainedPairGreenBound V F F₁ δ₀ Bg (2 * sc.C1 * Bg) γ →
    RetainedPairGreenBound V F Fc δ₀ Bg (2 * sc.C2 * Bg) γ →
    (∀ w : Bp S → ℝ, landauWeightOfRate (δ₀ / 8) w → ∀ f : Forms,
      landauFieldNorm V w (F f) ≤ Bg * landauValueNorm w (-3) f) →
    retainedPairLayerCurrentNorm ΩD (dirichletHpiTransposeCurrent hG ΩD V J) ≤ sc.Cm * γ →
    retainedPairLayerCurrentNorm ΩD (dirichletH1TransposeCurrent hG ΩD V J) ≤ sc.Cm * γ →
    RetainedPairQuadraticBounds ΩD Δ₂ δ₀ sc.CD γ →
    RetainedPairOperatorsAt hG ΩD U X J δ₀ Bg θ sc.Bb κ γb CT₀ α₁ γ := by
  intro D V d F F₀ P T sc Δπ Δ₂ Δ₂π Fπ F₁ Fc hInv hCKle hC2le hU hPropAnalytic
    hAvgAnalytic hAvg hRef hY hYπ hY₁ hYc hπUnit h₁Unit hcUnit hπSeries h₁Series hcSeries
    hπGreen h₁Green hcGreen hGreen hCurrentπ' hCurrent₁' hΔ₂
  let E := retainedAverageWeightLoss S δ₀
  have hH (F' : Module.End ℂ Forms) (hB : RetainedPairBlockInverse hG ΩD V F' θ sc.BInv)
      (hF : ∀ w : Bp S → ℝ, landauWeightOfRate (δ₀ / 8) w → ∀ f : Forms,
        landauFieldNorm V w (F' f) ≤ 2 * Bg * landauValueNorm w (-3) f) :
      RetainedPairMinimiserBound ΩD V (F' ∘ₗ Qs[V] ∘ₗ retainedLayerInverseL hG ΩD V F') θ sc.Bb := by
    have hCHle : sc.CH ≤ sc.Bb := (le_max_left _ _).trans (le_max_right _ _)
    have hRate : θ / 2 ≤ δ₀ / 8 := by linarith only [hθrate, hδ₀]
    have h := retained_pair_minimiser_of_inverse hG V F' hRate hInv hCQ
      (show 0 ≤ 2 * Bg by positivity) hAvg hB hF
    intro w r hr hrθ hw ν M hM hν
    refine (h w r hr hrθ hw ν M hM hν).trans ((le_of_eq ?_).trans (mul_le_mul_of_nonneg_right hCHle hM))
    change _ = (32 * (N : ℝ) * CQ * E * sc.BInv * Bg) * M
    ring
  have hAnalytics := retained_pair_operators_analytic hG ΩD U X J hPropAnalytic hAvgAnalytic
    hπUnit h₁Unit hcUnit hY.unit hYπ.unit hY₁.unit
  have hBB : sc.BInv ≤ sc.Bb := le_max_left _ _
  have hBbG : 2 * sc.C1 * Bg ≤ sc.Bb :=
    (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have enlargeGreen (F' : Module.End ℂ Forms) (K : ℝ) (hKC : K ≤ sc.C1)
      (hF : RetainedPairGreenBound V F F' δ₀ Bg (2 * K * Bg) γ) :
      RetainedPairGreenBound V F F' δ₀ Bg sc.Bb γ := by
    intro w hw f
    have hn := retainedPairValue_nonneg w (fun p => (hw.1 p).le) (-3) f
    have hK' : 2 * K * Bg ≤ sc.Bb := (show 2 * K * Bg ≤ 2 * sc.C1 * Bg by gcongr).trans hBbG
    exact ⟨(hF w hw f).1, (hF w hw f).2.trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hK' hγ) hn)⟩
  have hBbM : 2 * sc.Cm ≤ sc.Bb := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hBbΔ : sc.CD ≤ sc.Bb :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  refine ⟨⟨hU, hπUnit, h₁Unit, hcUnit, hAnalytics.1, hAnalytics.2,
      fun f => ⟨hπSeries f, h₁Series f, hcSeries f⟩,
      enlargeGreen Fπ CK hCKle hπGreen, enlargeGreen F₁ sc.C1 le_rfl h₁Green,
      enlargeGreen Fc sc.C2 hC2le hcGreen⟩,
    ⟨retainedPairBlockInverse_mono hG hBB hY, retainedPairBlockInverse_mono hG hBB hYπ,
      retainedPairBlockInverse_mono hG hBB hY₁, retainedPairBlockInverse_mono hG hBB hYc, hRef⟩,
    ⟨hH Fπ hYπ (fun w hw f => (hπGreen w hw f).1), hH F₁ hY₁ (fun w hw f => (h₁Green w hw f).1),
      hH F hY (fun w hw f => ?_), ?_⟩, ?_⟩
  · have hn := retainedPairValue_nonneg w (fun p => (hw.1 p).le) (-3) f
    exact (hGreen w hw f).trans (mul_le_mul_of_nonneg_right (by linarith only [hBg]) hn)
  · exact (add_le_add hCurrentπ' hCurrent₁').trans
      ((le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_right hBbM hγ))
  · refine ⟨fun A i x M hM hLocal => (hΔ₂.1 A i x M hM hLocal).trans ?_, fun w hw A => (hΔ₂.2 w hw A).trans ?_⟩
    · have ha := vectorBlockSpacing_pos S x
      gcongr
    · have hn := retainedPairValue_nonneg w (fun p => (hw.1 p).le) (-1) A
      gcongr

/-- The four conclusions at one pair, using the reference block and the
two weighted projection estimates at the same physical propagator. -/
theorem retained_pair_operators_of_current_response (hG : G.LieInput) (ΩD : Set Torus) (U : Cfg) (X J : Forms)
    {δ₀ Bg θ κ γb CT₀ α₁ γ CQ CK CP CT CJ : ℝ}
    (hδ₀ : 0 < δ₀) (hBg : 0 ≤ Bg) (hθ : 0 < θ) (hκ : 1 ≤ κ)
    (hγb : 0 < γb) (hγb₁ : γb ≤ 1) (hCQ : 0 ≤ CQ) (hCK : 0 ≤ CK) (hCP : 0 ≤ CP) (hCT : 0 ≤ CT)
    (hγ : 0 ≤ γ) (hRM : 4 * S.L ≤ S.R * S.L ^ S.mM)
    (hSep : S.toContSeq.r1 (1 / 2) (θ / 2) ≤ RM)
    (hCJ : 0 ≤ CJ) :
    let D := S.ef ⁻¹' ΩD
    let V := AverageHolo.moveC U (truncD S D X)
    let d : Data S N := ⟨fun _ => True, logM, V, J, 1, D⟩
    let F := Green[hG,ΩD,V]
    let F₀ := Green[hG,ΩD,U]
    let P := piF1 hG D
    let sc : RetainedPairEstimateConstants S N δ₀ CQ θ γb Bg CK CP CT CJ := {}
    let δ := min (δ₀ / 8) 1
    θ ≤ min (δ₀ / 16) (min (δ / 2) (γb * δ / (24 * κ * S.toContSeq.c1 (1 / 2) (δ / 2)))) →
    sc.C1 * γ ≤ 1 / 2 →
    CT₀ * α₁ + retainedPairSchurConstant S N δ₀ CQ * (2 * sc.C1 * Bg * γ) ≤ γb / 4 →
    RetainedPropagatorInvertible hG ΩD V →
    RetainedPropagatorAnalyticity hG ΩD U X →
    RetainedPairAverageAnalytic ΩD U X →
    RetainedAverageWeighted S hG V δ₀ CQ →
    RetainedPairQuadraticProbe V CQ →
    RetainedPairReferenceBlock hG ΩD U V F₀ F δ₀ κ γb CT₀ α₁ →
    (∀ w : Bp S → ℝ, landauWeightOfRate (δ₀ / 8) w → ∀ A : Forms, P A = A →
      landauFieldNorm V w (F (dirichletDeltaPi S hG d A)) ≤ CK * γ * landauFieldNorm V w A) →
    (∀ w : Bp S → ℝ, landauWeightOfRate (δ₀ / 8) w → ∀ f : Forms,
      landauFieldNorm V w (F f) ≤ Bg * landauValueNorm w (-3) f) →
    landauFieldNorm V (fun _ => 1) (F J) ≤ CJ * γ →
    (∀ w : Bp S → ℝ, landauWeightOfRate (δ₀ / 8) w → ∀ A : Forms, P A = A →
      landauValueNorm w (-1) (dirichletPcal hG d A) ≤ CP * landauFieldNorm V w A) →
    (∀ w : Bp S → ℝ, landauWeightOfRate (δ₀ / 8) w → ∀ f : Forms,
      landauFieldNorm V w (F (dirichletPcalT hG d f)) ≤ CT * landauValueNorm w (-3) f) →
    RetainedPairOperatorsAt hG ΩD U X J δ₀ Bg θ sc.Bb κ γb CT₀ α₁ γ := by
  intro D V d F F₀ P sc δ hθk hSmall hSmallBlock hU hPropAnalytic hAvgAnalytic hAvg hProbe hRef
    hπ hGreen hCurrent hPre hPost
  let T := DeltaAD S hG (fun _ => True) logM V 1 D (aC_ne S)
  let Δπ := dirichletDeltaPi S hG d
  let Fπ := dirichletGpi S hG d
  let Δ₂ := dirichletDelta2 hG ΩD V J
  let Δ₂π := dirichletDelta2pi hG ΩD V J
  let F₁ := dirichletG1 hG ΩD V J
  let Fc := dirichletGc hG ΩD V J
  let CS := retainedPairSchurConstant S N δ₀ CQ
  let E := retainedAverageWeightLoss S δ₀
  have hE : 0 ≤ E := by dsimp only [E, retainedAverageWeightLoss]; positivity
  have hCS : 0 ≤ CS := by
    dsimp only [CS, retainedPairSchurConstant, retainedAverageEntryConstant, Summation.ContSeq.c1]
    positivity
  have hInv : 0 ≤ sc.BInv := by dsimp only [sc, RetainedPairEstimateConstants.BInv, Summation.ContSeq.c1]; positivity
  have hCm : 0 ≤ sc.Cm := by
    change 0 ≤ 4 * E * CJ * sc.BInv
    positivity
  have hCD : 0 ≤ sc.CD := by
    change 0 ≤ 32 * (N : ℝ) * CQ * sc.Cm
    positivity
  have hC2 : 0 ≤ sc.C2 := by
    change 0 ≤ (Bg + CP * CT) * sc.CD * E ^ 2
    positivity
  have hC1 : 0 ≤ sc.C1 := add_nonneg hCK hC2
  have hCKle : CK ≤ sc.C1 := le_add_of_nonneg_right hC2
  have hC2le : sc.C2 ≤ sc.C1 := le_add_of_nonneg_left hCK
  have hθrate := hθk.trans (min_le_left _ _)
  have hOne : landauWeightOfRate (S := S) (δ₀ / 8) (fun _ => 1) := by
    refine ⟨fun _ => zero_lt_one, fun y z => ?_⟩
    rw [mul_one]
    exact Real.one_le_exp (mul_nonneg (by positivity) (dB_nonneg S y z))
  have hPacketπ : IsUnit (ckern P (T - Δπ)) ∧
      (∀ f : Forms, HasSum (fun n : ℕ => ((F * Δπ)^n) (F f)) (Fπ f)) ∧
      (∀ f : Forms, HasSum (fun n : ℕ => (F * (Δπ * F)^n) f) (Fπ f)) ∧
      RetainedPairGreenBound V F Fπ δ₀ Bg (2 * CK * Bg) γ :=
    retained_pair_green_of_contraction hG V hU Δπ hδ₀.le hCK hγ
      ((mul_le_mul_of_nonneg_right hCKle hγ).trans hSmall) hπ hGreen
  obtain ⟨hπUnit, _, hπSeries, hπGreen⟩ := hPacketπ
  have hBlock (H : Module.End ℂ Forms) (K : ℝ) (hK : 0 ≤ K) (hKC : K ≤ sc.C1)
      (hDiff : ∀ w : Bp S → ℝ, landauWeightOfRate (δ₀ / 8) w → ∀ f : Forms,
        landauFieldNorm V w ((H - F) f) ≤ 2 * K * Bg * γ * landauValueNorm w (-3) f) :
      RetainedPairBlockInverse hG ΩD V H θ sc.BInv := by
    have hGamma : 0 ≤ 2 * K * Bg * γ := by positivity
    have hSmall' : CT₀ * α₁ + CS * (2 * K * Bg * γ) ≤ γb / 4 := by
      have hk : 2 * K * Bg * γ ≤ 2 * sc.C1 * Bg * γ := by gcongr
      exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left hk hCS)).trans hSmallBlock
    exact retained_pair_block_inverse_of_perturbation hG U V F₀ F H hδ₀ hκ hγb hγb₁ hθ hRM hSep
      hAvg hRef (retainedPairGreenValue V (H - F) hGamma hDiff) hSmall' le_rfl hθk
  have hYπ := hBlock Fπ CK hCK hCKle (fun w hw f => (hπGreen w hw f).2)
  have hY := hBlock F 0 le_rfl hC1 (by
    intro w _ f
    have h0 : (F - F) f = (0 : ℂ) • f := by rw [sub_self, LinearMap.zero_apply, zero_smul]
    rw [h0]
    refine (landauFieldNorm_smul_le V w 0 f).trans_eq ?_
    simp only [norm_zero, zero_mul, mul_zero])
  have hTransposeπ : dirichletHpiTransposeCurrent hG ΩD V J =
      retainedLayerInverseL hG ΩD V Fπ (Q[V] (Fπ J)) := by
    have h := dirichletHpi_transpose_current hG ΩD V J hU.1 hU.2.1 hπUnit hYπ.unit
    unfold dirichletHpiTransposeCurrent
    dsimp only [Fπ, d, D]
    exact h
  have hRespπ : landauFieldNorm V (fun _ => 1) (Fπ J) ≤ 2 * landauFieldNorm V (fun _ => 1) (F J) :=
    ((retained_pair_green_response_of_contraction hG V hU Δπ hCK hγ
      ((mul_le_mul_of_nonneg_right hCKle hγ).trans hSmall) _ hOne.1 (hπ _ hOne)).2 J).1
  obtain ⟨hOff, hCurrentπ'⟩ := retained_pair_current_from_response hG V F Fπ J
    (dirichletHpiTransposeCurrent hG ΩD V J) hδ₀.le hθ.le hInv hCJ hγ hAvg hYπ
    hTransposeπ hRespπ hCurrent
  have hΔ₂ : RetainedPairQuadraticBounds ΩD Δ₂ δ₀ sc.CD γ :=
    retained_pair_quadratic_of_current_norm hG ΩD V J hδ₀.le hCQ hCm hγ (by exact_mod_cast hRM)
      hProbe hOff hCurrentπ'
  obtain ⟨hGcC, hG₁C⟩ := retained_pair_second_contractions hG ΩD V J
    (δ₀ := δ₀) (CQ := CQ) (θ := θ) (γb := γb) (CJ := CJ)
    hBg hCP hCT hγ hCD hΔ₂ hπ hGreen hPre hPost
  have hPacketc : IsUnit (ckern P (T - Δ₂)) ∧
      (∀ f : Forms, HasSum (fun n : ℕ => ((F * Δ₂)^n) (F f)) (Fc f)) ∧
      (∀ f : Forms, HasSum (fun n : ℕ => (F * (Δ₂ * F)^n) f) (Fc f)) ∧
      RetainedPairGreenBound V F Fc δ₀ Bg (2 * sc.C2 * Bg) γ :=
    retained_pair_green_of_contraction hG V hU Δ₂ hδ₀.le hC2 hγ
      ((mul_le_mul_of_nonneg_right hC2le hγ).trans hSmall) hGcC hGreen
  obtain ⟨hcUnit, hcSeries, _, hcGreen⟩ := hPacketc
  have hPacket₁ : IsUnit (ckern P (T - (Δπ + Δ₂π))) ∧
      (∀ f : Forms, HasSum (fun n : ℕ => ((F * (Δπ + Δ₂π))^n) (F f)) (F₁ f)) ∧
      (∀ f : Forms, HasSum (fun n : ℕ => (F * ((Δπ + Δ₂π) * F)^n) f) (F₁ f)) ∧
      RetainedPairGreenBound V F F₁ δ₀ Bg (2 * sc.C1 * Bg) γ :=
    retained_pair_green_of_contraction hG V hU (Δπ + Δ₂π) hδ₀.le hC1 hγ hSmall hG₁C hGreen
  obtain ⟨h₁Unit, _, h₁Series, h₁Green⟩ := hPacket₁
  have hYc := hBlock Fc sc.C2 hC2 hC2le (fun w hw f => (hcGreen w hw f).2)
  have hY₁ := hBlock F₁ sc.C1 hC1 le_rfl (fun w hw f => (h₁Green w hw f).2)
  have hTranspose₁ : dirichletH1TransposeCurrent hG ΩD V J =
      retainedLayerInverseL hG ΩD V F₁ (Q[V] (F₁ J)) :=
    retained_layer_response_transpose hG ΩD V F₁ hY₁.unit
      (fun A B => dirichletG1_symm hG hU J A B h₁Unit) J
  have hResp₁ : landauFieldNorm V (fun _ => 1) (F₁ J) ≤ 2 * landauFieldNorm V (fun _ => 1) (F J) :=
    ((retained_pair_green_response_of_contraction hG V hU (Δπ + Δ₂π) hC1 hγ
      hSmall _ hOne.1 (hG₁C _ hOne)).2 J).1
  have hCurrent₁' := (retained_pair_current_from_response hG V F F₁ J
    (dirichletH1TransposeCurrent hG ΩD V J) hδ₀.le hθ.le hInv hCJ hγ hAvg hY₁
    hTranspose₁ hResp₁ hCurrent).2
  exact retained_pair_finish hG ΩD U X J (CJ := CJ) hδ₀ hBg hCQ hγ hθrate hInv hCKle hC2le
    hU hPropAnalytic hAvgAnalytic hAvg hRef hY hYπ hY₁ hYc hπUnit h₁Unit hcUnit hπSeries h₁Series
    hcSeries hπGreen h₁Green hcGreen hGreen hCurrentπ' hCurrent₁' hΔ₂

/-- The four conclusions at one pair, using the reference block and the
two weighted projection estimates at the same physical propagator. -/
theorem retained_pair_operators_of_bounds (hG : G.LieInput) (ΩD : Set Torus) (U : Cfg) (X J : Forms)
    {δ₀ Bg θ κ γb CT₀ α₁ γ CQ CK CP CT : ℝ}
    (hδ₀ : 0 < δ₀) (hBg : 0 ≤ Bg) (hθ : 0 < θ) (hκ : 1 ≤ κ)
    (hγb : 0 < γb) (hγb₁ : γb ≤ 1) (hCQ : 0 ≤ CQ) (hCK : 0 ≤ CK) (hCP : 0 ≤ CP) (hCT : 0 ≤ CT)
    (hγ : 0 ≤ γ) (hRM : 4 * S.L ≤ S.R * S.L ^ S.mM)
    (hSep : S.toContSeq.r1 (1 / 2) (θ / 2) ≤ RM)
    (hJ : landauValueNorm (fun _ => 1) (-3) J ≤ γ) :
    let D := S.ef ⁻¹' ΩD
    let V := AverageHolo.moveC U (truncD S D X)
    let d : Data S N := ⟨fun _ => True, logM, V, J, 1, D⟩
    let F := Green[hG,ΩD,V]
    let F₀ := Green[hG,ΩD,U]
    let P := piF1 hG D
    let sc : RetainedPairEstimateConstants S N δ₀ CQ θ γb Bg CK CP CT := {}
    let δ := min (δ₀ / 8) 1
    θ ≤ min (δ₀ / 16) (min (δ / 2) (γb * δ / (24 * κ * S.toContSeq.c1 (1 / 2) (δ / 2)))) →
    sc.C1 * γ ≤ 1 / 2 →
    CT₀ * α₁ + retainedPairSchurConstant S N δ₀ CQ * (2 * sc.C1 * Bg * γ) ≤ γb / 4 →
    RetainedPropagatorInvertible hG ΩD V →
    RetainedPropagatorAnalyticity hG ΩD U X →
    RetainedPairAverageAnalytic ΩD U X →
    RetainedAverageWeighted S hG V δ₀ CQ →
    RetainedPairQuadraticProbe V CQ →
    RetainedPairReferenceBlock hG ΩD U V F₀ F δ₀ κ γb CT₀ α₁ →
    (∀ w : Bp S → ℝ, landauWeightOfRate (δ₀ / 8) w → ∀ A : Forms, P A = A →
      landauFieldNorm V w (F (dirichletDeltaPi S hG d A)) ≤ CK * γ * landauFieldNorm V w A) →
    (∀ w : Bp S → ℝ, landauWeightOfRate (δ₀ / 8) w → ∀ f : Forms,
      landauFieldNorm V w (F f) ≤ Bg * landauValueNorm w (-3) f) →
    (∀ w : Bp S → ℝ, landauWeightOfRate (δ₀ / 8) w → ∀ A : Forms, P A = A →
      landauValueNorm w (-1) (dirichletPcal hG d A) ≤ CP * landauFieldNorm V w A) →
    (∀ w : Bp S → ℝ, landauWeightOfRate (δ₀ / 8) w → ∀ f : Forms,
      landauFieldNorm V w (F (dirichletPcalT hG d f)) ≤ CT * landauValueNorm w (-3) f) →
    RetainedPairOperatorsAt hG ΩD U X J δ₀ Bg θ sc.Bb κ γb CT₀ α₁ γ := by
  intro D V d F F₀ P sc δ hθk hSmall hSmallBlock hU hPropAnalytic hAvgAnalytic hAvg hProbe hRef
    hπ hGreen hPre hPost
  have hOne : landauWeightOfRate (S := S) (δ₀ / 8) (fun _ => 1) := by
    refine ⟨fun _ => zero_lt_one, fun y z => ?_⟩
    rw [mul_one]
    exact Real.one_le_exp (mul_nonneg (by positivity) (dB_nonneg S y z))
  have hCurrent : landauFieldNorm V (fun _ => 1) (F J) ≤ Bg * γ :=
    (hGreen _ hOne J).trans (mul_le_mul_of_nonneg_left hJ hBg)
  exact retained_pair_operators_of_current_response hG ΩD U X J hδ₀ hBg hθ hκ hγb hγb₁
    hCQ hCK hCP hCT hγ hRM hSep hBg hθk hSmall hSmallBlock hU hPropAnalytic hAvgAnalytic
    hAvg hProbe hRef hπ hGreen hCurrent hPre hPost

end

end CoreLean.WalkLocal
