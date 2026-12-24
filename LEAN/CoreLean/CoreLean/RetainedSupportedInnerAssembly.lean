module

public import CoreLean.RetainedSupportedInnerResponse
public import CoreLean.RetainedSupportedInnerCurrent

@[expose] public section

/-! The complex part of the background theorem on the actual inner support. -/

namespace CoreLean.RetainedVariational

open Lattices SeqDom SequenceIndex SequenceAverages SequenceOperators
  BlockFormDirichlet PairConcrete RetainedGauge WalkLocal BlockHolonomies
  SFBounds Filter Topology
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "Torus" => Tor (ellT S.L S.mT)
local notation "Rows" => (LBond S → Mat)
local notation "Dir[" ΩD "]" => (retainedLayerBonds S ΩD → Mat)
local notation "Lie[" hG "]" => lieForms (n := SequenceAverages.N0 S) hG

/-- Real phase and physical criticality at the supported Dirichlet
reconstruction, on the principal real-data ball. -/
def RetainedSupportedInnerRealPhase (hG : G.LieInput) (ΩD : Set Torus)
    (U : Cfg) (V₀ : LBond S → Matˣ) (D : Forms → Dir[ΩD]) (F₀ : Lie[hG] → Forms) (r : ℝ) : Prop :=
  let φ := retainedSupportedComparisonSolution hG ΩD U V₀ D F₀
  ∀ B : Rows, ‖B‖ < r → (∀ c, B c ∈ G.lie) →
    piF1 hG (S.ef ⁻¹' ΩD) (φ B) = φ B ∧ InLandauGauge S hG ΩD U (φ B) ∧
    (∀ i x, φ B i x ∈ G.lie) ∧ CriticalField S hG (AverageHolo.moveC U (aC S•φ B))

private theorem inner_data_radius {r₀ r₁ Ccf η H P R ρ : ℝ}
    (hr₀ : 0 < r₀) (hr₁ : 0 < r₁) (hη : 0 < η) (hρ : 0 < ρ) (hR : 0 < R) :
    ∃ s, 0 < s ∧ s ≤ min r₀ r₁ ∧ Ccf*s ≤ η ∧ H*(P*s) ≤ ρ ∧ P*s < R := by
  have h₁ : ∀ᶠ t in 𝓝 (0 : ℝ), t < min r₀ r₁ :=
    continuousAt_id.eventually_lt continuousAt_const (lt_min hr₀ hr₁)
  have h₂ : ∀ᶠ t in 𝓝 (0 : ℝ), Ccf*t < η :=
    (continuous_const.mul continuous_id).continuousAt.eventually_lt continuousAt_const
      (by change Ccf*0 < η; simpa only [mul_zero] using hη)
  have h₃ : ∀ᶠ t in 𝓝 (0 : ℝ), H*(P*t) < ρ :=
    (continuous_const.mul (continuous_const.mul continuous_id)).continuousAt.eventually_lt continuousAt_const
      (by change H*(P*0) < ρ; simpa only [mul_zero] using hρ)
  have h₄ : ∀ᶠ t in 𝓝 (0 : ℝ), P*t < R :=
    (continuous_const.mul continuous_id).continuousAt.eventually_lt continuousAt_const
      (by change P*0 < R; simpa only [mul_zero] using hR)
  have h : {t : ℝ | t < min r₀ r₁ ∧ Ccf*t < η ∧ H*(P*t) < ρ ∧ P*t < R} ∈ 𝓝 (0 : ℝ) :=
    h₁.and (h₂.and (h₃.and h₄))
  obtain ⟨ε,hε,hBall⟩ := Metric.mem_nhds_iff.1 h
  have he : ε/2 ∈ Metric.ball (0 : ℝ) ε := by
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos (half_pos hε)]
    exact half_lt_self hε
  have hs := hBall he
  exact ⟨ε/2,half_pos hε,hs.1.le,hs.2.1.le,hs.2.2.1.le,hs.2.2.2⟩

private theorem supported_inner_current_identity_of_real (hG : G.LieInput) (hGc : IsClosed G.mats)
    (ΩD : Set Torus) (U : Cfg) (V₀ : LBond S → Matˣ)
    (D : Forms → Dir[ΩD]) (F₀ : Lie[hG] → Forms)
    {r R : ℝ} (hr : 0 < r) (Jhat : lieCForms S hG → Forms) :
    let φ := retainedSupportedComparisonSolution hG ΩD U V₀ D F₀
    (∀ B : Rows, ‖B‖ < r → (∀ c, B c ∈ G.lieC) → AnalyticAt ℂ φ B ∧
      piF1 hG (S.ef ⁻¹' ΩD) (φ B) = φ B ∧ landauFieldNorm U (fun _ => 1) (φ B) ≤ R) →
    RetainedSupportedInnerRealPhase hG ΩD U V₀ D F₀ r →
    (∀ A : lieCForms S hG, landauFieldNorm U (fun _ => 1) A.val ≤ R → AnalyticAt ℂ Jhat A) →
    (∀ A : lieCForms S hG, landauFieldNorm U (fun _ => 1) A.val ≤ R → (∀ i x, A.val i x ∈ G.lie) →
      let V := AverageHolo.moveC U (aC S•A.val)
      CriticalField S hG V → Jhat A = piF1 hG (S.ef ⁻¹' ΩD) (current (aC S) hG V)) →
    ∀ B : Rows, ‖B‖ < r → (∀ c, B c ∈ G.lieC) →
      Jhat (retainedBackgroundLieCompress hG (φ B)) =
        piF1 hG (S.ef ⁻¹' ΩD) (current (aC S) hG (AverageHolo.moveC U (aC S•φ B))) := by
  intro φ hΦ hReal hAn hJ
  let C := retainedBackgroundLieCompress (S := S) hG
  have hEq (B : Rows) (hP : piF1 hG (S.ef ⁻¹' ΩD) (φ B) = φ B) : (C (φ B)).val = φ B := by
    apply retainedBackgroundLieCompress_eq
    rw [← hP]
    exact QLieC.piF1_mem hG _ _
  refine retained_supported_inner_current_identity hG hGc ΩD U V₀ D F₀ Jhat hr ?_ hAn ?_
  · intro B hB hL
    obtain ⟨hAnB,hP,hSmall⟩ := hΦ B hB hL
    exact ⟨hAnB,by rw [hEq B hP]; exact hSmall⟩
  · intro B hB hL
    obtain ⟨hP,_,hRe,hCrit⟩ := hReal B hB hL
    have hE := hEq B hP
    have hSmall := (hΦ B hB (fun c => G.lie_subset_lieC (hL c))).2.2
    have he := hJ (C (φ B)) (by rw [hE]; exact hSmall) (by rw [hE]; exact hRe)
    rw [hE] at he
    exact he hCrit

/-- Point 26 and the local current chart give a common radius and
coefficients before the physical inner domain is selected. -/
theorem retained_supported_inner_background_uniform (hG : G.LieInput)
    (hGc : IsClosed G.mats) (hconn : IsConnected (G.carrier : Set Matˣ)) (L : ℕ) (hL : 3 ≤ L) :
    ∃ a : ℝ, 0 < a ∧
    ∀ {α aG BG β B B' θ₀ θ γmax c₄ κ κ' c₄' κ₁ κ₁' a₄ a₅ C₇ r₀ r₁ Ccf : ℝ},
    0 ≤ α → α ≤ a → 0 < aG → 0 ≤ B → B ≤ B' → 0 < θ →
    0 < a₄ → 0 < a₅ → 0 ≤ C₇ → 0 < r₀ → 0 < r₁ → 0 ≤ Ccf →
    0 < retainedLinearisingRadius L c₄ κ κ' B →
    0 < retainedLinearisingRadius L c₄' κ₁ κ₁' B' →
    ∃ r δ B₆ B₆' : ℝ, 0 < r ∧ 0 < δ ∧ δ ≤ aG/8 ∧ 0 ≤ B₆ ∧ 0 ≤ B₆' ∧
    ∀ (S : SeqDom), S.L = L →
    ∀ (ΩD : Set (Tor (ellT S.L S.mT))) (W : Set (Site (SequenceAverages.N0 S)))
      (U : Config N (SequenceAverages.N0 S)) (V₀ : LBond S → Matˣ),
    ∀ (D : Form1 N (SequenceAverages.N0 S) → retainedLayerBonds S ΩD → Mat)
      (F₀ : lieForms (n := SequenceAverages.N0 S) hG → Form1 N (SequenceAverages.N0 S)),
    S.IsWide ΩD → LatticeKappa.IsGField G U → CriticalCurrentSupport S W U →
    retainedLayerBonds S ΩD ⊆ retainedLayerBonds S (S.ef '' W) →
    (∀ x : Site (SequenceAverages.N0 S), S.ef x ∈ ΩD → x ∈ W ∧
      ∀ i : Fin 4, x+unit _ i ∈ W ∧ x-unit _ i ∈ W) →
    (∀ x : Site (SequenceAverages.N0 S), S.ef x ∈ ΩD → ∀ z, Blocks.d1 x z ≤ 2 → z ∈ W) →
    27*(S.L : ℝ) ≤ ((S.R*S.L^S.mM : ℕ) : ℝ) → 8*(S.L : ℝ)^2 ≤ ((S.R*S.L^S.mM : ℕ) : ℝ) →
    ∀ {γ : ℝ}, 0 ≤ γ → γ ≤ γmax →
    (∀ j ≤ S.k, PlaqBoundHS U (W ∩ S.toDomSeq.Ω j) (α*(a0 S/sp S.L S.k j)^2)) →
    RetainedGlobalGreenClaims hG ΩD U aG BG →
    RetainedBackgroundConstraintAt V₀ r₀ Ccf →
    (∀ B : LBond S → Mat, ‖B‖ < r₀ → (∀ c, B c ∈ G.lie) → ∀ c, retainedBackgroundConstraint V₀ B c ∈ G.lie) →
    RetainedSupportedBackgroundFixedChart hG ΩD U B θ₀ c₄ κ κ' a₄ D F₀ →
    RetainedTripleSetOperatorBounds hG ΩD U
      (retainedSupportedTripleOperators hG ΩD U (current (aC S) hG U)) β B' θ →
    RetainedSupportedTripleAt hG ΩD U β B' θ γ c₄' κ₁ κ₁' a₅ C₇ →
    (let J := current (aC S) hG U; retainedSecondProjectedGreen hG ΩD U J J = 0) →
    RetainedSupportedInnerRealPhase hG ΩD U V₀ D F₀ r₁ →
    RetainedSupportedInnerBackgroundAt hG ΩD U V₀ D F₀ r δ β B₆ B₆' := by
  obtain ⟨R,θJ,C,hrJ,hθJ,hC,hCurr⟩ := retained_supported_background_current_chart hG hGc L hL
  let ρ := 1/(96*Real.sqrt N)
  have hsN : 0 < Real.sqrt N := Real.sqrt_pos.2 (by exact_mod_cast NeZero.pos N)
  have hρ : 0 < ρ := div_pos zero_lt_one (mul_pos (by norm_num) hsN)
  have hρs : 2*ρ ≤ 1/(48*Real.sqrt N) := by dsimp [ρ]; field_simp [hsN.ne'] <;> norm_num
  let αmax := min R (1/(48*Real.sqrt N))
  refine ⟨αmax,lt_min hrJ (by positivity),?_⟩
  intro α aG BG β B B' θ₀ θ γmax c₄ κ κ' c₄' κ₁ κ₁' a₄ a₅ C₇ r₀ r₁ Ccf
  intro hα hαmax haG hB hBB' hθ ha₄ ha₅ hC₇ hr₀ hr₁ hCcf hLin hLin'
  let δ := min (θ/2) (min θJ (aG/8))
  have hδ : 0 < δ := lt_min (half_pos hθ) (lt_min hθJ (div_pos haG (by norm_num)))
  have hδG : δ ≤ aG/8 := (min_le_right _ _).trans (min_le_right _ _)
  have hδJ : δ ≤ θJ := (min_le_right _ _).trans (min_le_left _ _)
  let P := C₇*Ccf
  let Q := C₇*(2*Ccf*Real.exp (δ*(24*(L : ℝ)+2)))
  have hP₀ : 0 ≤ P := mul_nonneg hC₇ hCcf
  have hQ₀ : 0 ≤ Q := mul_nonneg hC₇ (mul_nonneg (mul_nonneg (by norm_num) hCcf) (Real.exp_pos _).le)
  obtain ⟨η,hη,hBudget₀,hBudget₁,hBudget₂⟩ := retained_supported_triple_common_row_radius
    (B := B') (γ := γmax) (C := C₇) ha₄ ha₅ hLin hLin'
  obtain ⟨s,hs,hsR,hsη,hsρ,hsJ⟩ := inner_data_radius (Ccf := Ccf) (H := (L : ℝ)^2) (P := P) hr₀ hr₁ hη hρ hrJ
  have hs₀ := hsR.trans (min_le_left _ _)
  have hs₁ := hsR.trans (min_le_right _ _)
  let r := s/2
  have hr : 0 < r := half_pos hs
  have hrs : r ≤ s := half_le_self hs.le
  let BC := retainedSupportedInnerResponseConstants N L δ α ρ BG C P Q
  have hBC : 0 ≤ BC.1 ∧ 0 ≤ BC.2 :=
    retainedSupportedInnerResponseConstants_nonneg N L δ α ρ BG C P hQ₀
  refine ⟨r/2,δ,BC.1,BC.2,half_pos hr,hδ,hδG,hBC.1,hBC.2,?_⟩
  intro S hSL ΩD W U V₀ D F₀ hΩ hU hW hRows hStep hStencil hRM hRM₂ γ hγ hγmax
    hP hGreen hChart hData d hOps hTriple hJ hReal
  have hRM₄ : 4*S.L ≤ S.R*S.L^S.mM := by
    exact_mod_cast (show 4*(S.L : ℝ) ≤ ((S.R*S.L^S.mM : ℕ) : ℝ) from
      (mul_le_mul_of_nonneg_right (by norm_num : (4 : ℝ) ≤ 27) (Nat.cast_nonneg _)).trans hRM)
  have hRMₛ : 2*S.L ≤ S.R*S.L^S.mM := (Nat.mul_le_mul_right S.L (by decide : 2 ≤ 4)).trans hRM₄
  have hCoeff : C₇*(γ*(B'*η)+(B'*η)^2) ≤ C₇*(γmax*(B'*η)+(B'*η)^2) :=
    mul_le_mul_of_nonneg_left
      (add_le_add (mul_le_mul_of_nonneg_right hγmax (mul_nonneg (hB.trans hBB') hη.le)) le_rfl) hC₇
  have hBudget₂' : C₇*(γ*(B'*η)+(B'*η)^2)+B'*η <
      min (retainedLinearisingRadius S.L c₄ κ κ' B) (retainedLinearisingRadius S.L c₄' κ₁ κ₁' B') := by
    rw [hSL]
    exact (add_le_add hCoeff le_rfl).trans_lt hBudget₂
  have hCs : RetainedBackgroundConstraintAt V₀ s Ccf :=
    ⟨hChart.1,fun E hE => hChart.2.1 E (hE.trans hs₀),hChart.2.2⟩
  have hDataC := retained_background_constraint_lieC hG hGc V₀ hs hCs
    (fun E hE => hData E (hE.trans_le hs₀))
  obtain ⟨hφ₀,hAn,hFirst⟩ := retained_supported_inner_principal_response hG ΩD hΩ hRMₛ U V₀ D F₀
    hB hBB' hθ.le hγ ha₅ hC₇ hη.le hs hCcf hδ.le (min_le_left _ _) hRM hCs hDataC
    d hOps hTriple hJ hsη hBudget₀ (hCoeff.trans hBudget₁) hBudget₂'
  have hRe : RetainedSupportedInnerRealPhase hG ΩD U V₀ D F₀ r :=
    fun E hE => hReal E (hE.trans_le (hrs.trans hs₁))
  let φ := retainedSupportedComparisonSolution hG ΩD U V₀ D F₀
  have hPhase := retained_supported_inner_phase_of_real hG hGc ΩD U V₀ D F₀ hr
    (fun E hE => hAn E (hE.trans_le hrs)) (fun E hE hL => ⟨(hRe E hE hL).1,(hRe E hE hL).2.1⟩)
  have hNR (E : LBond S → Mat) (hE : ‖E‖ < r) (hL : ∀ c, E c ∈ G.lieC) :
      landauFieldNorm U (fun _ => 1) (φ E) ≤ R :=
    ((retainedTripleResponseNorm_field_le U _ (fun _ => zero_lt_one) β (φ E)).trans
      (hFirst E hE.le hL).1).trans
      ((mul_le_mul_of_nonneg_left (hE.le.trans hrs) hP₀).trans hsJ.le)
  obtain ⟨hAJ,hRJ,hLip⟩ := hCurr S hSL hRM₄ ΩD W U hΩ hU hW hRows hStep hα
    (hαmax.trans (min_le_left _ _)) hP
  let Jhat (A : lieCForms S hG) := piF1 hG (S.ef ⁻¹' ΩD)
    (retainedComplexCurrent S hG U (retainedComplexTestInverse S U A.val) A.val)
  have hEq := supported_inner_current_identity_of_real hG hGc ΩD U V₀ D F₀ hr Jhat
    (fun E hE hL => ⟨(hPhase E hE hL).1,(hPhase E hE hL).2.1,hNR E hE hL⟩) hRe hAJ hRJ
  have hSmall : (S.L : ℝ)^2*(P*r) ≤ ρ := by
    rw [hSL]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hrs hP₀) (sq_nonneg (L : ℝ))).trans hsρ
  have hSmallJ := (mul_le_mul_of_nonneg_left hrs hP₀).trans_lt hsJ
  have hDone := (retained_supported_inner_background_with_response_constants hG hGc hconn ΩD hΩ
    U hU V₀ D F₀ W hStencil hr hδ.le hα hρ hC hP₀ hQ₀ hδG
    (hαmax.trans (min_le_right _ _)) hρs hRM₂ hP hGreen hφ₀ hPhase
    (fun E hE hL => by simpa only [hSL,Q] using hFirst E (hE.trans (half_le_self hr.le)) hL)
    hSmall hSmallJ Jhat hAJ hEq (fun w hw => hLip w ⟨hw.1,fun y z => (hw.2 y z).trans
      (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hδJ (dB_nonneg S y z))) (hw.1 z).le)⟩)).2.2
  simpa only [hSL,BC] using hDone

/-- The pointwise entry of the complex supported inner theorem. -/
theorem retained_supported_inner_background_of_fixed_charts (hG : G.LieInput)
    (hGc : IsClosed G.mats) (hconn : IsConnected (G.carrier : Set Matˣ)) (L : ℕ) (hL : 3 ≤ L) :
    ∃ a : ℝ, 0 < a ∧ ∀ (S : SeqDom), S.L = L →
    ∀ (ΩD : Set (Tor (ellT S.L S.mT))) (W : Set (Site (SequenceAverages.N0 S)))
      (U : Config N (SequenceAverages.N0 S)) (V₀ : LBond S → Matˣ),
    ∀ (D : Form1 N (SequenceAverages.N0 S) → retainedLayerBonds S ΩD → Mat)
      (F₀ : lieForms (n := SequenceAverages.N0 S) hG → Form1 N (SequenceAverages.N0 S)),
    S.IsWide ΩD → LatticeKappa.IsGField G U → CriticalCurrentSupport S W U →
    retainedLayerBonds S ΩD ⊆ retainedLayerBonds S (S.ef '' W) →
    (∀ x : Site (SequenceAverages.N0 S), S.ef x ∈ ΩD → x ∈ W ∧
      ∀ i : Fin 4, x+unit _ i ∈ W ∧ x-unit _ i ∈ W) →
    (∀ x : Site (SequenceAverages.N0 S), S.ef x ∈ ΩD → ∀ z, Blocks.d1 x z ≤ 2 → z ∈ W) →
    27*(S.L : ℝ) ≤ ((S.R*S.L^S.mM : ℕ) : ℝ) → 8*(S.L : ℝ)^2 ≤ ((S.R*S.L^S.mM : ℕ) : ℝ) →
    ∀ {α aG BG β B B' θ₀ θ γ c₄ κ κ' c₄' κ₁ κ₁' a₄ a₅ C₇ r₀ r₁ Ccf : ℝ},
    0 ≤ α → α ≤ a → 0 < aG → 0 ≤ B → B ≤ B' → 0 < θ → 0 ≤ γ →
    0 < a₄ → 0 < a₅ → 0 ≤ C₇ → 0 < r₀ → 0 < r₁ → 0 ≤ Ccf →
    0 < retainedLinearisingRadius S.L c₄ κ κ' B →
    0 < retainedLinearisingRadius S.L c₄' κ₁ κ₁' B' →
    (∀ j ≤ S.k, PlaqBoundHS U (W ∩ S.toDomSeq.Ω j) (α*(a0 S/sp S.L S.k j)^2)) →
    RetainedGlobalGreenClaims hG ΩD U aG BG →
    RetainedBackgroundConstraintAt V₀ r₀ Ccf →
    (∀ B : LBond S → Mat, ‖B‖ < r₀ → (∀ c, B c ∈ G.lie) → ∀ c, retainedBackgroundConstraint V₀ B c ∈ G.lie) →
    RetainedSupportedBackgroundFixedChart hG ΩD U B θ₀ c₄ κ κ' a₄ D F₀ →
    RetainedTripleSetOperatorBounds hG ΩD U
      (retainedSupportedTripleOperators hG ΩD U (current (aC S) hG U)) β B' θ →
    RetainedSupportedTripleAt hG ΩD U β B' θ γ c₄' κ₁ κ₁' a₅ C₇ →
    (let J := current (aC S) hG U; retainedSecondProjectedGreen hG ΩD U J J = 0) →
    RetainedSupportedInnerRealPhase hG ΩD U V₀ D F₀ r₁ →
    ∃ r δ B₆ B₆' : ℝ, 0 < r ∧ 0 < δ ∧ 0 ≤ B₆ ∧ 0 ≤ B₆' ∧
      RetainedSupportedInnerBackgroundAt hG ΩD U V₀ D F₀ r δ β B₆ B₆' := by
  obtain ⟨a,ha,hUniform⟩ := retained_supported_inner_background_uniform hG hGc hconn L hL
  refine ⟨a,ha,?_⟩
  intro S hSL ΩD W U V₀ D F₀ hΩ hU hW hRows hStep hStencil hRM hRM₂
    α aG BG β B B' θ₀ θ γ c₄ κ κ' c₄' κ₁ κ₁' a₄ a₅ C₇ r₀ r₁ Ccf
    hα hαmax haG hB hBB' hθ hγ ha₄ ha₅ hC₇ hr₀ hr₁ hCcf hLin hLin' hP hGreen hChart hData d hOps hTriple hJ hReal
  rw [hSL] at hLin hLin'
  obtain ⟨r,δ,B₆,B₆',hr,hδ,_,h₆,h₆',hAt⟩ := hUniform (BG := BG) (β := β) (θ₀ := θ₀)
    (γmax := γ) hα hαmax haG hB hBB' hθ ha₄ ha₅ hC₇ hr₀ hr₁ hCcf hLin hLin'
  exact ⟨r,δ,B₆,B₆',hr,hδ,h₆,h₆',hAt S hSL ΩD W U V₀ D F₀ hΩ hU hW hRows hStep hStencil hRM hRM₂
    hγ le_rfl hP hGreen hChart hData d hOps hTriple hJ hReal⟩

end

end CoreLean.RetainedVariational
