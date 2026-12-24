module

public import CoreLean.RetainedBaseDivergenceSetting
public import CoreLean.RetainedDivergenceFixedPoints
public import CoreLean.RetainedCriticalCurrentContinuation

@[expose] public section

/-! The point-19 chart and the point-24 fixed points at the actual supported reference. -/

namespace CoreLean.RetainedVariational

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators WalkLocal WalkBridge
  PairConcrete BlockFormDirichlet SFBounds SmallFieldBlocks RetainedGauge
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine[" S "]" => Site (SequenceAverages.N0 S)
local notation "Cfg[" S "]" => Config N (SequenceAverages.N0 S)
local notation "Forms[" S "]" => Form1 N (SequenceAverages.N0 S)
local notation "Torus[" S "]" => Tor (ellT (SeqDom.L S) (SeqDom.mT S))
local notation "RM[" S "]" => ((SeqDom.R S * SeqDom.L S ^ SeqDom.mM S : ℕ) : ℝ)

omit [NeZero N] in
private theorem reference_parameters_cast {L L' : ℕ} (e : L = L')
    (P : RetainedPropagatorCorollaryParameters L) (h : 1 < (L : ℝ)) (m : ℕ) :
    let Q := retainedBaseCommonParameters h P m
    let Q' : RetainedPropagatorCorollaryParameters L' := e ▸ Q
    let P' : RetainedPropagatorCorollaryParameters L' := e ▸ P
    let h' : 1 < (L' : ℝ) := e ▸ h
    Q' = retainedBaseCommonParameters h' P' m ∧
    Q'.size.m₁ = Q.size.m₁ ∧ Q'.size.R_sf = Q.size.R_sf ∧ Q'.cutoff N 1 = Q.cutoff N 1 := by
  subst L'
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- The continued field at zero perturbation has the actual divergence
operators and fixed points at its bounded local current witness. -/
theorem retained_critical_supported_reference_uniform (R : SeqDom) (hG : G.LieInput)
    (hGc : IsClosed G.mats) (hconn : IsConnected (G.carrier : Set Matˣ))
    (mMin : ℕ) {β : ℝ} (hβ : 0 < β) (hβ₁ : β < 1) :
    ∃ (P : RetainedPropagatorCorollaryParameters R.L) (m₁ R₁ : ℕ)
      (ρ c cBox BBox θ CQ κRef γb CT₀ Bd c₄ κ κ' a₃' a₄ C₄ C₆ : ℝ),
    mMin ≤ m₁ ∧ 2 ≤ m₁ ∧ 21 * R.L ≤ R₁ ∧ P.size.m₁ ≤ m₁ ∧ P.size.R_sf = R₁ ∧
    0 < c ∧ 0 < cBox ∧ 0 ≤ BBox ∧ 0 < P.rate ∧ 0 < θ ∧
    θ ≤ P.rate / 16 ∧ 3 ≤ CQ ∧ 1 ≤ κRef ∧ 0 < γb ∧ 0 ≤ CT₀ ∧
    1 ≤ Bd ∧ 0 < c₄ ∧ 0 < κ ∧ 0 < κ' ∧ 0 < a₃' ∧
    a₃' ≤ retainedLinearisingRadius R.L c₄ κ κ' Bd ∧
    0 < a₄ ∧ a₄ ≤ a₃' / 4 ∧ 0 ≤ C₄ ∧ 1 ≤ C₆ ∧
    RetainedBaseBoxGaugeAt hG R.L m₁ R₁ cBox BBox ∧
    ∀ (S : SeqDom), S.L = R.L → ∀ hm : m₁ ≤ S.mM,
      ρ ≤ RM[S] → 16 ≤ ellT S.L S.mT → 10 * S.L ^ m₁ < S.L ^ S.mT →
    ∀ (Ω : Set (Torus[S])), S.IsWide Ω →
      (∃ C : Set (Torus[S]), C ⊆ Lat (ellT S.L S.mT) (sM S 0) ∧ Ω = ⋃ x ∈ C, cell (sM S 0) x) →
    ∀ (Z : Set (Fine[S])), RetainedBaseNeighbourhood S m₁ R₁ Ω Z →
    ∀ (U : Cfg[S]) (α : ℝ), 0 ≤ α → α ≤ c →
      (∀ i x, SupportCont.BondOf Z i x → U i x ∈ G.carrier) →
      RetainedBaseFieldBounds (S := S) hG Z U α →
    let T := retainedBaseReblock S m₁ hm (retained_base_cells hm)
    let V := retainedBaseGaugeExtension (S := S) Z U
    let α₀ := (1 + (R₁ : ℝ) / 5) * BBox * (S.L : ℝ)^3 * α
    let p := truncD T (T.ef ⁻¹' Ω) (current (aC T) hG V)
    let γ := (T.L : ℝ)^3 * α
    R₁ ≤ T.R ∧ T.toDomSeq.RegWide G m₁ V α₀ (dirichletRegularSites T Ω) true ∧
    (∀ (hM : 12 ≤ T.L ^ T.mM) (hR : 12 * T.L ≤ T.R), GridDirichlet T hM hR Ω) ∧
    (∀ i x, x ∈ nearD T (T.ef ⁻¹' Ω) → current (aC T) hG V i x = p i x) ∧
    (∀ i x, p i x ∈ G.lie) ∧ γ ≤ a₄ / C₆ ∧
    RetainedDivergenceFixedPointsAt (S := T) hG Ω V 0 0 0 p β γ Bd (θ / 2) c₄ κ κ' a₃' a₄ C₄ C₆ ∧
    ∃ a CP CT r₃ C₂ C₃ C_Q C_Q' : ℝ,
      0 ≤ C₂ ∧ 0 ≤ C₃ ∧ κ = (C₂ + 1) * (T.L : ℝ)^2 ∧
      κ' = (C₃ + 1) * (T.L : ℝ) * retainedAverageWeightLoss T P.rate ∧
      RetainedDivergenceOperatorChartAt (S := T) hG P Ω V 0 α₀ 0 a θ CQ κRef γb CT₀ CP CT ∧
      RetainedDivergenceOperatorsAt (S := T) hG Ω V 0 0 0 p P.rate
        (retainedGlobalBoundConstant T P.rate (P.coefficient N)) θ Bd κRef γb CT₀ 0 β γ CQ ∧
      RetainedConstraintRemainderAt (S := T) Ω V P.rate c₄ r₃ C₂ C₃ C_Q C_Q' := by
  let cS := retainedVectorSchauderGaugeCutoff N
  let c₆ := min (1 / 512 : ℝ) ((48 * Real.sqrt N)⁻¹)
  have hN : 0 < (N : ℝ) := by exact_mod_cast NeZero.pos N
  have hcS : 0 < cS := by dsimp [cS,retainedVectorSchauderGaugeCutoff]; positivity
  have hc₆ : 0 < c₆ := lt_min (by norm_num) (by positivity)
  obtain ⟨P,cPair,θ,ϱ,CQ,κRef,γb,CT₀,hcPair,hθ,hRate,hθRate,hCQ,hκRef,hγb,hCT₀,hFixed⟩ :=
    retained_divergence_fixed_points_on_uniform_chart G hGc hG hconn R (cAvg := 1) (c₆ := c₆) (cS := cS)
      zero_lt_one hc₆.le (min_le_left _ _) (min_le_right _ _) le_rfl
  obtain ⟨cDiv,Bd,c₄,κ,κ',a₃',a₄,C₄,C₆,hcDiv,_,hBd,hc₄,hκ,hκ',ha₃',ha₃'r,ha₄,ha₄r,hC₄,hC₆,hAt⟩ :=
    hFixed β hβ hβ₁
  obtain ⟨mBox,hBox⟩ := retained_landau_box_at_least R G hG hGc hconn
  have hL : 1 < (R.L : ℝ) := by
    have := R.three_le_L
    exact_mod_cast (show 1 < R.L by omega)
  let m := max mBox (max mMin 2)
  let Q := retainedBaseCommonParameters hL P m
  let m₁ := Q.size.m₁
  let R₁ := Q.size.R_sf
  have hM : m ≤ m₁ := le_max_right _ _
  have hMBox : mBox ≤ m₁ := (le_max_left _ _).trans hM
  have hMMin : mMin ≤ m₁ := ((le_max_left _ _).trans (le_max_right _ _)).trans hM
  have hM2 : 2 ≤ m₁ := ((le_max_right _ _).trans (le_max_right _ _)).trans hM
  have hR₁ : 21 * R.L ≤ R₁ := Q.size.R_sf_ge
  have hRpos : 0 < R₁ := by have := R.Lpos; omega
  have hMargin : 2 ≤ R₁ * R.L ^ m₁ :=
    (show 2 ≤ R₁ by have := R.three_le_L; omega).trans (Nat.le_mul_of_pos_right _ (pow_pos R.Lpos _))
  obtain ⟨cBox,BBox,hcBox,hBBox,hGauge⟩ := hBox m₁ R₁ hMBox hR₁ R.three_le_L R.L_odd hMargin
  let Creg := (1 + (R₁ : ℝ) / 5) * BBox * (R.L : ℝ)^3
  let K₁ := (20 * (R.L : ℝ) + 3 * R₁) * (R.L : ℝ)^m₁ * (R.L : ℝ)^3
  let K₂ := 30 * (N : ℝ) * (R.L : ℝ)^3 * (R.L : ℝ)^m₁ * Creg
  let cReg := retainedRegularSettingCutoff (S := R) Q N cPair 1 c₆ cS
  let cSet := min (cBox / K₁) (cReg / (1 + K₂))
  let c := min cSet (min cDiv (a₄ / C₆) / (R.L : ℝ)^3)
  let ρ := max ϱ (max (R.toContSeq.r1 (1 / 2) (θ / 2)) (6 * (R.L : ℝ) * R₁ * (R.L : ℝ)^m₁))
  have hLp : 0 < (R.L : ℝ) := by exact_mod_cast R.Lpos
  have hK₁ : 0 < K₁ := by dsimp only [K₁]; positivity
  have hK₂ : 0 ≤ K₂ := by dsimp only [K₂,Creg]; positivity
  have hCutoff : 0 < Q.cutoff N 1 :=
    (retained_propagator_corollary_cutoff_bounds (N := N) (Nat.one_le_of_lt R.Lpos) Q zero_lt_one).1
  have hcReg : 0 < cReg := by unfold cReg retainedRegularSettingCutoff; positivity
  have hcSet : 0 < cSet := lt_min (div_pos hcBox hK₁) (div_pos hcReg (by positivity))
  have hc : 0 < c := lt_min hcSet (div_pos (lt_min hcDiv (div_pos ha₄ (by linarith))) (by positivity))
  refine ⟨P,m₁,R₁,ρ,c,cBox,BBox,θ,CQ,κRef,γb,CT₀,Bd,c₄,κ,κ',a₃',a₄,C₄,C₆,
    hMMin,hM2,hR₁,le_max_left _ _,rfl,hc,hcBox,hBBox,hRate,hθ,hθRate,hCQ,hκRef,hγb,hCT₀,hBd,hc₄,hκ,hκ',
    ha₃',ha₃'r,ha₄,ha₄r,hC₄,hC₆,hGauge,?_⟩
  intro S hSL hm hSep hTorus hTorusLarge Ω hWide hGrid Z hZ U α hα hαc hU hB T V α₀ p γ
  let Qs : RetainedPropagatorCorollaryParameters S.L := hSL.symm ▸ Q
  let Ps : RetainedPropagatorCorollaryParameters S.L := hSL.symm ▸ P
  obtain ⟨hQs,hmQs,hRQs,hCutQs⟩ := reference_parameters_cast (N := N) hSL.symm P hL m
  change Qs = retainedBaseCommonParameters (hSL.symm ▸ hL) Ps m at hQs
  change Qs.size.m₁ = m₁ at hmQs
  change Qs.size.R_sf = R₁ at hRQs
  change Qs.cutoff N 1 = Q.cutoff N 1 at hCutQs
  have hcSetBound : α ≤ cSet := hαc.trans (min_le_left _ _)
  have hαBox : K₁ * α ≤ cBox := by
    rw [mul_comm]
    exact (le_div_iff₀ hK₁).1 (hcSetBound.trans (min_le_left _ _))
  have hBbox : RetainedBaseBoxGaugeAt hG S.L Qs.size.m₁ Qs.size.R_sf cBox BBox := by
    rw [hmQs,hRQs,hSL]
    exact hGauge
  have hBoxCut : (20 * (S.L : ℝ) + 3 * R₁) * (S.L : ℝ)^m₁ *
      (S.L : ℝ)^3 * α ≤ cBox := by simpa only [hSL] using hαBox
  have hWideSep : max ϱ
      (max (S.toContSeq.r1 (1 / 2) (θ / 2)) (6 * (S.L : ℝ) * R₁ * (S.L : ℝ)^m₁)) ≤ RM[S] := by
    simpa only [ρ,Summation.ContSeq.r1, show S.toContSeq.L = S.L from rfl,
      show R.toContSeq.L = R.L from rfl,hSL] using hSep
  have hΩ : S.Ω 1 ⊆ Ω := by
    intro y hy
    rcases hWide with h | h
    · rw [h]; exact Set.mem_univ _
    · exact h y ⟨y,hy,by rw [dist_self]; positivity [Lattices.sp_pos (k := S.k) S.Lpos 1]⟩
  have hBase := retained_base_pair_setting_of_box_bounds (S := S) hG hGc hconn Qs
    cPair 1 c₆ cS θ ϱ zero_lt_one hBBox hBbox
  unfold RetainedBaseSettingTheorem at hBase
  dsimp only at hBase
  rw [hmQs,hRQs] at hBase
  have hBoxSep : 6 * (S.L : ℝ) * R₁ * (S.L : ℝ)^m₁ ≤ RM[S] :=
    (le_max_right _ _).trans ((le_max_right _ _).trans hWideSep)
  obtain ⟨hCells,hR,hReg,_,hBg⟩ :=
    hBase hm hBoxSep Ω hΩ hGrid Z hZ U α hα (fun i x hx hx' => hU i x ⟨hx,hx'⟩) hB hBoxCut
  have hZero : RetainedBaseComplexBounds G Z U (0 : Forms[S]) 0 := by
    exact ⟨fun _ _ _ _ => (G.lieCSubmodule hG).zero_mem, by intros; simp [Ad]⟩
  have hBgQ := (hBg hWide hTorus hWideSep 0 0 le_rfl hZero
    (by simpa only [cSet,cReg,K₁,K₂,Creg,retainedRegularSettingCutoff,hCutQs,hSL,add_zero] using hcSetBound)).1
  have hBgP : RetainedPairBackgroundSetting (S := T) G Ω V 0 Ps cPair 1 c₆ cS θ ϱ α₀ 0
      (30 * Real.sqrt N * (S.L : ℝ)^3 * (S.L : ℝ)^m₁ * α₀) := by
    have hNormalized : RetainedPairBackgroundSetting (S := T) G Ω V 0
        (retainedBaseCommonParameters (hSL.symm ▸ hL) Ps m) cPair 1 c₆ cS θ ϱ α₀ 0
        (30 * Real.sqrt N * (S.L : ℝ)^3 * (S.L : ℝ)^m₁ * α₀) := hQs ▸ hBgQ
    exact retained_base_common_background (S := T) (hSL.symm ▸ hL) Ps m Ω V 0 hNormalized
  have hRadius : 21 * T.L ≤ R₁ := by
    change 21 * S.L ≤ R₁
    rwa [hSL]
  have hR21 : 21 * T.L ≤ T.R := hRadius.trans hR
  have hRM4 : 4 * T.L ≤ T.R * T.L ^ T.mM :=
    (show 4 * T.L ≤ 21 * T.L by omega).trans (hR21.trans (Nat.le_mul_of_pos_right _ (pow_pos T.Lpos _)))
  obtain ⟨hp,hpLie,hSource⟩ := retained_critical_supported_current_witness (S := T) hG Ω Z hZ U hU hα hRM4 hB
  have hγ : 0 ≤ γ := mul_nonneg (by positivity) hα
  have hγs : γ ≤ min cDiv (a₄ / C₆) := by
    rw [show γ = α * (R.L : ℝ)^3 from by dsimp only [γ]; rw [show T.L = S.L from rfl,hSL,mul_comm]]
    exact (le_div_iff₀ (by positivity : 0 < (R.L : ℝ)^3)).1 (hαc.trans (min_le_right _ _))
  have hV := retained_critical_supported_moved_zero (S := T) Ω V
  obtain ⟨hF,a,CP,CT,r₃,C₂,C₃,C_Q,C_Q',hC₂,hC₃,hκeq,hκ'eq,hChart,hOps,hRem⟩ :=
    hAt T hSL Ω V 0 0 0 p α₀ 0 _ γ hγ (hγs.trans (min_le_left _ _)) hBgP (Or.inl hTorusLarge)
      (hV.symm ▸ hSource)
  rw [hV] at hRem
  exact ⟨hR,hReg,retained_base_grid_dirichlet hm hCells Ω hGrid,hp,hpLie,hγs.trans (min_le_right _ _),hF,
    a,CP,CT,r₃,C₂,C₃,C_Q,C_Q',hC₂,hC₃,hκeq,hκ'eq,hChart,hOps,hRem⟩

end

end CoreLean.RetainedVariational
