module

public import CoreLean.RetainedBackgroundFieldAssembly
public import CoreLean.RetainedBackgroundNearbyApplication
public import CoreLean.RetainedBackgroundUniformBudgets
public import CoreLean.RetainedBackgroundOriginalOrbit
public import CoreLean.RetainedBackgroundReferenceAnalytic
public import CoreLean.RetainedStepMinimiser

@[expose] public section

/-! The background field on the physical sequence of the minimiser, with the existence of the minimiser for the same
constants (J7.3 of `SECTION10_PLAN.md`). -/
namespace CoreLean.RetainedVariational

open Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge WalkLocal
  PairConcrete SFBounds LatticeKappa LatticePaths BlockHolonomies ConcretePairing
  RetainedAxialRepresentative MultiscaleAverages RegularAverages
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Forms[" S "]" => Form1 N (SequenceAverages.N0 S)
local notation "Cfg[" S "]" => Config N (SequenceAverages.N0 S)
local notation "Ω[" S "]" => (Set.univ : Set (Tor (ellT (SeqDom.L S) (SeqDom.mT S))))

private theorem background_triple_small_budget {B a₄ aTr C₇ : ℝ}
    (hB : 1 ≤ B) (ha₄ : 0 < a₄) (haTr : 0 < aTr) (hC₇ : 1 ≤ C₇) :
    ∃ η : ℝ, 0 < η ∧ B * η ≤ min a₄ aTr ∧
      ∀ γ : ℝ, 0 ≤ γ → γ ≤ 1 / C₇ →
      C₇ * (γ * (B * η) + (B * η)^2) ≤ a₄ ∧
      C₇ * (γ * (B * η) + (B * η)^2) + B * η < min a₄ aTr := by
  have hBp := zero_lt_one.trans_le hB
  have hCp := zero_lt_one.trans_le hC₇
  let t := min (min a₄ aTr / 4) (1 / C₇)
  have ht : 0 < t := lt_min (div_pos (lt_min ha₄ haTr) (by norm_num)) (by positivity)
  let η := t / B
  have hη : B * η = t := by unfold η; field_simp
  have ht' : t ≤ min a₄ aTr / 4 := min_le_left _ _
  have ht₁ : C₇ * t ≤ 1 := by
    rw [mul_comm]
    exact (le_div_iff₀ hCp).1 (min_le_right _ _)
  refine ⟨η,div_pos ht hBp,by rw [hη]; linarith only [ht',ht.le],?_⟩
  intro γ hγ hγ'
  have hγ₁ : C₇ * γ ≤ 1 := by rw [mul_comm]; exact (le_div_iff₀ hCp).1 hγ'
  have h : C₇ * (γ * t + t^2) ≤ 2 * t := by
    calc
      _ = (C₇ * γ) * t + (C₇ * t) * t := by ring
      _ ≤ 1 * t + 1 * t := add_le_add (mul_le_mul_of_nonneg_right hγ₁ ht.le)
        (mul_le_mul_of_nonneg_right ht₁ ht.le)
      _ = _ := by ring
  rw [hη]
  exact ⟨h.trans (by linarith only [ht', min_le_left a₄ aTr, ht.le]), by linarith only [h,ht',ht]⟩

/-- **The existence of the minimiser** with the constants of the background field: for the sequences with the block
size at least `L^{mOld}` and the separation at least `RMin`, the axial chart at `aV0` and, for regular data, a minimal
configuration with the regularity `B₃ε` which is critical, with its orbit. -/
def RetainedStepExistence (hG : G.LieInput) (L : ℕ) (aV0 aV1 B₃ : ℝ) : Prop :=
  ∃ mOld RMin : ℕ, ∀ S : SeqDom, S.L = L → mOld ≤ S.mM → RMin ≤ S.R → 10 * S.L ^ S.mM < S.L ^ S.mT →
    RetainedMinimalOrbitGaugeAt hG S aV0 ∧
    ∀ (V : LBond S → Matˣ) (ε : ℝ), (∀ c, V c ∈ G.carrier) → 0 ≤ ε → ε ≤ aV1 → RegularData S V ε →
    ∃ U : Cfg[S], RegularField S hG U (B₃ * ε) ∧ MinimalField S hG aV0 V U ∧ CriticalField S hG U ∧
      ∀ W : Cfg[S], W ∈ DataFibre S G V → RegularField S hG W aV0 → CriticalField S hG W →
        ∃ u : Site (SequenceAverages.N0 S) → Matˣ, (∀ x, u x ∈ G.carrier) ∧ FixesDetermining S u ∧
          W = U.gauge u

/-- **J7.3 of `SECTION10_PLAN.md`**: `retained_background_field`, with the existence of the minimiser
(`RetainedStepExistence`) for the same constants `aV0`, `aV1`, `B₃`; the same proof. -/
theorem retained_step_background (T : SeqDom) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set Matˣ)) {βd δMax : ℝ}
    (hβd : 0 < βd) (hβd' : βd < 1) (hδMax : 0 < δMax) :
    ∃ (m₁ R₂ : ℕ) (aV0 aV1 B₃ Cpf a₄ B_H C₆ a₅ B₅ : ℝ),
      0 < aV0 ∧ 0 < aV1 ∧ 1 ≤ B₃ ∧ 0 < a₅ ∧
      RetainedBackgroundFieldTheorem hG T.L m₁ R₂ aV0 aV1 B₃ Cpf a₄ B_H C₆ a₅ B₅ βd δMax ∧
      RetainedStepExistence hG T.L aV0 aV1 B₃ := by
  let L := T.L
  let β := (1 + βd) / 2
  have hL := T.three_le_L
  have hL₀ : (0 : ℝ) < L := by exact_mod_cast T.Lpos
  have hN := Real.sqrt_pos.2 (show (0 : ℝ) < N by exact_mod_cast NeZero.pos N)
  have hh : 1 ≤ hS T := by unfold hS; omega
  obtain ⟨mOld,ROld,aV0,aV1,B₃,haV0,haV1,hB₃,hOrbitFull⟩ :=
    retained_background_original_orbit_uniform' T hG hGc hconn
  have hExist : RetainedStepExistence hG T.L aV0 aV1 B₃ := ⟨mOld, ROld, hOrbitFull⟩
  have hOrbit : ∀ S : SeqDom, S.L = T.L → mOld ≤ S.mM → ROld ≤ S.R → 10 * S.L ^ S.mM < S.L ^ S.mT →
      RetainedMinimalOrbitGaugeAt hG S aV0 ∧
      ∀ (V : LBond S → Matˣ) (ε : ℝ), (∀ c, V c ∈ G.carrier) → 0 ≤ ε → ε ≤ aV1 → RegularData S V ε →
      ∃ U : Cfg[S], MinimalField S hG aV0 V U ∧
        ∀ W : Cfg[S], W ∈ DataFibre S G V → RegularField S hG W aV0 → CriticalField S hG W →
          ∃ u : Site (SequenceAverages.N0 S) → Matˣ, (∀ x, u x ∈ G.carrier) ∧ FixesDetermining S u ∧
            W = U.gauge u := by
    intro S h1 h2 h3 h4
    refine ⟨(hOrbitFull S h1 h2 h3 h4).1, fun V ε h5 h6 h7 h8 => ?_⟩
    obtain ⟨U, -, hM, -, hO⟩ := (hOrbitFull S h1 h2 h3 h4).2 V ε h5 h6 h7 h8
    exact ⟨U, hM, hO⟩
  obtain ⟨mTri,RTri,ϱTri,cTri,B,θt,c₄t,κ,κ',aTr,C₇,hmTri,hϱTri,hcTri,hB,hθt,hc₄t,hκ,hκ',haTr,hC₇,hRad,hTri⟩ :=
    retained_background_uniform_triple T hG hGc hconn (β := β) (by unfold β; linarith) (by unfold β; linarith)
  obtain ⟨m₁,R₁,ϱs,cBox,Cpf,a₄,B_H,C₆,a₅,B₅,c₅,B₂,rGreen,BGreen,
      hmSup,hm₁,hR₁,hϱs,hcBox,hCpf,ha₄,hBH,hC₆,ha₅,hB₅,hc₅,hB₂,hrGreen,hBGreen,hBox,hLand,hStart⟩ :=
    retained_background_common_starting_chart T hG (max mOld mTri) hGc hconn
  obtain ⟨cMove,cb,CJ,hcMove,hcb,hCJ,hNear⟩ :=
    retained_nearby_critical_of_critical_solution_data G hGc hG hconn L hL
  obtain ⟨cRef,rData,hcRef,hrData,hData⟩ := retained_nearby_critical_data_chart hG hGc (hS T) hh
  obtain ⟨εCf,rCf,Ccf,hεCf,hrCf,hCcf,hChart⟩ := retained_background_constraint G L hL
  obtain ⟨εReg,C_d',hεReg,hC_d',hMovedReg⟩ := retained_background_moved_data_regular G hGc L
  obtain ⟨cAdm,rM,rQ,Rcur,χ,Ccur,hcAdm,hrM,hrQ,hRcur,hχ,hCcur,hRef⟩ :=
    retained_background_reference_analytic hG hGc L hL
  obtain ⟨η,hη,hη₀,hηBudget⟩ := background_triple_small_budget hB ha₄ haTr hC₇
  let αMax := 1 / (48 * Real.sqrt N)
  let ρ := αMax / 2
  have hαMax : 0 < αMax := by unfold αMax; positivity
  have hρ : 0 < ρ := half_pos hαMax
  have hρs : 2 * ρ ≤ 1 / (48 * Real.sqrt N) := by unfold ρ αMax; linarith
  let δ := min δMax (min (θt / 2) (min χ (rGreen / 8)))
  have hδ : 0 < δ := lt_min hδMax (lt_min (half_pos hθt) (lt_min hχ (by positivity)))
  let RF := min (ρ / (L : ℝ)^2) (min (Rcur/2) (min (cAdm/4) (min rM rQ)))
  have hRF : 0 < RF := by unfold RF; positivity
  let scoeff : Fin 4 → ℝ := ![(L : ℝ) * B₅, 1 + 10 * B₅, 512 * (B₅ + Real.sqrt N * Cpf), (1 + CJ) * (1 + 10 * B₅)]
  let scap : Fin 4 → ℝ := ![cMove / 2, cb, 1, aV0]
  obtain ⟨sMax,hsMax,hsCut⟩ := retained_background_choose_scales scoeff scap
    (by intro i; fin_cases i <;> norm_num [scoeff] <;> positivity)
    (by intro i; fin_cases i <;> norm_num [scap] <;> positivity)
  obtain ⟨r₀,r₁,r,aV1',hr₀,hr₁,hr,haV1',haV1'',hr',hr₁',hProj,hProj₁,hrCf₀,hField₀,hs₀,
      hη₁,hrData₀,ha₅₀,ha₄₀,hεCut⟩ :=
    retained_background_select_data_radii N L m₁ R₁ hC₇ hCcf hCpf hB₃ hBH hrCf hRF hsMax hη hrData
      ha₅ ha₄ haV1 hεCf hεReg hcRef hαMax hrQ hrM hRcur hcMove hcAdm hcBox hcTri
  obtain ⟨RStart,hRStart⟩ := exists_nat_ge ϱs
  obtain ⟨RTriple,hRTriple⟩ := exists_nat_ge ϱTri
  obtain ⟨R8,hR8⟩ := exists_nat_ge (8 * (L : ℝ)^2)
  obtain ⟨R27,hR27⟩ := exists_nat_ge (27 * (L : ℝ))
  let R₂ := max 1 (max ROld (max RTri (max RStart (max RTriple (max R8 R27)))))
  have hR₂pos : 1 ≤ R₂ := le_max_left _ _
  have hR₂old : ROld ≤ R₂ := (le_max_left _ _).trans (le_max_right _ _)
  have hRTri : max RTri (max RStart (max RTriple (max R8 R27))) ≤ R₂ :=
    (le_max_right _ _).trans (le_max_right _ _)
  have hR₂tri : RTri ≤ R₂ := (le_max_left _ _).trans hRTri
  have hR₀ : max RStart (max RTriple (max R8 R27)) ≤ R₂ := (le_max_right _ _).trans hRTri
  have hR₁' : max RTriple (max R8 R27) ≤ R₂ := (le_max_right _ _).trans hR₀
  have hR₂' : max R8 R27 ≤ R₂ := (le_max_right _ _).trans hR₁'
  have hRStart' : ϱs ≤ (R₂ : ℝ) := hRStart.trans (by exact_mod_cast (le_max_left _ _).trans hR₀)
  have hRTriple' : ϱTri ≤ (R₂ : ℝ) := hRTriple.trans (by exact_mod_cast (le_max_left _ _).trans hR₁')
  have hR8' : 8 * (L : ℝ)^2 ≤ (R₂ : ℝ) := hR8.trans (by exact_mod_cast (le_max_left _ _).trans hR₂')
  have hR27' : 27 * (L : ℝ) ≤ (R₂ : ℝ) := hR27.trans (by exact_mod_cast (le_max_right _ _).trans hR₂')
  let C := retainedBackgroundNormConstants N L αMax ρ BGreen Ccur Ccf C₇ δ
  have hC₁ : 0 ≤ C.1 := by unfold C retainedBackgroundNormConstants; positivity
  have hC₂ : 0 ≤ C.2 := by unfold C retainedBackgroundNormConstants; positivity
  refine ⟨m₁,R₂,aV0,aV1,B₃,Cpf,a₄,B_H,C₆,a₅,B₅,haV0,haV1,hB₃,ha₅,?_,hExist⟩
  refine ⟨1,C_d',Ccf,C.1,C.2,aV1',δ,le_rfl,?_,hCcf,hC₁,hC₂,haV1',haV1'',hδ,min_le_left _ _,hR₂pos,?_⟩
  · norm_num
    exact hC_d'
  intro S hSL hm hBig _ hWalk S' V₀ U ε hε hεCd hData₀ hV₀ hU hMin hCrit
  let α := B₃ * ε
  change ∃ d : RetainedCriticalSolutionData (S := S') hG U (Cpf * B₃ * ε) a₄ B_H C₆, _
  rw [mul_assoc Cpf B₃ ε]
  have hS' : S'.L = L := hSL
  have hSL' : (S'.L : ℝ) = L := by exact_mod_cast hS'
  have hm' : S'.mM = m₁ := rfl
  have hWalk' : 10 * S'.L ^ S'.mM < S'.L ^ S'.mT :=
    (Nat.mul_le_mul_left 10 (Nat.pow_le_pow_right S.Lpos hm)).trans_lt hWalk
  have hR' : R₂ ≤ S'.R := retained_background_reblocked_separation S hm hBig
  have hRM_R : (R₂ : ℝ) ≤ ((S'.R * S'.L ^ S'.mM : ℕ) : ℝ) := by
    have hNat : R₂ ≤ S'.R * S'.L ^ S'.mM := hR'.trans (Nat.le_mul_of_pos_right _ (pow_pos S'.Lpos _))
    exact_mod_cast hNat
  have hRM : 8 * (S'.L : ℝ)^2 ≤ ((S'.R * S'.L ^ S'.mM : ℕ) : ℝ) := by
    rw [hSL']
    exact hR8'.trans hRM_R
  have hRM' : 27 * (S'.L : ℝ) ≤ ((S'.R * S'.L ^ S'.mM : ℕ) : ℝ) := by
    rw [hSL']
    exact hR27'.trans hRM_R
  have hRM₂ : 2 * S'.L ≤ S'.R * S'.L ^ S'.mM := by
    exact_mod_cast (mul_le_mul_of_nonneg_right (by norm_num : (2 : ℝ) ≤ 27) (Nat.cast_nonneg S'.L)).trans hRM'
  have hRM₄ : 4 * S'.L ≤ S'.R * S'.L ^ S'.mM := by
    exact_mod_cast (mul_le_mul_of_nonneg_right (by norm_num : (4 : ℝ) ≤ 27) (Nat.cast_nonneg S'.L)).trans hRM'
  have hStartSep : ϱs ≤ ((S'.R * S'.L ^ m₁ : ℕ) : ℝ) := hRStart'.trans hRM_R
  have hTriSep : ϱTri ≤ ((S'.R * S'.L ^ S'.mM : ℕ) : ℝ) := hRTriple'.trans hRM_R
  have hα : 0 ≤ α := mul_nonneg (zero_le_one.trans hB₃) hε
  have hε' : ε ≤ aV1' := (le_mul_of_one_le_left hε (by linarith only [hC_d'])).trans hεCd
  obtain ⟨hεCf',hεReg',hεr,hαCap,hαAdm,hαBox,hαCrit,hαTri⟩ := hεCut ε hε'
  have hεr₀ : ε ≤ r₀ := (hεr.trans (half_le_self hr.le)).trans (hr'.trans hr₁')
  have hαMax' : α ≤ αMax := (hαCap.trans (min_le_right _ _)).trans (min_le_left _ _)
  rw [←hSL'] at hαAdm hαBox hαCrit hαTri
  rw [←hm'] at hαTri
  rw [←Nat.cast_pow] at hαCrit
  obtain ⟨d,hConclusion,_,_,hdB,hAnalytic,hGreen,hWide⟩ :=
    hStart S' hS' hm' hStartSep hWalk' U α hα hU hαBox hαCrit
  have hαCpf := le_mul_of_one_le_left hα hCpf
  obtain ⟨hOps,hγBound,hFixed⟩ := hTri S' hS' ((le_max_right _ _).trans hmSup)
    (hR₂tri.trans hR') hTriSep hWalk' U (Cpf*α) (hα.trans hαCpf)
    (retained_regularField_mono hG S' U hαCpf hU) hWide hαTri
  let γ := (S'.L : ℝ)^3 * (Cpf * α)
  obtain ⟨hFixed₁,hFixed₂⟩ := hηBudget γ (by unfold γ; positivity) hγBound
  have hChartRad : 4 * aTr ≤ retainedLinearisingRadius S'.L c₄t κ κ' B := by rwa [hS']
  have hFixed₃ : C₇ * (γ * (B * η) + (B * η)^2) + B * η <
      min (retainedLinearisingRadius S'.L c₄t κ κ' B)
        (retainedLinearisingRadius S'.L d.c₄ d.κ d.κ' d.B) := hFixed₂.trans_le
      (le_min ((min_le_right a₄ aTr).trans (by linarith only [haTr,hChartRad])) 
        ((min_le_left a₄ aTr).trans (by linarith only [ha₄,d.argument_small])))
  have hCrit' : CriticalField S' hG U := hCrit
  obtain ⟨Ψ,hΨ⟩ := retained_background_triple_solution_chart (S := S') (a₅ := a₅) (B₅ := B₅)
    (β := β) (B := B) (θ := θt) (γ := γ) (c₄ := c₄t) (κ := κ) (κ' := κ') (aTr := aTr) (C₇ := C₇) (η := η)
    hG U d hConclusion hCrit' hFixed hOps
    (zero_le_one.trans hB) hθt.le (by unfold γ; positivity) haTr (zero_le_one.trans hC₇)
    hη.le hη₀ hFixed₁ hFixed₃
  obtain ⟨hChart₀,_⟩ := hChart S' hS' hRM₂ V₀ ε hε hεCf' hData₀ hV₀
  have hChart' : RetainedBackgroundConstraintAt V₀ r₀ Ccf :=
    ⟨hChart₀.1,fun B hBn => hChart₀.2.1 B (hBn.trans hrCf₀),hChart₀.2.2⟩
  have hVU : layerData S' U = V₀ := hMin.1.2
  have hhs : hS S' = hS T := by simp only [hS,hS',L]
  have hSize := nearby_level_size S' (hm'.symm ▸ hm₁) hWalk'
  have hNearSep : max ϱs (4 * (S'.L : ℝ)) ≤ ((S'.R * S'.L ^ m₁ : ℕ) : ℝ) :=
    max_le hStartSep (by exact_mod_cast hRM₄)
  have hSMax : Cpf*α + Ccf*r₀ ≤ sMax := by
    have hα₀ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hεr₀ (zero_le_one.trans hB₃))
      (zero_le_one.trans hCpf)
    exact ((add_le_add hα₀ le_rfl).trans_eq (by ring)).trans hs₀
  have hNearby := retained_background_nearby_from_charts hG d V₀ hVU hV₀ hCcf.le hr₀ hChart'
    hrData₀ ha₅₀ hSMax
    (fun s hs => by
      have ha : (L : ℝ)*B₅*s ≤ cMove/2 := by simpa [scoeff,scap] using hsCut s hs 0
      have hb : (1+10*B₅)*s ≤ cb := by simpa [scoeff,scap] using hsCut s hs 1
      have hc : 512*(B₅+Real.sqrt N*Cpf)*s ≤ 1 := by simpa [scoeff,scap] using hsCut s hs 2
      exact ⟨by rw [hSL']; exact ha.trans_lt (half_lt_self hcMove),hb,hc⟩)
    (hData S' hhs hSize hRM₂ U α hα (hαCap.trans (min_le_left _ _)) hU)
    (hNear S' hS' m₁ R₁ ϱs cBox Cpf a₄ B_H C₆ a₅ B₅ hCpf hB₅ U α d hConclusion)
    hm' hNearSep hα hU (by simpa only [Nat.cast_pow] using hαBox) hαCrit
    (hαAdm.trans (min_le_left _ _))
  obtain ⟨hOrbitGauge,hOrbit'⟩ := hOrbit S' hS' ((le_max_left _ _).trans hmSup)
    (hR₂old.trans hR') hWalk'
  have hRegData (B : LBond S' → Mat) (hBn : ‖B‖ ≤ ε) (hBL : ∀ c, B c ∈ G.lie) :=
    hMovedReg S' hS' hRM₂ V₀ ε hε hεReg' hData₀ hV₀ B hBn hBL
  have hFieldMax : C₇ * (Ccf * r₁) ≤ RF := (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hr₁' hCcf.le) (zero_lt_one.trans_le hC₇).le).trans hField₀
  have hFρ : (S'.L : ℝ)^2 * (C₇ * (Ccf * r₁)) ≤ ρ := by
    rw [hSL',mul_comm]
    exact (le_div_iff₀ (sq_pos_of_pos hL₀)).1 (hFieldMax.trans (min_le_left _ _))
  have hFR : C₇ * (Ccf * r₁) < Rcur :=
    (hFieldMax.trans ((min_le_right _ _).trans (min_le_left _ _))).trans_lt (half_lt_self hRcur)
  have hαQ : α ≤ rQ := (hαCap.trans ((min_le_right _ _).trans (min_le_right _ _))).trans (min_le_left _ _)
  have hαMR : α ≤ min rM Rcur := hαCap.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hαR : α ≤ min rM (min rQ Rcur) :=
    le_min (hαMR.trans (min_le_left _ _)) (le_min hαQ (hαMR.trans (min_le_right _ _)))
  obtain ⟨hReference,Jhat,hCurrentChart,hJlip⟩ := hRef S' hS' hRM₄ hSize U α hα hαR
    (hαAdm.trans (min_le_right _ _)) hU
  have hFieldRef : C₇ * (Ccf * r₁) ≤ min (cAdm/4) (min rM rQ) :=
    hFieldMax.trans ((min_le_right _ _).trans (min_le_right _ _))
  let Cf := retainedBackgroundNormConstants N S'.L αMax ρ BGreen Ccur Ccf C₇ δ
  have hBudget (B : LBond S' → Mat) (hB : ‖B‖ ≤ ε) :
      (1+CJ)*(1+10*B₅)*(Cpf*α + nearbyCriticalLayerNorm S' (retainedBackgroundConstraint V₀ B)) ≤ aV0 := by
    have hb := (retained_background_nearby_layer_norm S' V₀ hCcf.le hChart' B (hB.trans hεr₀)).trans
      (mul_le_mul_of_nonneg_left (hB.trans hεr₀) hCcf.le)
    have hαb := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hεr₀ (zero_le_one.trans hB₃))
      (zero_le_one.trans hCpf)
    have hs := ((add_le_add hαb hb).trans_eq (by ring)).trans hs₀
    simpa [scoeff,scap] using hsCut _ hs 3
  have hResult := retained_background_field_at (S := S') (ε := ε) (aV0 := aV0) (C_d' := C_d')
    (Ccf := Ccf) (r := r) (r₁ := r₁) (r₀ := r₀) (η := η) (α := α) (αMax := αMax) (ρ := ρ)
    (R := Rcur) (χ := χ) (θ := θt / 2) (β := β) (δ := δ) (Ccur := Ccur) (C₇ := C₇)
    (rGreen := rGreen) (BGreen := BGreen) (CJ := CJ)
    hG hGc hconn d hConclusion hCrit' hAnalytic V₀
    hε hr hr' hr₁' hProj hProj₁ hεr hCcf.le (hdB.symm ▸ hBH.le) hCcur (zero_le_one.trans hC₇) hBGreen
    hδ.le ((min_le_right _ _).trans (min_le_left _ _))
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    (hdB.symm ▸ ha₄₀) ha₅₀ ((mul_le_mul_of_nonneg_left hr₁' hCcf.le).trans hη₁) hα hαMax' hρ hRcur
    hαMax' hρs hFρ hFR hU hMin.2.1 hGreen hRM hRM' hChart' Ψ hΨ hNearby hBudget
    (fun B hBn hBL => (hRegData B hBn hBL).2) hOrbitGauge
    (fun B hBn hBL => hOrbit' _ (C_d' * ε) (hRegData B hBn hBL).1 (by positivity)
      (hεCd.trans haV1'') (hRegData B hBn hBL).2)
    (fun A hA => (hReference A (hA.trans hFieldRef)).1)
    (fun A hA => (hReference A (hA.trans hFieldRef)).2.1)
    (fun A hA => (hReference A (hA.trans hFieldRef)).2.2)
    Jhat hCurrentChart hJlip
  have hCf : Cf = C := by unfold Cf C; rw [hS']
  refine ⟨d,hConclusion,?_⟩
  change RetainedBackgroundFieldAt d V₀ ε aV0 1 C_d' Ccf C.1 C.2 δ β
  rw [←hCf]
  exact hResult

end

end CoreLean.RetainedVariational
