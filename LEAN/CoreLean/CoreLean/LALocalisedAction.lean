module

public import CoreLean.LAClaimPair
public import CoreLean.LAClaimGrid
public import CoreLean.LAClaimLayer
public import CoreLean.LAStepExists
public import CoreLean.LAStepLastPar
public import CoreLean.LAStepBr

@[expose] public section

/-! # `prop:localised-action`

BALABAN_CORE.tex, `prop:localised-action`. The clauses of the proposition hold for the objects of the step (`bg_claim`,
`bg_cont_claim`, `pair_claim`, `pair_holo_claim`, `pair_bg_claim`, `pair_cont_claim`, `grid_claim`, `layer_claim`,
`layer_cont_claim`), these objects exist at every setting (`exists_stepPot`), and the last paragraph is
`step_background_rep`. The constants are chosen here in the order of the statement. The objects are formed in the setting
with `B_r` replaced by `B*`, at the radii `α*₀`, `α*₁` (`topα₀`, `topα₁`, `topBr`), at which every representative of (ii) is
one.
* `localised_action`. -/

open Set Filter Topology
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedUnit

open Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge RetainedVariational MultiscaleAverages
  LatticePaths RelativeAverage AxialReference WalkLocal BlockFormDirichlet PairConcrete RemainderLocal BlockPaths
  AverageHolo ParamExp WalkFamilies WalkBridge RetainedSmallField

variable {N : ℕ} [NeZero N] (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
  (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (hN : 1 ≤ N) (R₀ : SeqDom) (hR₀ : 28 ≤ R₀.L)
  (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) (h28 : 28 ≤ 2 * hS R₀ + 1) (rM : ℝ) (hrM : 0 < rM)

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ
local notation "Cdl" => LAc.Cdl G hG hGc hconn R₀ hR₀ P₀ hP₀

/-- **A function of the field which is holomorphic in parameters is continuous in the field**: the fields with values in
`𝔤^c` on `bs` form a complex space of finite dimension. -/
theorem continuousOn_of_holo {hG : G.LieInput} {R₀ : SeqDom} {P₀ : DerivedConstants hG R₀.L} {ν : SettingNumbers}
    {κ mm aV0 aV1 B₃ εBF cloc : ℝ} {k n mM : ℕ} (𝒢 : StepGeometry hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM)
    {g εf : ℝ} (f : 𝒢.Fld → ℂ)
    (h : ∀ (m : ℕ) (O : Set (Fin m → ℂ)), IsOpen O → ∀ A : (Fin m → ℂ) → 𝒢.Fld, AnalyticOnNhd ℂ A O →
      (∀ z ∈ O, 𝒢.IsField g εf (A z)) → AnalyticOnNhd ℂ (fun z => f (A z)) O) :
    ContinuousOn f {A | 𝒢.IsField g εf A} := by
  let E : Submodule ℂ 𝒢.Fld :=
    { carrier := {A | (∀ μ x, (μ, x) ∉ 𝒢.bs → A μ x = 0) ∧ ∀ μ x, A μ x ∈ G.lieCSubmodule hG}
      add_mem' := fun {A B} hA hB => ⟨fun μ x hb => by
        show A μ x + B μ x = 0
        rw [hA.1 μ x hb, hB.1 μ x hb, add_zero], fun μ x => add_mem (hA.2 μ x) (hB.2 μ x)⟩
      zero_mem' := ⟨fun _ _ _ => rfl, fun _ _ => zero_mem _⟩
      smul_mem' := fun c A hA => ⟨fun μ x hb => by
        show c • A μ x = 0
        rw [hA.1 μ x hb, smul_zero], fun μ x => Submodule.smul_mem _ c (hA.2 μ x)⟩ }
  have hE : ∀ A, 𝒢.IsField g εf A → A ∈ E := fun A hA =>
    ⟨hA.supp, fun μ x => (GaugeGroup.mem_lieCSubmodule hG).2 (hA.lieC μ x)⟩
  let e : E ≃L[ℂ] (Fin (Module.finrank ℂ E) → ℂ) :=
    ContinuousLinearEquiv.ofFinrankEq (by rw [Module.finrank_fin_fun])
  let Φ : (Fin (Module.finrank ℂ E) → ℂ) →L[ℂ] 𝒢.Fld := E.subtypeL.comp (e.symm : _ →L[ℂ] E)
  have hΦ : ∀ A (hA : A ∈ E), Φ (e ⟨A, hA⟩) = A := fun A hA => by
    show ((e.symm (e ⟨A, hA⟩) : E) : 𝒢.Fld) = A
    rw [e.symm_apply_apply]
  have hO : IsOpen {z | g * ‖Φ z‖ < εf} := isOpen_lt (continuous_const.mul Φ.continuous.norm) continuous_const
  have hf := (h _ {z | g * ‖Φ z‖ < εf} hO Φ (fun z _ => Φ.analyticAt z) fun z hz =>
    ⟨(e.symm z).2.1, fun μ x => (GaugeGroup.mem_lieCSubmodule hG).1 ((e.symm z).2.2 μ x), hz⟩).continuousOn
  rw [continuousOn_iff_continuous_restrict] at hf ⊢
  have hc : Continuous fun A : {A | 𝒢.IsField g εf A} => (⟨e ⟨A.1, hE A.1 A.2⟩, by
      show g * ‖Φ (e ⟨A.1, hE A.1 A.2⟩)‖ < εf
      rw [hΦ]; exact A.2.small⟩ : {z | g * ‖Φ z‖ < εf}) :=
    (e.continuous.comp (continuous_subtype_val.subtype_mk _)).subtype_mk _
  refine (hf.comp hc).congr fun A => ?_
  exact congrArg f (hΦ A.1 (hE A.1 A.2))

/-- The pairs of (vi) with larger constants. -/
theorem StepGeometry.LayerRep.mono {hG : G.LieInput} {R₀ : SeqDom} {P₀ : DerivedConstants hG R₀.L} {ν : SettingNumbers}
    {κ mm aV0 aV1 B₃ εBF cloc : ℝ} {k n mM : ℕ} {𝒢 : StepGeometry hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM}
    {Y : Set 𝒢.Tr} {t t₁ n' γ₀ γ₁ : ℝ} {q U A' K ψ p} (h : 𝒢.LayerRep Y t n' γ₀ q U A' K ψ p) (ht : t ≤ t₁) (hγ : γ₀ ≤ γ₁) :
    𝒢.LayerRep Y t₁ n' γ₁ q U A' K ψ p :=
  { h with
    a := retainedBaseFieldBounds_mono h.a ht
    c_size := fun x hx => by
      obtain ⟨h1, h2, h3, h4, h5⟩ := h.c_size x hx
      exact ⟨fun μ ν hμ hP => (h1 μ ν hμ hP).trans hγ, h2.trans hγ, h3.trans hγ, h4.trans hγ, fun μ hI => (h5 μ hI).trans hγ⟩ }

include hR₀ hN hGc hconn hP₀ h28 hrM in
/-- **`prop:localised-action`.** -/
theorem localised_action (hsimple : SimpleLie hG) (hh : 1 ≤ hS R₀) (hPG : GridGood G hG hGc hconn (hS R₀) hh P₀) {rL : ℝ}
    (hLog : ∀ W : GLN, W ∈ G.carrier → ‖(W : Mat) - 1‖ ≤ rL → (1 / Complex.I : ℂ) • LogM (W : Mat) ∈ G.lie)
    (hrMG : rM ≤ rL / (16 * Lr (hS R₀))) {ā : ℝ} (hā : 0 < ā) (C : ℝ) : LocalisedActionStatement G hG R₀ P₀ rM ā C := by
  intro ρ hρ₆ hρC hρδ hρt hρs hPol βd hβ0 hβb Cot hCot
  have hβ1 : βd < 1 := hβb.trans_lt P₀.βb_lt_one
  have hL1 : (1 : ℝ) ≤ R₀.L := by exact_mod_cast R₀.Lpos
  have hL28 : (28 : ℝ) ≤ R₀.L := by exact_mod_cast hR₀
  have hL0 : (0 : ℝ) < R₀.L := zero_lt_one.trans_le hL1
  -- the numbers of the gauges of the boxes
  obtain ⟨mB, hBox⟩ := retained_landau_box_at_least R₀ G hG hGc hconn
  obtain ⟨RB, hRB⟩ : ∃ RB : ℕ, RB = 21 * R₀.L := ⟨_, rfl⟩
  have hBox := hBox mB RB le_rfl hRB.ge
  have hSize : 2 ≤ RB * R₀.L ^ mB :=
    (show 2 ≤ RB by omega).trans (Nat.le_mul_of_pos_right _ (pow_pos R₀.Lpos _))
  -- the clauses
  obtain ⟨aV0, aV1, B₃, εs, a₈, haV1, hB₃, hεs, ha₈, hbd, hSD, hFE, H⟩ := bg_claim G hG hGc hconn hN R₀ hR₀ P₀ hP₀ h28 rM hrM mB RB hsimple
    hρ₆ hρC hρδ hρt hρs hPol hβ0 hβb hβ1.le hLog hrMG hā C
  have H := H.and (bg_cont_claim G hG hGc hconn hN R₀ hR₀ P₀ hP₀ h28 rM hrM mB RB hsimple hρ₆ hρC hρδ hρt hρs hPol hβ0 hβb
    hβ1.le aV0 aV1 B₃ εs)
  have H := H.and (pair_claim G hG hGc hconn hN R₀ hR₀ P₀ hP₀ h28 rM hrM mB RB hsimple hρ₆ hρC hρδ hρt hρs hPol hβ0 hβb
    hβ1.le aV0 aV1 B₃ εs)
  have H := H.and (pair_cont_claim G hG hGc hconn hN R₀ hR₀ P₀ hP₀ h28 rM hrM mB RB hsimple hρ₆ hρC hρδ hρt hρs hPol hβ0 hβb
    hβ1.le aV0 aV1 B₃ εs)
  have H := H.and (pair_holo_claim G hG hGc hconn hN R₀ hR₀ P₀ hP₀ h28 rM hrM mB RB (ρ := ρ) aV0 aV1 B₃ εs)
  have H := H.and (pair_bg_claim G hG hGc hconn hN R₀ hR₀ P₀ hP₀ h28 rM hrM mB RB (ρ := ρ) aV0 aV1 B₃ εs)
  have H := H.and (grid_claim G hG hGc hconn hN R₀ hR₀ P₀ hP₀ h28 rM hrM mB RB (ρ := ρ) hh hPG hβ0 hβ1 aV0 aV1 B₃ εs)
  have H := H.and (layer_claim G hG hGc hconn hN R₀ hR₀ P₀ hP₀ h28 rM hrM mB RB hsimple hρ₆ hρC hρδ hρt hρs hPol hβ0 hβb
    hβ1.le hSize hBox aV0 aV1 B₃ εs (zero_le_one.trans hB₃))
  have H := H.and (layer_cont_claim G hG hGc hconn hN R₀ hR₀ P₀ hP₀ h28 rM hrM mB RB hsimple hρ₆ hρC hρδ hρt hρs hPol hβ0 hβb
    hβ1.le hSize hBox aV0 aV1 B₃ εs)
  obtain ⟨Cr, csr, hCr, hcsr, HR⟩ := step_background_rep G hG hGc hconn R₀ P₀ hP₀ hSize hBox
  obtain ⟨a₀, CE, δE, q₀, RW₀, ha₀, hCE, hδE, H⟩ := H
  refine ⟨a₀, CE, 2 * δE, 1, 1, aV0, aV1, B₃, εs, a₈, max RW₀ (32 * R₀.L + 1), ha₀, hCE, by linarith only [hδE],
    one_pos, one_pos, hB₃, haV1, hεs, ha₈, hbd, hSD, hFE, fun RW hRW => ?_⟩
  obtain ⟨cu, mlow, hcu, H⟩ := H RW ((le_max_left _ _).trans hRW)
  obtain ⟨F, mw₀, f1, f2, f3, f4, f5, f6, f7, HP⟩ := exists_stepPot G hG hGc hconn hN R₀ hR₀ P₀ hP₀ h28 rM hrM βd hβ0 hβ1
    hβb mB RB RW ((le_max_right _ _).trans hRW) cu hcu mlow
  obtain ⟨mwY, H⟩ := H F f1 f2 f3 f4 f5 f6 f7
  refine ⟨max mw₀ mwY, fun mw hmw => ?_⟩
  obtain ⟨B, c₁₂, C₁₉, C₁₇, c₀, R3, R5, hc₁₂, hC₁₉, hC₁₇, hc₀, hc₀1, hR35, HP⟩ := HP mw ((le_max_left _ _).trans hmw)
  obtain ⟨CS, crl₀, c₁₁, cdp, cs, cα, X, hcrl₀, hc₁₁, hcdp, hcs, hcα, H⟩ :=
    H mw ((le_max_right _ _).trans hmw) c₁₂ C₁₉ C₁₇ hc₁₂ hC₁₉ hC₁₇
  have hcrl : 0 < min crl₀ c₀ := lt_min hcrl₀ hc₀
  obtain ⟨c₁, X', _, hc₁, HP⟩ := HP CS (min crl₀ c₀) c₁₁ cdp a₀ cs cα hcrl (min_le_right _ _) hc₁₁ hcdp ha₀ hcs hcα
  have H := H ⟨F, mw, B, c₁₂, C₁₉, C₁₇, CS, cu, min crl₀ c₀, c₁₁, cdp, a₀, cs, cα⟩ rfl rfl rfl rfl rfl le_rfl ha₀ le_rfl
    le_rfl hcrl (min_le_left _ _) le_rfl le_rfl le_rfl le_rfl
  -- the numbers `δ₁` and `c'_loc = c''_loc`
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = max 1 (max X X') := ⟨_, rfl⟩
  have hT1 : 1 ≤ T := hT ▸ le_max_left _ _
  have hTX : X ≤ T := hT ▸ (le_max_left _ _).trans (le_max_right _ _)
  have hTX' : X' ≤ T := hT ▸ (le_max_right _ _).trans (le_max_right _ _)
  have hT0 : 0 < T := zero_lt_one.trans_le hT1
  have ev : ∀ X t : ℝ, 0 < t → ∀ᶠ c in 𝓝[>] (0 : ℝ), X * c ≤ t := fun X t ht =>
    ((show Continuous fun c : ℝ => X * c by fun_prop).continuousAt.eventually_lt (x₀ := 0) continuousAt_const
      (by simpa using ht)).filter_mono nhdsWithin_le_nhds |>.mono fun _ h => h.le
  obtain ⟨cl, l1, l2, l3, l4, l5, hcl⟩ := ((ev 2 c₁ hc₁).and ((ev 4 1 one_pos).and ((ev Cot 1 one_pos).and
    ((ev Cr 1 one_pos).and ((ev 1 csr hcsr).and self_mem_nhdsWithin))))).exists
  have hcl : 0 < cl := hcl
  -- `c'_loc` is smaller than `c''_loc` by the factor of the background in (vi)
  obtain ⟨dl, hdl⟩ : ∃ d : ℝ, d = 2 * (1 + (R₀.L : ℝ) ^ (3 : ℕ)) := ⟨_, rfl⟩
  have hdl1 : 1 ≤ dl := by have : 0 < (R₀.L : ℝ) ^ (3 : ℕ) := by positivity
                           rw [hdl]; linarith only [this]
  have hdl0 : 0 < dl := zero_lt_one.trans_le hdl1
  refine ⟨min (F.δ / 2) (1 / T), min crl₀ c₀, min 1 F.cE, cl / dl, cl, lt_min (half_pos F.δ_pos) (by positivity), hcrl,
    lt_min one_pos F.cE_pos, div_pos hcl hdl0, hcl, fun ν n1 nL n2 n3 nδ nϱ => ⟨q₀, fun κ hκ mm hmm0 hmm => ?_⟩⟩
  obtain ⟨C₀, H⟩ := H κ hκ mm hmm0 hmm
  refine ⟨max C₀ 1, lt_max_of_lt_right one_pos, fun mM hM cΓ γ hcΓ hcΓ0 hγ hγle cloc csq cly ecl esq ecy => ?_⟩
  have hκ15 : (2 : ℝ) ^ (15 : ℕ) ≤ κ := hκ
  have hγle : γ ≤ min crl₀ c₀ * Real.exp (-(128 * (2 ^ (10 : ℕ) * κ))) := by rwa [neg_mul] at hγle
  -- the block size
  have hcond := ν.block.locCondition_of_le (κ := κ) (M := (R₀.L : ℝ) ^ mM) (by linarith only [hδE] : 0 < 2 * δE) hmm0 hCE.le
    (by exact_mod_cast hM)
  have hexp : CE * Real.exp (-(δE * (R₀.L : ℝ) ^ mM)) ≤ mm := by
    have h := hcond.2
    rwa [show -(2 * δE / 2) * (R₀.L : ℝ) ^ mM = -(δE * (R₀.L : ℝ) ^ mM) by ring] at h
  obtain ⟨-, -, -, hδM⟩ := BlockSizeData.Condition.mono ν.block (ν.block.Mstar_condition _) hcond.1
  have hδM := (le_max_left _ _).trans hδM
  obtain ⟨M, hMe⟩ : ∃ M : ℝ, M = (R₀.L : ℝ) ^ mM := ⟨_, rfl⟩
  rw [← hMe] at hδM hexp ecl esq ecy
  obtain ⟨csp, ecs⟩ : ∃ c : ℝ, c = cl * min γ cΓ / M ^ (2 : ℕ) := ⟨_, rfl⟩
  have hM1 : 1 ≤ M := hMe ▸ one_le_pow₀ hL1
  have hM0 : 0 < M := zero_lt_one.trans_le hM1
  have hFM : 2 ^ (14 : ℕ) * (2 ^ (10 : ℕ) * κ + 1 / 2) ≤ F.δ * M := by
    have h1 := mul_le_mul_of_nonneg_right (nδ.trans (min_le_left _ _)) hM0.le
    norm_num at hδM hκ15 ⊢
    linarith only [h1, hδM, hκ15]
  have hTM : T ≤ M := by
    have h1 := mul_le_mul_of_nonneg_right (nδ.trans (min_le_right _ _)) hM0.le
    have h2 : 1 ≤ 1 / T * M := by
      norm_num at hδM hκ15 h1 ⊢
      linarith only [h1, hδM, hκ15]
    rwa [one_div, inv_mul_eq_div, one_le_div hT0] at h2
  -- the sizes of the radii
  have hcΓ1 := hcΓ0.trans (min_le_left _ _)
  have hcΓE := hcΓ0.trans (min_le_right _ _)
  have hγ1 : γ ≤ 1 := by
    refine hγle.trans ((mul_le_of_le_one_right hcrl.le (Real.exp_le_one_iff.2 ?_)).trans ((min_le_right _ _).trans hc₀1))
    linarith only [hκ15]
  have ha0 : 0 < min γ cΓ := lt_min hγ hcΓ
  have hb0 : 0 < min mm (min γ cΓ) := lt_min hmm0 ha0
  have ha1 : min γ cΓ ≤ 1 := (min_le_left _ _).trans hγ1
  have hba : min mm (min γ cΓ) ≤ min γ cΓ := min_le_right _ _
  have hbm : min mm (min γ cΓ) ≤ mm := min_le_left _ _
  have hMcy : M * (M * cly) = cl * min mm (min γ cΓ) := by rw [ecy]; field_simp
  have hMcs : M * (M * csp) = cl * min γ cΓ := by rw [ecs]; field_simp
  have hcly : cly = dl * cloc := by rw [ecl, ecy]; field_simp
  have hsq : csq ≤ csp := by
    have h1 : csp = dl * csq := by rw [esq, ecs]; field_simp
    have h2 : 0 < csq := by rw [esq]; have := div_pos hcl hdl0; positivity
    rw [h1]; exact le_mul_of_one_le_left h2.le hdl1
  have hcl0 : 0 < cloc := by rw [ecl]; have := div_pos hcl hdl0; positivity
  have hcle : cloc ≤ cly := hcly ▸ le_mul_of_one_le_left hcl0.le hdl1
  have hcy0 : 0 < cly := hcl0.trans_le hcle
  have hcs0 : 0 < csp := by rw [ecs]; positivity
  have hMcy' : M * cly ≤ cl * min mm (min γ cΓ) := (le_mul_of_one_le_left (by positivity) hM1).trans hMcy.le
  have hMcl' : M * cloc ≤ cl * min mm (min γ cΓ) := (mul_le_mul_of_nonneg_left hcle hM0.le).trans hMcy'
  have hMcs' : M * csp ≤ cl * min γ cΓ := (le_mul_of_one_le_left (by positivity) hM1).trans hMcs.le
  have hclM : cloc ≤ M * cloc := le_mul_of_one_le_left hcl0.le hM1
  have hcyM : cly ≤ M * cly := le_mul_of_one_le_left hcy0.le hM1
  have hcysp : cly ≤ csp := by
    rw [ecy, ecs]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hba hcl.le) (by positivity)
  have hcymm : M * cly ≤ mm / 4 := by
    have h1 := mul_le_mul_of_nonneg_left hbm hcl.le
    have h2 := mul_le_mul_of_nonneg_right l2 hmm0.le
    linarith only [hMcy', h1, h2]
  have hCotcl : ∀ C : ℝ, 0 < C → C * cl ≤ 1 → C * cloc ≤ mm := fun C hC h => by
    have h1 := mul_le_mul_of_nonneg_left (hclM.trans (hMcl'.trans (mul_le_mul_of_nonneg_left hbm hcl.le))) hC.le
    have h2 := mul_le_mul_of_nonneg_right h hmm0.le
    linarith only [h1, h2]
  refine ⟨hCotcl Cot hCot l3, ?_⟩
  have hκ2 : (2 : ℝ) ≤ κ := le_trans (by norm_num) hκ15
  obtain ⟨εf₀, hεf₀, H⟩ := H q₀ le_rfl (max C₀ 1) (le_max_left _ _) mM (hMe ▸ hexp) (hMe ▸ hTX.trans hTM)
    (R3 (2 ^ (10 : ℕ) * κ + 1 / 2)) (R5 (2 ^ (10 : ℕ) * κ + 1 / 2)) γ (hR35 _).1 (hR35 _).2 hγ hγle
  refine ⟨εf₀, hεf₀, fun α₀ α₁ E₀ hα₀ hα₁ hmin _ hE₀ k n => ?_⟩
  have hE0 : 0 ≤ E₀ := zero_le_one.trans hE₀
  have hm₀ : mm ≤ α₀ := hmin ▸ min_le_left _ _
  have hm₁ : mm ≤ α₁ := hmin ▸ min_le_right _ _
  obtain ⟨αt₀, eαt₀⟩ : ∃ x, x = topα₀ R₀.L M α₀ α₁ csp 1 := ⟨_, rfl⟩
  obtain ⟨αt₁, eαt₁⟩ : ∃ x, x = topα₁ R₀.L α₁ csp := ⟨_, rfl⟩
  have hαt₀ : 0 < αt₀ := eαt₀ ▸ topα₀_pos hL0 hM0 hα₀ hα₁ hcs0 one_pos
  have hαt₁ : 0 < αt₁ := eαt₁ ▸ topα₁_pos hL0 hα₁ hcs0
  have hts₀ : αt₀ ≤ csp := eαt₀ ▸ min_le_left _ _
  have hts₁ : αt₁ ≤ csp := eαt₁ ▸ min_le_left _ _
  have hsix : 6 * αt₀ ≤ R₀.L * α₀ := by
    have h : αt₀ ≤ R₀.L * α₀ / 6 := eαt₀ ▸ (min_le_right _ _).trans (min_le_left _ _)
    linarith only [h]
  have htwo : 2 * αt₁ ≤ R₀.L * α₁ := by
    have h : αt₁ ≤ R₀.L * α₁ / 2 := eαt₁ ▸ min_le_right _ _
    linarith only [h]
  have hcyα₀ : cly ≤ αt₀ := by
    rw [eαt₀]
    refine le_min hcysp (le_min ?_ ?_)
    · have h := mul_le_mul hL28 hm₀ hmm0.le hL0.le
      linarith only [h, hcyM, hcymm, hmm0]
    · rw [le_div_iff₀ (by positivity)]
      linarith only [hcymm, hm₁]
  have hcyα₁ : cly ≤ αt₁ := by
    rw [eαt₁]
    refine le_min hcysp ?_
    have h := mul_le_mul hL28 hm₁ hmm0.le hL0.le
    linarith only [h, hcyM, hcymm, hmm0]
  have hclα₁ : cloc ≤ αt₁ := hcle.trans hcyα₁
  have hBt : ∀ 𝒢 : StepGeometry hG R₀ P₀ ν κ mm aV0 aV1 B₃ εs cloc k n mM, 1 ≤ topBr 𝒢.Q.Br csp αt₀ := fun 𝒢 =>
    one_le_topBr 𝒢.Q.one_le_Br hαt₀ hts₀
  have hBl : ∀ 𝒢 : StepGeometry hG R₀ P₀ ν κ mm aV0 aV1 B₃ εs cloc k n mM, topBr 𝒢.Q.Br csp αt₀ ≤ 𝒢.Q.Br := fun 𝒢 =>
    topBr_le hαt₀
  have hc₁l : cl ≤ c₁ := by linarith only [l1, hcl]
  -- the objects of the step at every setting
  obtain ⟨D, hD⟩ : ∃ D : ∀ 𝒢 : StepGeometry hG R₀ P₀ ν κ mm aV0 aV1 B₃ εs cloc k n mM,
      StepPot G hG hGc hconn hN R₀ hR₀ P₀ hP₀ h28 rM hrM mB RB
        ⟨F, mw, B, c₁₂, C₁₉, C₁₇, CS, cu, min crl₀ c₀, c₁₁, cdp, a₀, cs, cα⟩ (𝒢.withBr (topBr 𝒢.Q.Br csp αt₀) (hBt 𝒢))
        (R3 (2 ^ (10 : ℕ) * κ + 1 / 2)) (R5 (2 ^ (10 : ℕ) * κ + 1 / 2)) γ cΓ cly αt₀ αt₁ α₀ α₁,
      -- the gauges and the charts are the same for all backgrounds
      ∀ 𝒢 D₁ hD₁, (D (𝒢.withBg D₁ hD₁)).gp = (D 𝒢).gp ∧ (D (𝒢.withBg D₁ hD₁)).O.cZ = (D 𝒢).O.cZ := by
    have k1 : (R₀.L : ℝ) ^ mM * cloc ≤ c₁ * min mm (min γ cΓ) := by
      rw [← hMe]; exact hMcl'.trans (mul_le_mul_of_nonneg_right hc₁l hb0.le)
    have k2 : (R₀.L : ℝ) ^ mM * cly ≤ c₁ * min mm (min γ cΓ) := by
      rw [← hMe]; exact hMcy'.trans (mul_le_mul_of_nonneg_right hc₁l hb0.le)
    have k3 : ∀ 𝒢 : StepGeometry hG R₀ P₀ ν κ mm aV0 aV1 B₃ εs cloc k n mM, (R₀.L : ℝ) ^ mM * (topBr 𝒢.Q.Br csp αt₀ * αt₀ + αt₁) ≤ c₁ * min γ cΓ := fun 𝒢 => by
      rw [← hMe]
      have h1 : topBr 𝒢.Q.Br csp αt₀ * αt₀ + αt₁ ≤ 2 * csp := by
        have h2 : topBr 𝒢.Q.Br csp αt₀ * αt₀ ≤ csp := (topBr_mul hαt₀).trans_le (min_le_left _ _)
        linarith only [h2, hts₁]
      have h3 := mul_le_mul_of_nonneg_left h1 hM0.le
      have h4 := mul_le_mul_of_nonneg_right l1 ha0.le
      linarith only [h3, h4, hMcs']
    have HP' := fun 𝒢 : StepGeometry hG R₀ P₀ ν κ mm aV0 aV1 B₃ εs cloc k n mM => HP (𝒢.withBr (topBr 𝒢.Q.Br csp αt₀) (hBt 𝒢)) γ cΓ cly αt₀ αt₁ α₀ α₁ n1 n2 n3 nϱ hκ2
      (hMe ▸ hTX'.trans hTM) (hMe ▸ hFM) hmm hα₀ hα₁ hmin hγ hγle hcΓ hcΓ1 hcΓE hcl0 k1 hclα₁ hcy0 k2
      hcyα₀ hcyα₁ hsix htwo (k3 𝒢)
    have hs := fun 𝒢 : StepGeometry hG R₀ P₀ ν κ mm aV0 aV1 B₃ εs cloc k n mM => ((HP' 𝒢).2 (HP' 𝒢).1.choose (HP' 𝒢).1.choose_spec).choose_spec
    exact ⟨fun 𝒢 => ((HP' 𝒢).2 (HP' 𝒢).1.choose (HP' 𝒢).1.choose_spec).choose, fun 𝒢 D₁ hD₁ =>
      ⟨(hs (𝒢.withBg D₁ hD₁)).1.trans (hs 𝒢).1.symm, (hs (𝒢.withBg D₁ hD₁)).2.trans (hs 𝒢).2.symm⟩⟩
  have H := fun (εf : ℝ) (hεf : 0 < εf) (hεfle : εf ≤ εf₀) (𝒢 : StepGeometry hG R₀ P₀ ν κ mm aV0 aV1 B₃ εs cloc k n mM) =>
    H εf hεf hεfle E₀ hE₀ ν cloc k n (𝒢.withBr (topBr 𝒢.Q.Br csp αt₀) (hBt 𝒢)) cΓ cly αt₀ αt₁ α₀ α₁ (D 𝒢)
  -- a representative of (ii) is one at the radii `α*₀`, `α*₁` in the setting with `B*`
  have hT : ∀ (𝒢 : StepGeometry hG R₀ P₀ ν κ mm aV0 aV1 B₃ εs cloc k n mM) {Br : ℝ} {hBr : 1 ≤ Br}, Br ≤ 𝒢.Q.Br →
      ∀ {α₀' α₁' : ℝ}, LocRadii R₀.L ((R₀.L : ℝ) ^ mM) Br α₀ α₁ csq 1 α₀' α₁' → ∀ {Z : Set 𝒢.Tr} {q U A' K ψ p},
      𝒢.StepRep Br hBr Z α₀' α₁' q U A' K ψ p →
      (𝒢.withBr (topBr 𝒢.Q.Br csp αt₀) (hBt 𝒢)).StepRep (topBr 𝒢.Q.Br csp αt₀) (hBt 𝒢) Z αt₀ αt₁ q U A' K ψ p := by
    intro 𝒢 Br hBr hle α₀' α₁' hr Z q U A' K ψ p h
    have hr : LocRadii R₀.L ((R₀.L : ℝ) ^ mM) Br α₀ α₁ csp 1 α₀' α₁' := { hr with sum := hr.sum.trans hsq }
    obtain ⟨t1, t2, t3⟩ := hr.top_le (hMe ▸ hM0) one_pos hBr hle
    rw [← hMe, ← eαt₀] at t1 t3
    exact h.withBr_mono t1 (eαt₁ ▸ t2) t3
  refine ⟨fun 𝒢 𝒞 Y => ((D 𝒢).Vb (𝒞.withBr _ (hBt 𝒢) (hBl 𝒢)) hE0 Y).ofBr,
    fun 𝒢 𝒞 Y r => ((D 𝒢).Vp (𝒞.withBr _ (hBt 𝒢) (hBl 𝒢)) hE0 Y r).ofBr,
    fun 𝒢 𝒞 Y r => ((D 𝒢).Vl (𝒞.withBr _ (hBt 𝒢) (hBl 𝒢)) hE0 Y r).ofBr, fun εf hεf hεfle 𝒢 => ?_⟩
  have H := H εf hεf hεfle
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩ := H 𝒢
  have hS := (D 𝒢).step.sizes
  have hL3 : (0 : ℝ) < (𝒢.S.L : ℝ) ^ (3 : ℕ) := pow_pos (by exact_mod_cast 𝒢.S.Lpos) _
  have hβε : 0 ≤ B₃ * 𝒢.D.ε₁ := mul_nonneg (zero_le_one.trans hB₃) 𝒢.D.ε₁_nonneg
  have hlt : (1 + (𝒢.S.L : ℝ) ^ (3 : ℕ)) * (B₃ * 𝒢.D.ε₁) ≤ cly / 2 := by
    have h := mul_le_mul_of_nonneg_left 𝒢.small (by positivity : 0 ≤ 1 + (𝒢.S.L : ℝ) ^ (3 : ℕ))
    refine h.trans (le_of_eq ?_)
    rw [hcly, hdl, 𝒢.L_eq]; ring
  have hlt' : (1 + (𝒢.S.L : ℝ) ^ (3 : ℕ)) * (B₃ * 𝒢.D.ε₁) < cly := hlt.trans_lt (half_lt_self hcy0)
  refine ⟨fun 𝒞 hargs => ⟨identityAt_ofBr (h1 (𝒞.withBr _ (hBt 𝒢) (hBl 𝒢)) hE0 hargs).1, fun Y hY => ?_, fun Y hY A hA => ?_⟩, fun {Pm} _ 𝒞 hC h₀ A hA => ⟨?_, ?_, ?_⟩,
    fun 𝒞 Br hBr hle α₀' α₁' hr Z hZ Y hY => ⟨?_, ?_, ?_⟩, fun _ 𝒞 t n' γ₀' ht hn' hγ' hs Y hY => ⟨?_, ?_⟩,
    fun _ Y hY => ⟨fun hε n' hn' => ?_, fun 𝒞 A hA => ?_⟩, fun j hj1 hj X _ hX Br hBr α₀' α₁' h h' => ?_,
    ⟨fun 𝒞 𝒞' hg => ⟨fun Y => (D 𝒢).Vb_Qf (𝒞 := 𝒞.withBr _ (hBt 𝒢) (hBl 𝒢)) (𝒞' := 𝒞'.withBr _ (hBt 𝒢) (hBl 𝒢)) hE0 hg Y, fun hdom Y r =>
      (D 𝒢).Vl_Qf (𝒞 := 𝒞.withBr _ (hBt 𝒢) (hBl 𝒢)) (𝒞' := 𝒞'.withBr _ (hBt 𝒢) (hBl 𝒢)) hE0 hg (fun j => congrArg (·.withBr (hBt 𝒢) (hBl 𝒢)) (hdom j)) Y r⟩, ?_, ?_⟩⟩
  · -- the potential at the background is the one of the layers, which is holomorphic in the field
    obtain ⟨h8a, h8b⟩ := h8 (𝒞.withBr _ (hBt 𝒢) (hBl 𝒢)) hE0 Y hY
    refine ContinuousOn.congr ?_ fun A hA => (h8b hlt' A (isRealField_withBr hA)).symm
    have hcy6 : 0 < cly / 6 := by positivity
    have hrep0 : 𝒢.LayerRep Y (B₃ * 𝒢.D.ε₁) (cly / 6) ((𝒢.S.L : ℝ) ^ (3 : ℕ) * (B₃ * 𝒢.D.ε₁)) (𝒢.bg (tilde 𝒢.S 𝒢.side Y))
        (restrictSupport 𝒢.S (fineSet 𝒢.S (tilde 𝒢.S 𝒢.side Y)) 𝒢.D.U) 0 0 0 (current (aC 𝒢.S) hG 𝒢.D.U) :=
      layer_rep_bg G hG R₀ P₀ (𝒢 := 𝒢) hGc hconn (D 𝒢).reg0
        ((show 2 ≤ 2 * 𝒢.S.L by have := 𝒢.S.Lpos; omega).trans hS.RM2) hβε Y hcy6
    have hrep := hrep0.mono G (le_add_of_nonneg_right hcy6.le) (le_add_of_nonneg_right (a := (𝒢.S.L : ℝ) ^ (3 : ℕ) * (B₃ * 𝒢.D.ε₁)) hcy6.le)
    have h8c := (h8a (B₃ * 𝒢.D.ε₁ + cly / 6) (cly / 6) ((𝒢.S.L : ℝ) ^ (3 : ℕ) * (B₃ * 𝒢.D.ε₁) + cly / 6) (by positivity) hcy6
      (by positivity) (by linarith only [hlt])).2
    have hres : restrictPairTo 𝒢.S (tilde 𝒢.S 𝒢.side Y) Y (𝒢.bg (tilde 𝒢.S 𝒢.side Y)) = 𝒢.bg Y :=
      restrictPairTo_currentPair hG Set.subset_union_left 𝒢.D.U
    refine (continuousOn_of_holo G 𝒢 (g := 𝒞.g) (εf := εf) _ fun m O hO A hA hz => ?_).mono fun A hA => hA.1
    have h := h8c m O hO _ (fun _ => 𝒢.bg (tilde 𝒢.S 𝒢.side Y)) (fun _ => 0) (fun _ => 0) (fun _ => 0)
      (fun _ => current (aC 𝒢.S) hG 𝒢.D.U) A analyticOnNhd_const analyticOnNhd_const analyticOnNhd_const analyticOnNhd_const hA (fun _ _ => hargs.pair subset_union_left)
      fun z hzO => ⟨layerRep_withBr hrep, isField_withBr (hz z hzO)⟩
    have e : (fun z => ((D 𝒢).Vl (𝒞.withBr _ (hBt 𝒢) (hBl 𝒢)) hE0 Y
        (restrictPairTo 𝒢.S (tilde 𝒢.S 𝒢.side Y) Y (𝒢.bg (tilde 𝒢.S 𝒢.side Y)))).V (A z)) =
        fun z => ((D 𝒢).Vl (𝒞.withBr _ (hBt 𝒢) (hBl 𝒢)) hE0 Y (𝒢.bg Y)).V (A z) := funext fun z =>
      congrArg (fun q : PairOn (N := N) 𝒢.S Y => ((D 𝒢).Vl (𝒞.withBr _ (hBt 𝒢) (hBl 𝒢)) hE0 Y q).V (A z)) hres
    exact (congrArg (fun F => AnalyticOnNhd ℂ F O) e).mp h
  · have h := (h1 (𝒞.withBr _ (hBt 𝒢) (hBl 𝒢)) hE0 hargs).2 Y hY A (isRealField_withBr hA)
    exact ⟨h.1.ofBr, fun A' hA' hAA => h.2 A' (isRealField_withBr hA') hAA⟩
  · exact fun hargs Y hY => h2 (fun p => (𝒞 p).withBr _ (hBt 𝒢) (hBl 𝒢)) hE0 (cont_withBr (hBl 𝒢) hC) hargs h₀ A hA.1.small Y hY
  · exact fun Br hBr hle α₀' α₁' hr Z hZ Y hY q' U A' K ψ p hrep ha h' h'' =>
      h4 (fun p => (𝒞 p).withBr _ (hBt 𝒢) (hBl 𝒢)) hE0 (cont_withBr (hBl 𝒢) hC) h₀ A (isField_withBr hA.1) Z hZ Y hY q' U A' K ψ p (hT 𝒢 hle hr hrep) ha |>.1 h' h''
  · exact fun _ t n' γ₀' ht hn' hγ' hs Y hY q' U A' K ψ p hr ha h' h'' =>
      h9 (fun p => (𝒞 p).withBr _ (hBt 𝒢) (hBl 𝒢)) hE0 (cont_withBr (hBl 𝒢) hC) h₀ A (isField_withBr hA.1) t n' γ₀' ht hn' hγ' hs Y hY q' U A' K ψ p
        (layerRep_withBr hr) ha h' h''
  · intro q' U A' K ψ p hrep ha A hA
    have h := h3 (𝒞.withBr _ (hBt 𝒢) (hBl 𝒢)) hE0 Z hZ Y hY q' U A' K ψ p (hT 𝒢 hle hr hrep) ha
    obtain ⟨p1, p2, p3⟩ := h A (isField_withBr hA)
    refine ⟨p1.ofBr, fun A₁ hA₁ hAA => p2 A₁ (isField_withBr hA₁) hAA, fun hinv w hw _ => p3 (hinv.imp (fun h j => (h j).withBr (hBt 𝒢) (hBl 𝒢)) id) w hw, ?_⟩
    intro 𝒢' 𝒞' hg hβ hBr' τ Z' Y' hσ hZ' hY' hτZ hτY hTc q'' hq hargs' A'' hA'' hAA
    obtain ⟨⟨⟨⟨⟨⟨⟨-, h3'⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := H 𝒢'
    exact h7 _ (D 𝒢') (𝒞.withBr _ (hBt 𝒢) (hBl 𝒢)) (𝒞'.withBr _ (hBt 𝒢') (hBl 𝒢')) hE0
      hg hβ
      (congrArg (fun x => topBr x csp αt₀) hBr') hZ hZ' hY hY' τ hτZ hτY (termsCorr_withBr (hBl 𝒢) (hBl 𝒢') hTc) hσ hq
      (hT 𝒢 hle hr hrep) ha hargs' (fun A A₁ hA hA₁ hAA => ((h A hA).2.1 A₁ hA₁ hAA).1)
      (fun U₁ A₁' K₁ ψ₁ p₁ hr₁ ha₁ A A₁ hA hA₁ hAA =>
        ((h3' (𝒞'.withBr _ (hBt 𝒢') (hBl 𝒢')) hE0 Z' hZ' Y' hY' q'' U₁ A₁' K₁ ψ₁ p₁ hr₁
          ha₁ A hA).2.1 A₁ hA₁ hAA).1)
      (isField_withBr hA) (isField_withBr hA'') hAA
  · exact fun m O hO U q' A' K ψ p A a1 a2 a3 a4 a5 ha hz => h5 _ hE0 Z hZ Y hY m O hO U q' A' K ψ p A a1 a2 a3 a4 a5 ha
      fun z hzO => ⟨hT 𝒢 hle hr (hz z hzO).1, isField_withBr (hz z hzO).2⟩
  · exact fun U K ψ p hrep ha A hA => h6 (𝒞.withBr _ (hBt 𝒢) (hBl 𝒢)) hE0 Z hZ Y hY U K ψ p (hT 𝒢 hle hr hrep) ha A (isRealField_withBr hA)
  · intro q' U A' K ψ p hr ha A hA
    have h := ((h8 (𝒞.withBr _ (hBt 𝒢) (hBl 𝒢)) hE0 Y hY).1 t n' γ₀' ht hn' hγ' hs).1 q' U A' K ψ p (layerRep_withBr hr) ha A
      (isField_withBr hA)
    exact ⟨h.1.ofBr, fun hinv w hw _ => h.2.1 (hinv.imp (fun h j => (h j).withBr (hBt 𝒢) (hBl 𝒢)) id) w hw,
      fun w hw hinv q'' U₂ A₂ K₂ ψ₂ p₂ hr₂ hag => h.2.2 w hw (hinv.imp (fun h j => (h j).withBr (hBt 𝒢) (hBl 𝒢)) id) q'' U₂ A₂ K₂ ψ₂
        p₂ (layerRep_withBr hr₂) hag⟩
  · exact fun m O hO U q' A' K ψ p A a1 a2 a3 a4 a5 ha hz =>
      ((h8 (𝒞.withBr _ (hBt 𝒢) (hBl 𝒢)) hE0 Y hY).1 t n' γ₀' ht hn' hγ' hs).2 m O hO U q' A' K ψ p A a1 a2 a3 a4 a5 ha
        fun z hzO => ⟨layerRep_withBr (hz z hzO).1, isField_withBr (hz z hzO).2⟩
  · exact layer_rep_bg G hG R₀ P₀ (𝒢 := 𝒢) hGc hconn (D 𝒢).reg0 ((show 2 ≤ 2 * 𝒢.S.L by have := 𝒢.S.Lpos; omega).trans hS.RM2)
      (mul_nonneg (zero_le_one.trans hB₃) hε.le) Y hn'
  · exact (h8 (𝒞.withBr _ (hBt 𝒢) (hBl 𝒢)) hE0 Y hY).2 hlt' A (isRealField_withBr hA)
  · refine HR 𝒢 (D 𝒢).hj (D 𝒢).step.M_ge (D 𝒢).step.ϱ_le hS.RM2 hS.m₁_le hS.R₁_le (D 𝒢).reg0 hcl0 ?_
      (hCotcl Cr (zero_lt_one.trans_le hCr) l4) j hj1 hj X hX Br hBr α₀' α₁' h h'
    rw [𝒢.pow_eq, ← hMe]
    have h2 := mul_le_of_le_one_right hcl.le (hba.trans ha1)
    linarith only [hMcl', h2, l5]
  · -- the linearity in the old terms, at the families in the discrete topology
    intro ι _ c 𝒞 hc hg hdom hE hβ
    have hQ := fun i i' Y r => (D 𝒢).Vp_Qf (𝒞 := (𝒞 i').withBr _ (hBt 𝒢) (hBl 𝒢)) (𝒞' := (𝒞 i).withBr _ (hBt 𝒢) (hBl 𝒢)) hE0 (hg i i')
      (fun j => congrArg (·.withBr (hBt 𝒢) (hBl 𝒢)) (hdom i i' j)) Y r
    refine ⟨fun i i' Y r => (hQ i i' Y r).1, fun Br hBr hle α₀' α₁' hr Z hZ Y hY q' U A' K ψ p hrep ha A hA => ?_⟩
    rcases isEmpty_or_nonempty ι with hι | ⟨⟨i₀⟩⟩
    · exact ⟨Finset.sum_of_isEmpty _, Finset.sum_of_isEmpty _⟩
    letI : TopologicalSpace ι := ⊥
    haveI : DiscreteTopology ι := ⟨rfl⟩
    have hC : Couplings.Cont 𝒢 𝒞 := ⟨continuous_of_discreteTopology, fun _ _ _ => continuous_of_discreteTopology,
      fun _ _ _ _ _ _ _ _ _ _ _ => continuous_of_discreteTopology, hdom⟩
    have hV := (h4 (fun p => (𝒞 p).withBr _ (hBt 𝒢) (hBl 𝒢)) hE0 (cont_withBr (hBl 𝒢) hC) i₀ A (isField_withBr (hA i₀)) Z hZ Y hY q' U A' K ψ p
      (hT 𝒢 hle hr hrep) ha).2 Finset.univ c (fun x _ => hg x i₀) hc hE hβ
    refine ⟨hV, ?_⟩
    -- `𝐕'' = 𝐕 − (𝐕 − 𝐕'')`, and the second part is the same for all the families
    obtain ⟨w, hw⟩ : ∃ w : ℂ, ∀ i, ((D 𝒢).Vp ((𝒞 i).withBr _ (hBt 𝒢) (hBl 𝒢)) hE0 Y (restrictPairTo 𝒢.S Z Y q')).V'' A =
        ((D 𝒢).Vp ((𝒞 i).withBr _ (hBt 𝒢) (hBl 𝒢)) hE0 Y (restrictPairTo 𝒢.S Z Y q')).V A - w :=
      ⟨_, fun i => (sub_sub_cancel _ _).symm.trans (congrArg (_ - ·) ((hQ i i₀ Y (restrictPairTo 𝒢.S Z Y q')).2 A))⟩
    refine (Finset.sum_congr rfl fun i _ => (congrArg (c i * ·) (hw i)).trans (mul_sub _ _ _)).trans ?_
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hc, zero_mul, sub_zero]
    exact hV
  · exact fun D₁ hD₁ 𝒞 Y r A => (D 𝒢).Vl_withBg (𝒞.withBr _ (hBt 𝒢) (hBl 𝒢)) hE0 D₁ hD₁ (D (𝒢.withBg D₁ hD₁)) (hD 𝒢 D₁ hD₁).1 (hD 𝒢 D₁ hD₁).2 Y r A

end RetainedUnit
end CoreLean

end
