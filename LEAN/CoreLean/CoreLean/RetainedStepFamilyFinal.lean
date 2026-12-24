module

public import CoreLean.RetainedStepFamily
public import CoreLean.RetainedStraddlingRegularity
public import CoreLean.RetainedRegionalRegularAverages

@[expose] public section

/-! # The case of a step of `thm:fluctuation-coordinates` (J7.5 of `SECTION10_PLAN.md`)

The family of settings of a step: for `W` in a Borel set `𝒲` of gauge fields on `𝖼(𝒪)`, the setting of the coordinates
at the averages `V^{(n)}_W` of the minimiser for the data with `W` on the layer `Γ_{n+1}`. -/

namespace CoreLean
namespace RetainedUnit

open Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge RetainedVariational WalkLocal
open RelativeAverage AverageHolo MultiscaleAverages
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ}
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ
local notation "Level[" S "," j "]" => Site (MultiscaleAverages.nn (hS S) (SeqDom.mT S) (SeqDom.k S) j)

open Classical in
/-- `𝖼(𝒪)` as a finite set. -/
def cF (S : SeqDom) (n : ℕ) : Finset (Fin 4 × Level[S,n + 1]) := Finset.univ.filter fun c => c ∈ cO S n

open Classical in
/-- `𝖻(𝒪)` as a finite set. -/
def bF (S : SeqDom) (n : ℕ) : Finset (Fin 4 × Level[S,n]) := Finset.univ.filter fun b => b ∈ bO S n

theorem mem_cF {S : SeqDom} {n : ℕ} {c : Fin 4 × Level[S,n + 1]} : c ∈ cF S n ↔ c ∈ cO S n := by
  classical simp [cF]

theorem mem_bF {S : SeqDom} {n : ℕ} {b : Fin 4 × Level[S,n]} : b ∈ bF S n ↔ b ∈ bO S n := by
  classical simp [bF]

/-- A field on `𝖼(𝒪)` with values in `G`, as a field on the bonds of `𝖼(𝒪)` with values in the invertible matrices. -/
def conv {G : GaugeGroup N} (S : SeqDom) (n : ℕ) (w : ↥(cF S n) → G.carrier) : {c // c ∈ cO S n} → GLN :=
  fun c => (w ⟨c.1, mem_cF.2 c.2⟩ : GLN)

theorem conv_injective {G : GaugeGroup N} (S : SeqDom) (n : ℕ) : Function.Injective (conv (G := G) S n) := by
  intro w w' h
  funext c
  have := congrFun h ⟨c.1, mem_cF.1 c.2⟩
  exact Subtype.ext this

theorem continuous_conv {G : GaugeGroup N} (S : SeqDom) (n : ℕ) : Continuous (conv (G := G) S n) := by
  refine continuous_pi fun c => ?_
  exact continuous_subtype_val.comp (continuous_apply _)

/-- The data of a step on a reblocked sequence are data of a step on the sequence itself. -/
def StepData.ofReblock {G : GaugeGroup N} [NeZero N] (hG : G.LieInput) (S : SeqDom) (m : ℕ) (hm : m ≤ S.mM)
    {aV0 aV1 B₃ εBF : ℝ} (D : StepData hG (retainedBaseReblock S m hm (retained_base_cells hm)) aV0 aV1 B₃ εBF) :
    StepData hG S aV0 aV1 B₃ εBF :=
  ⟨D.V, D.ε₁, D.ε₁_nonneg, D.ε₁_BF, D.ε₁_small, D.V_G, D.regular, D.U, D.U_regular, D.minimal, D.critical, D.axial⟩

/-- Continuity within a set through an injective continuous change of variables. -/
theorem continuousWithinAt_of_comp_injective {X Z Y : Type*} [TopologicalSpace X] [TopologicalSpace Z]
    [TopologicalSpace Y] {f : X → Y} {g : Z → Y} {m : X → Z} (hm : Continuous m) {𝒳 : Set X} {x₀ : X}
    (hx₀ : x₀ ∈ 𝒳) (hg : ContinuousWithinAt g (m '' 𝒳) (m x₀)) (heq : ∀ x ∈ 𝒳, f x = g (m x)) :
    ContinuousWithinAt f 𝒳 x₀ :=
  (hg.comp hm.continuousWithinAt (Set.mapsTo_image _ _)).congr (fun x hx => heq x hx) (heq x₀ hx₀)

theorem four_L_le_reblock (S : SeqDom) {m : ℕ} (hm : m ≤ S.mM) (hR : 27 ≤ S.R) (hL : S.L ≤ S.L ^ S.mM) :
    4 * S.L ≤ S.R * S.L ^ (S.mM - m) * S.L ^ m := by
  rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hm]
  nlinarith [S.Lpos]

/-- **`thm:fluctuation-coordinates`, the case of a step (J7)**: there are numbers, depending on `L` and `G` only, such
that for every step sequence with a large block size, every field `V` of the fixed data, and every Borel set `𝒲` of
gauge fields on `𝖼(𝒪)` at which the data are regular with a small constant `ε`, the settings of the coordinates at the
averages `V^{(n)}_W` of the minimisers of the step, restricted to `𝖻(𝒪) ∪ 𝖿(𝒪)`, form a family of settings
(`CoordFamily`) with the common sets `𝖼(𝒪)`, `𝖻(𝒪)` and the fixed data of the layer `n`. -/
theorem step_coordFamily {G : GaugeGroup N} [NeZero N] (T₀ : SeqDom) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set GLN)) {βd δMax : ℝ} (hβd : 0 < βd) (hβd' : βd < 1) (hδMax : 0 < δMax)
    {rM : ℝ} (hrM : 0 < rM) :
    ∃ (aV0 aV1 B₃ ε₀ : ℝ) (m₁ R₂ mOld RMin : ℕ), 0 < ε₀ ∧
      ∀ (S : SeqDom), S.L = T₀.L → ∀ (hm : m₁ ≤ S.mM), S.L * R₂ * S.L ^ m₁ ≤ S.L ^ S.mM →
      mOld ≤ S.mM → RMin ≤ S.R * S.L ^ (S.mM - mOld) → 10 * S.L ^ S.mM < S.L ^ S.mT →
      ∀ {n Mc : ℕ} (hstep : IsStepSequence S n Mc), S.L ≤ Mc → ∀ (hΩ2 : S.Ω (n + 2) = ∅),
      (∀ l, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l) →
      ∀ (V : LBond S → GLN) (𝒲 : Set (↥(cF S n) → G.carrier)), MeasurableSet 𝒲 → ∀ w₁ ∈ 𝒲,
      ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
      (∀ w ∈ 𝒲, (∀ c, dataWith S hstep.lt_k hΩ2 V (conv S n w) c ∈ G.carrier) ∧
        RegularData S (dataWith S hstep.lt_k hΩ2 V (conv S n w)) ε) →
      ∃ σ0 : (↥(cF S n) → G.carrier) → CoordSetting G (r0 (hS S) rM) (hS S) S.mT S.k n,
        (∀ w, (σ0 w).cset = cF S n) ∧ (∀ w, (σ0 w).bset = bF S n) ∧ (∀ w, (σ0 w).fixed = layerConfig S V n) ∧
        (∀ w ∈ 𝒲, (σ0 w).IsReal) ∧
        (∀ w ∈ 𝒲, ∀ c : ↥(cF S n), avgM (σ0 w).Vref (cm (hS S) S.mT S.k n c.1) c.1.1 (hS S) = (w c : GLN)) ∧
        (∀ w₀ ∈ 𝒲, ∀ b ∈ bF S n,
          ContinuousWithinAt (fun w => ((σ0 w).Vref b.1 b.2 : Matrix (Fin N) (Fin N) ℂ)) 𝒲 w₀) ∧
        ∀ w ∈ 𝒲, ∃ D : StepData hG S aV0 aV1 B₃ ε₀, D.V = dataWith S hstep.lt_k hΩ2 V (conv S n w) ∧
          D.ε₁ = ε ∧ (σ0 w).Vref = D.Vn n := by
  classical
  have hh : 1 ≤ hS T₀ := by unfold hS; have := T₀.three_le_L; omega
  obtain ⟨m₁, R₂, aV0, aV1, B₃, Cpf, a₄, B_H, C₆, a₅, B₅, haV0, haV1, hB₃, -, hRBFT, mOld, RMin,
    hEx⟩ :=
    retained_step_background T₀ hG hGc hconn hβd hβd' hδMax
  obtain ⟨C_d, C_d', Ccf, B₆, B₆', aV1', δ₂, hCd1, hCd', -, -, -, haV1', -, -, -, hR₂, hBF⟩ := hRBFT
  obtain ⟨αul, hαul, -, hLin⟩ := retained_unit_linearising_step G hGc hG (hS T₀) hh rM hrM
  obtain ⟨r, hr, hAnaU⟩ := oldSeq_layer_analytic.{0} (G := G) hGc T₀.L T₀.three_le_L
  obtain ⟨εreg, hεreg, hRegional⟩ := RetainedRegionalRegularAverages.retained_regional_regular_averages G hGc (hS T₀) hh
  have hB₃p : 0 < B₃ := zero_lt_one.trans_le hB₃
  have hL0 : (0 : ℝ) < T₀.L := by exact_mod_cast T₀.Lpos
  set aV1s : ℝ := min aV1 (αul / (2 * B₃)) with haV1s
  set ε₀ : ℝ := min (min (aV1' / C_d') (min aV1 (aV1s / (4 * B₃))))
    (min (r / B₃) (min (εreg / ((T₀.L : ℝ) ^ 2 * B₃)) (aV0 / B₃))) with hε₀
  have hCd'p : 0 < C_d' := by linarith
  have haV1sp : 0 < aV1s := lt_min haV1 (by positivity)
  have hε₀p : 0 < ε₀ := by
    refine lt_min (lt_min (by positivity) (lt_min haV1 (by positivity))) (lt_min (by positivity)
      (lt_min (by positivity) (by positivity)))
  refine ⟨aV0, aV1s, B₃, ε₀, m₁, R₂, mOld, RMin, hε₀p, ?_⟩
  intro S hSL hm hbig hmOld hRMin hTor n Mc hstep hLMc hΩ2 hgeo V 𝒲 h𝒲 w₁ hw₁ ε hε hεle hdata
  have hn := hstep.lt_k
  have hSh : hS S = hS T₀ := by simp only [hS, hSL]
  have hLS : (S.L : ℝ) = T₀.L := by exact_mod_cast hSL
  -- arithmetic on the sequence
  have hLpow : S.L ≤ S.L ^ S.mM := by
    have h1 := Nat.one_le_pow m₁ S.L S.Lpos
    calc S.L = S.L * 1 * 1 := by ring
      _ ≤ S.L * R₂ * S.L ^ m₁ := Nat.mul_le_mul (Nat.mul_le_mul le_rfl hR₂) h1
      _ ≤ _ := hbig
  have hRM4 : 4 * S.L ≤ S.R * S.L ^ S.mM := by
    have := Nat.mul_le_mul hstep.sep hLpow
    nlinarith [S.Lpos]
  -- the smallness of `ε`
  have hεaV1' : C_d' * ε ≤ aV1' := by
    have h := hεle.trans ((min_le_left _ _).trans (min_le_left _ _))
    rw [le_div_iff₀ hCd'p] at h; linarith
  have hεaV1 : ε ≤ aV1 := hεle.trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hεsmall : 4 * B₃ * ε ≤ aV1s := by
    have h := hεle.trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    rw [le_div_iff₀ (by positivity)] at h; linarith
  have hεr : B₃ * ε ≤ r := by
    have h := hεle.trans ((min_le_right _ _).trans (min_le_left _ _))
    rw [le_div_iff₀ hB₃p] at h; linarith
  have hεreg : (S.L : ℝ) ^ 2 * (B₃ * ε) ≤ εreg := by
    have h := hεle.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    rw [le_div_iff₀ (by positivity)] at h; rw [hLS]; linarith
  have hεV : B₃ * ε ≤ aV0 := by
    have h := hεle.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    rw [le_div_iff₀ hB₃p] at h; linarith
  have hBε : 0 ≤ B₃ * ε := by positivity
  -- the data of the step for each `w`
  have hTor'' : 10 * S.L ^ mOld < S.L ^ S.mT :=
    (Nat.mul_le_mul_left 10 (Nat.pow_le_pow_right S.Lpos hmOld)).trans_lt hTor
  obtain ⟨hGauge'', hEx''⟩ := hEx (retainedBaseReblock S mOld hmOld (retained_base_cells hmOld)) hSL le_rfl hRMin hTor''
  have hRM'' : S.L ≤ S.R * S.L ^ (S.mM - mOld) * S.L ^ mOld := by
    rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hmOld]
    exact hLpow.trans (Nat.le_mul_of_pos_left _ (by have := hstep.sep; omega))
  have hSD : ∀ w ∈ 𝒲, ∃ D : StepData hG S aV0 aV1s B₃ ε₀,
      D.V = dataWith S hn hΩ2 V (conv S n w) ∧ D.ε₁ = ε := by
    intro w hw
    obtain ⟨hDG, hReg⟩ := hdata w hw
    obtain ⟨D'', hV, hε1⟩ := exists_stepData hGc hconn hG
      (retainedBaseReblock S mOld hmOld (retained_base_cells hmOld)) hRM'' (dataWith S hn hΩ2 V (conv S n w))
      hGauge'' haV0.le hεV (hEx'' _ ε hDG hε.le hεaV1 hReg) hε.le hεle hεsmall hDG hReg
    exact ⟨StepData.ofReblock hG S mOld hmOld D'', hV, hε1⟩
  let Dfun : (↥(cF S n) → G.carrier) → StepData hG S aV0 aV1s B₃ ε₀ := fun w =>
    if h : w ∈ 𝒲 then Classical.choose (hSD w h) else Classical.choose (hSD w₁ hw₁)
  have hDfun : ∀ w ∈ 𝒲, (Dfun w).V = dataWith S hn hΩ2 V (conv S n w) ∧ (Dfun w).ε₁ = ε := by
    intro w hw
    simp only [Dfun, dif_pos hw]
    exact Classical.choose_spec (hSD w hw)
  have hDfunV : ∀ w, ∃ w' : ↥(cF S n) → G.carrier, (Dfun w).V = dataWith S hn hΩ2 V (conv S n w') ∧
      (Dfun w).ε₁ = ε := by
    intro w
    by_cases hw : w ∈ 𝒲
    · exact ⟨w, hDfun w hw⟩
    · refine ⟨w₁, ?_⟩
      simp only [Dfun, dif_neg hw]
      exact Classical.choose_spec (hSD w₁ hw₁)
  -- the settings
  have h2B : 2 * B₃ * aV1s ≤ αul := by
    have h := min_le_right aV1 (αul / (2 * B₃))
    rw [le_div_iff₀ (by positivity)] at h; linarith
  have hσex := fun w => hLin S hSh hstep hLMc hB₃ h2B (Dfun w)
  let σ0 := fun w => Classical.choose (hσex w)
  have hσ := fun w => Classical.choose_spec (hσex w)
  refine ⟨σ0, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro w; ext c; rw [(hσ w).1, mem_cF]
  · intro w; ext b; rw [(hσ w).2.1, mem_bF]
  · intro w
    obtain ⟨w', hV, -⟩ := hDfunV w
    rw [(hσ w).2.2.2.1, hV, layerConfig_dataWith]
  · intro w hw b hb
    rcases hb with hb | hb
    · have hbO : b ∈ bO S n := ((hσ w).2.1 b).1 hb
      change (σ0 w).Vref b.1 b.2 ∈ G.carrier
      rw [(hσ w).2.2.1]
      have hReg := (Dfun w).U_regular
      rw [(hDfun w hw).2] at hReg
      have hRegional' : RetainedRegionalRegularAverages.RegionalAveragesAt G (hS S) εreg := by rw [hSh]; exact hRegional
      refine RetainedStraddlingRegularity.retained_average_mem_G_on_domain_bond S hG (Dfun w).U hRegional'
        hReg hBε hεreg hRM4 hn.le b.2 b.1 ?_
      rcases hbO with h | h
      · exact Or.inl (S.Ω_succ n h)
      · exact Or.inr (S.Ω_succ n h)
    · rw [(σ0 w).Vref_fixed b hb]
      exact (σ0 w).fixed_G b hb
  · intro w hw c
    rw [(hσ w).2.2.1]
    have hF := (Dfun w).minimal.1
    rw [(hDfun w hw).1] at hF
    exact avgM_averaged_of_fibre S hn hΩ2 V (conv S n w) (Dfun w).U hF ⟨c.1, mem_cF.1 c.2⟩
  · intro w₀ hw₀ b hb
    obtain ⟨hDG₀, hReg₀⟩ := hdata w₀ hw₀
    have hU₀reg := (Dfun w₀).U_regular
    rw [(hDfun w₀ hw₀).2] at hU₀reg
    have hMin₀ := (Dfun w₀).minimal
    rw [(hDfun w₀ hw₀).1] at hMin₀
    obtain ⟨d, -, hAt⟩ := hBF S hSL hm hbig hstep.sep hTor (dataWith S hn hΩ2 V (conv S n w₀)) (Dfun w₀).U ε
      hε.le hεaV1' hReg₀ hDG₀ hU₀reg hMin₀ (Dfun w₀).critical
    let UW' : ({c // c ∈ cO S n} → GLN) → Config N (SequenceAverages.N0 S) := fun W =>
      if h : ∃ w ∈ 𝒲, conv S n w = W then (Dfun (Classical.choose h)).U else (Dfun w₁).U
    have hUW'conv : ∀ w ∈ 𝒲, UW' (conv S n w) = (Dfun w).U := by
      intro w hw
      have h : ∃ w' ∈ 𝒲, conv S n w' = conv S n w := ⟨w, hw, rfl⟩
      simp only [UW', dif_pos h]
      rw [conv_injective S n (Classical.choose_spec h).2]
    have hCd : 0 < C_d * ε := mul_pos (zero_lt_one.trans_le hCd1) hε
    have hg := continuousWithinAt_Vn (T := retainedBaseReblock S m₁ hm (retained_base_cells hm)) hGc hG
      hn hΩ2 V (conv S n w₀) (conv S n '' 𝒲) ⟨w₀, hw₀, rfl⟩ d hAt hCd (Dfun w₀).axial UW'
      (fun W hW => by
        obtain ⟨w, hw, rfl⟩ := hW
        rw [hUW'conv w hw]
        have hMin := (Dfun w).minimal
        rw [(hDfun w hw).1] at hMin
        exact ⟨hMin, (Dfun w).critical, (Dfun w).axial⟩)
      (fun W hW => by
        obtain ⟨w, hw, rfl⟩ := hW
        exact (hdata w hw).1) hr.le
      (fun φ w' hφ hw' hnorm c => hAnaU (retainedBaseReblock S m₁ hm (retained_base_cells hm)) hSL hgeo
        (four_L_le_reblock S hm hstep.sep hLpow) n (Dfun w₀).U (Dfun w₀).U_regular.1 (B₃ * ε) hBε hεr
        (fun j hj => plaqBoundHS_of_regularField (retainedBaseReblock S m₁ hm (retained_base_cells hm)) hG
          (Dfun w₀).U hBε hU₀reg j (hj.trans hn.le)) φ w' 0 hφ hw' hnorm c)
      b (mem_bF.1 hb)
    refine continuousWithinAt_of_comp_injective (continuous_conv S n) hw₀ hg ?_
    intro w hw
    show ((σ0 w).Vref b.1 b.2 : Matrix (Fin N) (Fin N) ℂ) = _
    rw [(hσ w).2.2.1, hUW'conv w hw]
    rfl
  · intro w hw
    exact ⟨Dfun w, (hDfun w hw).1, (hDfun w hw).2, (hσ w).2.2.1⟩

end

end RetainedUnit
end CoreLean
