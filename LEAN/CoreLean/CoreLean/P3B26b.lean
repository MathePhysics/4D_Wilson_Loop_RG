module

public import CoreLean.P3B26a
public import CoreLean.P3B24d
public import CoreLean.SFAnalytic

@[expose] public section

/-! # `lem:layer-pair`(i), P3B26b: the data of the moved configuration are holomorphic in `A'`

On a support `W` with the collar, for `U` with the plaquette bounds and `A'` with values in `𝔤^c` and the bounds of
`lem:layer-pair`, every datum `M^j(e^{ia₀A''}U)(c)` (`c` a layer bond, of the layer `j`) is holomorphic in `A''` at
`A'` (`Mpow_analyticAt`): the fine values are holomorphic, and the cone conditions hold at `A'` — for `j ≥ 1` by
`levels_QGood1` for the move cut off to `W ∩ Ω_{j-1}`, which agrees with the move on the region of `c`
(`coneB_of_region`, `QGood1_local`).
The cone conditions at every bond with an end in `Ω_j` are a lemma of their own (`supported_QGood1`), also used for the charts of the
averages of a representative in `lem:covariant-gauge`.
* `coneB_of_region`, `supported_QGood1`, `supported_data_analyticAt`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.RetainedRegionalRegularAverages

open LatticePaths LatticeKappa BlockPaths RegularAverages RelativeAverage
  MultiscaleAverages LevelsBridge AxialStraightLattice BoxGeometry AverageHolo MeanTransports AxialReference
  StraightExtension SFLocality

variable {N : ℕ}

/-- A property of the bonds of the region of a bond holds on its cone. -/
theorem coneB_of_region (h m k nl : ℕ) (μ : Fin 4) (hnl : nl ≤ k) (hSize : ∀ l, 4 * h + 4 ≤ nn h m k l)
    (c0 : Fin 4 → ℤ) (P : Fin 4 → Site (nn h m k 0) → Prop)
    (hP : ∀ ρ x, Lat (Lz h) 0 x → Rg h nl μ 0 x → Rg h nl μ 0 (x + Lz h ^ 0 • Pi.single ρ 1) →
      P ρ (img h (baseOf h m k c0 nl 0) 0 x)) :
    ConeB h m k P nl μ (baseOf h m k c0 nl nl) := by
  let base := baseOf h m k c0 nl
  have key : ∀ l ≤ nl, ∀ κ x, Lat (Lz h) l x → Rg h nl μ l x → Rg h nl μ l (x + Lz h ^ l • Pi.single κ 1) →
      ConeB h m k P l κ (img h (base l) l x) := by
    intro l
    induction l with
    | zero => intro _ κ x hx r₀ r₁; exact hP κ x hx r₀ r₁
    | succ l ih =>
      intro hl κ x hx r₀ r₁ ν z hz
      have hlk : l < k := by omega
      have hup := up_img h m k base l hlk (base_up h m k c0 nl l (by omega) hlk) x hx
      rw [hup] at hz
      obtain ⟨x', hx', s₀, s₁, rfl⟩ := rq_box_site (hSize l) (base l) hx r₀ r₁ hz
      exact ih (by omega) ν x' hx' s₀ s₁
  have hPow : 0 ≤ Lz h ^ nl := pow_nonneg (Lz_pos h).le _
  have hLat : Lat (Lz h) nl (0 : Fin 4 → ℤ) := fun σ => dvd_zero _
  have hZero : Rg h nl μ nl (0 : Fin 4 → ℤ) := by
    intro ν
    change -Hw h nl nl ≤ 0 ∧ (0 : ℤ) ≤ (if ν = μ ∨ ν = μ then Lz h ^ nl else 0) + Hw h nl nl
    rw [Hw_self]
    split_ifs <;> simp [hPow]
  have hEnd : Rg h nl μ nl (0 + Lz h ^ nl • Pi.single μ 1) := by
    intro ν
    change -Hw h nl nl ≤ (0 + Lz h ^ nl • Pi.single μ 1 : Fin 4 → ℤ) ν ∧
      (0 + Lz h ^ nl • Pi.single μ 1 : Fin 4 → ℤ) ν ≤
        (if ν = μ ∨ ν = μ then Lz h ^ nl else 0) + Hw h nl nl
    rw [Hw_self]
    by_cases hν : ν = μ
    · subst ν
      simp [hPow]
    · simp [hν]
  have he : img h (base nl) nl 0 = base nl := by
    have hz0 : qt h nl 0 = 0 := by funext σ; simp [qt]
    rw [img, hz0, ofs_zero]
  have H := key nl le_rfl μ 0 hLat hZero hEnd
  rwa [he] at H

end CoreLean.RetainedRegionalRegularAverages

namespace CoreLean.RetainedVariational

open Lattices SeqDom SequenceAverages SequenceIndex MultiscaleAverages
  RetainedGauge RetainedInteriorStraddling RelativeAverage AxialReference LatticePaths
  RegularAverages BlockPaths LatticeKappa RetainedInteriorParentChain Metric
  RetainedStraddlingRegularity RetainedRegionalRegularAverages RetainedAxialSmallness WalkLocal
  AxialStraightLattice BoxGeometry RetainedCloseTransports LevelsBridge AverageHolo PairConcrete
  RetainedSmallField BlockFormDirichlet

noncomputable section

variable {N : ℕ}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine[" S "]" => Site (SequenceAverages.N0 S)
local notation "Level[" S ", " j "]" => Site (nn (hS S) (SeqDom.mT S) (SeqDom.k S) j)

open Classical in

/-- **The cone conditions of the supported move** at every bond `(j, y, μ)` with `y` or `y + e_μ` in `Ω_j`
(`levels_QGood1` for the move cut off to `W ∩ Ω_{j−1}`, which agrees with the move on the region of the bond,
`coneB_of_region`, `QGood1_local`). -/
theorem supported_QGood1 [NeZero N] (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (h : ℕ) (hh : 1 ≤ h) :
    ∃ c : ℝ, 0 < c ∧ ∀ (T : SeqDom), hS T = h → 2 ≤ T.mT → ∀ (W : Set Fine[T]), SupportCollar T W →
      2 * T.L ≤ T.R * T.L ^ T.mM → ∀ (U : SupportedConfig T W N), (∀ b, U b ∈ G.carrier) →
      ∀ (A' : supportBondSet T W → Mat), (∀ b, A' b ∈ G.lieC) →
      ∀ (α₀ α₁ : ℝ), 0 ≤ α₀ → 0 < α₁ → (T.L : ℝ) ^ 2 * α₀ ≤ c → (T.L : ℝ) * α₁ ≤ c →
      (∀ i μ ν x, μ ≠ ν → PlaqIn (T.ef ⁻¹' T.Ω i ∩ W) μ ν x →
        hs ((plaq (supportedConfigValue T W U) μ ν x : Mat) - 1) ≤ α₀ * (a0 T / sp T.L T.k i) ^ 2) →
      (∀ i (b : supportBondSet T W), b.val ∈ supportBondSet T (T.ef ⁻¹' T.Ω i ∩ W) →
        sp T.L T.k i * ‖A' b‖ ≤ α₁) →
      ∀ (j : ℕ), j ≤ T.k → ∀ (y : Level[T, j]) (μ : Fin 4),
        (levelPoint T j y ∈ T.Ω j ∨ levelPoint T j (y + unit _ μ) ∈ T.Ω j) →
        SFCov.QGood1 (hS T) T.mT T.k (supportedConfigValue T W (supportMove U A')) j μ y := by
  classical
  obtain ⟨cQ, hcQ, hQ⟩ := levels_QGood1 G hGc h hh
  refine ⟨cQ / 2, by positivity, ?_⟩
  intro T hTh hmT W hW hRM U hUG A' hA'lie α₀ α₁ hα₀ hα₁ hαc hα₁c hPl hA j hjk y μ hΩ
  subst hTh
  let U0 := supportedConfigValue T W U
  have hSizeAll : ∀ l, 4 * hS T + 4 ≤ nn (hS T) T.mT T.k l := by
    intro l
    have hExp : 2 ≤ T.mT + (T.k - l) := by omega
    have hPow := Nat.pow_le_pow_right T.Lpos hExp
    have hL := L_eq T
    have h3 := T.three_le_L
    change 4 * hS T + 4 ≤ nn (hS T) T.mT T.k l
    rw [nn, ← L_eq]
    nlinarith only [hL, h3, hPow]
  show SFCov.QGood1 (hS T) T.mT T.k (supportedConfigValue T W (supportMove U A')) j μ y
  simp only [supportMove_value]
  -- the cone conditions at `A'`
  rcases Nat.eq_zero_or_pos j with hj0 | hjpos
  · subst hj0; trivial
  obtain ⟨d, rfl⟩ : ∃ d, j = d + 1 := ⟨j - 1, by omega⟩
  obtain ⟨a, haΩ⟩ : ∃ a : Bool, levelPoint T (d + 1) (if a then y + unit _ μ else y) ∈ T.Ω (d + 1) := by
    rcases hΩ with h0 | h1
    · exact ⟨false, by simpa using h0⟩
    · exact ⟨true, by simpa using h1⟩
  have hRegion := layer_bond_region T W hW hRM hjk μ y haΩ
  let c0 : Fin 4 → ℤ := fun σ => (y σ).val
  let base := baseOf (hS T) T.mT T.k c0 (d + 1)
  have hTop : base (d + 1) = y := by funext σ; simp [base, baseOf, c0]
  have hShift0 (x : Fin 4 → ℤ) (σ : Fin 4) : img (hS T) (base 0) 0 (x + Pi.single σ 1) =
      img (hS T) (base 0) 0 x + unit _ σ := by
    simpa only [pow_zero, one_smul] using (img_unit (base 0) (AxialRegular.lat_zero' x) σ).symm
  have hLpos : (0 : ℝ) < T.L := by exact_mod_cast T.Lpos
  let K : ℝ := (((2 * hS T + 1 : ℕ) : ℝ) ^ 2)⁻¹
  have hK : K = (((T.L : ℝ)) ^ 2)⁻¹ := by
    change (((2 * hS T + 1 : ℕ) : ℝ) ^ 2)⁻¹ = _
    rw [← L_eq]
  have hK1 : ((((2 * hS T + 1 : ℕ) : ℝ)) ^ (d + 1))⁻¹ = ((T.L : ℝ) ^ (d + 1))⁻¹ := by rw [← L_eq]
  have ha0 : a0 T = sp T.L T.k 0 := by simp [sp, a0]
  have hU0G : IsGField G U0 := by
    intro ρ z
    change supportedConfigValue T W U ρ z ∈ G.carrier
    unfold supportedConfigValue
    split_ifs
    · exact hUG _
    · exact G.carrier.one_mem
  have hScale : (T.L : ℝ) ^ 2 * α₀ * K ^ (d + 1) = α₀ * (a0 T / sp T.L T.k d) ^ 2 := by
    have hCancel : (T.L : ℝ) ^ 2 * K = 1 := by
      rw [hK, mul_inv_cancel₀ (pow_ne_zero 2 hLpos.ne')]
    rw [CoreLean.RetainedStraddlingRegularity.fine_ratio_sq T d, ← hK, pow_succ]
    calc (T.L : ℝ) ^ 2 * α₀ * (K ^ d * K) = α₀ * K ^ d * ((T.L : ℝ) ^ 2 * K) := by ring
      _ = α₀ * K ^ d := by rw [hCancel, mul_one]
  have hPlR : ∀ ν' κ x, Lat (Lz (hS T)) 0 x → Rg (hS T) (d + 1) μ 0 x →
      Rg (hS T) (d + 1) μ 0 (x + Pi.single ν' 1) → Rg (hS T) (d + 1) μ 0 (x + Pi.single κ 1) →
      Rg (hS T) (d + 1) μ 0 (x + Pi.single ν' 1 + Pi.single κ 1) →
      hs (((plaq U0 ν' κ (img (hS T) (base 0) 0 x) : Matˣ) : Mat) - 1) ≤
        ((T.L : ℝ) ^ 2 * α₀) * ((((2 * hS T + 1 : ℕ) : ℝ) ^ 2)⁻¹) ^ (d + 1) := by
    intro ν' κ x _ r₀ r₁ r₂ r₃
    by_cases hνκ : ν' = κ
    · subst κ
      rw [plaq_self, Units.val_one, sub_self, CoreLean.SupportCont.hs_zero]
      have : (0 : ℝ) ≤ K := by positivity
      positivity
    · change _ ≤ (T.L : ℝ) ^ 2 * α₀ * K ^ (d + 1)
      rw [hScale]
      apply hPl d ν' κ _ hνκ
      refine ⟨hRegion x r₀, ?_, ?_, ?_⟩
      · rw [← hShift0 x ν']; exact hRegion _ r₁
      · rw [← hShift0 x κ]; exact hRegion _ r₂
      · rw [← hShift0 x ν', ← hShift0 (x + Pi.single ν' 1) κ]; exact hRegion _ r₃
  -- the move cut off to `W ∩ Ω_d`
  let X := supportMoveForm T W A'
  let Zs := T.ef ⁻¹' T.Ω d ∩ W
  let Xl : Fin 4 → Fine[T] → Mat := fun ρ z => if (ρ, z) ∈ supportBondSet T Zs then X ρ z else 0
  have hXlie : ∀ ρ z, X ρ z ∈ G.lieC := by
    intro ρ z
    change supportMoveForm T W A' ρ z ∈ G.lieC
    unfold supportMoveForm
    split_ifs with hb
    · exact (GaugeGroup.lieCSubmodule hG).smul_mem _ (hA'lie _)
    · exact (GaugeGroup.lieCSubmodule hG).zero_mem
  have hXl_lie : ∀ ρ z, Xl ρ z ∈ G.lieC := by
    intro ρ z
    simp only [Xl]
    split_ifs
    · exact hXlie ρ z
    · exact (GaugeGroup.lieCSubmodule hG).zero_mem
  have hratio : a0 T = sp T.L T.k d * ((T.L : ℝ) ^ d)⁻¹ := by
    rw [ha0]; simp only [Lattices.sp, pow_zero, one_mul]
    field_simp
  have hXl_bd : ∀ ρ z, ‖Xl ρ z‖ ≤ (T.L : ℝ) * α₁ * ((T.L : ℝ) ^ (d + 1))⁻¹ := by
    intro ρ z
    simp only [Xl]
    split_ifs with hb
    · have hbW : (ρ, z) ∈ supportBondSet T W := ⟨hb.1.2, hb.2.2⟩
      have h1 : ‖X ρ z‖ ≤ a0 T * ‖A' ⟨_, hbW⟩‖ := by
        change ‖supportMoveForm T W A' ρ z‖ ≤ _
        unfold supportMoveForm
        rw [dif_pos hbW, norm_smul]
        simp [aC, abs_of_pos (a0_pos T)]
      have h2 := hA d ⟨_, hbW⟩ hb
      refine h1.trans ?_
      rw [hratio]
      have hpow : ((T.L : ℝ) ^ (d + 1))⁻¹ * T.L = ((T.L : ℝ) ^ d)⁻¹ := by
        rw [pow_succ]; field_simp
      calc sp T.L T.k d * ((T.L : ℝ) ^ d)⁻¹ * ‖A' ⟨_, hbW⟩‖
          = (sp T.L T.k d * ‖A' ⟨_, hbW⟩‖) * ((T.L : ℝ) ^ d)⁻¹ := by ring
        _ ≤ α₁ * ((T.L : ℝ) ^ d)⁻¹ := mul_le_mul_of_nonneg_right h2 (by positivity)
        _ = (T.L : ℝ) * α₁ * ((T.L : ℝ) ^ (d + 1))⁻¹ := by rw [← hpow]; ring
    · rw [norm_zero]; positivity
  have hXl_norm : ‖Xl‖ < (2 * ((T.L : ℝ) * α₁)) * ((((2 * hS T + 1 : ℕ) : ℝ)) ^ (d + 1))⁻¹ := by
    rw [hK1]
    have hpos : 0 < (T.L : ℝ) * α₁ * ((T.L : ℝ) ^ (d + 1))⁻¹ := by positivity
    refine lt_of_le_of_lt ((pi_norm_le_iff_of_nonneg hpos.le).2 fun ρ =>
      (pi_norm_le_iff_of_nonneg hpos.le).2 fun z => hXl_bd ρ z) ?_
    linarith
  have hQl := hQ T.mT T.k (d + 1) μ hjk hSizeAll c0 U0 Xl ((T.L : ℝ) ^ 2 * α₀) (2 * ((T.L : ℝ) * α₁)) hU0G
    (by positivity) (by positivity) (by linarith) (by linarith) hPlR hXl_lie hXl_norm
  have hCone := coneB_of_region (hS T) T.mT T.k (d + 1) μ hjk hSizeAll c0
    (fun ν z => moveC U0 Xl ν z = moveC U0 X ν z) (fun ρ x _ r₀ r₁ => by
      rw [pow_zero, one_smul] at r₁
      have hs0 := hRegion x r₀
      have hs1 : img (hS T) (base 0) 0 x + unit _ ρ ∈ Zs := by
        rw [← hShift0 x ρ]; exact hRegion _ r₁
      have hb : (ρ, img (hS T) (baseOf (hS T) T.mT T.k c0 (d + 1) 0) 0 x) ∈ supportBondSet T Zs := ⟨hs0, hs1⟩
      simp only [moveC, Xl, if_pos hb])
  have H := SFCov.QGood1_local hSizeAll (d + 1) μ (baseOf (hS T) T.mT T.k c0 (d + 1) (d + 1)) hCone hQl
  have hTop' : baseOf (hS T) T.mT T.k c0 (d + 1) (d + 1) = y := hTop
  rw [hTop'] at H
  exact H

open Classical in
/-- **The data are holomorphic in `A'`** (see the module documentation). -/
theorem supported_data_analyticAt [NeZero N] (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (h : ℕ) (hh : 1 ≤ h) :
    ∃ c : ℝ, 0 < c ∧ ∀ (T : SeqDom), hS T = h → 2 ≤ T.mT → ∀ (W : Set Fine[T]), SupportCollar T W →
      2 * T.L ≤ T.R * T.L ^ T.mM → ∀ (U : SupportedConfig T W N), (∀ b, U b ∈ G.carrier) →
      ∀ (A' : supportBondSet T W → Mat), (∀ b, A' b ∈ G.lieC) →
      ∀ (α₀ α₁ : ℝ), 0 ≤ α₀ → 0 < α₁ → (T.L : ℝ) ^ 2 * α₀ ≤ c → (T.L : ℝ) * α₁ ≤ c →
      (∀ i μ ν x, μ ≠ ν → PlaqIn (T.ef ⁻¹' T.Ω i ∩ W) μ ν x →
        hs ((plaq (supportedConfigValue T W U) μ ν x : Mat) - 1) ≤ α₀ * (a0 T / sp T.L T.k i) ^ 2) →
      (∀ i (b : supportBondSet T W), b.val ∈ supportBondSet T (T.ef ⁻¹' T.Ω i ∩ W) →
        sp T.L T.k i * ‖A' b‖ ≤ α₁) →
      ∀ cb : LBond T, AnalyticAt ℂ (fun A'' : supportBondSet T W → Mat =>
        ((layerData T (supportedConfigValue T W (supportMove U A'')) cb : Matˣ) : Mat)) A' := by
  classical
  obtain ⟨cQ, hcQ, hQ⟩ := supported_QGood1 G hG hGc h hh
  refine ⟨cQ, hcQ, ?_⟩
  intro T hTh hmT W hW hRM U hUG A' hA'lie α₀ α₁ hα₀ hα₁ hαc hα₁c hPl hA cb
  have hQT := hQ T hTh hmT W hW hRM U hUG A' hA'lie α₀ α₁ hα₀ hα₁ hαc hα₁c hPl hA
  subst hTh
  obtain ⟨⟨j, p, μ⟩, hLB⟩ := cb
  have hjk : j ≤ T.k := hLB.1
  let y : Level[T, j] := crd T j p
  have hyp : levelPoint T j y = p := RetainedGauge.levelPoint_crd T hjk hLB.2.1
  have hQc : SFCov.QGood1 (hS T) T.mT T.k (supportedConfigValue T W (supportMove U A')) j μ y := by
    refine hQT j hjk y μ ?_
    rcases hLB.2.2.1 with h0 | h1
    · left; rw [hyp]; exact h0
    · right
      have hyq : levelPoint T j (y + unit _ μ) = T.bend j p μ := by
        rw [levelPoint_step T hjk, hyp, SFBounds.bend_eq_step]
      rw [hyq, SFBounds.bend_eq_step]
      exact h1
  let U0 := supportedConfigValue T W U
  have hSizeAll : ∀ l, 4 * hS T + 4 ≤ nn (hS T) T.mT T.k l := by
    intro l
    have hExp : 2 ≤ T.mT + (T.k - l) := by omega
    have hPow := Nat.pow_le_pow_right T.Lpos hExp
    have hL := L_eq T
    have h3 := T.three_le_L
    change 4 * hS T + 4 ≤ nn (hS T) T.mT T.k l
    rw [nn, ← L_eq]
    nlinarith only [hL, h3, hPow]
  -- the fine values are holomorphic
  have hU : ∀ ν z, AnalyticAt ℂ (fun A'' : supportBondSet T W → Mat =>
      ((moveC U0 (supportMoveForm T W A'') ν z : Matˣ) : Mat)) A' := by
    intro ν z
    simp only [moveC, Units.val_mul, expU_val]
    refine AnalyticAt.mul ?_ analyticAt_const
    refine (NormedSpace.exp_analytic _).comp ?_
    refine AnalyticAt.fun_const_smul ?_
    unfold supportMoveForm
    by_cases hb : (ν, z) ∈ supportBondSet T W
    · simp only [dif_pos hb]
      exact ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : supportBondSet T W => Mat)
        ⟨(ν, z), hb⟩).analyticAt A').fun_const_smul
    · simp only [dif_neg hb]
      exact analyticAt_const
  change AnalyticAt ℂ (fun A'' => ((averaged T (supportedConfigValue T W (supportMove U A'')) j μ y : Matˣ) : Mat)) A'
  simp only [supportMove_value]
  refine SFAnalytic.Mpow_analyticAt (fun A'' => moveC U0 (supportMoveForm T W A'')) hU hSizeAll j hjk μ y ?_
  have hQc' := hQc
  simp only [supportMove_value] at hQc'
  exact hQc'

end

end CoreLean.RetainedVariational
