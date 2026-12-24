module

public import CoreLean.P3B24d
public import CoreLean.P3B27b

@[expose] public section

/-! # `lem:layer-pair`(i), P3B27c: `W(y, x)` is holomorphic in `A'`

At every fine site `x`, `W(y, x)` is the composite transport `WB` of the levels `M^l(e^{ia₀A''}U)` of the block of `x`
(P3B24c), holomorphic in `A''` at `A'` by `WB_analyticAt_of_boxes` once the averaging boxes of the region satisfy the
logarithm conditions at `A'`: for the layer `n = d + 1` these hold for the move cut off to `W ∩ Ω_d`
(`levels_boxesGood`), and pass to the move, which agrees on the region (`boxesGood_transfer`); for `n = 0` they are
void.
* `supported_W_analyticAt`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.RetainedVariational

open Lattices SeqDom SequenceAverages SequenceIndex MultiscaleAverages
  RetainedGauge RetainedInteriorStraddling RelativeAverage AxialReference LatticePaths
  RegularAverages BlockPaths LatticeKappa RetainedInteriorParentChain Metric
  RetainedStraddlingRegularity RetainedRegionalRegularAverages RetainedAxialSmallness WalkLocal
  AxialStraightLattice BoxGeometry RetainedCloseTransports LevelsBridge AverageHolo PairConcrete
  RetainedSmallField BlockFormDirichlet RetainedChainTransport

variable {N : ℕ}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Cfg[" S "]" => Config N (SequenceAverages.N0 S)
local notation "Fine[" S "]" => Site (SequenceAverages.N0 S)
local notation "Level[" S ", " j "]" => Site (nn (hS S) (SeqDom.mT S) (SeqDom.k S) j)

open Classical in
/-- **`W(y, x)` is holomorphic in `A'`** (see the module documentation). -/
theorem supported_W_analyticAt [NeZero N] (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats) (h : ℕ)
    (hh : 1 ≤ h) :
    ∃ c : ℝ, 0 < c ∧ ∀ (T : SeqDom), hS T = h → 2 ≤ T.mT → ∀ (W : Set Fine[T]), SupportCollar T W →
      2 * T.L ≤ T.R * T.L ^ T.mM → ∀ (U : SupportedConfig T W N), (∀ b, U b ∈ G.carrier) →
      ∀ (A' : supportBondSet T W → Mat), (∀ b, A' b ∈ G.lieC) →
      ∀ (α₀ α₁ : ℝ), 0 ≤ α₀ → 0 < α₁ → (T.L : ℝ) ^ 2 * α₀ ≤ c → (T.L : ℝ) * α₁ ≤ c →
      (∀ i μ ν x, μ ≠ ν → PlaqIn (T.ef ⁻¹' T.Ω i ∩ W) μ ν x →
        hs ((plaq (supportedConfigValue T W U) μ ν x : Mat) - 1) ≤ α₀ * (a0 T / sp T.L T.k i) ^ 2) →
      (∀ i (b : supportBondSet T W), b.val ∈ supportBondSet T (T.ef ⁻¹' T.Ω i ∩ W) →
        sp T.L T.k i * ‖A' b‖ ≤ α₁) →
      ∀ x : Fine[T], AnalyticAt ℂ (fun A'' : supportBondSet T W → Mat =>
        ((blockChainTransport T (supportedConfigValue T W (supportMove U A'')) x : Matˣ) : Mat)) A' := by
  classical
  obtain ⟨cB, hcB, hBx⟩ := levels_boxesGood G hGc h hh
  refine ⟨cB / 2, by positivity, ?_⟩
  intro T hTh hmT W hW hRM U hUG A' hA'lie α₀ α₁ hα₀ hα₁ hαc hα₁c hPl hA x
  subst hTh
  set p := determiningBlockOfFine T x with hpdef
  set c : Fin 4 → ℤ := fun σ => ((crd T p.val.1 p.val.2) σ).val with hcdef
  have hSizeAll : ∀ l, 4 * hS T + 4 ≤ nn (hS T) T.mT T.k l := by
    intro l
    have hExp : 2 ≤ T.mT + (T.k - l) := by omega
    have hPow := Nat.pow_le_pow_right T.Lpos hExp
    have hL := L_eq T
    have h3 := T.three_le_L
    change 4 * hS T + 4 ≤ nn (hS T) T.mT T.k l
    rw [nn, ← L_eq]
    nlinarith only [hL, h3, hPow]
  let U0 := supportedConfigValue T W U
  have hrep : (fun A'' : supportBondSet T W → Mat =>
      ((blockChainTransport T (supportedConfigValue T W (supportMove U A'')) x : Matˣ) : Mat)) =
      fun A'' => ((WB (hS T) (nn (hS T) T.mT T.k) (baseOf (hS T) T.mT T.k c p.val.1)
        (fun l => Mpow (hS T) T.mT T.k (fun _ => True) (fun W : Matˣ => LogM (W : Mat))
          (moveC U0 (supportMoveForm T W A'')) l) p.val.1 0
        (chainPts T 0 x p.val.1 (by rw [Nat.zero_add]; exact p.property.1)) : Matˣ) : Mat) := by
    funext A''
    rw [blockChainTransport_eq, supportMove_value]
    rfl
  rw [hrep]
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
  have hbase : ∀ l < p.val.1, up (hS T) T.mT T.k l (baseOf (hS T) T.mT T.k c p.val.1 (l + 1)) =
      baseOf (hS T) T.mT T.k c p.val.1 l := fun l hl =>
    base_up (hS T) T.mT T.k c p.val.1 l hl (hl.trans_le p.property.1)
  have hPow : 0 ≤ Lz (hS T) ^ p.val.1 := pow_nonneg (Lz_pos _).le _
  have hLat : Lat (Lz (hS T)) p.val.1 (0 : Fin 4 → ℤ) := fun σ => dvd_zero _
  have hZero : Rg (hS T) p.val.1 0 p.val.1 (0 : Fin 4 → ℤ) := by
    intro ν
    change -Hw (hS T) p.val.1 p.val.1 ≤ 0 ∧
      (0 : ℤ) ≤ (if ν = 0 ∨ ν = 0 then Lz (hS T) ^ p.val.1 else 0) + Hw (hS T) p.val.1 p.val.1
    rw [Hw_self]
    split_ifs <;> simp [hPow]
  refine SFAnalytic.WB_analyticAt_of_boxes p.property.1 hSizeAll (baseOf (hS T) T.mT T.k c p.val.1) hbase
    (fun A'' => moveC U0 (supportMoveForm T W A'')) A' hU ?_ p.val.1 le_rfl 0 hLat hZero _
  -- the averaging boxes at `A'`
  rcases Nat.eq_zero_or_pos p.val.1 with hp0 | hppos
  · intro l hl; omega
  obtain ⟨d, hpd⟩ : ∃ d, p.val.1 = d + 1 := ⟨p.val.1 - 1, by omega⟩
  have hjk : d + 1 ≤ T.k := hpd ▸ p.property.1
  -- the top point as a site of the level `d + 1`
  let yl : Level[T, d + 1] := fun σ => ((c σ : ℤ) : ZMod (nn (hS T) T.mT T.k (d + 1)))
  have hnn : nn (hS T) T.mT T.k p.val.1 = nn (hS T) T.mT T.k (d + 1) := by rw [hpd]
  have hyl : ∀ σ, (yl σ).val = c σ := by
    intro σ
    have hlt : ((crd T p.val.1 p.val.2) σ).val < nn (hS T) T.mT T.k (d + 1) := hnn ▸ ZMod.val_lt _
    change ((((crd T p.val.1 p.val.2) σ).val : ℤ) : ZMod (nn (hS T) T.mT T.k (d + 1))).val =
      (((crd T p.val.1 p.val.2) σ).val : ℤ)
    rw [Int.cast_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
  have hylc : (fun σ => ((yl σ).val : ℤ)) = c := funext hyl
  have hylp : levelPoint T (d + 1) yl = p.val.2 :=
    levelPoint_of_coords T p (d + 1) hpd.symm yl (fun σ => by
      have := hyl σ
      rw [hcdef] at this
      simp only at this
      exact_mod_cast this)
  have haΩ : levelPoint T (d + 1) (if false then yl + unit _ 0 else yl) ∈ T.Ω (d + 1) := by
    simp only [Bool.false_eq_true, ite_false]
    rw [hylp, ← hpd]
    exact p.property.2.1.1
  have hRegion := layer_bond_region T W hW hRM hjk 0 yl haΩ
  rw [hylc] at hRegion
  let base := baseOf (hS T) T.mT T.k c (d + 1)
  have hShift0 (x : Fin 4 → ℤ) (σ : Fin 4) : img (hS T) (base 0) 0 (x + Pi.single σ 1) =
      img (hS T) (base 0) 0 x + unit _ σ := by
    simpa only [pow_zero, one_smul] using (img_unit (base 0) (AxialRegular.lat_zero' x) σ).symm
  -- the constants
  have hLpos : (0 : ℝ) < T.L := by exact_mod_cast T.Lpos
  have hL1 : (1 : ℝ) ≤ T.L := by exact_mod_cast T.Lpos
  let K : ℝ := (((2 * hS T + 1 : ℕ) : ℝ) ^ 2)⁻¹
  have hK : K = (((T.L : ℝ)) ^ 2)⁻¹ := by
    change (((2 * hS T + 1 : ℕ) : ℝ) ^ 2)⁻¹ = _
    rw [← L_eq]
  have hK1 : ((((2 * hS T + 1 : ℕ) : ℝ)) ^ (d + 1))⁻¹ = ((T.L : ℝ) ^ (d + 1))⁻¹ := by rw [← L_eq]
  have ha0 : a0 T = sp T.L T.k 0 := by simp [sp, a0]
  let X := supportMoveForm T W A'
  have hU0 : IsGField G U0 := by
    intro ρ z
    change supportedConfigValue T W U ρ z ∈ G.carrier
    unfold supportedConfigValue
    split_ifs
    · exact hUG _
    · exact G.carrier.one_mem
  -- the plaquettes of the region
  have hScale : (T.L : ℝ) ^ 2 * α₀ * K ^ (d + 1) = α₀ * (a0 T / sp T.L T.k d) ^ 2 := by
    have hCancel : (T.L : ℝ) ^ 2 * K = 1 := by
      rw [hK, mul_inv_cancel₀ (pow_ne_zero 2 hLpos.ne')]
    rw [CoreLean.RetainedStraddlingRegularity.fine_ratio_sq T d, ← hK, pow_succ]
    calc (T.L : ℝ) ^ 2 * α₀ * (K ^ d * K) = α₀ * K ^ d * ((T.L : ℝ) ^ 2 * K) := by ring
      _ = α₀ * K ^ d := by rw [hCancel, mul_one]
  have hPlR : ∀ ν' κ x, Lat (Lz (hS T)) 0 x → Rg (hS T) (d + 1) 0 0 x →
      Rg (hS T) (d + 1) 0 0 (x + Pi.single ν' 1) → Rg (hS T) (d + 1) 0 0 (x + Pi.single κ 1) →
      Rg (hS T) (d + 1) 0 0 (x + Pi.single ν' 1 + Pi.single κ 1) →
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
  -- the boxes of the cut-off move, transferred
  have hBl := hBx T.mT T.k (d + 1) 0 hjk hSizeAll c U0 Xl ((T.L : ℝ) ^ 2 * α₀) (2 * ((T.L : ℝ) * α₁)) hU0
    (by positivity) (by positivity) (by linarith) (by linarith) hPlR hXl_lie hXl_norm
  have hTr := boxesGood_transfer (hS T) T.mT T.k (d + 1) 0 hjk hSizeAll c (moveC U0 Xl) (moveC U0 X)
    (fun ρ x _ r₀ r₁ => by
      rw [pow_zero, one_smul] at r₁
      have hs0 := hRegion x r₀
      have hs1 : img (hS T) (base 0) 0 x + unit _ ρ ∈ Zs := by
        rw [← hShift0 x ρ]; exact hRegion _ r₁
      have hb : (ρ, img (hS T) (baseOf (hS T) T.mT T.k c (d + 1) 0) 0 x) ∈ supportBondSet T Zs := ⟨hs0, hs1⟩
      simp only [moveC, Xl, if_pos hb]) hBl
  rw [hpd]
  exact hTr

end CoreLean.RetainedVariational

end
