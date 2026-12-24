module

public import CoreLean.P3B29b
public import CoreLean.P3B26b

@[expose] public section

/-! # `lem:layer-pair`(i), P3B29c: the data of `𝐔` are `G`-valued for real `A'`

For `A'` with values in `𝔤`, the move `a₀A'` is real and agrees on the region of a layer bond of the layer `d + 1` with
its cut-off to `W ∩ Ω_d` (norm `< 2Lα₁L^{-(d+1)}`); `levels_real_moved` gives `M^{d+1}(e^{ia₀A'}U)(c) ∈ G`. For `d + 1 = 0`
the datum is the bond `e^{ia₀A'}U(b) ∈ G` (`exp_mem_of_lie`).
* `supported_data_real`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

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

/-- **The data of `𝐔` are `G`-valued for real `A'`** (see the module documentation). -/
theorem supported_data_real [NeZero N] (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (h : ℕ) (hh : 1 ≤ h) :
    ∃ c : ℝ, 0 < c ∧ ∀ (T : SeqDom), hS T = h → 2 ≤ T.mT → ∀ (W : Set Fine[T]), SupportCollar T W →
      2 * T.L ≤ T.R * T.L ^ T.mM → ∀ (U : SupportedConfig T W N), (∀ b, U b ∈ G.carrier) →
      ∀ (A' : supportBondSet T W → Mat), (∀ b, A' b ∈ G.lieC) →
      ∀ (α₀ α₁ : ℝ), 0 ≤ α₀ → 0 < α₁ → (T.L : ℝ) ^ 2 * α₀ ≤ c → (T.L : ℝ) * α₁ ≤ c →
      (∀ i μ ν x, μ ≠ ν → PlaqIn (T.ef ⁻¹' T.Ω i ∩ W) μ ν x →
        hs ((plaq (supportedConfigValue T W U) μ ν x : Mat) - 1) ≤ α₀ * (a0 T / sp T.L T.k i) ^ 2) →
      (∀ i (b : supportBondSet T W), b.val ∈ supportBondSet T (T.ef ⁻¹' T.Ω i ∩ W) →
        sp T.L T.k i * ‖A' b‖ ≤ α₁) →
      (∀ b, A' b ∈ G.lie) →
      ∀ cb : LBond T, layerData T (supportedConfigValue T W (supportMove U A')) cb ∈ G.carrier := by
  classical
  obtain ⟨cQ, hcQ, hQ⟩ := levels_real_moved G hGc h hh
  refine ⟨cQ / 2, by positivity, ?_⟩
  intro T hTh hmT W hW hRM U hUG A' hA'lie α₀ α₁ hα₀ hα₁ hαc hα₁c hPl hA hreal cb
  subst hTh
  obtain ⟨⟨j, p, μ⟩, hLB⟩ := cb
  have hjk : j ≤ T.k := hLB.1
  let y : Level[T, j] := crd T j p
  have hyp : levelPoint T j y = p := RetainedGauge.levelPoint_crd T hjk hLB.2.1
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
  have hU0G : IsGField G U0 := by
    intro ρ z
    change supportedConfigValue T W U ρ z ∈ G.carrier
    unfold supportedConfigValue
    split_ifs
    · exact hUG _
    · exact G.carrier.one_mem
  have hXreal : ∀ ρ z, supportMoveForm T W A' ρ z ∈ G.lie := by
    intro ρ z
    unfold supportMoveForm
    split_ifs with hb
    · exact G.smul_mem_lie (hreal _) _
    · exact G.zero_mem_lie
  change Mpow (hS T) T.mT T.k (fun _ => True) (fun W : Matˣ => LogM (W : Mat))
    (supportedConfigValue T W (supportMove U A')) j μ y ∈ G.carrier
  rw [supportMove_value]
  -- the cone conditions at `A'`
  rcases Nat.eq_zero_or_pos j with hj0 | hjpos
  · subst hj0
    change moveC U0 (supportMoveForm T W A') μ y ∈ G.carrier
    simp only [moveC]
    exact G.carrier.mul_mem (exp_mem_of_lie G (hXreal μ y)) (hU0G μ y)
  obtain ⟨d, rfl⟩ : ∃ d, j = d + 1 := ⟨j - 1, by omega⟩
  have hyq : levelPoint T (d + 1) (y + unit _ μ) = T.bend (d + 1) p μ := by
    rw [levelPoint_step T hjk, hyp, SFBounds.bend_eq_step]
  obtain ⟨a, haΩ⟩ : ∃ a : Bool, levelPoint T (d + 1) (if a then y + unit _ μ else y) ∈ T.Ω (d + 1) := by
    rcases hLB.2.2.1 with h0 | h1
    · exact ⟨false, by simpa [hyp] using h0⟩
    · refine ⟨true, ?_⟩
      simp only [ite_true]
      rw [hyq, SFBounds.bend_eq_step]
      exact h1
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
  have hXl_real : ∀ ρ z, Xl ρ z ∈ G.lie := by
    intro ρ z
    simp only [Xl]
    split_ifs
    · exact hXreal ρ z
    · exact G.zero_mem_lie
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
  have hXX : ∀ ρ x, Lat (Lz (hS T)) 0 x → Rg (hS T) (d + 1) μ 0 x →
      Rg (hS T) (d + 1) μ 0 (x + Lz (hS T) ^ 0 • Pi.single ρ 1) →
      X ρ (img (hS T) (baseOf (hS T) T.mT T.k c0 (d + 1) 0) 0 x) =
        Xl ρ (img (hS T) (baseOf (hS T) T.mT T.k c0 (d + 1) 0) 0 x) := fun ρ x _ r₀ r₁ => by
    rw [pow_zero, one_smul] at r₁
    have hs0 := hRegion x r₀
    have hs1 : img (hS T) (base 0) 0 x + unit _ ρ ∈ Zs := by
      rw [← hShift0 x ρ]; exact hRegion _ r₁
    have hb : (ρ, img (hS T) (baseOf (hS T) T.mT T.k c0 (d + 1) 0) 0 x) ∈ supportBondSet T Zs := ⟨hs0, hs1⟩
    simp only [Xl, if_pos hb]
  obtain ⟨hLev, -⟩ := hQ T.mT T.k (d + 1) μ hjk hSizeAll c0 U0 Xl X ((T.L : ℝ) ^ 2 * α₀) (2 * ((T.L : ℝ) * α₁))
    hU0G (by positivity) (by positivity) (by linarith) (by linarith) hPlR hXl_real hXl_norm hXX
  have hPow : 0 ≤ Lz (hS T) ^ (d + 1) := pow_nonneg (Lz_pos _).le _
  have hLat : Lat (Lz (hS T)) (d + 1) (0 : Fin 4 → ℤ) := fun σ => dvd_zero _
  have hZero : Rg (hS T) (d + 1) μ (d + 1) (0 : Fin 4 → ℤ) := by
    intro ν
    change -Hw (hS T) (d + 1) (d + 1) ≤ 0 ∧
      (0 : ℤ) ≤ (if ν = μ ∨ ν = μ then Lz (hS T) ^ (d + 1) else 0) + Hw (hS T) (d + 1) (d + 1)
    rw [Hw_self]
    split_ifs <;> simp [hPow]
  have hEnd : Rg (hS T) (d + 1) μ (d + 1) (0 + Lz (hS T) ^ (d + 1) • Pi.single μ 1) := by
    intro ν
    change -Hw (hS T) (d + 1) (d + 1) ≤ (0 + Lz (hS T) ^ (d + 1) • Pi.single μ 1 : Fin 4 → ℤ) ν ∧
      (0 + Lz (hS T) ^ (d + 1) • Pi.single μ 1 : Fin 4 → ℤ) ν ≤
        (if ν = μ ∨ ν = μ then Lz (hS T) ^ (d + 1) else 0) + Hw (hS T) (d + 1) (d + 1)
    rw [Hw_self]
    by_cases hν : ν = μ
    · subst ν
      simp [hPow]
    · simp [hν]
  have H := hLev (d + 1) le_rfl μ 0 hLat hZero hEnd
  have he : img (hS T) (baseOf (hS T) T.mT T.k c0 (d + 1) (d + 1)) (d + 1) 0 = y := by
    have hz0 : qt (hS T) (d + 1) 0 = 0 := by funext σ; simp [qt]
    rw [img, hz0, ofs_zero]
    exact hTop
  rw [he] at H
  exact H

end

end CoreLean.RetainedVariational
