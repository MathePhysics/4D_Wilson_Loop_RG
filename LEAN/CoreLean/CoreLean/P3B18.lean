module

public import CoreLean.P3B17
public import CoreLean.P3B13a

@[expose] public section

/-! # `lem:layer-pair`(i), P3B18: the deviation with values in `𝔤^c`

`mpow_region_congr`: the average `M^n(U)(c)` of a bond `c` of the level `n` depends only on the values of `U` on the
bonds of the region of `c` (the two blocks of order `n` of its ends; `avgM_local`, `rq_box_site`).
`supported_deviation_lieC`: `supported_deviation` with `A ∈ 𝔤^c`, for `A'` with values in `𝔤^c` and `α₁ > 0`
(`levels_moved_deviation_lieC`, which needs the global bound `‖X‖_∞ < tL^{-n}`: the move is cut off to the bonds of
`W ∩ Ω_d`, on which `a₀‖A'‖ ≤ α₁L^{-d}`, and the cut-off does not change the average of `c`). -/

open Matrix NormedSpace Filter Topology Metric
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.RetainedRegionalRegularAverages

open LatticePaths LatticeKappa BlockPaths RegularAverages RelativeAverage
  MultiscaleAverages LevelsBridge AxialStraightLattice BoxGeometry AverageHolo MeanTransports AxialReference
  StraightExtension

variable {N : ℕ}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => Matˣ
local notation "loga" => (fun W : GLN => LogM (W : Mat))

/-- **The average of a bond depends only on its region.** -/
theorem mpow_region_congr [NeZero N] (h m k nl : ℕ) (μ : Fin 4) (hnl : nl ≤ k)
    (hSize : ∀ l < nl, 4 * h + 4 ≤ nn h m k l) (c0 : Fin 4 → ℤ) (U U' : Config N (nn h m k 0))
    (hUU : ∀ ρ x, Lat (Lz h) 0 x → Rg h nl μ 0 x → Rg h nl μ 0 (x + Lz h ^ 0 • Pi.single ρ 1) →
      U ρ (img h (baseOf h m k c0 nl 0) 0 x) = U' ρ (img h (baseOf h m k c0 nl 0) 0 x)) :
    Mpow h m k (fun _ => True) loga U nl μ (baseOf h m k c0 nl nl) =
      Mpow h m k (fun _ => True) loga U' nl μ (baseOf h m k c0 nl nl) := by
  let V := Mpow h m k (fun _ => True) loga U
  let W := Mpow h m k (fun _ => True) loga U'
  let base := baseOf h m k c0 nl
  have hAll : ∀ j ≤ nl, ∀ ν x, Lat (Lz h) j x → Rq h nl μ μ j x →
      Rq h nl μ μ j (x + Lz h ^ j • Pi.single ν 1) →
      V j ν (img h (base j) j x) = W j ν (img h (base j) j x) := by
    intro j
    induction j with
    | zero =>
      intro _ ν x hx r₀ r₁
      exact hUU ν x hx r₀ r₁
    | succ j ih =>
      intro hj ν x hx r₀ r₁
      have hj' : j < nl := hj
      have hDim := hSize j hj'
      have hEq : avgM (V j) (img h (base j) j x) ν h =
          avgM (W j) (img h (base j) j x) ν h := by
        apply avgM_local (by omega : 4 * h + 2 ≤ nn h m k j)
        intro κ z hz hz'
        obtain ⟨x', hx', s₀, s₁, rfl⟩ := rq_box_site hDim (base j) hx r₀ r₁
          (show BoxBond (img h (base j) j x) h ν κ z from ⟨hz, hz'⟩)
        exact ih (Nat.le_of_lt hj') κ x' hx' s₀ s₁
      exact (mpow_level h m k U c0 nl j hj' (hj'.trans_le hnl) ν x hx).trans
        (hEq.trans (mpow_level h m k U' c0 nl j hj' (hj'.trans_le hnl) ν x hx).symm)
  have hPow : 0 ≤ Lz h ^ nl := pow_nonneg (Lz_pos h).le _
  have hLat : Lat (Lz h) nl (0 : Fin 4 → ℤ) := fun σ => dvd_zero _
  have hZero : Rq h nl μ μ nl (0 : Fin 4 → ℤ) := by
    intro ν
    change -Hw h nl nl ≤ 0 ∧ (0 : ℤ) ≤ (if ν = μ ∨ ν = μ then Lz h ^ nl else 0) + Hw h nl nl
    rw [Hw_self]
    split_ifs <;> simp [hPow]
  have hEnd : Rq h nl μ μ nl (0 + Lz h ^ nl • Pi.single μ 1) := by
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
  have H := hAll nl le_rfl μ 0 hLat hZero hEnd
  rw [he] at H
  exact H

end CoreLean.RetainedRegionalRegularAverages

end


namespace CoreLean.RetainedVariational

open Lattices SeqDom SequenceAverages SequenceIndex MultiscaleAverages
  RetainedGauge RetainedInteriorStraddling RelativeAverage AxialReference LatticePaths
  RegularAverages BlockPaths LatticeKappa RetainedInteriorParentChain Metric
  RetainedStraddlingRegularity RetainedRegionalRegularAverages RetainedAxialSmallness WalkLocal
  AxialStraightLattice BoxGeometry RetainedCloseTransports LevelsBridge AverageHolo PairConcrete
  RetainedSmallField BlockFormDirichlet
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Cfg[" S "]" => Config N (SequenceAverages.N0 S)
local notation "Fine[" S "]" => Site (SequenceAverages.N0 S)
local notation "Level[" S ", " j "]" => Site (nn (hS S) (SeqDom.mT S) (SeqDom.k S) j)
local notation "Torus[" S "]" => Tor (ellT (SeqDom.L S) (SeqDom.mT S))

/-- **The deviation on the layer bonds of a support, with values in `𝔤^c`** (see the module documentation). -/
theorem supported_deviation_lieC [NeZero N] (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats) (h : ℕ)
    (hh : 1 ≤ h) :
    ∃ c K : ℝ, 0 < c ∧ 0 ≤ K ∧ ∀ (T : SeqDom), hS T = h → ∀ (W : Set Fine[T]), SupportCollar T W →
      2 * T.L ≤ T.R * T.L ^ T.mM → 2 ≤ T.mT → ∀ (U : SupportedConfig T W N), (∀ b, U b ∈ G.carrier) →
      ∀ (A' : supportBondSet T W → Mat), (∀ b, A' b ∈ G.lieC) →
      ∀ (α₀ α₁ : ℝ), 0 ≤ α₀ → 0 < α₁ → (T.L : ℝ) ^ 2 * α₀ ≤ c →
      (T.L : ℝ) * α₁ ≤ c →
      (∀ i μ ν x, μ ≠ ν → PlaqIn (T.ef ⁻¹' T.Ω i ∩ W) μ ν x →
        hs ((plaq (supportedConfigValue T W U) μ ν x : Mat) - 1) ≤ α₀ * (a0 T / sp T.L T.k i) ^ 2) →
      (∀ i (b : supportBondSet T W), b.val ∈ supportBondSet T (T.ef ⁻¹' T.Ω i ∩ W) →
        sp T.L T.k i * ‖A' b‖ ≤ α₁) →
      ∀ cb ∈ retainedLayerBonds T (T.ef '' W), ∃ A ∈ G.lieC,
        layerData T (supportedConfigValue T W (supportMove U A')) cb =
          expU (Complex.I • A) * layerData T (supportedConfigValue T W U) cb ∧
        ‖A‖ ≤ K * ((T.L : ℝ) * α₁) := by
  classical
  obtain ⟨c, Ko, hc, hKo, hDev⟩ := levels_moved_deviation_lieC G hGc h hh
  refine ⟨c / 2, 2 * Ko + 1, by positivity, by linarith, ?_⟩
  intro T hTh W hW hRM hmT U hUG A' hA'lie α₀ α₁ hα₀ hα₁' hαc hα₁c hPl hA cb hcb
  have hα₁ : 0 ≤ α₁ := hα₁'.le
  subst hTh
  have hInj : Function.Injective T.ef := fun x y h =>
    (crd_zero_emb T x).symm.trans ((congrArg (crd T 0) h).trans (crd_zero_emb T y))
  have hLpos : (0 : ℝ) < T.L := by exact_mod_cast T.Lpos
  have hL1 : (1 : ℝ) ≤ T.L := by exact_mod_cast T.Lpos
  have ha0 : a0 T = sp T.L T.k 0 := by simp [sp, a0]
  have hnormX (ρ : Fin 4) (x : Fine[T]) (b : supportBondSet T W) (hb : b.val = (ρ, x)) :
      ‖supportMoveForm T W A' ρ x‖ ≤ a0 T * ‖A' b‖ := by
    obtain ⟨⟨ρ', x'⟩, hb'⟩ := b
    simp only at hb
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hb
    unfold supportMoveForm
    rw [dif_pos hb', norm_smul]
    simp [aC, abs_of_pos (a0_pos T)]
  have hnormX0 (ρ : Fin 4) (x : Fine[T]) (hb : (ρ, x) ∉ supportBondSet T W) :
      supportMoveForm T W A' ρ x = 0 := by
    unfold supportMoveForm
    rw [dif_neg hb]
  obtain ⟨⟨j, p, μ⟩, hLB⟩ := cb
  obtain ⟨hp, hq⟩ := hcb
  change p ∈ T.ef '' W at hp
  change T.bend j p μ ∈ T.ef '' W at hq
  have hjk : j ≤ T.k := hLB.1
  let y : Level[T, j] := crd T j p
  have hyp : levelPoint T j y = p := RetainedGauge.levelPoint_crd T hjk hLB.2.1
  have hyq : levelPoint T j (y + unit _ μ) = T.bend j p μ := by
    rw [levelPoint_step T hjk, hyp, SFBounds.bend_eq_step]
  let U0 := supportedConfigValue T W U
  let X := supportMoveForm T W A'
  have hXlie : ∀ ρ z, X ρ z ∈ G.lieC := by
    intro ρ z
    change supportMoveForm T W A' ρ z ∈ G.lieC
    unfold supportMoveForm
    split_ifs with hb
    · exact (GaugeGroup.lieCSubmodule hG).smul_mem _ (hA'lie _)
    · exact (GaugeGroup.lieCSubmodule hG).zero_mem
  have hU0 : IsGField G U0 := by
    intro ρ x
    change supportedConfigValue T W U ρ x ∈ G.carrier
    unfold supportedConfigValue
    split_ifs
    · exact hUG _
    · exact G.carrier.one_mem
  rw [supportMove_value]
  show ∃ A ∈ G.lieC, averaged T (moveC U0 X) j μ y = expU (Complex.I • A) * averaged T U0 j μ y ∧
    ‖A‖ ≤ (2 * Ko + 1) * ((T.L : ℝ) * α₁)
  rcases Nat.eq_zero_or_pos j with hj0 | hjpos
  · -- the layer `0`: `A = a₀A'(c)`
    subst hj0
    refine ⟨X μ y, hXlie μ y, rfl, ?_⟩
    have hyW : y ∈ W := by
      obtain ⟨w, hwW, he⟩ := hp
      have : w = y := hInj (he.trans hyp.symm)
      exact this ▸ hwW
    have hy1W : y + unit _ μ ∈ W := by
      obtain ⟨w, hwW, he⟩ := hq
      have : w = y + unit _ μ := hInj (he.trans hyq.symm)
      exact this ▸ hwW
    have hbW : (μ, y) ∈ supportBondSet T W := ⟨hyW, hy1W⟩
    have hΩ (z : Fine[T]) : z ∈ T.ef ⁻¹' T.Ω 0 := by
      change T.ef z ∈ T.Ω 0
      rw [T.Ω_zero]; trivial
    have hb0 : (μ, y) ∈ supportBondSet T (T.ef ⁻¹' T.Ω 0 ∩ W) := ⟨⟨hΩ _, hyW⟩, ⟨hΩ _, hy1W⟩⟩
    have h1 := hnormX μ y ⟨(μ, y), hbW⟩ rfl
    have h2 := hA 0 ⟨(μ, y), hbW⟩ hb0
    rw [← ha0] at h2
    calc ‖X μ y‖ ≤ a0 T * ‖A' ⟨(μ, y), hbW⟩‖ := h1
      _ ≤ α₁ := h2
      _ ≤ (T.L : ℝ) * α₁ := le_mul_of_one_le_left hα₁ hL1
      _ ≤ (2 * Ko + 1) * ((T.L : ℝ) * α₁) := le_mul_of_one_le_left (by positivity) (by linarith)
  · -- the layers `j ≥ 1`
    obtain ⟨d, rfl⟩ : ∃ d, j = d + 1 := ⟨j - 1, by omega⟩
    let hS' := hS T
    let K : ℝ := (((2 * hS T + 1 : ℕ) : ℝ) ^ 2)⁻¹
    have hK : K = (((T.L : ℝ)) ^ 2)⁻¹ := by
      change (((2 * hS T + 1 : ℕ) : ℝ) ^ 2)⁻¹ = _
      rw [← L_eq]
    have hK1 : ((((2 * hS T + 1 : ℕ) : ℝ)) ^ (d + 1))⁻¹ = ((T.L : ℝ) ^ (d + 1))⁻¹ := by rw [← L_eq]
    have hSize : ∀ l < d + 1, 4 * hS T + 4 ≤ nn (hS T) T.mT T.k l := by
      intro l hl
      have hExp : 2 ≤ T.mT + (T.k - l) := by have := T.one_le_mT; omega
      have hPow := Nat.pow_le_pow_right T.Lpos hExp
      have hL := L_eq T
      have h3 := T.three_le_L
      change 4 * hS T + 4 ≤ nn (hS T) T.mT T.k l
      rw [nn, ← L_eq]
      nlinarith only [hL, h3, hPow]
    have hTop : baseOf (hS T) T.mT T.k (fun σ => (y σ).val) (d + 1) (d + 1) = y := by
      funext σ
      simp [baseOf]
    have hsp : sp T.L T.k (d + 1) = T.L * sp T.L T.k d := by
      simp only [Lattices.sp, pow_succ]; ring
    have hspd := Lattices.sp_pos (k := T.k) T.Lpos d
    have hRMr : 2 * (T.L : ℝ) ≤ ((T.R * T.L ^ T.mM : ℕ) : ℝ) := by exact_mod_cast hRM
    -- an end of `c` in `Ω_{d+1}`
    obtain ⟨a, haΩ⟩ : ∃ a : Bool, levelPoint T (d + 1) (if a then y + unit _ μ else y) ∈ T.Ω (d + 1) := by
      rcases hLB.2.2.1 with h0 | h1
      · exact ⟨false, by simpa [hyp] using h0⟩
      · refine ⟨true, ?_⟩
        simp only [ite_true]
        rw [hyq, SFBounds.bend_eq_step]
        exact h1
    -- the region of `c` lies in `W ∩ Ω_d`
    let base := baseOf (hS T) T.mT T.k (fun σ => (y σ).val) (d + 1)
    have hRegion (x : Fin 4 → ℤ) (hx : Rg (hS T) (d + 1) μ 0 x) :
        img (hS T) (base 0) 0 x ∈ T.ef ⁻¹' T.Ω d ∩ W := by
      have hdist := bond_region_distance T hjk μ y x hx a
      set s := img (hS T) (base 0) 0 x
      have hsΩ : T.ef s ∈ T.Ω d := by
        rcases Nat.eq_zero_or_pos d with hd0 | hd
        · rw [hd0, T.Ω_zero]; trivial
        · by_contra hns
          have hk : d < T.k := by omega
          have hsep := T.sep d hd hk ⟨_, hns⟩ ⟨_, haΩ⟩
          have h2 := setDist_le (show T.ef s ∈ (T.Ω d)ᶜ from hns) haΩ
          have h3 : 3 / 2 * sp T.L T.k (d + 1) < ((T.R * T.L ^ T.mM : ℕ) : ℝ) * sp T.L T.k d := by
            rw [hsp]; nlinarith
          linarith
      refine ⟨hsΩ, ?_⟩
      rcases Nat.eq_zero_or_pos d with hd0 | hd
      · subst hd0
        refine hW s _ haΩ (hdist.trans ?_)
        have := Lattices.sp_pos (k := T.k) T.Lpos 1
        linarith
      · refine hW s (T.ef s) (T.Ω_anti (by omega) hsΩ) ?_
        rw [dist_self]
        exact mul_nonneg (by norm_num) (Lattices.sp_pos T.Lpos _).le
    have hShift0 (x : Fin 4 → ℤ) (σ : Fin 4) : img (hS T) (base 0) 0 (x + Pi.single σ 1) =
        img (hS T) (base 0) 0 x + unit _ σ := by
      simpa only [pow_zero, one_smul] using (img_unit (base 0) (AxialRegular.lat_zero' x) σ).symm
    -- the plaquettes of the region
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
    -- the move cut off to the bonds of `W ∩ Ω_d`
    let Z := T.ef ⁻¹' T.Ω d ∩ W
    let Xl : Fin 4 → Fine[T] → Mat := fun ρ z => if (ρ, z) ∈ supportBondSet T Z then X ρ z else 0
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
        have h1 := hnormX ρ z ⟨_, hbW⟩ rfl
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
    -- the cut-off does not change the average of `c`
    have hcongr := mpow_region_congr (hS T) T.mT T.k (d + 1) μ hjk hSize (fun σ => (y σ).val)
      (moveC U0 X) (moveC U0 Xl) (fun ρ x _ r₀ r₁ => by
        rw [pow_zero, one_smul] at r₁
        have hs0 := hRegion x r₀
        have hs1 : img (hS T) (base 0) 0 x + unit _ ρ ∈ Z := by
          rw [← hShift0 x ρ]; exact hRegion _ r₁
        have hb : (ρ, img (hS T) (baseOf (hS T) T.mT T.k (fun σ => (y σ).val) (d + 1) 0) 0 x) ∈
            supportBondSet T Z := ⟨hs0, hs1⟩
        simp only [moveC, Xl, if_pos hb])
    have hSizeAll : ∀ l, 4 * hS T + 4 ≤ nn (hS T) T.mT T.k l := by
      intro l
      have hExp : 2 ≤ T.mT + (T.k - l) := by omega
      have hPow := Nat.pow_le_pow_right T.Lpos hExp
      have hL := L_eq T
      have h3 := T.three_le_L
      change 4 * hS T + 4 ≤ nn (hS T) T.mT T.k l
      rw [nn, ← L_eq]
      nlinarith only [hL, h3, hPow]
    obtain ⟨A, hAlie, hAeq, hAn⟩ := hDev T.mT T.k (d + 1) μ hjk hSizeAll (fun σ => (y σ).val) U0 Xl
      ((T.L : ℝ) ^ 2 * α₀) (2 * ((T.L : ℝ) * α₁)) hU0 (by positivity) (by positivity)
      (by linarith) (by linarith) hPlR hXl_lie hXl_norm
    rw [hTop] at hAeq hcongr
    refine ⟨A, hAlie, hcongr.trans hAeq, hAn.trans ?_⟩
    have : 0 ≤ (T.L : ℝ) * α₁ := by positivity
    nlinarith

end

end CoreLean.RetainedVariational
