module

public import CoreLean.RetainedLandauBoxPreparation
public import CoreLean.RetainedLandauBoxAxial
public import CoreLean.RetainedLandauBoxRestriction
public import CoreLean.RetainedLandauGaugeTorus

@[expose] public section

/-! The Landau gauge of a box, by passage to the auxiliary torus. -/

namespace CoreLean.RetainedGauge

open Lattices SeqDom SequenceAverages SequenceIndex RelativeAverage RegularAverages SFBounds
open LatticeKappa PairConcrete LevelsBridge
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => Matˣ
local notation "FineN" => SequenceAverages.N0
local notation "Cfg[" S "]" => Config N (FineN S)

omit [NeZero N] in
theorem regular_oneC (S : SeqDom) {G : GaugeGroup N} (hG : G.LieInput) (α : ℝ) (hα : 0 ≤ α) :
    RegularField S hG (oneC : Cfg[S]) α := by
  refine ⟨fun _ _ => G.carrier.one_mem, fun j _ => ⟨?_, ?_⟩⟩
  · intro μ ν x _ _
    rw [plaq_oneC, Units.val_one, sub_self, CoreLean.SupportCont.hs_zero]
    positivity
  · intro μ x _ _
    have H : current (aC S) hG oneC μ x = 0 := by
      unfold current Ds2
      simp [Dbw, curv, plaq_oneC, imW, piProj, Ad]
    rw [H, norm_zero]
    exact div_nonneg hα (pow_nonneg (Lattices.sp_pos S.Lpos _).le _)

omit [NeZero N] in
theorem regWide_oneC (S : SeqDom) (G : GaugeGroup N) (α : ℝ) (hα : 0 ≤ α) :
    S.toDomSeq.RegWide G S.mM (oneC : Cfg[S]) α Set.univ := by
  intro j hj c size hc hE
  refine ⟨fun _ => 1, 0, fun _ _ => G.carrier.one_mem, ?_, ?_, ?_⟩
  · intro μ z hz hz'
    simp only [oneC, one_mul, _root_.inv_one, Pi.zero_apply, smul_zero, expU_zero,
      G.zero_mem_lie, norm_zero, true_and]
    exact div_nonneg (mul_nonneg (div_nonneg (Nat.cast_nonneg _) (by positivity)) hα) (by positivity)
  · intros
    simp only [Pi.zero_apply, sub_self, norm_zero]
    exact div_nonneg (mul_nonneg (div_nonneg (Nat.cast_nonneg _) (by positivity)) hα) (by positivity)
  · intro h
    cases h

-- Choose the block size, separation and smallness cutoffs before the auxiliary box.
/-- The four box estimates hold at every grid exponent above the common
threshold, with any margin separation at least `21 * L`. -/
theorem retained_landau_box_at_least (R : SeqDom) (G : GaugeGroup N)
    (hG : G.LieInput) (hGc : IsClosed G.mats) (hconn : IsConnected (G.carrier : Set GLN)) :
    ∃ mMin : ℕ, ∀ m₁ R₁ : ℕ, mMin ≤ m₁ → 21 * R.L ≤ R₁ →
      RetainedBoxGaugeTheorem hG R.L m₁ R₁ := by
  obtain ⟨mW, r, c₅, B₂, hr, hc₅, hB₂, hLandau⟩ := retained_landau_gauge_torus R G hG hGc hconn
  let L := R.L
  refine ⟨max 2 mW, ?_⟩
  intro m₁ R₁ hm₁ hR₁ hL hOdd hMargin
  let h := hS R
  have hh : 1 ≤ h := by dsimp only [h, hS]; have := R.three_le_L; omega
  have hLp : 0 < L := R.Lpos
  have hLR : 1 ≤ (L : ℝ) := by exact_mod_cast hLp
  have hComplex := AverageHolo.carrier_le_complexified G hGc hconn
  obtain ⟨ρe, K₀, K_A, hρe, hK₀, hKA, hExt⟩ := retained_box_prepare_extension G hG hGc hComplex R₁
  obtain ⟨ρa, C, hρa, hC, hAvg⟩ := retained_box_average_near_one G hGc h hh
  obtain ⟨ρx, hρx, hAxial⟩ := box_axial_of_small_averages G hGc h hh
  let τ := max (R.toContSeq.r1 (1 / 2) (r / 2)) (32 * Real.log L / r)
  obtain ⟨Q, hQ⟩ := exists_nat_ge τ
  let Rq := max R₁ Q
  have hRq : 1 ≤ Rq := (by omega : 1 ≤ R₁).trans (le_max_left _ _)
  obtain ⟨p, hp⟩ := exists_retained_box_auxiliary L m₁ R₁ Rq hL hOdd hMargin hRq
  let q : ℝ := (L : ℝ) ^ p
  have hq : 1 ≤ q := one_le_pow₀ hLR
  let K₁ := C * K_A
  let K := ((L : ℝ) ^ m₁ + 1) * K₀ + K₁
  let D := 1 + K_A + K₁ + K
  have hK₁ : 0 ≤ K₁ := mul_nonneg hC hKA
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hD : 0 < D := by dsimp [D]; positivity
  let c := min ρe (min (ρa / D) (min (ρx / D) (c₅ / D)))
  refine ⟨c, q ^ 3 * (B₂ * (K₀ + K₁)), lt_min hρe
    (lt_min (div_pos hρa hD) (lt_min (div_pos hρx hD) (div_pos hc₅ hD))), by positivity, ?_⟩
  intro k j hj B M' hCell hLong width P Pe a₀ a U α hα hαc hUG hUP hUJ
  let active := j - p
  obtain ⟨S, hSL, hSk, hSM, hSR, hLarge, hPeriod, hInj, hP, hRoom, hEmpty, hRatio⟩ := hp B k j hj
  have hAct : active ≤ j := Nat.sub_le _ _
  have hActK : active ≤ S.k := hAct.trans (by simpa only [hSk] using hj)
  have hSeq : hS S = h := by simp [hS, hSL, L, h]
  have hRbig : 21 * S.L ≤ S.R := by rw [hSL, hSR]; exact hR₁.trans (le_max_left _ _)
  have hMbig : mW ≤ S.mM := by rw [hSM]; exact (le_max_right _ _).trans hm₁
  have hM₂ : 2 ≤ S.mM := by rw [hSM]; exact (le_max_left _ _).trans hm₁
  have hRM : S.L ≤ S.R * S.L ^ S.mM :=
    (by omega : S.L ≤ S.R).trans (Nat.le_mul_of_pos_right _ (pow_pos S.Lpos _))
  have hQ' : (Q : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by
    have hNat : Q ≤ S.R := by rw [hSR]; exact le_max_right _ _
    exact_mod_cast (hNat.trans (Nat.le_mul_of_pos_right _ (pow_pos S.Lpos _)))
  have hSum (m : ℕ) (_ : m ≤ S.k) : (S.truncate m).toContSeq.r1 (1 / 2) (r / 2) ≤
      ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by
    rw [r1_congr (show (S.truncate m).L = R.L from hSL) (1 / 2) (r / 2)]
    exact (le_max_left _ _).trans (hQ.trans hQ')
  have hLog : 32 * Real.log S.L / r ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by
    calc
      _ = 32 * Real.log L / r := by rw [hSL]
      _ ≤ τ := le_max_right _ _
      _ ≤ _ := hQ.trans hQ'
  have hWidth : S.L ^ (S.mM + j) = width := by rw [hSL, hSM]
  have ha₀ : a0 S = a₀ := by change eta S.L S.k = eta R.L k; rw [hSL, hSk]
  have ha : sp S.L S.k j = a := by change sp S.L S.k j = sp R.L k j; rw [hSL, hSk]
  have hM' : S.L ^ S.mM ≤ M' := by
    obtain ⟨μ, hμ⟩ := hLong
    rw [hSL, hSM, ← hμ]
    exact Nat.le_mul_of_pos_left _ (B.cells_pos μ)
  have hExt' := hExt S B j active M' hAct (by simpa [hSL, hSM] using hCell) hM'
  dsimp only at hExt'
  rw [hWidth, ha₀, ha] at hExt'
  obtain ⟨w, A₀, hw, hA₀, hW, hA₀Norm, hReg⟩ := hExt' hEmpty hPeriod hRoom
    U α hα (hαc.trans (min_le_left _ _)) hUG hUP hUJ
  let W := gaugedCoverExtension Pe U w
  let s := (M' : ℝ) * α
  let t := K_A * s
  let α₀ := K₀ * s
  let α₁ := K₁ * s
  have hs : 0 ≤ s := by positivity
  have hBudget (F ρ : ℝ) (hF : F ≤ D) (hρ : c ≤ ρ / D) : F * s ≤ ρ :=
    (mul_le_mul_of_nonneg_right hF hs).trans (by
      have H := (le_div_iff₀ hD).1 (hαc.trans hρ)
      change D * ((M' : ℝ) * α) ≤ ρ
      rwa [mul_comm])
  have hta : t ≤ ρa := hBudget K_A ρa (by dsimp [D]; linarith)
    ((min_le_right _ _).trans (min_le_left _ _))
  have hα₁x : α₁ ≤ ρx := hBudget K₁ ρx (by dsimp [D]; linarith)
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hBudget₅ : ((S.L : ℝ) ^ S.mM + 1) * α₀ + α₁ ≤ c₅ := by
    rw [hSM, show (S.L : ℝ) = L by exact_mod_cast hSL]
    have H := hBudget K c₅ (by dsimp [D]; linarith)
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    convert H using 1 <;> dsimp [K, α₀, α₁] <;> ring
  have hAvgs (n : ℕ) (hn : n ≤ active) :
      IsGField G (averaged S W n) ∧ ∀ μ y, ‖(averaged S W n μ y : Mat) - 1‖ ≤ α₁ := by
    have hPow : ((S.L : ℝ) ^ n)⁻¹ ≥ ((S.L : ℝ) ^ j)⁻¹ := by
      apply inv_anti₀ (pow_pos (by exact_mod_cast S.Lpos : 0 < (S.L : ℝ)) _)
      apply pow_le_pow_right₀ (by exact_mod_cast S.Lpos)
      exact hn.trans hAct
    have h := hAvg S hSeq (hn_of_mM S hM₂) A₀ hA₀ n (hn.trans hActK) t (by positivity) hta
      (fun μ x => (hA₀Norm μ x).trans (mul_le_mul_of_nonneg_left hPow (by positivity)))
    rw [hW] at h
    refine ⟨fun μ y => (h μ y).1, fun μ y => (h μ y).2.trans_eq (by dsimp [t, α₁, K₁]; ring)⟩
  obtain ⟨u₁, hu₁, hAx, hData⟩ := hAxial S hSeq hRM active hEmpty W α₁ (by positivity) hα₁x hAvgs
  have hData' (c : SequenceIndex.LBond S) :
      ‖((layerData S (W.gauge u₁) c * (layerData S oneC c)⁻¹ : GLN) : Mat) - 1‖ ≤ α₁ := by
    have hOne : layerData S (oneC : Cfg[S]) c = 1 := by simp [layerData, averaged_oneC, oneC]
    simpa only [hOne, _root_.inv_one, mul_one] using hData c
  have hTorus := hLandau S hSL hMbig hRbig hLarge hSum hLog oneC (W.gauge u₁) α₀ α₁
    (by positivity) (by positivity) (regular_oneC S hG α₀ (by positivity))
    (hReg.gauge hComplex u₁ hu₁) (fun m _ => regWide_oneC (S.truncate m) G α₀ (by positivity)) hAx hData' hBudget₅
  have hInj' : Set.InjOn (reduceCover (FineN S)) Pe :=
    hInj.mono (B.fineSites_mono_margin width (Nat.le_succ _))
  obtain ⟨u, A, hu, hA, hEq, hBounds⟩ := boxGauge_restrict_torus S G hG U P Pe hInj' w u₁ hw hu₁
    active hActK hP a q (α₀ + α₁) B₂ (Lattices.sp_pos (k := k) hLp j).le hq
    (by simpa only [ha.symm, hSL, hSk, q] using hRatio) (by positivity) hB₂ hTorus
  refine ⟨u, A, hu, hA, ?_, ?_⟩
  · simpa only [ha₀] using hEq
  · have H : q ^ 3 * (B₂ * (α₀ + α₁)) = q ^ 3 * (B₂ * (K₀ + K₁)) * M' * α := by
      dsimp [α₀, α₁, s]
      ring
    rwa [ha₀, H] at hBounds

/-- `prop:landau-variants` at the retained propagator block size, with the four
estimates taken on the original covering rectangle. -/
theorem retained_landau_box (R : SeqDom) (G : GaugeGroup N)
    (hG : G.LieInput) (hGc : IsClosed G.mats) (hconn : IsConnected (G.carrier : Set GLN)) :
    ∃ m₁ : ℕ, RetainedBoxGaugeTheorem hG R.L m₁ (21 * R.L) := by
  obtain ⟨mMin, hBox⟩ := retained_landau_box_at_least R G hG hGc hconn
  exact ⟨mMin, hBox mMin (21 * R.L) le_rfl le_rfl⟩

end

end CoreLean.RetainedGauge
