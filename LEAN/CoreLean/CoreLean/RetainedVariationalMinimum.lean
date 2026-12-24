module

public import CoreLean.RetainedVariationalStationarity
public import CoreLean.RetainedBaseFieldBounds
public import Mathlib.Analysis.Calculus.LocalExtr.Basic

@[expose] public section

/-! Strict regularity and the first variation at a retained minimum. -/

namespace CoreLean.RetainedVariational

open Lattices SeqDom SequenceAverages SequenceIndex PairConcrete RetainedGauge
  LatticeKappa LatticePaths BlockHolonomies ConcretePairing RelativeAverage Filter Topology
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => Matˣ
local notation "Fine[" S "]" => Site (SequenceAverages.N0 S)
local notation "Cfg[" S "]" => Config N (SequenceAverages.N0 S)

private theorem continuous_config_val (S : SeqDom) (b : Bond (SequenceAverages.N0 S)) :
    Continuous (fun U : Cfg[S] => U.val b) := by
  have hRead (μ : Fin 4) (x : Fine[S]) : Continuous (fun U : Cfg[S] => U μ x) :=
    (continuous_apply x).comp (continuous_apply μ)
  by_cases hb : b.pos
  · simpa only [Config.val, ite_eq_left hb] using hRead b.dir b.site
  · have hInv : Continuous (fun U : Cfg[S] => (U b.dir (b.site - unit _ b.dir))⁻¹) :=
      (continuous_inv : Continuous (fun g : GLN => g⁻¹)).comp (hRead b.dir (b.site - unit _ b.dir))
    simpa only [Config.val, ite_eq_right hb] using hInv

private theorem continuous_config_hol (S : SeqDom) (p : List (Bond (SequenceAverages.N0 S))) :
    Continuous (fun U : Cfg[S] => U.hol p) := by
  induction p with
  | nil => exact continuous_const
  | cons b p ih =>
    change Continuous (fun U : Cfg[S] => U.val b * U.hol p)
    exact (continuous_config_val S b).mul ih

private theorem continuous_curv_at_plaquette (S : SeqDom) {G : GaugeGroup N} (hG : G.LieInput)
    (i j : Fin 4) (x : Fine[S]) : Continuous (fun U : Cfg[S] => curv (aC S) hG U i j x) := by
  have hPl : Continuous (fun U : Cfg[S] => plaq U i j x) := continuous_config_hol S (plaqPath i j x)
  have hIm : Continuous (fun U : Cfg[S] => imW (plaq U i j x)) := by
    simp only [imW]
    exact ((Units.continuous_val.comp hPl).sub (Units.continuous_coe_inv.comp hPl)).const_smul
      (1 / (2 * Complex.I) : ℂ)
  have hPi : Continuous (fun X : Mat => piProj hG X) := (piL hG).continuous
  have h : Continuous (fun U : Cfg[S] => piProj hG (imW (plaq U i j x))) := hPi.comp hIm
  exact h.const_smul (((aC S)^2)⁻¹)

private theorem continuous_current_at_bond (S : SeqDom) {G : GaugeGroup N} (hG : G.LieInput)
    (μ : Fin 4) (x : Fine[S]) : Continuous (fun U : Cfg[S] => current (aC S) hG U μ x) := by
  simp only [current, Ds2]
  refine continuous_finsetSum _ fun ν _ => ?_
  by_cases hn : ν = μ
  · simp only [ite_eq_right (not_not_intro hn)]
    exact continuous_const
  simp only [ite_eq_left hn, Dbw]
  let b : Bond (SequenceAverages.N0 S) := ⟨x, ν, false⟩
  have hV := continuous_config_val (N := N) S b
  have hCurv := continuous_curv_at_plaquette S hG ν μ (x - unit _ ν)
  have hAd : Continuous (fun U : Cfg[S] => Ad (U.val b) (curv (aC S) hG U ν μ (x - unit _ ν))) :=
    ((Units.continuous_val.comp hV).mul hCurv).mul (Units.continuous_coe_inv.comp hV)
  exact (hAd.sub (continuous_curv_at_plaquette S hG ν μ x)).const_smul ((aC S)⁻¹)

private theorem continuous_hs_matrix : Continuous (hs : Mat → ℝ) := by
  refine (LipschitzWith.of_dist_le_mul (K := 1) (f := hs) fun X Y => ?_).continuous
  rw [Real.dist_eq, dist_eq_norm, NNReal.coe_one, one_mul, abs_le]
  have hx := hs_add_le (X - Y) Y
  rw [sub_add_cancel] at hx
  have hy := hs_add_le (Y - X) X
  rw [sub_add_cancel, SupportCont.hs_sub_comm Y X] at hy
  have h := hs_le_opNorm (NeZero.pos N) (X - Y)
  constructor <;> linarith only [hx, hy, h]

theorem action_im_zero_of_real (S : SeqDom) (G : GaugeGroup N) {U : Cfg[S]}
    (hU : IsGField G U) : (action U).im = 0 := by
  change Complex.imCLM (action U) = 0
  simp only [action, map_sum]
  refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun μ _ => Finset.sum_eq_zero fun ν _ => ?_
  by_cases hμν : μ < ν
  · rw [ite_eq_left hμν]
    change (1 - ntr (reW (plaq U μ ν x))).im = 0
    let W := plaq U μ ν x
    have hWU : IsU W := plaq_mem_unitary (fun i z => G.unitary _ (hU i z)) μ ν x
    have hStar : ((W⁻¹ : GLN) : Mat) = Matrix.conjTranspose (W : Mat) := inv_val_eq_star hWU
    change (1 - ntr (reW W)).im = 0
    rw [reW, hStar, ntr_smul, ntr_add', ntr_conjTranspose]
    have hHalf : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by norm_num
    rw [hHalf]
    simp [Complex.sub_im, Complex.mul_im, Complex.add_im]
  · rw [ite_eq_right hμν, map_zero]

private def localRegularityBounds (S : SeqDom) {G : GaugeGroup N} (hG : G.LieInput)
    (plaquettes : ℕ → Set (Fin 4 × Fin 4 × Fine[S]))
    (bonds : ℕ → Set (Fin 4 × Fine[S])) (U : Cfg[S]) (α : ℝ) : Prop :=
  ∀ j ≤ S.k,
    (∀ p ∈ plaquettes j,
      hs ((plaq U p.1 p.2.1 p.2.2 : Mat) - 1) ≤ α * (a0 S / sp S.L S.k j)^2) ∧
    ∀ b ∈ bonds j, ‖current (aC S) hG U b.1 b.2‖ ≤ α / (sp S.L S.k j)^3

private theorem eventually_local_bounds_of_margin (S : SeqDom) {G : GaugeGroup N} (hG : G.LieInput)
    (plaquettes : ℕ → Set (Fin 4 × Fin 4 × Fine[S]))
    (bonds : ℕ → Set (Fin 4 × Fine[S])) (U : Cfg[S]) {α β : ℝ}
    (hU : localRegularityBounds S hG plaquettes bonds U β) (hβα : β < α)
    (Γ : ℝ → Cfg[S]) (hΓ₀ : Γ 0 = U) (hΓ : ContinuousAt Γ 0) :
    ∀ᶠ t : ℝ in 𝓝 0, localRegularityBounds S hG plaquettes bonds (Γ t) α := by
  let P (j : Fin (S.k + 1)) := plaquettes j.val
  let B (j : Fin (S.k + 1)) := bonds j.val
  have hPlaquettes : ∀ᶠ t : ℝ in 𝓝 0, ∀ j : Fin (S.k + 1), ∀ p : ↥(P j),
      hs ((plaq (Γ t) p.val.1 p.val.2.1 p.val.2.2 : Mat) - 1) ≤ α * (a0 S / sp S.L S.k j.val)^2 := by
    refine eventually_all.2 fun j => eventually_all.2 fun p => ?_
    have hj : j.val ≤ S.k := Nat.lt_succ_iff.mp j.isLt
    have hPl : Continuous (fun V : Cfg[S] => (plaq V p.val.1 p.val.2.1 p.val.2.2 : Mat)) :=
      Units.continuous_val.comp (continuous_config_hol S (plaqPath p.val.1 p.val.2.1 p.val.2.2))
    have hDelta : Continuous (fun V : Cfg[S] => (plaq V p.val.1 p.val.2.1 p.val.2.2 : Mat) - 1) :=
      hPl.sub continuous_const
    have hComp : Continuous (fun V : Cfg[S] => hs ((plaq V p.val.1 p.val.2.1 p.val.2.2 : Mat) - 1)) :=
      continuous_hs_matrix.comp hDelta
    have hc := hComp.continuousAt.comp hΓ
    have hStrict : hs ((plaq (Γ 0) p.val.1 p.val.2.1 p.val.2.2 : Mat) - 1) <
        α * (a0 S / sp S.L S.k j.val)^2 := by
      rw [hΓ₀]
      have hFactor := pow_pos (div_pos (a0_pos S) (Lattices.sp_pos (k := S.k) S.Lpos j.val)) 2
      exact ((hU j.val hj).1 p.val p.property).trans_lt
        (mul_lt_mul_of_pos_right hβα hFactor)
    exact (hc.eventually_lt continuousAt_const hStrict).mono fun _ ht => ht.le
  have hCurrents : ∀ᶠ t : ℝ in 𝓝 0, ∀ j : Fin (S.k + 1), ∀ p : ↥(B j),
      ‖current (aC S) hG (Γ t) p.val.1 p.val.2‖ ≤ α / (sp S.L S.k j.val)^3 := by
    refine eventually_all.2 fun j => eventually_all.2 fun p => ?_
    have hj : j.val ≤ S.k := Nat.lt_succ_iff.mp j.isLt
    have hc := ((continuous_current_at_bond S hG p.val.1 p.val.2).continuousAt.comp hΓ).norm
    have hStrict : ‖current (aC S) hG (Γ 0) p.val.1 p.val.2‖ < α / (sp S.L S.k j.val)^3 := by
      rw [hΓ₀]
      exact ((hU j.val hj).2 p.val p.property).trans_lt
        (div_lt_div_of_pos_right hβα (pow_pos (Lattices.sp_pos S.Lpos _) 3))
    exact (hc.eventually_lt continuousAt_const hStrict).mono fun _ ht => ht.le
  filter_upwards [hPlaquettes, hCurrents] with t hPt hCt
  exact fun j hj => ⟨fun p hp => hPt ⟨j, Nat.lt_succ_of_le hj⟩ ⟨p, hp⟩,
    fun b hb => hCt ⟨j, Nat.lt_succ_of_le hj⟩ ⟨b, hb⟩⟩

/-- A strict regularity margin at the reference field persists along
continuous curves of real gauge fields. -/
theorem eventually_regularField_of_margin (S : SeqDom) {G : GaugeGroup N} (hG : G.LieInput)
    (U : Cfg[S]) {α β : ℝ} (hU : RegularField S hG U β) (hβα : β < α)
    (Γ : ℝ → Cfg[S]) (hΓ₀ : Γ 0 = U) (hΓ : ContinuousAt Γ 0)
    (hGauge : ∀ᶠ t : ℝ in 𝓝 0, IsGField G (Γ t)) :
    ∀ᶠ t : ℝ in 𝓝 0, RegularField S hG (Γ t) α := by
  let P (j : ℕ) : Set (Fin 4 × Fin 4 × Fine[S]) :=
    {p | p.1 ≠ p.2.1 ∧ PlaqIn (S.ef ⁻¹' S.Ω j) p.1 p.2.1 p.2.2}
  let B (j : ℕ) : Set (Fin 4 × Fine[S]) :=
    {p | S.ef p.2 ∈ S.Ω j ∧ S.ef (p.2 + unit _ p.1) ∈ S.Ω j}
  have hBounds : localRegularityBounds S hG P B U β := fun j hj =>
    ⟨fun p hp => (hU.2 j hj).1 _ _ _ hp.1 hp.2, fun b hb => (hU.2 j hj).2 _ _ hb.1 hb.2⟩
  filter_upwards [hGauge, eventually_local_bounds_of_margin S hG P B U hBounds hβα Γ hΓ₀ hΓ]
    with t hGt hBt
  exact ⟨hGt, fun j hj => ⟨fun μ ν x hμν hx => (hBt j hj).1 (μ, ν, x) ⟨hμν, hx⟩,
    fun μ x hx hy => (hBt j hj).2 (μ, x) ⟨hx, hy⟩⟩⟩

/-- The support-local plaquette and full-star current bounds persist under a strict margin. -/
theorem eventually_baseFieldBounds_of_margin (S : SeqDom) {G : GaugeGroup N} (hG : G.LieInput)
    (W : Set Fine[S]) (U : Cfg[S]) {α β : ℝ} (hU : WalkLocal.RetainedBaseFieldBounds hG W U β)
    (hβα : β < α) (Γ : ℝ → Cfg[S]) (hΓ₀ : Γ 0 = U) (hΓ : ContinuousAt Γ 0) :
    ∀ᶠ t : ℝ in 𝓝 0, WalkLocal.RetainedBaseFieldBounds hG W (Γ t) α := by
  let P (j : ℕ) : Set (Fin 4 × Fin 4 × Fine[S]) :=
    {p | PlaqIn (W ∩ S.toDomSeq.Ω j) p.1 p.2.1 p.2.2}
  let B (j : ℕ) : Set (Fin 4 × Fine[S]) :=
    {p | p.2 ∈ W ∩ S.toDomSeq.Ω j ∧ p.2 + unit _ p.1 ∈ W ∩ S.toDomSeq.Ω j ∧
      SupportCont.Six (PlaqIn W) p.1 p.2}
  have hBounds : localRegularityBounds S hG P B U β := fun j hj =>
    ⟨fun p hp => (hU j hj).1 _ _ _ hp, fun b hb => (hU j hj).2 _ _ hb.1 hb.2.1 hb.2.2⟩
  filter_upwards [eventually_local_bounds_of_margin S hG P B U hBounds hβα Γ hΓ₀ hΓ] with t hBt
  exact fun j hj => ⟨fun μ ν x hp => (hBt j hj).1 (μ, ν, x) hp,
    fun μ x hx hy hSix => (hBt j hj).2 (μ, x) ⟨hx, hy, hSix⟩⟩

/-- A minimum in the regular fibre with a strict regularity margin is
critical for the physical constraint on the torus. -/
theorem retained_critical_of_minimum_torus {G : GaugeGroup N} (hG : G.LieInput)
    (hGc : IsClosed G.mats) (hconn : IsConnected (G.carrier : Set GLN)) (L : ℕ) (hL : 3 ≤ L) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (S : SeqDom), S.L = L → 4 * S.L ≤ S.R * S.L ^ S.mM →
      ∀ (U : Cfg[S]) (α β : ℝ), 0 ≤ β → β ≤ ε → β < α →
      RegularField S hG U β → MinimalField S hG α (layerData S U) U → CriticalField S hG U := by
  obtain ⟨ε, hε, hCurve⟩ := retained_kernel_variation_curve hG hGc hconn L hL
  refine ⟨ε, hε, ?_⟩
  intro S hSL hRM U α β hβ hβε hβα hRegular hMinimum A hA hQ
  have hP (j : ℕ) (hj : j ≤ S.k) : PlaqBoundHS U (S.toDomSeq.Ω j) (β * (a0 S / sp S.L S.k j)^2) := by
    intro μ ν x hx
    by_cases hμν : μ = ν
    · subst ν
      rw [plaq_self, Units.val_one, sub_self, SupportCont.hs_zero]
      exact mul_nonneg hβ (sq_nonneg _)
    · exact (hRegular.2 j hj).1 μ ν x hμν hx
  obtain ⟨Γ, hΓ₀, hΓA, hΓF, hΓD⟩ := hCurve S hSL hRM U hRegular.1 β hβ hβε hP A hA hQ
  have hΓC : ContinuousAt Γ 0 := continuousAt_config_of_entries S Γ (fun μ x => (hΓA μ x).continuousAt)
  have hΓG : ∀ᶠ t in 𝓝 0, IsGField G (Γ t) := hΓF.mono fun _ ht => ht.1
  have hΓReg := eventually_regularField_of_margin S hG U hRegular hβα Γ hΓ₀ hΓC hΓG
  have hMin : IsLocalMin (fun t => (action (Γ t)).re) 0 := by
    filter_upwards [hΓF, hΓReg] with t hF hReg
    change (action (Γ 0)).re ≤ (action (Γ t)).re
    rw [hΓ₀]
    exact hMinimum.2.2 (Γ t) hF hReg
  let Z := pairForm1 (aC S) A (current (aC S) hG U)
  have hDre : HasDerivAt (fun t => (action (Γ t)).re) Z.re 0 :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 hΓD
  have hDim : HasDerivAt (fun t => (action (Γ t)).im) Z.im 0 :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 hΓD
  have hDim₀ : HasDerivAt (fun t => (action (Γ t)).im) 0 0 :=
    (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq
      (hΓG.mono fun t ht => action_im_zero_of_real S G ht)
  exact Complex.ext (hMin.hasDerivAt_eq_zero hDre) (hDim.unique hDim₀)

end

end CoreLean.RetainedVariational
