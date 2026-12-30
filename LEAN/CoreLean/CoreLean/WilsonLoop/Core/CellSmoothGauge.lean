module

public import CoreLean.WilsonLoop.Core.BoxGaugeRegular
public import CoreLean.WilsonLoop.Core.CellsOn
public import CoreLean.WilsonLoop.Core.CubeLayers
public import CoreLean.WilsonLoop.Core.CurrentLocality
public import CoreLean.WilsonLoop.Core.LowerCells
public import CoreLean.WilsonLoop.Core.SmoothPair
public import CoreLean.WilsonLoop.Core.WeightFormRegular

/-!
# The gauge of a cell

Core (`BALABAN_CORE.tex`), the proof of `thm:inductive`(iii) for the first family, "The gauge of the cell" and "The near part": let `□` be a cell of the scale `j` in the layer
`i ≥ j + 2` and `U` a field in `𝔘(α)`.  On the cube `Q_*(□)` the pair `(U, J(U))` is smooth at the scale `j` with the constants `(h, t, β')`, `h = a_j/a_i`, where `t` is a
multiple of `Mα` (`exists_isSmoothPair_lowerCellCube`).  For the exponents `β' ≤ β₁` the multiple depends on `β₁` only, so that one bound of `α` serves all of them.

The Core chooses the cube for `thm:minimiser`(iv) in the layer `i` or in the layer `i + 1`.  Here the gauge is that of `lem:box-gauge` in the unit `a_{i-1}`, for the cube and its
neighbourhood of width `Ma_{i-1}` lie in `Ω_{i-1}` by the separation; the unit costs a power of `L`, which enters `t`.
-/

@[expose] public section

open Finset _root_.CoreLean.Blocks _root_.CoreLean.Transports _root_.CoreLean.LatticePaths _root_.CoreLean.RelativeAverage
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

/-- A ball lies in the cube of the side `2ρ + 1` about its centre. -/
theorem siteBox_subset_box {m : ℕ} [NeZero m] (c : Site m) (ρ : ℕ) : siteBox c ρ ⊆ Cubes.box (fun μ => c μ - (ρ : ZMod m)) fun _ => 2 * ρ + 1 := fun x hx => by
  refine Cubes.mem_box.2 fun μ => ?_
  obtain ⟨e, he, hxe⟩ := Cubes.cd_sub_le_iff.1 (dinf_le_iff.1 (mem_siteBox.1 hx) μ)
  refine Cubes.mem_arc_iff_exists_int.2 ⟨e + ρ, by omega, by omega, ?_⟩
  rw [hxe]
  push_cast
  ring

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] [ConnectedSpace G.carrier]

/-- **A regular field is smooth with its current on the cube of a cell** of a layer `i ≥ j + 2` (Core `sec:regular-values`, "The gauge of the cell", "The near part"). -/
theorem exists_isSmoothPair_lowerCellCube (hG : G.LieInput) {L : ℕ} (hL : 49 ≤ L) :
    ∃ (m₀ : ℕ) (c : ℝ) (Bt : ℝ → ℝ), 0 < c ∧ (∀ β, 0 ≤ Bt β) ∧ ∀ C : CubeSystem, C.L = L → L ^ m₀ ≤ C.M → ∀ {n : ℕ} (ℓ : Label C n) {j : ℕ} (hj : j ≤ C.k) (_ : 1 ≤ j)
      (b : (C.pi j hj).Idx), j + 2 ≤ ℓ.cellLayer hj b → ∀ {α : ℝ}, 0 ≤ α → C.M * α ≤ c → ∀ {U : GField G C.size},
      SupportField.restrict ℓ.supportPlus U ∈ regularFields ℓ.toDomainSeq ℓ.supportPlus hG α → ∀ β₁ β' : ℝ, 0 < β' → β' ≤ β₁ → β₁ < 1 → ∀ (βd : ℝ) {t : ℝ}, Bt β₁ * (C.M * α) ≤ t →
      IsSmoothPair G j βd ((C.L : ℝ) ^ (ℓ.cellLayer hj b - j))⁻¹ t β' (PairOn.ofCurrent (C.spacing 0 : ℂ) hG (ℓ.lowerCellCube hj b) U.toConfig) := by
  obtain ⟨m₀, c, B, B', hc, hB, hBB', H⟩ := exists_boxGauge_of_mem_regularFields (G := G) hG (L := L) (by omega)
  refine ⟨m₀, c, fun β => (L : ℝ) ^ 3 * (B' β + 1), hc, fun β => by have := hB.trans (hBB' β); positivity, ?_⟩
  intro C hCL hM n ℓ j hj hj₁ b hb α hα hαc U hU β₁ β' hβ' hβ'₁ hβ₁ βd t ht
  have hB'0 : 0 ≤ B' β₁ := hB.trans (hBB' β₁)
  have hMn : 0 < C.M := pow_pos C.L_pos _
  have hM1 : (1 : ℝ) ≤ C.M := by exact_mod_cast hMn
  have hin : ℓ.cellLayer hj b ≤ n := ℓ.topLayer_le _
  have hnk := ℓ.ord_le
  obtain ⟨e, he⟩ : ∃ e, ℓ.cellLayer hj b = j + 1 + e + 1 := ⟨ℓ.cellLayer hj b - (j + 2), by omega⟩
  obtain ⟨p, hp⟩ : ∃ p, p = j + 1 + e := ⟨_, rfl⟩
  have hpk : p + 1 ≤ C.k := by omega
  have hmem : (C.pi j hj).centre b ∈ ℓ.Ω (p + 1) := by
    rw [hp, ← he]
    exact Label.centre_mem_Ω_cellLayer
  obtain ⟨w, hw⟩ : ∃ w, w = C.M * C.L ^ p := ⟨_, rfl⟩
  have hw1 : 1 ≤ C.L ^ p := Nat.one_le_pow _ _ C.L_pos
  have hpw : C.L ^ p ≤ w := hw ▸ Nat.le_mul_of_pos_left _ hMn
  -- the radius of the cube
  obtain ⟨r₁, hr₁⟩ : ∃ r₁, r₁ = (ℓ.cellReach hj b + 2) * (C.pi j hj).side := ⟨_, rfl⟩
  have hr₁w : r₁ ≤ 3 * w := by
    have h1 : ℓ.cellReach hj b ≤ C.L ^ (e + 1) := by
      rw [Label.cellReach, ite_eq_left hb, he, show j + 1 + e + 1 - j - 1 = e + 1 by omega]
      exact Nat.div_le_self _ _
    have h2 : 1 ≤ C.L ^ (e + 1) := Nat.one_le_pow _ _ C.L_pos
    calc r₁ ≤ (3 * C.L ^ (e + 1)) * (C.M * C.L ^ j) := by
          rw [hr₁, CubeSystem.pi_side]
          exact Nat.mul_le_mul_right _ (by omega)
      _ = 3 * w := by
          rw [hw, hp]
          ring
  obtain ⟨x₀, hx₀⟩ : ∃ x₀ : Site C.size, x₀ = fun μ => (C.pi j hj).centre b μ - ((r₁ + 2 : ℕ) : ZMod C.size) := ⟨_, rfl⟩
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : Finset (Site C.size), Λ = Cubes.box x₀ fun _ => 2 * (r₁ + 2) + 1 := ⟨_, rfl⟩
  have hballΛ : siteBox ((C.pi j hj).centre b) (r₁ + 2) ⊆ Λ := by
    rw [hΛ, hx₀]
    exact siteBox_subset_box _ _
  have hΩp : ∀ x, dinf x ((C.pi j hj).centre b) ≤ 12 * w → x ∈ ℓ.Ω p := fun x hx =>
    (ℓ.sep p (by omega) (by omega)).mem_of_dinf_le (Nat.succ_pos _) hmem (hx.trans (by
      rw [show 27 * C.M * C.L ^ p = 27 * w by rw [hw]; ring]
      omega))
  have hΛb : ∀ x ∈ Λ, dinf x ((C.pi j hj).centre b) ≤ 2 * (r₁ + 2) + 1 := fun x hx =>
    Cubes.dinf_le_of_mem_box (hΛ ▸ hx) (hΛ ▸ hballΛ (mem_siteBox.2 (by simp [dinf, cd])))
  have hΩ1 : ℓ.Ω p ⊆ ℓ.Ω 1 := ℓ.toDomainSeq.Ω_anti (by omega)
  have hΩW : ℓ.Ω 1 ⊆ ℓ.supportPlus := (ℓ.Ω_one_subset_support (by omega)).trans ℓ.support_subset_supportPlus
  have hΛΩ : Λ ⊆ ℓ.Ω p := fun x hx => hΩp x ((hΛb x hx).trans (by omega))
  have hsize : 2 * (r₁ + 2) + 1 + C.L ^ p ≤ C.size := by
    have h1 : w * C.L ≤ C.L ^ (C.mT + C.k) := by
      calc w * C.L = C.L ^ (C.eM + (p + 1)) := by
            rw [hw, CubeSystem.M]
            ring
        _ ≤ _ := Nat.pow_le_pow_right C.L_pos (Nat.add_le_add C.eM_le_mT hpk)
    have h2 : w * 49 ≤ w * C.L := Nat.mul_le_mul_left _ (by omega)
    rw [Scales.size]
    omega
  -- the gauge in the unit of the layer below
  obtain ⟨v, A, hv⟩ := H (S := C.toScales) hCL ℓ.toDomainSeq (M := C.M) hM le_rfl le_rfl (n := p) (by omega) (x₀ := x₀) (q := 2 * (r₁ + 2) + 1) (Nat.succ_pos _)
    (by rw [← hw]; omega) hsize hΩW (fun x hx => by
      obtain ⟨y, hy, hxy⟩ := mem_siteNbhd.1 hx
      have h1 := hΩp x ((dinf_triangle x y _).trans ((Nat.add_le_add hxy (hΛb y (hΛ ▸ hy))).trans (by rw [← hw]; omega)))
      exact mem_inter.2 ⟨hΩW (hΩ1 h1), h1⟩) hα hαc hU
  rw [← hΛ] at hv
  have hEq : EqOnBondsIn ℓ.supportPlus ((SupportField.restrict ℓ.supportPlus U).extend 1).toConfig U.toConfig := fun b hb => by
    have h1 := SupportField.extend_of_mem 1 (SupportField.restrict ℓ.supportPlus U) hb
    exact congrArg (fun g : G.carrier => (g : (Matrix (Fin N) (Fin N) ℂ)ˣ)) h1
  have hF := (hv.isBoxFrame β₁ (hβ'.trans_le hβ'₁) hβ₁).congr_field fun b hb => hEq b (bondsIn_mono (hΛΩ.trans (hΩ1.trans hΩW)) hb)
  obtain ⟨T, hT⟩ : ∃ T, T = B' β₁ * (C.M * α) := ⟨_, rfl⟩
  beta_reduce at hF
  rw [← hT] at hF
  have hMα : 0 ≤ C.M * α := by positivity
  have hT0 : 0 ≤ T := hT ▸ mul_nonneg hB'0 hMα
  have hL1 : (1 : ℝ) ≤ C.L := by exact_mod_cast C.L_pos
  have hL0 : 0 < (C.L : ℝ) := by linarith only [hL1]
  have hTt : (C.L : ℝ) ^ 3 * T ≤ t ∧ (C.L : ℝ) ^ 3 * α ≤ t := by
    have h1 : (C.L : ℝ) ^ 3 * T + (C.L : ℝ) ^ 3 * (C.M * α) ≤ t := by
      refine le_trans (le_of_eq ?_) ht
      rw [hT, hCL]
      ring
    have h2 : (C.L : ℝ) ^ 3 * α ≤ (C.L : ℝ) ^ 3 * (C.M * α) := by
      gcongr
      exact le_mul_of_one_le_left hα hM1
    have h3 : 0 ≤ (C.L : ℝ) ^ 3 * T := by positivity
    have h4 : 0 ≤ (C.L : ℝ) ^ 3 * (C.M * α) := by positivity
    exact ⟨by linarith only [h1, h4], by linarith only [h1, h2, h3]⟩
  have ht0 : 0 ≤ t := le_trans (by positivity) hTt.1
  -- the scales
  obtain ⟨h₁, hh₁⟩ : ∃ h₁, h₁ = ((C.L : ℝ) ^ (e + 1))⁻¹ := ⟨_, rfl⟩
  obtain ⟨h, hh⟩ : ∃ h, h = ((C.L : ℝ) ^ (ℓ.cellLayer hj b - j))⁻¹ := ⟨_, rfl⟩
  have hh₁0 : 0 < h₁ := hh₁ ▸ by positivity
  have hh0 : 0 < h := hh ▸ by positivity
  have hh₁h : h₁ = h * C.L := by
    rw [hh₁, hh, he, show j + 1 + e + 1 - j = e + 1 + 1 by omega, pow_succ (C.L : ℝ) (e + 1)]
    field_simp
  have hsp : C.spacing j = h₁ * C.spacing p := by
    rw [C.spacing_eq_pow_mul j, C.spacing_eq_pow_mul p, hh₁, hp, show j + 1 + e = e + 1 + j by omega, pow_add (C.L : ℝ) (e + 1) j]
    field_simp
  have hap := C.spacing_pos p
  rw [← hh]
  -- the sites of the plaquettes in the cube are inner sites
  have hQ : ℓ.lowerCellCube hj b = siteBox ((C.pi j hj).centre b) r₁ := by rw [Label.lowerCellCube, hr₁]
  rw [hQ]
  obtain ⟨Q, hQe⟩ : ∃ Q, Q = siteBox ((C.pi j hj).centre b) r₁ := ⟨_, rfl⟩
  rw [← hQe]
  have hQΛ : Q ⊆ Λ := fun x hx => hballΛ (mem_siteBox.2 ((mem_siteBox.1 (hQe ▸ hx)).trans (Nat.le_add_right _ _)))
  have hinner : ∀ x ∈ Q, IsInnerSite Λ x := fun x hx =>
    isInnerSite_of_forall_dinf_le (x := (C.pi j hj).centre b) (r := r₁) (fun z hz => hballΛ (mem_siteBox.2 (by rwa [dinf_comm] at hz)))
      (by rw [dinf_comm]; exact mem_siteBox.1 (hQe ▸ hx))
  obtain ⟨u, hu⟩ : ∃ u : Site C.size → G.carrier, u = fun x => if hx : x ∈ Λ then ⟨v x, hF.gauge_mem x hx⟩ else 1 := ⟨_, rfl⟩
  have huv : ∀ x ∈ Λ, (u x : (Matrix (Fin N) (Fin N) ℂ)ˣ) = v x := fun x hx => by
    rw [hu]
    simp only [dite_eq_left hx]
  have hgrad : ∀ x ∈ Q, ∀ μ ν, C.spacing p ^ 2 * ‖Dfw (C.spacing 0 : ℂ) 1 μ (A ν) x‖ ≤ T := fun x hx μ ν => by
    have h1 := hF.unitNorm_le x (hinner x hx)
    rw [unitNorm] at h1
    have h2 : ‖Dfw (C.spacing 0 : ℂ) 1 μ (A ν) x‖ ≤ ‖fun i => gradU (C.spacing 0 : ℂ) 1 A i x‖ := norm_le_pi_norm (fun i => gradU (C.spacing 0 : ℂ) 1 A i x) (μ, ν)
    have h3 : 0 ≤ C.spacing p * ‖fun μ => A μ x‖ := by positivity
    have h4 := mul_le_mul_of_nonneg_left h2 (sq_nonneg (C.spacing p))
    linarith only [h1, h3, h4]
  refine isSmoothPair_ofCurrent hG (fun μ x => G.carrier_le_complexified (U μ x).2) u hh0.le ht0 (fun b hb => G.lie_subset_lieC (hF.form_mem b (bondsIn_mono hQΛ hb)))
    (fun b hb => ?_) (fun b hb => ?_) (fun x μ ν hx => ?_) (fun x x' μ ν hx hx' => ?_) fun b hb => ?_
  · rw [← hF.gauge_eq b (bondsIn_mono hQΛ hb)]
    obtain ⟨h1, h2⟩ := mem_bondsIn.1 (bondsIn_mono hQΛ hb)
    rw [Config.gauge, Config.gauge, huv _ h1, huv _ h2]
  · have h1 := hF.norm_le b (bondsIn_mono hQΛ hb)
    calc C.spacing j * ‖A b.1 b.2‖ = h₁ * (C.spacing p * ‖A b.1 b.2‖) := by rw [hsp]; ring
      _ ≤ h₁ * T := by gcongr
      _ = h * (C.L * T) := by rw [hh₁h]; ring
      _ ≤ h * t := by
        gcongr
        refine le_trans ?_ hTt.1
        gcongr
        exact le_self_pow₀ hL1 (by norm_num)
  · calc C.spacing j ^ 2 * ‖Dfw (C.spacing 0 : ℂ) 1 μ (A ν) x‖ = h₁ ^ 2 * (C.spacing p ^ 2 * ‖Dfw (C.spacing 0 : ℂ) 1 μ (A ν) x‖) := by rw [hsp]; ring
      _ ≤ h₁ ^ 2 * T := by
        gcongr
        exact hgrad x (hx (mem_plaqCorners_self x μ ν)) μ ν
      _ = h ^ 2 * (C.L ^ 2 * T) := by rw [hh₁h]; ring
      _ ≤ h ^ 2 * t := by
        gcongr
        refine le_trans ?_ hTt.1
        gcongr
        norm_num
  · have hxQ := hx (mem_plaqCorners_self x μ ν)
    have hxQ' := hx' (mem_plaqCorners_self x' μ ν)
    obtain ⟨d, hd⟩ : ∃ d : ℝ, d = (d1 x x' : ℝ) / C.L ^ j := ⟨_, rfl⟩
    have hd0 : 0 ≤ d := hd ▸ by positivity
    obtain ⟨Z, hZ⟩ : ∃ Z, Z = ‖Dfw (C.spacing 0 : ℂ) 1 μ (A ν) x' - Dfw (C.spacing 0 : ℂ) 1 μ (A ν) x‖ := ⟨_, rfl⟩
    -- the bound in the unit of the layer below
    have h1 : C.spacing p ^ 2 * Z ≤ 2 * T * (h₁ * d) ^ β' := by
      have hhd : h₁ * d = (d1 x x' : ℝ) / C.L ^ p := by
        rw [hh₁, hd, hp, show j + 1 + e = e + 1 + j by omega, pow_add (C.L : ℝ) (e + 1) j]
        field_simp
      rcases le_or_gt (d1 x x') (C.L ^ p) with hle | hlt
      · obtain ⟨γ, hγ⟩ := exists_shortest x x'
        have h2 := hF.gradIncrement_le x x' γ (hinner x hxQ) (hinner x' hxQ') hγ hle
        have h3 : Z ≤ gradIncrement 1 A x x' γ := by
          have hhol : (1 : Config N C.size).hol γ = 1 := hol_oneC γ
          rw [hZ, gradIncrement, hhol]
          simp only [Ad_one]
          exact norm_le_pi_norm (fun i => gradU (C.spacing 0 : ℂ) 1 A i x' - gradU (C.spacing 0 : ℂ) 1 A i x) (μ, ν)
        rw [hhd]
        -- the exponent `β₁` gives every smaller one, at distances of at most one unit
        have h6 : ((d1 x x' : ℝ) / C.L ^ p) ^ β₁ ≤ ((d1 x x' : ℝ) / C.L ^ p) ^ β' :=
          Real.rpow_le_rpow_of_exponent_ge' (by positivity) (div_le_one_of_le₀ (by exact_mod_cast hle) (by positivity)) hβ'.le hβ'₁
        have h7 := mul_le_mul_of_nonneg_left h6 hT0
        have h4 : 0 ≤ T * ((d1 x x' : ℝ) / C.L ^ p) ^ β' := by positivity
        have h5 := mul_le_mul_of_nonneg_left h3 (sq_nonneg (C.spacing p))
        linarith only [h2, h4, h5, h7]
      · have h2 : 1 ≤ (h₁ * d) ^ β' := by
          refine Real.one_le_rpow ?_ hβ'.le
          rw [hhd, one_le_div (by positivity)]
          exact_mod_cast hlt.le
        have h3 := mul_le_mul_of_nonneg_left (norm_sub_le (Dfw (C.spacing 0 : ℂ) 1 μ (A ν) x') (Dfw (C.spacing 0 : ℂ) 1 μ (A ν) x)) (sq_nonneg (C.spacing p))
        rw [← hZ] at h3
        have h4 := hgrad x hxQ μ ν
        have h5 := hgrad x' hxQ' μ ν
        have h6 : 2 * T ≤ 2 * T * (h₁ * d) ^ β' := le_mul_of_one_le_right (by positivity) h2
        linarith only [h3, h4, h5, h6]
    rw [← hZ, ← hd]
    have hLβ : (C.L : ℝ) ^ (2 + β') ≤ (C.L : ℝ) ^ 3 := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hL1 (by push_cast; linarith only [hβ'₁, hβ₁])
    calc C.spacing j ^ 2 * Z = h₁ ^ 2 * (C.spacing p ^ 2 * Z) := by rw [hsp]; ring
      _ ≤ h₁ ^ 2 * (2 * T * (h₁ * d) ^ β') := by gcongr
      _ = 2 * h₁ ^ (2 + β') * T * d ^ β' := by
        rw [Real.mul_rpow hh₁0.le hd0, Real.rpow_add hh₁0, Real.rpow_two]
        ring
      _ = 2 * h ^ (2 + β') * ((C.L : ℝ) ^ (2 + β') * T) * d ^ β' := by
        rw [hh₁h, Real.mul_rpow hh0.le hL0.le]
        ring
      _ ≤ 2 * h ^ (2 + β') * t * d ^ β' := by
        gcongr
        exact (mul_le_mul_of_nonneg_right hLβ hT0).trans hTt.1
  · have hbW : b ∈ innerBondsIn ℓ.supportPlus := innerBondsIn_mono (hQΛ.trans (hΛΩ.trans (hΩ1.trans hΩW))) hb
    have h1 := hU.2 p (by omega) b hbW (innerBondsIn_subset_bondsIn _ (innerBondsIn_mono (hQΛ.trans hΛΩ) hb))
    rw [current_congr_of_eqOnBondsIn _ hG hEq hbW, le_div_iff₀ (by positivity)] at h1
    rw [current_gauge (C.spacing 0 : ℂ) hG U.toConfig fun x => G.carrier_le_complexified (u x).2, AdF1, G.opNorm_Ad (u _).2]
    calc C.spacing j ^ 3 * ‖current (C.spacing 0 : ℂ) hG U.toConfig b.1 b.2‖ = h₁ ^ 3 * (‖current (C.spacing 0 : ℂ) hG U.toConfig b.1 b.2‖ * C.spacing p ^ 3) := by rw [hsp]; ring
      _ ≤ h₁ ^ 3 * α := by gcongr
      _ = h ^ 3 * (C.L ^ 3 * α) := by rw [hh₁h]; ring
      _ ≤ h ^ 3 * t := by
        gcongr
        exact hTt.2

end CoreLean.WilsonLoop

end
