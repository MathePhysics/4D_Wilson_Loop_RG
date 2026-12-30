module

public import CoreLean.WilsonLoop.Core.BoxGaugeRegular
public import CoreLean.WilsonLoop.Core.CellsOn
public import CoreLean.WilsonLoop.Core.CubeLayers
public import CoreLean.WilsonLoop.Core.CurrentLocality
public import CoreLean.WilsonLoop.Core.LocalReference
public import CoreLean.WilsonLoop.Core.LowerCells
public import CoreLean.WilsonLoop.Core.MinimalSequenceDepth
public import CoreLean.WilsonLoop.Core.SmoothPair
public import CoreLean.WilsonLoop.Core.WeightFormRegular

/-!
# The gauge of a cell

Core (`BALABAN_CORE.tex`), the proof of `thm:inductive`(iii) for the first family, "The gauge of the cell" and "The near part": let `□` be a cell of the scale `j` in the layer
`i ≥ j + 2` and `U` a field which is regular near the cell with the constant `α` (`Label.IsRegularNearCell`).  On the cube `Q_*(□)` the pair `(U, J(U))` is smooth at the scale `j`
with the constants `(h, t, β')`, `h = a_j/a_i`, where `t` is a multiple of `Mα` (`exists_isSmoothPair_lowerCellCube`).  For the exponents `β' ≤ β₁` the multiple depends on `β₁`
only, so that one bound of `α` serves all of them.

The Core chooses the cube for `thm:minimiser`(iv) in the layer `i` or in the layer `i + 1`.  Here the gauge is that of `lem:box-gauge` in the unit `a_{i-1}`, for the minimal
sequence of a neighbourhood of the cell, which lies in `Ω_{i-1}` by the separation (`Label.siteBox_centre_subset_Ω`); the unit costs a power of `L`, which enters `t`.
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

/-- A point of the cube of the side `2ρ + 1` about `c` is within `ρ` of `c`. -/
theorem dinf_le_of_mem_box_sub {m : ℕ} [NeZero m] {c x : Site m} {ρ : ℕ} (hx : x ∈ Cubes.box (fun μ => c μ - (ρ : ZMod m)) fun _ => 2 * ρ + 1) : dinf x c ≤ ρ := by
  refine dinf_le_iff.2 fun μ => Cubes.cd_sub_le_iff.2 ?_
  obtain ⟨k, hk₀, hk, hxk⟩ := Cubes.mem_arc_iff_exists_int.1 (Cubes.mem_box.1 hx μ)
  refine ⟨k - ρ, by omega, ?_⟩
  rw [hxk]
  push_cast
  ring

/-- **The field `U` is regular near the cell `□`** of the layer `i ≥ 1`: its plaquettes and its current have the bounds of `𝔘(α)` in the unit `a_{i-1}` within `12Ma_{i-1}` of the
centre of the cell (Core `eq:plaquette-regular`). -/
def Label.IsRegularNearCell {C : CubeSystem} {n : ℕ} (ℓ : Label C n) {j : ℕ} (hj : j ≤ C.k) (hG : G.LieInput) (b : (C.pi j hj).Idx) (α : ℝ) (U : GField G C.size) : Prop :=
  (∀ q ∈ plaquettesIn (siteBox ((C.pi j hj).centre b) (12 * (C.M * C.L ^ (ℓ.cellLayer hj b - 1)))),
      (plaqDev U q : ℝ) ≤ α * (C.spacing 0 / C.spacing (ℓ.cellLayer hj b - 1)) ^ 2) ∧
    ∀ q ∈ innerBondsIn (siteBox ((C.pi j hj).centre b) (12 * (C.M * C.L ^ (ℓ.cellLayer hj b - 1)))),
      ‖current (C.spacing 0 : ℂ) hG U.toConfig q.1 q.2‖ ≤ α / C.spacing (ℓ.cellLayer hj b - 1) ^ 3

/-- **A field which is regular in the unit `a_p` about a point has a frame on a cube about the point** (Core `lem:box-gauge`, "The gauge of the cell"): the cube has a half side of at most `3Ma_p + 2a_0`, and the
bounds of the plaquettes and of the current are asked within `12Ma_p` of the point. -/
theorem exists_isBoxFrame_siteBox (hG : G.LieInput) {L : ℕ} (hL : 49 ≤ L) :
    ∃ (m₀ : ℕ) (c : ℝ) (B' : ℝ → ℝ), 0 < c ∧ (∀ β, 0 ≤ B' β) ∧ ∀ C : CubeSystem, C.L = L → L ^ m₀ ≤ C.M → ∀ {p : ℕ}, 1 ≤ p → p + 1 ≤ C.k → ∀ (y : Site C.size) {r₁ : ℕ},
      r₁ ≤ 3 * (C.M * C.L ^ p) → ∀ {α : ℝ}, 0 ≤ α → C.M * α ≤ c → ∀ {U : GField G C.size},
      (∀ q ∈ plaquettesIn (siteBox y (12 * (C.M * C.L ^ p))), (plaqDev U q : ℝ) ≤ α * (C.spacing 0 / C.spacing p) ^ 2) →
      (∀ b ∈ innerBondsIn (siteBox y (12 * (C.M * C.L ^ p))), ‖current (C.spacing 0 : ℂ) hG U.toConfig b.1 b.2‖ ≤ α / C.spacing p ^ 3) →
      ∀ β₁ : ℝ, 0 < β₁ → β₁ < 1 → ∃ v A, IsBoxFrame C.toScales G p β₁ (B' β₁ * (C.M * α)) (siteBox y (r₁ + 2)) U.toConfig v A := by
  obtain ⟨m₀, c, B, B', hc, hB, hBB', H⟩ := exists_boxGauge_of_mem_regularFields (G := G) hG (L := L) (by omega)
  refine ⟨m₀, c, B', hc, fun β => hB.trans (hBB' β), ?_⟩
  intro C hCL hM p hp1 hpk y r₁ hr₁w α hα hαc U hplaq hcur β₁ hβ₁0 hβ₁
  have hMn : 0 < C.M := pow_pos C.L_pos _
  obtain ⟨w, hw⟩ : ∃ w, w = C.M * C.L ^ p := ⟨_, rfl⟩
  have hw1 : 1 ≤ C.L ^ p := Nat.one_le_pow _ _ C.L_pos
  have hpw : C.L ^ p ≤ w := hw ▸ Nat.le_mul_of_pos_left _ hMn
  rw [← hw] at hr₁w hplaq hcur
  -- the cube, the set of the bounds, and its minimal sequence of the order `p`
  obtain ⟨x₀, hx₀⟩ : ∃ x₀ : Site C.size, x₀ = fun μ => y μ - ((r₁ + 2 : ℕ) : ZMod C.size) := ⟨_, rfl⟩
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : Finset (Site C.size), Λ = Cubes.box x₀ fun _ => 2 * (r₁ + 2) + 1 := ⟨_, rfl⟩
  have hballΛ : siteBox y (r₁ + 2) ⊆ Λ := by
    rw [hΛ, hx₀]
    exact siteBox_subset_box _ _
  have hΛb : ∀ x ∈ Λ, dinf x y ≤ r₁ + 2 := fun x hx => dinf_le_of_mem_box_sub (by rwa [hΛ, hx₀] at hx)
  obtain ⟨W, hW⟩ : ∃ W : Finset (Site C.size), W = siteBox y (12 * w) := ⟨_, rfl⟩
  rw [← hW] at hplaq hcur
  obtain ⟨D, hD⟩ : ∃ D, D = minimalSeq C.toScales C.eM 1 W C.eM_le_mT p (by omega) := ⟨_, rfl⟩
  have hD1 : D.Ω 1 ⊆ W := by
    rw [hD, minimalSeq_Ω_of_le (by omega)]
    exact minimalDomain_subset le_rfl
  have hDp : ∀ x, dinf x y ≤ 7 * w → x ∈ D.Ω p := fun x hx => by
    refine hD ▸ subset_minimalSeq_Ω_of_distGE (A := {x}) le_rfl (fun z hz x' hx' => ?_) (mem_singleton_self x)
    rw [mem_singleton.1 hx']
    have h1 : ¬ dinf z y ≤ 12 * w := fun h => mem_compl.1 hz (hW ▸ mem_siteBox.2 h)
    have h2 := dinf_triangle z x y
    have h3 : minimalDepth C.toScales C.eM 1 p ≤ 4 * w :=
      (minimalDepth_le_four_mul (by omega) (Nat.one_le_pow _ _ C.L_pos) p).trans_eq (by rw [hw, CubeSystem.M]; ring)
    omega
  have hΛW : Λ ⊆ W := fun x hx => hW ▸ mem_siteBox.2 ((hΛb x hx).trans (by omega))
  have hreg : SupportField.restrict W U ∈ regularFields D W hG α := by
    refine (restrict_mem_regularFields_iff U).2 ⟨fun i hi q hq => ?_, fun i hi b hb hbi => ?_⟩
    · have hqW := plaquettesIn_mono inter_subset_left hq
      have hip : i ≤ p := by
        by_contra h
        have h1 := (mem_inter.1 ((mem_plaquettesIn.1 hq).2 (mem_plaqCorners_self _ _ _))).2
        rw [hD, minimalSeq_Ω, minimalΩ_of_lt (by omega)] at h1
        exact notMem_empty _ h1
      refine (hplaq q hqW).trans ?_
      have h1 := C.spacing_pos 0
      have h2 := C.spacing_pos i
      have h3 : C.spacing i ≤ C.spacing p := C.spacing_monotone hip
      have h4 : 0 ≤ C.spacing 0 / C.spacing p := div_nonneg h1.le (h2.le.trans h3)
      gcongr
    · have hip : i ≤ p := by
        by_contra h
        have h1 := (mem_bondsIn.1 hbi).1
        rw [hD, minimalSeq_Ω, minimalΩ_of_lt (by omega)] at h1
        exact notMem_empty _ h1
      refine (hcur b hb).trans ?_
      have h2 := C.spacing_pos i
      have h3 : C.spacing i ≤ C.spacing p := C.spacing_monotone hip
      gcongr
  have hsize : 2 * (r₁ + 2) + 1 + C.L ^ p ≤ C.size := by
    have h1 : w * C.L ≤ C.L ^ (C.mT + C.k) := by
      calc w * C.L = C.L ^ (C.eM + (p + 1)) := by
            rw [hw, CubeSystem.M]
            ring
        _ ≤ _ := Nat.pow_le_pow_right C.L_pos (Nat.add_le_add C.eM_le_mT hpk)
    have h2 : w * 49 ≤ w * C.L := Nat.mul_le_mul_left _ (by omega)
    rw [Scales.size]
    omega
  -- the gauge in the unit `a_p`
  obtain ⟨v, A, hv⟩ := H (S := C.toScales) hCL D (M := C.M) hM le_rfl le_rfl (n := p) (by omega) (x₀ := x₀) (q := 2 * (r₁ + 2) + 1) (Nat.succ_pos _)
    (by rw [← hw]; omega) hsize hD1 (fun x hx => by
      obtain ⟨z, hz, hxz⟩ := mem_siteNbhd.1 hx
      have h1 : dinf x y ≤ 7 * w := (dinf_triangle x z y).trans ((Nat.add_le_add hxz (hΛb z (hΛ ▸ hz))).trans (by rw [← hw]; omega))
      exact mem_inter.2 ⟨hW ▸ mem_siteBox.2 (h1.trans (by omega)), hDp x h1⟩) hα hαc hreg
  rw [← hΛ] at hv
  have hEq : EqOnBondsIn W ((SupportField.restrict W U).extend 1).toConfig U.toConfig := fun b hb => by
    have h1 := SupportField.extend_of_mem 1 (SupportField.restrict W U) hb
    exact congrArg (fun g : G.carrier => (g : (Matrix (Fin N) (Fin N) ℂ)ˣ)) h1
  have hF := (hv.isBoxFrame β₁ hβ₁0 hβ₁).congr_field fun b hb => hEq b (bondsIn_mono hΛW hb)
  exact ⟨v, A, hF.mono hballΛ⟩

/-- **A field which is regular in the unit `a_p` about a point is smooth with its current on a cube about the point, at every scale `j < p`** (Core `sec:regular-values`,
"The gauge of the cell", "The near part"): the cube has a half side of at most `3Ma_p`, and the bounds of the plaquettes and of the current are asked within `12Ma_p` of the point. -/
theorem exists_isSmoothPair_siteBox (hG : G.LieInput) {L : ℕ} (hL : 49 ≤ L) :
    ∃ (m₀ : ℕ) (c : ℝ) (Bt : ℝ → ℝ), 0 < c ∧ (∀ β, 0 ≤ Bt β) ∧ ∀ C : CubeSystem, C.L = L → L ^ m₀ ≤ C.M → ∀ {j p : ℕ}, j < p → p + 1 ≤ C.k → ∀ (y : Site C.size) {r₁ : ℕ},
      r₁ ≤ 3 * (C.M * C.L ^ p) → ∀ {α : ℝ}, 0 ≤ α → C.M * α ≤ c → ∀ {U : GField G C.size},
      (∀ q ∈ plaquettesIn (siteBox y (12 * (C.M * C.L ^ p))), (plaqDev U q : ℝ) ≤ α * (C.spacing 0 / C.spacing p) ^ 2) →
      (∀ b ∈ innerBondsIn (siteBox y (12 * (C.M * C.L ^ p))), ‖current (C.spacing 0 : ℂ) hG U.toConfig b.1 b.2‖ ≤ α / C.spacing p ^ 3) →
      ∀ β₁ β' : ℝ, 0 < β' → β' ≤ β₁ → β₁ < 1 → ∀ (βd : ℝ) {t : ℝ}, Bt β₁ * (C.M * α) ≤ t →
      IsSmoothPair G j βd ((C.L : ℝ) ^ (p + 1 - j))⁻¹ t β' (PairOn.ofCurrent (C.spacing 0 : ℂ) hG (siteBox y r₁) U.toConfig) := by
  obtain ⟨m₀, c, B', hc, hB', H⟩ := exists_isBoxFrame_siteBox (G := G) hG hL
  refine ⟨m₀, c, fun β => (L : ℝ) ^ 3 * (B' β + 1), hc, fun β => by have := hB' β; positivity, ?_⟩
  intro C hCL hM j p hjp hpk y r₁ hr₁w α hα hαc U hplaq hcur β₁ β' hβ' hβ'₁ hβ₁ βd t ht
  have hB'0 : 0 ≤ B' β₁ := hB' β₁
  have hMn : 0 < C.M := pow_pos C.L_pos _
  have hM1 : (1 : ℝ) ≤ C.M := by exact_mod_cast hMn
  obtain ⟨e, hp⟩ : ∃ e, p = j + 1 + e := ⟨p - (j + 1), by omega⟩
  obtain ⟨w, hw⟩ : ∃ w, w = C.M * C.L ^ p := ⟨_, rfl⟩
  have hw1 : 1 ≤ C.L ^ p := Nat.one_le_pow _ _ C.L_pos
  have hpw : C.L ^ p ≤ w := hw ▸ Nat.le_mul_of_pos_left _ hMn
  obtain ⟨v, A, hF⟩ := H C hCL hM (p := p) (by omega) hpk y hr₁w hα hαc hplaq hcur β₁ (hβ'.trans_le hβ'₁) hβ₁
  rw [← hw] at hr₁w hcur
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : Finset (Site C.size), Λ = siteBox y (r₁ + 2) := ⟨_, rfl⟩
  rw [← hΛ] at hF
  have hballΛ : siteBox y (r₁ + 2) ⊆ Λ := hΛ.ge
  obtain ⟨W, hW⟩ : ∃ W : Finset (Site C.size), W = siteBox y (12 * w) := ⟨_, rfl⟩
  rw [← hW] at hcur
  have hΛW : Λ ⊆ W := by
    rw [hΛ, hW]
    exact siteBox_mono _ (by omega)
  obtain ⟨T, hT⟩ : ∃ T, T = B' β₁ * (C.M * α) := ⟨_, rfl⟩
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
  obtain ⟨h, hh⟩ : ∃ h, h = ((C.L : ℝ) ^ (p + 1 - j))⁻¹ := ⟨_, rfl⟩
  have hh₁0 : 0 < h₁ := hh₁ ▸ by positivity
  have hh0 : 0 < h := hh ▸ by positivity
  have hh₁h : h₁ = h * C.L := by
    rw [hh₁, hh, show p + 1 - j = e + 1 + 1 by omega, pow_succ (C.L : ℝ) (e + 1)]
    field_simp
  have hsp : C.spacing j = h₁ * C.spacing p := by
    rw [C.spacing_eq_pow_mul j, C.spacing_eq_pow_mul p, hh₁, hp, show j + 1 + e = e + 1 + j by omega, pow_add (C.L : ℝ) (e + 1) j]
    field_simp
  have hap := C.spacing_pos p
  rw [← hh]
  -- the sites of the plaquettes in the cube are inner sites
  obtain ⟨Q, hQe⟩ : ∃ Q, Q = siteBox y r₁ := ⟨_, rfl⟩
  rw [← hQe]
  have hQΛ : Q ⊆ Λ := fun x hx => hballΛ (mem_siteBox.2 ((mem_siteBox.1 (hQe ▸ hx)).trans (Nat.le_add_right _ _)))
  have hinner : ∀ x ∈ Q, IsInnerSite Λ x := fun x hx =>
    isInnerSite_of_forall_dinf_le (x := y) (r := r₁) (fun z hz => hballΛ (mem_siteBox.2 (by rwa [dinf_comm] at hz)))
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
  · have h1 := hcur b (innerBondsIn_mono (hQΛ.trans hΛW) hb)
    rw [le_div_iff₀ (by positivity)] at h1
    rw [current_gauge (C.spacing 0 : ℂ) hG U.toConfig fun x => G.carrier_le_complexified (u x).2, AdF1, G.opNorm_Ad (u _).2]
    calc C.spacing j ^ 3 * ‖current (C.spacing 0 : ℂ) hG U.toConfig b.1 b.2‖ = h₁ ^ 3 * (‖current (C.spacing 0 : ℂ) hG U.toConfig b.1 b.2‖ * C.spacing p ^ 3) := by rw [hsp]; ring
      _ ≤ h₁ ^ 3 * α := by gcongr
      _ = h ^ 3 * (C.L ^ 3 * α) := by rw [hh₁h]; ring
      _ ≤ h ^ 3 * t := by
        gcongr
        exact hTt.2

/-- **A field which is regular near a cell is smooth with its current on the cube of the cell** of a layer `i ≥ j + 2` (Core `sec:regular-values`, "The gauge of the cell",
"The near part"). The bounds are asked within `12Ma_{i-1}` of the centre, in the unit `a_{i-1}`. -/
theorem exists_isSmoothPair_lowerCellCube (hG : G.LieInput) {L : ℕ} (hL : 49 ≤ L) :
    ∃ (m₀ : ℕ) (c : ℝ) (Bt : ℝ → ℝ), 0 < c ∧ (∀ β, 0 ≤ Bt β) ∧ ∀ C : CubeSystem, C.L = L → L ^ m₀ ≤ C.M → ∀ {n : ℕ} (ℓ : Label C n) {j : ℕ} (hj : j ≤ C.k)
      (b : (C.pi j hj).Idx), j + 2 ≤ ℓ.cellLayer hj b → ∀ {α : ℝ}, 0 ≤ α → C.M * α ≤ c → ∀ {U : GField G C.size}, ℓ.IsRegularNearCell hj hG b α U →
      ∀ β₁ β' : ℝ, 0 < β' → β' ≤ β₁ → β₁ < 1 → ∀ (βd : ℝ) {t : ℝ}, Bt β₁ * (C.M * α) ≤ t →
      IsSmoothPair G j βd ((C.L : ℝ) ^ (ℓ.cellLayer hj b - j))⁻¹ t β' (PairOn.ofCurrent (C.spacing 0 : ℂ) hG (ℓ.lowerCellCube hj b) U.toConfig) := by
  obtain ⟨m₀, c, Bt, hc, hBt, H⟩ := exists_isSmoothPair_siteBox (G := G) hG hL
  refine ⟨m₀, c, Bt, hc, hBt, ?_⟩
  intro C hCL hM n ℓ j hj b hb α hα hαc U hU β₁ β' hβ' hβ'₁ hβ₁ βd t ht
  have hin : ℓ.cellLayer hj b ≤ C.k := (ℓ.topLayer_le _).trans ℓ.ord_le
  obtain ⟨h1, h2⟩ := hU
  obtain ⟨p, hp⟩ : ∃ p, ℓ.cellLayer hj b = p + 1 := ⟨ℓ.cellLayer hj b - 1, by omega⟩
  obtain ⟨e', he'⟩ : ∃ e', p = j + 1 + e' := ⟨p - (j + 1), by omega⟩
  rw [hp, Nat.add_sub_cancel] at h1 h2
  have hr : (ℓ.cellReach hj b + 2) * (C.pi j hj).side ≤ 3 * (C.M * C.L ^ p) := by
    have h1 : ℓ.cellReach hj b ≤ C.L ^ (e' + 1) := by
      rw [Label.cellReach, ite_eq_left hb, hp, show p + 1 - j - 1 = e' + 1 by omega]
      exact Nat.div_le_self _ _
    have h2 : 1 ≤ C.L ^ (e' + 1) := Nat.one_le_pow _ _ C.L_pos
    calc (ℓ.cellReach hj b + 2) * (C.pi j hj).side ≤ (3 * C.L ^ (e' + 1)) * (C.M * C.L ^ j) := by
          rw [CubeSystem.pi_side]
          exact Nat.mul_le_mul_right _ (by omega)
      _ = _ := by
          rw [he']
          ring
  rw [Label.lowerCellCube, hp]
  exact H C hCL hM (by omega) (by omega) _ hr hα hαc h1 h2 β₁ β' hβ' hβ'₁ hβ₁ βd ht

/-- A field which is regular on a set for a sequence of domains is regular near the cells whose neighbourhood lies in the set and in the domain of the layer below. -/
theorem Label.isRegularNearCell_of_mem_regularFields {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {j : ℕ} {hj : j ≤ C.k} {hG : G.LieInput} {b : (C.pi j hj).Idx} {α : ℝ}
    {U : GField G C.size} {R e : ℕ} {he : e ≤ C.mT} {D : DomainSeq C.toScales e he R} {W : Finset (Site C.size)} (hU : SupportField.restrict W U ∈ regularFields D W hG α)
    (hW : siteBox ((C.pi j hj).centre b) (12 * (C.M * C.L ^ (ℓ.cellLayer hj b - 1))) ⊆ W ∩ D.Ω (ℓ.cellLayer hj b - 1)) : ℓ.IsRegularNearCell hj hG b α U := by
  have hin : ℓ.cellLayer hj b ≤ C.k := (ℓ.topLayer_le _).trans ℓ.ord_le
  obtain ⟨h1, h2⟩ := (restrict_mem_regularFields_iff U).1 hU
  exact ⟨fun q hq => h1 _ (by omega) q (plaquettesIn_mono hW hq), fun q hq => h2 _ (by omega) q (innerBondsIn_mono (hW.trans inter_subset_left) hq)
    (bondsIn_mono (hW.trans inter_subset_right) (innerBondsIn_subset_bondsIn _ hq))⟩

/-- The neighbourhood of a cell of the layer `i ≥ 2` lies in `Ω_{i-1}`, by the separation. -/
theorem Label.siteBox_centre_subset_Ω {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {j : ℕ} {hj : j ≤ C.k} {b : (C.pi j hj).Idx} (hb : 2 ≤ ℓ.cellLayer hj b) :
    siteBox ((C.pi j hj).centre b) (12 * (C.M * C.L ^ (ℓ.cellLayer hj b - 1))) ⊆ ℓ.Ω (ℓ.cellLayer hj b - 1) := fun x hx => by
  have hin : ℓ.cellLayer hj b ≤ n := ℓ.topLayer_le _
  have hmem : (C.pi j hj).centre b ∈ ℓ.Ω (ℓ.cellLayer hj b) := Label.centre_mem_Ω_cellLayer
  obtain ⟨p, hp⟩ : ∃ p, ℓ.cellLayer hj b = p + 1 := ⟨ℓ.cellLayer hj b - 1, by omega⟩
  rw [hp] at hmem hx ⊢
  refine (ℓ.sep p (by omega) (by omega)).mem_of_dinf_le (Nat.succ_pos _) hmem ((mem_siteBox.1 hx).trans ?_)
  rw [Nat.add_sub_cancel, ← mul_assoc]
  exact Nat.le_succ_of_le (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by norm_num)))

end CoreLean.WilsonLoop

end
