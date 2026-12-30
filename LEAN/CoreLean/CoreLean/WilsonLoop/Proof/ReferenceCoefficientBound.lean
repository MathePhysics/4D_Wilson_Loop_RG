module

public import CoreLean.WilsonLoop.Proof.CellSmooth

/-!
# The coefficient of a family is bounded by the bound of the family

Core (`BALABAN_CORE.tex`), `def:reference-coefficient` with `prop:polarisation`: a coefficient `β` of a family of regular terms with the bound `E₀` at a reference length
satisfies `|β| ≤ C_β E₀` (`exists_abs_le_of_isRefCoeff`).  The coefficient `β(𝐄)` itself is bounded by the decay of the second derivative of the terms
(`exists_norm_polarisationBeta_le_of_hasNearBounds`), and `β` differs from it by at most `K₉ E₀`.
-/

@[expose] public section

open Set Filter Topology
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceIndex MultiscaleAverages RetainedSmallField RetainedGauge RetainedVariational Polarisation _root_.CoreLean.GaugeGroup

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] [ConnectedSpace G.carrier]

/-- **The coefficient of a family with the bound `E₀` is at most `C_β E₀`** (Core `def:reference-coefficient`), with a number `C_β` which depends on the constants only. -/
theorem exists_abs_le_of_isRefCoeff (hsimple : G.IsSimple) {L : ℕ} (hL : 49 ≤ L) {P₀ : DerivedConstants G.lieInput_of_compactSpace L} (hP₀ : P₀.Good) {βd : ℝ}
    (hβd : βd ≤ P₀.βb) (Br : ℝ) (mc eM : ℕ) {α₀ α₁ κ : ℝ} (hα₀ : 0 < α₀) (hα₁ : 0 < α₁) (hκ : polarisationKappa ≤ κ) (K₉ : ℝ) :
    ∃ Cβ : ℝ, 0 < Cβ ∧ ∀ C : CubeSystem, C.L = L → C.eM = eM → ∀ (c : DensityConstants C G), c.minimiser.IsMinimalOrbit c.hr c.hG →
      ∀ Pp : PairSpaceParams N C G, Pp.HasNumbers P₀ βd Br mc → ∀ {j : ℕ} (hj : j + 1 ≤ C.k) (E : RegularFamily N (C.pi (j + 1) hj) (C.cells (j + 1) hj)) {E₀ : ℝ},
        E.IsRegular G (fun X ↦ pairSpace Pp (j + 1) ((C.pi (j + 1) hj).unionSites X) α₀ α₁ α₀) E₀ κ →
      ∀ {ℓr β : ℝ}, 0 ≤ ℓr → c.IsRefCoeff K₉ ℓr hj E E₀ β → |β| ≤ Cβ * E₀ := by
  have hG : G.LieInput := G.lieInput_of_compactSpace
  by_cases hT : ∃ R₀ : SeqDom, R₀.L = L
  swap
  · exact ⟨1, one_pos, fun C hCL ↦ (hT ⟨C.seqDom, hCL⟩).elim⟩
  obtain ⟨R₀, rfl⟩ := hT
  -- the constants
  obtain ⟨a, c₀, C₀, ha, hc₀, hC₀, hnear⟩ := exists_hasNearBounds_toTermFamily (G := G) hG R₀ P₀ hP₀
  obtain ⟨Cβ, hCβ, hbeta⟩ := exists_norm_polarisationBeta_le_of_hasNearBounds hsimple hG
  have hδ := P₀.δ_pos
  have hLpos : (0 : ℝ) < (R₀.L : ℝ) ^ eM := pow_pos (Nat.cast_pos.2 R₀.Lpos) _
  have hκ' : 2 ^ 9 * (6 * Real.log 2 + 1) + 2 ≤ κ := le_polarisationKappa.trans hκ
  obtain ⟨ρ, hρ, hρδ, hρM⟩ : ∃ ρ : ℝ, 0 < ρ ∧ 2 * ρ ≤ P₀.δ / 2 ∧ 2 * ρ * (R₀.L : ℝ) ^ eM ≤ 1 := by
    refine ⟨min (P₀.δ / 4) (1 / (2 * (R₀.L : ℝ) ^ eM)), lt_min (by positivity) (by positivity), by linarith only [min_le_left (P₀.δ / 4) (1 / (2 * (R₀.L : ℝ) ^ eM))], ?_⟩
    calc 2 * min (P₀.δ / 4) (1 / (2 * (R₀.L : ℝ) ^ eM)) * (R₀.L : ℝ) ^ eM ≤ 2 * (1 / (2 * (R₀.L : ℝ) ^ eM)) * (R₀.L : ℝ) ^ eM := by gcongr; exact min_le_right _ _
      _ = 1 := by field_simp
  obtain ⟨W, hW⟩ : ∃ W, W = Cβ * (2 / (1 - Real.exp (-(ρ / 2 / 4)))) ^ 4 * (C₀ / min (min α₀ α₁) a) ^ 2 * expMoment 4 2 (ρ / 2) := ⟨_, rfl⟩
  have hW0 : 0 ≤ W := by
    have h1 := expMoment_nonneg (d := 4) 2 (ρ / 2)
    have h2 : 0 < 1 - Real.exp (-(ρ / 2 / 4)) := sub_pos.2 (Real.exp_lt_one_iff.2 (by linarith only [hρ]))
    rw [hW]
    positivity
  refine ⟨W + |K₉| + 1, by positivity, ?_⟩
  intro C hCL hCe c hK Pp hPp j hj E E₀ hE ℓr β hℓ hβr
  have : NeZero c.minimiser.R₂ := ⟨c.minimiser.R₂_pos.ne'⟩
  have hP := hPp.sameNumbers
  have hL28 : 28 ≤ C.L := by omega
  have hE₀ : 0 ≤ E₀ := hE.nonneg fun _ ↦ ⟨_, PairOn.trivial_mem_pairSpace hα₀.le hα₁.le hα₀.le⟩
  have hb : ‖(β : ℂ) - c.familyCoeff hj E‖ ≤ |K₉| * E₀ := by
    refine hβr.trans ?_
    rw [CubeSystem.refBound]
    have hu : Real.exp (-(ℓr / (16 * C.M * C.L ^ (j + 1)))) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      exact neg_nonpos.2 (by positivity)
    calc K₉ * E₀ * Real.exp (-(ℓr / (16 * C.M * C.L ^ (j + 1)))) ≤ |K₉| * E₀ * Real.exp (-(ℓr / (16 * C.M * C.L ^ (j + 1)))) := by
          gcongr
          exact le_abs_self _
      _ ≤ |K₉| * E₀ := mul_le_of_le_one_right (by positivity) hu
  obtain ⟨ch⟩ := zone_chart_univ hG G.isClosed_mats R₀ P₀ hP₀ C.seqDom Pp.setting.pair hCL hP Pp.setting.layer_ϱb.ge
    (Pp.setting.pair.two_mul_mul_pow_mc_le (by rw [C.seqDom_L]; omega)) (Nat.le_add_left 1 j) hj
  have hR : 27 ≤ c.minimiser.R₂ := by
    have h1 := c.minimiser.twentyOne_mul_le_R₂
    have h2 := c.minimiser.one_lt_L
    omega
  have hLe : C.L ≤ C.L ^ c.eMc := by
    refine le_trans ?_ c.L_mul_R₂_add_one_mul_M₁_le
    rw [mul_assoc]
    exact Nat.le_mul_of_pos_right _ (Nat.mul_pos (Nat.succ_pos _) c.minimiser.M₁_pos)
  have hM : 2 * ρ * (C.seqDom.L : ℝ) ^ C.seqDom.mM ≤ 1 := by
    change 2 * ρ * (C.L : ℝ) ^ C.eM ≤ 1
    rw [hCL, hCe]
    exact hρM
  obtain ⟨P₁, hP₁, hPS⟩ : ∃ P₁ : DerivedConstants Pp.setting.hG C.L, P₁.Good ∧ Pp.setting.consts.SameNumbers P₁ := by
    have key : ∀ {L' : ℕ} (_ : L' = R₀.L) (Q : DerivedConstants hG L'), Q.SameNumbers P₀ → ∃ P₁ : DerivedConstants hG L', P₁.Good ∧ Q.SameNumbers P₁ := by
      rintro L' rfl Q hQ
      exact ⟨P₀, hP₀, hQ⟩
    exact key hCL Pp.setting.consts hP
  have hFβ := (hbeta (hnear Pp hCL hP hL28 (hPp.βd_eq.trans_le hβd) hj ch E hα₀ hα₁ hE) hκ' hρ hρδ hM (C.pairSeq.cellNum_eq_nn hj).symm
    (hE.eventually_torusTotal_eq_polPhi hK (c.fits_torus hj) hR hLe hP₁ hPS hL28 hα₀ hα₁ ch)).2
  have hF : ‖c.familyCoeff hj E‖ ≤ W * E₀ := hFβ.trans_eq (by rw [hW]; ring)
  have h1 := norm_add_le ((β : ℂ) - c.familyCoeff hj E) (c.familyCoeff hj E)
  rw [sub_add_cancel, Complex.norm_real, Real.norm_eq_abs] at h1
  calc |β| ≤ |K₉| * E₀ + W * E₀ := h1.trans (add_le_add hb hF)
    _ ≤ (W + |K₉| + 1) * E₀ := by linarith only [hE₀]

end CoreLean.WilsonLoop

end
