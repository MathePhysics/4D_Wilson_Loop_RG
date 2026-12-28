module

public import CoreLean.WilsonLoop.Core.CubeField
public import CoreLean.WilsonLoop.Core.MeanTransportClose

@[expose] public section

/-!
# The bounds at a cube whose tests pass

Core, the first part of the proof of `lem:old-tests`(i): at a cube `□` of `𝗌_{n+1}` at which the plaquette test of `M(V_n)` is at most `a` and the deviation of `V_n` from the reference field
`V^{(n)}_□ = M^n(U_□)` is at most `t`, the field `V_n` is within a multiple of `t` of the reference field on all bonds in `□^∼`, its plaquettes in `□^∼` are at most `2 a L^{-2}` plus a multiple of `t`,
and its transports in `□` differ from `1` by at most a multiple of `t`.
-/

open scoped Classical Matrix Matrix.Norms.L2Operator ENNReal

noncomputable section

namespace CoreLean

namespace WilsonLoop

open Blocks CubeGrid DomainSeq

variable {N : ℕ}

local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

variable {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N] {r : ℝ} {L : ℕ}

omit [CompactSpace G.carrier] in
/-- The deviation of two fields at a bond is the norm of their difference. -/
theorem bondDeviation_le_ofReal_iff {m : ℕ} {V W : GField G m} {b : Fin 4 × Site m} {t : ℝ} (ht : 0 ≤ t) :
    bondDeviation V W b ≤ ENNReal.ofReal t ↔ ‖((V b.1 b.2 : GLN) : Mat) - (W b.1 b.2 : GLN)‖ ≤ t := by
  rw [← norm_coe_mul_inv_sub_one, ← ENNReal.ofReal_le_ofReal_iff ht, ofReal_norm]
  rfl

namespace MinimiserConstants

/-- **A cube whose tests pass** (Core, `def:step-regions`(i), (iii)): the plaquette test of the average `M(V)` is at most `a`, and the deviation of `V` from the reference field of the cube at most
`t`. -/
structure IsTested (K : MinimiserConstants G r L) (hr : G.IsLogRadius r) (hG : G.LieInput) (C : CubeSystem) (eMc : ℕ) (heMc : eMc ≤ C.mT) (n : ℕ) (hk : n < C.k)
    (c : (C.s (n + 1) hk).Idx) (V : GField G (C.cellNum n)) (a t : ℝ) : Prop where
  test : cubeTest C hr eMc K.M₁ heMc (n + 1) hk c hG K.a₀v K.a₁v (stepAverage C.toScales hr n hk V) ≤ ENNReal.ofReal a
  deviation : ∀ b ∈ deviationBonds n hk c, bondDeviation V
    (fieldAverage C.toScales hr n hk.le (K.cubeField hr hG C eMc heMc (n + 1) hk c (stepAverage C.toScales hr n hk V))) b ≤ ENNReal.ofReal t

/-- **The field near the reference field of a cube** (Core, `eq:old-tests-close`): on a union `X` of blocks in `□^{∼2}` on which the plaquettes of the minimiser of the cube are small. -/
theorem exists_norm_sub_cubeField_le [ConnectedSpace G.carrier] (hr : G.IsLogRadius r) (hG : G.LieInput) (L : ℕ) :
    ∃ c₀ C₀ : ℝ, 0 < c₀ ∧ 1 ≤ C₀ ∧ ∀ {K : MinimiserConstants G r L}, K.IsMinimalOrbit hr hG → ∀ {C : CubeSystem} {eMc : ℕ}, K.FitsCubes C eMc → ∀ {heMc : eMc ≤ C.mT} {n : ℕ} {hk : n < C.k},
      20 ≤ C.R (n + 1) → ∀ {c : (C.s (n + 1) hk).Idx} {V : GField G (C.cellNum n)} {a t α : ℝ}, 0 ≤ a → 0 ≤ t → t ≤ c₀ → K.IsTested hr hG C eMc heMc n hk c V a t →
      0 ≤ α → α ≤ c₀ → ∀ {X : Finset (Site C.size)}, (C.cells (n + 1) hk).IsUnion X → X ⊆ cubeSupport C (n + 1) hk c 2 →
      (∀ x μ ν, plaqCorners x μ ν ⊆ X →
        (plaqDev (K.cubeField hr hG C eMc heMc (n + 1) hk c (stepAverage C.toScales hr n hk V)) (x, μ, ν) : ℝ) ≤ α * (C.spacing 0 / C.spacing (n + 1)) ^ 2) →
      (∀ b ∈ C.bondsWithin n hk.le X, ‖((V b.1 b.2 : GLN) : Mat) -
        (fieldAverage C.toScales hr n hk.le (K.cubeField hr hG C eMc heMc (n + 1) hk c (stepAverage C.toScales hr n hk V)) b.1 b.2 : GLN)‖ ≤ C₀ * t) ∧
      ∀ p : Site (C.cellNum n) × Fin 4 × Fin 4, plaqCornerSites n hk.le p ⊆ X →
        (plaqDev (fieldAverage C.toScales hr n hk.le (K.cubeField hr hG C eMc heMc (n + 1) hk c (stepAverage C.toScales hr n hk V))) p : ℝ) ≤ 2 * (α / (C.L : ℝ) ^ 2) ∧
        (plaqDev V p : ℝ) ≤ 2 * (α / (C.L : ℝ) ^ 2) + 4 * (C₀ * t) := by
  by_cases hL : 3 ≤ L ∧ Odd L
  swap
  · exact ⟨1, 1, one_pos, le_rfl, fun {K} _ {C eMc} hF => absurd ⟨hF.L_eq ▸ C.three_le_L, hF.L_eq ▸ C.odd_L⟩ hL⟩
  obtain ⟨c₁, C₁, hc₁, hC₁, H₁⟩ := Scales.exists_norm_sub_le_of_stepStarBonds (G := G) hr L
  obtain ⟨cs, Cs, -, -, H₂⟩ := exists_cubeField_spec (G := G) hr hG L
  refine ⟨min (c₁ / 2) (regAvgSmallConst G r L), C₁, lt_min (half_pos hc₁) (regAvgSmallConst_pos G hr.pos (by omega)), hC₁,
    fun {K} hK {C eMc} hF {heMc n hk} hR {c V a t α} ha ht htc hT hα hαc {X} hX hXc hP => ?_⟩
  obtain rfl := hF.L_eq
  set U := K.cubeField hr hG C eMc heMc (n + 1) hk c (stepAverage C.toScales hr n hk V) with hU
  have hreg := ((hK.cubeTest_le_iff hF c ha).1 hT.test).1
  obtain ⟨-, hA, -, -⟩ := H₂ hK hF (heMc := heMc) hR c K.a₁v_pos.le le_rfl hreg
  have hL1 : (1 : ℝ) ≤ (C.L : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast C.L_pos)
  have hL0 : (0 : ℝ) < (C.L : ℝ) ^ 2 := one_pos.trans_le hL1
  have hαL : 0 ≤ α / (C.L : ℝ) ^ 2 := div_nonneg hα hL0.le
  have hαL' : α / (C.L : ℝ) ^ 2 ≤ α := div_le_self hα hL1
  have hPn : ∀ p : Site (C.cellNum n) × Fin 4 × Fin 4, plaqCornerSites n hk.le p ⊆ X → (plaqDev (fieldAverage C.toScales hr n hk.le U) p : ℝ) ≤ 2 * (α / (C.L : ℝ) ^ 2) := fun p hp =>
    plaqDev_fieldAverage_le_two_mul_of_cells C.toScales hr hk hX n.le_succ hαL (hαL'.trans (hαc.trans (min_le_right _ _)))
      (fun x μ ν hx => (hP x μ ν hx).trans_eq (by rw [← C.spacing_zero_div_succ_sq_mul n, div_mul_eq_mul_div, ← mul_assoc, mul_div_cancel_right₀ _ hL0.ne'])) p hp
  have hclose : ∀ b ∈ C.bondsWithin n hk.le X, ‖((V b.1 b.2 : GLN) : Mat) - (fieldAverage C.toScales hr n hk.le U b.1 b.2 : GLN)‖ ≤ C₁ * t := by
    refine H₁ rfl hk hX ht (htc.trans ((min_le_left _ _).trans (half_le_self hc₁.le))) (mul_nonneg zero_le_two hαL) (by linarith only [hαL', hαc.trans (min_le_left _ _)]) (fun b hb hbX => ?_) hPn
      fun d hd => ?_
    · refine (bondDeviation_le_ofReal_iff ht).1 (hT.deviation b (Scales.mem_stepStarBonds_of_mem_bondsMeeting hX hb (Scales.mem_bondsMeeting.2 (Or.inl (hXc (Scales.mem_bondsWithin.1 hbX).1)))))
    · have h1 := Scales.mem_bondsWithin.1 hd
      rw [← fieldAverage_succ_eq_stepAverage]
      exact (hA d (Scales.mem_bondsWithin.2 ⟨hXc h1.1, hXc h1.2⟩)).symm
  refine ⟨hclose, fun p hp => ⟨hPn p hp, ?_⟩⟩
  have hin : ∀ w ∈ plaqCorners p.1 p.2.1 p.2.2, (C.cells n hk.le).centre w ∈ X := fun w hw => hp (by
    simp only [plaqCorners, plaqCornerSites, Finset.mem_insert, Finset.mem_singleton] at hw ⊢
    exact hw.imp (congrArg _) (Or.imp (congrArg _) (Or.imp (congrArg _) (congrArg _))))
  exact (plaqDev_le_add_four_mul (V := fieldAverage C.toScales hr n hk.le U) fun σ w h1 h2 => hclose (σ, w) (Scales.mem_bondsWithin.2 ⟨hin w h1, hin _ h2⟩)).trans
    (add_le_add_left (hPn p hp) _)

/-- **The bounds at a cube whose tests pass** (see the head of the file). -/
theorem exists_isTested_bounds [ConnectedSpace G.carrier] (hr : G.IsLogRadius r) (hG : G.LieInput) (L : ℕ) :
    ∃ c₀ C₀ : ℝ, 0 < c₀ ∧ 1 ≤ C₀ ∧ ∀ {K : MinimiserConstants G r L}, K.IsMinimalOrbit hr hG → ∀ {C : CubeSystem} {eMc : ℕ}, K.FitsCubes C eMc → ∀ {heMc : eMc ≤ C.mT} {n : ℕ} {hk : n < C.k},
      20 ≤ C.R (n + 1) → ∀ {c : (C.s (n + 1) hk).Idx} {V : GField G (C.cellNum n)} {a t : ℝ}, 0 ≤ a → a ≤ c₀ → 0 ≤ t → t ≤ c₀ → K.IsTested hr hG C eMc heMc n hk c V a t →
      (∀ p : Site (C.cellNum n) × Fin 4 × Fin 4, plaqCornerSites n hk.le p ⊆ cubeSupport C (n + 1) hk c 1 → (plaqDev V p : ℝ) ≤ 2 * (a / (C.L : ℝ) ^ 2) + 4 * (C₀ * t)) ∧
      (∀ z : Site (C.cellNum n), (C.cells (n + 1) hk).centre (parent (C.cells n hk.le) (C.cells (n + 1) hk) z) ∈ (C.s (n + 1) hk).sites c →
        ‖(((TransportRule.mean C.toScales hr hG).transport n hk V z : GLN) : Mat) - 1‖ ≤ C₀ * t) ∧
      ∀ b ∈ C.bondsWithin n hk.le (cubeSupport C (n + 1) hk c 1), ‖((V b.1 b.2 : GLN) : Mat) -
        (fieldAverage C.toScales hr n hk.le (K.cubeField hr hG C eMc heMc (n + 1) hk c (stepAverage C.toScales hr n hk V)) b.1 b.2 : GLN)‖ ≤ C₀ * t := by
  obtain ⟨c₁, C₁, hc₁, hC₁, H₁⟩ := exists_norm_sub_cubeField_le (G := G) hr hG L
  obtain ⟨c₂, C₂, hc₂, hC₂, H₂⟩ := exists_norm_mean_transport_sub_le (G := G) hG G.carrier_le_complexified hr L
  obtain ⟨cs, Cs, -, -, H₃⟩ := exists_cubeField_spec (G := G) hr hG L
  have hC₁0 : 0 < C₁ := one_pos.trans_le hC₁
  refine ⟨min c₁ (min (c₂ / 2) (c₂ / C₁)), max C₁ (C₂ * C₁), lt_min hc₁ (lt_min (half_pos hc₂) (div_pos hc₂ hC₁0)), hC₁.trans (le_max_left _ _),
    fun {K} hK {C eMc} hF {heMc n hk} hR {c V a t} ha hac ht htc hT => ?_⟩
  have hU1 := isUnion_cubeSupport C (n + 1) hk c 1
  have h12 : cubeSupport C (n + 1) hk c 1 ⊆ cubeSupport C (n + 1) hk c 2 := cubeSupport_mono C (n + 1) hk c one_le_two
  obtain ⟨hreg, hPU⟩ := (hK.cubeTest_le_iff hF c ha).1 hT.test
  obtain ⟨hcl, hpl⟩ := H₁ hK hF hR ha ht (htc.trans (min_le_left _ _)) hT ha (hac.trans (min_le_left _ _)) hU1 h12 hPU
  refine ⟨fun p hp => (hpl p hp).2.trans (add_le_add_right (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (le_max_left _ _) ht) (by norm_num)) _), fun z hz => ?_,
    fun b hb => (hcl b hb).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) ht)⟩
  obtain rfl := hF.L_eq
  set U := K.cubeField hr hG C eMc heMc (n + 1) hk c (stepAverage C.toScales hr n hk V) with hU
  have hdvd := C.cells_side_dvd_cells hk.le hk n.le_succ
  set y := parent (C.cells n hk.le) (C.cells (n + 1) hk) z with hy
  have hyc : (C.cells (n + 1) hk).centre y ∈ cubeSupport C (n + 1) hk c 0 := sites_subset_cubeSupport _ _ c 0 hz
  have hM₂R : C.L ^ (n + 1) ≤ C.M₂ * C.R (n + 1) * C.L ^ (n + 1) := Nat.le_mul_of_pos_left _ (Nat.mul_pos (pow_pos C.L_pos _) (by omega))
  have hdist := distGE_unionSites_enlargeIter (C.m (n + 1) hk) (refine (C.m (n + 1) hk) (C.s (n + 1) hk) {c}) 0 1
  rw [C.m_side, one_mul] at hdist
  have hq : (C.cells (n + 1) hk).centre (y + unit _ (0 : Fin 4)) ∈ cubeSupport C (n + 1) hk c 1 :=
    hdist.symm.mem_of_dinf_le ((pow_pos C.L_pos _).trans_le hM₂R) hyc (by
      rw [dinf_comm]
      exact ((C.cells (n + 1) hk).dinf_centre_add_unit_le y 0).trans hM₂R)
  have hyc1 := cubeSupport_mono C (n + 1) hk c zero_le_one hyc
  have hbc : C.bondCells hk ((0 : Fin 4), y) ⊆ cubeSupport C (n + 1) hk c 1 := fun w hw => by
    rw [hU1.mem_iff_centre w]
    rcases Scales.mem_bondCells.1 hw with h | h <;> rw [h]
    · exact hyc1
    · exact hq
  have hcell : ∀ w, parent (C.cells n hk.le) (C.cells (n + 1) hk) w = y → (C.cells n hk.le).centre w ∈ cubeSupport C (n + 1) hk c 1 := fun w hw => by
    rw [hU1.mem_iff_centre, cubeOf_centre_eq_parent hdvd, hw]; exact hyc1
  have hL1 : (1 : ℝ) ≤ (C.L : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast C.L_pos)
  have haL : a / (C.L : ℝ) ^ 2 ≤ a := div_le_self ha hL1
  have hc2 : C₁ * t ≤ c₂ := by
    rw [mul_comm]; exact (le_div_iff₀ hC₁0).1 (htc.trans ((min_le_right _ _).trans (min_le_right _ _)))
  have h4 := H₂ rfl hk ((0 : Fin 4), y) (V := V) (V' := fieldAverage C.toScales hr n hk.le U) (a := 2 * (a / (C.L : ℝ) ^ 2)) (t := C₁ * t)
    (mul_nonneg zero_le_two (div_nonneg ha (one_pos.le.trans hL1))) (by linarith only [haL, hac.trans ((min_le_right _ _).trans (min_le_left _ _))]) (mul_nonneg hC₁0.le ht) hc2
    (fun p hp => (hpl p (hp.trans hbc)).1) z rfl fun ρ w h1 h2 => hcl (ρ, w) (Scales.mem_bondsWithin.2 ⟨hcell w h1, hcell _ h2⟩)
  obtain ⟨-, -, hX, -⟩ := H₃ hK hF (heMc := heMc) hR c K.a₁v_pos.le le_rfl hreg
  have h5 := hX ((C.cells n hk.le).centre z) (h12 (hcell z rfl)) n n.lt_succ_self
  rw [TransportRule.chainStep_of_lt _ _ hk, show (C.cells n hk.le).cubeOf ((C.cells n hk.le).centre z) = z from CubeGrid.cubeOf_centre _] at h5
  rw [h5, OneMemClass.coe_one, Units.val_one] at h4
  exact h4.trans ((mul_assoc _ _ _).symm.trans_le (mul_le_mul_of_nonneg_right (le_max_right _ _) ht))

end MinimiserConstants

end WilsonLoop

end CoreLean

end
