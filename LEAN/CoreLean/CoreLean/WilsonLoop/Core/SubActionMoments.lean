module

public import CoreLean.WilsonLoop.Core.ActionCoefficientOne
public import CoreLean.WilsonLoop.Core.FamilyNearBounds
public import CoreLean.WilsonLoop.Core.SubActionCoefficient
public import CoreLean.WilsonLoop.Core.TorusMoments

/-!
# The second moments of a family less its counterterm

Core (`BALABAN_CORE.tex`), the proof of `lem:cell-energy`, "The moments": let `E` be a family of regular terms of the scale `n + 1`, with a total which is covariant under the isometries of the torus, and let `b` be a coefficient of the family up to an error `ε`. The second moments of the kernel `Π - b Π^a` of the family less its counterterm vanish up to a multiple of `ε + E₀ e^{-δN}`, where `N` is the number of the points of the torus in a direction:
they are the coefficient times the invariant tensor by the symmetries, and the coefficient is `β(E) - b` up to an error by `lem:action-coefficient`.

* `exists_subAction_moments`: the statement, with the facts of the single terms of the family less its counterterm.
-/

@[expose] public section

open Set Filter Topology
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceIndex MultiscaleAverages RetainedSmallField RetainedGauge RetainedVariational Polarisation _root_.CoreLean.GaugeGroup

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] [ConnectedSpace G.carrier]

/-- **The second moments of a family less its counterterm** (Core, the proof of `lem:cell-energy`, "The moments"): the family less its counterterm is a family of regular terms, and has the facts of its single terms, with a multiple of the bound of the family, its polarisation has coefficients which depend on the difference of the sites only, and the second moments of their kernel are at most a multiple of `ε + E₀ e^{-δN}`. -/
theorem exists_subAction_moments (hsimple : G.IsSimple) {L : ℕ} (hL : 28 ≤ L) {hG : G.LieInput} (P₀ : DerivedConstants hG L) (hP₀ : P₀.Good) (eM : ℕ) {α₀ α₁ κ K₉ : ℝ} (hα₀ : 0 < α₀) (hα₁ : 0 < α₁) (hαN : √N * α₀ ≤ 1 / 2) (hκ : polarisationKappa ≤ κ) (hK₉ : 0 ≤ K₉) :
    ∃ Cm δm : ℝ, 0 < Cm ∧ 0 < δm ∧ ∀ (C : CubeSystem) (hCL : C.L = L), C.eM = eM → ∀ P : PairSpaceParams N C G, P.setting.consts.SameNumbers P₀ → P.βd ≤ P₀.βb → ∀ {r : ℝ} (hr : G.IsLogRadius r) (K : MinimiserConstants G r C.L) {n : ℕ} (hn : n + 1 ≤ C.k) {e : ℕ} (he : e ≤ C.mT) (R : ℕ) [NeZero R],
      K.IsMinimalOrbit hr P.setting.hG → K.Fits (DomainSeq.torus C.toScales e he R (n + 1) hn) → 27 ≤ R → C.L ≤ C.L ^ e →
      ∀ (E : RegularFamily N (C.pi (n + 1) hn) (C.cells (n + 1) hn)) {E₀ : ℝ}, E.IsRegular G (fun X ↦ pairSpace P (n + 1) ((C.pi (n + 1) hn).unionSites X) α₀ α₁ α₀) E₀ κ →
      (∀ h : LatticeSymm (C.cellNum (n + 1)), E.torusTotal (C.spacing 0 : ℂ) P.setting.hG (torusMovedMinimiser hr P.setting.hG C.toScales e he R K.a₀v K.a₁v n hn) ∘ h.fieldEquiv (LieSpace P.setting.hG) =ᶠ[𝓝 0] E.torusTotal (C.spacing 0 : ℂ) P.setting.hG (torusMovedMinimiser hr P.setting.hG C.toScales e he R K.a₀v K.a₁v n hn)) →
      ∀ {b : ℂ} {ε : ℝ}, ‖b - polarisationBeta (d := 2) (E.torusTotal (C.spacing 0 : ℂ) P.setting.hG (torusMovedMinimiser hr P.setting.hG C.toScales e he R K.a₀v K.a₁v n hn))‖ ≤ ε → ε ≤ K₉ * E₀ →
      ∀ c : ZoneChart C.seqDom P.setting.pair univ (n + 1) hn,
        (∃ E₁, E₁ ≤ Cm * E₀ ∧ (E.subAction b).IsRegular G (fun X ↦ pairSpace P (n + 1) ((C.pi (n + 1) hn).unionSites X) α₀ α₁ α₀) E₁ κ) ∧
        (∃ r' A, A ≤ Cm * E₀ ∧ HasNearBounds c (E.subAction b).toTermFamily r' A κ (P₀.δ / 2)) ∧
        ∃ Pt : LBond (zoneT C.seqDom P.setting.pair univ (n + 1) hn) → LBond (zoneT C.seqDom P.setting.pair univ (n + 1) hn) → ℂ,
          (∀ B₁ B₂, polForm C.seqDom c (E.subAction b).toTermFamily B₁ B₂ = ∑ b, ∑ b', Pt b b' * Matrix.trace ((B₁ b : Matrix (Fin N) (Fin N) ℂ) * (B₂ b' : Matrix (Fin N) (Fin N) ℂ))) ∧
          (∀ (μ ν : Fin 4) (x y : Site (nn (hS C.seqDom) C.seqDom.mT C.seqDom.k (n + 1))), Pt (zoneBond C.seqDom P.setting.pair hn x μ) (zoneBond C.seqDom P.setting.pair hn y ν) = polK C.seqDom P.setting.pair hn Pt μ ν (y - x)) ∧
          ∀ μ ν κ' l, ‖∑ z, polK C.seqDom P.setting.pair hn Pt μ ν z * ((nc z κ' : ℂ) * (nc z l : ℂ))‖ ≤ Cm * (ε + E₀ * Real.exp (-δm * (C.cellNum (n + 1) : ℝ))) := by
  classical
  by_cases hT : ∃ R₀ : SeqDom, R₀.L = L
  swap
  · exact ⟨1, 1, one_pos, one_pos, fun C hCL ↦ (hT ⟨C.seqDom, hCL⟩).elim⟩
  obtain ⟨R₀, rfl⟩ := hT
  -- the constants
  obtain ⟨a, c₀, C₀, ha, hc₀, hC₀, hnear⟩ := exists_hasNearBounds_toTermFamily (G := G) hG R₀ P₀ hP₀
  obtain ⟨Cβ, hCβ, hbeta⟩ := exists_norm_polarisationBeta_le_of_hasNearBounds hsimple hG
  obtain ⟨Cac, δac, hCac, hδac, -, haction⟩ := exists_norm_polarisationBeta_action_sub_one_le hsimple hL P₀ hP₀
  obtain ⟨Ct, hCt, hmoments⟩ := exists_torusMoments hG (hsimple.simpleLie hG)
  have hδ := P₀.δ_pos
  have hLpos : (0 : ℝ) < (R₀.L : ℝ) ^ eM := pow_pos (Nat.cast_pos.2 R₀.Lpos) _
  have hκ' : 2 ^ 9 * (6 * Real.log 2 + 1) + 2 ≤ κ := le_polarisationKappa.trans hκ
  have hκ0 : 0 ≤ κ := le_trans (by have := Real.log_nonneg one_le_two; positivity) hκ'
  obtain ⟨ρ, hρ, hρδ, hρM⟩ : ∃ ρ : ℝ, 0 < ρ ∧ 2 * ρ ≤ P₀.δ / 2 ∧ 2 * ρ * (R₀.L : ℝ) ^ eM ≤ 1 := by
    refine ⟨min (P₀.δ / 4) (1 / (2 * (R₀.L : ℝ) ^ eM)), lt_min (by positivity) (by positivity), by linarith only [min_le_left (P₀.δ / 4) (1 / (2 * (R₀.L : ℝ) ^ eM))], ?_⟩
    calc 2 * min (P₀.δ / 4) (1 / (2 * (R₀.L : ℝ) ^ eM)) * (R₀.L : ℝ) ^ eM ≤ 2 * (1 / (2 * (R₀.L : ℝ) ^ eM)) * (R₀.L : ℝ) ^ eM := by gcongr; exact min_le_right _ _
      _ = 1 := by field_simp
  have hexp : 0 < 1 - Real.exp (-(ρ / 2 / 4)) := sub_pos.2 (Real.exp_lt_one_iff.2 (by linarith only [hρ]))
  obtain ⟨q, hq⟩ : ∃ q, q = (C₀ / min (min α₀ α₁) a) ^ 2 := ⟨_, rfl⟩
  have hq0 : 0 ≤ q := hq ▸ sq_nonneg _
  obtain ⟨W, hW⟩ : ∃ W, W = Cβ * (2 / (1 - Real.exp (-(ρ / 2 / 4)))) ^ 4 * q * expMoment 4 2 (ρ / 2) := ⟨_, rfl⟩
  have hW0 : 0 ≤ W := by
    have := expMoment_nonneg (d := 4) 2 (ρ / 2)
    rw [hW]
    positivity
  obtain ⟨X, hX⟩ : ∃ X, X = 96 * (√N * α₀) ^ 2 * Real.exp (80 * κ) := ⟨_, rfl⟩
  have hX0 : 0 ≤ X := by rw [hX]; positivity
  -- the bound of the terms of the family less its counterterm is `Y E₀`
  obtain ⟨Y, hY⟩ : ∃ Y, Y = q * (1 + (W + K₉) * X) := ⟨_, rfl⟩
  have hY0 : 0 ≤ Y := by rw [hY]; positivity
  obtain ⟨V, hV⟩ : ∃ V, V = 51 * 5040 * (4 / (ρ / 2)) ^ 7 * Real.exp (5 * (ρ / 2) / 2) * (Ct * (2 / (1 - Real.exp (-(ρ / 2 / 4)))) ^ 4) := ⟨_, rfl⟩
  have hV0 : 0 ≤ V := by rw [hV]; positivity
  refine ⟨2 * (1 + (W + K₉) * Cac) + 18 * (V * Y) + Y + (1 + (W + K₉) * X), min δac (ρ / 2) / 4, by positivity, by have := lt_min hδac (half_pos hρ); positivity, ?_⟩
  intro C hCL hCe P hP hβd r hr K n hn e he R _ H hK hR hLe E E₀ hE hcov b ε hb hε c
  have hL' : 28 ≤ C.L := hCL ▸ hL
  have hE₀ : 0 ≤ E₀ := hE.nonneg fun _ ↦ ⟨_, PairOn.trivial_mem_pairSpace hα₀.le hα₁.le hα₀.le⟩
  have hε0 : 0 ≤ ε := (norm_nonneg _).trans hb
  have hM : 2 * ρ * (C.seqDom.L : ℝ) ^ C.seqDom.mM ≤ 1 := by
    change 2 * ρ * (C.L : ℝ) ^ C.eM ≤ 1
    rw [hCL, hCe]
    exact hρM
  have hnn := (C.pairSeq.cellNum_eq_nn hn).symm
  obtain ⟨P₁, hP₁, hPS⟩ : ∃ P₁ : DerivedConstants P.setting.hG C.L, P₁.Good ∧ P.setting.consts.SameNumbers P₁ := by
    have key : ∀ {L' : ℕ} (_ : L' = R₀.L) (Q : DerivedConstants hG L'), Q.SameNumbers P₀ → ∃ P₁ : DerivedConstants hG L', P₁.Good ∧ Q.SameNumbers P₁ := by
      rintro L' rfl Q hQ
      exact ⟨P₀, hP₀, hQ⟩
    exact key hCL P.setting.consts hP
  have hπ : (C.cells (n + 1) hn).side ≤ (C.pi (n + 1) hn).side := Nat.le_of_dvd (C.pi (n + 1) hn).side_pos (CubeSystem.cells_side_dvd_pi hn)
  have hc2 : 2 ≤ (C.cells (n + 1) hn).num := C.toScales.two_le_cellNum (n + 1)
  have hRM : 2 * C.L ≤ R * C.L ^ e := Nat.mul_le_mul ((by norm_num : 2 ≤ 27).trans hR) hLe
  -- the coefficient of the family, and the number `b`
  obtain ⟨hFc, hFβ⟩ := hbeta (hnear P hCL hP hL' hβd hn c E hα₀ hα₁ hE) hκ' hρ hρδ hM hnn (hE.eventually_torusTotal_eq_polPhi H hK hR hLe hP₁ hPS hL' hα₀ hα₁ c)
  replace hFβ := hFβ.trans_eq (show _ = W * E₀ by rw [hW, hq]; ring)
  have hbn : ‖b‖ ≤ (W + K₉) * E₀ := by
    have h1 := norm_add_le (b - polarisationBeta (d := 2) (E.torusTotal (C.spacing 0 : ℂ) P.setting.hG (torusMovedMinimiser hr P.setting.hG C.toScales e he R K.a₀v K.a₁v n hn))) (polarisationBeta (d := 2) (E.torusTotal (C.spacing 0 : ℂ) P.setting.hG (torusMovedMinimiser hr P.setting.hG C.toScales e he R K.a₀v K.a₁v n hn)))
    rw [sub_add_cancel] at h1
    linarith only [h1, hb, hε, hFβ]
  -- the family less its counterterm
  have hE' := hE.subAction_pairSpace hαN hκ0 b
  have h1 := hnear P hCL hP hL' hβd hn c (E.subAction b) hα₀ hα₁ hE'
  have hA : (C₀ / min (min α₀ α₁) a) ^ 2 * (E₀ + ‖b‖ * (96 * (√N * α₀) ^ 2 * Real.exp (80 * κ))) ≤ Y * E₀ := by
    rw [← hq, ← hX, hY]
    calc q * (E₀ + ‖b‖ * X) ≤ q * (E₀ + (W + K₉) * E₀ * X) := by gcongr
      _ = q * (1 + (W + K₉) * X) * E₀ := by ring
  have hcov' := fun h : LatticeSymm (C.cellNum (n + 1)) ↦ E.torusTotal_subAction_covariant b hπ hc2 (C.spacing 0 : ℂ) hRM (H.minimalOrbit_univ hK) K.a₁v_pos.le h (hcov h)
  obtain ⟨Pt, hPt, -, htr, hmom⟩ := hmoments h1 hκ' hρ hρδ hM hnn fun h ↦ hE'.eventually_polPhi_fieldEquiv H hK hR hLe hP₁ hPS hL' hα₀ hα₁ c (hcov' h)
  have h2 := hE'.eventually_torusTotal_eq_polPhi H hK hR hLe hP₁ hPS hL' hα₀ hα₁ c
  have h3 := polarisationBeta_eq_mul hsimple hnn h1.analyticAt_polPhi.contDiffAt h2 hPt
  have hE₁ : E₀ + ‖b‖ * (96 * (√N * α₀) ^ 2 * Real.exp (80 * κ)) ≤ (1 + (W + K₉) * X) * E₀ := by
    rw [← hX]
    calc E₀ + ‖b‖ * X ≤ E₀ + (W + K₉) * E₀ * X := by gcongr
      _ = (1 + (W + K₉) * X) * E₀ := by ring
  refine ⟨⟨_, hE₁.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) hE₀), hE'⟩, ⟨_, _, hA.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_of_le (by positivity) le_rfl |>.trans (le_add_of_nonneg_right (by positivity))) hE₀), h1⟩, Pt, hPt, htr, ?_⟩
  -- the number of the points of the torus
  obtain ⟨z, hz⟩ : ∃ z, z = Real.exp (-(min δac (ρ / 2) / 4) * (C.cellNum (n + 1) : ℝ)) := ⟨_, rfl⟩
  have hz0 : 0 < z := hz ▸ Real.exp_pos _
  have hnR : (0 : ℝ) ≤ C.cellNum (n + 1) := Nat.cast_nonneg _
  have hell : ellT C.seqDom.L C.seqDom.mT / sp C.seqDom.L C.seqDom.k (n + 1) = C.cellNum (n + 1) :=
    (nn_eq_ell C.seqDom hn).symm.trans (congrArg (Nat.cast (R := ℝ)) hnn)
  have hnnR : ((nn (hS C.seqDom) C.seqDom.mT C.seqDom.k (n + 1) : ℕ) : ℝ) = C.cellNum (n + 1) := congrArg (Nat.cast (R := ℝ)) hnn
  have hz1 : Real.exp (-(δac * (ellT C.seqDom.L C.seqDom.mT / (4 * sp C.seqDom.L C.seqDom.k (n + 1))))) ≤ z := by
    rw [mul_comm (4 : ℝ), ← div_div, hell, hz, Real.exp_le_exp]
    have := mul_le_mul_of_nonneg_right (min_le_left δac (ρ / 2)) hnR
    linarith only [this]
  have hz2 : Real.exp (-(ρ / 2 * (nn (hS C.seqDom) C.seqDom.mT C.seqDom.k (n + 1) : ℕ) / 4)) ≤ z := by
    rw [hnnR, hz, Real.exp_le_exp]
    have := mul_le_mul_of_nonneg_right (min_le_right δac (ρ / 2)) hnR
    linarith only [this]
  -- the coefficient of the family less its counterterm
  have hAc : ContDiffAt ℝ 2 (fun B ↦ action (torusMovedMinimiser hr P.setting.hG C.toScales e he R K.a₀v K.a₁v n hn B)) 0 :=
    contDiffAt_of_eventuallyEq_comp_complex _ (actPhi_analyticAt C.seqDom P.setting.pair hn c (C_d_mul_cubeEps_pos P.setting.pair)).contDiffAt (eventually_action_torusMovedMinimiser_eq_actPhi H hK hR hLe R₀ hCL P₀ hP₀ hP hL' c)
  have h4 := norm_polarisationBeta_sub_const_mul_le hFc hAc b hb (haction C hCL P hP hβd hr K hn he R H hK hR hLe)
  have h5 : (E.subAction b).torusTotal (C.spacing 0 : ℂ) P.setting.hG (torusMovedMinimiser hr P.setting.hG C.toScales e he R K.a₀v K.a₁v n hn) = fun B ↦ E.torusTotal (C.spacing 0 : ℂ) P.setting.hG (torusMovedMinimiser hr P.setting.hG C.toScales e he R K.a₀v K.a₁v n hn) B - b * action (torusMovedMinimiser hr P.setting.hG C.toScales e he R K.a₀v K.a₁v n hn B) :=
    funext fun B ↦ E.torusTotal_subAction b hπ hc2 _ _ _ B
  obtain ⟨S₀, hS₀⟩ : ∃ S₀, S₀ = ∑ x, polK C.seqDom P.setting.pair hn Pt 0 1 x * ((nc x 0 : ℂ) * (nc x 1 : ℂ)) := ⟨_, rfl⟩
  have h6 : ‖S₀‖ ≤ ε + (W + K₉) * E₀ * (Cac * z) := by
    have hN1 : (1 : ℝ) ≤ N := Nat.one_le_cast.2 (NeZero.pos N)
    have h13 : polarisationBeta (d := 2) ((E.subAction b).torusTotal (C.spacing 0 : ℂ) P.setting.hG (torusMovedMinimiser hr P.setting.hG C.toScales e he R K.a₀v K.a₁v n hn)) = N * S₀ := h3.trans (congrArg (fun w : ℂ ↦ N * w) hS₀.symm)
    rw [← h5, h13, norm_mul, Complex.norm_natCast] at h4
    calc ‖S₀‖ ≤ N * ‖S₀‖ := le_mul_of_one_le_left (norm_nonneg _) hN1
      _ ≤ _ := h4
      _ ≤ ε + (W * E₀ + K₉ * E₀) * (Cac * z) := by gcongr
      _ = _ := by ring
  -- the error of the moments of the torus
  obtain ⟨t, ht⟩ : ∃ t, t = torusMomentError (ρ / 2) (Ct * (2 / (1 - Real.exp (-(ρ / 2 / 4)))) ^ 4 * ((C₀ / min (min α₀ α₁) a) ^ 2 * (E₀ + ‖b‖ * (96 * (√N * α₀) ^ 2 * Real.exp (80 * κ))))) (nn (hS C.seqDom) C.seqDom.mT C.seqDom.k (n + 1)) := ⟨_, rfl⟩
  have h7 : t ≤ V * Y * (E₀ * z) := by
    rw [ht, torusMomentError]
    calc _ = V * ((C₀ / min (min α₀ α₁) a) ^ 2 * (E₀ + ‖b‖ * (96 * (√N * α₀) ^ 2 * Real.exp (80 * κ)))) * Real.exp (-(ρ / 2 * (nn (hS C.seqDom) C.seqDom.mT C.seqDom.k (n + 1) : ℕ) / 4)) := by rw [hV]; ring
      _ ≤ V * (Y * E₀) * z := by gcongr
      _ = _ := by ring
  obtain ⟨m, hm⟩ : ∃ m, m = ∑ x, polK C.seqDom P.setting.pair hn Pt 1 2 x * ((nc x 1 : ℂ) * (nc x 2 : ℂ)) := ⟨_, rfl⟩
  rw [← ht, ← hm] at hmom
  have h8 : ‖m‖ ≤ ‖S₀‖ + 6 * t := by
    have h9 := hmom 0 1 0 1
    rw [← hS₀, show ((invTensor 0 1 0 1 : ℝ) : ℂ) = 1 by simp [invTensor], mul_one] at h9
    have h10 := norm_sub_norm_le m S₀
    rw [norm_sub_rev] at h10
    linarith only [h9, h10]
  intro μ ν κ' l
  have h9 : ‖m * (invTensor μ ν κ' l : ℂ)‖ ≤ ‖m‖ * 2 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (abs_invTensor_le μ ν κ' l) (norm_nonneg _)
  have h10 := (norm_le_insert' _ _).trans (add_le_add h9 (hmom μ ν κ' l))
  refine h10.trans ?_
  rw [← hz]
  have h11 : (2 * (1 + (W + K₉) * Cac) + 18 * (V * Y) + Y + (1 + (W + K₉) * X)) * (ε + E₀ * z) = 2 * (ε + (W + K₉) * E₀ * (Cac * z)) + 18 * (V * Y * (E₀ * z)) + ((2 * ((W + K₉) * Cac) + 18 * (V * Y) + Y + (1 + (W + K₉) * X)) * ε + (3 + Y + (W + K₉) * X) * (E₀ * z)) := by ring
  have h12 : 0 ≤ (2 * ((W + K₉) * Cac) + 18 * (V * Y) + Y + (1 + (W + K₉) * X)) * ε + (3 + Y + (W + K₉) * X) * (E₀ * z) := by positivity
  linarith only [h6, h7, h8, h11, h12]

end CoreLean.WilsonLoop

end
