module

public import CoreLean.WilsonLoop.Core.ActionMoments
public import CoreLean.WilsonLoop.Core.ActionTorusTotal
public import CoreLean.WilsonLoop.Core.CovariantMoments
public import CoreLean.WilsonLoop.Core.PartialTotal
public import CoreLean.WilsonLoop.ForMathlib.Analysis.SpecialFunctions.MulExpNeg
public import CoreLean.WilsonLoop.Proof.CellEnergy
public import CoreLean.WilsonLoop.Proof.FamilyCoefficientBound
public import CoreLean.WilsonLoop.Proof.FamilyTotalSetting

/-!
# The second moments of a family less its counterterm vanish — Core `lem:cell-energy`

The counterterm `β 𝒜` of a family `𝐄` of regular terms is chosen so that the second moments of the
polarisation of `𝐄 − β 𝒜` vanish (Core `lem:cell-energy`, the proof, "The moments").  Those of `𝐄`
are `β(𝐄) T_{μνκλ}` up to an exponentially small error (`prop:polarisation`(iv)), those of the
action are `T_{μνκλ}` up to such an error (`lem:action-coefficient`(iii)), and `β` differs from
`β(𝐄)` by at most `K₉ E₀ e^{−ℓ_r/(16 M a_{j+1})}` (`def:reference-coefficient`).

## Main statements

* `DensityConstants.exists_norm_polarisationMoment_subAction_le`: the second moments of the
  polarisation of the total of `𝐄 − β 𝒜` at the minimal configurations.
* `DensityConstants.IsCovariantFamily.subAction`: the total less the counterterm is invariant under
  the isometries (`DensityConstants.IsCovariantFamily`, `Proof/CellEnergy.lean`).

## References

* Core `lem:cell-energy`, `prop:polarisation`, `lem:action-coefficient`,
  `def:reference-coefficient`.
-/

@[expose] public section

open Filter Set
open scoped Topology Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

namespace WilsonLoop

open RetainedSmallField Lattices

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]

namespace DensityConstants

variable {C : CubeSystem} {c : DensityConstants C G} {j : ℕ} {hj : j + 1 ≤ C.k}

/-- The total of a family less its counterterm at the minimal configurations. -/
theorem familyTotal_subAction (E : RegularFamily N (C.pi (j + 1) hj) (C.cells (j + 1) hj)) (β : ℂ) :
    haveI : NeZero c.minimiser.R₂ := ⟨c.minimiser.R₂_pos.ne'⟩
    c.familyTotal hj (E.subAction β) = c.familyTotal hj E + fun B ↦ -β * action
      (torusMovedMinimiser c.hr c.hG C.toScales c.eMc c.heMc c.minimiser.R₂ c.a₀v c.a₁v j hj B) :=
  haveI : NeZero c.minimiser.R₂ := ⟨c.minimiser.R₂_pos.ne'⟩
  E.torusTotal_subAction_eq_add β
    (Nat.le_of_dvd (C.pi (j + 1) hj).side_pos (C.cells_side_dvd_pi hj)) (C.two_le_cellNum _) _ _ _

/-- **A family less its counterterm is covariant if the family is** (Core `lem:cell-energy`, the
proof): the action at the minimal configurations is invariant under the isometries. -/
theorem IsCovariantFamily.subAction {E : RegularFamily N (C.pi (j + 1) hj) (C.cells (j + 1) hj)}
    (h : c.IsCovariantFamily hj E) (hc : c.minimiser.IsMinimalOrbit c.hr c.hG) (β : ℂ) :
    c.IsCovariantFamily hj (E.subAction β) := fun g ↦ by
  have : NeZero c.minimiser.R₂ := ⟨c.minimiser.R₂_pos.ne'⟩
  have hK := c.fits_torus hj
  rw [familyTotal_subAction]
  filter_upwards [h g] with B hB
  refine congrArg₂ (· + ·) hB (congrArg (-β * ·) ?_)
  exact action_torusMovedMinimiser_fieldEquiv hK.two_mul_L_le (hc.minimalOrbit_univ hK)
    c.minimiser.a₁v_pos.le g B

variable [ConnectedSpace G.carrier]

/-- Combine the errors of the family, the action and the reference coefficient
at a common decay rate (Core `lem:cell-energy`, "The moments"). -/
private theorem norm_sub_counterterm_le {M MA T b : ℂ} {β A E₀ Cβ Cac K₉ : ℝ}
    {δm δ₄ δac n ℓ d : ℝ} (hA : 0 ≤ A) (hE₀ : 0 ≤ E₀) (hCβ : 0 ≤ Cβ) (hCac : 0 < Cac)
    (hn : 0 ≤ n) (hℓ : 0 ≤ ℓ) (hδ₁ : δm ≤ δ₄ / 4) (hδ₂ : δm ≤ δac / 4) (hδ₃ : δm ≤ d)
    (h₁ : ‖M - b * T‖ ≤ A * E₀ * Real.exp (-(δ₄ * n / 4)))
    (h₂ : ‖MA - T‖ ≤ Cac * Real.exp (-(δac * n / 4))) (hT : ‖T‖ ≤ 2)
    (hβ : ‖(β : ℂ) - b‖ ≤ K₉ * E₀ * Real.exp (-(d * ℓ)))
    (hβ' : |β| ≤ (Cβ + |K₉|) * E₀) :
    ‖M + -β * MA‖ ≤ (A + (Cβ + |K₉|) * Cac + 2 * |K₉|) * E₀ *
      (Real.exp (-δm * n) + Real.exp (-δm * ℓ)) := by
  set X := Real.exp (-δm * n)
  set Y := Real.exp (-δm * ℓ)
  have hX : 0 ≤ X := (Real.exp_pos _).le
  have hY : 0 ≤ Y := (Real.exp_pos _).le
  have e₁ : Real.exp (-(δ₄ * n / 4)) ≤ X := by
    rw [mul_div_right_comm, ← neg_mul]
    exact Real.exp_neg_mul_le_exp_neg_mul hδ₁ hn
  have e₂ : Real.exp (-(δac * n / 4)) ≤ X := by
    rw [mul_div_right_comm, ← neg_mul]
    exact Real.exp_neg_mul_le_exp_neg_mul hδ₂ hn
  have e₃ : Real.exp (-(d * ℓ)) ≤ Y := by
    rw [← neg_mul]
    exact Real.exp_neg_mul_le_exp_neg_mul hδ₃ hℓ
  have t₁ : ‖M - b * T‖ ≤ A * E₀ * X :=
    h₁.trans (mul_le_mul_of_nonneg_left e₁ (mul_nonneg hA hE₀))
  have t₂ : ‖(β : ℂ) * (MA - T)‖ ≤ (Cβ + |K₉|) * E₀ * (Cac * X) := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul hβ' (h₂.trans (mul_le_mul_of_nonneg_left e₂ hCac.le)) (norm_nonneg _)
      ((abs_nonneg _).trans hβ')
  have t₃ : ‖((β : ℂ) - b) * T‖ ≤ |K₉| * E₀ * Y * 2 := by
    rw [norm_mul]
    refine mul_le_mul (hβ.trans ?_) hT (norm_nonneg _) (by positivity)
    exact mul_le_mul (mul_le_mul_of_nonneg_right (le_abs_self K₉) hE₀) e₃ (Real.exp_pos _).le
      (by positivity)
  have key : M + -β * MA = (M - b * T) - β * (MA - T) - (β - b) * T := by ring
  rw [key]
  refine ((norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add t₁ t₂))
    t₃)).trans ?_
  have s₁ := mul_nonneg (mul_nonneg hA hE₀) hY
  have s₂ : 0 ≤ (Cβ + |K₉|) * E₀ * Cac * Y := by positivity
  have s₃ : 0 ≤ 2 * |K₉| * E₀ * X := by positivity
  linear_combination s₁ + s₂ + s₃

/-- **The second moments of the polarisation of a family less its counterterm vanish** (Core
`lem:cell-energy`, the proof, "The moments"): for a simple group there are numbers `C_m` and
`δ_m > 0`, which depend on `L`, the numbers `P₀`, the block size `M`, `α₀`, `α₁` and `K₉` only, such
that for every covariant family `𝐄` of regular terms with the bound `E₀` and every coefficient `β`
of it with the reference length `ℓ_r`, the second moments of the polarisation of the total of
`𝐄 − β 𝒜` at the minimal configurations are at most
`C_m E₀ (e^{−δ_m ℓ_𝕋/a_{j+1}} + e^{−δ_m ℓ_r/a_{j+1}})`. -/
theorem exists_norm_polarisationMoment_subAction_le (hsimple : G.IsSimple) {L : ℕ} (hL : 28 ≤ L)
    {P₀ : DerivedConstants G.lieInput_of_compactSpace L} (hP₀ : P₀.Good) (eM : ℕ) {α₀ α₁ : ℝ}
    (hα₀ : 0 < α₀) (hα₁ : 0 < α₁) (K₉ : ℝ) :
    ∃ Cm ≥ (0 : ℝ), ∃ δm > (0 : ℝ), ∀ C : CubeSystem, C.L = L → C.eM = eM →
      ∀ (c : DensityConstants C G), c.minimiser.IsMinimalOrbit c.hr c.hG →
      ∀ Pp : PairSpaceParams N C G, Pp.setting.consts.SameNumbers P₀ → Pp.βd ≤ P₀.βb →
      ∀ {j : ℕ} (hj : j + 1 ≤ C.k) (E : RegularFamily N (C.pi (j + 1) hj) (C.cells (j + 1) hj))
        {E₀ κ : ℝ}, 2 ^ 9 * (6 * Real.log 2 + 1) + 2 ≤ κ →
        E.IsRegular G (fun X ↦ pairSpace Pp (j + 1) ((C.pi (j + 1) hj).unionSites X) α₀ α₁ α₀)
          E₀ κ → c.IsCovariantFamily hj E →
      ∀ {ℓr β : ℝ}, 0 ≤ ℓr → c.IsRefCoeff K₉ ℓr hj E E₀ β → ∀ μ ν κ' l,
        ‖polarisationMoment (c.familyTotal hj (E.subAction β)) μ ν κ' l‖ ≤
          Cm * E₀ * (Real.exp (-δm * C.cellNum (j + 1)) +
            Real.exp (-δm * (ℓr / C.L ^ (j + 1)))) := by
  by_cases hodd : Odd L
  swap
  · exact ⟨0, le_rfl, 1, one_pos, fun C hC ↦ absurd (hC ▸ C.odd_L) hodd⟩
  have hM : (0 : ℝ) < (L : ℝ) ^ eM := pow_pos (by exact_mod_cast (by omega : 0 < L)) _
  obtain ⟨Cβ, hCβ, Hβ⟩ := exists_norm_familyCoeff_le hL hP₀ eM hα₀ hα₁
  obtain ⟨δ, hδ, Hdec⟩ := exists_isPolarisationConstants (N := N) (G := G) _
    (SeqDom.torus L hodd (by omega)) P₀ hP₀
  obtain ⟨C₉, hC₉, Hdec⟩ := Hdec eM hα₀ hα₁
  obtain ⟨a, c₀, C₀, ha, hc₀, hC₀, Hnear⟩ := exists_hasNearBounds_toTermFamily (G := G) _
    (SeqDom.torus L hodd (by omega)) P₀ hP₀
  obtain ⟨Cac, δac, hCac, hδac, Hact⟩ := exists_norm_polarisationMoment_action_sub_le hsimple _
    (SeqDom.torus L hodd (by omega)) P₀ hP₀
  set δ₄ := min δ ((L : ℝ) ^ eM)⁻¹ / 4
  have hδ₄ : 0 < δ₄ := div_pos (lt_min hδ (inv_pos.2 hM)) four_pos
  set A := 18 * (51 * 5040 * (4 / δ₄) ^ 7 * Real.exp (5 * δ₄ / 2) * C₉)
  have hA : 0 ≤ A := by positivity
  set δm := min (min (δ₄ / 4) (δac / 4)) (16 * (L : ℝ) ^ eM)⁻¹
  have hδm : 0 < δm := lt_min (lt_min (by positivity) (by positivity)) (by positivity)
  refine ⟨A + (Cβ + |K₉|) * Cac + 2 * |K₉|, by positivity, δm, hδm, ?_⟩
  intro C hCL hCM c hc Pp hPp hβd j hj E E₀ κ hκ hE hcov ℓr β hℓ hβ μ ν κ' l
  subst hCL
  have : NeZero c.minimiser.R₂ := ⟨c.minimiser.R₂_pos.ne'⟩
  have h21 := c.minimiser.twentyOne_mul_le_R₂
  have hLe : C.L ≤ C.L ^ c.eMc :=
    ((by omega : C.L ≤ c.minimiser.R₂).trans (Nat.le_mul_of_pos_right _ c.minimiser.M₁_pos)).trans
      c.R₂_mul_M₁_le
  have hR : 27 ≤ c.minimiser.R₂ := by omega
  have hK := c.fits_torus hj
  have hE₀ := hE.nonneg fun _ ↦ ⟨_, PairOn.trivial_mem_pairSpace hα₀.le hα₁.le hα₀.le⟩
  have hβ' := hβ.abs_le hℓ hE₀ (Hβ C rfl hCM c hc Pp hPp hβd hj E hκ hE)
  -- the family
  obtain ⟨z⟩ := zone_chart_univ Pp.setting.hG G.isClosed_mats C.seqDom P₀ hP₀ C.seqDom
    Pp.setting.pair rfl hPp Pp.setting.layer_ϱb.ge
    (Pp.setting.pair.two_mul_mul_pow_mc_le (by rw [C.seqDom_L]; omega)) (Nat.succ_pos j) hj
  have hNB := Hnear Pp rfl hPp hL hβd hj z E hα₀ hα₁ hE
  have hF : ∀ᶠ B in 𝓝 0, c.familyTotal hj E B = partialPhi C.seqDom z E.toTermFamily
      (C.cellDomains hj Finset.univ Finset.univ)
        (zoneField C.seqDom Pp.setting.pair hj (C.toScales.cellNum_eq_nn hj).symm B) :=
    hE.eventually_torusTotal_torusMovedMinimiser_eq_partialPhi hP₀ hPp hL hc hK hR hLe z hα₀ hα₁
  have hD := CubeSystem.cellDomains_subset (hj := hj) Finset.univ Finset.univ
  have hC2 := hNB.contDiffAt_of_eventually_eq hD (C.toScales.cellNum_eq_nn hj).symm hF
  have h₁ := norm_polarisationMoment_sub_beta_le (n := C.cellNum (j + 1)) (even_two_mul _) hC2 hcov
    (hNB.vanishesOnGradients G.isClosed_mats hsimple hD (C.toScales.cellNum_eq_nn hj).symm hF) hδ₄
    (Hdec Pp rfl hCM hPp hL hβd hc hK hR hLe hκ E E₀ hE) μ ν κ' l
  -- the action
  obtain ⟨hA2, h₂⟩ := Hact Pp rfl hPp hL hβd hc hK hR hLe
  replace h₂ := h₂ μ ν κ' l
  rw [familyTotal_subAction, polarisationMoment_add_smul hC2 hA2]
  replace h₁ : ‖polarisationMoment (c.familyTotal hj E) μ ν κ' l -
      c.familyCoeff hj E * ((polarisationTensor μ ν κ' l : ℝ) : ℂ)‖ ≤ _ := h₁
  replace hβ : ‖(β : ℂ) - c.familyCoeff hj E‖ ≤
    K₉ * E₀ * Real.exp (-(ℓr / (16 * C.M * C.L ^ (j + 1)))) := hβ
  have hT : ‖((polarisationTensor μ ν κ' l : ℝ) : ℂ)‖ ≤ 2 := by
    rw [Complex.norm_real]
    exact Polarisation.abs_invTensor_le μ ν κ' l
  have hCM' : (C.M : ℝ) = (C.L : ℝ) ^ eM := by simp [CubeSystem.M, hCM]
  have hLj : (0 : ℝ) < (C.L : ℝ) ^ (j + 1) := pow_pos (by exact_mod_cast C.L_pos) _
  rw [hCM', div_mul_eq_div_div, div_eq_inv_mul ℓr (16 * _), mul_div_assoc] at hβ
  refine norm_sub_counterterm_le hA hE₀ hCβ hCac (Nat.cast_nonneg _)
    (div_nonneg hℓ hLj.le) ((min_le_left _ _).trans (min_le_left _ _))
    ((min_le_left _ _).trans (min_le_right _ _)) (min_le_right _ _) ?_ h₂ hT hβ hβ'
  exact h₁.trans_eq (by unfold A; ring)

end DensityConstants

end WilsonLoop

end CoreLean
