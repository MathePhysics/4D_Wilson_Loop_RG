module

public import CoreLean.WilsonLoop.Core.CentredMinimiserComparison
public import CoreLean.WilsonLoop.Core.CentredMinimiserFamily
public import CoreLean.WilsonLoop.Core.CollarFlow
public import CoreLean.WilsonLoop.Core.ExcessAtSite
public import CoreLean.WilsonLoop.Core.PlainChainRecursion
public import CoreLean.WilsonLoop.Core.ReferenceCentreRegular
public import CoreLean.WilsonLoop.Core.WilsonTailAtRealPair

/-!
# The current of a minimiser at complex data

Core, `lem:collar-flow`, "The continuity argument": the current of the minimiser at data near the
averages of a reference field is small in the unit of the spacing.  The minimiser at the averages is
a regular gauge field, and the minimiser at the given data is a move of it whose currents differ by
the size of the move of the data (`lem:two-moves-comparison`).

## Main statements

* `CoreLean.WilsonLoop.DomainSeq.pow_three_mul_norm_current_le_of_mem_regularFields`: the current
  of a regular gauge field in the unit of the layer of a site.
* `CoreLean.WilsonLoop.HasSupportMovedMinimiser.exists_current_minimiserAt_le`.

## References

* Core `lem:collar-flow`, `eq:background-bounds`, `eq:current-remainder`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Finset Blocks AverageHolo RetainedVariational SmallFieldBlocks SequenceIndex

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **The current of a regular gauge field in the unit of the layer** (Core,
`eq:plaquette-regular`): `b(x)³‖J(U)(μ, x)‖ ≤ L³α` at a bond all of whose plaquettes lie in `W`. -/
theorem DomainSeq.pow_three_mul_norm_current_le_of_mem_regularFields {S : Scales} {e R : ℕ}
    {he : e ≤ S.mT} {D : DomainSeq S e he R} {hG : G.LieInput} {W : Finset (Site S.size)} {α : ℝ}
    (hRM : S.L ≤ R * S.L ^ e) {F : SupportField G W} (hF : F ∈ regularFields D W hG α)
    {μ : Fin 4} {x : Site S.size} (hb : (μ, x) ∈ innerBondsIn W) :
    D.spacingAt x ^ 3 * ‖current (S.spacing 0 : ℂ) hG (F.extend 1).toConfig μ x‖ ≤
      (S.L : ℝ) ^ 3 * α := by
  have ha : 0 < D.spacingAt x := D.spacingAt_pos x
  have hk : 1 ≤ S.L ^ D.toDomSeq.sc x := Nat.one_le_pow (D.toDomSeq.sc x) S.L S.L_pos
  have hsc : D.toDomSeq.sc (x + unit S.size μ) ≤ D.toDomSeq.sc x + 1 ∧
      D.toDomSeq.sc x ≤ D.toDomSeq.sc (x + unit S.size μ) + 1 := by
    have h := (dinf_add_unit x μ).trans hk
    have hRM' : S.L ≤ D.toDomSeq.RM := by rw [D.toDomSeq_RM]; exact_mod_cast hRM
    refine ⟨?_, D.toDomSeq.sc_le_succ_of_dinf_le_pow hRM' h⟩
    refine D.toDomSeq.sc_le_succ_of_dinf_le_pow hRM' ?_
    exact ((Blocks.dinf_comm _ _).trans_le (dinf_add_unit x μ)).trans
      (Nat.one_le_pow (D.toDomSeq.sc (x + unit S.size μ)) S.L S.L_pos)
  obtain ⟨j, hj⟩ : ∃ j : ℕ, j = D.toDomSeq.sc x - 1 := ⟨_, rfl⟩
  have hjx : j ≤ D.toDomSeq.sc x := by omega
  have hJ : ‖current (S.spacing 0 : ℂ) hG (F.extend 1).toConfig μ x‖ ≤ α / S.spacing j ^ 3 :=
    hF.2 j (hjx.trans (D.toDomSeq.sc_le x)) (μ, x) hb
      (mem_bondsIn.2 ⟨(D.toDomSeq.mem_iff x j).2 hjx,
        (D.toDomSeq.mem_iff (x + unit S.size μ) j).2 (by omega)⟩)
  have hsp : D.spacingAt x ≤ S.L * S.spacing j := by
    rw [← S.spacing_succ]; exact S.spacing_monotone (by omega)
  have hs : 0 < S.spacing j := S.spacing_pos j
  refine (mul_le_mul (pow_le_pow_left₀ ha.le hsp 3) hJ (norm_nonneg _)
    (by positivity)).trans_eq ?_
  rw [mul_pow]
  field_simp

/-- **The current of the minimiser at complex data** (Core, `lem:collar-flow`, "The continuity
argument", with `eq:background-bounds` and `eq:current-remainder`): there are `ϑ > 0`, `C` and `ϱ`,
depending on `G`, on the numbers of `thm:minimiser` and `thm:background-field` and on the numbers
`ν`, with the following property.  Let `U` be a regular field with the constant `t ≤ ϑ` in a
localised setting, `Z` its centre, and `𝖣` data which are a move of the averages of `U` by at most
`η ≤ ϑ`.  Then `b(x)³‖J(U_{Y'}(𝖣))(μ, x)‖ ≤ C(t + η)` at every bond all of whose plaquettes lie in
`Y'`. -/
theorem HasSupportMovedMinimiser.exists_current_minimiserAt_le [CompactSpace G.carrier]
    [ConnectedSpace G.carrier] {r : ℝ} {hr : G.IsLogRadius r} {hG : G.LieInput} {L : ℕ}
    (hL : 3 ≤ L) {K : MinimiserConstants G r L} {Kd : BackgroundFieldNumbers}
    (hS : HasSupportMovedMinimiser K hr hG Kd) (hK : K.IsMinimalOrbit hr hG) {ν : FlowNumbers}
    (hν₀ : ν.a₀v = K.a₀v) (hν₁ : ν.a₁v = K.a₁v) (hνr : 0 < ν.radius) (hνb : 0 ≤ ν.bound) :
    ∃ ϑ C ϱ : ℝ, 0 < ϑ ∧ 0 ≤ C ∧
      ∀ {S : Scales} {e e' : ℕ} {he : e ≤ S.mT} {he' : e' ≤ S.mT} {R R' : ℕ} [NeZero R']
        (𝔖 : LocalisedSetting he R he' R'), 2 ≤ S.mT → K.Fits 𝔖.D' →
      ϱ ≤ ((R' * S.L ^ e' : ℕ) : ℝ) → L * K.R₂ * K.M₁ ≤ S.L ^ e' → 27 ≤ R' →
      ∀ {heM₁ : K.eM₁ ≤ S.mT + S.k}, 𝔖.IsSupport K.eM₁ heM₁ K.R₂ →
      ∀ {t : ℝ}, 0 ≤ t → t ≤ ϑ → ∀ {U : SupportField G 𝔖.X}, U ∈ regularFields 𝔖.D 𝔖.X hG t →
      ∀ {Z : MinimiserCentre G S}, 𝔖.IsReferenceCentre hr hG ν U Z →
      ∀ {η : ℝ}, 0 ≤ η → η ≤ ϑ → ∀ {V : ComplexData N S},
      (∀ i (hi : i ≤ S.k), G.IsMoveOn (𝔖.D'.layerBonds i hi ∩ S.bondsWithin i hi 𝔖.Y)
        (Z.data.toComplex i) η (V i)) →
      ∀ {μ : Fin 4} {x : Site S.size}, (μ, x) ∈ innerBondsIn 𝔖.Y →
        𝔖.D'.spacingAt x ^ 3 *
          ‖current (S.spacing 0 : ℂ) hG (𝔖.D'.minimiserAt hG 𝔖.Y Z V) μ x‖ ≤ C * (t + η) := by
  obtain ⟨δ, Cr, C₁, C₂, c, ϱ, hδ, hCr, hC₁, hC₂, hc, hrel⟩ := hK.exists_relative_centredMinimiser hS
  have hCd : 0 < Kd.Cd := one_pos.trans_le Kd.one_le_Cd
  have hCd' : 0 < Kd.Cd' := by linarith only [Kd.one_add_four_mul_Cd_le, hCd]
  have hB₆ : 0 ≤ Kd.B₆ := Kd.B₆_nonneg
  have hB₃ : 0 < K.B₃ := one_pos.trans_le K.one_le_B₃
  have hL₀ : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  have ha₁ : 0 < K.a₁v := K.a₁v_pos
  have hreg₀ : 0 < regAvgSmallConst G r L :=
    regAvgSmallConst_pos (G := G) hr.pos (by omega : 0 < L)
  -- the constant of the second centre, a fixed number
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = min c (K.a₁v / Kd.Cd') := ⟨_, rfl⟩
  have hεp : 0 < ε := by rw [hε]; positivity
  have hεc : ε ≤ c := hε ▸ min_le_left _ _
  have hεa : Kd.Cd' * ε ≤ K.a₁v := (le_div_iff₀' hCd').1 (hε ▸ min_le_right _ _)
  obtain ⟨ϑ₁, s, hϑ₁, hs, hs₄, hsρ, hreg⟩ :=
    LocalisedSetting.exists_regular_and_minimiser_eq (G := G) hr hG hL hK
    (ε₀ := ε) (M := max ν.bound Kd.B₆) (ρm := min ν.radius (Kd.Cd * ε)) hεp
    (hνb.trans (le_max_left _ _)) (lt_min hνr (by positivity))
  obtain ⟨ϑ, hϑ⟩ : ∃ ϑ : ℝ, ϑ = min (min ϑ₁ (min s (ε / 9)))
    (min (min (1 / 16) (1 / (4 * (Cr + 1))))
      (min (K.a₁v / (2 * (L : ℝ) ^ 2)) (regAvgSmallConst G r L / (L : ℝ) ^ 2))) := ⟨_, rfl⟩
  have hϑp : 0 < ϑ := by rw [hϑ]; positivity
  have hϑ' := hϑ.le
  simp only [le_min_iff] at hϑ'
  obtain ⟨⟨h₁, h₂, h₃⟩, ⟨h₄, h₅⟩, h₆, h₇⟩ := hϑ'
  have h₅' : 4 * (Cr + 1) * ϑ ≤ 1 := (le_div_iff₀' (by positivity)).1 h₅
  have h₆' : 2 * (L : ℝ) ^ 2 * ϑ ≤ K.a₁v := (le_div_iff₀' (by positivity)).1 h₆
  have h₇' : (L : ℝ) ^ 2 * ϑ ≤ regAvgSmallConst G r L := (le_div_iff₀' (by positivity)).1 h₇
  refine ⟨ϑ, Cr + 2 * ((L : ℝ) ^ 3 * (K.B₃ * (2 * (L : ℝ) ^ 2))), ϱ, hϑp, by positivity, ?_⟩
  intro S e e' he he' R R' _ 𝔖 hmT hfit hϱ hM hR' heM₁ hsupp t ht htϑ U hU Z hZ η hη hηϑ V hV μ x hb
  obtain rfl : S.L = L := hfit.L_eq
  have H := hK.minimiserHyp hfit hsupp.toSupport
  have hRM : 2 * S.L ≤ R' * S.L ^ e' := H.two_mul_L_le
  -- the data of the reference field
  obtain ⟨hdatareg, -, -, hmineq⟩ := hreg 𝔖 hfit hsupp (regularFields_mono (htϑ.trans h₁) hU)
    hZ.data_eq
  have hZY : SupportField.restrict 𝔖.Y Z.field =
      axialMinimiser hr 𝔖.D' 𝔖.Y hG (TransportRule.mean S hr hG) K.a₀v K.a₁v Z.data := by
    rw [← hν₀, ← hν₁]; exact hZ.restrict_field
  have hZbase : 𝔖.D'.IsSupportBackgroundBase hG 𝔖.Y K.a₀v Z.data Z.field Z.radius Z.bound := by
    rw [← hν₀]; exact hZ.isBase
  -- the minimal configuration is regular with a multiple of `t`
  have hdatat : IsRegularData hr 𝔖.D' 𝔖.Y Z.data (2 * ((S.L : ℝ) ^ 2 * t)) := by
    have havg : IsRegularData hr 𝔖.D' 𝔖.Y (Data.averages hr (U.extend 1))
        (2 * ((S.L : ℝ) ^ 2 * t)) :=
      isRegularData_averages_extend_of_mem_regularFields hr 𝔖.D' hRM H.hasCollar 𝔖.D 𝔖.Ω_subset
        𝔖.Y_subset_X hG ht ((mul_le_mul_of_nonneg_left htϑ (by positivity)).trans h₇') hU 1
    have heq : Z.data.EqOnLayers 𝔖.D' 𝔖.Y (Data.averages hr (U.extend 1)) :=
      ⟨fun j hj b hb h h' ↦ hZ.data_eq j hj b hb (Scales.mem_bondsWithin.2 ⟨h, h'⟩)⟩
    exact (heq.isRegularData_iff hRM H.hasCollar).2 havg
  have hminreg : axialMinimiser hr 𝔖.D' 𝔖.Y hG (TransportRule.mean S hr hG) K.a₀v K.a₁v Z.data ∈
      regularFields 𝔖.D' 𝔖.Y hG (K.B₃ * (2 * ((S.L : ℝ) ^ 2 * t))) := by
    refine H.axialMinimiser_mem_regularFields _ (by positivity) ?_ hdatat
    rw [← mul_assoc]
    exact (mul_le_mul_of_nonneg_left htϑ (by positivity)).trans h₆'
  -- the second centre, with the constant `ε`
  obtain ⟨F, hF⟩ : ∃ F : GField G S.size, F = (axialMinimiser hr 𝔖.D' 𝔖.Y hG
    (TransportRule.mean S hr hG) K.a₀v K.a₁v Z.data).extend 1 := ⟨_, rfl⟩
  have hFY : SupportField.restrict 𝔖.Y F =
      axialMinimiser hr 𝔖.D' 𝔖.Y hG (TransportRule.mean S hr hG) K.a₀v K.a₁v Z.data := by
    rw [hF]; exact SupportField.restrict_extend _ _
  obtain ⟨Z', hZ'd⟩ : ∃ Z' : MinimiserCentre G S, Z' = ⟨Z.data, F, Kd.Cd * ε, Kd.B₆⟩ := ⟨_, rfl⟩
  have hcen : 𝔖.D'.IsCentreAt hr hG hsupp.toSupport.sites K.a₀v K.a₁v Kd ε Z.data Z' := by
    rw [hZ'd]; exact ⟨rfl, hFY, rfl, rfl⟩
  have hcenreg : 𝔖.D'.IsRegularCentre hr hG 𝔖.Y K.a₀v K.a₁v Z' :=
    hcen.isRegularCentre hS hK hfit hM hR' hεp.le hεa hdatareg
  have hlog : (1 / 4 : ℝ) < Real.log 2 := by linarith only [Real.log_two_gt_d9]
  have hη₁₆ : η ≤ 1 / 16 := hηϑ.trans h₄
  -- the two minimisers agree
  have hrows : 𝔖.D'.centredRows 𝔖.Y Z V ∈ rowPolydiscC G (LBond 𝔖.D'.toSeqDom) s := by
    have h := DomainSeq.centredRows_mem_rowPolydiscC (D := 𝔖.D') (W := 𝔖.Y) (Z := Z) (V := V) hG hη
      (by linarith only [hη₁₆, hlog]) hV
    exact ⟨h.1, h.2.trans (hηϑ.trans h₂)⟩
  have heqY : EqOnBondsIn 𝔖.Y (𝔖.D'.minimiserAt hG 𝔖.Y Z V) (𝔖.D'.centredMinimiser hG 𝔖.Y Z' V) := by
    intro b hbY
    have e₁ : 𝔖.D'.minimiserAt hG 𝔖.Y Z V =
        𝔖.D'.complexAxialMinimiser hG 𝔖.Y Z.data Z.field Z.radius Z.bound
          (retainedBackgroundMovedData (Z.data.toLayer 𝔖.D') (𝔖.D'.centredRows 𝔖.Y Z V)) :=
      DomainSeq.centredMinimiser_eq_rows_of_move (D := 𝔖.D') (W := 𝔖.Y) (Z := Z) (V := V) hG hη
        (by linarith only [hη₁₆]) hV
    have e₂ : 𝔖.D'.centredMinimiser hG 𝔖.Y Z' V =
        𝔖.D'.complexAxialMinimiser hG 𝔖.Y Z.data F (Kd.Cd * ε) Kd.B₆
          (retainedBackgroundMovedData (Z.data.toLayer 𝔖.D') (𝔖.D'.centredRows 𝔖.Y Z V)) := by
      rw [hZ'd]
      exact DomainSeq.centredMinimiser_eq_rows_of_move (D := 𝔖.D') (W := 𝔖.Y)
        (Z := ⟨Z.data, F, Kd.Cd * ε, Kd.B₆⟩) (V := V) hG hη (by linarith only [hη₁₆]) hV
    have hb₁ : 𝔖.D'.IsSupportBackgroundBase hG 𝔖.Y K.a₀v Z.data F (Kd.Cd * ε) Kd.B₆ := by
      have h := hcenreg.isBase
      rw [hZ'd] at h
      exact h
    rw [e₁, e₂]
    exact hmineq hZY hFY (hsρ.trans ((min_le_left _ _).trans hZ.radius_le))
      (hsρ.trans (min_le_right _ _)) (hZ.bound_eq ▸ hνb) (hZ.bound_eq ▸ le_max_left _ _) hB₆
      (le_max_right _ _) hZbase hb₁ (𝔖.D'.centredRows 𝔖.Y Z V) hrows b hbY
  have hcur : current (S.spacing 0 : ℂ) hG (𝔖.D'.minimiserAt hG 𝔖.Y Z V) μ x =
      current (S.spacing 0 : ℂ) hG (𝔖.D'.centredMinimiser hG 𝔖.Y Z' V) μ x :=
    current_congr_of_eqOnBondsIn (S.spacing 0 : ℂ) hG heqY hb
  -- the minimiser at the data of the centre
  have hcen₀ : 𝔖.D'.centredMinimiser hG 𝔖.Y Z' Z.data.toComplex = F.toConfig := by
    have h := hcenreg.centredMinimiser_eq (V := Z.data.toComplex) (fun i hi b _ _ ↦ by rw [hZ'd]; rfl)
    rw [h, hZ'd]
  have hJ₀ : 𝔖.D'.spacingAt x ^ 3 * ‖current (S.spacing 0 : ℂ) hG F.toConfig μ x‖ ≤
      (S.L : ℝ) ^ 3 * (K.B₃ * (2 * ((S.L : ℝ) ^ 2 * t))) := by
    rw [hF]
    exact DomainSeq.pow_three_mul_norm_current_le_of_mem_regularFields (D := 𝔖.D')
      (by omega) hminreg hb
  -- the logarithms of the quotients of the data
  choose! Y hYc hYη hYV using hV
  obtain ⟨H', w, -, hmove⟩ := hrel (D := 𝔖.D') hmT hfit hϱ hM hR' hsupp.toSupport hεp.le hεc hdatareg hcen
  have hηε : η ≤ ε / 9 := hηϑ.trans h₃
  have hmv := hmove (V₁ := Z.data.toComplex) (V₂ := V)
    (fun i hi ↦ GaugeGroup.IsMoveOn.self hG (by positivity))
    (fun i hi b hb ↦ ⟨Y i b, hYc i hi b hb, (hYη i hi b hb).trans hηε, hYV i hi b hb⟩)
    (Y := Y) (fun i hi b hb ↦ ⟨(hYη i hi b hb).trans hη₁₆, hYV i hi b hb⟩)
    (κ := fun _ ↦ η) (fun _ _ ↦ hη)
    (fun y hy i hi b hb ↦ by
      refine (hYη i hi b hb).trans (le_mul_of_one_le_right hη (Real.one_le_exp ?_))
      exact mul_nonneg (by positivity) (DomainSeq.siteDist_nonneg _ _ _))
  have hxY : x ∈ 𝔖.Y := (mem_bondsIn.1 (innerBondsIn_subset_bondsIn 𝔖.Y hb)).1
  have hcle : 𝔖.D'.spacingAt x ^ 3 *
      ‖current (S.spacing 0 : ℂ) hG (𝔖.D'.centredMinimiser hG 𝔖.Y Z' V) μ x -
        Ad (w (𝔖.D'.centredRows 𝔖.Y Z' V) x *
          (w (𝔖.D'.centredRows 𝔖.Y Z' Z.data.toComplex) x)⁻¹)
          (current (S.spacing 0 : ℂ) hG (𝔖.D'.centredMinimiser hG 𝔖.Y Z' Z.data.toComplex) μ x)‖ ≤
        Cr * η :=
    hmv.current_le μ x hb (Cr * η) le_rfl fun _ _ ↦ le_rfl
  have hw : S.spacing (𝔖.D'.toDomSeq.sc x) * ‖fun μ ↦ DomainSeq.relativeForm S 𝔖.Y
        (H' (𝔖.D'.centredRows 𝔖.Y Z' Z.data.toComplex)) (H' (𝔖.D'.centredRows 𝔖.Y Z' V))
        (w (𝔖.D'.centredRows 𝔖.Y Z' Z.data.toComplex)) μ x‖ +
      ‖((w (𝔖.D'.centredRows 𝔖.Y Z' V) x *
        (w (𝔖.D'.centredRows 𝔖.Y Z' Z.data.toComplex) x)⁻¹ : (Mat)ˣ) : Mat) - 1‖ ≤ Cr * η :=
    hmv.size_le x hxY
  rw [hcen₀] at hcle
  rw [hcur]
  obtain ⟨g, hg⟩ : ∃ g : (Matrix (Fin N) (Fin N) ℂ)ˣ, g = w (𝔖.D'.centredRows 𝔖.Y Z' V) x *
    (w (𝔖.D'.centredRows 𝔖.Y Z' Z.data.toComplex) x)⁻¹ := ⟨_, rfl⟩
  have hgn : ‖(g : Mat) - 1‖ ≤ 1 / 4 := by
    have h₈ : Cr * η ≤ Cr * ϑ := mul_le_mul_of_nonneg_left hηϑ hCr
    have h₉ : 0 ≤ S.spacing (𝔖.D'.toDomSeq.sc x) * ‖fun μ ↦ DomainSeq.relativeForm S 𝔖.Y
        (H' (𝔖.D'.centredRows 𝔖.Y Z' Z.data.toComplex)) (H' (𝔖.D'.centredRows 𝔖.Y Z' V))
        (w (𝔖.D'.centredRows 𝔖.Y Z' Z.data.toComplex)) μ x‖ :=
      mul_nonneg (S.spacing_pos _).le (norm_nonneg _)
    rw [hg]
    have h₁₀ := (le_add_of_nonneg_left h₉).trans hw
    refine h₁₀.trans ?_
    linarith only [h₈, h₅', hϑp]
  have hAd := (norm_Ad_le_two_of_near hgn (current (S.spacing 0 : ℂ) hG F.toConfig μ x)).1
  have hcle' : 𝔖.D'.spacingAt x ^ 3 *
      ‖current (S.spacing 0 : ℂ) hG (𝔖.D'.centredMinimiser hG 𝔖.Y Z' V) μ x -
        Ad g (current (S.spacing 0 : ℂ) hG F.toConfig μ x)‖ ≤ Cr * η := by
    rw [hg]; exact hcle
  have hsp : 0 ≤ 𝔖.D'.spacingAt x ^ 3 := (pow_pos (𝔖.D'.spacingAt_pos x) 3).le
  have h₁₁ := mul_le_mul_of_nonneg_left hAd hsp
  have h₁₂ := mul_le_mul_of_nonneg_left (norm_le_norm_sub_add
    (current (S.spacing 0 : ℂ) hG (𝔖.D'.centredMinimiser hG 𝔖.Y Z' V) μ x)
    (Ad g (current (S.spacing 0 : ℂ) hG F.toConfig μ x))) hsp
  have h₁₃ : 0 ≤ Cr * t := mul_nonneg hCr ht
  have h₁₄ : 0 ≤ 2 * ((S.L : ℝ) ^ 3 * (K.B₃ * (2 * (S.L : ℝ) ^ 2))) * η := by positivity
  rw [mul_add] at h₁₂
  refine h₁₂.trans ?_
  have h₁₅ : (S.L : ℝ) ^ 3 * (K.B₃ * (2 * ((S.L : ℝ) ^ 2 * t))) =
      (S.L : ℝ) ^ 3 * (K.B₃ * (2 * (S.L : ℝ) ^ 2)) * t := by ring
  rw [h₁₅] at hJ₀
  have h₁₆ : 𝔖.D'.spacingAt x ^ 3 *
      (2 * ‖current (S.spacing 0 : ℂ) hG F.toConfig μ x‖) =
      2 * (𝔖.D'.spacingAt x ^ 3 * ‖current (S.spacing 0 : ℂ) hG F.toConfig μ x‖) := by ring
  rw [h₁₆] at h₁₁
  have h₁₇ : (Cr + 2 * ((S.L : ℝ) ^ 3 * (K.B₃ * (2 * (S.L : ℝ) ^ 2)))) * (t + η) =
      Cr * t + Cr * η + 2 * ((S.L : ℝ) ^ 3 * (K.B₃ * (2 * (S.L : ℝ) ^ 2)) * t) +
        2 * ((S.L : ℝ) ^ 3 * (K.B₃ * (2 * (S.L : ℝ) ^ 2))) * η := by ring
  rw [h₁₇]
  linarith only [hcle', h₁₁, hJ₀, h₁₃, h₁₄]

end CoreLean.WilsonLoop
