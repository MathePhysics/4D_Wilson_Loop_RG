module

public import CoreLean.WilsonLoop.Core.ExcessAtSite
public import CoreLean.WilsonLoop.Core.MinimiserBaseForm
public import CoreLean.WilsonLoop.Core.RootFlowBase

/-!
# The current of a base from the values of its form

Core, `def:chain-base`(iii), `eq:base`: the second condition on a base bounds the current of `W = e^{ia₀A}U` in the unit of the localised sequence.  The explicit conditions on a pair bound the values, the first differences, and the Hölder quotients of `A`, not the current.  At a site of the layer zero of the localised sequence the
current is bounded by the values of `A` and the plaquettes of `U`.  At the other sites it is that of a minimiser at data near those of `U`, up to a gauge transformation.

## Main statements

* `spacing_pow_mul_norm_current_le_of_expMul`: the current in the unit `a₀`.
* `DomainSeq.HasCollar.unitCube_subset`: the cube of a site outside of the layer zero lies in the support.
* `HasSupportMovedMinimiser.exists_current_le_of_isFlowBase`: **the current of a base of the flow at the sites outside of the layer zero**, from the values of the form.
* `HasSupportMovedMinimiser.exists_current_le_of_isMinimiserBase`: the current of a base of a pair, by the constants of the base.

## References

* Core `eq:base`, `lem:root-base`, `lem:reference-field`.
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open AverageHolo RetainedVariational SmallFieldBlocks Blocks LatticeKappa Transports

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

/-- **The current of a move in the unit `a₀`** (Core, `eq:current-expansion`, `eq:current-remainder`): at a bond all of whose plaquettes lie in `D`, for a gauge field with plaquettes of at most `t` there, and a form with values in `𝔤^c` and `a₀‖A‖ ≤ τ` on the bonds of `D`. -/
theorem spacing_pow_mul_norm_current_le_of_expMul {S : Scales} (hG : G.LieInput) (hGc : G.carrier ≤ G.complexified) {U W : Config N S.size} (hU : IsGField G U) {A : Form1 N S.size} {D : Finset (Site S.size)} {t τ : ℝ} (hτ₀ : 0 ≤ τ) (hW : EqOnBondsIn D W (expMul (S.spacing 0 : ℂ) A U))
    (hA : ∀ b ∈ bondsIn D, A b.1 b.2 ∈ G.lieC ∧ S.spacing 0 * ‖A b.1 b.2‖ ≤ τ) {μ : Fin 4} {x : Site S.size} (hb : (μ, x) ∈ innerBondsIn D)
    (hP : ∀ ν, ν ≠ μ → ∀ y ∈ ({x, x - unit _ ν} : Finset (Site S.size)), hs (((plaq U ν μ y : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) - 1) ≤ t)
    (htN : Real.sqrt N * t ≤ 1 / 512) (ht : t ≤ 1 / (48 * Real.sqrt N)) (hτ : 6 * τ ≤ 1 / (48 * Real.sqrt N)) : S.spacing 0 ^ 3 * ‖current (S.spacing 0 : ℂ) hG W μ x‖ ≤ 6200 * N * (t + τ) := by
  classical
  have h₀ := S.spacing_pos 0
  have hN : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne N)
  have hna : ‖(S.spacing 0 : ℂ)‖ = S.spacing 0 := by rw [Complex.norm_real, Real.norm_of_nonneg h₀.le]
  have hne : (S.spacing 0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 h₀.ne'
  obtain ⟨A₀, hA₀⟩ : ∃ A₀ : Form1 N S.size, ∀ ν y, A₀ ν y = if (ν, y) ∈ bondsIn D then A ν y else 0 := ⟨_, fun _ _ ↦ rfl⟩
  have hmem (ν : Fin 4) (y : Site S.size) : A₀ ν y ∈ G.lieC := by
    rw [hA₀]; split_ifs with h
    exacts [(hA _ h).1, (G.lieCSubmodule hG).zero_mem]
  have hval (ν : Fin 4) (y : Site S.size) : S.spacing 0 * ‖A₀ ν y‖ ≤ τ := by
    rw [hA₀]; split_ifs with h
    exacts [(hA _ h).2, by rw [norm_zero, mul_zero]; exact hτ₀]
  have hWA : current (S.spacing 0 : ℂ) hG W μ x = current (S.spacing 0 : ℂ) hG (expMul (S.spacing 0 : ℂ) A₀ U) μ x := by
    refine current_congr_of_eqOnBondsIn (b := (μ, x)) (S.spacing 0 : ℂ) hG (D := D) (fun b hbD ↦ ?_) hb
    rw [hW b hbD]
    simp only [expMul, hA₀, ite_eq_left hbD]
  have hgrad (i : Fin 4 × Fin 4) (y : Site S.size) : S.spacing 0 ^ 2 * ‖gradU (S.spacing 0 : ℂ) U A₀ i y‖ ≤ 2 * τ := by
    have h₁ := hU.norm_mul_norm_Dfw_le hne i.1 (A₀ i.2) y
    rw [hna] at h₁
    have h₂ := mul_le_mul_of_nonneg_left h₁ h₀.le
    have h₃ := hval i.2 (y + unit _ i.1)
    have h₄ := hval i.2 y
    rw [sq, mul_assoc]
    simp only [gradU]
    linarith only [h₂, h₃, h₄]
  have hunit (y : Site S.size) : unitNorm U A₀ (S.spacing 0) y ≤ 3 * τ := by
    have h₁ : S.spacing 0 * ‖fun ν ↦ A₀ ν y‖ ≤ τ := (le_div_iff₀' h₀).1 ((pi_norm_le_iff_of_nonneg (div_nonneg hτ₀ h₀.le)).2 fun ν ↦ (le_div_iff₀' h₀).2 (hval ν y))
    have h₂ : S.spacing 0 ^ 2 * ‖fun i ↦ gradU (S.spacing 0 : ℂ) U A₀ i y‖ ≤ 2 * τ :=
      (le_div_iff₀' (pow_pos h₀ 2)).1 ((pi_norm_le_iff_of_nonneg (div_nonneg (by linarith only [hτ₀]) (pow_pos h₀ 2).le)).2 fun i ↦ (le_div_iff₀' (pow_pos h₀ 2)).2 (hgrad i y))
    unfold unitNorm
    linarith only [h₁, h₂]
  have hzero (y : Site S.size) : unitNorm U (0 : Form1 N S.size) (S.spacing 0) y = 0 := unitNorm_zero
  -- the current of the move against that of the gauge field
  have hP' : ∀ ν, ν ≠ μ → ∀ y ∈ ({x, x - unit _ ν} : Finset (Site S.size)), hs (((plaq U ν μ y : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) - 1) ≤ t * (S.spacing 0 / S.spacing 0) ^ 2 := fun ν hν y hy ↦ by
    rw [div_self h₀.ne', one_pow, mul_one]; exact hP ν hν y hy
  have h₁ := pow_mul_norm_current_expMul_sub_le (U := U) (A := 0) (c := A₀) (c' := 0) (D := Finset.univ) (a := S.spacing 0) (τ := 0) (m := 3 * τ) (κ := 3 * τ) (t := t) (μ := μ) (x := x) hG hGc hU le_rfl (fun _ _ ↦ (G.lieCSubmodule hG).zero_mem) (fun b _ ↦ hmem b.1 b.2)
    (fun _ _ ↦ (G.lieCSubmodule hG).zero_mem) (mem_innerBondsIn_univ _) (fun _ _ y _ ↦ (hzero y).le) (fun _ _ y _ ↦ hunit y) (fun _ _ y _ ↦ (hzero y).trans_le (by linarith only [hτ₀])) (fun _ _ y _ ↦ by rw [sub_zero]; exact hunit y) hP' htN (by norm_num) (by linarith only [ht]) (by linarith only [hτ])
  rw [expMul_zero_left, expMul_zero_left, sub_zero] at h₁
  -- the linear part
  have hD1 (ν : Fin 4) (y : Site S.size) : ‖D1 (S.spacing 0 : ℂ) U A₀ ν μ y‖ ≤ 4 * τ / S.spacing 0 ^ 2 := by
    have h₂ := hU.norm_mul_norm_D1_le hne A₀ ν μ y
    rw [hna] at h₂
    rw [le_div_iff₀' (pow_pos h₀ 2), sq, mul_assoc]
    have h₃ := mul_le_mul_of_nonneg_left h₂ h₀.le
    linarith only [h₃, hval μ (y + unit _ ν), hval μ y, hval ν (y + unit _ μ), hval ν y]
  have h₂ : S.spacing 0 ^ 3 * ‖Ds2 (S.spacing 0 : ℂ) U (D1 (S.spacing 0 : ℂ) U A₀) μ x‖ ≤ 32 * τ := by
    have h₃ := hU.norm_mul_norm_Ds2_le hne (D1 (S.spacing 0 : ℂ) U A₀) μ x
    rw [hna] at h₃
    have h₄ : ∑ ν, (if ν ≠ μ then ‖D1 (S.spacing 0 : ℂ) U A₀ ν μ (x - unit _ ν)‖ + ‖D1 (S.spacing 0 : ℂ) U A₀ ν μ x‖ else 0) ≤ ∑ _ν : Fin 4, (8 * τ / S.spacing 0 ^ 2) := Finset.sum_le_sum fun ν _ ↦ by
      split_ifs
      · exact (add_le_add (hD1 ν _) (hD1 ν _)).trans_eq (by ring)
      · positivity
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h₄
    have h₅ := mul_le_mul_of_nonneg_left (h₃.trans h₄) (pow_pos h₀ 2).le
    have h₆ : S.spacing 0 ^ 2 * (((4 : ℕ) : ℝ) * (8 * τ / S.spacing 0 ^ 2)) = 32 * τ := by
      have := h₀.ne'
      push_cast
      field_simp
      ring
    rw [h₆, ← mul_assoc, ← pow_succ] at h₅
    exact h₅
  -- the current of the gauge field
  have hU' : U.IsGaugeField := fun i y ↦ G.unitary _ (hU i y)
  have h₃ : S.spacing 0 ^ 3 * ‖current (S.spacing 0 : ℂ) hG U μ x‖ ≤ 6 * N * t := by
    have h₄ := SupportCont.opNorm_current_le (S.spacing 0 : ℂ) hG U μ x (ε := t) (fun ν _ ↦ G.unitary _ (hU ν (x - unit _ ν)))
      (fun ν _ ↦ ⟨CoreLean.plaq_mem_unitary hU' ν μ x, CoreLean.plaq_mem_unitary hU' ν μ (x - unit _ ν)⟩) fun ν hν ↦ ⟨hP ν hν x (by simp), hP ν hν _ (by simp)⟩
    rw [hna, le_div_iff₀' (pow_pos h₀ 3)] at h₄
    exact h₄
  have ht₀ : 0 ≤ t := by
    obtain ⟨ν, hν⟩ := exists_ne μ
    exact (CoreLean.hs_nonneg _).trans (hP ν hν x (by simp))
  rw [hWA]
  have h₄ := mul_le_mul_of_nonneg_left (norm_le_norm_add_norm_sub' (current (S.spacing 0 : ℂ) hG (expMul (S.spacing 0 : ℂ) A₀ U) μ x) (current (S.spacing 0 : ℂ) hG U μ x)) (pow_pos h₀ 3).le
  rw [mul_add] at h₄
  have h₅ := mul_nonneg (sub_nonneg.2 hN) hτ₀
  have h₆ := mul_nonneg (zero_le_one.trans hN) ht₀
  linarith only [h₁, h₂, h₃, h₄, h₅, h₆, hτ₀]

/-- **The cube of a site outside of the layer zero lies in the support** (Core, `def:support`), for a sequence with `2L ≤ RM`. -/
theorem DomainSeq.HasCollar.unitCube_subset {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} {D : DomainSeq S e he R} {W : Finset (Site S.size)} (hW : D.HasCollar W) (hRM : 2 * S.L ≤ R * S.L ^ e) {x : Site S.size} (hx : 1 ≤ D.toDomSeq.sc x) : D.unitCube x ⊆ W := fun z hz ↦ by
  have hz' := (DomainSeq.mem_unitCube D).1 hz
  obtain ⟨j, hj⟩ : ∃ j, D.toDomSeq.sc x = j + 1 := ⟨_, (Nat.sub_add_cancel hx).symm⟩
  have hxΩ : x ∈ D.Ω (j + 1) := hj ▸ D.mem_toDomSeq_Ω.1 (D.toDomSeq.mem_sc x)
  rw [hj] at hz'
  rcases Nat.eq_zero_or_pos j with rfl | hj₀
  · exact hW z x hxΩ (by rwa [zero_add, pow_one] at hz')
  · have hjk : j < S.k := by have := D.toDomSeq.sc_le x; rw [hj] at this; exact this
    have hzΩ : z ∈ D.Ω j := by
      by_contra h
      have h₁ := D.sep j hj₀ hjk z (Finset.mem_compl.2 h) x hxΩ
      have h₂ : 2 * S.L ^ (j + 1) ≤ R * S.L ^ e * S.L ^ j := by
        calc 2 * S.L ^ (j + 1) = 2 * S.L * S.L ^ j := by ring
          _ ≤ _ := Nat.mul_le_mul_right _ hRM
      omega
    exact hW.Ω_one_subset (D.Ω_anti hj₀ hzΩ)

variable [CompactSpace G.carrier] {r : ℝ} {hr : G.IsLogRadius r} {hG : G.LieInput} {L : ℕ} {K : MinimiserConstants G r L} {Kd : BackgroundFieldNumbers}

/-- **The current of a base of the flow at the sites outside of the layer zero of the localised sequence** (Core, `eq:base`, `lem:reference-field`(ii)): there are `c > 0`, `C ≥ 1` and `ϱ`, depending on `G` and on the numbers of `thm:minimiser` and `thm:background-field` only, such that for a base `W = e^{ia₀A}U` of `lem:collar-flow` over a reference field whose centre has
data regular with the constant `ε`, and with `a(x)‖A(x)‖ ≤ τ` on the support, the current of `W` is at most `C(ε + τ)` in the unit `b(x)`.  The constant of the base does not enter. -/
theorem HasSupportMovedMinimiser.exists_current_le_of_isFlowBase [ConnectedSpace G.carrier] (hS : HasSupportMovedMinimiser K hr hG Kd) (hK : K.IsMinimalOrbit hr hG) (hL : 28 ≤ L) :
    ∃ c C ϱ : ℝ, 0 < c ∧ 1 ≤ C ∧ ∀ {S : Scales}, S.L = L → 2 ≤ S.mT → ∀ {e e' : ℕ} {he : e ≤ S.mT} {he' : e' ≤ S.mT} {R R' : ℕ} [NeZero R'] (𝔖 : LocalisedSetting he R he' R') {ν : FlowNumbers}, K.Fits 𝔖.D' → ϱ ≤ ((R' * S.L ^ e' : ℕ) : ℝ) → L * K.R₂ * K.M₁ ≤ S.L ^ e' → 27 ≤ R' →
      ν.a₀v = K.a₀v → ν.a₁v = K.a₁v → ∀ {heM₁ : K.eM₁ ≤ S.mT + S.k} (T : 𝔖.D'.Support K.eM₁ heM₁ K.R₂), T.sites = 𝔖.Y → ∀ {ε : ℝ}, 0 ≤ ε → ε ≤ c → ∀ {U : SupportField G 𝔖.X} {Z : MinimiserCentre G S} {t : ℝ}, IsReferenceField 𝔖 hG t U → 0 ≤ t → t ≤ c →
      𝔖.IsReferenceCentre hr hG ν U Z → IsRegularData hr 𝔖.D' 𝔖.Y Z.data ε → ∀ {τ₁ τ : ℝ} {B : FlowBase N S}, 𝔖.IsFlowBase hG ν U Z τ₁ B → 0 ≤ τ → τ ≤ c → (∀ x ∈ 𝔖.Y, ∀ μ, 𝔖.D.spacingAt x * ‖B.form μ x‖ ≤ τ) →
      ∀ x ∈ 𝔖.Y, 1 ≤ 𝔖.D'.toDomSeq.sc x → 𝔖.D'.spacingAt x ^ 3 * ‖fun μ ↦ current (S.spacing 0 : ℂ) hG B.config μ x‖ ≤ C * (ε + τ) := by
  obtain ⟨c₁, K₁, hc₁, hK₁, hav⟩ := LocalisedSetting.exists_isMoveOn_complexAverages_of_form (N := N) hr hG L
  obtain ⟨c₂, C₂, ϱ₂, hc₂, hC₂, hrep⟩ := hS.exists_isBaseRep_of_centred hK hL (βd := 1 / 2) (by norm_num) (by norm_num)
  obtain ⟨c₃, C₃, hc₃, -, hdef⟩ := hS.exists_isMovedConfig_centredMinimiser hK
  have hCd : 1 ≤ Kd.Cd := Kd.one_le_Cd
  have hCd' : 0 < Kd.Cd' := by linarith only [Kd.one_add_four_mul_Cd_le, hCd]
  have hB₆ : 0 ≤ Kd.B₆ := Kd.B₆_nonneg
  have hB₃ : 0 ≤ K.B₃ := K.B₃_nonneg
  have ha₁ : 0 < K.a₁v := K.a₁v_pos
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = 1 + K.B₃ + Kd.B₆ := ⟨_, rfl⟩
  have hq₁ : 1 ≤ q := by linarith only [hq, hB₆, hB₃]
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = min (min c₂ (c₃ / q)) (min (K.a₁v / Kd.Cd') (1 / (4 * C₂))) := ⟨_, rfl⟩
  have hm₀ : 0 < m := by rw [hm]; positivity
  refine ⟨min c₁ (m / (1 + K₁)), 8 * C₂ * K₁, ϱ₂, by positivity, by nlinarith only [hC₂, hK₁], ?_⟩
  intro S hSL hmT e e' he he' R R' _ 𝔖 ν hfit hϱ hM hR hν₀ hν₁ heM₁ T hTY ε hε hεc U Z t hU ht htc hZ hreg τ₁ τ B hB hτ hτc hform x hx hsc
  rw [le_min_iff] at hεc htc hτc
  have H := hK.minimiserHyp hfit T
  have hRM : 2 * S.L ≤ R' * S.L ^ e' := H.two_mul_L_le
  have hcol : 𝔖.D'.HasCollar 𝔖.Y := hTY ▸ H.hasCollar
  have hYX := 𝔖.Y_subset_X
  -- the data of the base are near those of the centre
  obtain ⟨-, hmove⟩ := hav hSL hmT 𝔖 ν hRM hcol hU ht htc.1 hZ hτ hτc.1 (A := B.form) (W := B.config) (hB.isBaseRep.eq.mono hYX) (fun b hb ↦ hB.isBaseRep.form_mem b (bondsIn_mono hYX hb)) hform
  obtain ⟨ε', hε'⟩ : ∃ ε' : ℝ, ε' = ε + K₁ * τ := ⟨_, rfl⟩
  have hη₀ : 0 ≤ K₁ * τ := mul_nonneg (zero_le_one.trans hK₁) hτ
  have hε'₀ : 0 ≤ ε' := by rw [hε']; exact add_nonneg hε hη₀
  have hηε : K₁ * τ ≤ ε' := by rw [hε']; exact le_add_of_nonneg_left hε
  have hε'm : ε' ≤ m := by
    have h₁ := (le_div_iff₀' (by positivity)).1 hεc.2
    have h₂ := (le_div_iff₀' (by positivity)).1 hτc.2
    have h₃ : (1 + K₁) * ε' = (1 + K₁) * ε + K₁ * ((1 + K₁) * τ) := by rw [hε']; ring
    have h₄ := mul_le_mul_of_nonneg_left h₂ (zero_le_one.trans hK₁)
    have h₅ : (1 + K₁) * ε' ≤ (1 + K₁) * m := by linarith only [h₁, h₃, h₄]
    exact le_of_mul_le_mul_left h₅ (by positivity)
  have hε'' := hε'm
  rw [hm, le_min_iff, le_min_iff, le_min_iff] at hε''
  have hη₃ : q * ε' ≤ c₃ := (le_div_iff₀' (by positivity)).1 hε''.1.2
  have hηq (a : ℝ) (ha₀ : 0 ≤ a) (ha : a ≤ q) {s : ℝ} (hs : s ≤ ε') : a * s ≤ c₃ := ((mul_le_mul_of_nonneg_left hs ha₀).trans (mul_le_mul_of_nonneg_right ha hε'₀)).trans hη₃
  have hηCd : K₁ * τ ≤ Kd.Cd * ε' := hηε.trans (le_mul_of_one_le_left hε'₀ hCd)
  have hfield := hZ.restrict_field
  rw [hν₀, hν₁] at hfield
  obtain ⟨Z', hZ'⟩ : ∃ Z' : MinimiserCentre G S, Z' = ⟨Z.data, Z.field, Kd.Cd * ε', Kd.B₆⟩ := ⟨_, rfl⟩
  have hdata : Z'.data = Z.data := by rw [hZ']
  have hcen : 𝔖.D'.IsCentreAt hr hG T.sites K.a₀v K.a₁v Kd ε' Z'.data Z' := by
    rw [hTY, hZ']; exact ⟨rfl, hfield, rfl, rfl⟩
  have hregT : IsRegularData hr 𝔖.D' T.sites Z'.data ε' := by
    rw [hTY, hdata]; exact hreg.mono (hε' ▸ le_add_of_nonneg_right hη₀)
  have hmoveT : ∀ i (hi : i ≤ S.k), G.IsMoveOn (𝔖.D'.layerBonds i hi ∩ S.bondsWithin i hi T.sites) (Z'.data.toComplex i) (K₁ * τ) (S.complexAverages B.config i) := by
    rw [hTY, hdata]; exact hmove
  have hdefT := (hdef hmT hfit hM hR T hε'₀ ((le_div_iff₀' hCd').1 hε''.2.1) (hηq K.B₃ hB₃ (by linarith only [hq, hB₆]) le_rfl) hregT hcen hη₀ hηCd ((one_mul _).symm.trans_le (hηq 1 zero_le_one hq₁ hηε)) (hηq Kd.B₆ hB₆ (by linarith only [hq, hB₃]) hηε) hmoveT).1
  obtain ⟨H₀, w, hw, hbase⟩ := hrep hmT hfit hϱ hM hR T hε'₀ hε''.1.1 hη₀ hηCd hregT hcen hmoveT
  rw [hTY] at hdefT
  have hC : 𝔖.D'.minimiserAt hG 𝔖.Y Z (S.complexAverages B.config) = 𝔖.D'.centredMinimiser hG 𝔖.Y Z' (S.complexAverages B.config) :=
    DomainSeq.centredMinimiser_eq_of_radius (Z := Z) (Z' := Z') hdata.symm (by rw [hZ']) (hν₀ ▸ hB.isDefined) hdefT
  -- the setting of the localised sequence over itself
  obtain ⟨𝔖₁, h₁D, h₁D', h₁Y, h₁X⟩ : ∃ 𝔖₁ : LocalisedSetting he' R' he' R', 𝔖₁.D = 𝔖.D' ∧ 𝔖₁.D' = 𝔖.D' ∧ 𝔖₁.Y = {y ∈ 𝔖.Y | 1 ≤ 𝔖.D'.toDomSeq.sc y} ∧ 𝔖₁.X = 𝔖.Y :=
    ⟨⟨𝔖.D', 𝔖.D', {y ∈ 𝔖.Y | 1 ≤ 𝔖.D'.toDomSeq.sc y}, 𝔖.Y, fun _ ↦ Subset.rfl, fun y hy ↦ hcol.unitCube_subset hRM (mem_filter.1 hy).2⟩, rfl, rfl, rfl, rfl⟩
  have hJ := (hbase 𝔖₁ (by rw [h₁X, hTY]) fun y _ ↦ by rw [h₁D]).current_le x (by rw [h₁Y]; exact mem_filter.2 ⟨hx, hsc⟩)
  rw [h₁D', hTY] at hJ
  -- the base is a transform of this minimiser
  obtain ⟨u, hu⟩ : ∃ u : Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ, ∀ y, u y = (if y ∈ 𝔖.Y then B.gauge y else 1) * w y := ⟨_, fun _ ↦ rfl⟩
  have huc (y : Site S.size) : u y ∈ G.complexified := by
    rw [hu]
    refine mul_mem ?_ (hw y).1
    split_ifs with h
    exacts [hB.gauge_mem y h, one_mem _]
  have hWu : EqOnBondsIn 𝔖.Y B.config (((𝔖.D'.centredMinimiser hG 𝔖.Y Z' (S.complexAverages B.config)).gauge fun y ↦ (w y)⁻¹).gauge u) := fun b hb ↦ by
    have h₁ := hB.eq_gauge b hb
    rw [hC] at h₁
    obtain ⟨hb₁, hb₂⟩ := mem_bondsIn.1 hb
    rw [h₁]
    simp only [Config.gauge, hu, ite_eq_left hb₁, ite_eq_left hb₂]
    group
  have hcur (μ : Fin 4) : current (S.spacing 0 : ℂ) hG B.config μ x = Ad (u x) (current (S.spacing 0 : ℂ) hG ((𝔖.D'.centredMinimiser hG 𝔖.Y Z' (S.complexAverages B.config)).gauge fun y ↦ (w y)⁻¹) μ x) := by
    rw [current_congr_of_eqOnBondsIn (b := (μ, x)) (S.spacing 0 : ℂ) hG hWu (innerBondsIn_mono (hcol.unitCube_subset hRM hsc) (DomainSeq.mem_innerBondsIn_unitCube μ)), current_gauge (S.spacing 0 : ℂ) hG _ huc]
    rfl
  have hw₁ : ‖(w x : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ 1 / 4 := by
    have h₁ := (le_div_iff₀' (by positivity)).1 hε''.2.2
    refine (hw x).2.trans ((mul_le_mul_of_nonneg_left hηε (zero_le_one.trans hC₂)).trans ?_)
    linarith only [h₁]
  have hAd (X : Matrix (Fin N) (Fin N) ℂ) : ‖Ad (u x) X‖ ≤ 4 * ‖X‖ := by
    rw [hu, ite_eq_left hx, Ad_mul]
    linarith only [(hB.norm_Ad_le x hx (Ad (w x) X)).1, (norm_Ad_le_two_of_near hw₁ X).1]
  have hb₀ : 0 < 𝔖.D'.spacingAt x ^ 3 := pow_pos (𝔖.D'.spacingAt_pos x) 3
  have h₂ : ‖fun μ ↦ current (S.spacing 0 : ℂ) hG B.config μ x‖ ≤ 4 * ‖fun μ ↦ current (S.spacing 0 : ℂ) hG ((𝔖.D'.centredMinimiser hG 𝔖.Y Z' (S.complexAverages B.config)).gauge fun y ↦ (w y)⁻¹) μ x‖ :=
    (pi_norm_le_iff_of_nonneg (by positivity)).2 fun μ ↦ by
      rw [hcur μ]
      exact (hAd _).trans (mul_le_mul_of_nonneg_left (norm_le_pi_norm (fun μ ↦ current (S.spacing 0 : ℂ) hG ((𝔖.D'.centredMinimiser hG 𝔖.Y Z' (S.complexAverages B.config)).gauge fun y ↦ (w y)⁻¹) μ x) μ) (by norm_num))
  have h₃ := mul_le_mul_of_nonneg_left h₂ hb₀.le
  have h₄ : C₂ * (ε' + K₁ * τ) ≤ 2 * (C₂ * K₁) * (ε + τ) := by
    have h₅ : ε ≤ K₁ * ε := le_mul_of_one_le_left hε hK₁
    have h₆ : ε' + K₁ * τ ≤ 2 * (K₁ * (ε + τ)) := by rw [hε']; linarith only [h₅, hη₀, hε]
    calc C₂ * (ε' + K₁ * τ) ≤ C₂ * (2 * (K₁ * (ε + τ))) := mul_le_mul_of_nonneg_left h₆ (zero_le_one.trans hC₂)
      _ = _ := by ring
  linarith only [h₃, h₄, hJ]

/-- **The current of a base of a pair** (Core, `lem:root-base`), at every site whose cube lies in the set of the base, by the constants `ε`, `η` of the base. -/
theorem HasSupportMovedMinimiser.exists_current_le_of_isMinimiserBase [ConnectedSpace G.carrier] (hS : HasSupportMovedMinimiser K hr hG Kd) (hK : K.IsMinimalOrbit hr hG) (hL : 28 ≤ L) :
    ∃ c C ϱ : ℝ, 0 < c ∧ 1 ≤ C ∧ ∀ {S : Scales}, 2 ≤ S.mT → ∀ {ε η : ℝ}, 0 ≤ ε → ε ≤ c → 0 ≤ η → η ≤ c → η ≤ Kd.Cd * ε → ∀ {j : ℕ} {Λ : ℕ → Finset (Site S.size)} {X : Finset (Site S.size)} {U W : Config N S.size}, K.IsMinimiserBase hr hG Kd S ϱ ε η j Λ X U W →
      ∀ {f f' R₀ R' : ℕ} {hf : f ≤ S.mT} {hf' : f' ≤ S.mT} (𝔖 : LocalisedSetting hf R₀ hf' R'), 𝔖.X ⊆ X → (∀ x ∈ 𝔖.Y, 𝔖.D.toDomSeq.sc x ≤ j ∧ x ∈ Λ (𝔖.D.toDomSeq.sc x)) →
      ∀ x ∈ 𝔖.Y, 𝔖.D'.spacingAt x ^ 3 * ‖fun μ ↦ current (S.spacing 0 : ℂ) hG W μ x‖ ≤ C * (ε + η) := by
  obtain ⟨c, C, ϱ, hc, hC, H⟩ := hS.exists_isBaseRep_up_to_gauge hK hL (βd := 1 / 2) (by norm_num) (by norm_num)
  have hC₀ : 0 < C := one_pos.trans_le hC
  refine ⟨min c (1 / (4 * C)), 2 * C, ϱ, by positivity, by linarith only [hC], ?_⟩
  intro S hmT ε η hε hεc hη hηc hηε j Λ X U W h f f' R₀ R' hf hf' 𝔖 hX hΛ x hx
  rw [le_min_iff] at hεc hηc
  obtain ⟨A, W₀, v, hW₀, hWv, hv⟩ := H hmT hε hεc.1 hη hηε h 𝔖 hX hΛ
  have hcur (μ : Fin 4) : current (S.spacing 0 : ℂ) hG W μ x = Ad (v x) (current (S.spacing 0 : ℂ) hG W₀ μ x) := by
    rw [current_congr_of_eqOnBondsIn (b := (μ, x)) (S.spacing 0 : ℂ) hG hWv (innerBondsIn_mono (𝔖.unitCube_subset x hx) (DomainSeq.mem_innerBondsIn_unitCube μ)), current_gauge (S.spacing 0 : ℂ) hG _ fun y ↦ (hv y).1]
    rfl
  have hv₁ : ‖(v x : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ 1 / 4 := by
    have h₁ := (le_div_iff₀' (by positivity)).1 hηc.2
    linarith only [h₁, (hv x).2]
  have h₂ : ‖fun μ ↦ current (S.spacing 0 : ℂ) hG W μ x‖ ≤ 2 * ‖fun μ ↦ current (S.spacing 0 : ℂ) hG W₀ μ x‖ := (pi_norm_le_iff_of_nonneg (by positivity)).2 fun μ ↦ by
    rw [hcur μ]
    exact (norm_Ad_le_two_of_near hv₁ _).1.trans (mul_le_mul_of_nonneg_left (norm_le_pi_norm (fun μ ↦ current (S.spacing 0 : ℂ) hG W₀ μ x) μ) (by norm_num))
  have h₃ := mul_le_mul_of_nonneg_left h₂ (pow_pos (𝔖.D'.spacingAt_pos x) 3).le
  linarith only [h₃, hW₀.current_le x hx]

end CoreLean.WilsonLoop

end
