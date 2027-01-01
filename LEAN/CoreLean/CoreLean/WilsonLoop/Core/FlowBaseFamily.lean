module

public import CoreLean.WilsonLoop.Core.CentredMinimiserHolomorphic
public import CoreLean.WilsonLoop.Core.ChainFirstRowsNear
public import CoreLean.WilsonLoop.Core.CollarFlow
public import CoreLean.WilsonLoop.Core.ComplexMinimiserDefined
public import CoreLean.WilsonLoop.Core.CurrentTwoForms
public import CoreLean.WilsonLoop.Core.InterpolatedGauge

/-!
# The bases of a family near the segment

Core, `def:evaluation-pairs`(ii), `def:chain-base`, `lem:collar-flow`: the members of a family of pairs belong to the class at the parameters `iy`, `-1 ≤ y ≤ 1`, and the maps of the links and of the flow are holomorphic where their hypotheses hold near the parameter.  A base with the constant `τ₀` at the
parameters of the segment is one with a larger constant near the segment: the bounds are continuous, the values in `𝔤^c` and the identities extend by the identity theorem.

## Main statements

* `frequently_of_segment`, `eventually_eq_of_segment`: the identity theorem on the segment.
* `LocalisedSetting.eventually_isBaseRep`: the form of a base.
* `LocalisedSetting.exists_isMoveOn_complexAverages_of_form`: the averages of a move of a reference field, from the values of the form only.
* `LocalisedSetting.exists_isMinimiserAtDefined_of_isBaseRep`: the averages of a base are a move of the data of the centre, and the minimiser at them is defined.
* `LocalisedSetting.exists_eventually_isFlowBase`: **the hypotheses of the flow on a base**.
-/

@[expose] public section

open Filter Set Topology

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open SequenceIndex RetainedVariational Transports Blocks LatticePaths LatticeKappa SmallFieldBlocks

variable {N : ℕ}

/-- A property of all points of the segment holds frequently near each of them. -/
theorem frequently_of_segment {p : ℂ → Prop} {y : ℝ} (hy : y ∈ Icc (-1 : ℝ) 1) (h : ∀ t ∈ Icc (-1 : ℝ) 1, p (t * Complex.I)) : ∃ᶠ z in 𝓝[≠] ((y : ℂ) * Complex.I), p z := by
  have hc : Tendsto (fun t : ℝ ↦ (t : ℂ) * Complex.I) (𝓝[Icc (-1) 1 \ {y}] y) (𝓝[≠] ((y : ℂ) * Complex.I)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨((Complex.continuous_ofReal.mul continuous_const).tendsto y).mono_left nhdsWithin_le_nhds, eventually_nhdsWithin_of_forall fun t ht e ↦ ht.2 ?_⟩
    exact Complex.ofReal_injective (mul_right_cancel₀ Complex.I_ne_zero e)
  have hne : (𝓝[Icc (-1) 1 \ {y}] y).NeBot := by
    have h₂ := (uniqueDiffOn_Icc (by norm_num : (-1 : ℝ) < 1) y hy).accPt
    rw [AccPt, ← nhdsWithin_inter', inter_comm] at h₂
    exact h₂
  exact hc.frequently (Eventually.frequently (eventually_nhdsWithin_of_forall fun t ht ↦ h t ht.1))

/-- **The identity theorem near the segment**: two holomorphic functions which agree on the segment agree near it. -/
theorem eventually_eq_of_segment {f g : ℂ → Matrix (Fin N) (Fin N) ℂ} {y : ℝ} (hy : y ∈ Icc (-1 : ℝ) 1) (hf : AnalyticAt ℂ f (y * Complex.I)) (hg : AnalyticAt ℂ g (y * Complex.I)) (h : ∀ t ∈ Icc (-1 : ℝ) 1, f (t * Complex.I) = g (t * Complex.I)) :
    ∀ᶠ z in 𝓝 ((y : ℂ) * Complex.I), f z = g z :=
  (hf.frequently_eq_iff_eventually_eq hg).1 (frequently_of_segment hy h)

namespace LocalisedSetting

variable {S : Scales} {e e' : ℕ} {he : e ≤ S.mT} {he' : e' ≤ S.mT} {R R' : ℕ} {G : GaugeGroup N}

section Differences

variable {U : Config N S.size}

/-- The first differences of a holomorphic family of forms are continuous. -/
theorem continuousAt_gradU {A : ℂ → Form1 N S.size} {z₀ : ℂ} (hA : ∀ μ x, AnalyticAt ℂ (fun z ↦ A z μ x) z₀) (a : ℂ) (x : Site S.size) : ContinuousAt (fun z ↦ fun i ↦ gradU a U (A z) i x) z₀ := by
  refine continuousAt_pi.2 fun i ↦ ?_
  simp only [gradU, Dfw, Ad]
  exact (((continuousAt_const.mul (hA _ _).continuousAt).mul continuousAt_const).sub (hA _ _).continuousAt).const_smul (a⁻¹ : ℂ)

/-- The unit norm of a holomorphic family of forms is continuous. -/
theorem continuousAt_unitNorm {A : ℂ → Form1 N S.size} {z₀ : ℂ} (hA : ∀ μ x, AnalyticAt ℂ (fun z ↦ A z μ x) z₀) (a : ℝ) (x : Site S.size) : ContinuousAt (fun z ↦ unitNorm U (A z) a x) z₀ := by
  unfold unitNorm
  exact ((continuousAt_pi.2 fun μ ↦ (hA μ x).continuousAt).norm.const_mul _).add ((continuousAt_gradU hA _ x).norm.const_mul _)

/-- The increment of the first differences along a path in a gauge field, for two forms. -/
theorem gradIncrement_le_add (hU : IsGField G U) (A A' : Form1 N S.size) (x z : Site S.size) (γ : List (Bond S.size)) :
    gradIncrement U A' x z γ ≤ gradIncrement U A x z γ + (‖(fun i ↦ gradU (S.spacing 0 : ℂ) U A' i z) - fun i ↦ gradU (S.spacing 0 : ℂ) U A i z‖ + ‖(fun i ↦ gradU (S.spacing 0 : ℂ) U A' i x) - fun i ↦ gradU (S.spacing 0 : ℂ) U A i x‖) := by
  unfold gradIncrement
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i ↦ ?_
  have h₁ := norm_le_pi_norm (fun i ↦ Ad (U.hol γ) (gradU (S.spacing 0 : ℂ) U A i z) - gradU (S.spacing 0 : ℂ) U A i x) i
  have h₂ := norm_le_pi_norm ((fun i ↦ gradU (S.spacing 0 : ℂ) U A' i z) - fun i ↦ gradU (S.spacing 0 : ℂ) U A i z) i
  have h₃ := norm_le_pi_norm ((fun i ↦ gradU (S.spacing 0 : ℂ) U A' i x) - fun i ↦ gradU (S.spacing 0 : ℂ) U A i x) i
  simp only [Pi.sub_apply] at h₁ h₂ h₃
  have e : Ad (U.hol γ) (gradU (S.spacing 0 : ℂ) U A' i z) - gradU (S.spacing 0 : ℂ) U A' i x =
      (Ad (U.hol γ) (gradU (S.spacing 0 : ℂ) U A i z) - gradU (S.spacing 0 : ℂ) U A i x) + Ad (U.hol γ) (gradU (S.spacing 0 : ℂ) U A' i z - gradU (S.spacing 0 : ℂ) U A i z) -
        (gradU (S.spacing 0 : ℂ) U A' i x - gradU (S.spacing 0 : ℂ) U A i x) := by
    rw [Ad_sub]
    abel
  rw [e]
  have h₄ : ‖Ad (U.hol γ) (gradU (S.spacing 0 : ℂ) U A' i z - gradU (S.spacing 0 : ℂ) U A i z)‖ = _ := SmallPlaquettes.norm_Ad_unitary G (hU.hol_mem γ) _
  refine (norm_sub_le _ _).trans ((add_le_add_left (norm_add_le _ _) _).trans ?_)
  rw [h₄]
  linarith only [h₁, h₂, h₃]

end Differences

variable [NeZero N] [NeZero R'] {𝔖 : LocalisedSetting he R he' R'} {hG : G.LieInput}

/-- **The form of a base near the segment** (Core, `eq:base`): if the form and the configuration are holomorphic, and form a base with the constant `τ₀` at the points of the segment, they form one with every larger constant near the segment. -/
theorem eventually_isBaseRep {βd τ₀ τ₁ : ℝ} (hτ : τ₀ < τ₁) {U : Config N S.size} (hU : IsGField G U) {A : ℂ → Form1 N S.size} {W : ℂ → Config N S.size} {y : ℝ} (hy : y ∈ Icc (-1 : ℝ) 1) (hA : ∀ μ x, AnalyticAt ℂ (fun z ↦ A z μ x) (y * Complex.I))
    (hW : ∀ μ x, AnalyticAt ℂ (fun z ↦ (W z μ x : Matrix (Fin N) (Fin N) ℂ)) (y * Complex.I)) (h : ∀ t ∈ Icc (-1 : ℝ) 1, IsBaseRep 𝔖 hG βd τ₀ U (A (t * Complex.I)) (W (t * Complex.I))) :
    ∀ᶠ z in 𝓝 ((y : ℂ) * Complex.I), IsBaseRep 𝔖 hG βd τ₁ U (A z) (W z) := by
  have h₀ := h y hy
  -- the identity and the values in `𝔤^c`
  have h₁ : ∀ᶠ z in 𝓝 ((y : ℂ) * Complex.I), ∀ b : Fin 4 × Site S.size, b ∈ bondsIn 𝔖.X → W z b.1 b.2 = expMul (S.spacing 0 : ℂ) (A z) U b.1 b.2 ∧ A z b.1 b.2 ∈ G.lieC := by
    refine eventually_all.2 fun b ↦ ?_
    by_cases hb : b ∈ bondsIn 𝔖.X
    · have e₁ := eventually_eq_of_segment hy (hW b.1 b.2) (analyticAt_expMul (a := (S.spacing 0 : ℂ)) (A := A) (U := fun _ ↦ U) (hA b.1 b.2) analyticAt_const) fun t ht ↦ congrArg Units.val ((h t ht).eq b hb)
      filter_upwards [e₁, eventually_mem_lieC hG hy (hA b.1 b.2) fun t ht ↦ (h t ht).form_mem b hb] with z h₂ h₃ _
      exact ⟨Units.ext h₂, h₃⟩
    · exact .of_forall fun z h' ↦ absurd h' hb
  -- the bounds at a site
  have h₂ : ∀ᶠ z in 𝓝 ((y : ℂ) * Complex.I), ∀ x : Site S.size, x ∈ 𝔖.Y → unitNorm U (A z) (𝔖.D.spacingAt x) x < τ₁ ∧ 𝔖.D'.spacingAt x ^ 3 * ‖fun μ ↦ current (S.spacing 0 : ℂ) hG (W z) μ x‖ < τ₁ := by
    refine eventually_all.2 fun x ↦ ?_
    by_cases hx : x ∈ 𝔖.Y
    · have c₁ := (continuousAt_unitNorm (U := U) hA (𝔖.D.spacingAt x) x).eventually_lt continuousAt_const ((h₀.unitNorm_le x hx).trans_lt hτ)
      have hJ : ContinuousAt (fun z ↦ fun μ ↦ current (S.spacing 0 : ℂ) hG (W z) μ x) (y * Complex.I) := continuousAt_pi.2 fun μ ↦ (analyticAt_pi_iff.1 (analyticAt_pi_iff.1 (analyticAt_current (S.spacing 0 : ℂ) hG hW) μ) x).continuousAt
      have c₂ := (hJ.norm.const_mul (𝔖.D'.spacingAt x ^ 3)).eventually_lt continuousAt_const ((h₀.current_le x hx).trans_lt hτ)
      filter_upwards [c₁, c₂] with z h₃ h₄ _
      exact ⟨h₃, h₄⟩
    · exact .of_forall fun z h' ↦ absurd h' hx
  -- the increments
  have h₃ : ∀ᶠ z in 𝓝 ((y : ℂ) * Complex.I), ∀ x z' : Site S.size, x ∈ 𝔖.Y → z' ∈ 𝔖.X → 0 < d1 x z' → d1 x z' ≤ S.L ^ 𝔖.D'.toDomSeq.sc x → ∀ γ, IsShortest x z' γ →
      𝔖.D.spacingAt x * 𝔖.D'.spacingAt x * gradIncrement U (A z) x z' γ ≤ τ₁ * ((d1 x z' : ℝ) / S.L ^ 𝔖.D'.toDomSeq.sc x) ^ ((1 + βd) / 2) := by
    refine eventually_all.2 fun x ↦ eventually_all.2 fun z' ↦ ?_
    by_cases hd : 0 < d1 x z'
    · obtain ⟨p, hp⟩ : ∃ p, p = ((d1 x z' : ℝ) / S.L ^ 𝔖.D'.toDomSeq.sc x) ^ ((1 + βd) / 2) := ⟨_, rfl⟩
      have hp₀ : 0 < p := by
        rw [hp]
        have : (0 : ℝ) < S.L := by exact_mod_cast S.L_pos
        have : (0 : ℝ) < d1 x z' := by exact_mod_cast hd
        positivity
      have hc (w : Site S.size) : ContinuousAt (fun z ↦ ‖(fun i ↦ gradU (S.spacing 0 : ℂ) U (A z) i w) - fun i ↦ gradU (S.spacing 0 : ℂ) U (A (y * Complex.I)) i w‖) (y * Complex.I) := ((continuousAt_gradU hA _ w).sub continuousAt_const).norm
      have hlim := (((hc z').add (hc x)).const_mul (𝔖.D.spacingAt x * 𝔖.D'.spacingAt x)).eventually_lt (continuousAt_const (y := (τ₁ - τ₀) * p)) (by
        simp only [Pi.add_apply, sub_self, norm_zero, add_zero, mul_zero]
        exact mul_pos (sub_pos.2 hτ) hp₀)
      filter_upwards [hlim] with z hz hx hz' _ hdL γ hγ
      have h₄ := h₀.gradIncrement_le x hx z' hz' γ hγ hdL
      have hs : 0 ≤ 𝔖.D.spacingAt x * 𝔖.D'.spacingAt x := mul_nonneg (S.spacing_pos _).le (S.spacing_pos _).le
      have h₅ := mul_le_mul_of_nonneg_left (gradIncrement_le_add hU (A (y * Complex.I)) (A z) x z' γ) hs
      rw [← hp] at h₄ ⊢
      rw [mul_add] at h₅
      simp only [Pi.add_apply] at hz
      linarith only [h₄, h₅, hz]
    · exact .of_forall fun z _ _ h' ↦ absurd h' hd
  filter_upwards [h₁, h₂, h₃] with z e₁ e₂ e₃
  refine ⟨fun b hb ↦ (e₁ b hb).1, fun b hb ↦ (e₁ b hb).2, fun x hx ↦ (e₂ x hx).1.le, fun x hx ↦ (e₂ x hx).2.le, fun x hx z' hz' γ hγ hdL ↦ ?_⟩
  rcases Nat.eq_zero_or_pos (d1 x z') with hd | hd
  · have hγ₀ : γ = [] := List.eq_nil_of_length_eq_zero (hγ.2.2.trans hd)
    have hxz : x = z' := by
      have := hγ.2.1
      rwa [hγ₀] at this
    subst hxz
    have h₄ : gradIncrement U (A z) x x γ = 0 := by
      rw [gradIncrement, hγ₀]
      simp only [LatticePaths.hol_nil, Ad_one, sub_self]
      exact norm_zero
    rw [h₄, mul_zero]
    have hτ₀ : 0 ≤ τ₀ := (mul_nonneg (pow_nonneg (S.spacing_pos _).le 3) (norm_nonneg _)).trans (h₀.current_le x hx)
    exact mul_nonneg (hτ₀.trans hτ.le) (Real.rpow_nonneg (by positivity) _)
  · exact e₃ x z' hx hz' hd hdL γ hγ

/-- **The averages of a move of a reference field** (Core, `lem:average-domain`(ii), `prop:relative-average-order`(vi)): there are `c > 0` and `K ≥ 1`, depending on `G`, `r` and `L` only, such that for a reference field `U` with a constant `t ≤ c`, a centre `Z` of `U`, and a form `A` with values in `𝔤^c` and with `a(x)‖A(x)‖ ≤ τ ≤ c` at the sites of `Y'`, the averages of
`W = e^{ia₀A}U` on the bonds of the layers in `Y'` are defined, and they are a move of the data of `Z` by at most `K τ`. -/
theorem exists_isMoveOn_complexAverages_of_form [CompactSpace G.carrier] {r : ℝ} (hr : G.IsLogRadius r) (hG : G.LieInput) (L : ℕ) :
    ∃ c K : ℝ, 0 < c ∧ 1 ≤ K ∧ ∀ {S : Scales}, S.L = L → 2 ≤ S.mT → ∀ {e e' : ℕ} {he : e ≤ S.mT} {he' : e' ≤ S.mT} {R R' : ℕ} [NeZero R'] (𝔖 : LocalisedSetting he R he' R') (ν : FlowNumbers), 2 * S.L ≤ R' * S.L ^ e' → 𝔖.D'.HasCollar 𝔖.Y →
      ∀ {U : SupportField G 𝔖.X} {Z : MinimiserCentre G S} {t τ : ℝ}, IsReferenceField 𝔖 hG t U → 0 ≤ t → t ≤ c → 𝔖.IsReferenceCentre hr hG ν U Z → 0 ≤ τ → τ ≤ c → ∀ {A : Form1 N S.size} {W : Config N S.size},
        EqOnBondsIn 𝔖.Y W (expMul (S.spacing 0 : ℂ) A (U.extend 1).toConfig) → (∀ b ∈ bondsIn 𝔖.Y, A b.1 b.2 ∈ G.lieC) → (∀ x ∈ 𝔖.Y, ∀ μ, 𝔖.D.spacingAt x * ‖A μ x‖ ≤ τ) →
        (∀ i (hi : i ≤ S.k), ∀ b ∈ 𝔖.D'.layerBonds i hi, b ∈ S.bondsWithin i hi 𝔖.Y → S.IsAverageDefined i hi W b) ∧
        ∀ i (hi : i ≤ S.k), G.IsMoveOn (𝔖.D'.layerBonds i hi ∩ S.bondsWithin i hi 𝔖.Y) (Z.data.toComplex i) (K * τ) (S.complexAverages W i) := by
  rcases Nat.eq_zero_or_pos (L / 2) with hL0 | hL0
  · refine ⟨1, 1, one_pos, le_rfl, fun {S} hS ↦ absurd S.three_le_L ?_⟩
    omega
  have hL : (1 : ℝ) ≤ L := by exact_mod_cast (by omega : 1 ≤ L)
  obtain ⟨c₁, hc₁, hreal⟩ := exists_fieldAverage_eq_complexAverage hr hL0
  obtain ⟨c₂, hc₂, K, hK, hexp⟩ := exists_isAverageExponent (N := N) G.isClosed_mats hL0
  obtain ⟨c₃, hc₃, hdef⟩ := exists_isAverageDefined_gauge_moveC (G := G) hL0
  obtain ⟨K₁, hK₁⟩ : ∃ K₁ : ℝ, K₁ = K * L + 1 := ⟨_, rfl⟩
  have hK₁1 : 1 ≤ K₁ := by rw [hK₁]; exact le_add_of_nonneg_left (by positivity)
  refine ⟨min c₁ (min c₂ c₃) / (L : ℝ) ^ 2, K₁, by positivity, hK₁1, ?_⟩
  intro S hS hmT e e' he he' R R' _ 𝔖 ν hRM hcol U Z t τ hU ht htc hZ hτ hτc A W heq hmem hval
  subst hS
  have hrad : S.blockRadius = S.L / 2 := by have := S.L_eq_two_mul_blockRadius_add_one; omega
  have hscale {q : ℝ} (hq₀ : 0 ≤ q) (hq : q ≤ min c₁ (min c₂ c₃) / (S.L : ℝ) ^ 2) : (S.L : ℝ) ^ 2 * q ≤ c₁ ∧ (S.L : ℝ) ^ 2 * q ≤ c₂ ∧ (S.L : ℝ) ^ 2 * q ≤ c₃ := by
    rw [le_div_iff₀ (by positivity), mul_comm] at hq
    simpa only [le_min_iff] using hq
  obtain ⟨t₁, t₂, t₃⟩ := hscale ht htc
  obtain ⟨-, τ₂, τ₃⟩ := hscale hτ hτc
  have hLτ : S.L * τ ≤ (S.L : ℝ) ^ 2 * τ := by nlinarith only [mul_nonneg (mul_nonneg (by positivity : (0 : ℝ) ≤ S.L) hτ) (sub_nonneg.2 hL)]
  have hα : 0 ≤ (S.L : ℝ) ^ 2 * t := by positivity
  have hYX := 𝔖.Y_subset_X
  have hplaqU : 𝔖.D'.PlaqDevLE 𝔖.Y t (U.extend 1) := fun j hj p hp ↦ hU.mem_regularFields.1 j hj p (plaquettesIn_mono (Finset.inter_subset_inter hYX (𝔖.Ω_subset j)) hp)
  -- one bond of a layer
  have hbond (i) (hi : i ≤ S.k) (b) (hb : b ∈ 𝔖.D'.layerBonds i hi) (hbY : b ∈ S.bondsWithin i hi 𝔖.Y) :
      S.IsAverageDefined i hi W b ∧ ∃ E ∈ G.lieC, ‖E‖ ≤ K₁ * τ ∧ S.complexAverage i hi W b.1 b.2 = expU (Complex.I • E) * Z.data.toComplex i b.1 b.2 := by
    have hbΩ : b ∈ S.bondsMeeting i hi (𝔖.D'.Ω i) := Scales.mem_bondsMeeting.2 (𝔖.D'.mem_layerBonds.1 hb).1
    have hbW : S.bondCells hi b ⊆ 𝔖.Y := hcol.containsLayerBlocks hRM i hi b hb (Scales.mem_bondsWithin.1 hbY).1 (Scales.mem_bondsWithin.1 hbY).2
    have hplaq := 𝔖.D'.plaqLeOnBlocks_of_plaqDev_le hRM ht hplaqU hi hbΩ hbW
    have hlie (d) (hd : d ∈ bondsIn (S.bondCells hi b)) : ((S.spacing 0 : ℂ) • A) d.1 d.2 ∈ G.lieC := (GaugeGroup.lieCSubmodule hG).smul_mem _ (hmem d (bondsIn_mono hbW hd))
    have hnorm : S.NormLeOnBlocks hi b ((S.spacing 0 : ℂ) • A) (S.L * τ) := by
      refine Scales.normLeOnBlocks_spacing_smul_iff.2 fun ν' x hx _ ↦ ?_
      have hxΩ := 𝔖.D'.bondCells_subset_Ω_pred_of_mem_bondsMeeting hRM hi hbΩ hx
      have hsc : i - 1 ≤ 𝔖.D'.toDomSeq.sc x := (𝔖.D'.toDomSeq.mem_iff x _).1 (𝔖.D'.mem_toDomSeq_Ω.2 hxΩ)
      have hsp : S.spacing i ≤ S.L * 𝔖.D'.spacingAt x := by
        refine (S.spacing_monotone (by omega : i ≤ i - 1 + 1)).trans ?_
        rw [S.spacing_succ]
        exact mul_le_mul_of_nonneg_left (S.spacing_monotone hsc) (Nat.cast_nonneg _)
      have h₁ : 𝔖.D'.spacingAt x * ‖A ν' x‖ ≤ τ := (mul_le_mul_of_nonneg_right (𝔖.spacingAt_le x) (norm_nonneg _)).trans (hval x (hbW hx) ν')
      refine (mul_le_mul_of_nonneg_right hsp (norm_nonneg _)).trans ?_
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg _)
    have hEq : EqOnBondsIn (S.bondCells hi b) W (AverageHolo.moveC (U.extend 1).toConfig ((S.spacing 0 : ℂ) • A)) := fun d hd ↦ by
      rw [heq d (bondsIn_mono hbW hd), expMul, AverageHolo.moveC, Pi.smul_apply, Pi.smul_apply, smul_smul]
    have hE := hexp hrad hmT (hn := hi) hα t₂ (hLτ.trans τ₂) hplaq hlie hnorm
    refine ⟨(Scales.isAverageDefined_congr hEq).2 ?_, _, hE.mem_lieC, hE.norm_le.trans ?_, ?_⟩
    · have h := hdef hrad hmT (hn := hi) hα t₃ (hLτ.trans τ₃) hplaq hlie hnorm 1 fun x _ ↦ by
        rw [Pi.one_apply, Units.val_one, sub_self, norm_zero]
        norm_num
      rwa [Config.gauge_one] at h
    · rw [hK₁, add_mul, one_mul, ← mul_assoc]
      exact le_add_of_nonneg_right hτ
    · rw [Scales.complexAverage_congr hEq, hE.complexAverage_eq, ← hreal hrad hα t₁ hplaq]
      congr 1
      refine congrArg Subtype.val ?_
      rw [hZ.data_eq i hi b hb hbY, Data.averages_apply_of_le (hr := hr) (U.extend 1) hi]
  exact ⟨fun i hi b hb hbY ↦ (hbond i hi b hb hbY).1, fun i hi b hb ↦ by
    obtain ⟨hb₁, hb₂⟩ := Finset.mem_inter.1 hb
    obtain ⟨E, hE₁, hE₂, hE₃⟩ := (hbond i hi b hb₁ hb₂).2
    exact ⟨E, hE₁, hE₂, by rw [Scales.complexAverages_of_le _ hi, hE₃]⟩⟩

/-- **The averages and the minimiser at a base are defined** (Core, `lem:collar-flow`, `lem:average-domain`(ii), `prop:relative-average-order`(vi)): there are `c > 0` and `K ≥ 1`, depending on `G`, `r` and `L` only, such that for a reference field `U` with a constant `t ≤ c`, a centre `Z` of `U` with a small polydisc, and a form of a base
`W = e^{ia₀𝐒}U` with the constant `τ ≤ c`, `K τ ≤ ν.radius`, the averages of `W` on the bonds of the layers in `Y'` are defined, they are a move of the data of `Z` by at most `K τ`, and `U_{Y'}(𝖵_W)` is defined. -/
theorem exists_isMinimiserAtDefined_of_isBaseRep [CompactSpace G.carrier] {r : ℝ} (hr : G.IsLogRadius r) (hG : G.LieInput) (L : ℕ) :
    ∃ c K : ℝ, 0 < c ∧ 1 ≤ K ∧ ∀ {S : Scales}, S.L = L → 2 ≤ S.mT → ∀ {e e' : ℕ} {he : e ≤ S.mT} {he' : e' ≤ S.mT} {R R' : ℕ} [NeZero R'] (𝔖 : LocalisedSetting he R he' R') (ν : FlowNumbers) {B₃ : ℝ}, 2 * S.L ≤ R' * S.L ^ e' →
      𝔖.D'.MinimiserUniquenessHyp hr 𝔖.Y hG ν.a₀v ν.a₁v B₃ → 𝔖.D'.HasCollar 𝔖.Y → 0 ≤ ν.a₀v → ν.a₀v ≤ c → ∀ {U : SupportField G 𝔖.X} {Z : MinimiserCentre G S} {t τ : ℝ}, IsReferenceField 𝔖 hG t U → 0 ≤ t → t ≤ c →
      𝔖.IsReferenceCentre hr hG ν U Z → 0 ≤ Z.bound → Z.bound * Z.radius ≤ c → 0 ≤ τ → τ ≤ c → K * τ ≤ ν.radius → ∀ {A : Form1 N S.size} {W : Config N S.size}, IsBaseRep 𝔖 hG ν.βd τ (U.extend 1).toConfig A W →
        (∀ i (hi : i ≤ S.k), ∀ b ∈ 𝔖.D'.layerBonds i hi, b ∈ S.bondsWithin i hi 𝔖.Y → S.IsAverageDefined i hi W b) ∧
        (∀ i (hi : i ≤ S.k), G.IsMoveOn (𝔖.D'.layerBonds i hi ∩ S.bondsWithin i hi 𝔖.Y) (Z.data.toComplex i) (K * τ) (S.complexAverages W i)) ∧
        𝔖.D'.IsMinimiserAtDefined hG 𝔖.Y ν.a₀v Z (S.complexAverages W) := by
  obtain ⟨c₁, K₁, hc₁, hK₁1, hav⟩ := exists_isMoveOn_complexAverages_of_form hr hG (N := N) L
  obtain ⟨c₄, hc₄, hmin⟩ := DomainSeq.exists_isComplexAxialMinimiserDefined (N := N) hG L
  refine ⟨min (min c₁ c₄) (1 / (8 * K₁)), K₁, by positivity, hK₁1, ?_⟩
  intro S hS hmT e e' he he' R R' _ 𝔖 ν B₃ hRM H hcol ha₀ ha U Z t τ hU ht htc hZ hB hBρ hτ hτc hKτ A W hW
  subst hS
  rw [le_min_iff, le_min_iff] at ha htc hBρ hτc
  have hYX := 𝔖.Y_subset_X
  obtain ⟨hdef₁, hmove⟩ := hav rfl hmT 𝔖 ν hRM hcol hU ht htc.1.1 hZ hτ hτc.1.1 (hW.eq.mono hYX) (fun b hb ↦ hW.form_mem b (bondsIn_mono hYX hb)) fun x hx ν' ↦ (mul_norm_le_unitNorm (S.spacing_pos _).le ν').trans (hW.unitNorm_le x hx)
  have hs : K₁ * τ ≤ 1 / 8 := by
    have := (le_div_iff₀ (by positivity)).1 hτc.2
    linarith only [this]
  have hs₀ : 0 ≤ K₁ * τ := by positivity
  have hrows := DomainSeq.centredRows_mem_rowPolydiscC hG hs₀ (by linarith only [hs, Real.log_two_gt_d9]) hmove
  refine ⟨hdef₁, hmove, ?_⟩
  refine hmin rfl 𝔖.D' hRM 𝔖.Y hcol ν.a₀v Z.radius Z.bound Z.data Z.field hZ.isBase ν.a₀v ha₀ ha.1.2 ?_ _ (fun c ↦ ?_) ⟨hrows.1, hrows.2.trans (hKτ.trans hZ.radius_le)⟩ ?_
  · exact hZ.restrict_field ▸ (H.isMinimal_axialMinimiser (TransportRule.mean S hr hG) hZ.isRegularData).1.1
  · exact ((DomainSeq.isMoveOn_piecewise_centre hG hs₀ hmove _ c.2.1).norm_mul_inv_sub_one_le (by linarith only [hs]) (𝔖.D'.mem_layerBonds_lbondSite c)).trans_lt (by linarith only [hs])
  · exact (mul_le_mul_of_nonneg_left (hrows.2.trans (hKτ.trans hZ.radius_le)) hB).trans hBρ.1.2

/-- **The base of the flow near the segment** (Core, `lem:collar-flow`, `def:chain-base`): let a family of configurations `W₀(z) = e^{ia₀𝐒₀(z)}U` and of transformations `g₀(z) = e^{iλ(z)}`, holomorphic at the points of the segment, satisfy the hypotheses of `lem:collar-flow` on a base there with the constant `τ₀`, with values of `λ` in `𝔤^c` and `‖λ‖ ≤ ϑ < 1/32`.
Then they satisfy them near the segment, with every constant `τ₁ > τ₀` for which the averages are in their charts. -/
theorem exists_eventually_isFlowBase [CompactSpace G.carrier] {r : ℝ} (hr : G.IsLogRadius r) (hG : G.LieInput) (L : ℕ) :
    ∃ c K : ℝ, 0 < c ∧ 1 ≤ K ∧ ∀ {S : Scales}, S.L = L → 2 ≤ S.mT → ∀ {e e' : ℕ} {he : e ≤ S.mT} {he' : e' ≤ S.mT} {R R' : ℕ} [NeZero R'] (𝔖 : LocalisedSetting he R he' R') (ν : FlowNumbers) {B₃ : ℝ}, 2 * S.L ≤ R' * S.L ^ e' →
      𝔖.D'.MinimiserUniquenessHyp hr 𝔖.Y hG ν.a₀v ν.a₁v B₃ → 𝔖.D'.HasCollar 𝔖.Y → 0 ≤ ν.a₀v → ν.a₀v ≤ c → ∀ {U : SupportField G 𝔖.X} {Z : MinimiserCentre G S} {t τ₀ τ₁ : ℝ}, IsReferenceField 𝔖 hG t U → 0 ≤ t → t ≤ c →
      𝔖.IsReferenceCentre hr hG ν U Z → 0 ≤ Z.bound → Z.bound * Z.radius ≤ c → 0 ≤ τ₀ → τ₀ < τ₁ → τ₁ ≤ c → K * τ₁ ≤ ν.radius → ∀ {A : ℂ → Form1 N S.size} {W : ℂ → Config N S.size} {l : ℂ → Site S.size → Matrix (Fin N) (Fin N) ℂ} {ϑ : ℝ}, ϑ < 1 / 32 →
        letI B : ℂ → FlowBase N S := fun z ↦ ⟨W z, A z, fun x ↦ expU (Complex.I • l z x)⟩
        (∀ y ∈ Icc (-1 : ℝ) 1, 𝔖.IsFlowBase hG ν U Z τ₀ (B (y * Complex.I))) → (∀ y ∈ Icc (-1 : ℝ) 1, ∀ x ∈ 𝔖.Y, l (y * Complex.I) x ∈ G.lieC ∧ ‖l (y * Complex.I) x‖ ≤ ϑ) → ∀ y ∈ Icc (-1 : ℝ) 1, (∀ μ x, AnalyticAt ℂ (fun z ↦ A z μ x) (y * Complex.I)) →
        (∀ μ x, AnalyticAt ℂ (fun z ↦ (W z μ x : Matrix (Fin N) (Fin N) ℂ)) (y * Complex.I)) → (∀ x, AnalyticAt ℂ (fun z ↦ l z x) (y * Complex.I)) → ∀ᶠ z in 𝓝 ((y : ℂ) * Complex.I), 𝔖.IsFlowBase hG ν U Z τ₁ (B z) := by
  obtain ⟨c, K, hc, hK, hdef⟩ := exists_isMinimiserAtDefined_of_isBaseRep hr hG (N := N) L
  refine ⟨c, K, hc, hK, ?_⟩
  intro S hS hmT e e' he he' R R' _ 𝔖 ν B₃ hRM H hcol ha₀ ha U Z t τ₀ τ₁ hU ht htc hZ hB hBρ hτ₀ hττ hτc hKτ A W l ϑ hϑ hseg hl y hy hA hW hla
  have h₀ := hseg y hy
  have hbase := eventually_isBaseRep hττ (GField.isGField_toConfig (U.extend 1)) hy hA hW fun t ht ↦ (hseg t ht).isBaseRep
  have hdef' {τ : ℝ} (hτ : 0 ≤ τ) (hτ₁ : τ ≤ τ₁) {A' : Form1 N S.size} {W' : Config N S.size} (h : IsBaseRep 𝔖 hG ν.βd τ (U.extend 1).toConfig A' W') := hdef hS hmT 𝔖 ν hRM H hcol ha₀ ha hU ht htc hZ hB hBρ hτ (hτ₁.trans hτc) ((mul_le_mul_of_nonneg_left hτ₁ (by linarith only [hK])).trans hKτ) h
  -- the minimiser at the averages is holomorphic
  have hmin (b) (hb : b ∈ bondsIn 𝔖.Y) : AnalyticAt ℂ (fun z ↦ (𝔖.D'.minimiserAt hG 𝔖.Y Z (S.complexAverages (W z)) b.1 b.2 : Matrix (Fin N) (Fin N) ℂ)) (y * Complex.I) := by
    refine DomainSeq.IsComplexAxialMinimiserDefined.analyticAt (V := fun z ↦ (ComplexData.piecewise (fun i hi ↦ S.bondsWithin i hi 𝔖.Y) (S.complexAverages (W z)) Z.data.toComplex).toLayer 𝔖.D') h₀.isDefined hcol.Ω_one_subset (fun c ↦ ?_) hb
    by_cases hcY : ((c.1.2.2, 𝔖.D'.lbondSite c) : Fin 4 × Site (S.cellNum c.scale)) ∈ S.bondsWithin c.scale c.2.1 𝔖.Y
    · have hav : AnalyticAt ℂ (fun z ↦ (S.complexAverages (W z) c.scale c.1.2.2 (𝔖.D'.lbondSite c) : Matrix (Fin N) (Fin N) ℂ)) (y * Complex.I) := by
        have h₁ := Scales.IsAverageDefined.analyticAt (U := W) ((hdef' hτ₀ hττ.le h₀.isBaseRep).1 _ c.2.1 _ (𝔖.D'.mem_layerBonds_lbondSite c) hcY) fun b' _ ↦ hW b'.1 b'.2
        exact h₁.congr (.of_forall fun z ↦ (congrArg Units.val (congrFun (congrFun (Scales.complexAverages_of_le (W z) c.2.1) _) _)).symm)
      refine hav.congr (.of_forall fun z ↦ ?_)
      exact (congrArg Units.val (ComplexData.piecewise_apply_of_mem (B := fun i hi ↦ S.bondsWithin i hi 𝔖.Y) (W := S.complexAverages (W z)) (W' := Z.data.toComplex) c.2.1 hcY)).symm
    · refine (analyticAt_const (v := (Z.data.toComplex c.scale c.1.2.2 (𝔖.D'.lbondSite c) : Matrix (Fin N) (Fin N) ℂ))).congr (.of_forall fun z ↦ ?_)
      exact (congrArg Units.val (ComplexData.piecewise_apply_of_notMem (B := fun i hi ↦ S.bondsWithin i hi 𝔖.Y) (W := S.complexAverages (W z)) (W' := Z.data.toComplex) c.2.1 hcY)).symm
  have hg (x) : AnalyticAt ℂ (fun z ↦ (expU (Complex.I • l z x) : Matrix (Fin N) (Fin N) ℂ)) (y * Complex.I) := analyticAt_expU (hla x) Complex.I
  -- `W₀ = U_{Y'}(𝖵_{W₀})^{g₀}`
  have heq : ∀ᶠ z in 𝓝 ((y : ℂ) * Complex.I), ∀ b : Fin 4 × Site S.size, b ∈ bondsIn 𝔖.Y → W z b.1 b.2 = ((𝔖.D'.minimiserAt hG 𝔖.Y Z (S.complexAverages (W z))).gauge fun x ↦ expU (Complex.I • l z x)) b.1 b.2 := by
    refine eventually_all.2 fun b ↦ ?_
    by_cases hb : b ∈ bondsIn 𝔖.Y
    · have h₁ := ((hg b.2).fun_mul (hmin b hb)).fun_mul (AnalyticAt.val_units_inv (hg (b.2 + unit _ b.1)))
      filter_upwards [eventually_eq_of_segment hy (hW b.1 b.2) h₁ fun t ht ↦ congrArg Units.val ((hseg t ht).eq_gauge b hb)] with z hz _
      exact Units.ext hz
    · exact .of_forall fun z h' ↦ absurd h' hb
  -- the transformation
  have hgauge : ∀ᶠ z in 𝓝 ((y : ℂ) * Complex.I), ∀ x : Site S.size, x ∈ 𝔖.Y → l z x ∈ G.lieC ∧ ‖l z x‖ < 1 / 32 ∧ expU (Complex.I • l z (bc 𝔖.D'.toDomSeq x)) = 1 := by
    refine eventually_all.2 fun x ↦ ?_
    by_cases hx : x ∈ 𝔖.Y
    · have h₁ := eventually_mem_lieC hG hy (hla x) fun t ht ↦ (hl t ht x hx).1
      have h₂ := (hla x).continuousAt.norm.eventually_lt continuousAt_const ((hl y hy x hx).2.trans_lt hϑ)
      have h₃ := eventually_eq_of_segment hy (hg (bc 𝔖.D'.toDomSeq x)) (analyticAt_const (v := (1 : Matrix (Fin N) (Fin N) ℂ))) fun t ht ↦ congrArg Units.val ((hseg t ht).gauge_bc x hx)
      filter_upwards [h₁, h₂, h₃] with z e₁ e₂ e₃ _
      exact ⟨e₁, e₂, Units.ext e₃⟩
    · exact .of_forall fun z h' ↦ absurd h' hx
  filter_upwards [hbase, heq, hgauge] with z e₁ e₂ e₃
  refine ⟨e₁, (hdef' (hτ₀.trans hττ.le) le_rfl e₁).2.2, fun b hb ↦ e₂ b hb, fun x hx ↦ expU_mem_complexified hG (e₃ x hx).1, fun x hx ↦ (e₃ x hx).2.2, fun x hx X ↦ ⟨norm_Ad_expU_I_le (e₃ x hx).2.1.le X, ?_⟩⟩
  have h₁ : (expU (Complex.I • l z x))⁻¹ = expU (Complex.I • -l z x) := by
    ext1
    rw [expU_inv_val, expU_val, smul_neg]
  change ‖Ad (expU (Complex.I • l z x))⁻¹ X‖ ≤ 2 * ‖X‖
  rw [h₁]
  exact norm_Ad_expU_I_le (by rw [norm_neg]; exact (e₃ x hx).2.1.le) X

end LocalisedSetting

end CoreLean.WilsonLoop

end
