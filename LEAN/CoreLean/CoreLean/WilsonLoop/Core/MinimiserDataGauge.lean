module

public import CoreLean.WilsonLoop.Core.CentredMinimiserGauge
public import CoreLean.WilsonLoop.Core.CollarFlow
public import CoreLean.WilsonLoop.Core.MinimiserDataCurve
public import CoreLean.WilsonLoop.Core.ReferenceCentreRegular
public import CoreLean.WilsonLoop.Core.WilsonTailAtRealPair

/-!
# The minimiser at transformed data, about a reference centre

Core, `lem:complex-minimisers`(iii): a small complex gauge transformation `υ` of the data at the points
of the determining set transforms the minimiser by the continuation `ῡ` of `υ`, which is constant on the
blocks.  Here the minimiser is that about a reference centre (`LocalisedSetting.IsReferenceCentre`).
In the steps along the path of `lem:collar-flow` this identity removes the gauge term of the derivative
of the data.

## Main statements

* `CoreLean.WilsonLoop.LocalisedSetting.exists_minimiserAt_gauge_eq`.

## References

* Core `lem:complex-minimisers`(iii), `lem:collar-flow`, `lem:minimiser-function`(iv).
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean.WilsonLoop.LocalisedSetting

open SequenceIndex RetainedVariational WalkLocal

/-- **The minimiser at transformed data** (Core, `lem:complex-minimisers`(iii)): for numbers `K` of the
minimiser with the background field of `thm:background-field` there are `ϱ` and a threshold `ϑ > 0` with
the following property.  Let `U` be regular with the constant `ϑ` and `Z` a reference centre of `U`, let
the data `𝖣` be within `ϑ` of those of the centre, and let `υ = e^{iλ}` with values of `λ` in `𝔤^c` and
`‖λ‖ ≤ ϑ`.  Then the transformed data `𝖣^{ῡ}` are within `6ϑ` of those of the centre, and
`U_{Y'}(𝖣^{ῡ}) = U_{Y'}(𝖣)^{ῡ}` on the bonds of `Y'`, where `ῡ` has on each block the value of `υ` at the
point of the block. -/
theorem exists_minimiserAt_gauge_eq {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]
    [ConnectedSpace G.carrier] {r : ℝ} {hr : G.IsLogRadius r} {hG : G.LieInput} {L : ℕ}
    (hL : 3 ≤ L) {K : MinimiserConstants G r L} (hK : K.IsMinimalOrbit hr hG)
    {Kd : BackgroundFieldNumbers} (hS : HasSupportMovedMinimiser K hr hG Kd) :
    ∃ ϱ : ℝ, ∀ {ν : FlowNumbers}, ν.a₀v = K.a₀v → ν.a₁v = K.a₁v → 0 < ν.radius → 0 ≤ ν.bound →
    ∃ ϑ : ℝ, 0 < ϑ ∧
      ∀ {S : Scales} {e e' : ℕ} {he : e ≤ S.mT} {he' : e' ≤ S.mT} {R R' : ℕ} [NeZero R'],
      ∀ (𝔖 : LocalisedSetting he R he' R'), 2 ≤ S.mT → K.Fits 𝔖.D' →
        ϱ ≤ ((R' * S.L ^ e' : ℕ) : ℝ) → L * K.R₂ * K.M₁ ≤ S.L ^ e' → 27 ≤ R' →
      ∀ {heM₁ : K.eM₁ ≤ S.mT + S.k}, 𝔖.IsSupport K.eM₁ heM₁ K.R₂ →
      ∀ {U : SupportField G 𝔖.X}, U ∈ regularFields 𝔖.D 𝔖.X hG ϑ →
      ∀ {Z : MinimiserCentre G S}, 𝔖.IsReferenceCentre hr hG ν U Z →
      ∀ {V : ComplexData N S}, (∀ i (hi : i ≤ S.k),
        G.IsMoveOn (𝔖.D'.layerBonds i hi ∩ S.bondsWithin i hi 𝔖.Y) (Z.data.toComplex i) ϑ (V i)) →
      ∀ {υ : Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ},
        (∀ x, ∃ l ∈ G.lieC, ‖l‖ ≤ ϑ ∧ υ x = expU (Complex.I • l)) →
        (∀ i (hi : i ≤ S.k), G.IsMoveOn (𝔖.D'.layerBonds i hi ∩ S.bondsWithin i hi 𝔖.Y)
          (Z.data.toComplex i) (6 * ϑ) (V.gauge (𝔖.D'.cellGauge υ) i)) ∧
        EqOnBondsIn 𝔖.Y (𝔖.D'.minimiserAt hG 𝔖.Y Z (V.gauge (𝔖.D'.cellGauge υ)))
          ((𝔖.D'.minimiserAt hG 𝔖.Y Z V).gauge (𝔖.D'.cellGauge υ)) := by
  obtain ⟨c₁, ϱ, hc₁, hcov⟩ := hS.exists_centredMinimiser_gauge_eq hK
  obtain ⟨c₂, hc₂, hc₂', hcurve⟩ := DomainSeq.exists_hasDerivAt_centredRows G hG
  have hCd : 0 < Kd.Cd := zero_lt_one.trans_le Kd.one_le_Cd
  have hCd' : 0 < Kd.Cd' := by linarith only [Kd.one_le_Cd, Kd.one_add_four_mul_Cd_le]
  have ha₁ := K.a₁v_pos
  have hB₆ := Kd.B₆_nonneg
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = min c₁ (K.a₁v / Kd.Cd') := ⟨_, rfl⟩
  have hεp : 0 < ε := by rw [hε]; positivity
  have hε₁ : ε ≤ c₁ := hε ▸ min_le_left _ _
  have hε₂ : Kd.Cd' * ε ≤ K.a₁v := (le_div_iff₀' hCd').1 (hε ▸ min_le_right _ _)
  refine ⟨ϱ, ?_⟩
  intro ν hν₀ hν₁ hνr hνb
  obtain ⟨ϑ₂, s, hϑ₂, hs, hs₄, hsρ, hreg⟩ := exists_regular_and_minimiser_eq (G := G) hr hG hL hK
    (ε₀ := ε) (M := max ν.bound Kd.B₆) (ρm := min ν.radius (Kd.Cd * ε)) hεp
    (hνb.trans (le_max_left _ _)) (lt_min hνr (by positivity))
  obtain ⟨ϑ, hϑ⟩ : ∃ ϑ : ℝ, ϑ = min (min ϑ₂ (ε / 6)) (min (min (c₂ / 6) (s / 6)) (1 / 64)) :=
    ⟨_, rfl⟩
  have hϑp : 0 < ϑ := by rw [hϑ]; positivity
  have hϑl := hϑ.le
  simp only [le_min_iff] at hϑl
  obtain ⟨⟨h₁, h₂⟩, ⟨h₃, h₄⟩, h₅⟩ := hϑl
  refine ⟨ϑ, hϑp, ?_⟩
  intro S e e' he he' R R' _ 𝔖 hmT hfit hϱ hMc hR' heM₁ hsupp U hU Z hZ V hV υ hυ
  obtain ⟨hdat, -, -, hmineq⟩ := hreg 𝔖 hfit hsupp (regularFields_mono h₁ hU) hZ.data_eq
  have hZY : SupportField.restrict 𝔖.Y Z.field =
      axialMinimiser hr 𝔖.D' 𝔖.Y hG (TransportRule.mean S hr hG) K.a₀v K.a₁v Z.data := by
    rw [← hν₀, ← hν₁]; exact hZ.restrict_field
  have hZbase : 𝔖.D'.IsSupportBackgroundBase hG 𝔖.Y K.a₀v Z.data Z.field Z.radius Z.bound := by
    rw [← hν₀]; exact hZ.isBase
  -- the centre with the radius and the bound of the background field
  obtain ⟨Zr, hZr⟩ : ∃ Zr : MinimiserCentre G S, Zr = ⟨Z.data, Z.field, Kd.Cd * ε, Kd.B₆⟩ :=
    ⟨_, rfl⟩
  have hcen : 𝔖.D'.IsCentreAt hr hG 𝔖.Y K.a₀v K.a₁v Kd ε Z.data Zr := by
    rw [hZr]; exact ⟨rfl, hZY, rfl, rfl⟩
  have hone : Z.data.gauge (𝔖.D'.cellGauge fun _ ↦ (1 : G.carrier)) = Z.data := by
    exact Data.gauge_one Z.data
  have hcen₁ : 𝔖.D'.IsCentreAt hr hG 𝔖.Y K.a₀v K.a₁v Kd ε
      (Z.data.gauge (𝔖.D'.cellGauge fun _ ↦ (1 : G.carrier))) Zr := by
    rw [hone]; exact hcen
  obtain ⟨T, hT⟩ : ∃ T : 𝔖.D'.Support K.eM₁ heM₁ K.R₂, T.sites = 𝔖.Y := hsupp
  have hZrbase : 𝔖.D'.IsSupportBackgroundBase hG 𝔖.Y K.a₀v Z.data Z.field (Kd.Cd * ε) Kd.B₆ := by
    have h : 𝔖.D'.IsRegularCentre hr hG T.sites K.a₀v K.a₁v Zr :=
      (show 𝔖.D'.IsCentreAt hr hG T.sites K.a₀v K.a₁v Kd ε Z.data Zr by rw [hT]; exact hcen
        ).isRegularCentre hS hK hfit hMc hR' hεp.le hε₂ (by rw [hT]; exact hdat)
    have h' := h.isBase
    rw [hT, hZr] at h'
    exact h'
  -- the two centres have the same minimiser
  have hsame {V' : ComplexData N S} (hV' : ∀ i (hi : i ≤ S.k),
      G.IsMoveOn (𝔖.D'.layerBonds i hi ∩ S.bondsWithin i hi 𝔖.Y) (Z.data.toComplex i) (6 * ϑ)
        (V' i)) : EqOnBondsIn 𝔖.Y (𝔖.D'.minimiserAt hG 𝔖.Y Z V')
          (𝔖.D'.centredMinimiser hG 𝔖.Y Zr V') := by
    intro b hb
    obtain ⟨k₁, δ, -, -, k₂⟩ := hcurve 𝔖.D' 𝔖.Y Z (by positivity : 0 ≤ 6 * ϑ)
      (by linarith only [h₃]) (fun _ ↦ V') hV'
      (fun i hi b hb ↦ differentiableAt_const _)
      (.of_forall fun σ i hi b hb ↦ by
        obtain ⟨B, hB, -, hVB⟩ := hV' i hi b hb
        rw [hVB]
        refine G.complexified.mul_mem (Subgroup.subset_closure ⟨B, hB, rfl⟩) ?_
        exact G.carrier_le_complexified (Z.data i b.1 b.2).2)
    have k₃ := k₂.self_of_nhds.2
    have h := hmineq hZY hZY (hsρ.trans ((min_le_left _ _).trans hZ.radius_le))
      (hsρ.trans (min_le_right _ _)) (hZ.bound_eq ▸ hνb) (hZ.bound_eq ▸ le_max_left _ _) hB₆
      (le_max_right _ _) hZbase hZrbase (𝔖.D'.centredRows 𝔖.Y Z V')
      ⟨k₁.1, k₁.2.trans (by linarith only [h₄])⟩ b hb
    rw [← k₃] at h
    refine h.trans ?_
    rw [hZr]
    rfl
  have hV₆ (i : ℕ) (hi : i ≤ S.k) := (hV i hi).mono (ε' := 6 * ϑ) subset_rfl
    (by linarith only [hϑp])
  obtain ⟨k₁, -, k₂⟩ := hcov hmT hfit hϱ hMc hR' T hεp.le hε₁ (V₀ := Z.data) (Z := Zr) (Z' := Zr)
    (h₀ := fun _ ↦ (1 : G.carrier)) (by rw [hT]; exact hdat) (by rw [hT]; exact hcen)
    (by rw [hT]; exact hcen₁) hϑp.le (by linarith only [h₂]) (V := V) (g := υ)
    (by rw [hT]; exact hV) hυ
  have hυ₁ : (fun x ↦ υ x * ((1 : G.carrier) : (Matrix (Fin N) (Fin N) ℂ)ˣ)) = υ :=
    funext fun x ↦ by rw [OneMemClass.coe_one, mul_one]
  rw [hT, hone, hυ₁] at k₁
  rw [hT, hυ₁] at k₂
  refine ⟨k₁, fun b hb ↦ ?_⟩
  rw [hsame k₁ b hb, k₂ b hb]
  obtain ⟨hb₁, hb₂⟩ := mem_bondsIn.1 hb
  simp only [Config.gauge]
  rw [hsame hV₆ b hb]

end CoreLean.WilsonLoop.LocalisedSetting
