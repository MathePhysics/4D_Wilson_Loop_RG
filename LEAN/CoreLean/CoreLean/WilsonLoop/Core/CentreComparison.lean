module

public import CoreLean.WilsonLoop.Core.BackgroundGauge
public import CoreLean.WilsonLoop.Core.ComplexComparisonExistence
public import CoreLean.WilsonLoop.Core.LayerMove
public import CoreLean.WilsonLoop.Core.NestedMinimisers

/-!
# A minimiser at complex data against its centre — `prop:comparison`, `def:chain-pair`(ii)

The minimiser `U^{ax}(𝖣)` at complex data `𝖣` is formed about a centre: regular data `𝖣^r` with
their minimal configuration `c^r`, and a polydisc of radius `C_d ε` for the logarithms of the
quotients.  "Defined" means, for the data, that these logarithms lie in the polydisc.  This file
compares `U^{ax}(𝖣)` with `c^r` for all these data, with the first line of `eq:comparison`: a sum
over the bonds with the weights `e^{-δ₂ d(y, c'_-)}`.  So data which are far from `𝖣^r` on distant
bonds, where only the definedness is known, do not matter near `y`.

`Core/ComplexComparisonExistence.lean` has this for rows which are a small fraction of the radius of
the centre.  The whole polydisc is reached from a centre with a larger radius: the configuration
does not depend on the radius, by the uniqueness of the background field at real rows and the
identity theorem on the polydisc.

## Main statements

* `CoreLean.WilsonLoop.DomainSeq.IsSupportBackgroundBase.supportBackgroundField_eq_of_mem`,
  `CoreLean.WilsonLoop.DomainSeq.IsSupportBackgroundBase.complexAxialMinimiser_eq`: the background
  field and the minimiser do not depend on the radius and the bound of the base.
* `CoreLean.WilsonLoop.HasSupportMovedMinimiser.exists_isComplexComparisonMove_centre`: the
  minimiser at all data of the polydisc is a move of the configuration of the centre.
* `CoreLean.WilsonLoop.HasSupportMovedMinimiser.exists_isSmoothLayerMove_centre`: the same in the
  units of the layers, for data which deviate from those of the centre by a multiple of
  `e^{δ d(y, c'_-)}`, seen from a site `y`.

## References

* Core, `prop:comparison`(ii), (iii), `eq:comparison`, `def:chain-pair`(ii), `thm:critical`(ii),
  `lem:support-moved-minimiser`, `lem:wilson-configurations`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open RetainedVariational SequenceIndex

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

/-! ### The independence of the radius -/

namespace DomainSeq

variable {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R] {D : DomainSeq S e he R}
  {hG : G.LieInput} {W : Finset (Site S.size)} {a₀v : ℝ} {V₀ : Data G S} {U₀ : GField G S.size}
  {ρ ρ' B₆ B₆' : ℝ}

/-- **The background fields of two bases with other numbers are equal** at a complex row in both
polydiscs: they are at real rows (`IsSupportBackgroundBase.supportBackgroundField_eq`, the
uniqueness of `thm:critical`(ii)), and they are holomorphic. -/
theorem IsSupportBackgroundBase.supportBackgroundField_eq_of_mem
    (h : D.IsSupportBackgroundBase hG W a₀v V₀ U₀ ρ B₆)
    (h' : D.IsSupportBackgroundBase hG W a₀v V₀ U₀ ρ' B₆')
    {B : LBond D.toSeqDom → Matrix (Fin N) (Fin N) ℂ}
    (hB : B ∈ rowPolydiscC G (LBond D.toSeqDom) ρ)
    (hB' : B ∈ rowPolydiscC G (LBond D.toSeqDom) ρ') :
    D.supportBackgroundField hG W V₀ U₀ ρ B₆ B = D.supportBackgroundField hG W V₀ U₀ ρ' B₆' B :=
  eqOn_rowPolydiscC_of_eqOn_rowPolydisc hG
    (h.isLandauFamilyOn_supportBackgroundField.analyticOnNhd.mono
      (rowPolydiscC_mono (min_le_left ρ ρ')))
    (h'.isLandauFamilyOn_supportBackgroundField.analyticOnNhd.mono
      (rowPolydiscC_mono (min_le_right ρ ρ')))
    (fun _ hB ↦ h.supportBackgroundField_eq h' (rowPolydisc_mono (min_le_left _ _) hB)
      (rowPolydisc_mono (min_le_right _ _) hB)) ⟨hB.1, le_min hB.2 hB'.2⟩

/-- **The minimiser at complex data does not depend on the radius and the bound of its centre**
(Core, `def:chain-pair`(ii)), where the rows of the data lie in both polydiscs. -/
theorem IsSupportBackgroundBase.complexAxialMinimiser_eq
    (h : D.IsSupportBackgroundBase hG W a₀v V₀ U₀ ρ B₆)
    (h' : D.IsSupportBackgroundBase hG W a₀v V₀ U₀ ρ' B₆')
    {V : LBond D.toSeqDom → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    (hV : WilsonLoop.layerRows V (V₀.toLayer D) ∈ rowPolydiscC G (LBond D.toSeqDom) ρ)
    (hV' : WilsonLoop.layerRows V (V₀.toLayer D) ∈ rowPolydiscC G (LBond D.toSeqDom) ρ') :
    D.complexAxialMinimiser hG W V₀ U₀ ρ B₆ V = D.complexAxialMinimiser hG W V₀ U₀ ρ' B₆' V := by
  rw [complexAxialMinimiser, complexAxialMinimiser, complexAxialForm, complexAxialForm,
    h.supportBackgroundField_eq_of_mem h' hV hV']

end DomainSeq

/-! ### The comparison with the centre -/

variable [CompactSpace G.carrier] {r : ℝ} {L : ℕ} {K : MinimiserConstants G r L}
  {hr : G.IsLogRadius r} {hG : G.LieInput} {Kd : BackgroundFieldNumbers}

/-- **The minimiser at complex data against its centre** (Core, `prop:comparison`(ii), (iii), at the
regular data of `def:chain-pair`(ii)): there are numbers `δ > 0`, `C ≥ 0`, `C' ≥ 0`, `ϱ` and
`c₀ > 0`, depending on the numbers `K` of `thm:minimiser` and `Kd` of `thm:background-field` only,
with the following property.  Let `D` be a sequence of domains which fits `K`, with `RM ≥ ϱ`, and
`W` a support of it.  Let the data of the centre `Z` be regular on `W` with a constant
`0 ≤ ε ≤ c₀`, let its field continue their minimal configuration in the axial gauge, and let its
radius be `C_d ε` and its bound `B₆`.  Let `V` be data at which the minimiser about `Z` is defined;
only the clauses on the rows `b = (1/i) log(V (𝖣^r)⁻¹)` are used.  Then the minimiser is
`(e^{ia₀H}c^r)^w` on `W`, with the bounds of the first line of `eq:comparison` at the rows `b`.

The gauge field is the configuration `c^r` on `W`, continued by `1`: the first differences at the
boundary of `W` read bonds outside. -/
theorem HasSupportMovedMinimiser.exists_isComplexComparisonMove_centre [ConnectedSpace G.carrier]
    (hS : HasSupportMovedMinimiser K hr hG Kd) (hK : K.IsMinimalOrbit hr hG) :
    ∃ δ C C' ϱ c₀ : ℝ, 0 < δ ∧ 0 ≤ C ∧ 0 ≤ C' ∧ 0 < c₀ ∧
      ∀ ⦃S : Scales⦄ ⦃e : ℕ⦄ ⦃he : e ≤ S.mT⦄ ⦃R : ℕ⦄ [NeZero R] ⦃D : DomainSeq S e he R⦄,
      K.Fits D → ϱ ≤ ((R * S.L ^ e : ℕ) : ℝ) → L * K.R₂ * K.M₁ ≤ S.L ^ e → 27 ≤ R →
      ∀ ⦃heM₁ : K.eM₁ ≤ S.mT + S.k⦄ (W : D.Support K.eM₁ heM₁ K.R₂) ⦃ε : ℝ⦄, 0 ≤ ε → ε ≤ c₀ →
      ∀ ⦃Z : MinimiserCentre G S⦄, IsRegularData hr D W.sites Z.data ε →
      SupportField.restrict W.sites Z.field =
        axialMinimiser hr D W.sites hG (TransportRule.mean S hr hG) K.a₀v K.a₁v Z.data →
      Z.radius = Kd.Cd * ε → Z.bound = Kd.B₆ →
      ∀ ⦃V : LBond D.toSeqDom → (Matrix (Fin N) (Fin N) ℂ)ˣ⦄,
      D.IsComplexAxialMinimiserDefined hG W.sites K.a₀v Z.data Z.field Z.radius Z.bound V →
      ∃ H w, IsComplexComparisonMove D W.sites ((SupportField.restrict W.sites Z.field).extend 1)
        δ C C' (layerRows V (Z.data.toLayer D))
        (D.complexAxialMinimiser hG W.sites Z.data Z.field Z.radius Z.bound V) H w := by
  obtain ⟨δ, C, C', ϱ, c, hδ, hC, hC', hc, hmain⟩ := hK.exists_isComplexComparisonMove Kd
  have hCd := Kd.one_le_Cd
  have hCd' : 0 < Kd.Cd' := by linarith [Kd.one_add_four_mul_Cd_le]
  have ha₁ := K.a₁v_pos
  refine ⟨δ, C, C', ϱ, min c (K.a₁v / Kd.Cd') / (9 * Kd.Cd), hδ, hC, hC', by positivity, ?_⟩
  intro S e he R _ D hD hϱ hM hR heM₁ W ε hε hεc Z hZ hfield hrad hbd V hV
  -- the centre with the radius `C_d a`, `a = 9 C_d ε`
  rw [le_div_iff₀' (by positivity)] at hεc
  obtain ⟨hac, haK⟩ := le_min_iff.1 hεc
  rw [le_div_iff₀' hCd'] at haK
  have hεa : ε ≤ 9 * Kd.Cd * ε := le_mul_of_one_le_left hε (by linarith)
  have ha₀ : 0 ≤ 9 * Kd.Cd * ε := hε.trans hεa
  have hZa := hZ.mono hεa
  have hZ' := hS.isRegularCentre hK hD hM hR W ha₀ haK
    (Z := ⟨Z.data, Z.field, Kd.Cd * (9 * Kd.Cd * ε), Kd.B₆⟩) hZa hfield rfl rfl
  have hb := hV.layerRows_mem
  have hrad' : Z.radius ≤ Kd.Cd * (9 * Kd.Cd * ε) := hrad ▸
    mul_le_mul_of_nonneg_left hεa (zero_le_one.trans hCd)
  obtain ⟨H, w, h⟩ := hmain hD hϱ W hac le_rfl le_rfl (s := Z.radius) (hrad ▸ by positivity)
    (by rw [hrad]; linarith) hZ' hZa rfl rfl hZa (fun c ↦ by simp) _ hb
  have hdata : retainedBackgroundMovedData (Z.data.toLayer D) (layerRows V (Z.data.toLayer D)) =
      V := funext fun c ↦ expU_I_smul_layerRows_mul (hV.norm_mul_inv_sub_one_lt c)
  rw [hdata, ← hfield] at h
  rw [hV.isSupportBackgroundBase.complexAxialMinimiser_eq hZ'.isBase hb
    (rowPolydiscC_mono hrad' hb)]
  exact ⟨H, w, h⟩

/-- **The minimiser at complex data is a small move of its centre where the data are near** (Core,
`prop:comparison`(ii), (iii), as in the proof of `lem:wilson-configurations`): there are numbers
`δ > 0`, `C ≥ 0`, `ϱ` and `c₀ > 0`, depending on the numbers `K` of `thm:minimiser` and `Kd` of
`thm:background-field` only, with the following property.  Let the sequence `D`, the support `W`,
the centre `Z` with the constant `0 ≤ ε ≤ c₀` and the data `V` be as in
`exists_isComplexComparisonMove_centre`.  For every site `x ∈ W` let the rows
`(1/i) log(V (𝖣^r)⁻¹)` be at most `β(x) e^{δ d(y, c'_-)}`, seen from the centre `y` of the block of
`x`.  Then the minimiser is a smooth move of the field of the centre on `W`, of the size `C β(x)` at
`x` in the unit of its layer.

At a distance `d` from the bonds where only `‖b‖ ≤ C_d ε` is known the number `β(x)` needs to be
`C_d ε e^{-δd}` there. -/
theorem HasSupportMovedMinimiser.exists_isSmoothLayerMove_centre [ConnectedSpace G.carrier]
    (hS : HasSupportMovedMinimiser K hr hG Kd) (hK : K.IsMinimalOrbit hr hG) :
    ∃ δ C ϱ c₀ : ℝ, 0 < δ ∧ 0 ≤ C ∧ 0 < c₀ ∧
      ∀ ⦃S : Scales⦄ ⦃e : ℕ⦄ ⦃he : e ≤ S.mT⦄ ⦃R : ℕ⦄ [NeZero R] ⦃D : DomainSeq S e he R⦄,
      K.Fits D → ϱ ≤ ((R * S.L ^ e : ℕ) : ℝ) → L * K.R₂ * K.M₁ ≤ S.L ^ e → 27 ≤ R →
      ∀ ⦃heM₁ : K.eM₁ ≤ S.mT + S.k⦄ (W : D.Support K.eM₁ heM₁ K.R₂) ⦃ε : ℝ⦄, 0 ≤ ε → ε ≤ c₀ →
      ∀ ⦃Z : MinimiserCentre G S⦄, IsRegularData hr D W.sites Z.data ε →
      SupportField.restrict W.sites Z.field =
        axialMinimiser hr D W.sites hG (TransportRule.mean S hr hG) K.a₀v K.a₁v Z.data →
      Z.radius = Kd.Cd * ε → Z.bound = Kd.B₆ →
      ∀ ⦃V : LBond D.toSeqDom → (Matrix (Fin N) (Fin N) ℂ)ˣ⦄,
      D.IsComplexAxialMinimiserDefined hG W.sites K.a₀v Z.data Z.field Z.radius Z.bound V →
      ∀ ⦃β : Site S.size → ℝ⦄, (∀ x ∈ W.sites, 0 ≤ β x) →
      (∀ x ∈ W.sites, D.RowGrowthLE (layerRows V (Z.data.toLayer D)) δ (β x)
        (SmallFieldBlocks.bc D.toDomSeq x)) →
      ∃ H w, D.IsSmoothLayerMove G W.sites Z.field.toConfig (fun x ↦ C * β x) H w
        (D.complexAxialMinimiser hG W.sites Z.data Z.field Z.radius Z.bound V) := by
  obtain ⟨δ, C, C', ϱ, c, hδ, hC, hC', hc, hmain⟩ := hS.exists_isComplexComparisonMove_centre hK
  have hc₁ := summationC1_nonneg L (1 / 2) (δ / 2)
  refine ⟨δ / 2, (1 + C') * (C * (8 * summationC1 L (1 / 2) (δ / 2))),
    max ϱ (summationR1 L (1 / 2) (δ / 2)), c, half_pos hδ, by positivity, hc, ?_⟩
  intro S e he R _ D hD hϱ hM hR heM₁ W ε hε hεc Z hZ hfield hrad hbd V hV β hβ hrow
  obtain ⟨hϱ₁, hϱ₂⟩ := max_le_iff.1 hϱ
  obtain ⟨H, w, h⟩ := hmain hD hϱ₁ hM hR W hε hεc hZ hfield hrad hbd hV
  refine ⟨H, w, (h.isSmoothLayerMove.mono subset_rfl fun x hx ↦ ?_).congr (fun c hc ↦ ?_)
    fun _ _ ↦ rfl⟩
  · obtain rfl := hD.L_eq
    have := DomainSeq.retainedComparisonMoment_le_of_rowGrowthLE hδ
      (by have := hD.two_mul_L_le; omega) hϱ₂ (hβ x hx) (hrow x hx)
    calc _ ≤ (1 + C') * (C * (8 * summationC1 S.L (1 / 2) (δ / 2) * β x)) := by gcongr
      _ = _ := by ring
  · exact congrArg Subtype.val (SupportField.extend_of_mem 1 _ hc)

end CoreLean.WilsonLoop
