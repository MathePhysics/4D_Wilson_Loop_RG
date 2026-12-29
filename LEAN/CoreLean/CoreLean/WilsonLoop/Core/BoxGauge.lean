module

public import CoreLean.WilsonLoop.Core.BackgroundGauge
public import CoreLean.WilsonLoop.Core.BoxLandauGauge

/-!
# The gauge transformation `u₀` of the box

`prop:box-background`(iv) of the Core gives a gauge transformation `u₀` of the points of the fine
lattice in `Λ_X` with `(U^r_0)^{u₀} = e^{ia₀𝔸_0}` on the bonds in `Λ_X`, and
`def:box-fluctuation`(i) uses it to define the reference field `V_0`, which enters a density.  So
`u₀` is needed as one function of `U^r_0`, defined for all fields and Borel.  This file defines it:
`u₀ = g⁻¹ v`, where `v` puts the field in the axial gauge of the mean transports, and `g` is the
transformation of the gauged move of `1` by `𝔸_0` (`DomainSeq.backgroundGauge`), as in the Core's
proof: both sides are minimal for the same data and in the same axial gauge.

## Main definitions

* `CoreLean.WilsonLoop.CubeTestParams.boxGauge`: `u₀` as a function of the field.
* `CoreLean.WilsonLoop.CubeTestParams.IsBoxGauge`: the properties of the Core's `u₀`.

## Main statements

* `CubeTestParams.boxGauge_eq_one_of_notMem`, `boxGauge_congr`, `measurable_boxGauge`: `boxGauge` is
  `1` off `Λ_X`, reads the field in `Λ_X` only, and is a Borel function.
* `CubeTestParams.exists_isBoxGauge`: at a field in the setting of the Landau gauge with small
  averages it is the Core's `u₀`.

`Core/BoxGaugeAt.lean` shows that this is the case at the data of `prop:box-background`(iv).

## Implementation notes

* **Off these data.**  Where the logarithms of the averages of the field are not defined, or are not
  in the polydisc of a base of the background field on which the averages, transports and logarithms
  of the gauged move are in their charts, `g` is `1`, a junk value (see `BackgroundGauge`).
* **The transports.**  `𝔸_0` belongs to the axial gauge of the mean transports.  For a field in this
  gauge `v = 1`.  For a field in the axial gauge of another rule `v` is `1` on the determining set
  only.

## References

* Core, `prop:box-background`(iv), `prop:box-general`(iii), `def:box-fluctuation`(i),
  `lem:admissible-explicit`, `lem:axial-representative`, `def:box-pair`.
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open GaugeGroup AverageHolo RetainedVariational PairConcrete RetainedGauge SequenceAverages
  SequenceIndex WalkLocal

variable {N : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

namespace DomainSeq

variable {r : ℝ} {hr : G.IsLogRadius r} {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ}
  {D : DomainSeq S e he R} {𝔱 : TransportRule G S}

/-- The transformation to the axial gauge is trivial off `Ω₁`: there the chains are empty. -/
theorem axialRep_eq_one_of_notMem_Ω_one {F : GField G S.size} {x : Site S.size} (hx : x ∉ D.Ω 1) :
    D.axialRep 𝔱 hr F x = 1 :=
  axialRep_apply_eq_one fun _ hn ↦
    absurd ((D.toDomSeq.mem_iff _ _).2 (Nat.one_le_of_lt hn)) hx

/-- **The transformation to the axial gauge is a Borel function of the field** (Core,
`eq:axial-transformation`: a product of transports along the chain). -/
@[fun_prop]
theorem measurable_axialRep : Measurable (D.axialRep 𝔱 hr) := by
  refine measurable_pi_iff.2 fun x ↦ ?_
  have key : ∀ d n, D.toDomSeq.sc x - n = d →
      Measurable fun F ↦ axialRepAt 𝔱 hr 1 F (D.toDomSeq.sc x) n x := by
    intro d
    induction d with
    | zero =>
      intro n hn
      simp only [axialRepAt_of_ge (Nat.sub_eq_zero_iff_le.1 hn)]
      exact measurable_const
    | succ d ih =>
      intro n hn
      simp only [axialRepAt_of_lt (show n < D.toDomSeq.sc x by omega)]
      exact ((ih (n + 1) (by omega)).const_mul _).mul (𝔱.measurable_chainStep hr n x)
  exact key _ 0 rfl

/-- **The transformation to the axial gauge reads the field on a set `W ⊇ Ω₁` only** (Core,
`lem:axial-representative`). -/
theorem axialRep_congr {W : Finset (Site S.size)} (hW : D.Ω 1 ⊆ W) {F F' : GField G S.size}
    (h : EqOnBondsIn W F F') : D.axialRep 𝔱 hr F = D.axialRep 𝔱 hr F' :=
  eq_axialRep_of_isAxialGauge_gauge (axialRep_mem_detGauges F)
    ((isAxialGauge_congr hW fun b hb ↦ by simp only [GField.gauge, h b hb]).1
      (isAxialGauge_gauge_axialRep F))

variable [NeZero N] [NeZero R] {hG : G.LieInput} {W : Finset (Site S.size)}
  {a₀v a₁v B₃ ρ B₆ : ℝ} {V : Data G S} {F : GField G S.size}

omit [CompactSpace G.carrier] in
/-- The gauge transformation of the background field reads the data on the layers only. -/
theorem backgroundGauge_congr {V₀ V' : Data G S} {U₀ : GField G S.size}
    (h : V.toLayer D = V'.toLayer D) :
    D.backgroundGauge hG W a₀v V₀ U₀ V = D.backgroundGauge hG W a₀v V₀ U₀ V' := by
  rw [backgroundGauge, backgroundGauge, ← layerRows_toLayer, ← layerRows_toLayer, h]

/-- **A minimal configuration near `1` in the axial gauge is a gauged move of `1`** (Core, the proof
of `prop:box-general`(iii)): on the bonds of the support, for a field `F` which is minimal for
regular data `V` near `1`. -/
theorem IsSupportBackgroundBase.gauge_axialRep_apply_eq
    (H : D.MinimiserUniquenessHyp hr W hG a₀v a₁v B₃) (hW : D.HasCollar W)
    (h : D.IsSupportBackgroundBase hG W a₀v 1 1 ρ B₆) (hV : IsRegularData hr D W V a₁v)
    (hB : D.dataRows V 1 ∈ rowPolydisc G (LBond D.toSeqDom) ρ)
    (hV₁ : ∀ c, ‖((V.toLayer D c : GLN) : Mat) - 1‖ < 1)
    (hF : IsMinimal hr D W hG a₀v V (SupportField.restrict W F)) {b : Fin 4 × Site S.size}
    (hb : b ∈ bondsIn W) :
    ((D.axialRep (TransportRule.mean S hr hG) hr F • F) b.1 b.2 : GLN) =
      D.complexAxialMinimiser hG W 1 1 ρ B₆ (V.toLayer D) b.1 b.2 := by
  have h₁ : SupportField.restrict W (1 : GField G S.size) =
      axialMinimiser hr D W hG (TransportRule.mean S hr hG) a₀v a₁v 1 :=
    (axialMinimiser_one H.two_mul_L_le H.containsLayerBlocks H.containsΩOneBonds H.minimalOrbit
      H.a₀v_nonneg H.a₁v_nonneg (TransportRule.mean_transportsOne hr hG)).symm
  rw [complexAxialMinimiser_toLayer H hW h ((isRegularData_one hr D W).mono H.a₁v_nonneg) h₁ hV hB
    (fun c ↦ by
      rw [show ((1 : Data G S).toLayer D c)⁻¹ = 1 from inv_one, mul_one]
      exact hV₁ c) hb,
    H.axialMinimiser_apply_eq_gauge_axialRep (U₀ := F) hV hF (fun _ _ _ ↦ rfl) hb]
  rfl

end DomainSeq

namespace CubeTestParams

variable {C : CubeSystem} {P : CubeTestParams C G} {n : ℕ} {hn : n ≤ C.k}
  {Z Λ : Finset (Site C.size)} {F : GField G C.size}

omit [CompactSpace G.carrier] in
/-- The first domain of the minimal sequence of `Λ` lies in `Λ`. -/
theorem freeSeq_Ω_one_subset : (P.freeSeq n hn Λ).Ω 1 ⊆ Λ := by
  rcases le_or_gt 1 n with h | h
  · rw [minimalSeq_Ω_of_le h]
    exact minimalDomain_subset le_rfl
  · rw [minimalSeq_Ω, minimalΩ_of_lt h]
    exact empty_subset _

/-- The averages of a field in `Λ` are a Borel function of the field. -/
@[fun_prop]
theorem measurable_boxAverageData : Measurable (P.boxAverageData Λ) :=
  (Data.measurable_averages P.hr).data_piecewise measurable_const

/-- The averages of a field in a union `Λ` of cells of `T^{(n)}` read the field in `Λ` only. -/
theorem toLayer_boxAverageData_congr (hΛ : (C.cells n hn).IsUnion Λ) {F' : GField G C.size}
    (h : EqOnBondsIn Λ F F') : (P.boxAverageData Λ F).toLayer (P.freeSeq n hn Λ) =
      (P.boxAverageData Λ F').toLayer (P.freeSeq n hn Λ) := by
  have key (i : ℕ) (hi : i ≤ C.k) (b) (hb : b ∈ (P.freeSeq n hn Λ).layerBonds i hi) :
      P.boxAverageData Λ F i b.1 b.2 = P.boxAverageData Λ F' i b.1 b.2 := by
    by_cases hbΛ : b ∈ C.bondsWithin i hi Λ
    · rw [boxAverageData, boxAverageData, Data.piecewise_apply_of_mem hi hbΛ,
        Data.piecewise_apply_of_mem hi hbΛ]
      exact Data.eqOnBondsUpTo_iff.1 (h.eqOnBondsUpTo_averages P.hr hΛ) i hi
        (le_of_mem_layerBonds_freeSeq hb) b (Scales.mem_bondsWithin_iff_mem_bondsIn.1 hbΛ)
    · rw [boxAverageData, boxAverageData, Data.piecewise_apply_of_notMem hi hbΛ,
        Data.piecewise_apply_of_notMem hi hbΛ]
  exact funext fun c ↦ congrArg Subtype.val
    (key c.scale c.2.1 _ ((P.freeSeq n hn Λ).mem_layerBonds_lbondSite c))

variable [NeZero N]

variable (P n hn Λ) in
/-- **The gauge transformation `u₀` of the box** (Core, `prop:box-background`(iv),
`prop:box-general`(iii)), as a function of the field `F`, a continuation of `U^r_0`: `u₀ = g⁻¹ v`,
where `v` puts `F` in the axial gauge of the mean transports for the minimal sequence of `Λ`, and
`g` is the transformation of the gauged move of `1` by the form `𝔸_0` of `F`.  It is the Core's `u₀`
under the hypotheses of `exists_isBoxGauge`.  The definition uses the mean rule, and
`HasSupportMovedMinimiser.exists_isBoxGaugeAt` applies for every stage rule
`𝔫.𝔱 = TransportRule.ofRetained … t`.  Outside the domain of `g` the factor `g` is `1`. -/
def boxGauge (F : GField G C.size) : GaugeTransform G.carrier C.size :=
  ((P.freeSeq n hn Λ).backgroundGauge P.hG Λ P.a₀v 1 1 (P.boxAverageData Λ F))⁻¹ *
    (P.freeSeq n hn Λ).axialRep (TransportRule.mean C.toScales P.hr P.hG) P.hr F

/-- `u₀` is `1` off `Λ`. -/
theorem boxGauge_eq_one_of_notMem {x : Site C.size} (hx : x ∉ Λ) : P.boxGauge n hn Λ F x = 1 := by
  have h : x ∉ (P.freeSeq n hn Λ).Ω 1 := fun h ↦ hx (freeSeq_Ω_one_subset h)
  rw [boxGauge, GaugeTransform.mul_apply, GaugeTransform.inv_apply,
    DomainSeq.backgroundGauge_eq_one_of_notMem_Ω_one h, DomainSeq.axialRep_eq_one_of_notMem_Ω_one h,
    inv_one, one_mul]

/-- **`u₀` reads the field in `Λ` only**, for a union `Λ` of cells of `T^{(n)}`: so it is a
function of `U^r_0`, whatever the continuation to the torus. -/
theorem boxGauge_congr (hΛ : (C.cells n hn).IsUnion Λ) {F' : GField G C.size}
    (h : EqOnBondsIn Λ F F') : P.boxGauge n hn Λ F = P.boxGauge n hn Λ F' := by
  rw [boxGauge, boxGauge, DomainSeq.axialRep_congr freeSeq_Ω_one_subset h,
    DomainSeq.backgroundGauge_congr (toLayer_boxAverageData_congr hΛ h)]

/-- **`u₀` is a Borel function of the field** (implicit in the Core, `def:box-fluctuation`). -/
@[fun_prop]
theorem measurable_boxGauge : Measurable (P.boxGauge n hn Λ) := by
  refine measurable_pi_iff.2 fun x ↦ ?_
  have h₁ : Measurable fun F ↦ (P.freeSeq n hn Λ).backgroundGauge P.hG Λ P.a₀v 1 1
      (P.boxAverageData Λ F) x :=
    (measurable_pi_apply x).comp
      (DomainSeq.measurable_backgroundGauge.comp measurable_boxAverageData)
  have h₂ : Measurable fun F ↦ (P.freeSeq n hn Λ).axialRep
      (TransportRule.mean C.toScales P.hr P.hG) P.hr F x :=
    (measurable_pi_apply x).comp DomainSeq.measurable_axialRep
  exact h₁.inv.mul h₂

variable (P n hn Λ) in
/-- **`u` is the gauge transformation `u₀` of the box** (Core, `prop:box-background`(iv), and
`lem:admissible-explicit`(iii) for its values on `T^{(n)}`) for the field `F`, a continuation of
`U^r_0`, and the form `𝔸_0` with the numbers `ρ` and `B₆` of the background field. -/
structure IsBoxGauge (F : GField G C.size) (ρ B₆ : ℝ) (u : GaugeTransform G.carrier C.size) :
    Prop where
  /-- `u` is a gauge transformation of the points in `Λ`, continued by `1`. -/
  eq_one_of_notMem : ∀ x ∉ Λ, u x = 1
  /-- `F^u = e^{ia₀𝔸_0}` on the bonds in `Λ`. -/
  gauge_eq : ∀ b ∈ bondsIn Λ, ((u • F) b.1 b.2 : GLN) =
    moveC 1 (((C.spacing 0 : ℝ) : ℂ) • P.boxForm n hn Λ F ρ B₆) b.1 b.2
  /-- At the points of `T^{(n)}` in `Λ`, `u` is the site factor of the move of `1` by `𝔸_0`. -/
  centre_eq : ∀ y, (C.cells n hn).centre y ∈ Λ → (u ((C.cells n hn).centre y) : GLN) =
    (P.freeSeq n hn Λ).siteFactor (P.boxForm n hn Λ F ρ B₆) 1 ((C.cells n hn).centre y)

/-- A box gauge transformation belongs to the field in `Λ` only: it is one for every other
continuation of `U^r_0`. -/
theorem IsBoxGauge.congr {ρ B₆ : ℝ} {u : GaugeTransform G.carrier C.size}
    (hΛ : (C.cells n hn).IsUnion Λ) {F' : GField G C.size} (h : EqOnBondsIn Λ F F')
    (H : P.IsBoxGauge n hn Λ F ρ B₆ u) : P.IsBoxGauge n hn Λ F' ρ B₆ u := by
  have hA : P.boxForm n hn Λ F' ρ B₆ = P.boxForm n hn Λ F ρ B₆ := by
    rw [boxForm, boxForm, toLayer_boxAverageData_congr hΛ h]
  refine ⟨H.eq_one_of_notMem, fun b hb ↦ ?_, fun y hy ↦ ?_⟩
  · rw [hA, ← H.gauge_eq b hb, GaugeTransform.smul_apply, GaugeTransform.smul_apply, h b hb]
  · rw [hA, H.centre_eq y hy]

/-- **At small averages `boxGauge` is the Core's `u₀`** (Core, `prop:box-general`(iii)): there is
`c > 0`, depending on `G` and `L` only, such that this holds for every field `F` in the setting of
the Landau gauge whose averages in `Λ` have logarithms of a norm of at most `c / B₆`. -/
theorem exists_isBoxGauge (hG : G.LieInput) (L : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ {C : CubeSystem}, C.L = L → ∀ (P : CubeTestParams C G) {n : ℕ} {hn : n ≤ C.k}
      {Λ : Finset (Site C.size)} {F : GField G C.size} {ρ B₆ B₃ : ℝ},
      P.IsLandauSetting n hn Λ F ρ B₆ B₃ → 0 ≤ B₆ →
      B₆ * ‖(P.freeSeq n hn Λ).dataRows (P.boxAverageData Λ F) 1‖ ≤ c →
      P.IsBoxGauge n hn Λ F ρ B₆ (P.boxGauge n hn Λ F) := by
  obtain ⟨c, hc, h⟩ := DomainSeq.exists_coe_backgroundGauge_apply_eq hG L
  refine ⟨c, hc, ?_⟩
  intro C hL P n hn Λ F ρ B₆ B₃ H hB₆ hrows
  have hg (x) : ((P.freeSeq n hn Λ).backgroundGauge P.hG Λ P.a₀v 1 1 (P.boxAverageData Λ F) x :
      GLN) = (P.freeSeq n hn Λ).moveGauge (P.boxForm n hn Λ F ρ B₆) 1 x :=
    h hL _ H.uniqueness.two_mul_L_le Λ H.hasCollar _ _ _ 1 1 H.isBase_box 0 le_rfl hc.le
      (one_mem_regularFields le_rfl) hB₆ _ H.dataRows_mem (fun c ↦ by
        rw [show ((1 : Data G C.toScales).toLayer (P.freeSeq n hn Λ) c)⁻¹ = 1 from inv_one, mul_one]
        exact H.norm_sub_one_lt c) hrows x
  refine ⟨fun x hx ↦ boxGauge_eq_one_of_notMem hx, fun b hb ↦ ?_, fun y hy ↦ ?_⟩
  · have e := H.isBase_box.gauge_axialRep_apply_eq H.uniqueness H.hasCollar H.isRegularData
      H.dataRows_mem H.norm_sub_one_lt H.isMinimal hb
    rw [DomainSeq.complexAxialMinimiser, DomainSeq.gaugedMove_eq_gauge, GField.toConfig_one] at e
    rw [boxGauge, mul_smul, GaugeTransform.smul_apply]
    simp only [GaugeTransform.inv_apply, inv_inv, Subgroup.coe_mul, Subgroup.coe_inv, hg]
    rw [e]
    simp only [Config.gauge, boxForm]
    group
  · have hsc := sc_freeSeq_le (P := P) (hn := hn) (Y := Λ) ((C.cells n hn).centre y)
    rw [boxGauge, GaugeTransform.mul_apply, DomainSeq.apply_centre_eq_one_of_mem_detGauges
      (DomainSeq.axialRep_mem_detGauges F) hn y hsc, mul_one, GaugeTransform.inv_apply,
      Subgroup.coe_inv, hg]
    exact inv_eq_of_mul_eq_one_right (DomainSeq.moveGauge_mul_siteFactor _ 1 hn y hsc)

/-- The setting of the Landau gauge depends on the field in `Λ` only. -/
theorem IsLandauSetting.congr {ρ B₆ B₃ : ℝ} (hΛ : (C.cells n hn).IsUnion Λ) {F' : GField G C.size}
    (h : EqOnBondsIn Λ F F') (H : P.IsLandauSetting n hn Λ F ρ B₆ B₃) :
    P.IsLandauSetting n hn Λ F' ρ B₆ B₃ := by
  have hd := toLayer_boxAverageData_congr (P := P) (hn := hn) hΛ h
  have hEq : (P.boxAverageData Λ F').EqOnBondsUpTo n Λ (P.boxAverageData Λ F) :=
    boxAverageData_eqOnBondsUpTo.trans ((h.symm.eqOnBondsUpTo_averages P.hr hΛ).trans
      boxAverageData_eqOnBondsUpTo.symm)
  have hrow : (P.freeSeq n hn Λ).dataRows (P.boxAverageData Λ F') 1 =
      (P.freeSeq n hn Λ).dataRows (P.boxAverageData Λ F) 1 := by
    rw [← DomainSeq.layerRows_toLayer, ← hd, DomainSeq.layerRows_toLayer]
  have hF : SupportField.restrict Λ F' = SupportField.restrict Λ F :=
    funext fun b ↦ (h b.1 b.2).symm
  have htop := P.freeSeq_Ω_succ n hn Λ
  exact {
    uniqueness := H.uniqueness
    hasCollar := H.hasCollar
    isBase_box := H.isBase_box
    isRegularData := (hEq.isRegularData_iff hn hΛ htop).2 H.isRegularData
    isMinimal := hF ▸ (isMinimal_congr (H.uniqueness.containsLayerBlocks.fieldsWithData_congr
      (hEq.eqOnLayers htop)) _).2 H.isMinimal
    dataRows_mem := hrow ▸ H.dataRows_mem
    norm_sub_one_lt := fun c ↦ hd ▸ H.norm_sub_one_lt c }

end CubeTestParams

end CoreLean.WilsonLoop
