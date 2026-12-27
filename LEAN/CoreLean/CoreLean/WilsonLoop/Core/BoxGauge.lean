module

public import CoreLean.WilsonLoop.Core.BackgroundGauge
public import CoreLean.WilsonLoop.Core.BoxLandauGauge
public import CoreLean.WilsonLoop.Core.BoxPairLabel
public import CoreLean.WilsonLoop.Core.BoxPairCentreExists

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
* `HasSupportMovedMinimiser.exists_isBoxGaugeAt`: so it is at the data of `prop:box-background`(iv).
* `CubeTestParams.IsBoxPairCentre.boxPairReference_eq_averages_boxGauge`: then the averages of
  `(U^r_0)^{u₀}` are the reference field `V_0[U]` of the box at a pair, at the gauge field `U`.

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

/-! ### The box at a pair -/

namespace IsBoxPairCentre

variable {𝔱 : TransportRule G C.toScales} {s : ℝ} {h : LatticeSymm (C.cellNum n)}
  {z : BoxPairCentre C n G} {B₃ : ℝ} {u : GaugeTransform G.carrier C.size}

/-- The values of `u₀` at the points of `T^{(n)}` are those of the gauge transformation `u_0[U]` of
the box at a pair, at the gauge field `U` (Core, `def:box-pair`(iii) and the remark after it). -/
theorem coe_apply_centre_eq_boxPairGauge (H : P.IsBoxPairCentre 𝔱 n hn Z Λ s h z B₃)
    (hu : P.IsBoxGauge n hn Λ z.field z.boxRadius z.bound u) (y : Site (C.cellNum n)) :
    (u ((C.cells n hn).centre y) : GLN) = P.boxPairGauge 𝔱 n hn Z Λ s h z z.outer.toConfig y := by
  rw [boxPairGauge, H.boxPairForm_eq, GaugeTransform.ofFun_apply]
  split_ifs with hy
  · exact hu.centre_eq y hy
  · rw [hu.eq_one_of_notMem _ hy]
    rfl

/-- **`V_0[U]` is the averages of `(U^r_0)^{u₀}` with `u₀ = boxGauge`** (Core, the remark after
`def:box-pair`, `def:box-fluctuation`(i)), for every continuation `F` of `U^r_0`, where `boxGauge`
is the Core's `u₀` (`exists_isBoxGauge`): on the bonds of the scale `n` with an end in `Λ_X`, and
on those of a lower scale in `Λ_X`. -/
theorem boxPairReference_eq_averages_boxGauge (H : P.IsBoxPairCentre 𝔱 n hn Z Λ s h z B₃)
    (hu : P.IsBoxGauge n hn Λ z.field z.boxRadius z.bound (P.boxGauge n hn Λ z.field))
    {F : GField G C.size} (hF : SupportField.restrict Z F = P.boxMinimiser 𝔱 n hn Z Λ s h z.outer)
    {i : ℕ} (hi : i ≤ C.k) {b : Fin 4 × Site (C.cellNum i)} (hin : i ≤ n)
    (hb : b ∈ C.bondsMeeting i hi Λ) (hb' : i < n → b ∈ C.bondsWithin i hi Λ) :
    P.boxPairReference 𝔱 n hn Z Λ s h z z.outer.toConfig i b.1 b.2 =
      (Data.averages P.hr (F.gauge ⇑(P.boxGauge n hn Λ F)) i b.1 b.2 : GLN) := by
  have hFz : EqOnBondsIn Λ z.field F := fun e he ↦
    congrFun (H.restrict_field.trans hF.symm) ⟨e, bondsIn_mono H.isFreeDataRegion.subset he⟩
  rw [← boxGauge_congr (H.isFreeDataRegion.isUnion_box.of_dvd (C.cells_side_dvd_pi hn)) hFz]
  exact H.boxPairReference_eq_averages (H.coe_apply_centre_eq_boxPairGauge hu) hu.gauge_eq hF hi hin
    hb hb'

end IsBoxPairCentre

end CubeTestParams

/-- **At the data of `prop:box-background`(iv) `boxGauge` is the Core's `u₀`** (Core,
`prop:box-general`(iii), `prop:box-background`(iv)): let `K` be numbers of `thm:minimiser`, `Kd`
numbers of `thm:background-field`, `M_c ≥ L R₂ M₁`, `c₉`, `B₈` numbers of `prop:free-data` and
`c₁₀`, `C₁₄` numbers of `prop:box-general`.  There is `0 < c₁₀' ≤ c₁₀` such that for every small and
old component `X` of a label, every `ε > 0` with `M^{16} ε ≤ 5 c₁₀'` and `M^5 R_n ε ≤ 5 c₁₀'`
(`eq:box-smallness` for `ε = 5ε_n`), every field `V` whose plaquettes in `X` are at most `ε`, and
every continuation `F` of `U^r_0`, the gauge transformation `boxGauge` of `F` is `1` off `Λ_X`,
takes `F` to `e^{ia₀𝔸_0}` on the bonds in `Λ_X`, and is the site factor at the points of `T^{(n)}`
in `Λ_X` (`CubeTestParams.IsBoxGauge`). -/
theorem HasSupportMovedMinimiser.exists_isBoxGaugeAt [NeZero N] {r : ℝ} {hr : G.IsLogRadius r}
    {hG : G.LieInput} {L : ℕ} (hL28 : 28 ≤ L) {K : MinimiserConstants G r L}
    (hK : K.IsMinimalOrbit hr hG) (Pn : PropagatorNumbers L K.R₂) {Kd : BackgroundFieldNumbers}
    (hS : HasSupportMovedMinimiser K hr hG Kd) {eMc : ℕ} (hMc : L * K.R₂ * K.M₁ ≤ L ^ eMc)
    {c₉ B₈ c₁₀ C₁₄ : ℝ} (hc : K.IsFreeDataConstants hr hG eMc c₉ B₈)
    (hb : K.IsBoxGeneralConstants hr hG eMc c₉ B₈ c₁₀ C₁₄)
    (hl : K.IsBoxLandauConstants hr hG Kd eMc c₉ c₁₀ C₁₄) :
    ∃ c₁₀' : ℝ, 0 < c₁₀' ∧ c₁₀' ≤ c₁₀ ∧ ∀ (C : CubeSystem) (𝔫 : StageNumbers C G),
      𝔫.UsesMinimiserConstants K hr hG eMc → eMc ≤ C.eM₂ →
      ∀ t : RetainedGauge.TransportRule, 𝔫.𝔱 = TransportRule.ofRetained C.toScales hr hG t →
      ∀ (n : ℕ) (ℓ : Label C n) (P : ROperationParams) (X : Finset (C.pi n ℓ.ord_le).Idx),
      ℓ.IsSmallOld P.toOperationParams X →
      ∀ ε : ℝ, 0 < ε → (C.M : ℝ) ^ 16 * ε ≤ 5 * c₁₀' → (C.M : ℝ) ^ 5 * C.R n * ε ≤ 5 * c₁₀' →
      ∀ V : GField G (C.cellNum n),
      C.PlaqSmallOn n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X) ε V →
      ∀ (R : SignedPerm (Fin 4)) (F : GField G C.size),
      SupportField.restrict ((C.pi n ℓ.ord_le).unionSites X) F =
        ℓ.boxMinimiserAt P X 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) V →
      𝔫.cubeTest.IsBoxGauge n ℓ.ord_le (ℓ.treatedBox P.toOperationParams X) F
        (Kd.trivialRadius K.a₁v) Kd.B₆
        (𝔫.cubeTest.boxGauge n ℓ.ord_le (ℓ.treatedBox P.toOperationParams X) F) := by
  obtain ⟨c, hc₀, H⟩ := CubeTestParams.exists_isBoxGauge (G := G) hG L
  obtain ⟨a, ha, ha', Hz⟩ := hS.exists_isBoxPairCentreAt hL28 hK Pn hMc hc hb
  have hr₀ := hr.pos
  have hB₆ := Kd.B₆_nonneg
  set D := max C₁₄ 1 with hD
  have hD₁ : 1 ≤ D := le_max_right _ _
  set b := min (r / D) (c / (2 * (Kd.B₆ + 1) * D)) with hb'
  refine ⟨min a b, by positivity, (min_le_left _ _).trans ha', ?_⟩
  intro C 𝔫 h𝔫 hM₂ t ht n ℓ P X hX ε hε h16 h5 V hV R F hF
  have hM : (1 : ℝ) ≤ C.M := by exact_mod_cast (Nat.one_le_iff_ne_zero.2 (pow_pos C.L_pos _).ne')
  have h16a := h16.trans (mul_le_mul_of_nonneg_left (min_le_left a b) (by norm_num))
  have h5a := h5.trans (mul_le_mul_of_nonneg_left (min_le_left a b) (by norm_num))
  have hz := (Hz C 𝔫 h𝔫 hM₂ t ht n ℓ P X hX ε hε h16a h5a V hV R).1
  -- the averages are at most `ϑ = D M⁷ ε / 5` from `1`
  set ϑ := D * ((C.M : ℝ) ^ 7 * ε) / 5 with hϑ
  have h7 : (C.M : ℝ) ^ 7 * ε ≤ 5 * b :=
    ((mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hM (by norm_num)) hε.le).trans h16).trans
      (mul_le_mul_of_nonneg_left (min_le_right a b) (by norm_num))
  have hϑ₀ : 0 ≤ ϑ := by positivity
  have hϑb : ϑ ≤ D * b := by rw [hϑ]; nlinarith
  have hb₁ : D * b ≤ r := by
    have := (le_div_iff₀ (by positivity)).1 (min_le_left (r / D) (c / (2 * (Kd.B₆ + 1) * D)))
    linarith
  have hb₂ : b * (2 * (Kd.B₆ + 1) * D) ≤ c :=
    (le_div_iff₀ (by positivity)).1 (min_le_right (r / D) (c / (2 * (Kd.B₆ + 1) * D)))
  have hF' := hF
  rw [Label.boxMinimiserAt, h𝔫.cubeTest_eq, ht] at hF'
  have hav (i) (hi : i ≤ C.k) (hin : i ≤ n) (e)
      (he : e ∈ C.bondsWithin i hi (ℓ.treatedBox P.toOperationParams X)) :
      ‖((fieldAverage C.toScales hr i hi F e.1 e.2 : GLN) : Mat) - 1‖ ≤ ϑ := by
    refine ((hl C h𝔫.L_eq h𝔫.eMc_le_mT hM₂ t n ℓ P.toOperationParams X hX ε hε
      (h16a.trans (by linarith)) (h5a.trans (by linarith)) V hV R.perm
      (fun μ ↦ decide (R.sign μ = 1)) F hF').norm_fieldAverage_sub_one_le i hi hin e he).trans ?_
    rw [hϑ, mul_assoc]
    gcongr
    exact le_max_left _ _
  have hΛ : (C.cells n ℓ.ord_le).IsUnion (ℓ.treatedBox P.toOperationParams X) :=
    hX.isFreeDataRegion.isUnion_box.of_dvd (C.cells_side_dvd_pi _)
  refine H h𝔫.L_eq _ (hz.toIsLandauSetting.congr hΛ fun e he ↦ ?_) hB₆ ?_
  · exact congrFun (hz.restrict_field.trans hF.symm) ⟨e, bondsIn_mono hX.isFreeDataRegion.subset he⟩
  · rw [h𝔫.cubeTest_eq]
    refine (mul_le_mul_of_nonneg_left ((pi_norm_le_iff_of_nonneg (by positivity)).2
      (CubeTestParams.norm_dataRows_boxAverageData_le
        (P := K.cubeTestParams hr hG C eMc h𝔫.eMc_le_mT) hϑ₀ (hϑb.trans hb₁) hav)) hB₆).trans ?_
    nlinarith

end CoreLean.WilsonLoop
