module

public import CoreLean.WilsonLoop.Core.BoxBackgroundFamily
public import CoreLean.WilsonLoop.Core.BoxPair
public import CoreLean.WilsonLoop.Core.ComplexAverageGauge
public import CoreLean.WilsonLoop.Core.FreeDataHessian
public import CoreLean.WilsonLoop.Core.TorusDeterminingSet
public import CoreLean.WilsonLoop.Core.TreatedBoxRegion

/-!
# The box at a pair at a gauge field

At a gauge field `U` the four objects of `def:box-pair` of the Core
(`Continuum Limit Drafts/BALABAN_CORE.tex`) are those of the box at `U` (the remark after
`def:box-pair`): `V^r_Λ[U] = V^r_Λ`, `U^r_0[U] = U^r_0`, and there is a gauge transformation `u_0`
of the fine lattice, `1` off `Λ_X`, with the values `u_0[U]` at the points of `T^{(n)}`, such that
`(U^r_0)^{u_0} = e^{ia₀𝔸_0}` on the bonds of `Λ_X` and `V_0[U]` is the averages of `(U^r_0)^{u_0}`
on the bonds of `𝐁_0`.

The argument is that of the Core.  At the data of the base the constraint field vanishes, so that
the gauged move is the base; this is (ii).  The restriction of `U^r_0` to `Λ_X` is minimal for its
own averages, and so is the gauged move of the trivial configuration by `𝔸_0`; they differ by a
gauge transformation `v` which is `1` on the determining set.  With the gauge transformation `g` of
the gauged move, `u_0 = (v g)⁻¹` on `Λ_X`, and at the points of the determining set, to which the
points of `T^{(n)}` in `Λ_X` belong, `g` is the inverse of the site factor
(`lem:admissible-explicit`(iii)).

## Main definitions

* `CoreLean.WilsonLoop.CubeTestParams.IsLandauSetting`: the hypotheses under which a field is in
  `Λ` a gauge transform of `e^{ia₀𝔸}`.
* `CoreLean.WilsonLoop.CubeTestParams.IsBoxPairCentre`: the gauge field `U` and its objects are as
  the Core has them before `def:box-pair`.
* `CoreLean.WilsonLoop.CubeTestParams.boxAverageData`: the averages of a field in `Λ_X`.
* `CoreLean.WilsonLoop.CubeTestParams.boxForm`: the form `𝔸_0` of a field.

## Main statements

* `CoreLean.WilsonLoop.DomainSeq.IsSupportBackgroundBase.exists_gauge_complexAxialMinimiser`: a
  minimal configuration is a transform of the minimiser in the axial gauge.
* `CoreLean.WilsonLoop.DomainSeq.IsSupportBackgroundBase.exists_landauGauge_one`: a minimal
  configuration near `1` is a transform of `e^{ia₀𝔸}`.
* `CoreLean.WilsonLoop.CubeTestParams.IsLandauSetting.exists_gauge`: the gauge transformation.
* `CoreLean.WilsonLoop.CubeTestParams.boxPairBackground_of_rows_eq`: `V^r_Λ[𝐔]` is the background
  of the box at every real field `e^{iB'}V` in the polydisc, not at `V` only.
* `CoreLean.WilsonLoop.CubeTestParams.boxPairRows_of_eq_expU`: `B'` is the exponent of the outer
  field, for complex `B'` too.
* `CoreLean.WilsonLoop.CubeTestParams.IsBoxPairCentre.boxPairBackground_eq`, `boxPairConfig_eq`,
  `boxPairForm_eq`, `exists_boxGauge`, `boxPairReference_eq`: the four objects at `U`.

## Implementation notes

`IsBoxPairCentre` collects what the Core knows of the box at a regular gauge field: the critical
orbit and the background of `prop:box-general`, the function `B(B')` of `prop:free-data`(iii), the
background fields of `thm:background-field` on the supports `X` and `Λ_X`, and that the restriction
of `U^r_0` to `Λ_X` is minimal for its averages (`lem:two-minimisers`(i)).  That these hold for
small plaquettes of the outer field is a part of `prop:box-pair`.

## References

* Core, `def:box-pair` and the remark after it, `prop:box-general`(iii), `lem:admissible-explicit`,
  `eq:gauged-move`, `eq:site-factors`.
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open GaugeGroup AverageHolo RetainedVariational PairConcrete RetainedGauge SequenceAverages
  SequenceIndex

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

namespace DomainSeq

variable {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R] {D : DomainSeq S e he R}

/-- An element of `𝒢_𝐁` is `1` at the points of `T^{(n)}` whose scale is at most `n`. -/
theorem apply_centre_eq_one_of_mem_detGauges {G : GaugeGroup N}
    {v : GaugeTransform G.carrier S.size} (hv : v ∈ D.detGauges G) {n : ℕ} (hn : n ≤ S.k)
    (y : (S.cells n hn).Idx) (hy : D.toDomSeq.sc ((S.cells n hn).centre y) ≤ n) :
    v ((S.cells n hn).centre y) = 1 := by
  rw [← D.centre_bptSite_determiningBlockOfFine hn y hy]
  exact mem_detGauges.1 hv _ _ _ (D.mem_layer.2 (D.centre_bptSite_mem _))

variable [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {hG : G.LieInput}
  {W : Finset (Site S.size)} {a₀v a₁v B₃ : ℝ} {V₀ V : Data G S} {U₀ : GField G S.size} {ρ B₆ : ℝ}
  {r : ℝ} {hr : G.IsLogRadius r}

/-- **A minimal configuration in the Landau gauge about the base** (Core, the proof of
`prop:box-general`(iii)): a minimal configuration `U` on `W` for the regular data `V` is the
transform of the minimiser in the axial gauge about `U₀`, the gauged move of `U₀`, by a gauge
transformation which is `1` on the determining set. -/
theorem IsSupportBackgroundBase.exists_gauge_complexAxialMinimiser
    (H : D.MinimiserUniquenessHyp hr W hG a₀v a₁v B₃) (hW : D.HasCollar W)
    (h : D.IsSupportBackgroundBase hG W a₀v V₀ U₀ ρ B₆) (hV : IsRegularData hr D W V a₁v)
    (hB : D.dataRows V V₀ ∈ rowPolydisc G (LBond D.toSeqDom) ρ)
    (hVV₀ : ∀ c, ‖((V.toLayer D c * (V₀.toLayer D c)⁻¹ : GLN) : Mat) - 1‖ < 1)
    {U : SupportField G W} (hU : IsMinimal hr D W hG a₀v V U) :
    ∃ v ∈ D.detGauges G, ∀ b (hb : b ∈ bondsIn W), (U ⟨b, hb⟩ : GLN) =
      ((D.complexAxialMinimiser hG W V₀ U₀ ρ B₆ (V.toLayer D)).gauge
        fun x ↦ (v x : GLN)) b.1 b.2 := by
  obtain ⟨U₁, hmin, hU₁, -⟩ :=
    h.exists_isMinimal_complexAxialMinimiser hr H.two_mul_L_le H.a₀v_nonneg H.a₀v_le hW hB hVV₀
  obtain ⟨v, hv, hUv⟩ := DomainSeq.mem_orbit_detGauges_iff.1
    (H.minimalOrbit.isMinimal_orbit V a₁v H.a₁v_nonneg le_rfl hV U₁ U hmin hU)
  refine ⟨v, hv, fun b hb ↦ ?_⟩
  rw [hUv, Config.gauge, ← hU₁ b hb]
  rfl

/-- **A minimal configuration near `1` in the Landau gauge** (Core, the proof of
`prop:box-general`(iii)): a minimal configuration on `W` for regular data `V` near `1` is taken to
`e^{ia₀𝔸}` on the bonds of `W` by the gauge transformation `(v g)⁻¹`, where `𝔸` is `ℋ` at the
trivial pair and at the logarithms of the data, `g` the gauge transformation of the gauged move of
`1` by `𝔸`, and `v` is `1` on the determining set. -/
theorem IsSupportBackgroundBase.exists_landauGauge_one
    (H : D.MinimiserUniquenessHyp hr W hG a₀v a₁v B₃) (hW : D.HasCollar W)
    (h : D.IsSupportBackgroundBase hG W a₀v 1 1 ρ B₆) (hV : IsRegularData hr D W V a₁v)
    (hB : D.dataRows V 1 ∈ rowPolydisc G (LBond D.toSeqDom) ρ)
    (hV₁ : ∀ c, ‖((V.toLayer D c : GLN) : Mat) - 1‖ < 1) {F : GField G S.size}
    (hF : IsMinimal hr D W hG a₀v V (SupportField.restrict W F)) :
    ∃ v ∈ D.detGauges G, ∀ b ∈ bondsIn W, F.toConfig.gauge (fun x ↦
      ((v x : GLN) * D.moveGauge (D.complexAxialForm hG W 1 1 ρ B₆ (V.toLayer D)) 1 x)⁻¹) b.1 b.2 =
        moveC 1 (((S.spacing 0 : ℝ) : ℂ) • D.complexAxialForm hG W 1 1 ρ B₆ (V.toLayer D))
          b.1 b.2 := by
  obtain ⟨v, hv, hU⟩ := h.exists_gauge_complexAxialMinimiser H hW hV hB (fun c ↦ by
    rw [show ((1 : Data G S).toLayer D c)⁻¹ = 1 from inv_one, mul_one]
    exact hV₁ c) hF
  refine ⟨v, hv, fun b hb ↦ ?_⟩
  have e := hU b hb
  rw [complexAxialMinimiser, gaugedMove_eq_gauge, GField.toConfig_one] at e
  replace e : (F b.1 b.2 : GLN) = _ := e
  simp only [Config.gauge, GField.toConfig]
  rw [e]
  simp only [Config.gauge]
  group

end DomainSeq

namespace CubeSystem.IsFreeDataRegion

variable {C : CubeSystem} {n : ℕ} {hn : n ≤ C.k} {Z Λ : Finset (Site C.size)}

/-- The bonds of `T^{(n)}` with an end in the box `Λ` lie in `Z`. -/
theorem bondsMeeting_subset_bondsWithin (h : C.IsFreeDataRegion n hn Z Λ) :
    C.bondsMeeting n hn Λ ⊆ C.bondsWithin n hn Z :=
  Scales.bondsMeeting_subset_bondsWithin hn h.subset h.distGE
    (Nat.le_mul_of_pos_left _ (pow_pos C.L_pos _))

/-- The two blocks of a bond of a scale `i ≤ n` in the box lie in the box. -/
theorem bondCells_subset (h : C.IsFreeDataRegion n hn Z Λ) {i : ℕ} (hi : i ≤ C.k) (hin : i ≤ n)
    {b : Fin 4 × Site (C.cellNum i)} (hb : b ∈ C.bondsWithin i hi Λ) : C.bondCells hi b ⊆ Λ :=
  C.bondCells_subset hi (h.isUnion_box.of_dvd ((Scales.cells_side_dvd_cells hi hn hin).trans
    (C.cells_side_dvd_pi hn))) (Scales.mem_bondsWithin.1 hb).1 (Scales.mem_bondsWithin.1 hb).2

/-- **The bonds of `T^{(n)}` with an end in the box lie in the top layer** (Core,
`def:minimal-sequence`, `prop:free-data`): both ends of such a bond lie in `Z` and in the last
domain `Ω_n` of the minimal sequence of `Z`. -/
theorem bondsMeeting_subset_inter_freeSeq_Ω {G : GaugeGroup N}
    (h : C.IsFreeDataRegion n hn Z Λ) (P : CubeTestParams C G)
    (hL : 28 ≤ C.L) (hMc : P.eMc ≤ C.eM₂) (hM₁ : P.M₁ ≤ C.L ^ P.eMc) :
    C.bondsMeeting n hn Λ ⊆ C.bondsWithin n hn (Z ∩ (P.freeSeq n hn Z).Ω n) := by
  have hΩ := h.siteNbhd_subset_freeSeq_Ω P hL hMc hM₁
  have hself {x : Site C.size} (hx : x ∈ Λ) : x ∈ siteNbhd Λ (C.L ^ n) :=
    mem_siteNbhd.2 ⟨x, hx, (Blocks.dinf_self x).trans_le (Nat.zero_le _)⟩
  intro b hb
  obtain ⟨h₁, h₂⟩ := Scales.mem_bondsWithin.1 (h.bondsMeeting_subset_bondsWithin hb)
  have hd := (C.cells n hn).dinf_centre_add_unit_le b.2 b.1
  refine Scales.mem_bondsWithin.2 ⟨mem_inter.2 ⟨h₁, hΩ ?_⟩, mem_inter.2 ⟨h₂, hΩ ?_⟩⟩ <;>
    rcases Scales.mem_bondsMeeting.1 hb with hb | hb
  · exact hself hb
  · exact mem_siteNbhd.2 ⟨_, hb, hd⟩
  · exact mem_siteNbhd.2 ⟨_, hb, (Blocks.dinf_comm _ _).trans_le hd⟩
  · exact hself hb

end CubeSystem.IsFreeDataRegion

namespace CubeTestParams

variable {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem} {P : CubeTestParams C G}
  {𝔱 : TransportRule G C.toScales} {n : ℕ} {hn : n ≤ C.k} {Z Λ : Finset (Site C.size)} {s : ℝ}
  {h : LatticeSymm (C.cellNum n)} {z : BoxPairCentre C n G}

omit [CompactSpace G.carrier] in
/-- **The rows of a small move of `V` on the outer bonds are its exponent** (Core, before
`def:box-pair`): at `W = e^{iB'}V` on the bonds of `T^{(n)}` in `Z` with no end in `Λ`, for `B'`
with values in `𝔤^c` and `‖B'‖_∞ < log 2`. -/
theorem boxPairRows_of_eq_expU {W : Config N (C.cellNum n)}
    {B' : C.outerBonds n hn Z Λ → lieCSubmodule P.hG} (hB' : ∀ c, ‖(B' c : Mat)‖ < Real.log 2)
    (hW : ∀ c : C.outerBonds n hn Z Λ, W c.1.1 c.1.2 =
      expU (Complex.I • (B' c : Mat)) * z.outer c.1.1 c.1.2) :
    P.boxPairRows n hn Z Λ z W = B' := by
  funext c
  have e : bondRows W z.outer.toConfig c = (B' c : Mat) :=
    layerRows_eq_of_eq_expU_mul (hB' c) (hW c)
  rw [boxPairRows, e]
  exact Subtype.ext (RetainedSmallField.lieCProj_coe P.hG (B' c).2)

omit [CompactSpace G.carrier] in
/-- The rows of a real variation of `V` on the outer bonds are the variation. -/
theorem boxPairRows_vary {B' : C.outerBonds n hn Z Λ → G.lie}
    (hB' : ∀ c, ‖(B' c : Mat)‖ < Real.log 2) :
    P.boxPairRows n hn Z Λ z (GField.vary _ B' 1 z.outer).toConfig =
      fun c ↦ ⟨B' c, lie_subset_lieC (B' c).2⟩ :=
  boxPairRows_of_eq_expU hB' fun c ↦ by
    rw [GField.toConfig, GField.vary_of_mem _ _ _ c.2]
    refine Units.ext ?_
    simp

/-- **At a real outer field near `V` the field before the gauge transformation is the critical
field** (Core, `def:box-pair`(i), `prop:free-data`(iii)). -/
theorem exists_boxPairField_eq
    (hf : ∃ Bf, P.IsFreeDataFamily 𝔱 n hn Z Λ s z.outer z.outer z.outerRadius z.outerBound Bf)
    {B' : C.outerBonds n hn Z Λ → G.lie} (hB' : ∀ c, ‖(B' c : Mat)‖ ≤ z.outerRadius)
    (hrows : P.boxPairRows n hn Z Λ z (GField.vary _ B' 1 z.outer).toConfig =
      fun c ↦ ⟨B' c, lie_subset_lieC (B' c).2⟩) :
    ∃ B : C.bondsMeeting n hn Λ → G.lie,
      (∀ c, (B c : Mat) = P.freeDataFamily 𝔱 n hn Z Λ s z.outer z.outer z.outerRadius z.outerBound
        (fun c ↦ ⟨B' c, lie_subset_lieC (B' c).2⟩) c) ∧
      GField.vary _ B 1 (GField.vary _ B' 1 z.outer) ∈
        P.freeCriticalSet 𝔱 n hn Z Λ s (GField.vary _ B' 1 z.outer) ∧
      P.boxPairField 𝔱 n hn Z Λ s z (GField.vary _ B' 1 z.outer).toConfig =
        (GField.vary _ B 1 (GField.vary _ B' 1 z.outer)).toConfig := by
  obtain ⟨B, hB, hmem⟩ := (isFreeDataFamily_freeDataFamily hf).mem_freeCriticalSet B' hB'
  refine ⟨B, hB, hmem, ?_⟩
  set Y := GField.vary _ B 1 (GField.vary _ B' 1 z.outer) with hY
  funext μ x
  by_cases hb : (μ, x) ∈ C.bondsMeeting n hn Λ
  · have hb' : (μ, x) ∉ C.outerBonds n hn Z Λ :=
      disjoint_right.1 (Scales.disjoint_outerBonds_bondsMeeting Z Λ) hb
    have hYb : (Y μ x : GLN) = expU (Complex.I • (B ⟨(μ, x), hb⟩ : Mat)) * z.outer μ x := by
      rw [hY, GField.vary_of_mem _ _ _ hb, GField.vary_of_notMem _ _ _ hb']
      refine Units.ext ?_
      simp
    rw [boxPairField, dite_eq_left hb, hrows, GField.toConfig, hYb, hB]
  · rw [boxPairField, dite_eq_right hb, GField.toConfig, GField.toConfig, hY,
      GField.vary_of_notMem _ _ _ hb]

/-- **At a real outer field near `V` the background of the box at a pair is the background of the
box** (Core, `def:box-pair`(i), `prop:free-data`(iii)): for `B'` with values in `𝔤` in the polydisc,
the background at `e^{iB'}V` is `V^r_Λ` for this outer field.  The hypothesis `hrows` holds for
`‖B'‖_∞ < log 2` (`boxPairRows_vary`). -/
theorem boxPairBackground_of_rows_eq (hR : C.IsFreeDataRegion n hn Z Λ)
    (hf : ∃ Bf, P.IsFreeDataFamily 𝔱 n hn Z Λ s z.outer z.outer z.outerRadius z.outerBound Bf)
    {B' : C.outerBonds n hn Z Λ → G.lie} (hB' : ∀ c, ‖(B' c : Mat)‖ ≤ z.outerRadius)
    (hO : P.HasFreeCriticalOrbit 𝔱 n hn Z Λ s (GField.vary _ B' 1 z.outer))
    (hrows : P.boxPairRows n hn Z Λ z (GField.vary _ B' 1 z.outer).toConfig =
      fun c ↦ ⟨B' c, lie_subset_lieC (B' c).2⟩) :
    P.boxPairBackground 𝔱 n hn Z Λ s h z (GField.vary _ B' 1 z.outer).toConfig =
      (P.boxBackground 𝔱 n hn Z Λ s h (GField.vary _ B' 1 z.outer)).toConfig := by
  obtain ⟨B, -, hmem, hfield⟩ := exists_boxPairField_eq hf hB' hrows
  set Y := GField.vary _ B 1 (GField.vary _ B' 1 z.outer) with hY
  obtain ⟨x₀, ℓv, hℓ, hbox⟩ := hR.exists_pointsIn_eq_box
  let F := gaugeTreeForestOfEqBox h hℓ hbox
  have hbg : P.boxBackground 𝔱 n hn Z Λ s h (GField.vary _ B' 1 z.outer) = F.transform Y • Y := by
    refine boxBackground_eq_of_mem (hO.hasBoxBackground_of_isFreeDataRegion hR h)
      ⟨?_, fun b hb ↦ F.smul_transform_apply_eq_one Y hb⟩
    obtain ⟨W', hW'⟩ := hO
    rw [hW'] at hmem ⊢
    obtain ⟨u, hu, hu'⟩ := Scales.mem_boxOrbit_iff.1 hmem
    exact Scales.mem_boxOrbit_iff.2 ⟨F.transform Y * u,
      mul_mem (F.transform_mem_trivialOff Y) hu, by rw [mul_smul, hu']⟩
  rw [boxPairBackground, hfield, hbg, GField.toConfig_smul]
  exact congrArg (· • Y.toConfig) ((forestGauge_eq F Y.toConfig).trans
    (F.transform_map G.carrier.subtype Y))

/-- **`V^r_Λ[U]` is the background `V^r_Λ` of the box** (Core, the remark after `def:box-pair`). -/
theorem boxPairBackground_outer (hR : C.IsFreeDataRegion n hn Z Λ)
    (hf : ∃ Bf, P.IsFreeDataFamily 𝔱 n hn Z Λ s z.outer z.outer z.outerRadius z.outerBound Bf)
    (hε : 0 ≤ z.outerRadius) (hO : P.HasFreeCriticalOrbit 𝔱 n hn Z Λ s z.outer) :
    P.boxPairBackground 𝔱 n hn Z Λ s h z z.outer.toConfig =
      (P.boxBackground 𝔱 n hn Z Λ s h z.outer).toConfig := by
  have h₀ : GField.vary (C.outerBonds n hn Z Λ) (fun _ ↦ (⟨0, G.zero_mem_lie⟩ : G.lie)) 1 z.outer =
      z.outer := vary_const_zero _ _
  have h₁ := boxPairBackground_of_rows_eq (h := h) (B' := fun _ ↦ ⟨0, G.zero_mem_lie⟩) hR hf
    (fun _ ↦ by simpa using hε) (h₀.symm ▸ hO) (boxPairRows_vary fun _ ↦ by
      simpa using Real.log_pos one_lt_two)
  rwa [h₀] at h₁

omit [CompactSpace G.carrier] in
/-- The scales of the minimal sequence of the order `n` are at most `n`. -/
theorem sc_freeSeq_le {Y : Finset (Site C.size)} (x : Site C.size) :
    (P.freeSeq n hn Y).toDomSeq.sc x ≤ n :=
  DomainSeq.le_of_mem_Ω (P.freeSeq_Ω_succ n hn Y)
    (((P.freeSeq n hn Y).toDomSeq.mem_iff _ _).2 le_rfl)

omit [CompactSpace G.carrier] in
/-- The minimal sequence of the order `n` has no layers above `n`. -/
theorem le_of_mem_layerBonds_freeSeq {Y : Finset (Site C.size)} {j : ℕ}
    {hj : j ≤ C.k} {b : Fin 4 × Site (C.cellNum j)}
    (hb : b ∈ (P.freeSeq n hn Y).layerBonds j hj) : j ≤ n :=
  ((DomainSeq.mem_layerBonds _).1 hb).1.elim (DomainSeq.le_of_mem_Ω (P.freeSeq_Ω_succ n hn Y))
    (DomainSeq.le_of_mem_Ω (P.freeSeq_Ω_succ n hn Y))

variable (P Λ) in
/-- **The averages of a field on the bonds in `Λ`** (Core, `prop:box-general`(iii)), as data of the
minimal sequence of `Λ`, trivial off `Λ`. -/
def boxAverageData (F : GField G C.size) : Data G C.toScales :=
  Data.piecewise (fun i hi ↦ C.bondsWithin i hi Λ) (Data.averages P.hr F) 1

variable [NeZero N]

variable (P n hn Λ) in
/-- **The form `𝔸_0` of a field `F`** (Core, `prop:box-general`(iii)): the function `ℋ` of the
minimal sequence of `Λ` of the order `n` at the trivial pair and at the logarithms of the averages
of `F`, on the polydisc of radius `ρ` with the bound `B₆`. -/
def boxForm (F : GField G C.size) (ρ B₆ : ℝ) : Form1 N C.size :=
  (P.freeSeq n hn Λ).complexAxialForm P.hG Λ 1 1 ρ B₆
    ((P.boxAverageData Λ F).toLayer (P.freeSeq n hn Λ))

variable (P n hn Λ) in
/-- **The setting of the Landau gauge on the box** (Core, the proof of `prop:box-general`(iii)): the
restriction to `Λ` of the field `F` (a continuation of `U^r_0`) is minimal for its averages, these
are regular and near `1`, and the trivial configuration is a base of the background field on the
support `Λ`, on the polydisc of radius `ρ` with the bound `B₆`.  `B₃` is the constant of
`thm:minimiser` on `Λ`. -/
structure IsLandauSetting (F : GField G C.size) (ρ B₆ B₃ : ℝ) : Prop where
  /-- `thm:minimiser` on the support `Λ_X`. -/
  uniqueness : (P.freeSeq n hn Λ).MinimiserUniquenessHyp P.hr Λ P.hG P.a₀v P.a₁v B₃
  /-- `Λ_X` is a support of its minimal sequence. -/
  hasCollar : (P.freeSeq n hn Λ).HasCollar Λ
  /-- The trivial configuration is a base of the background field on `Λ_X`. -/
  isBase_box : (P.freeSeq n hn Λ).IsSupportBackgroundBase P.hG Λ P.a₀v 1 1 ρ B₆
  /-- The averages of `U^r_0` in `Λ_X` are regular data. -/
  isRegularData : IsRegularData P.hr (P.freeSeq n hn Λ) Λ (P.boxAverageData Λ F) P.a₁v
  /-- `U^r_0` is minimal on `Λ_X` for its averages (`lem:two-minimisers`(i)). -/
  isMinimal : IsMinimal P.hr (P.freeSeq n hn Λ) Λ P.hG P.a₀v (P.boxAverageData Λ F)
    (SupportField.restrict Λ F)
  /-- The logarithms of the averages lie in the polydisc of the background field on `Λ_X`. -/
  dataRows_mem : (P.freeSeq n hn Λ).dataRows (P.boxAverageData Λ F) 1 ∈
    rowPolydisc G (LBond (P.freeSeq n hn Λ).toSeqDom) ρ
  /-- They are the logarithms of the series about `1`. -/
  norm_sub_one_lt : ∀ c,
    ‖(((P.boxAverageData Λ F).toLayer (P.freeSeq n hn Λ) c : GLN) : Mat) - 1‖ < 1

/-- **A field in the setting of the Landau gauge is in `Λ` a gauge transform of `e^{ia₀𝔸_0}`**
(Core, `prop:box-general`(iii)): there is a gauge transformation `u` of the fine lattice, `1` off
`Λ`, which takes `F` to `e^{ia₀𝔸_0}` on the bonds in `Λ`, and whose values at the points of
`T^{(n)}` in `Λ` are the site factors of the move of `1` by `𝔸_0` (`lem:admissible-explicit`(iii)).
It has values in `G` if the gauge transformation of this gauged move has. -/
theorem IsLandauSetting.exists_gauge {F : GField G C.size} {ρ B₆ B₃ : ℝ}
    (H : P.IsLandauSetting n hn Λ F ρ B₆ B₃) :
    ∃ u : Site C.size → GLN, (∀ x ∉ Λ, u x = 1) ∧
      (∀ y, u ((C.cells n hn).centre y) = if (C.cells n hn).centre y ∈ Λ then
        (P.freeSeq n hn Λ).siteFactor (P.boxForm n hn Λ F ρ B₆) 1 ((C.cells n hn).centre y)
          else 1) ∧
      (∀ b ∈ bondsIn Λ, F.toConfig.gauge u b.1 b.2 =
        moveC 1 (((C.spacing 0 : ℝ) : ℂ) • P.boxForm n hn Λ F ρ B₆) b.1 b.2) ∧
      ((∀ x ∈ Λ, (P.freeSeq n hn Λ).moveGauge (P.boxForm n hn Λ F ρ B₆) 1 x ∈ G.carrier) →
        ∀ x, u x ∈ G.carrier) := by
  classical
  obtain ⟨v, hv, hU⟩ := H.isBase_box.exists_landauGauge_one H.uniqueness H.hasCollar
    H.isRegularData H.dataRows_mem H.norm_sub_one_lt H.isMinimal
  set A := P.boxForm n hn Λ F ρ B₆ with hA
  set g := (P.freeSeq n hn Λ).moveGauge A 1 with hg
  refine ⟨fun x ↦ if x ∈ Λ then ((v x : GLN) * g x)⁻¹ else 1, fun x hx ↦ ite_eq_right hx,
    ?_, ?_, ?_⟩
  · intro y
    dsimp only
    split_ifs with hy
    · have hsc := sc_freeSeq_le (P := P) (hn := hn) (Y := Λ) ((C.cells n hn).centre y)
      rw [DomainSeq.apply_centre_eq_one_of_mem_detGauges hv hn y hsc, OneMemClass.coe_one, one_mul]
      exact inv_eq_of_mul_eq_one_right (DomainSeq.moveGauge_mul_siteFactor A 1 hn y hsc)
    · rfl
  · intro b hb
    obtain ⟨h₁, h₂⟩ := mem_bondsIn.1 hb
    simp only [Config.gauge, h₁, h₂, ↓reduceIte]
    exact hU b hb
  · intro hG' x
    dsimp only
    split_ifs with hx
    · exact inv_mem (mul_mem (v x).2 (hG' x hx))
    · exact one_mem _

variable (P 𝔱 n hn Z Λ s h z) in
/-- **The gauge field at the centre of the box at a pair** (Core, before `def:box-pair`): the fields
of `z` are those of a gauge field `U` with `M^n(U) = V` for which the box has its background
(`prop:box-general`), with the background fields of the minimal sequences of `X` and of `Λ_X` at
hand.  `B₃` is the constant of `thm:minimiser` on `Λ_X`. -/
structure IsBoxPairCentre (B₃ : ℝ) : Prop extends
    P.IsLandauSetting n hn Λ z.field z.boxRadius z.bound B₃ where
  /-- `X` and `Λ_X` are regions of `prop:free-data`. -/
  isFreeDataRegion : C.IsFreeDataRegion n hn Z Λ
  /-- A relation of `def:parameters`. -/
  twentyEight_le_L : 28 ≤ C.L
  /-- `M_c ≤ M₂` (`def:parameters`). -/
  eMc_le : P.eMc ≤ C.eM₂
  /-- `M₁ ≤ M_c` (`def:parameters`). -/
  M₁_le : P.M₁ ≤ C.L ^ P.eMc
  outerRadius_nonneg : 0 ≤ z.outerRadius
  /-- The function `B(B')` of `prop:free-data`(iii) exists at `V` with the extension `V^e = V`. -/
  exists_isFreeDataFamily :
    ∃ Bf, P.IsFreeDataFamily 𝔱 n hn Z Λ s z.outer z.outer z.outerRadius z.outerBound Bf
  /-- The critical orbit of the outer field exists (`prop:box-general`). -/
  hasFreeCriticalOrbit : P.HasFreeCriticalOrbit 𝔱 n hn Z Λ s z.outer
  /-- `U_{n,X}` is defined at `V^r_Λ`. -/
  isFreeDefined : P.IsFreeDefined 𝔱 n hn Z (P.boxBackground 𝔱 n hn Z Λ s h z.outer)
  /-- The field `z.field` continues `U^r_0`. -/
  restrict_field : SupportField.restrict Z z.field = P.boxMinimiser 𝔱 n hn Z Λ s h z.outer
  /-- `U^r_0` is a base of the background field on the support `X` (`thm:background-field`). -/
  isBase : (P.freeSeq n hn Z).IsSupportBackgroundBase P.hG Z P.a₀v
    (cubeData C P.hr n hn (P.boxBackground 𝔱 n hn Z Λ s h z.outer)) z.field z.radius z.bound
  /-- The averages of `U^r_0` in `Λ_X` are the holomorphic ones (`lem:average-domain`(ii)). -/
  complexAverage_field : ∀ i hi, i ≤ n → ∀ b ∈ C.bondsWithin i hi Λ,
    C.complexAverage i hi z.field.toConfig b.1 b.2 =
      (fieldAverage C.toScales P.hr i hi z.field b.1 b.2 : GLN)

namespace IsBoxPairCentre

variable {B₃ : ℝ}

/-- **`V^r_Λ[U]` is the background `V^r_Λ` of the box** (Core, the remark after `def:box-pair`). -/
theorem boxPairBackground_eq (H : P.IsBoxPairCentre 𝔱 n hn Z Λ s h z B₃) :
    P.boxPairBackground 𝔱 n hn Z Λ s h z z.outer.toConfig =
      (P.boxBackground 𝔱 n hn Z Λ s h z.outer).toConfig :=
  boxPairBackground_outer H.isFreeDataRegion H.exists_isFreeDataFamily H.outerRadius_nonneg
    H.hasFreeCriticalOrbit

/-- **`U^r_0[U]` is the configuration `U^r_0`** (Core, the remark after `def:box-pair`). -/
theorem boxPairConfig_eq (H : P.IsBoxPairCentre 𝔱 n hn Z Λ s h z B₃) :
    P.boxPairConfig 𝔱 n hn Z Λ s h z z.outer.toConfig = z.field.toConfig := by
  rw [boxPairConfig, H.boxPairBackground_eq]
  refine (congrArg _ ?_).trans (DomainSeq.complexAxialMinimiser_base H.isBase)
  rw [← ComplexData.toLayer_toComplex, ComplexData.toLayer_eq_toLayer_iff]
  intro j hj b hb
  by_cases hbZ : b ∈ C.bondsWithin j hj Z
  · have hjn : j ≤ n := le_of_mem_layerBonds_freeSeq hb
    rw [ComplexData.piecewise_apply_of_mem hj hbZ, ← toComplex_cubeData_apply P.hr C hn _ hjn]
  · rw [ComplexData.piecewise_apply_of_notMem hj hbZ]

/-- **`𝔸_0[U]` is the form `𝔸_0` of `U^r_0`** (Core, the remark after `def:box-pair`,
`prop:box-general`(iii)). -/
theorem boxPairForm_eq (H : P.IsBoxPairCentre 𝔱 n hn Z Λ s h z B₃) :
    P.boxPairForm 𝔱 n hn Z Λ s h z z.outer.toConfig =
      P.boxForm n hn Λ z.field z.boxRadius z.bound := by
  rw [boxPairForm, H.boxPairConfig_eq]
  refine congrArg _ ?_
  rw [← ComplexData.toLayer_toComplex, ComplexData.toLayer_eq_toLayer_iff]
  intro j hj b hb
  rw [boxAverageData, Data.toComplex_piecewise]
  by_cases hbΛ : b ∈ C.bondsWithin j hj Λ
  · rw [ComplexData.piecewise_apply_of_mem hj hbΛ, ComplexData.piecewise_apply_of_mem hj hbΛ,
      Scales.complexAverages_of_le _ hj, H.complexAverage_field j hj
        (le_of_mem_layerBonds_freeSeq hb) b hbΛ, Data.toComplex_apply,
      Data.averages_apply_of_le _ _ hj]
  · rw [ComplexData.piecewise_apply_of_notMem hj hbΛ,
      ComplexData.piecewise_apply_of_notMem hj hbΛ]
    rfl

/-- **The gauge transformation `u_0`** (Core, `prop:box-general`(iii) and the remark after
`def:box-pair`): there is a gauge transformation of the fine lattice, `1` off `Λ_X`, which takes
`U^r_0` to `e^{ia₀𝔸_0}` on the bonds in `Λ_X`, and whose values at the points of `T^{(n)}` are
`u_0[U]`.  It has values in `G` if the gauge transformation of the gauged move of `1` by `𝔸_0`
has. -/
theorem exists_boxGauge (H : P.IsBoxPairCentre 𝔱 n hn Z Λ s h z B₃) :
    ∃ u : Site C.size → GLN, (∀ x ∉ Λ, u x = 1) ∧
      (∀ y, u ((C.cells n hn).centre y) =
        P.boxPairGauge 𝔱 n hn Z Λ s h z z.outer.toConfig y) ∧
      (∀ b ∈ bondsIn Λ, z.field.toConfig.gauge u b.1 b.2 =
        moveC 1 (((C.spacing 0 : ℝ) : ℂ) • P.boxForm n hn Λ z.field z.boxRadius z.bound)
          b.1 b.2) ∧
      ((∀ x ∈ Λ, (P.freeSeq n hn Λ).moveGauge
        (P.boxForm n hn Λ z.field z.boxRadius z.bound) 1 x ∈ G.carrier) →
        ∀ x, u x ∈ G.carrier) := by
  rw [boxPairGauge, H.boxPairForm_eq]
  exact H.toIsLandauSetting.exists_gauge

/-- **The averages of the order `n` of `U^r_0` are `V^r_Λ`** on the bonds with an end in `Λ_X`
(Core, `def:box-background`(iii), `def:cube-minimiser`: these bonds are bonds of the top layer). -/
theorem fieldAverage_field_eq (H : P.IsBoxPairCentre 𝔱 n hn Z Λ s h z B₃)
    {b : Fin 4 × Site (C.cellNum n)} (hb : b ∈ C.bondsMeeting n hn Λ) :
    fieldAverage C.toScales P.hr n hn z.field b.1 b.2 =
      P.boxBackground 𝔱 n hn Z Λ s h z.outer b.1 b.2 := by
  have hbZ := H.isFreeDataRegion.bondsMeeting_subset_inter_freeSeq_Ω P H.twentyEight_le_L
    H.eMc_le H.M₁_le hb
  obtain ⟨h₁, h₂⟩ := Scales.mem_bondsWithin.1 hbZ
  have hU := (freeMinimiser_spec H.isFreeDefined).1.1.2
  have hr : P.freeMinimiser 𝔱 n hn Z (P.boxBackground 𝔱 n hn Z Λ s h z.outer) =
      SupportField.restrict Z z.field := H.restrict_field.symm
  rw [hr] at hU
  rw [← fieldAverage_extend_eq_of_mem_fieldsWithData (P.freeSeq_Ω_succ n hn Z) hU h₁ h₂]
  have hcell : C.bondCells hn b ⊆ Z := C.bondCells_subset hn
    (H.isFreeDataRegion.isUnion.of_dvd (C.cells_side_dvd_r hn)) (mem_inter.1 h₁).1
      (mem_inter.1 h₂).1
  refine fieldAverage_apply_congr_of_bondCells _ _ hn b fun μ x hx hx' ↦ ?_
  exact (SupportField.extend_of_mem _ (SupportField.restrict Z z.field)
    (mem_bondsIn.2 ⟨hcell hx, hcell hx'⟩)).symm

/-- **`V_0[U]` is the averages of the transform of `U^r_0` by `u_0`** (Core, the remark after
`def:box-pair`), for a gauge transformation `u` as in `exists_boxGauge`: on the bonds of the scale
`n` with an end in `Λ_X`, and on those of a lower scale in `Λ_X`. -/
theorem boxPairReference_eq (H : P.IsBoxPairCentre 𝔱 n hn Z Λ s h z B₃) {u : Site C.size → GLN}
    (hu : ∀ y, u ((C.cells n hn).centre y) =
      P.boxPairGauge 𝔱 n hn Z Λ s h z z.outer.toConfig y)
    (hu' : ∀ b ∈ bondsIn Λ, z.field.toConfig.gauge u b.1 b.2 =
      moveC 1 (((C.spacing 0 : ℝ) : ℂ) • P.boxForm n hn Λ z.field z.boxRadius z.bound) b.1 b.2)
    {i : ℕ} (hi : i ≤ C.k) {b : Fin 4 × Site (C.cellNum i)} (hin : i ≤ n)
    (hb : b ∈ C.bondsMeeting i hi Λ) (hb' : i < n → b ∈ C.bondsWithin i hi Λ) :
    P.boxPairReference 𝔱 n hn Z Λ s h z z.outer.toConfig i b.1 b.2 =
      u ((C.cells i hi).centre b.2) * (fieldAverage C.toScales P.hr i hi z.field b.1 b.2 : GLN) *
        (u ((C.cells i hi).centre (b.2 + unit _ b.1)))⁻¹ := by
  obtain rfl | hin := hin.eq_or_lt
  · rw [boxPairReference, Function.update_self, H.boxPairBackground_eq, GaugeTransform.smul_apply,
      H.fieldAverage_field_eq hb]
    exact congr_arg₂ (fun v w : GLN ↦ v * _ * w⁻¹) (hu b.2).symm (hu (b.2 + unit _ b.1)).symm
  · have hbΛ := hb' hin
    have hcell := H.isFreeDataRegion.bondCells_subset hi hin.le hbΛ
    rw [boxPairReference, Function.update_of_ne hin.ne, Scales.complexAverages_of_le _ hi,
      ← H.complexAverage_field i hi hin.le b hbΛ, H.boxPairForm_eq]
    refine (Scales.complexAverage_congr fun c hc ↦ (hu' c (bondsIn_mono hcell hc)).symm).trans ?_
    rw [Scales.complexAverage_gauge]
    rfl

end IsBoxPairCentre

end CubeTestParams

end CoreLean.WilsonLoop
