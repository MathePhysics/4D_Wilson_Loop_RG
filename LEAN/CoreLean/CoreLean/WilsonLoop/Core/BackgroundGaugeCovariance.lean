module

public import CoreLean.WilsonLoop.Core.BackgroundGauge
public import CoreLean.WilsonLoop.Core.LandauTrivialFieldAd

/-!
# The gauge transformation of the background field under a constant gauge transformation

At the trivial base `V₀ = 1`, `U₀ = 1` the background field and the gauge transformation of its
gauged move are covariant under the constant gauge transformations `c ∈ G` (Core, proof of
`prop:cube-gauge`(iii): `𝓗(𝔟_{Ad_cB}) = Ad_c𝓗(𝔟_B)` and `w_{Ad_cB} = cw_Bc⁻¹`; upstream's
`movedForm_Ad` and `movedTransformation_Ad` for its charts).  Here this is shown on a support `W`
for the background field `DomainSeq.supportBackgroundField` on its closed polydisc of real rows, for
`DomainSeq.backgroundGauge` at all data, and for the transformation to the axial gauge.

Near `0` the conjugate of a Landau critical field is a Landau critical field of the conjugate rows,
and there is only one.  The identities extend to the polydisc along the rays, by analyticity.

## Main statements

* `CoreLean.RetainedVariational.eventually_landauCriticalFieldOn_AdF1`: near `0`, `Ad_c` carries
  the Landau critical fields with a Dirichlet domain to those of the conjugate rows.
* `CoreLean.RetainedVariational.eventually_principalAdmissibleTransformation_AdF1`: near `0`, the
  transformation of the gauged move of `1` by `Ad_c A` is the conjugate of that by `A`.
* `CoreLean.WilsonLoop.DomainSeq.IsSupportBackgroundBase.supportBackgroundField_AdRowsCLE`,
  `IsChartedBackgroundBase.moveGauge_AdRowsCLE`: the two covariances on the polydisc.
* `CoreLean.WilsonLoop.DomainSeq.AdRowsCLE_mem_chartedRows_iff`: the domain of `rowsGauge` is
  invariant under `Ad_c`.
* `CoreLean.WilsonLoop.DomainSeq.backgroundGauge_conj_apply`: the gauge transformation of the
  background field at conjugate data is the conjugate one, also where it has its junk value.
* `CoreLean.WilsonLoop.DomainSeq.axialRep_gauge`: the transformation to the axial gauge, for a gauge
  transformation which is constant along the chains.

## References

* Core, `prop:cube-gauge` (the proof of (iii)), `thm:background-field`(ii), (iii),
  `lem:problem-covariance`, `lem:axial-representative`.
-/

@[expose] public section

open Set Filter

open scoped Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean.RetainedVariational

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators RetainedGauge WalkLocal
  PairConcrete BlockFormDirichlet SFBounds RetainedSmallField RelativeAverage AverageHolo
  RetainedAdmissiblePair MultiscaleAverages

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {hG : G.LieInput} {S : SeqDom}
  {c : (Matrix (Fin N) (Fin N) ℂ)ˣ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-! ### The Landau critical fields on a support near `0` -/

omit [NeZero N] in
/-- `Ad_c` preserves the norm of the rows, for `c ∈ G`. -/
theorem norm_AdRowsCLE {ι : Type*} [Fintype ι] (hc : c ∈ G.carrier) (B : ι → Mat) :
    ‖AdRowsCLE c B‖ = ‖B‖ := by
  simp only [Pi.norm_def, AdRowsCLE_apply]
  congr 2
  funext d
  exact NNReal.eq (SmallPlaquettes.norm_Ad_unitary G hc _)

omit [NeZero N] in
/-- The polydisc of the real rows is invariant under `Ad_c`, `c ∈ G`. -/
theorem AdRowsCLE_mem_rowPolydisc_iff {ι : Type*} [Fintype ι] (hc : c ∈ G.carrier) {B : ι → Mat}
    {r : ℝ} : AdRowsCLE c B ∈ rowPolydisc G ι r ↔ B ∈ rowPolydisc G ι r :=
  and_congr (forall_congr' fun d ↦ ⟨fun h ↦ by
    simpa only [AdRowsCLE_apply, Ad_inv_Ad] using GaugeGroup.Ad_mem_lie (G.carrier.inv_mem hc) h,
    GaugeGroup.Ad_mem_lie hc⟩) (by rw [norm_AdRowsCLE hc])

/-- The norm of `eq:background-bounds` at the trivial configuration is invariant under `Ad_c`,
`c ∈ G`. -/
theorem backgroundFieldNorm_AdF1 (hc : c ∈ G.carrier) (A : Form1 N (SequenceAverages.N0 S)) :
    backgroundFieldNorm (S := S) oneC (AdF1 (fun _ ↦ c) A) =
      backgroundFieldNorm (S := S) oneC A := by
  have h₁ : Ds2 (aC S) (oneC : Config N (SequenceAverages.N0 S))
      (D1 (aC S) oneC (AdF1 (fun _ ↦ c) A)) =
      AdF1 (fun _ ↦ c) (Ds2 (aC S) oneC (D1 (aC S) oneC A)) := by
    rw [← Ds2_gauge, ← D1_gauge, oneC_gauge_const]
  have h₂ (i) : Lap (aC S) (oneC : Config N (SequenceAverages.N0 S)) (AdF1 (fun _ ↦ c) A i) =
      AdF0 (fun _ ↦ c) (Lap (aC S) oneC (A i)) := by
    have h := Lap_gauge (a := aC S) (oneC : Config N (SequenceAverages.N0 S)) (fun _ ↦ c) (A i)
    rwa [oneC_gauge_const] at h
  have e₁ : landauValueNorm (S := S) (fun _ ↦ 1) (-3) (Ds2 (aC S) oneC
      (D1 (aC S) oneC (AdF1 (fun _ ↦ c) A))) =
      landauValueNorm (S := S) (fun _ ↦ 1) (-3) (Ds2 (aC S) oneC (D1 (aC S) oneC A)) :=
    landauValueNorm_congr_norm _ _ fun i x ↦ by
      rw [h₁]
      exact SmallPlaquettes.norm_Ad_unitary G hc _
  have e₂ : landauValueNorm (S := S) (fun _ ↦ 1) (-3)
      (fun i ↦ Lap (aC S) oneC (AdF1 (fun _ ↦ c) A i)) =
      landauValueNorm (S := S) (fun _ ↦ 1) (-3) (fun i ↦ Lap (aC S) oneC (A i)) :=
    landauValueNorm_congr_norm _ _ fun i x ↦ by
      rw [h₂]
      exact SmallPlaquettes.norm_Ad_unitary G hc _
  rw [backgroundFieldNorm, backgroundFieldNorm, landauFieldNorm_AdF1 S hc, e₁, e₂]

/-- The projection onto the forms on the bonds of a set commutes with `Ad_c`, for `c ∈ G`. -/
theorem piF1_AdF1_of_mem_carrier {n : ℕ} {Ω : Set (Site n)} (hc : c ∈ G.carrier)
    (A : Form1 N n) : piF1 hG Ω (AdF1 (fun _ ↦ c) A) = AdF1 (fun _ ↦ c) (piF1 hG Ω A) := by
  funext μ x
  by_cases hx : x ∈ bondsOf Ω μ
  · simp only [piF1, LinearMap.coe_mk, AddHom.coe_mk, AdF1, indicator_of_mem hx]
    exact proj_Ad_of_mem hG hc _
  · simp [piF1, AdF1, hx, Ad]

/-- `Ad_c` preserves the properties of the background field on the complex polydisc
(`eq:background-bounds`) at the trivial configuration, for `c ∈ G`. -/
theorem LandauBoundOn.AdF1 {ΩD : Set (Tor (ellT S.L S.mT))} {B₆ : ℝ} {B : LBond S → Mat}
    {A : Form1 N (SequenceAverages.N0 S)} (hc : c ∈ G.carrier)
    (h : LandauBoundOn S hG ΩD oneC B₆ B A) :
    LandauBoundOn S hG ΩD oneC B₆ (AdRowsCLE c B) (_root_.CoreLean.AdF1 (fun _ ↦ c) A) where
  piF1_eq := by rw [piF1_AdF1_of_mem_carrier hc, h.piF1_eq]
  inLandauGauge := inLandauGauge_AdF1 hc h.inLandauGauge
  backgroundFieldNorm_le := by
    rw [backgroundFieldNorm_AdF1 hc, norm_AdRowsCLE hc]
    exact h.backgroundFieldNorm_le

/-- **Near `(0, 0)`, `Ad_c` carries the Landau critical fields of the rows `Y` with a Dirichlet
domain to those of the rows `Ad_c Y`** at the trivial base (Core, proof of `prop:cube-gauge`(iii),
`lem:problem-covariance`, on a support), for `c ∈ G`; on the torus this is
`eventually_landauCriticalField_AdF1`. -/
theorem eventually_landauCriticalFieldOn_AdF1 (hGc : IsClosed G.mats)
    (hn : ∀ l, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l) (hRM : 2 * S.L ≤ S.R * S.L ^ S.mM)
    {ΩD : Set (Tor (ellT S.L S.mT))} (hW : SupportCollar S (S.ef ⁻¹' ΩD))
    (hc : c ∈ G.carrier) :
    ∀ᶠ p in 𝓝 (0 : LBond S → Mat) ×ˢ 𝓝 (0 : Form1 N (SequenceAverages.N0 S)),
      LandauCriticalFieldOn S hG ΩD 1 oneC p.1 p.2 →
        LandauCriticalFieldOn S hG ΩD 1 oneC (AdRowsCLE c p.1) (AdF1 (fun _ ↦ c) p.2) := by
  filter_upwards [(backgroundConstraint_Ad_germ S (fun _ ↦ rfl) (G.unitary c hc)).prod_mk
    ((eventually_qGood1_moveC_smul hG hGc hn).and
      (linearisingConstraint_AdF1_germ S hn ΩD (Ad_le_two_of_mem hc)))] with p ⟨hB, hA, hX⟩ h
  refine ⟨by rw [piF1_AdF1_of_mem_carrier hc, h.piF1_eq],
    fun μ x ↦ GaugeGroup.Ad_mem_lie hc (h.mem_lie μ x), inLandauGauge_AdF1 hc h.inLandauGauge,
    ?_, ?_⟩
  · rw [moveC_oneC_smul_AdF1]
    refine (retained_support_critical_iff S hG _ hW hRM _).1
      (CriticalField.gauge_of_qGood1_of_mem_carrier ?_ (hA h.mem_lie) fun _ ↦ hc)
    exact (retained_support_critical_iff S hG _ hW hRM _).2 h.supportedCriticalField
  · rw [hX, h.constraint_eq, AdRowsCLE_apply]
    exact (congrArg (retainedLayerRestrictL ΩD) hB).symm

/-- **Near `0`, the transformation of the gauged move of `1` by `Ad_c A` is the conjugate by `c` of
that by `A`** (Core, proof of `prop:cube-gauge`(iii); `lem:admissible-explicit`), for `c ∈ G` and
the forms `A` with values in `𝔤^c`: upstream's admissible pair at the trivial configuration is
covariant (`AdmissiblePairAt.covariant`). -/
theorem eventually_principalAdmissibleTransformation_AdF1 (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hL : 11 ≤ S.L) (hRM : 2 * S.L ≤ S.R * S.L ^ S.mM) (hc : c ∈ G.carrier) :
    ∀ᶠ A in 𝓝 (0 : Form1 N (SequenceAverages.N0 S)), (∀ μ x, A μ x ∈ G.lieC) → ∀ x,
      principalAdmissibleTransformation S .mean oneC (moveC oneC (aC S • AdF1 (fun _ ↦ c) A)) x =
        c * principalAdmissibleTransformation S .mean oneC (moveC oneC (aC S • A)) x * c⁻¹ := by
  obtain ⟨c₄, _, cS, C₁, C₂, -, -, hpos, -, -, -, -, -, h⟩ :=
    retained_admissible_pair G hGc (hS S) (one_le_hS S S.three_le_L)
  have hcS : 0 < cS := hpos
  have hPair := h S rfl hL (by exact_mod_cast hRM)
  obtain ⟨K, hK, hKx⟩ := exists_spacing_bound S
  filter_upwards [Metric.ball_mem_nhds 0 (show 0 < cS / 4 / K by positivity)] with A hA hAl x
  rw [mem_ball_zero_iff] at hA
  have hPairAt (H : Form1 N (SequenceAverages.N0 S)) (hHl : ∀ μ x, H μ x ∈ G.lieC)
      (hHn : ∀ μ x, ‖H μ x‖ ≤ ‖A‖) : AdmissiblePairAt G S oneC 0 H c₄ C₁ C₂ :=
    (hPair oneC 0 H 0 le_rfl (by rw [mul_zero]; positivity)
      (fun _ _ ↦ G.carrier.one_mem)
      (fun j _ μ ν x _ _ ↦ by rw [plaq_oneC]; simp [hs, hs2, ntr])
      (fun μ x ↦ ⟨(GaugeGroup.mem_lieCSubmodule hG).1 (Submodule.zero_mem _), hHl μ x⟩)
      (fun μ x ↦ ⟨by simp only [Pi.zero_apply, norm_zero, mul_zero]; positivity,
        (mul_le_mul (hKx x) (hHn μ x) (norm_nonneg _) hK.le).trans
          ((lt_div_iff₀' hK).1 hA).le⟩)).1
  have hle (μ x) : ‖A μ x‖ ≤ ‖A‖ := (norm_le_pi_norm (A μ) x).trans (norm_le_pi_norm A μ)
  have h₁ := hPairAt A hAl hle
  have h₂ := hPairAt (AdF1 (fun _ ↦ c) A) (fun μ x ↦ GaugeGroup.Ad_mem_lieC_of_mem hc (hAl μ x))
    fun μ x ↦ (SmallPlaquettes.norm_Ad_unitary G hc _).le.trans (hle μ x)
  have hmove : moveC (oneC : Config N (SequenceAverages.N0 S))
      (aC S • (0 : Form1 N (SequenceAverages.N0 S))) = oneC := by
    funext μ x; simp [moveC, oneC]
  have e₁ := h₂.principal x
  have e₂ := h₁.principal x
  have e₃ := (h₁.covariant (fun _ ↦ c) fun _ ↦ hc).2 x
  simp only [hmove] at e₁ e₂
  rw [oneC_gauge_const, show gaugeForm S (fun _ ↦ c) (0 : Form1 N (SequenceAverages.N0 S)) = 0 by
    funext μ y; simp [gaugeForm, Ad]] at e₃
  rw [e₁, e₂]
  exact e₃

omit [NeZero N] in
/-- **Two holomorphic functions which agree at the real rows near `0` agree on the real polydisc**:
the identity theorem on the segments from `0`. -/
theorem eqOn_rowPolydisc_of_eventually {ι F : Type*} [Fintype ι] [NormedAddCommGroup F]
    [NormedSpace ℂ F] {f g : (ι → Mat) → F} {r : ℝ}
    (hf : AnalyticOnNhd ℂ f (rowPolydisc G ι r)) (hg : AnalyticOnNhd ℂ g (rowPolydisc G ι r))
    (h : ∀ᶠ B in 𝓝 0, (∀ d, B d ∈ G.lie) → f B = g B) :
    EqOn f g (rowPolydisc G ι r) := by
  intro B hB
  have hl (t : ℝ) (d) : (t • B) d ∈ G.lie := by simpa using G.smul_mem_lie (hB.1 d) t
  have hmem : ∀ t ∈ Icc (0 : ℝ) 1, t • B ∈ rowPolydisc G ι r := fun t ht ↦
    ⟨hl t, (norm_smul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _)
      (by rw [Real.norm_of_nonneg ht.1]; exact ht.2)).trans hB.2)⟩
  have ha {f : (ι → Mat) → F} (hf : AnalyticOnNhd ℂ f (rowPolydisc G ι r)) :
      AnalyticOnNhd ℝ (fun t : ℝ ↦ f (t • B)) (Icc 0 1) := fun t ht ↦
    ((hf _ (hmem t ht)).restrictScalars (𝕜 := ℝ)).comp_of_eq
      ((analyticAt_id).smul analyticAt_const) rfl
  have h0 : ∀ᶠ t : ℝ in 𝓝 0, f (t • B) = g (t • B) := by
    have : Tendsto (fun t : ℝ ↦ t • B) (𝓝 0) (𝓝 0) := by
      simpa using (continuous_id.smul continuous_const).tendsto (0 : ℝ) (f := fun t : ℝ ↦ t • B)
    filter_upwards [this.eventually h] with t ht using ht (hl t)
  simpa using (ha hf).eqOn_of_preconnected_of_eventuallyEq (ha hg) isPreconnected_Icc
    (left_mem_Icc.2 zero_le_one) h0 (right_mem_Icc.2 zero_le_one)

end CoreLean.RetainedVariational

/-! ### A constant gauge transformation of the data -/

namespace CoreLean.WilsonLoop.DomainSeq

open Lattices RetainedVariational SequenceIndex PairConcrete RetainedGauge WalkLocal
  RetainedSmallField RelativeAverage

variable {N : ℕ} {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

variable [NeZero N] {G : GaugeGroup N} {D : DomainSeq S e he R} {hG : G.LieInput}
  {W : Finset (Site S.size)} {a₀v ρ B₆ : ℝ} {V₀ : Data G S} {U₀ : GField G S.size}
  {B : LBond D.toSeqDom → Matrix (Fin N) (Fin N) ℂ} {c : (Matrix (Fin N) (Fin N) ℂ)ˣ}

/-- **The domain of `rowsGauge` is invariant under `Ad_c`**, for `c ∈ G`: a charted base has a
condition on the norm of the rows only. -/
theorem AdRowsCLE_mem_chartedRows_iff (hc : c ∈ G.carrier) :
    AdRowsCLE c B ∈ D.chartedRows hG W a₀v V₀ U₀ ↔ B ∈ D.chartedRows hG W a₀v V₀ U₀ :=
  exists₂_congr fun _ _ ↦ and_congr_right fun _ ↦ AdRowsCLE_mem_rowPolydisc_iff hc

omit [NeZero N] in
/-- The trivial field read on the sites of the sequence is upstream's trivial configuration. -/
theorem cast_toConfig_one : (1 : GField G S.size).toConfig.cast D.size_eq_N0 = oneC := by
  rw [GField.toConfig_one]
  exact funext₂ fun _ _ ↦ Config.cast_apply ..

/-- The background field is continuous at the rows `0`, where it vanishes. -/
theorem IsSupportBackgroundBase.tendsto_supportBackgroundField_zero
    (h : D.IsSupportBackgroundBase hG W a₀v V₀ U₀ ρ B₆) (hρ : 0 ≤ ρ) :
    Tendsto (D.supportBackgroundField hG W V₀ U₀ ρ B₆) (𝓝 0) (𝓝 0) := by
  have hf := h.isLandauFamilyOn_supportBackgroundField
  have := (hf.analyticOnNhd 0 (zero_mem_rowPolydiscC hρ)).continuousAt.tendsto
  rwa [hf.map_zero hρ] at this

/-- **The background field at the trivial base commutes with the constant gauge transformations**
(Core, proof of `prop:cube-gauge`(iii): `𝓗(𝔟_{Ad_cB}) = Ad_c𝓗(𝔟_B)`), for `c ∈ G`, on the whole
polydisc of real rows and on a support. -/
theorem IsSupportBackgroundBase.supportBackgroundField_AdRowsCLE [CompactSpace G.carrier]
    (h : D.IsSupportBackgroundBase hG W a₀v 1 1 ρ B₆) (hW : D.HasCollar W)
    (hRM : 2 * S.L ≤ R * S.L ^ e) (hmT : 2 ≤ S.mT) (hc : c ∈ G.carrier)
    (hB : B ∈ rowPolydisc G (LBond D.toSeqDom) ρ) :
    D.supportBackgroundField hG W 1 1 ρ B₆ (AdRowsCLE c B) =
      AdF1 (fun _ ↦ c) (D.supportBackgroundField hG W 1 1 ρ B₆ B) := by
  have hρ : 0 ≤ ρ := (norm_nonneg B).trans hB.2
  have hf := h.isLandauFamilyOn_supportBackgroundField
  have hu := h.isLandauUniqueOn
  have hf0 := hf.map_zero hρ
  have hcrit := eventually_landauCriticalFieldOn_AdF1 (hG := hG) (S := D.toSeqDom)
    (ΩD := S.toTorus W) G.isClosed_mats
    (WalkLocal.nn_ge_of D.toSeqDom S.three_le_L hmT) hRM
    (by rw [D.ef_preimage_toTorus]; exact D.supportCollar_iff.2 hW) hc
  rw [cast_toConfig_one] at hf hu
  rcases hρ.eq_or_lt with rfl | hρ
  · obtain rfl : B = 0 := norm_le_zero_iff.1 hB.2
    rw [map_zero, hf0]
    funext μ x
    simp [AdF1, Ad]
  have hgerm : ∀ᶠ B in 𝓝 0, (∀ d, B d ∈ G.lie) →
      D.supportBackgroundField hG W 1 1 ρ B₆ (AdRowsCLE c B) =
        AdFormsCL c (D.supportBackgroundField hG W 1 1 ρ B₆ B) := by
    filter_upwards [(tendsto_id.prodMk
      (h.tendsto_supportBackgroundField_zero hρ.le)).eventually hcrit,
      Metric.closedBall_mem_nhds 0 hρ] with B hB hBρ hBl
    have hBr : B ∈ rowPolydisc G (LBond D.toSeqDom) ρ := ⟨hBl, mem_closedBall_zero_iff.1 hBρ⟩
    have hBr' := (AdRowsCLE_mem_rowPolydisc_iff hc).2 hBr
    rw [AdFormsCL_apply]
    exact hu _ hBr'
      ⟨hf.complex _ (rowPolydisc_subset_rowPolydiscC hBr'), hf.real _ hBr'⟩
      ⟨(hf.complex _ (rowPolydisc_subset_rowPolydiscC hBr)).AdF1 hc,
        hB (hf.real _ hBr)⟩
  refine (eqOn_rowPolydisc_of_eventually (f := fun B ↦ D.supportBackgroundField hG W 1 1 ρ B₆
    (AdRowsCLE c B)) (g := fun B ↦ AdFormsCL c (D.supportBackgroundField hG W 1 1 ρ B₆ B))
    (fun B hB ↦ ?_) (fun B hB ↦ ?_) hgerm hB).trans (AdFormsCL_apply c _)
  · exact (hf.analyticOnNhd _ (rowPolydisc_subset_rowPolydiscC
      ((AdRowsCLE_mem_rowPolydisc_iff hc).2 hB))).comp_of_eq
        ((AdRowsCLE c).analyticAt B) rfl
  · exact ((AdFormsCL c).analyticAt _).comp_of_eq
      (hf.analyticOnNhd _ (rowPolydisc_subset_rowPolydiscC hB)) rfl

/-- **The transformation of the gauged move of `1` at conjugate rows is the conjugate one** (Core,
proof of `prop:cube-gauge`(iii): `w_{Ad_cB} = cw_Bc⁻¹`), for `c ∈ G`, on the polydisc of a charted
base. -/
theorem IsChartedBackgroundBase.moveGauge_AdRowsCLE [CompactSpace G.carrier]
    (h : D.IsChartedBackgroundBase hG W a₀v 1 1 ρ B₆) (hW : D.HasCollar W)
    (hRM : 2 * S.L ≤ R * S.L ^ e) (hL : 11 ≤ S.L) (hmT : 2 ≤ S.mT) (hc : c ∈ G.carrier)
    (hB : B ∈ rowPolydisc G (LBond D.toSeqDom) ρ) (x : Site S.size) :
    D.moveGauge (D.backgroundForm hG W 1 1 ρ B₆ (AdRowsCLE c B)) (1 : GField G S.size).toConfig x =
      c * D.moveGauge (D.backgroundForm hG W 1 1 ρ B₆ B) (1 : GField G S.size).toConfig x *
        c⁻¹ := by
  have hρ : 0 ≤ ρ := (norm_nonneg B).trans hB.2
  have hf := h.isLandauFamilyOn_supportBackgroundField
  have hgerm := (h.tendsto_supportBackgroundField_zero hρ).eventually
    (eventually_principalAdmissibleTransformation_AdF1 (S := D.toSeqDom) hG G.isClosed_mats hL hRM
      hc)
  have key {B : LBond D.toSeqDom → Mat} (hBr : B ∈ rowPolydisc G (LBond D.toSeqDom) ρ)
      (hB : (∀ μ x, D.supportBackgroundField hG W 1 1 ρ B₆ B μ x ∈ G.lieC) → ∀ x,
        principalAdmissibleTransformation D.toSeqDom .mean oneC (AverageHolo.moveC oneC
            (aC D.toSeqDom • AdF1 (fun _ ↦ c) (D.supportBackgroundField hG W 1 1 ρ B₆ B))) x =
          c * principalAdmissibleTransformation D.toSeqDom .mean oneC (AverageHolo.moveC oneC
            (aC D.toSeqDom • D.supportBackgroundField hG W 1 1 ρ B₆ B)) x * c⁻¹) :
      D.moveGauge (D.backgroundForm hG W 1 1 ρ B₆ (AdRowsCLE c B))
          (1 : GField G S.size).toConfig x =
        c * D.moveGauge (D.backgroundForm hG W 1 1 ρ B₆ B) (1 : GField G S.size).toConfig x *
          c⁻¹ := by
    rw [moveGauge, moveGauge, cast_backgroundForm, cast_backgroundForm,
      h.supportBackgroundField_AdRowsCLE hW hRM hmT hc hBr, cast_toConfig_one]
    exact hB (fun μ x ↦ GaugeGroup.lie_subset_lieC ((hf.real B hBr).mem_lie μ x))
      (x.cast D.size_eq_N0)
  rcases hρ.eq_or_lt with rfl | hρ
  · obtain rfl : B = 0 := norm_le_zero_iff.1 hB.2
    exact key hB hgerm.self_of_nhds
  have hev : ∀ᶠ B in 𝓝 0, (∀ d, B d ∈ G.lie) →
      (D.moveGauge (D.backgroundForm hG W 1 1 ρ B₆ (AdRowsCLE c B)) (1 : GField G S.size).toConfig x
        : Mat) = c * (D.moveGauge (D.backgroundForm hG W 1 1 ρ B₆ B)
          (1 : GField G S.size).toConfig x : Mat) * (c⁻¹ : GLN) := by
    filter_upwards [hgerm, Metric.closedBall_mem_nhds 0 hρ] with B hB hBρ hBl
    rw [key ⟨hBl, mem_closedBall_zero_iff.1 hBρ⟩ hB, Units.val_mul, Units.val_mul]
  have hG' := eqOn_rowPolydisc_of_eventually (fun B hB ↦ ?_) (fun B hB ↦ ?_) hev hB
  · exact Units.ext (hG'.trans (by simp only [Units.val_mul]))
  · exact (h.analyticAt_moveGauge ((AdRowsCLE_mem_rowPolydisc_iff hc).2 hB) x).comp_of_eq
      ((AdRowsCLE c).analyticAt B) rfl
  · exact (analyticAt_const.mul (h.analyticAt_moveGauge hB x)).mul analyticAt_const

/-- **`rowsGauge` at conjugate rows is the conjugate one**, on all rows. -/
theorem rowsGauge_AdRowsCLE_apply [CompactSpace G.carrier] (hW : D.HasCollar W)
    (hRM : 2 * S.L ≤ R * S.L ^ e) (hL : 11 ≤ S.L) (hmT : 2 ≤ S.mT)
    (k : G.carrier) (x : Site S.size) :
    D.rowsGauge hG W a₀v 1 1 (AdRowsCLE (k : GLN) B) x =
      k * D.rowsGauge hG W a₀v 1 1 B x * k⁻¹ := by
  by_cases hB : B ∈ D.chartedRows hG W a₀v 1 1
  · obtain ⟨ρ, B₆, h, hB⟩ := hB
    refine Subtype.ext ?_
    rw [h.coe_rowsGauge_apply ((AdRowsCLE_mem_rowPolydisc_iff k.2).2 hB),
      h.moveGauge_AdRowsCLE hW hRM hL hmT k.2 hB, Subgroup.coe_mul, Subgroup.coe_mul,
      Subgroup.coe_inv, h.coe_rowsGauge_apply hB]
  · rw [rowsGauge_of_notMem hB, rowsGauge_of_notMem ((AdRowsCLE_mem_chartedRows_iff k.2).not.2 hB)]
    exact (by group : k * 1 * k⁻¹ = 1).symm

/-- **The gauge transformation of the background field at conjugate data is the conjugate one**
(Core, proof of `prop:cube-gauge`(iii)), at the trivial base, for all data `V` and the data `V'`
which are `k V k⁻¹` on the bonds of the layers, `k ∈ G`; also where it has its junk value `1`. -/
theorem backgroundGauge_conj_apply [CompactSpace G.carrier] (hW : D.HasCollar W)
    (hRM : 2 * S.L ≤ R * S.L ^ e) (hL : 11 ≤ S.L) (hmT : 2 ≤ S.mT)
    {V V' : Data G S} (k : G.carrier)
    (hV : ∀ c, V'.toLayer D c = (k : GLN) * V.toLayer D c * (k : GLN)⁻¹) (x : Site S.size) :
    D.backgroundGauge hG W a₀v 1 1 V' x = k * D.backgroundGauge hG W a₀v 1 1 V x * k⁻¹ := by
  have hrow : D.dataRows V' 1 = AdRowsCLE (k : GLN) (D.dataRows V 1) := by
    funext c
    simp only [dataRows, WilsonLoop.layerRows, AdRowsCLE_apply,
      show ((1 : Data G S).toLayer D c)⁻¹ = 1 from inv_one, mul_one, hV, Average.logU_conj, Ad_smul]
  have hn (c) : ‖((V'.toLayer D c * ((1 : Data G S).toLayer D c)⁻¹ : GLN) : Mat) - 1‖ =
      ‖((V.toLayer D c * ((1 : Data G S).toLayer D c)⁻¹ : GLN) : Mat) - 1‖ := by
    rw [show ((1 : Data G S).toLayer D c)⁻¹ = 1 from inv_one, mul_one, mul_one, hV,
      ← SmallPlaquettes.norm_Ad_unitary G k.2 (((V.toLayer D c : GLN) : Mat) - 1)]
    congr 1
    simp only [Ad, Units.val_mul, mul_sub, sub_mul, mul_one, Units.mul_inv]
  rw [backgroundGauge, backgroundGauge, hrow]
  simp only [hn]
  split_ifs
  · exact rowsGauge_AdRowsCLE_apply hW hRM hL hmT k x
  · exact (by group : k * 1 * k⁻¹ = 1).symm

omit [NeZero R] [NeZero N] in
/-- **The transformation to the axial gauge at `F^w` is `w u w⁻¹`** (Core,
`lem:axial-representative`, the covariance), `u` that at `F`, for a gauge transformation `w` which
is constant along the chains (`IsAxialGauge.gauge`). -/
theorem axialRep_gauge [CompactSpace G.carrier] {r : ℝ} {hr : G.IsLogRadius r}
    {𝔱 : TransportRule G S} (F : GField G S.size) (w : GaugeTransform G.carrier S.size)
    (hw : ∀ x, ∀ n (hn : n < D.toDomSeq.sc x),
      w ((S.cells (n + 1) (hn.trans_le (D.toDomSeq.sc_le x))).centre
          ((S.cells (n + 1) (hn.trans_le (D.toDomSeq.sc_le x))).cubeOf x)) =
        w ((S.cells n (hn.trans_le (D.toDomSeq.sc_le x)).le).centre
          ((S.cells n (hn.trans_le (D.toDomSeq.sc_le x)).le).cubeOf x))) :
    D.axialRep 𝔱 hr (F.gauge ⇑w) = w * D.axialRep 𝔱 hr F * w⁻¹ := by
  refine (eq_axialRep_of_isAxialGauge_gauge (fun i hi y hy ↦ ?_) ?_).symm
  · simp only [GaugeTransform.mul_apply, GaugeTransform.inv_apply,
      axialRep_mem_detGauges F i hi y hy, mul_one, mul_inv_cancel]
  · have h := (isAxialGauge_gauge_axialRep (D := D) (𝔱 := 𝔱) (hr := hr) F).gauge hw
    have e : ⇑(w * D.axialRep 𝔱 hr F * w⁻¹) * ⇑w = ⇑w * ⇑(D.axialRep 𝔱 hr F) := by
      rw [← GaugeTransform.coe_mul, inv_mul_cancel_right, GaugeTransform.coe_mul]
    have h' := GField.gauge_gauge F ⇑(D.axialRep 𝔱 hr F) ⇑w
    rw [GField.gauge_gauge, e, ← h']
    exact h

end CoreLean.WilsonLoop.DomainSeq
