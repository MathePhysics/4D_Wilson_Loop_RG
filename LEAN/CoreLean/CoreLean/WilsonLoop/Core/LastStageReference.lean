module

public import CoreLean.WilsonLoop.Core.AwayFromOldRegion
public import CoreLean.WilsonLoop.Core.BoxGaugeAt
public import CoreLean.WilsonLoop.Core.ChainHalfDataGauge
public import CoreLean.WilsonLoop.Core.DeepMembership
public import CoreLean.WilsonLoop.Core.LabelDataReal

/-!
# The background of the box as the reference of the last stage

The Core (`Continuum Limit Drafts/BALABAN_CORE.tex`, the proof of `prop:last-tests`, "Away from the
old region") compares the configuration of the last stage of a small and old component `X` with
`U^♮_0 = (U^r_0)^{u₀}`, the background of the box in the gauge of `prop:box-general`(iii).  This
file shows that `U^♮_0` has the properties which the comparison uses
(`Label.IsSmallOld.LastStageReference`), for all fields with the bounds of `lem:label-data-real`:
`U^r_0` is minimal for the data of `V^r_Λ`, the reference field `V_0[U]` of the data `𝖵^{(N)}_X` is
the averages of `U^♮_0`, off the box both data are those of the outer field, and in `Λ_X`
`U^♮_0 = e^{ia₀𝔸_0}` with a small form `𝔸_0`.

## Main statements

* `CoreLean.WilsonLoop.Label.IsSmallOld.mem_layerBonds_freeSeq`: off `Λ_X` the bonds of the layers
  of the last sequence are bonds of the layers of the minimal sequence of `X`.
* `CoreLean.WilsonLoop.CubeTestParams.IsFreeDefined.isCritical_averages_gauge`: a gauge transform of
  the minimiser with free data is critical for its averages.
* `CoreLean.WilsonLoop.HasSupportMovedMinimiser.exists_lastStageFields`: the properties of `U^♮_0`,
  with the numbers of `prop:box-pair`; `exists_lastStageReference` is the case of regular data.
* `CoreLean.WilsonLoop.HasSupportMovedMinimiser.exists_isTwoMinimisersSetting_realLabelConfig`:
  **the configuration `c^{(N)}_X` of the label at a real pair and `U^♮_0` are in the setting of
  `lem:two-minimisers`(ii)** on `Y`, for the fields of `lem:label-data-real`.

## References

* Core, `prop:last-tests` ("Away from the old region"), `prop:box-general`, `prop:box-pair`,
  `def:box-background`(iii), `def:label-data`(i), `lem:label-data-real`, `lem:two-minimisers`,
  `prop:relative-average-order`(vi).
-/

@[expose] public section

noncomputable section

open Finset
open scoped Matrix.Norms.L2Operator ENNReal

namespace CoreLean.WilsonLoop

open GaugeGroup AverageHolo

variable {N : ℕ} {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-! ### The minimiser with free data in another gauge -/

/-- **A gauge transform of the minimiser with free data is critical for its averages** (Core,
`sec:free-data` with `lem:problem-covariance`), for every continuation `F` of `U_{n,Z}(V)`. -/
theorem CubeTestParams.IsFreeDefined.isCritical_averages_gauge [CompactSpace G.carrier] [NeZero N]
    {C : CubeSystem} {P : CubeTestParams C G} {𝔱 : TransportRule G C.toScales} {n : ℕ}
    {hn : n ≤ C.k} {Z : Finset (Site C.size)} {V : GField G (C.cellNum n)} {B₃ : ℝ}
    (hd : P.IsFreeDefined 𝔱 n hn Z V)
    (H : (P.freeSeq n hn Z).MinimiserHyp P.hr Z P.hG P.a₀v P.a₁v B₃) {F : GField G C.size}
    (hF : SupportField.restrict Z F = P.freeMinimiser 𝔱 n hn Z V) (u : Site C.size → G.carrier) :
    IsCritical P.hr (P.freeSeq n hn Z) Z P.hG P.a₀v (Data.averages P.hr (F.gauge u))
      (SupportField.restrict Z (F.gauge u)) := by
  have hmin := (isMinimal_gauge_iff P.hr (P.freeSeq n hn Z) Z P.hG P.a₀v _ _ u).2
    (CubeTestParams.freeMinimiser_spec hd).1
  rw [← hF, ← SupportField.restrict_gauge] at hmin
  exact (H.minimalOrbit.isCritical_of_isMinimal H.a₁v_nonneg le_rfl
    ((isRegularData_gauge_iff P.hr (P.freeSeq n hn Z) Z _ u _).2 hd.1)
      hmin).restrict_averages_of_Ω_subset (fun _ ↦ Subset.rfl) H.two_mul_L_le H.two_mul_L_le
        H.hasCollar H.hasCollar Subset.rfl

namespace Label.IsSmallOld

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n}

/-! ### The layers off `Λ_X` -/

section Geometry

variable {P : OperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : ℓ.IsSmallOld P X)

include hX in
/-- **The points of `X` off `Ω''_j` lie in `Λ_X`** (Core, `def:reduced-regions`): for `j ≤ h` they
lie in `W_h`, and for `h < j ≤ n` in `Z''_j ⊆ Z''_n`. -/
theorem mem_treatedBox_of_notMem_reducedΩ {j : ℕ} (hjn : j ≤ n) {x : Site C.size}
    (hx : x ∈ (C.pi n ℓ.ord_le).unionSites X) (h : x ∉ ℓ.reducedΩ P X j) :
    x ∈ ℓ.treatedBox P X := by
  refine hX.reducedRegion_self_subset_treatedBox ?_
  rcases le_or_gt j (P.oldOrder n) with hj | hj
  · have hxΩ : x ∉ ℓ.Ω (P.oldOrder n) := fun hΩ ↦
      h (hX.Ω_subset_reducedΩ _ (ℓ.toDomainSeq.Ω_anti hj hΩ))
    exact hX.reducedRegion_mono (Nat.le_succ _) hX.oldOrder_lt
      (hX.oldNbhd_one_subset_reducedRegion_succ le_rfl hX.isActive.oldOrder_lt_baseOrder.le
        (oldNbhd_mono (Nat.zero_le 1) (hX.sdiff_Ω_oldOrder_subset (mem_sdiff.2 ⟨hx, hxΩ⟩))))
  · exact hX.reducedRegion_mono hj.le hjn
      (not_not.1 (mt (mem_reducedΩ_iff_of_mem_unionSites hj hx).2 h))

/-- **Off `Λ_X` the bonds of the layers of the last sequence are bonds of the layers of the minimal
sequence of `X`** (Core, `def:label-data`(i)): there `Ω^X_i = Ω_i(X)`. -/
theorem mem_layerBonds_freeSeq (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G) {i : ℕ} {hi : i ≤ C.k}
    {b : Fin 4 × Site (C.cellNum i)} (hb : b ∈ hX.stageDataBonds hL 𝔫 P.depth i hi)
    (hbΛ : b ∉ C.bondsMeeting i hi (ℓ.treatedBox P X)) :
    b ∈ (𝔫.cubeTest.freeSeq n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)).layerBonds i hi := by
  obtain ⟨hl, hbX⟩ := mem_inter.1 hb
  obtain ⟨hx₁, hx₂⟩ := Scales.mem_bondsWithin.1 hbX
  obtain ⟨hΛ₁, hΛ₂⟩ := not_or.1 (mt Scales.mem_bondsMeeting.2 hbΛ)
  have key {x : Site C.size} (hx : x ∈ (C.pi n ℓ.ord_le).unionSites X)
      (hΛ : x ∉ ℓ.treatedBox P X)
      (h : x ∉ (hX.stageLocalSeq hL 𝔫 P.depth).Ω (i + 1)) :
      x ∉ (𝔫.cubeTest.freeSeq n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)).Ω (i + 1) := by
    rcases Nat.lt_or_ge n (i + 1) with hin | hin
    · rw [minimalSeq_Ω, minimalΩ_of_lt hin]
      exact notMem_empty _
    · refine fun hm ↦ h (mem_inter.2 ⟨?_, hm⟩)
      rw [stageSeq_Ω, stageΩ_depth hX.isActive.depth_lt.le]
      exact not_not.1 (mt (hX.mem_treatedBox_of_notMem_reducedΩ hin hx) hΛ)
  obtain ⟨h, h₁, h₂⟩ := (DomainSeq.mem_layerBonds _).1 hl
  exact (DomainSeq.mem_layerBonds _).2 ⟨h.imp (fun h ↦ (mem_inter.1 h).2)
    fun h ↦ (mem_inter.1 h).2, key hx₁ hΛ₁ h₁, key hx₂ hΛ₂ h₂⟩

end Geometry

/-! ### The data and the averages of `U^♮_0` -/

section Averages

variable [CompactSpace G.carrier] [NeZero N] {P : ROperationParams}
  {X : Finset (C.pi n ℓ.ord_le).Idx} {hX : ℓ.IsSmallOld P.toOperationParams X} {hL : 28 ≤ C.L}
  {𝔫 : StageNumbers C G} {R : SignedPerm (Fin 4)} {s B₃ : ℝ} {z : BoxPairCentre C n G}
  {F : GField G C.size} {u : Site C.size → G.carrier}

/-- **The averages of `U^♮_0` off the box are the data of the outer field** (Core,
`def:box-background`(iii), `def:label-data`(i)): on the bonds of the layers of the last sequence in
`X`, outside `𝐁_0` and with no end in `W_h^{∼1}`, the averages of a transform of `U^r_0` by a gauge
transformation which is `1` off `Λ_X` are `M^i(Q^{s*}_n V)`: there `V^r_Λ = V`. -/
theorem averages_gauge_eq_complexStraightData (hz : ℓ.IsBoxPairCentreAt P X 𝔫 R s z B₃)
    (hS : (𝔫.cubeTest.freeSeq n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)).ContainsLayerBlocks
      ((C.pi n ℓ.ord_le).unionSites X))
    (hF : SupportField.restrict ((C.pi n ℓ.ord_le).unionSites X) F =
      ℓ.boxMinimiserAt P X 𝔫 R s z.outer)
    (hu : ∀ x ∉ ℓ.treatedBox P.toOperationParams X, u x = 1) {i : ℕ} {hi : i ≤ C.k}
    {b : Fin 4 × Site (C.cellNum i)} (hb : b ∈ hX.stageDataBonds hL 𝔫 P.depth i hi)
    (hB : b ∉ hX.boxBonds hL i hi)
    (hW : b ∉ C.bondsMeeting i hi (ℓ.oldNbhd X (P.oldOrder n) 1)) :
    (Data.averages 𝔫.cubeTest.hr (F.gauge u) i b.1 b.2 : (Matrix (Fin N) (Fin N) ℂ)ˣ) =
      C.complexStraightData n ℓ.ord_le z.outer.toConfig i b.1 b.2 := by
  have hbΛ := hX.notMem_bondsMeeting_treatedBox_of_mem_stageDataBonds hL 𝔫 hb hB hW
  have hbl := hX.mem_layerBonds_freeSeq hL 𝔫 hb hbΛ
  obtain ⟨h₁, h₂⟩ := Scales.mem_bondsWithin.1 (mem_inter.1 hb).2
  obtain ⟨hΛ₁, hΛ₂⟩ := not_or.1 (mt Scales.mem_bondsMeeting.2 hbΛ)
  -- the averages of `U^r_0` on the layers are its data
  have hav := hS.averages_extend_eqOnLayers (hr := 𝔫.cubeTest.hr) Subset.rfl
    (SupportField.restrict ((C.pi n ℓ.ord_le).unionSites X) F) F
    (cubeData C 𝔫.cubeTest.hr n ℓ.ord_le (𝔫.cubeTest.boxBackground 𝔫.𝔱 n ℓ.ord_le
      ((C.pi n ℓ.ord_le).unionSites X) (ℓ.treatedBox P.toOperationParams X) s
        (LatticeSymm.ofSignedPerm R) z.outer)).background
  have hdat := (CubeTestParams.freeMinimiser_spec hz.isFreeDefined).1.1.2 i hi b hbl h₁ h₂
  have e : Data.averages 𝔫.cubeTest.hr F i b.1 b.2 = cubeData C 𝔫.cubeTest.hr n ℓ.ord_le
      (𝔫.cubeTest.boxBackground 𝔫.𝔱 n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)
        (ℓ.treatedBox P.toOperationParams X) s (LatticeSymm.ofSignedPerm R) z.outer) i b.1 b.2 := by
    refine Eq.trans ?_ ((hav.layer i hi b hbl h₁ h₂).trans ?_)
    · rw [SupportField.extend_restrict]
    · rw [hF, Data.averages_apply_of_le _ _ hi]
      exact hdat
  have hg : Data.averages 𝔫.cubeTest.hr (F.gauge u) i b.1 b.2 =
      Data.averages 𝔫.cubeTest.hr F i b.1 b.2 := by
    rw [Data.averages_apply_of_le _ _ hi, Data.averages_apply_of_le _ _ hi, fieldAverage_gauge]
    refine (congrArg₂ (fun v w ↦ v * fieldAverage C.toScales 𝔫.cubeTest.hr i hi F b.1 b.2 * w⁻¹)
      (hu _ hΛ₁) (hu _ hΛ₂)).trans ?_
    rw [one_mul, inv_one, mul_one]
  have hin := CubeTestParams.le_of_mem_layerBonds_freeSeq hbl
  rw [hg, e]
  refine (congrFun₂ (toComplex_cubeData_apply 𝔫.cubeTest.hr C ℓ.ord_le _ hin) b.1 b.2).trans ?_
  obtain h | ⟨b', hb', h⟩ := hX.complexStraightData_eq_one_or_of_mem_stageDataBonds hL 𝔫 hb hB hW
  · exact (h _).trans (h _).symm
  · refine (h _).trans (Eq.trans ?_ (h _).symm)
    exact congrArg Subtype.val
      (CubeTestParams.boxBackground_mem_extensions b' (mem_sdiff.1 hb').2)

end Averages

end Label.IsSmallOld

/-! ### The reference of the last stage -/

section Main

variable [CompactSpace G.carrier] [NeZero N]

variable {r : ℝ} {hr : G.IsLogRadius r} {hG : G.LieInput} {L : ℕ} {K : MinimiserConstants G r L}
  {Kd : BackgroundFieldNumbers} {eMc : ℕ} {c₉ B₈ c₁₀ C₁₄ : ℝ}

/-- **`U^♮_0 = (U^r_0)^{u₀}` is a reference field for the data of the last stage** (Core, the proof
of `prop:last-tests`, "Away from the old region", with `prop:box-general` and
`prop:box-pair`).  Let `K`, `Kd` and `Pn` be numbers of `thm:minimiser`,
`lem:support-moved-minimiser` and `thm:propagators`, `M_c ≥ L R₂ M₁`, and `c₉`, `B₈`, `c₁₀` numbers
of `prop:free-data` and `prop:box-general`.  There are `0 < c₁₀' ≤ c₁₀` and `C₀ ≥ 0`, which depend
on none of `M`, the lattice, the label and the fields, with the following property.  Let `X` be
small and old, let `ε` satisfy `eq:box-general-smallness` with `c₁₀'`, and let the plaquettes of `V`
in `X` be at most `ε`.

* On `𝐁_0` the reference field `V_0[U]` of the box at the pair is the reference data `V_0`
  (`Label.boxReferenceData`), the averages of `U^♮_0`.
* Let `B'` be a field on `𝐁_0` with values in `𝔤` and `‖B'‖_∞ ≤ δ`, and let the data `W` be
  `e^{iB'} V_0` on `𝐁_0` and `M^i(Q^{s*}_n V)` on the other bonds of the layers of the last
  sequence in `X` with no end in `W_h^{∼1}`.  Then `U^♮_0` (`Label.boxReferenceField`) has the
  properties of `Label.IsSmallOld.LastStageFields`, with `α = B₃ B₈ M⁶ ε` and
  `ϑ = C₀ M⁷ L^{-N} ε` (`eq:reference-averages`). -/
theorem HasSupportMovedMinimiser.exists_lastStageFields (hL28 : 28 ≤ L)
    (hK : K.IsMinimalOrbit hr hG) (Pn : PropagatorNumbers L K.R₂)
    (hS : HasSupportMovedMinimiser K hr hG Kd) (hMc : L * K.R₂ * K.M₁ ≤ L ^ eMc)
    (hc : K.IsFreeDataConstants hr hG eMc c₉ B₈)
    (hb : K.IsBoxGeneralConstants hr hG eMc c₉ B₈ c₁₀ C₁₄) :
    ∃ c₁₀' C₀ : ℝ, 0 < c₁₀' ∧ c₁₀' ≤ c₁₀ ∧ 0 ≤ C₀ ∧
      ∀ (C : CubeSystem) (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G),
      𝔫.MinimiserSetting K hr hG eMc → 𝔫.UsesMeanTransports →
      ∀ (n : ℕ) (ℓ : Label C n) (P : ROperationParams) (X : Finset (C.pi n ℓ.ord_le).Idx)
        (hX : ℓ.IsSmallOld P.toOperationParams X),
      ∀ ε : ℝ, 0 < ε → (C.M : ℝ) ^ 16 * ε ≤ 5 * c₁₀' → (C.M : ℝ) ^ 5 * C.R n * ε ≤ 5 * c₁₀' →
      ∀ V : GField G (C.cellNum n),
      C.PlaqSmallOn n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X) ε V →
      ∀ R : SignedPerm (Fin 4),
      (∀ i (hi : i ≤ C.k), ∀ b ∈ hX.boxBonds hL i hi,
        ℓ.boxPairReferenceAt P X 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10)
            (ℓ.boxPairCentreAt P X 𝔫 R c₉ B₈ (Kd.trivialRadius K.a₁v) Kd.B₆ ε V) V.toConfig
              i b.1 b.2 =
          ℓ.boxReferenceData P X 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) V i b.1 b.2) ∧
      ∀ (B' : ∀ i, Fin 4 × Site (C.cellNum i) → Matrix (Fin N) (Fin N) ℂ) {δ : ℝ}, 0 ≤ δ →
      (∀ i (hi : i ≤ C.k), ∀ b ∈ hX.boxBonds hL i hi, B' i b ∈ G.lie ∧ ‖B' i b‖ ≤ δ) →
      ∀ W : Data G C.toScales,
      (∀ i (hi : i ≤ C.k), ∀ b ∈ hX.stageDataBonds hL 𝔫 P.depth i hi, b ∈ hX.boxBonds hL i hi →
        (W i b.1 b.2 : GLN) = expU (Complex.I • B' i b) *
          ℓ.boxReferenceData P X 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) V i b.1 b.2) →
      (∀ i (hi : i ≤ C.k), ∀ b ∈ hX.stageDataBonds hL 𝔫 P.depth i hi, b ∉ hX.boxBonds hL i hi →
        b ∉ C.bondsMeeting i hi (ℓ.oldNbhd X (P.oldOrder n) 1) →
        (W i b.1 b.2 : GLN) = C.complexStraightData n ℓ.ord_le V.toConfig i b.1 b.2) →
      hX.LastStageFields hL 𝔫 (K.B₃ * B₈ * (C.M : ℝ) ^ 6 * ε) δ
        (C₀ * ((C.M : ℝ) ^ 7 * ((C.L : ℝ) ^ P.depth)⁻¹ * ε)) B' W
        (ℓ.boxReferenceField P X 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) V) := by
  obtain ⟨c, C', hcle, -, hb', hl⟩ :=
    (hS.hasSupportBackgroundField Pn).exists_isBoxLandauConstants hL28 hK hMc hc.one_le hb
  obtain ⟨a₀, ha₀, ha₀', H₀⟩ := hS.exists_isBoxPairCentreAt hL28 hK Pn hMc hc hb'
  obtain ⟨a₁, ha₁, -, H₁⟩ := hS.exists_isBoxGaugeAt hL28 hK Pn hMc hc hb' hl
  obtain ⟨a₂, b₂, C₂, ha₂, -, hb₂, hC₂, H₂⟩ := hS.exists_boxPairProperty hL28 hK Pn hMc hc hb'
  obtain ⟨c₃, C₃, hc₃, hC₃, H₃⟩ :=
    Label.IsSmallOld.BoxPairProperty.exists_norm_reference_sub_one_le G hG L
  have hC₂₀ : 0 < C₂ := zero_lt_one.trans_le hC₂
  set m := min b₂ c₃ / (5 * C₂) with hm
  have hm₀ : 0 < m := by positivity
  refine ⟨min (min a₀ a₁) (min a₂ m), C₃ * C₂, by positivity,
    (min_le_left _ _).trans ((min_le_left _ _).trans (ha₀'.trans hcle)), by positivity, ?_⟩
  intro C hL 𝔫 h𝔫 h𝔱 n ℓ P X hX ε hε h16 h5 V hV R
  have hle₀ : min (min a₀ a₁) (min a₂ m) ≤ a₀ := (min_le_left _ _).trans (min_le_left _ _)
  have hle₁ : min (min a₀ a₁) (min a₂ m) ≤ a₁ := (min_le_left _ _).trans (min_le_right _ _)
  have hle₂ : min (min a₀ a₁) (min a₂ m) ≤ a₂ := (min_le_right _ _).trans (min_le_left _ _)
  have hle₃ : min (min a₀ a₁) (min a₂ m) ≤ m := (min_le_right _ _).trans (min_le_right _ _)
  have hM : (1 : ℝ) ≤ C.M := by exact_mod_cast (Nat.one_le_iff_ne_zero.2 (pow_pos C.L_pos _).ne')
  have h7 : (C.M : ℝ) ^ 7 * ε ≤ 5 * m :=
    ((mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hM (by norm_num)) hε.le).trans h16).trans
      (by linarith)
  have hϑ : C₂ * (C.M : ℝ) ^ 7 * ε ≤ min b₂ c₃ := by
    have : m * (5 * C₂) = min b₂ c₃ := div_mul_cancel₀ _ (by positivity)
    nlinarith
  have hϑ₀ : 0 ≤ C₂ * (C.M : ℝ) ^ 7 * ε := by positivity
  have ht : 𝔫.𝔱 = TransportRule.ofRetained C.toScales hr hG .mean := by
    rw [TransportRule.ofRetained_mean, h𝔱.transport_eq, h𝔫.mean_eq]
  have h𝔫' := h𝔫.toUsesMinimiserConstants
  have hz := (H₀ C 𝔫 h𝔫' h𝔫.eMc_le_eM₂ _ ht n ℓ P X hX ε hε (h16.trans (by linarith))
    (h5.trans (by linarith)) V hV R).1
  have hbox := H₂ C hL 𝔫 h𝔫' h𝔫.eMc_le_eM₂ _ ht n ℓ P X hX ε hε (h16.trans (by linarith))
    (h5.trans (by linarith)) (hϑ.trans (min_le_left _ _)) V hV R V.toConfig (.self hG hε.le)
  set z := ℓ.boxPairCentreAt P X 𝔫 R c₉ B₈ (Kd.trivialRadius K.a₁v) Kd.B₆ ε V with hzdef
  have hu : ℓ.IsBoxGaugeAt P X 𝔫 z :=
    H₁ C 𝔫 h𝔫' h𝔫.eMc_le_eM₂ _ ht n ℓ P X hX ε hε (h16.trans (by linarith))
      (h5.trans (by linarith)) V hV R z.field hz.restrict_field
  have H := h𝔫.minimiserHyp_freeSeq ℓ.ord_le (CubeGrid.isUnion_unionSites X)
  -- the continuation of `U^r_0` in the reference field
  set F := (ℓ.boxMinimiserAt P X 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) V).extend 1 with hFdef
  have hF : SupportField.restrict ((C.pi n ℓ.ord_le).unionSites X) F =
      ℓ.boxMinimiserAt P X 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) V := SupportField.restrict_extend _ _
  refine ⟨fun i hi b hb ↦ hz.boxPairReferenceAt_eq_boxReferenceData hu hX hL (.inr hb),
    fun B' δ hδ hB' W hWB hWX ↦ ?_⟩
  refine
    { isCritical := hz.isFreeDefined.isCritical_averages_gauge H hF _
      α_nonneg := by
        have := K.B₃_nonneg
        have := hc.one_le
        positivity
      mem_regularFields := ?_
      δ_nonneg := hδ
      box := hB'
      eq_expU_mul := hWB
      eq_averages := fun i hi b hb hbB hbW ↦ Subtype.ext <| (hWX i hi b hb hbB hbW).trans
        (Label.IsSmallOld.averages_gauge_eq_complexStraightData hz H.containsLayerBlocks hF
          (fun x hx ↦ ℓ.boxGaugeAt_eq_one_of_notMem hx) hb hbB hbW).symm
      ϑ_nonneg := by positivity
      norm_averages_sub_one_le := fun i hi hih b hb ↦ ?_ }
  · -- `prop:box-general`(i)
    have hreg₀ := (hb.property C h𝔫.L_eq h𝔫.eMc_le_mT h𝔫.eMc_le_eM₂ 𝔫.𝔱 n ℓ P.toOperationParams X hX
      ε hε (h16.trans (by linarith)) (h5.trans (by linarith)) V hV).mem_regularFields R.perm
        fun μ ↦ decide (R.sign μ = 1)
    rw [← h𝔫.cubeTest_eq] at hreg₀
    rw [Label.boxReferenceField, SupportField.restrict_gauge, hF]
    exact gauge_mem_regularFields hreg₀ _
  · -- `U^♮_0 = e^{ia₀𝔸_0}` in `Λ_X`, where `𝔸_0` is small
    have hW₂ : C.bondCells hi b ⊆ ℓ.treatedBox P.toOperationParams X :=
      hb.trans hX.oldNbhd_oldOrder_three_subset_treatedBox
    have hWn : C.bondCells hi b ⊆ ℓ.reducedRegion P.toOperationParams X n :=
      hb.trans hX.oldNbhd_three_subset_reducedRegion
    have hin : i < n := hih.trans_lt hX.oldOrder_lt
    have hbΛ : b ∈ C.bondsWithin i hi (ℓ.treatedBox P.toOperationParams X) :=
      Scales.mem_bondsWithin.2 ⟨hW₂ (C.centre_mem_bondCells_left hi b),
        hW₂ (C.centre_mem_bondCells_right hi b)⟩
    rw [Label.boxReferenceField, ℓ.boxGaugeAt_eq,
      ← hz.boxPairReference_eq_averages_boxGauge hu hF hi hin.le
        (Scales.bondsWithin_subset_bondsMeeting _ hbΛ) fun _ ↦ hbΛ]
    -- the scale `i ≤ h` gives the factor `a_h/a_n = L^{-N}`
    have hsp : C.spacing i / C.spacing n ≤ ((C.L : ℝ) ^ P.depth)⁻¹ := by
      have hN : n - P.oldOrder n = P.depth := Nat.sub_sub_self hX.isActive.depth_lt.le
      rw [← hN, ← C.spacing_div_spacing_eq_inv_pow (P.oldOrder_le n)]
      exact div_le_div_of_nonneg_right (C.spacing_monotone hih) (C.spacing_pos n).le
    exact (H₃ h𝔫.L_eq hX hL hbox (hϑ.trans (min_le_right _ _)) i hi hin b
      (hWn.trans (subset_siteNbhd _ _))).trans
        ((mul_le_mul_of_nonneg_left hsp (by positivity)).trans_eq (by ring))

/-- **`U^♮_0 = (U^r_0)^{u₀}` is a reference field for the configuration of the last stage** (Core,
the proof of `prop:last-tests`, "Away from the old region", with `prop:box-general` and
`prop:box-pair`).  Let `K`, `Kd` and `Pn` be numbers of `thm:minimiser`,
`lem:support-moved-minimiser` and `thm:propagators`, `M_c ≥ L R₂ M₁`, and `c₉`, `B₈`, `c₁₀` numbers
of `prop:free-data` and `prop:box-general`.  There are `0 < c₁₀' ≤ c₁₀` and `C₀ ≥ 0`, which depend
on none of `M`, the lattice, the label and the fields, with the following property.  Let `X` be
small and old, let `ε` satisfy `eq:box-general-smallness` with `c₁₀'`, and let the plaquettes of `V`
in `X` be at most `ε`.  Let `W` be the data of the last stage formed with `V`, `V_0[U]`, a field
`B'` on `𝐁_0` with values in `𝔤` and `‖B'‖_∞ ≤ δ`, and any field in `W_h^{∼1}`, and let them be
regular with the constant `a`.  Then `U^♮_0` (`Label.boxReferenceField`) has the properties of
`Label.IsSmallOld.LastStageReference`, with `α = B₃ B₈ M⁶ ε` and `ϑ = C₀ M⁷ ε`. -/
theorem HasSupportMovedMinimiser.exists_lastStageReference (hL28 : 28 ≤ L)
    (hK : K.IsMinimalOrbit hr hG) (Pn : PropagatorNumbers L K.R₂)
    (hS : HasSupportMovedMinimiser K hr hG Kd) (hMc : L * K.R₂ * K.M₁ ≤ L ^ eMc)
    (hc : K.IsFreeDataConstants hr hG eMc c₉ B₈)
    (hb : K.IsBoxGeneralConstants hr hG eMc c₉ B₈ c₁₀ C₁₄) :
    ∃ c₁₀' C₀ : ℝ, 0 < c₁₀' ∧ c₁₀' ≤ c₁₀ ∧ 0 ≤ C₀ ∧
      ∀ (C : CubeSystem) (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G),
      𝔫.MinimiserSetting K hr hG eMc → 𝔫.UsesMeanTransports →
      ∀ (n : ℕ) (ℓ : Label C n) (P : ROperationParams) (X : Finset (C.pi n ℓ.ord_le).Idx)
        (hX : ℓ.IsSmallOld P.toOperationParams X),
      ∀ ε : ℝ, 0 < ε → (C.M : ℝ) ^ 16 * ε ≤ 5 * c₁₀' → (C.M : ℝ) ^ 5 * C.R n * ε ≤ 5 * c₁₀' →
      ∀ V : GField G (C.cellNum n),
      C.PlaqSmallOn n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X) ε V →
      ∀ (R : SignedPerm (Fin 4))
        (B' : ∀ i, Fin 4 × Site (C.cellNum i) → Matrix (Fin N) (Fin N) ℂ) {δ : ℝ}, 0 ≤ δ →
      (∀ i (hi : i ≤ C.k), ∀ b ∈ hX.boxBonds hL i hi, B' i b ∈ G.lie ∧ ‖B' i b‖ ≤ δ) →
      ∀ (V' : ComplexData N C.toScales) (W : Data G C.toScales),
      W.toComplex = hX.lastStageData hL 𝔫 V.toConfig
        (ℓ.boxPairReferenceAt P X 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10)
          (ℓ.boxPairCentreAt P X 𝔫 R c₉ B₈ (Kd.trivialRadius K.a₁v) Kd.B₆ ε V) V.toConfig) B' V' →
      ∀ {a : ℝ}, 0 ≤ a →
      IsRegularData 𝔫.cubeTest.hr (hX.stageLocalSeq hL 𝔫 P.depth)
        ((C.pi n ℓ.ord_le).unionSites X) W a →
      hX.LastStageReference hL 𝔫 (K.B₃ * B₈ * (C.M : ℝ) ^ 6 * ε) a δ (C₀ * ((C.M : ℝ) ^ 7 * ε)) B' W
        (ℓ.boxReferenceField P X 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) V) := by
  obtain ⟨c₁₀', C₀, h₁, h₂, h₃, H⟩ := hS.exists_lastStageFields hL28 hK Pn hMc hc hb
  refine ⟨c₁₀', C₀, h₁, h₂, h₃, ?_⟩
  intro C hL 𝔫 h𝔫 h𝔱 n ℓ P X hX ε hε h16 h5 V hV R B' δ hδ hB' V' W hW a ha hreg
  obtain ⟨href, H⟩ := H C hL 𝔫 h𝔫 h𝔱 n ℓ P X hX ε hε h16 h5 V hV R
  have hdata (i : ℕ) (b : Fin 4 × Site (C.cellNum i)) :
      (W i b.1 b.2 : (Matrix (Fin N) (Fin N) ℂ)ˣ) = _ := congrFun₂ (congrFun hW i) b.1 b.2
  -- the factor `L^{-N}` is not used
  have hϑ : C₀ * ((C.M : ℝ) ^ 7 * ((C.L : ℝ) ^ P.depth)⁻¹ * ε) ≤ C₀ * ((C.M : ℝ) ^ 7 * ε) := by
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right
      (by positivity) (inv_le_one_of_one_le₀ (one_le_pow₀ ?_))) hε.le) h₃
    exact_mod_cast C.L_pos
  refine { toLastStageFields := (H B' hδ hB' W (fun i hi b hb hbB ↦ ?_)
             fun i hi b hb hbB hbW ↦ ?_).mono_ϑ hϑ
           a_nonneg := ha
           isRegularData := hreg }
  · rw [hdata, Label.IsSmallOld.lastStageData, ComplexData.piecewise_apply_of_mem hi hb,
      ComplexData.piecewise_apply_of_mem hi hbB]
    exact congrArg _ (href i hi b hbB)
  · rw [hdata, Label.IsSmallOld.lastStageData, ComplexData.piecewise_apply_of_mem hi hb,
      ComplexData.piecewise_apply_of_notMem hi hbB, ComplexData.piecewise_apply_of_notMem hi hbW]

/-- **The configuration `c^{(N)}_X` of the label at a real pair and `U^♮_0` are a pair of
`lem:two-minimisers`(ii) on `Y`** (Core, the proof of `prop:last-tests`, "Away from the old region",
for the general fields of `lem:label-data-real`).  At the numbers of
`HasSupportMovedMinimiser.exists_isRegularData_realLabelData` and `C_s`, `c_s` of
`cor:axial-straight`, there are `a₀, δ > 0` and `C₀ ≥ 0`, and for every `a_⋆ ≤ a₀` numbers
`0 < c₁₀' ≤ c₁₀` and `c_X > 0`, such that for fields with the bounds of `lem:label-data-real` of
size at most `c_X`: the data `W` of the last stage exist and all stages are regular; the field
`U^♮_0` (`Label.boxReferenceField`) is a reference field (`Label.IsSmallOld.LastStageReference`);
and for every continuation `F` of `c^{(N)}_X`, on `Y = X \ W_h^{∼1}` with the sequence `{Ω^Y_i}`,
`U^♮_0` and `c^{(N)}_X` are critical for their averages, those of `U^♮_0` are regular with the
constant `ε_⋆`, and those of `c^{(N)}_X` are `e^{iB_Y}` times them, where `B_Y` is `B'` on `𝐁_0` and
`0` elsewhere, off the boundary bonds in the part `boxHoleRim` of `W_h^{∼2} \ W_h^{∼1}`, and
`‖B_Y‖ ≤ 2 (2 C_s B₃ a_⋆ + δ'_n + 2 C₀ M⁷ ε)` on these.

`B'` is any field with `‖B'‖_∞ ≤ δ'_n`; the Core's `prop:wilson-terms` has the case `B' = 0`, and
`prop:last-tests` those which `χ'` admits. -/
theorem HasSupportMovedMinimiser.exists_isTwoMinimisersSetting_realLabelConfig
    [ConnectedSpace G.carrier] (hL28 : 28 ≤ L) (hK : K.IsMinimalOrbit hr hG)
    (Pn : PropagatorNumbers L K.R₂) (hS : HasSupportMovedMinimiser K hr hG Kd)
    (hMc : L * K.R₂ * K.M₁ ≤ L ^ eMc) (hc : K.IsFreeDataConstants hr hG eMc c₉ B₈)
    (hb : K.IsBoxGeneralConstants hr hG eMc c₉ B₈ c₁₀ C₁₄) {Cs cs : ℝ}
    (hs : IsAxialStraightConstants hr hG Cs cs) :
    ∃ a₀ δ C₀ : ℝ, 0 < a₀ ∧ 0 < δ ∧ 0 ≤ C₀ ∧ ∀ a : ℝ, 0 < a → a ≤ a₀ →
      ∃ c₁₀' cX : ℝ, 0 < c₁₀' ∧ c₁₀' ≤ c₁₀ ∧ 0 < cX ∧
      ∀ (C : CubeSystem) (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G)
        (h𝔫 : 𝔫.MinimiserSetting K hr hG eMc), 𝔫.UsesMeanTransports →
      ∀ (n : ℕ) (ℓ : Label C n) (P : ROperationParams) (X : Finset (C.pi n ℓ.ord_le).Idx)
        (hX : ℓ.IsSmallOld P.toOperationParams X), P.aStar = a →
      ∀ ε : ℝ, 0 < ε → (C.M : ℝ) ^ 16 * ε ≤ 5 * c₁₀' → (C.M : ℝ) ^ 5 * C.R n * ε ≤ 5 * c₁₀' →
      Label.labelDataSize C P n δ ε ≤ cX →
      ∀ (R : SignedPerm (Fin 4)) (V : GField G (C.cellNum n)) (V' : Data G C.toScales)
        (B' : ∀ i, Fin 4 × Site (C.cellNum i) → Matrix (Fin N) (Fin N) ℂ)
        (B : ℓ.StageCoordinates P.toOperationParams X 𝔫.cubeTest.hG),
      hX.IsRealFields hL 𝔫 ε V V' B' B →
      ∃ W : Data G C.toScales,
        W.toComplex = hX.lastStageData hL 𝔫 V.toConfig
          (ℓ.boxPairReferenceAt P X 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10)
            (ℓ.boxPairCentreAt P X 𝔫 R c₉ B₈ (Kd.trivialRadius K.a₁v) Kd.B₆ ε V) V.toConfig) B'
              V'.toComplex ∧
        (∀ m, P.oldOrder n + m ≤ n →
          IsRegularData 𝔫.cubeTest.hr (hX.stageLocalSeq hL 𝔫 m) ((C.pi n ℓ.ord_le).unionSites X)
            (hX.realLabelData hL 𝔫 W B m) (2 * P.aStar)) ∧
        hX.LastStageReference hL 𝔫 (K.B₃ * B₈ * (C.M : ℝ) ^ 6 * ε) (2 * P.aStar) (P.δ' n)
            (C₀ * ((C.M : ℝ) ^ 7 * ε)) B' W
            (ℓ.boxReferenceField P X 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) V) ∧
        ∀ F : GField G C.size,
          SupportField.restrict ((C.pi n ℓ.ord_le).unionSites X) F =
            hX.realLabelConfig hL 𝔫 W B P.depth →
          ∃ BY : (i : ℕ) → Fin 4 × Site (C.cellNum i) → LieSpace hG,
            K.IsTwoMinimisersSetting hr hG eMc Kd (h𝔫.boxHoleSupport hX hL)
                (ℓ.boxReferenceData P X 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) V)
                (Data.averages 𝔫.cubeTest.hr F)
                (SupportField.restrict _ (ℓ.boxReferenceField P X 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) V))
                (SupportField.restrict _ F) BY
                (fun i ↦ {b | ∃ hi : i ≤ C.k,
                  C.IsBoundaryBond ((P.oldOrder_le n).trans ℓ.ord_le)
                    (ℓ.boxHoleRim P.toOperationParams X 𝔫.cubeTest.eMc) hi b})
                (P.δ' n)
                (2 * (Cs * (K.B₃ * (2 * P.aStar)) + P.δ' n + 2 * (C₀ * ((C.M : ℝ) ^ 7 * ε)))) ∧
              ∀ i (hi : i ≤ C.k) b, ¬ C.IsBoundaryBond ((P.oldOrder_le n).trans ℓ.ord_le)
                (ℓ.boxHoleRim P.toOperationParams X 𝔫.cubeTest.eMc) hi b →
                  BY i b = hX.boxLieField hL hG B' i b := by
  obtain ⟨a₀, δ, ha₀, hδ, H⟩ := hS.exists_isRegularData_realLabelData hK hMc hc hb
  obtain ⟨c', C₀, hc', -, hC₀, Href⟩ := hS.exists_lastStageReference hL28 hK Pn hMc hc hb
  have hr₀ := hr.pos
  have hB₃ := K.B₃_pos
  have hB₈ : 0 < B₈ := zero_lt_one.trans_le hc.one_le
  have hCs : 0 < Cs := zero_lt_one.trans_le hs.one_le
  have hcs := hs.pos
  have ha₁ := K.a₁v_pos
  have hεs := K.εStar_pos Kd eMc
  have hL₀ : 0 < L := by omega
  have hreg := regAvgSmallConst_pos (G := G) hr₀ hL₀
  set q := min (regAvgSmallConst G r L) (K.εStar Kd eMc / 2) / ((L : ℝ) ^ 2 * (K.B₃ * B₈)) with hq
  have hq₀ : 0 < q := by positivity
  refine ⟨min (min a₀ (K.a₁v / 2)) (min (cs / (2 * K.B₃)) (r / (8 * (Cs * K.B₃)))), δ, C₀,
    by positivity, hδ, hC₀, fun a ha haa ↦ ?_⟩
  simp only [le_min_iff] at haa
  obtain ⟨⟨haa₀, haa₁⟩, haa₂, haa₃⟩ := haa
  rw [le_div_iff₀ (by positivity)] at haa₂ haa₃
  obtain ⟨c'', cX, hc'', hle, hcX, H⟩ := H a ha haa₀
  refine ⟨min c' c'', min (min cX (r / 4)) (min q (r / (8 * (C₀ + 1)))), by positivity,
    (min_le_right _ _).trans hle, by positivity, ?_⟩
  intro C hL 𝔫 h𝔫 h𝔱 n ℓ P X hX hPa ε hε h16 h5 hsize R V V' B' B hreal
  have hle₁ : min c' c'' ≤ c' := min_le_left _ _
  have hle₂ : min c' c'' ≤ c'' := min_le_right _ _
  have hM : (1 : ℝ) ≤ C.M := by exact_mod_cast (Nat.one_le_iff_ne_zero.2 (pow_pos C.L_pos _).ne')
  obtain ⟨hsM, hsδ, -⟩ := Label.le_of_labelDataSize_le hε.le hsize
  simp only [le_min_iff] at hsM hsδ
  obtain ⟨-, hsMq, hsMr⟩ := hsM
  rw [le_div_iff₀ (by positivity)] at hsMr
  obtain ⟨W, hW, hWreg⟩ := H C hL 𝔫 h𝔫 h𝔱 n ℓ P X hX hPa ε hε (h16.trans (by linarith))
    (h5.trans (by linarith)) (hsize.trans ((min_le_left _ _).trans (min_le_left _ _))) R V V' B' B
    hreal
  -- at the last stage the data are `W`
  have hdepth : P.oldOrder n + P.depth = n := by
    have := hX.isActive.depth_lt
    unfold OperationParams.oldOrder
    omega
  have hWd : hX.realLabelData hL 𝔫 W B P.depth = W := hX.realLabelData_of_not_lt hL 𝔫 (by omega)
  have hWr := hWreg P.depth hdepth.le
  rw [hWd] at hWr
  have haS : 0 ≤ 2 * P.aStar := by linarith
  have h := Href C hL 𝔫 h𝔫 h𝔱 n ℓ P X hX ε hε (h16.trans (by linarith)) (h5.trans (by linarith)) V
    hreal.plaqSmallOn R B' (P.δ'_pos n).le hreal.box _ W hW haS hWr
  -- the smallness of `α = B₃ B₈ M⁶ ε`
  have hα : (C.L : ℝ) ^ 2 * (K.B₃ * B₈ * (C.M : ℝ) ^ 6 * ε) ≤
      min (regAvgSmallConst G r L) (K.εStar Kd eMc / 2) := by
    have h6 : (C.M : ℝ) ^ 6 * ε ≤ q :=
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hM (by norm_num)) hε.le).trans hsMq
    rw [hq, le_div_iff₀ (by positivity)] at h6
    rw [h𝔫.L_eq]
    exact (le_of_eq (by ring)).trans h6
  refine ⟨W, hW, hWreg, h, fun F hF ↦ ?_⟩
  rw [Label.IsSmallOld.realLabelConfig, hWd] at hF
  refine h.exists_isTwoMinimisersSetting h𝔫 h𝔱 hs (by linarith) (by rw [hPa]; linarith) ?_ ?_ ?_ hF
  · exact hα.trans ((min_le_left _ _).trans_eq (by rw [h𝔫.r_eq, h𝔫.L_eq]))
  · linarith [hα.trans (min_le_right _ _)]
  · rw [hPa]
    nlinarith [hsδ.1.2]

end Main

end CoreLean.WilsonLoop
