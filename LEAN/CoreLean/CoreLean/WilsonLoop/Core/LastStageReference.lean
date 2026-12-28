module

public import CoreLean.WilsonLoop.Core.AwayFromOldRegion
public import CoreLean.WilsonLoop.Core.BoxGaugeAt
public import CoreLean.WilsonLoop.Core.ChainHalfDataGauge
public import CoreLean.WilsonLoop.Core.DeepMembership
public import CoreLean.WilsonLoop.Core.DeepMembershipPairs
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
  with the numbers of `prop:box-pair`.

That the data `W` are regular as well, so that `U^♮_0` is a reference field in the sense of
`Label.IsSmallOld.LastStageReference`, is
`HasSupportMovedMinimiser.exists_lastStageReference_of_isRealFields` in
`Core/LabelDataRealExists.lean`.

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
`prop:box-pair`).  Let `K` and `Kd` be numbers of `thm:minimiser` and
`lem:support-moved-minimiser`, `M_c ≥ L R₂ M₁`, and `c₉`, `B₈`, `c₁₀` numbers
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
    (hK : K.IsMinimalOrbit hr hG)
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
  obtain ⟨c, C', hcle, -, hb', hl⟩ := hS.exists_isBoxLandauConstants hL28 hK hMc hc.one_le hb
  obtain ⟨a₀, ha₀, ha₀', H₀⟩ := hS.exists_isBoxPairCentreAt hL28 hK hMc hc hb'
  obtain ⟨a₁, ha₁, -, H₁⟩ := hS.exists_isBoxGaugeAt hL28 hK hMc hc hb' hl
  obtain ⟨a₂, b₂, C₂, ha₂, -, hb₂, hC₂, H₂⟩ := hS.exists_boxPairProperty hL28 hK hMc hc hb'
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

end Main

end CoreLean.WilsonLoop
