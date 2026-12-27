module

public import CoreLean.WilsonLoop.Core.AwayFromOldPlaquettes
public import CoreLean.WilsonLoop.Core.LabelDataComplex
public import CoreLean.WilsonLoop.Core.LabelDataStages
public import CoreLean.WilsonLoop.Core.LastStageReference
public import CoreLean.WilsonLoop.Core.LastStageRegular

/-!
# The data of the label at a real pair — `lem:label-data-real`

`lem:label-data-real` of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`): for the fields of a
small and old component with the bounds which the tests of the operation give, the data
`𝖵^{(m)}_X[U]` are regular with the constant `2a_⋆` at every stage `m`, and the plaquettes of the
configurations `c^{(m)}_X[U]` with corners in `𝖷_⋆` are small with the couplings.

`lem:label-data-complex` takes its real centre from this lemma.  With it that lemma
(`HasSupportMovedMinimiser.exists_labelData_complex`, for a given centre) has the hypotheses of the
Core: `HasSupportMovedMinimiser.exists_labelData_complex_of_isRealFields`.

## Main statements

* `CoreLean.WilsonLoop.HasSupportMovedMinimiser.exists_lastStageReference_of_isRealFields`: the
  data of the last stage exist and are regular, with the reference field `U^♮_0`.
* `CoreLean.WilsonLoop.HasSupportMovedMinimiser.exists_realLabelData`: **the lemma, both parts**.
* `CoreLean.WilsonLoop.HasSupportMovedMinimiser.exists_isRegularData_realLabelData`: the part (i).
* `CoreLean.WilsonLoop.HasSupportMovedMinimiser.exists_labelData_complex_of_isRealFields`:
  `lem:label-data-complex`.

## Implementation notes

* **The proof** is that of the Core, one induction downwards over the stages for the parts (i) and
  (ii) (`Label.IsSmallOld.exists_realLabelData_of_lastStage`): the part (i) for `m` uses the bound
  (ii) of the plaquettes of `c^{(m+1)}_X[U]`.
* **The last stage.**  For (ii) at `m = N` the Core applies `lem:join-plaquettes` to `c^{(N)}_X[U]`
  and the minimiser for the data with `1` in `W_h^{∼2}`.  Here `c^{(N)}_X[U]` is compared with the
  field `U^♮_0` of the box by `lem:two-minimisers`(ii), as in the proof of `prop:last-tests`
  (`Label.IsSmallOld.LastStageReference.plaqDev_le_of_subset_stageLocalSeq_Ω`).
* **`lem:two-minimisers`(ii)** is a hypothesis, `MinimiserConstants.TwoMinimisersComparison`; it
  holds for the numbers of `MinimiserConstants.eventually_exists_twoMinimisersComparison`.

## References

* Core, `lem:label-data-real`, `lem:label-data-complex`, `def:label-data`, `def:box-fluctuation`(v),
  `eq:box-general-smallness`, `eq:a-star`, `thm:minimiser`(i), `lem:two-minimisers`(ii).
-/

@[expose] public section

open Finset Filter Topology

open scoped Matrix.Norms.L2Operator

namespace CoreLean.WilsonLoop

open GaugeGroup Label.IsSmallOld

variable {N : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier]

local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

omit [CompactSpace G.carrier] in
/-- **The data of the last stage at a real pair have values in `G`** (Core, `def:label-data`(i)):
if `V` has values in `G`, `B'` values in `𝔤` and `V_0` values in `G` on `𝐁_0`, then `𝖵^{(N)}_X`
are data with values in `G`. -/
theorem Label.IsSmallOld.exists_toComplex_eq_lastStageData {C : CubeSystem} {n : ℕ} {ℓ : Label C n}
    {P : OperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : ℓ.IsSmallOld P X)
    (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G) (V : GField G (C.cellNum n))
    {V₀ : ComplexData N C.toScales}
    {B' : ∀ i, Fin 4 × Site (C.cellNum i) → Matrix (Fin N) (Fin N) ℂ}
    (hV₀ : ∀ i (hi : i ≤ C.k), ∀ b ∈ hX.boxBonds hL i hi, V₀ i b.1 b.2 ∈ G.carrier)
    (hB' : ∀ i (hi : i ≤ C.k), ∀ b ∈ hX.boxBonds hL i hi, B' i b ∈ G.lie)
    (F : Data G C.toScales) :
    ∃ W : Data G C.toScales,
      W.toComplex = hX.lastStageData hL 𝔫 V.toConfig V₀ B' F.toComplex := by
  have h (i : ℕ) (μ : Fin 4) (y : Site (C.cellNum i)) :
      hX.lastStageData hL 𝔫 V.toConfig V₀ B' F.toComplex i μ y ∈ G.carrier := by
    by_cases hi : i ≤ C.k
    swap
    · exact Set.mem_of_eq_of_mem (congrFun₂ (LayerValues.piecewise_apply_of_not_le hi) μ y)
        G.carrier.one_mem
    unfold Label.IsSmallOld.lastStageData
    by_cases hb : (μ, y) ∈ hX.stageDataBonds hL 𝔫 P.depth i hi
    swap
    · rw [ComplexData.piecewise_apply_of_notMem hi hb]
      exact G.carrier.one_mem
    rw [ComplexData.piecewise_apply_of_mem hi hb]
    by_cases hB : (μ, y) ∈ hX.boxBonds hL i hi
    · rw [ComplexData.piecewise_apply_of_mem hi hB]
      exact G.carrier.mul_mem (RelativeAverage.exp_mem_of_lie G (hB' i hi _ hB)) (hV₀ i hi _ hB)
    rw [ComplexData.piecewise_apply_of_notMem hi hB]
    by_cases hW : (μ, y) ∈ C.bondsMeeting i hi (ℓ.oldNbhd X (P.oldOrder n) 1)
    · rw [ComplexData.piecewise_apply_of_mem hi hW]
      exact (F i μ y).2
    rw [ComplexData.piecewise_apply_of_notMem hi hW]
    obtain h | ⟨b', -, h⟩ := hX.complexStraightData_eq_one_or_of_mem_stageDataBonds hL 𝔫 hb hB hW
    · exact (h V.toConfig) ▸ G.carrier.one_mem
    · exact (h V.toConfig) ▸ (V b'.1 b'.2).2
  exact ⟨fun i μ y ↦ ⟨_, h i μ y⟩, rfl⟩

omit [CompactSpace G.carrier] in
/-- **The data of the last stage on the bonds with an end in `W_h^{∼1}`** are those of the field
`F` of the label (Core, `def:label-data`(i)). -/
theorem Label.IsSmallOld.eq_of_toComplex_eq_lastStageData {C : CubeSystem} {n : ℕ} {ℓ : Label C n}
    {P : OperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : ℓ.IsSmallOld P X)
    {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G} {V : GField G (C.cellNum n)}
    {V₀ : ComplexData N C.toScales}
    {B' : ∀ i, Fin 4 × Site (C.cellNum i) → Matrix (Fin N) (Fin N) ℂ} {F W : Data G C.toScales}
    (hW : W.toComplex = hX.lastStageData hL 𝔫 V.toConfig V₀ B' F.toComplex) {i : ℕ} {hi : i ≤ C.k}
    {b : Fin 4 × Site (C.cellNum i)} (hb : b ∈ hX.stageDataBonds hL 𝔫 P.depth i hi)
    (hbW : b ∈ C.bondsMeeting i hi (ℓ.oldNbhd X (P.oldOrder n) 1)) :
    W i b.1 b.2 = F i b.1 b.2 := by
  have h : (W i b.1 b.2 : GLN) = _ := congrFun₂ (congrFun hW i) b.1 b.2
  rw [Label.IsSmallOld.lastStageData, ComplexData.piecewise_apply_of_mem hi hb,
    ComplexData.piecewise_apply_of_notMem hi fun h ↦ ((hX.mem_boxBonds hL).1 h).2.2 hbW,
    ComplexData.piecewise_apply_of_mem hi hbW] at h
  exact Subtype.ext h

section Main

variable [NeZero N] {r : ℝ} {hr : G.IsLogRadius r} {hG : G.LieInput} {L : ℕ}
  {K : MinimiserConstants G r L} {Kd Kd' : BackgroundFieldNumbers} {eMc : ℕ}
  {Q : LocalisedBackgroundConstants} {c₉ B₈ c₁₀ C₁₄ c₁₀' c₁₄ C₂₄ : ℝ}

/-- **The data of the last stage at a real pair, and their reference field** (Core,
`lem:label-data-real`(i) for `m = N`).  Let `K` and `Kd` be numbers of `thm:minimiser` and
`lem:support-moved-minimiser`, `M_c ≥ L R₂ M₁`, and `c₉`, `B₈`, `c₁₀` numbers of `prop:free-data`
and `prop:box-general`.  There are `0 < c₁₀' ≤ c₁₀` and `C₀ ≥ 0`, and for every `a > 0` a number
`c > 0`, which do not depend on `M`, the lattice, the label and the fields, with the following
property.  Let `X` be small and old and `a_⋆ = a`, let `ε` satisfy
`eq:box-general-smallness` with `c₁₀'`, let the fields have the bounds of the lemma
(`IsRealFields`), and let `M⁷ε ≤ c` and `δ'_n ≤ c`.  Then the data of the last stage have values `W`
in `G` and are regular with the constant `2a_⋆`, and `U^♮_0` (`Label.boxReferenceField`) is a
reference field for them (`Label.IsSmallOld.LastStageReference`), with `α = B₃ B₈ M⁶ ε`,
`δ = δ'_n` and `ϑ = C₀ M⁷ L^{-N} ε`, `N` the depth of the operation. -/
theorem HasSupportMovedMinimiser.exists_lastStageReference_of_isRealFields (hL28 : 28 ≤ L)
    (hK : K.IsMinimalOrbit hr hG) (hS : HasSupportMovedMinimiser K hr hG Kd)
    (hMc : L * K.R₂ * K.M₁ ≤ L ^ eMc)
    (hc : K.IsFreeDataConstants hr hG eMc c₉ B₈)
    (hb : K.IsBoxGeneralConstants hr hG eMc c₉ B₈ c₁₀ C₁₄) :
    ∃ c₁₀' C₀ : ℝ, 0 < c₁₀' ∧ c₁₀' ≤ c₁₀ ∧ 0 ≤ C₀ ∧ ∀ a : ℝ, 0 < a → ∃ c : ℝ, 0 < c ∧
      ∀ (C : CubeSystem) (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G),
      𝔫.MinimiserSetting K hr hG eMc → 𝔫.UsesMeanTransports →
      ∀ (n : ℕ) (ℓ : Label C n) (P : ROperationParams) (X : Finset (C.pi n ℓ.ord_le).Idx)
        (hX : ℓ.IsSmallOld P.toOperationParams X), P.aStar = a →
      ∀ ε : ℝ, 0 < ε → (C.M : ℝ) ^ 16 * ε ≤ 5 * c₁₀' → (C.M : ℝ) ^ 5 * C.R n * ε ≤ 5 * c₁₀' →
      (C.M : ℝ) ^ 7 * ε ≤ c → P.δ' n ≤ c →
      ∀ (R : SignedPerm (Fin 4)) (V : GField G (C.cellNum n)) (F : Data G C.toScales)
        (B' : ∀ i, Fin 4 × Site (C.cellNum i) → Matrix (Fin N) (Fin N) ℂ)
        (B : ℓ.StageCoordinates P.toOperationParams X 𝔫.cubeTest.hG),
      hX.IsRealFields hL 𝔫 ε V F B' B →
      ∃ W : Data G C.toScales,
        W.toComplex = hX.lastStageDataAt hL 𝔫 K Kd c₉ B₈ ε R V V.toConfig B'
              F.toComplex ∧
        hX.LastStageReference hL 𝔫 (K.B₃ * B₈ * (C.M : ℝ) ^ 6 * ε) (2 * P.aStar) (P.δ' n)
          (C₀ * ((C.M : ℝ) ^ 7 * ((C.L : ℝ) ^ P.depth)⁻¹ * ε)) B' W
          (ℓ.boxReferenceField P X 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) V) := by
  obtain ⟨c₁, C₀, hc₁, hle, hC₀, H⟩ := hS.exists_lastStageFields hL28 hK hMc hc hb
  obtain ⟨c₂, A, hc₂, hA, hreg⟩ := LastStageFields.exists_isRegularData hr hG L
  refine ⟨c₁, C₀, hc₁, hle, hC₀, fun a ha ↦ ?_⟩
  have hB₃ := K.B₃_pos
  have hB₈ : 0 < B₈ := zero_lt_one.trans_le hc.one_le
  have hA₀ : 0 < A := zero_lt_one.trans_le hA
  have ev (c : ℝ) {b : ℝ} (hb : 0 < b) : ∀ᶠ x in 𝓝[>] (0 : ℝ), c * x ≤ b :=
    nhdsWithin_le_nhds (eventually_const_mul_le_nhds_zero c hb)
  obtain ⟨c, hc₀, h₁, h₂, h₃, h₄⟩ :=
    ((eventually_mem_nhdsWithin (s := Set.Ioi (0 : ℝ))).and <|
      (ev (K.B₃ * B₈) hc₂).and <| (ev 1 hc₂).and <|
      (ev (A * (K.B₃ * B₈ + 1)) (by positivity : 0 < 2 * a)).and (ev (4 * (1 + C₀)) ha)).exists
  refine ⟨c, hc₀, ?_⟩
  intro C hL 𝔫 h𝔫 h𝔱 n ℓ P X hX hPa ε hε h16 h5 h7 hδ R V F B' B hF
  obtain ⟨href, H⟩ := H C hL 𝔫 h𝔫 h𝔱 n ℓ P X hX ε hε h16 h5 V hF.plaqSmallOn R
  obtain ⟨W, hW⟩ := hX.exists_toComplex_eq_lastStageData hL 𝔫 V
    (V₀ := ℓ.boxPairReferenceAt P X 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10)
      (ℓ.boxPairCentreAt P X 𝔫 R c₉ B₈ (Kd.trivialRadius K.a₁v) Kd.B₆ ε V) V.toConfig)
    (fun i hi b hb ↦ (href i hi b hb) ▸ SetLike.coe_mem _)
    (fun i hi b hb ↦ (hF.box i hi b hb).1) F
  have hdata (i : ℕ) (b : Fin 4 × Site (C.cellNum i)) :
      (W i b.1 b.2 : GLN) = _ := congrFun₂ (congrFun hW i) b.1 b.2
  have hM : (1 : ℝ) ≤ C.M := by exact_mod_cast (Nat.one_le_iff_ne_zero.2 (pow_pos C.L_pos _).ne')
  have h6 : (C.M : ℝ) ^ 6 * ε ≤ c :=
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hM (by norm_num)) hε.le).trans h7
  have hϑ : C₀ * ((C.M : ℝ) ^ 7 * ((C.L : ℝ) ^ P.depth)⁻¹ * ε) ≤ C₀ * ((C.M : ℝ) ^ 7 * ε) :=
    mul_le_mul_of_nonneg_left (C.toScales.mul_inv_pow_mul_le (by positivity) hε.le _) hC₀
  have hfields := H B' (P.δ'_pos n).le hF.box W (fun i hi b hb hbB ↦ by
      rw [hdata, Label.IsSmallOld.lastStageData, ComplexData.piecewise_apply_of_mem hi hb,
        ComplexData.piecewise_apply_of_mem hi hbB]
      exact congrArg _ (href i hi b hbB)) fun i hi b hb hbB hbW ↦ by
      rw [hdata, Label.IsSmallOld.lastStageData, ComplexData.piecewise_apply_of_mem hi hb,
        ComplexData.piecewise_apply_of_notMem hi hbB,
        ComplexData.piecewise_apply_of_notMem hi hbW]
  have hα : K.B₃ * B₈ * (C.M : ℝ) ^ 6 * ε ≤ K.B₃ * B₈ * c := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left h6 (by positivity)
  have hreg := hreg h𝔫 hfields (hα.trans h₁) (hδ.trans (by linarith)) hF.isRegularData
    fun i hi b hb hbW ↦ hX.eq_of_toComplex_eq_lastStageData hW hb hbW
  refine ⟨W, hW, { toLastStageFields := hfields
                   a_nonneg := by linarith
                   isRegularData := hreg.mono (max_le ?_ ?_) }⟩
  · have := mul_le_mul_of_nonneg_left (add_le_add hα hδ) hA₀.le
    rw [hPa]
    linarith
  · have := hϑ.trans (mul_le_mul_of_nonneg_left h7 hC₀)
    rw [hPa]
    linarith

/-- **The data of the label at a real pair** (Core, `lem:label-data-real`). Let `K` and `Kd` be
numbers of `thm:minimiser` and `lem:support-moved-minimiser`, and `c₉`, `B₈`, `c₁₀` numbers of
`prop:free-data` and `prop:box-general`. There are `a₀ > 0` (the `a_∘` of `eq:a-star`), `δ > 0` and
`C_X ≥ 1`, and for every `a_⋆ ≤ a₀` numbers `0 < c₁₀' ≤ c₁₀` and `c_X > 0`, which do not depend on
`M`, on the lattice, on the label or on the fields, with the following property. Let `X` be small
and old, let `ε` satisfy `eq:box-general-smallness` with `c₁₀'`, let the fields have the bounds of
the lemma (`IsRealFields`), and let their size be at most `c_X` (`labelDataSize`). Then the data of
the last stage at the pair, formed with `V = M^n(U)`, `V_0[U]`, `B'` and `F`, have values `W` in
`G`, and for every stage `m`

* (i) the data `𝖵^{(m)}_X[U]` are regular on `X` with the constant `2a_⋆`;
* (ii) at every plaquette `p` with its corners in `𝖷_⋆`, for the lowest index `j_m(p)` of a layer of
  `𝒮^X_m` which contains a corner of `p`, `|c^{(m)}_X[U](∂p) - 1|` is at most
  `C_X (a₀/a_{j_m(p)})²` times the size of the stage `m` (`labelDataSizeFrom`).

**Notes.**

* **The condition on the size** replaces `t_X ≤ c_X`, which it implies for a suitable `c_X`
  (`labelDataSize`).  It contains the condition `δ'_j ≤ c_sc` of the Core.
* **The rate** `δ` of `labelDataSize` is `δ₂/8` in the Core, with the rate `δ₂` of
  `thm:background-field`.  Here some `δ > 0` is claimed, which is slightly weaker: a smaller `δ`
  makes the condition on the size stronger and the bound (ii) weaker.  In the use the size is small
  with the couplings for every fixed `δ`.
* **The second half of (i)**, `c^{(m)}_X[U] ∈ 𝔘_X(2B₃a_⋆)`, follows from the first, by
  `HistoryTests.MinimiserSetting.realLabelConfig_mem_regularFields`.
* **The bound of (ii)** is `t_N + C_pC_cK_sc ∑_{j=h+m}^{n-1} δ'_j` in the Core, with explicit
  constants which depend on `L` and `G`.  Here they are one number `C_X`, chosen before `a_⋆`.
* **The second inequality of (ii)**, that the bound of the stage `m` is at most that of `m = 0`, is
  `labelDataSizeFrom_le`.
* **`lem:two-minimisers`(ii)** enters as the hypothesis `hQ`.
* **The proof of (ii) for `m = N`** compares `c^{(N)}_X` with the field `U^♮_0` of the box
  (`Label.boxReferenceField`), as `prop:last-tests` does, in place of `lem:join-plaquettes`. -/
theorem HasSupportMovedMinimiser.exists_realLabelData (hK : K.IsMinimalOrbit hr hG)
    (hS : HasSupportMovedMinimiser K hr hG Kd)
    (hMc : L * K.R₂ * K.M₁ ≤ L ^ eMc)
    (hc : K.IsFreeDataConstants hr hG eMc c₉ B₈)
    (hb : K.IsBoxGeneralConstants hr hG eMc c₉ B₈ c₁₀ C₁₄)
    (hQ : K.TwoMinimisersComparison hr hG eMc Kd' Q) :
    ∃ a₀ δ CX : ℝ, 0 < a₀ ∧ 0 < δ ∧ 1 ≤ CX ∧ ∀ a : ℝ, 0 < a → a ≤ a₀ →
      ∃ c₁₀' cX : ℝ, 0 < c₁₀' ∧ c₁₀' ≤ c₁₀ ∧ 0 < cX ∧
      ∀ (C : CubeSystem) (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G),
      𝔫.MinimiserSetting K hr hG eMc → 𝔫.UsesMeanTransports →
      ∀ (n : ℕ) (ℓ : Label C n) (P : ROperationParams) (X : Finset (C.pi n ℓ.ord_le).Idx)
        (hX : ℓ.IsSmallOld P.toOperationParams X), P.aStar = a →
      ∀ ε : ℝ, 0 < ε → (C.M : ℝ) ^ 16 * ε ≤ 5 * c₁₀' → (C.M : ℝ) ^ 5 * C.R n * ε ≤ 5 * c₁₀' →
      Label.labelDataSize C P n δ ε ≤ cX →
      ∀ (R : SignedPerm (Fin 4)) (V : GField G (C.cellNum n)) (F : Data G C.toScales)
        (B' : ∀ i, Fin 4 × Site (C.cellNum i) → Matrix (Fin N) (Fin N) ℂ)
        (B : ℓ.StageCoordinates P.toOperationParams X 𝔫.cubeTest.hG),
      hX.IsRealFields hL 𝔫 ε V F B' B →
      ∃ W : Data G C.toScales,
        W.toComplex = hX.lastStageDataAt hL 𝔫 K Kd c₉ B₈ ε R V V.toConfig B'
              F.toComplex ∧
        ∀ m, P.oldOrder n + m ≤ n →
          IsRegularData 𝔫.cubeTest.hr (hX.stageLocalSeq hL 𝔫 m) ((C.pi n ℓ.ord_le).unionSites X)
            (hX.realLabelData hL 𝔫 W B m) (2 * P.aStar) ∧
          ∀ p ∈ plaquettesIn (ℓ.oldFarSites P.toOperationParams X),
            (plaqDev ((hX.realLabelConfig hL 𝔫 W B m).extend 1) p : ℝ) ≤
              CX * Label.labelDataSizeFrom C P n δ ε m *
                (C.spacing 0 / C.spacing ((hX.stageLocalSeq hL 𝔫 m).plaqMinLayer p)) ^ 2 := by
  by_cases hL28 : 28 ≤ L
  swap
  · exact ⟨1, 1, 1, one_pos, one_pos, le_rfl, fun a ha _ ↦ ⟨c₁₀, 1, hb.pos, le_rfl, one_pos,
      fun C hL 𝔫 h𝔫 ↦ absurd (h𝔫.L_eq ▸ hL) hL28⟩⟩
  obtain ⟨Cs, cs, hs⟩ := exists_isAxialStraightConstants hr hG
  obtain ⟨c₁₀', C₀, hc₁₀', hle, hC₀, Hlast⟩ :=
    hS.exists_lastStageReference_of_isRealFields hL28 hK hMc hc hb
  obtain ⟨c₁, A, hc₁, hA, Hstep⟩ := exists_realLabelData_of_lastStage hr hG L
  obtain ⟨a₁, s, ha₁, hs₀, hsmall⟩ := K.exists_forall_isLastStageSmall hs Kd' Q eMc
  have hB₃ := K.B₃_pos
  have hB₈ : 0 < B₈ := zero_lt_one.trans_le hc.one_le
  have hCs : 0 < Cs := zero_lt_one.trans_le hs.one_le
  have hA₀ : 0 < A := zero_lt_one.trans_le hA
  have hCc := Q.Cc_nonneg
  have hQs : 0 < 8 * Q.Cs * K.B₃ * Q.aCirc := by
    have := Q.Cs_pos; have := Q.aCirc_pos; positivity
  have ha₁v := K.a₁v_pos
  -- the constants of (ii) at the last stage and of the steps
  set Ct := K.B₃ * B₈ + 40 * Q.Cc * (1 + C₀ + Cs * K.B₃) with hCt
  have hCt₀ : 0 < Ct := by positivity
  set CX := Ct + 10 * Q.Cc * A + 1 with hCX
  have hCX₀ : 0 < CX := by positivity
  refine ⟨min a₁ (min (K.a₁v / 2) (c₁ / (2 * K.B₃))), Q.δ₂ / 4, CX, by positivity,
    div_pos Q.δ₂_pos four_pos, by rw [hCX]; nlinarith [mul_nonneg hCc hA₀.le], fun a ha haa ↦ ?_⟩
  simp only [le_min_iff] at haa
  obtain ⟨haa₁, haa₂, haa₃⟩ := haa
  rw [le_div_iff₀ (by positivity)] at haa₃
  obtain ⟨c₂, hc₂, Hlast⟩ := Hlast a ha
  have ev (c : ℝ) {b : ℝ} (hb : 0 < b) : ∀ᶠ x in 𝓝[>] (0 : ℝ), c * x ≤ b :=
    nhdsWithin_le_nhds (eventually_const_mul_le_nhds_zero c hb)
  obtain ⟨cX, hcX, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩ :=
    ((eventually_mem_nhdsWithin (s := Set.Ioi (0 : ℝ))).and <|
      (ev 1 hc₂).and <| (ev 1 hs₀).and <| (ev C₀ hs₀).and <|
      (ev B₈ (by positivity : 0 < 2 * a)).and <| (ev 1 hc₁).and <| (ev A hQs).and <|
      (ev CX hc₁).and (ev (2 * CX + 4 * A) (by positivity : 0 < 2 * a))).exists
  rw [one_mul] at h₁ h₂ h₅
  refine ⟨c₁₀', cX, hc₁₀', hle, hcX, ?_⟩
  intro C hL 𝔫 h𝔫 h𝔱 n ℓ P X hX hPa ε hε h16 h5 hsize R V F B' B hF
  obtain ⟨hs7, hsn, hsj⟩ := Label.le_of_labelDataSize_le hε.le hsize
  obtain ⟨W, hW, Hr⟩ := Hlast C hL 𝔫 h𝔫 h𝔱 n ℓ P X hX hPa ε hε h16 h5 (hs7.trans h₁)
    (hsn.trans h₁) R V F B' B hF
  -- the factor `L^{-N}` is not used
  have Hr := Hr.mono_ϑ (mul_le_mul_of_nonneg_left
    (C.toScales.mul_inv_pow_mul_le (by positivity) hε.le _) hC₀)
  refine ⟨W, hW, ?_⟩
  have hM : (1 : ℝ) ≤ C.M := by exact_mod_cast (Nat.one_le_iff_ne_zero.2 (pow_pos C.L_pos _).ne')
  have h6 : (C.M : ℝ) ^ 6 * ε ≤ (C.M : ℝ) ^ 7 * ε :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hM (by norm_num)) hε.le
  have hsm := hsmall ha.le haa₁ (α := K.B₃ * B₈ * (C.M : ℝ) ^ 6 * ε) (δ := P.δ' n)
    (ϑ := C₀ * ((C.M : ℝ) ^ 7 * ε)) (by
      have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (h6.trans hs7) hB₈.le) hB₃.le
      nlinarith [mul_le_mul_of_nonneg_left h₄ hB₃.le]) (hsn.trans h₂)
      ((mul_le_mul_of_nonneg_left hs7 hC₀).trans h₃)
  subst hPa
  -- the bound of (ii) at the last stage, and the sizes of the stages
  set E := Real.exp (-(Q.δ₂ / 4 * (C.L * C.M * C.R (P.oldOrder n + 1)))) with hE
  have hE₀ : 0 < E := Real.exp_pos _
  have hE₁ : E ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 (by have := Q.δ₂_pos; positivity))
  set t := Ct * ((C.M : ℝ) ^ 7 * ε + P.δ' n + P.aStar * E) with ht
  have hδn := P.δ'_pos n
  have ht₀ : 0 ≤ t := by positivity
  have hlast : K.B₃ * B₈ * (C.M : ℝ) ^ 6 * ε + 10 * Q.Cc * (P.δ' n + E *
      (2 * (Cs * (K.B₃ * (2 * P.aStar)) + P.δ' n + 2 * (C₀ * ((C.M : ℝ) ^ 7 * ε))))) ≤ t := by
    have e₁ : K.B₃ * B₈ * (C.M : ℝ) ^ 6 * ε ≤ K.B₃ * B₈ * ((C.M : ℝ) ^ 7 * ε) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left h6 (by positivity)
    have e₂ : E * (2 * (P.δ' n + 2 * (C₀ * ((C.M : ℝ) ^ 7 * ε)))) ≤
        2 * (P.δ' n + 2 * (C₀ * ((C.M : ℝ) ^ 7 * ε))) :=
      mul_le_of_le_one_left (by positivity) hE₁
    have e₃ : P.δ' n + E * (2 * (Cs * (K.B₃ * (2 * P.aStar)) + P.δ' n +
        2 * (C₀ * ((C.M : ℝ) ^ 7 * ε)))) ≤
        4 * ((1 + C₀ + Cs * K.B₃) * ((C.M : ℝ) ^ 7 * ε + P.δ' n + P.aStar * E)) := by
      have : 0 ≤ (C.M : ℝ) ^ 7 * ε := by positivity
      have := P.aStar_pos
      have : 0 ≤ C₀ * P.δ' n + C₀ * (P.aStar * E) + Cs * K.B₃ * ((C.M : ℝ) ^ 7 * ε) +
        Cs * K.B₃ * P.δ' n + P.aStar * E := by positivity
      linarith
    have e₄ := mul_le_mul_of_nonneg_left e₃ (by positivity : 0 ≤ 10 * Q.Cc)
    have e₅ : 0 ≤ K.B₃ * B₈ * (P.δ' n + P.aStar * E) := by
      have := P.aStar_pos
      positivity
    rw [ht, hCt]
    linarith
  have hsum (m : ℕ) : t + 10 * Q.Cc * A * ∑ i ∈ Ico (P.oldOrder n + m) n, P.δ' i ≤
      CX * Label.labelDataSizeFrom C P n (Q.δ₂ / 4) ε m := by
    have h₀ : 0 ≤ ∑ i ∈ Ico (P.oldOrder n + m) n, P.δ' i := sum_nonneg fun j _ ↦ (P.δ'_pos j).le
    have h₁ : 0 ≤ (C.M : ℝ) ^ 7 * ε + P.δ' n + P.aStar * E := by
      have := P.aStar_pos
      positivity
    have := mul_nonneg (by positivity : 0 ≤ 10 * Q.Cc * A + 1) h₁
    have := mul_nonneg (by positivity : 0 ≤ Ct + 1) h₀
    rw [Label.labelDataSizeFrom, ← hE, ht, hCX]
    linarith
  have hT : t + 10 * Q.Cc * A * ∑ i ∈ Ico (P.oldOrder n) n, P.δ' i ≤ CX * cX :=
    (hsum 0).trans (mul_le_mul_of_nonneg_left hsize hCX₀.le)
  have Hall := Hstep hQ h𝔫 hX hL (W := W) (B := B) (a := 2 * P.aStar) (t := t) (δ := P.δ')
    (by linarith) (by linarith) (by linarith)
    ((show K.B₃ * (2 * P.aStar) = 2 * K.B₃ * P.aStar by ring) ▸ hsm.isOperationClass)
    hF.norm_coord_le (fun j hj hjn ↦ ?_) ht₀ (hT.trans h₇) Hr.isRegularData fun p hp ↦ ?_
  · exact fun m hm ↦ ⟨(Hall m hm).1, fun p hp ↦ ((Hall m hm).2 p hp).trans
      (mul_le_mul_of_nonneg_right (hsum m) (sq_nonneg _))⟩
  · have := mul_le_mul_of_nonneg_left (hsj j hj hjn) hA₀.le
    exact ⟨(hsj j hj hjn).trans h₅, this.trans h₆, by linarith⟩
  · have hpX := plaquettesIn_mono (filter_subset _ _) hp
    refine (Hr.plaqDev_le_of_subset_stageLocalSeq_Ω h𝔫 h𝔱 hQ hs hsm
      (SupportField.restrict_extend _ _) hpX (fun h ↦ ?_) fun x hx ↦ ?_).trans
        (mul_le_mul_of_nonneg_right hlast (sq_nonneg _))
    · have := (mem_filter.1 ((mem_plaquettesIn.1 hp).2 (mem_plaqCorners_self ..))).2 _
        (h (mem_plaqCorners_self ..))
      rw [Blocks.dinf_self] at this
      omega
    · exact (DomainSeq.mem_toDomSeq_Ω _).1 (((hX.stageLocalSeq hL 𝔫 P.depth).toDomSeq.mem_iff x _).2
        (DomainSeq.plaqMinLayer_le_sc _ hx))

/-- **The data of the label at a real pair are defined and regular** (Core,
`lem:label-data-real`(i)): the first part of `exists_realLabelData`. -/
theorem HasSupportMovedMinimiser.exists_isRegularData_realLabelData (hK : K.IsMinimalOrbit hr hG)
    (hS : HasSupportMovedMinimiser K hr hG Kd)
    (hMc : L * K.R₂ * K.M₁ ≤ L ^ eMc)
    (hc : K.IsFreeDataConstants hr hG eMc c₉ B₈)
    (hb : K.IsBoxGeneralConstants hr hG eMc c₉ B₈ c₁₀ C₁₄)
    (hQ : K.TwoMinimisersComparison hr hG eMc Kd' Q) :
    ∃ a₀ δ : ℝ, 0 < a₀ ∧ 0 < δ ∧ ∀ a : ℝ, 0 < a → a ≤ a₀ → ∃ c₁₀' cX : ℝ, 0 < c₁₀' ∧ c₁₀' ≤ c₁₀ ∧
      0 < cX ∧ ∀ (C : CubeSystem) (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G),
      𝔫.MinimiserSetting K hr hG eMc → 𝔫.UsesMeanTransports →
      ∀ (n : ℕ) (ℓ : Label C n) (P : ROperationParams) (X : Finset (C.pi n ℓ.ord_le).Idx)
        (hX : ℓ.IsSmallOld P.toOperationParams X), P.aStar = a →
      ∀ ε : ℝ, 0 < ε → (C.M : ℝ) ^ 16 * ε ≤ 5 * c₁₀' → (C.M : ℝ) ^ 5 * C.R n * ε ≤ 5 * c₁₀' →
      Label.labelDataSize C P n δ ε ≤ cX →
      ∀ (R : SignedPerm (Fin 4)) (V : GField G (C.cellNum n)) (F : Data G C.toScales)
        (B' : ∀ i, Fin 4 × Site (C.cellNum i) → Matrix (Fin N) (Fin N) ℂ)
        (B : ℓ.StageCoordinates P.toOperationParams X 𝔫.cubeTest.hG),
      hX.IsRealFields hL 𝔫 ε V F B' B →
      ∃ W : Data G C.toScales,
        W.toComplex = hX.lastStageDataAt hL 𝔫 K Kd c₉ B₈ ε R V V.toConfig B'
              F.toComplex ∧
        ∀ m, P.oldOrder n + m ≤ n →
          IsRegularData 𝔫.cubeTest.hr (hX.stageLocalSeq hL 𝔫 m) ((C.pi n ℓ.ord_le).unionSites X)
            (hX.realLabelData hL 𝔫 W B m) (2 * P.aStar) := by
  obtain ⟨a₀, δ, CX, ha₀, hδ, -, h⟩ := hS.exists_realLabelData hK hMc hc hb hQ
  refine ⟨a₀, δ, ha₀, hδ, fun a ha haa ↦ ?_⟩
  obtain ⟨c₁, cX, hc₁, hc₁le, hcX, h⟩ := h a ha haa
  refine ⟨c₁, cX, hc₁, hc₁le, hcX, fun C hL 𝔫 h𝔫 h𝔱 n ℓ P X hX hPa ε hε h16 h5 hs R V F B'
    B hF ↦ ?_⟩
  obtain ⟨W, hW, h⟩ := h C hL 𝔫 h𝔫 h𝔱 n ℓ P X hX hPa ε hε h16 h5 hs R V F B' B hF
  exact ⟨W, hW, fun m hm ↦ (h m hm).1⟩

/-- **The data of the label at a complex pair** (Core, `lem:label-data-complex`), with the
hypotheses of `lem:label-data-real` on the real fields: `exists_labelData_complex` at the centre
which `lem:label-data-real`(i) gives.  There are `K_⋄, C_gm ≥ 1`, `a₀ > 0` and `δ > 0`, and for
every `a_⋆ ≤ a₀` numbers `0 < c₁₀'' ≤ min (c₁₀, c₁₀')`, `c_X > 0` and `c_⋄ > 0`, with the following
property.  Let `ε` satisfy `eq:box-general-smallness` with `c₁₀''`, and let `V`, `F`, `B'_r` and
`(g_jB_{j,r})_j` be as in `lem:label-data-real`, of size at most `c_X`.  Then there is a real centre
`Z` with these fields, whose data are regular with the constant `2a_⋆` at every stage.  For
`0 < r_⋄ ≤ ε` with `K_⋄^{N+1}(1 + C₂₄M⁷)r_⋄ ≤ c_⋄`, at every point of `𝒫` (`IsNearRealFields`) the
objects of `def:label-data` are defined, and every stage `m` is a move of the stage `m` of the
centre with the bound `b_m = K_⋄^{N+1-m}(1 + C₂₄M⁷)r_⋄`. -/
theorem HasSupportMovedMinimiser.exists_labelData_complex_of_isRealFields
    (hK : K.IsMinimalOrbit hr hG) (hS : HasSupportMovedMinimiser K hr hG Kd)
    (hMc : L * K.R₂ * K.M₁ ≤ L ^ eMc)
    (hc : K.IsFreeDataConstants hr hG eMc c₉ B₈)
    (hb : K.IsBoxGeneralConstants hr hG eMc c₉ B₈ c₁₀ C₁₄) (hc₁₀' : 0 < c₁₀') (hc₁₄ : 0 < c₁₄)
    (hC₂₄ : 1 ≤ C₂₄) (hbox : K.IsBoxPairConstants hr hG Kd eMc c₉ B₈ c₁₀' c₁₄ C₂₄)
    (hQ : K.TwoMinimisersComparison hr hG eMc Kd' Q) :
    ∃ Kc Cgm a₀ δ : ℝ, 1 ≤ Kc ∧ 1 ≤ Cgm ∧ 0 < a₀ ∧ 0 < δ ∧ ∀ a : ℝ, 0 < a → a ≤ a₀ →
      ∃ c₁₀'' cX c : ℝ, 0 < c₁₀'' ∧ c₁₀'' ≤ c₁₀ ∧ c₁₀'' ≤ c₁₀' ∧ 0 < cX ∧ 0 < c ∧
      ∀ (C : CubeSystem) (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G),
      𝔫.MinimiserSetting K hr hG eMc → 𝔫.UsesMeanTransports →
      ∀ (n : ℕ) (ℓ : Label C n) (P : ROperationParams) (X : Finset (C.pi n ℓ.ord_le).Idx)
        (hX : ℓ.IsSmallOld P.toOperationParams X), P.aStar = a →
      ∀ ε : ℝ, 0 < ε → (C.M : ℝ) ^ 16 * ε ≤ 5 * c₁₀'' → (C.M : ℝ) ^ 5 * C.R n * ε ≤ 5 * c₁₀'' →
      Label.labelDataSize C P n δ ε ≤ cX →
      ∀ (R : SignedPerm (Fin 4)) (V : GField G (C.cellNum n)) (F : Data G C.toScales)
        (Br : ∀ i, Fin 4 × Site (C.cellNum i) → Matrix (Fin N) (Fin N) ℂ)
        (Ar : ℓ.StageCoordinates P.toOperationParams X 𝔫.cubeTest.hG),
      hX.IsRealFields hL 𝔫 ε V F Br Ar →
      ∃ Z : ℓ.RealCentre P.toOperationParams X 𝔫.cubeTest.hG,
        Z.data.toComplex = hX.lastStageDataAt hL 𝔫 K Kd c₉ B₈ ε R V V.toConfig Br
              F.toComplex ∧
        Z.coord = Ar ∧ hX.IsRegularCentre hL 𝔫 Kd (2 * a) Z ∧
        ∀ rc : ℝ, 0 < rc → rc ≤ ε →
          Kc ^ (P.depth + 1) * ((1 + C₂₄ * (C.M : ℝ) ^ 7) * rc) ≤ c →
          ∀ Vn B A, hX.IsNearRealFields hL V Br Ar rc Vn B A →
            hX.IsLabelDataDefined hL 𝔫 Z (hX.lastStageDataAt hL 𝔫 K Kd c₉ B₈ ε R V Vn B
                  F.toComplex) A ∧
            ∀ m ≤ P.depth, hX.IsMovedStage hL 𝔫 Z (hX.lastStageDataAt hL 𝔫 K Kd c₉ B₈ ε R V Vn B
                  F.toComplex) A Kd.B₆ Cgm m
              (Kc ^ (P.depth + 1 - m) * ((1 + C₂₄ * (C.M : ℝ) ^ 7) * rc)) := by
  obtain ⟨a₀, δ, ha₀, hδ, hreal⟩ := hS.exists_isRegularData_realLabelData hK hMc hc hb hQ
  obtain ⟨Kc, Cgm, c₀, hKc, hCgm, hc₀, hcomplex⟩ :=
    hS.exists_labelData_complex hK hMc hc₁₄ hC₂₄ hbox
  have hC₀ : 0 < C₂₄ := zero_lt_one.trans_le hC₂₄
  refine ⟨Kc, Cgm, min a₀ (c₀ / 2), δ, hKc, hCgm, by positivity, hδ, fun a ha haa ↦ ?_⟩
  obtain ⟨c₁, cX, hc₁, hc₁le, hcX, hreal⟩ := hreal a ha (haa.trans (min_le_left _ _))
  obtain ⟨c, hc', hcomplex⟩ := hcomplex a ha (by linarith [haa.trans (min_le_right _ _)])
  refine ⟨min c₁ c₁₀', min cX (min c₀ (c₀ / C₂₄)), c, by positivity,
    (min_le_left _ _).trans hc₁le, min_le_right _ _, by positivity, hc', ?_⟩
  intro C hL 𝔫 h𝔫 h𝔱 n ℓ P X hX hPa ε hε h16 h5 hsize R V F Br Ar hF
  simp only [le_min_iff] at hsize
  obtain ⟨hsX, hs₀, hs₂₄⟩ := hsize
  obtain ⟨-, hδn, hδj⟩ := Label.le_of_labelDataSize_le hε.le hs₀
  have hM₇ := (Label.le_of_labelDataSize_le hε.le hs₂₄).1
  rw [le_div_iff₀' hC₀, ← mul_assoc] at hM₇
  obtain ⟨W, hW, hreg⟩ := hreal C hL 𝔫 h𝔫 h𝔱 n ℓ P X hX hPa ε hε
    (h16.trans (by linarith [min_le_left c₁ c₁₀'])) (h5.trans (by linarith [min_le_left c₁ c₁₀']))
    hsX R V F Br Ar hF
  subst hPa
  obtain ⟨Z, hZW, rfl, hZ⟩ := hX.exists_isRegularCentre hL 𝔫 Kd hreg
  subst hZW
  obtain ⟨t, ht⟩ := h𝔫.exists_ofRetained_eq h𝔱.usesAxialOrMeanTransports
  refine ⟨Z, hW, rfl, hZ, fun rc hrc hrcε hb₀ Vn B A hnear ↦ ?_⟩
  exact hcomplex C hL 𝔫 h𝔫.toUsesMinimiserConstants h𝔫.eMc_le_eM₂ t ht.symm n ℓ P X hX ε rc hrc hrcε
    (h16.trans (by linarith [min_le_right c₁ c₁₀'])) (h5.trans (by linarith [min_le_right c₁ c₁₀']))
    hM₇ V hF.plaqSmallOn R F.toComplex Br
    (fun i hi b hb ↦ ⟨(hF.box i hi b hb).1, (hF.box i hi b hb).2.trans hδn⟩) Z hW hZ
    (fun m hm ↦ (hF.norm_coord_le m hm).trans (hδj _ (Nat.le_add_right _ _) hm)) hb₀ Vn B A hnear

end Main

end CoreLean.WilsonLoop
