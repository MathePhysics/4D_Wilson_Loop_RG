module

public import CoreLean.WilsonLoop.Core.BodyCentres
public import CoreLean.WilsonLoop.Core.LabelDataRealExists
public import CoreLean.WilsonLoop.Core.PairLayerAverages
public import CoreLean.WilsonLoop.Core.WilsonPart

/-!
# The Wilson part at a pair: the averages and `c^{(0)}_X` — `lem:wilson-configurations`

Core, `Continuum Limit Drafts/BALABAN_CORE.tex`, `def:wilson-part`, `lem:wilson-configurations`.
Let `(𝐔, 𝐉)`, `𝐔 = e^{ia₀A'}U`, be a pair with the explicit conditions (E1) and (E3) of
`def:evaluation-pairs` for the new label, on a domain which contains `𝖻_X^{∼2}`.  All that the
configurations of the Wilson part of `X` read of `𝐔` are its averages, on the bonds of the order `n`
in `X` and on the layers of the localised new sequence.  They are moves of the averages of `U` of
the size of `a_i‖A'‖`, and the averages of `U` are regular there.  So the hypotheses of
`lem:label-data-complex` and of the moves of the other configurations hold with the averages of `U`
in the place of `V`, with no assumption beyond the conditions of the pair.

The configuration `c^{(0)}_X` is then a move of that of the centre by `lem:label-data-complex`.

## Main definitions

* `CoreLean.WilsonLoop.Label.AreSmallOld.labelConfig`: the configuration `c^{(0)}_X[𝐔]`.

## Main statements

* `CoreLean.WilsonLoop.Label.AreSmallOld.exists_averages_of_isLayerPairRep`: the averages of a
  pair, as the configurations of the Wilson part read them.
* `CoreLean.WilsonLoop.HasSupportMovedMinimiser.exists_isMovedConfig_labelConfig`: `c^{(0)}_X[𝐔]`
  is a move of its centre.

## References

* Core, `def:wilson-part`, `lem:wilson-configurations`, `def:evaluation-pairs`, `lem:real-point`,
  `def:label-data`, `lem:label-data-real`, `lem:label-data-complex`.
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]

namespace Label.AreSmallOld

/-! ### The averages of a pair -/

/-- **The averages of a pair in the body of a component** (Core, the proofs of `lem:real-point` and
`lem:wilson-configurations`): there are `c > 0` and `C ≥ 1`, depending on `G`, `r` and `L`, with the
following property.  Let `𝐔 = e^{ia₀A'}U` be a pair on `Y ⊇ 𝖻_X^{∼2}` with the explicit conditions
of `def:evaluation-pairs` for the new sequence, whose bounds of the plaquettes are at most `α ≤ c`
and of the form at most `τ ≤ c`, and let `U₀` be a gauge field which is `U` on the bonds of `Y`.
Then

* the plaquettes of `M^n(U₀)` in `X` are at most `2α`;
* the averages of `U₀` are regular with the constant `2L²α` for the new sequence localised to
  `𝖻_X^{∼2}`;
* `M^n(𝐔) = e^{iB}M^n(U₀)` on the bonds in `X`, and `M^i(𝐔) = e^{iB}M^i(U₀)` on the bonds of the
  layers `i` of this sequence in its support, with `B` in `𝔤^c` and `‖B‖ ≤ Cτ`; the latter also on
  the bonds of the layers of the new sequence in `𝖻_X^{∼2}`. -/
theorem exists_averages_of_isLayerPairRep {r : ℝ} (hr : G.IsLogRadius r) (hG : G.LieInput)
    (L : ℕ) :
    ∃ c Cτ : ℝ, 0 < c ∧ 0 ≤ Cτ ∧ ∀ {C : CubeSystem}, C.L = L → ∀ {𝔟 : BoundaryParams C G},
      ∀ {K : MinimiserConstants G 𝔟.r C.L}, 𝔟.IsOfMinimiser K → K.IsMinimalOrbit 𝔟.hr 𝔟.hG →
      ∀ {n : ℕ} {ℓ : Label C n} {P : OperationParams}
      {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} (h𝒳 : ℓ.AreSmallOld P 𝒳) (hL : 28 ≤ C.L)
      {X : Finset (C.pi n ℓ.ord_le).Idx}, X ∈ 𝒳 → ∀ {Y : Finset (Site C.size)},
      ℓ.bodyDomain X 2 ⊆ Y → ∀ {βd Br : ℝ} {bd : LayerBounds} {q : PairOn N Y}
      {U₀ : GField G C.size} {U : SupportField G Y} {A' : Form1 N C.size}
      {F : SecondEntryForms N C.size}, SupportField.restrict Y U₀ = U →
      IsLayerPairRep C G βd Br (h𝒳.chainNewSeq hL).Ω n bd q U A' F →
      ∀ {α τ : ℝ}, 0 ≤ α → α ≤ c → 0 ≤ τ → τ ≤ c → (∀ m ≤ n, bd.plaq m ≤ α) →
      (∀ m ≤ n, bd.form m ≤ τ) →
      C.PlaqSmallOn n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X) (2 * α)
        (Data.averages hr U₀ n) ∧
      IsRegularData hr (h𝒳.newSeqOn 𝔟 hL (ℓ.bodyDomain X 2))
        (ℓ.bodyDomain X 2 ∩ ℓ.chainNewSupport 𝒳) (Data.averages hr U₀)
          (2 * ((C.L : ℝ) ^ 2 * α)) ∧
      G.IsMoveOn (C.bondsWithin n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X))
        (Data.averages hr U₀ n).toConfig (Cτ * τ) (C.complexAverages q.toConfig n) ∧
      (∀ i (hi : i ≤ C.k), G.IsMoveOn
        ((h𝒳.newSeqOn 𝔟 hL (ℓ.bodyDomain X 2)).layerBonds i hi ∩
          C.bondsWithin i hi (ℓ.bodyDomain X 2 ∩ ℓ.chainNewSupport 𝒳))
        ((Data.averages hr U₀).toComplex i) (Cτ * τ) (C.complexAverages q.toConfig i)) ∧
      ∀ i (hi : i ≤ C.k), G.IsMoveOn
        ((h𝒳.chainNewSeq hL).layerBonds i hi ∩ C.bondsWithin i hi (ℓ.bodyDomain X 2))
        ((Data.averages hr U₀).toComplex i) (Cτ * τ)
          (C.complexAverages q.toConfig i) := by
  obtain ⟨c, Cτ, hc, hCτ, H⟩ := IsLayerPairRep.exists_isMoveOn_averages hr hG L
  rcases Nat.eq_zero_or_pos L with rfl | hL₀
  · exact ⟨1, 0, one_pos, le_rfl, fun {C} hC ↦ absurd hC C.L_pos.ne'⟩
  have hreg : 0 < regAvgSmallConst G r L := regAvgSmallConst_pos G hr.pos hL₀
  have hL₁ : (1 : ℝ) ≤ L := by exact_mod_cast hL₀
  refine ⟨min c (regAvgSmallConst G r L / L ^ 2), Cτ, by positivity, hCτ, ?_⟩
  rintro C rfl 𝔟 K h𝔟 hK n ℓ P 𝒳 h𝒳 hL X hX Y hY βd Br bd q U₀ U A' F hU h α τ hα hαc hτ hτc hbα hbτ
  rw [le_min_iff, le_div_iff₀' (by positivity)] at hαc hτc
  have hα' : α ≤ regAvgSmallConst G r C.L :=
    (le_mul_of_one_le_left hα (one_le_pow₀ hL₁)).trans hαc.2
  have HY := h𝔟.minimiserHyp_newSeqOn hK h𝒳 hL (isUnion_bodyDomain (ℓ := ℓ) (X := X) (k := 2))
  have HU := h𝔟.minimiserHyp_chainNewSeq hK h𝒳 hL
  have hcells := isUnion_cells_unionSites ℓ X
  have hXY : (C.pi n ℓ.ord_le).unionSites X ⊆ Y := unionSites_subset_bodyDomain.trans hY
  have hXΩ := h𝒳.unionSites_subset_chainNewSeq_Ω hL hX
  have hWY : ℓ.bodyDomain X 2 ∩ ℓ.chainNewSupport 𝒳 ⊆ Y := inter_subset_left.trans hY
  have hempty : (h𝒳.chainNewSeq hL).Ω (n + 1) = ∅ := h𝒳.chainNewSeq_Ω_succ
  refine ⟨h.plaqSmallOn_averages hU hr hXY hXΩ hcells hα hα' hbα,
    h.isRegularData_averages hU hr HY.two_mul_L_le (fun j ↦ DomainSeq.localisedSeq_Ω_subset j)
      hempty hWY HY.hasCollar hα hαc.2 hbα, ?_, fun i hi ↦ ?_, fun i hi ↦ ?_⟩
  · refine H rfl HU.two_mul_L_le (fun _ ↦ subset_rfl) hempty hU h hα hαc.1 hτ hτc.1 hbα hbτ ℓ.ord_le
      (fun b hb ↦ ?_) fun b hb ↦ ?_
    · refine (DomainSeq.mem_layerBonds _).2 ⟨.inl (hXΩ (Scales.mem_bondsWithin.1 hb).1), ?_⟩
      simp [hempty]
    · have hb' := Scales.mem_bondsWithin.1 hb
      exact (C.bondCells_subset ℓ.ord_le hcells hb'.1 hb'.2).trans hXY
  · refine H rfl HY.two_mul_L_le (fun j ↦ DomainSeq.localisedSeq_Ω_subset j) hempty hU h hα hαc.1 hτ
      hτc.1 hbα hbτ hi inter_subset_left fun b hb ↦ ?_
    have hb' := Scales.mem_bondsWithin.1 (mem_inter.1 hb).2
    exact (HY.containsLayerBlocks i hi b (mem_inter.1 hb).1 hb'.1 hb'.2).trans hWY
  · refine H rfl HU.two_mul_L_le (fun _ ↦ subset_rfl) hempty hU h hα hαc.1 hτ hτc.1 hbα hbτ hi
      inter_subset_left fun b hb ↦ ?_
    obtain ⟨hbD, hbY⟩ := mem_inter.1 hb
    have hb' := Scales.mem_bondsWithin.1 hbY
    exact (C.bondCells_subset hi (isUnion_cells_bodyDomain.of_dvd
      (C.cells_side_dvd_cells hi ℓ.ord_le
      (DomainSeq.le_of_mem_layerBonds hempty hbD))) hb'.1 hb'.2).trans hY

/-! ### The configuration `c^{(0)}_X` -/

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
  {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} (h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳)
  (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G)
  (R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)) (s : ℝ)
  {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : X ∈ 𝒳)
  (𝒵 : ℓ.BodyCentre P.toOperationParams G 𝔫.cubeTest.hG) (U : Config N C.size)
  (f : Finset (C.pi n ℓ.ord_le).Idx → ComponentFields C n P.toOperationParams G)

/-- **The configuration `c^{(0)}_X[𝐔]`** (Core, `def:label-data`(ii), `lem:wilson-configurations`)
with the centres and the fields of the body: the minimiser at the data `𝖵^{(0)}_X[𝐔]`, which the
chain of the Wilson part reads (`labelData_pairArguments`). -/
def labelConfig : Config N C.size :=
  (h𝒳 X hX).pairLabelConfig hL 𝔫 (𝒵.label X) ((h𝒳 X hX).lastStageData hL 𝔫
    (C.complexAverages U n) (ℓ.boxPairReferenceAt P X 𝔫 (R X) s (𝒵.box X)
      (C.complexAverages U n)) (f X).box (f X).old.toComplex) ((f X).starForms ℓ X) 0

/-- `c^{(0)}_X[𝐔]` is the minimiser at the data of the label among the arguments of the chain. -/
theorem labelConfig_eq_pairMinimiser {H₁ H₂ H₃ : Form1 N C.size} :
    h𝒳.labelConfig hL 𝔫 R s hX 𝒵 U f = (h𝒳 X hX).pairMinimiser hL 𝔫 (𝒵.label X) 0
      ((h𝒳.pairArguments hL 𝔫 R s 𝒵 U f H₁ H₂ H₃).labelData X) := by
  simp only [labelConfig, IsSmallOld.pairLabelConfig, pairArguments, dite_eq_left hX]

variable {h𝒳 hL 𝔫 R s 𝒵 U f} in
/-- **The configuration `c^{(0)}_X[𝐔]` reads the pair in `X` and the fields of the term in `X`**
(Core, `def:label-data`). -/
theorem labelConfig_congr {U' : Config N C.size}
    {f' : Finset (C.pi n ℓ.ord_le).Idx → ComponentFields C n P.toOperationParams G}
    (hU : EqOnBondsIn ((C.pi n ℓ.ord_le).unionSites X) U U')
    (hf : (h𝒳 X hX).FieldsAgree hL (f X) (f' X)) :
    h𝒳.labelConfig hL 𝔫 R s hX 𝒵 U f = h𝒳.labelConfig hL 𝔫 R s hX 𝒵 U' f' := by
  rw [h𝒳.labelConfig_eq_pairMinimiser (H₁ := 0) (H₂ := 0) (H₃ := 0),
    h𝒳.labelConfig_eq_pairMinimiser (H₁ := 0) (H₂ := 0) (H₃ := 0),
    h𝒳.labelData_pairArguments_congr hX hU hf]

/-- **The centres of the box and of the data of the label in `X`, at a field `V`** (Core,
`lem:label-data-complex`, `lem:wilson-configurations`): `V` stands for the averages `M^n(U)` of the
gauge field of the base.  The centre of the box is that of `V` and `ε` (`Label.boxPairCentreAt`),
and the centre of the label is regular with the constant `2a_⋆` at every stage and has the data
`𝖵^{(N)}_X` formed with `V` and the fields `f` of the component, and the coordinates of `f`.  Such a
centre exists at real fields which satisfy the hypotheses of `lem:label-data-real`
(`exists_isLabelCentreAt`). -/
structure IsLabelCentreAt {r : ℝ} {L : ℕ} (K : MinimiserConstants G r L)
    (Kd : BackgroundFieldNumbers) (c₉ B₈ ε : ℝ) (V : GField G (C.cellNum n)) : Prop where
  /-- The centre of the box is that of `V`. -/
  box_eq : 𝒵.box X = ℓ.boxPairCentreAt P X 𝔫 (R X) c₉ B₈ (Kd.trivialRadius K.a₁v) Kd.B₆ ε V
  /-- The data of the last stage are formed with `V` and the fields of the component. -/
  data_eq : (𝒵.label X).data.toComplex = (h𝒳 X hX).lastStageDataAt hL 𝔫 K Kd c₉ B₈ ε (R X) V
    V.toConfig (f X).box (f X).old.toComplex
  /-- The coordinates are those of the fields of the component. -/
  coord_eq : (𝒵.label X).coord.toForms = (f X).starForms ℓ X
  /-- The data of the stages are regular. -/
  isRegularCentre : (h𝒳 X hX).IsRegularCentre hL 𝔫 Kd (2 * P.aStar) (𝒵.label X)

end Label.AreSmallOld

/-! ### `c^{(0)}_X` against its centre -/

section LabelConfig

variable {r : ℝ} {L : ℕ} {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput}
  {Kd : BackgroundFieldNumbers} {eMc : ℕ} {c₉ B₈ c₁₀ c₁₄ C₂₄ : ℝ}

/-- **`c^{(0)}_X[𝐔]` is a move of its centre** (Core, `lem:wilson-configurations`, by
`lem:label-data-complex`): there are `K_⋄, C_gm ≥ 1` and `c₀ > 0`, and for every `a_⋆ ≤ c₀/2` a
number `c_⋄ > 0`, with the following property.  Let `ε` satisfy the smallness of `prop:box-pair`,
let `V` be a gauge field of `T^{(n)}` whose plaquettes in `X` are at most `ε`, let the fields `f` of
the component be real and small, and let the centres be those at `V` and `f`.  If
`M^n(𝐔) = e^{i𝔠}V` on the bonds in `X` with no end in `Λ_X`, `𝔠` in `𝔤^c`, `‖𝔠‖ ≤ r_⋄ ≤ ε`, and
`b₀ = K_⋄^{N+1}(1 + C₂₄M⁷)r_⋄ ≤ c_⋄`, then the data of the label are defined at `𝐔` and `f`, and
the data `𝖵^{(0)}_X[𝐔]` are a move of those of the centre of the size `b₀`, and `c^{(0)}_X[𝐔]` is a
move of the field `c^{(0)}_X` of the centre, of the size `B₆b₀`.

The fields `f` are the same at the pair and at the centre, so that only the averages move. -/
theorem HasSupportMovedMinimiser.exists_isMovedConfig_labelConfig
    (hS : HasSupportMovedMinimiser K hr hG Kd) (hK : K.IsMinimalOrbit hr hG)
    (hMc : L * K.R₂ * K.M₁ ≤ L ^ eMc) (hc₁₄ : 0 < c₁₄) (hC₂₄ : 1 ≤ C₂₄)
    (hbox : K.IsBoxPairConstants hr hG Kd eMc c₉ B₈ c₁₀ c₁₄ C₂₄) :
    ∃ Kc Cgm c₀ : ℝ, 1 ≤ Kc ∧ 1 ≤ Cgm ∧ 0 < c₀ ∧ ∀ a : ℝ, 0 < a → 2 * a ≤ c₀ →
      ∃ c : ℝ, 0 < c ∧ ∀ {C : CubeSystem} {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G},
      𝔫.MinimiserSetting K hr hG eMc → 𝔫.UsesAxialOrMeanTransports →
      ∀ {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
        {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳}
        {X : Finset (C.pi n ℓ.ord_le).Idx} {hX : X ∈ 𝒳}, P.aStar = a →
      ∀ {ε rc : ℝ}, 0 < rc → rc ≤ ε →
      (C.M : ℝ) ^ 16 * ε ≤ 5 * c₁₀ → (C.M : ℝ) ^ 5 * C.R n * ε ≤ 5 * c₁₀ →
      C₂₄ * (C.M : ℝ) ^ 7 * ε ≤ c₀ → ∀ {V : GField G (C.cellNum n)},
      C.PlaqSmallOn n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X) ε V →
      ∀ {R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)}
        {f : Finset (C.pi n ℓ.ord_le).Idx → Label.ComponentFields C n P.toOperationParams G}
        {𝒵 : ℓ.BodyCentre P.toOperationParams G 𝔫.cubeTest.hG},
      (∀ i (hi : i ≤ C.k), ∀ b ∈ (h𝒳 X hX).boxBonds hL i hi,
        (f X).box i b ∈ G.lie ∧ ‖(f X).box i b‖ ≤ c₀) →
      (∀ m hm, ‖(f X).starForms ℓ X m hm‖ ≤ c₀) →
      h𝒳.IsLabelCentreAt hL 𝔫 R hX 𝒵 f K Kd c₉ B₈ ε V →
      Kc ^ (P.depth + 1) * ((1 + C₂₄ * (C.M : ℝ) ^ 7) * rc) ≤ c →
      ∀ {U : Config N C.size}, G.IsMoveOn (C.outerBonds n ℓ.ord_le
        ((C.pi n ℓ.ord_le).unionSites X) (ℓ.treatedBox P.toOperationParams X)) V.toConfig rc
          (C.complexAverages U n) →
      (h𝒳 X hX).IsLabelDataDefined hL 𝔫 (𝒵.label X) ((h𝒳 X hX).lastStageData hL 𝔫
        (C.complexAverages U n) (ℓ.boxPairReferenceAt P X 𝔫 (R X) (c₉ * (C.M : ℝ)⁻¹ ^ 10) (𝒵.box X)
          (C.complexAverages U n)) (f X).box (f X).old.toComplex) ((f X).starForms ℓ X) ∧
      (∀ i (hi : i ≤ C.k), G.IsMoveOn (((h𝒳 X hX).stageLocalSeq hL 𝔫 0).layerBonds i hi)
        (((h𝒳 X hX).realLabelData hL 𝔫 (𝒵.label X).data (𝒵.label X).coord 0).toComplex i)
        (Kc ^ (P.depth + 1) * ((1 + C₂₄ * (C.M : ℝ) ^ 7) * rc))
        ((h𝒳 X hX).pairLabelData hL 𝔫 (𝒵.label X) ((h𝒳 X hX).lastStageData hL 𝔫
          (C.complexAverages U n) (ℓ.boxPairReferenceAt P X 𝔫 (R X) (c₉ * (C.M : ℝ)⁻¹ ^ 10)
            (𝒵.box X) (C.complexAverages U n)) (f X).box (f X).old.toComplex)
              ((f X).starForms ℓ X) 0 i)) ∧
      ((h𝒳 X hX).stageLocalSeq hL 𝔫 0).IsMovedConfig ((𝒵.label X).field 0)
        (Kd.B₆ * (Kc ^ (P.depth + 1) * ((1 + C₂₄ * (C.M : ℝ) ^ 7) * rc)))
        (Cgm * (Kd.B₆ * (Kc ^ (P.depth + 1) * ((1 + C₂₄ * (C.M : ℝ) ^ 7) * rc))))
        (h𝒳.labelConfig hL 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) hX 𝒵 U f) := by
  obtain ⟨Kc, Cgm, c₀, hKc, hCgm, hc₀, H⟩ := hS.exists_labelData_complex hK hMc hc₁₄ hC₂₄ hbox
  refine ⟨Kc, Cgm, c₀, hKc, hCgm, hc₀, fun a ha ha₀ ↦ ?_⟩
  obtain ⟨c, hc, H⟩ := H a ha ha₀
  refine ⟨c, hc, ?_⟩
  intro C hL 𝔫 h𝔫 h𝔱 n ℓ P 𝒳 h𝒳 X hX hPa ε rc hrc hrcε h16 h5 hsm V hV R f 𝒵 hB hA hZ hb₀ U hU
  subst hPa
  obtain ⟨t, ht⟩ := h𝔫.exists_ofRetained_eq h𝔱
  obtain ⟨hdef, hmove⟩ := H C hL 𝔫 h𝔫.toUsesMinimiserConstants h𝔫.eMc_le_eM₂ t ht.symm n ℓ P X
    (h𝒳 X hX) ε rc hrc hrcε h16 h5 hsm V hV (R X) (f X).old.toComplex (f X).box hB (𝒵.label X)
    hZ.data_eq hZ.isRegularCentre (hZ.coord_eq ▸ hA) hb₀ (C.complexAverages U n) (f X).box
    ((f X).starForms ℓ X) {
      isMoveOn := hU
      box i hi b hb := ⟨G.lie_subset_lieC (hB i hi b hb).1, by simpa using hrc.le⟩
      coord_mem m hm μ y := by
        rw [← hZ.coord_eq]
        exact G.lie_subset_lieC (lieForm_apply_mem _ _ _)
      norm_coord_sub_le m hm := by simpa [hZ.coord_eq] using hrc.le }
  rw [Label.IsSmallOld.lastStageDataAt_eq, ← hZ.box_eq] at hdef hmove
  have h₀ := hmove 0 (Nat.zero_le _)
  exact ⟨hdef, h₀.isMoveOn, h₀.isMovedConfig⟩

end LabelConfig

end CoreLean.WilsonLoop
