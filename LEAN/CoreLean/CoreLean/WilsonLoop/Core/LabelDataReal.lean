module

public import CoreLean.WilsonLoop.Core.LabelDataComplex
public import CoreLean.WilsonLoop.Core.LabelDataOrdersAction
public import CoreLean.WilsonLoop.Core.OperationFactors

/-!
# The data of the label at a real pair — `lem:label-data-real`

`lem:label-data-real` of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`): at a real pair,
where the fields of a small and old component `X` have the bounds which the tests of the operation
give, (i) the data `𝖵^{(m)}_X[U]` of `def:label-data` are defined and regular with the constant
`2a_⋆` at every stage `m`, and (ii) the plaquettes of the configurations `c^{(m)}_X[U]` away from
the old region of large fields are small with the couplings, not only with `a_⋆`.  It is stated here
for all such fields.  At the new background, where the tests do not vanish, (i) is proved with
another constant in `Core/LabelDataRegular.lean`.

`lem:label-data-complex` takes its real centre from this lemma.  With it that lemma
(`HasSupportMovedMinimiser.exists_labelData_complex`, for a given centre) has the hypotheses of the
Core: `HasSupportMovedMinimiser.exists_labelData_complex_of_isRealFields`.

## Main definitions

* `CoreLean.WilsonLoop.Label.labelDataSizeFrom`: the number which stands for the bound of the stage
  `m` in (ii); `CoreLean.WilsonLoop.Label.labelDataSize`, which stands for `t_X`, is that of the
  stage `0`.
* `CoreLean.WilsonLoop.Label.oldFarSites`: the set `𝖷_⋆` of (ii).
* `CoreLean.WilsonLoop.Label.IsSmallOld.IsRealFields`: the hypotheses of the lemma on the fields.

## Main statements

* `CoreLean.WilsonLoop.HasSupportMovedMinimiser.exists_realLabelData`: the lemma, both parts,
  without proof.
* `CoreLean.WilsonLoop.HasSupportMovedMinimiser.exists_isRegularData_realLabelData`: the part (i).
* `CoreLean.WilsonLoop.HasSupportMovedMinimiser.exists_labelData_complex_of_isRealFields`:
  `lem:label-data-complex`.

## Implementation notes

* **The proof** in the Core is one induction over the stages for the parts (i) and (ii): the part
  (i) for `m` uses the bound (ii) of the plaquettes of `c^{(m+1)}_X[U]`.  So the two are one
  theorem.  (ii) is `lem:join-plaquettes` for `m = N`, and `lem:two-minimisers`(ii) for the step.
* **The numbers.**  The Core gives `t_X` explicitly, with constants which depend on `L` and `G`.
  Here these are replaced by one; see `Label.labelDataSize`.

## References

* Core, `lem:label-data-real`, `lem:label-data-complex`, `def:label-data`, `def:box-fluctuation`(v),
  `eq:box-general-smallness`, `eq:a-star`, `thm:minimiser`(i).
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

variable {N : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier]

namespace Label

/-- **The size of the fields of a component** (Core, `lem:label-data-real`): with the old order
`h = n - N`,
`M⁷ε + δ'_n + a_⋆ e^{-δLMR_{h+1}} + ∑_{h ≤ j < n} δ'_j`.

It stands for the number `t_X` of the Core, which is this sum with a constant depending on `L` and
`G` only in front of each term, `M⁶ε + M⁷ε` for `M⁷ε`, and `δ = δ₂/8`.  So `t_X` is at most `C`
times it, and `t_X ≤ c_X` holds where it is at most `c_X/C`. -/
def labelDataSize (C : CubeSystem) (P : ROperationParams) (n : ℕ) (δ ε : ℝ) : ℝ :=
  (C.M : ℝ) ^ 7 * ε + P.δ' n + P.aStar * Real.exp (-(δ * (C.L * C.M * C.R (P.oldOrder n + 1)))) +
    ∑ j ∈ Finset.Ico (P.oldOrder n) n, P.δ' j

/-- **The bound of the stage `m`** (Core, `lem:label-data-real`(ii)): the terms of `labelDataSize`,
with the sum over `h + m ≤ j < n`.  It stands for `t_N + C_pC_cK_sc ∑_{j=h+m}^{n-1} δ'_j`. -/
def labelDataSizeFrom (C : CubeSystem) (P : ROperationParams) (n : ℕ) (δ ε : ℝ) (m : ℕ) : ℝ :=
  (C.M : ℝ) ^ 7 * ε + P.δ' n + P.aStar * Real.exp (-(δ * (C.L * C.M * C.R (P.oldOrder n + 1)))) +
    ∑ j ∈ Finset.Ico (P.oldOrder n + m) n, P.δ' j

/-- **The set `𝖷_⋆`** (Core, `lem:label-data-real`): the sites of `X` at a distance of at least
`½ M R_{h+1} a_{h+1}` from `W_h^{∼2}`, for the old order `h`.  A site is the centre of its cell, so
that it has the distance `(|x - y|_∞ - ½) a₀` from the cell of `y`, and
`|x - y|_∞ - ½ ≥ ½ M R_{h+1} L^{h+1}` says that `M R_{h+1} L^{h+1} < 2 |x - y|_∞`. -/
def oldFarSites {C : CubeSystem} {n : ℕ} (ℓ : Label C n) (P : OperationParams)
    (X : Finset (C.pi n ℓ.ord_le).Idx) : Finset (Site C.size) :=
  {x ∈ (C.pi n ℓ.ord_le).unionSites X | ∀ y ∈ ℓ.oldNbhd X (P.oldOrder n) 2,
    C.M * C.R (P.oldOrder n + 1) * C.L ^ (P.oldOrder n + 1) < 2 * Blocks.dinf x y}

/-- Membership in the far part `𝖷_⋆` of `X` (Core, `lem:label-data-real`(ii)). -/
@[simp] theorem mem_oldFarSites {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : OperationParams}
    {X : Finset (C.pi n ℓ.ord_le).Idx} {x : Site C.size} :
    x ∈ ℓ.oldFarSites P X ↔ x ∈ (C.pi n ℓ.ord_le).unionSites X ∧
      ∀ y ∈ ℓ.oldNbhd X (P.oldOrder n) 2,
        C.M * C.R (P.oldOrder n + 1) * C.L ^ (P.oldOrder n + 1) < 2 * Blocks.dinf x y :=
  Finset.mem_filter

/-- The far part `𝖷_⋆` lies in `X` (Core, `lem:label-data-real`(ii)). -/
theorem oldFarSites_subset {C : CubeSystem} {n : ℕ} (ℓ : Label C n) (P : OperationParams)
    (X : Finset (C.pi n ℓ.ord_le).Idx) :
    ℓ.oldFarSites P X ⊆ (C.pi n ℓ.ord_le).unionSites X :=
  Finset.filter_subset _ _

section Size

variable {C : CubeSystem} {P : ROperationParams} {n : ℕ} {δ ε c : ℝ}

/-- The four terms of `labelDataSize` are nonnegative, so that each is at most a bound of it. -/
theorem le_of_labelDataSize_le (hε : 0 ≤ ε) (h : labelDataSize C P n δ ε ≤ c) :
    (C.M : ℝ) ^ 7 * ε ≤ c ∧ P.δ' n ≤ c ∧ ∀ j, P.oldOrder n ≤ j → j < n → P.δ' j ≤ c := by
  have h₁ : 0 ≤ (C.M : ℝ) ^ 7 * ε := by positivity
  have h₂ := (P.δ'_pos n).le
  have h₃ : 0 ≤ P.aStar * Real.exp (-(δ * (C.L * C.M * C.R (P.oldOrder n + 1)))) :=
    mul_nonneg P.aStar_pos.le (Real.exp_nonneg _)
  have h₄ : 0 ≤ ∑ j ∈ Finset.Ico (P.oldOrder n) n, P.δ' j :=
    sum_nonneg fun j _ ↦ (P.δ'_pos j).le
  rw [labelDataSize] at h
  refine ⟨by linarith, by linarith, fun j hj hjn ↦ ?_⟩
  have h₅ : P.δ' j ≤ ∑ j ∈ Finset.Ico (P.oldOrder n) n, P.δ' j :=
    single_le_sum (f := P.δ') (fun j _ ↦ (P.δ'_pos j).le) (mem_Ico.2 ⟨hj, hjn⟩)
  linarith

/-- At stage zero the sum runs over all stages (Core, `lem:label-data-real`(ii)). -/
@[simp] theorem labelDataSizeFrom_zero :
    labelDataSizeFrom C P n δ ε 0 = labelDataSize C P n δ ε := rfl

/-- The bound of a stage is at most `labelDataSize`, that of the stage `0` (Core,
`lem:label-data-real`(ii), "`≤ t_X`"). -/
theorem labelDataSizeFrom_le (m : ℕ) :
    labelDataSizeFrom C P n δ ε m ≤ labelDataSize C P n δ ε :=
  add_le_add_right (sum_le_sum_of_subset_of_nonneg
    (Finset.Ico_subset_Ico_left (Nat.le_add_right _ _)) fun j _ _ ↦ (P.δ'_pos j).le) _

/-- `labelDataSize` decreases in the rate `δ`. -/
theorem labelDataSize_antitone : Antitone (fun δ ↦ labelDataSize C P n δ ε) := by
  intro δ δ' h
  have := P.aStar_pos
  dsimp only [labelDataSize]
  gcongr

end Size

namespace IsSmallOld

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
  {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : ℓ.IsSmallOld P.toOperationParams X) (hL : 28 ≤ C.L)
  (𝔫 : StageNumbers C G)

/-- **The hypotheses of `lem:label-data-real` on the fields of a component** (Core): the field
`V = M^n(U)` of the order `n`, the field `F` of the label, the field `B'` on `𝐁_0` and the
coordinates `B = (g_jB_j)_j`. -/
structure IsRealFields (ε : ℝ) (V : GField G (C.cellNum n)) (F : Data G C.toScales)
    (B' : ∀ i, Fin 4 × Site (C.cellNum i) → Matrix (Fin N) (Fin N) ℂ)
    (B : ℓ.StageCoordinates P.toOperationParams X 𝔫.cubeTest.hG) : Prop where
  /-- The plaquettes of `V` in `X` are at most `ε`. -/
  plaqSmallOn : C.PlaqSmallOn n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X) ε V
  /-- `B'` has values in `𝔤`, and `‖B'‖_∞ ≤ δ'_n`. -/
  box : ∀ i (hi : i ≤ C.k), ∀ b ∈ hX.boxBonds hL i hi, B' i b ∈ G.lie ∧ ‖B' i b‖ ≤ P.δ' n
  /-- `g_j‖B_j‖_∞ ≤ δ'_j`. -/
  norm_coord_le : ∀ m hm, ‖B.toForms m hm‖ ≤ P.δ' (P.oldOrder n + m)
  /-- The data `D_h` of `def:box-fluctuation`(v), formed with `F`, are regular with the constant
  `a_⋆`. -/
  isRegularData : IsRegularData 𝔫.cubeTest.hr (ℓ.boxHalfSeq P X 𝔫) (ℓ.oldNbhd X (P.oldOrder n) 3)
    (ℓ.boxHalfData P X F) P.aStar

end IsSmallOld

end Label

section Statement

variable [NeZero N] [ConnectedSpace G.carrier] {r : ℝ} {hr : G.IsLogRadius r} {hG : G.LieInput}
  {L : ℕ} {K : MinimiserConstants G r L} {Kd : BackgroundFieldNumbers} {eMc : ℕ}
  {c₉ B₈ c₁₀ C₁₄ c₁₀' c₁₄ C₂₄ : ℝ}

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

`sorry`: statement only. -/
theorem HasSupportMovedMinimiser.exists_realLabelData (hK : K.IsMinimalOrbit hr hG)
    (hS : HasSupportMovedMinimiser K hr hG Kd) (hMc : L * K.R₂ * K.M₁ ≤ L ^ eMc)
    (hc : K.IsFreeDataConstants hr hG eMc c₉ B₈)
    (hb : K.IsBoxGeneralConstants hr hG eMc c₉ B₈ c₁₀ C₁₄) :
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
        W.toComplex = hX.lastStageData hL 𝔫 V.toConfig
          (ℓ.boxPairReferenceAt P X 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10)
            (ℓ.boxPairCentreAt P X 𝔫 R c₉ B₈ (Kd.trivialRadius K.a₁v) Kd.B₆ ε V) V.toConfig) B'
              F.toComplex ∧
        ∀ m, P.oldOrder n + m ≤ n →
          IsRegularData 𝔫.cubeTest.hr (hX.stageLocalSeq hL 𝔫 m) ((C.pi n ℓ.ord_le).unionSites X)
            (hX.realLabelData hL 𝔫 W B m) (2 * P.aStar) ∧
          ∀ p ∈ plaquettesIn (ℓ.oldFarSites P.toOperationParams X),
            (plaqDev ((hX.realLabelConfig hL 𝔫 W B m).extend 1) p : ℝ) ≤
              CX * Label.labelDataSizeFrom C P n δ ε m *
                (C.spacing 0 / C.spacing ((hX.stageLocalSeq hL 𝔫 m).plaqMinLayer p)) ^ 2 := by
  sorry

/-- **The data of the label at a real pair are defined and regular** (Core,
`lem:label-data-real`(i)): the first part of `exists_realLabelData`. -/
theorem HasSupportMovedMinimiser.exists_isRegularData_realLabelData (hK : K.IsMinimalOrbit hr hG)
    (hS : HasSupportMovedMinimiser K hr hG Kd) (hMc : L * K.R₂ * K.M₁ ≤ L ^ eMc)
    (hc : K.IsFreeDataConstants hr hG eMc c₉ B₈)
    (hb : K.IsBoxGeneralConstants hr hG eMc c₉ B₈ c₁₀ C₁₄) :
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
        W.toComplex = hX.lastStageData hL 𝔫 V.toConfig
          (ℓ.boxPairReferenceAt P X 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10)
            (ℓ.boxPairCentreAt P X 𝔫 R c₉ B₈ (Kd.trivialRadius K.a₁v) Kd.B₆ ε V) V.toConfig) B'
              F.toComplex ∧
        ∀ m, P.oldOrder n + m ≤ n →
          IsRegularData 𝔫.cubeTest.hr (hX.stageLocalSeq hL 𝔫 m) ((C.pi n ℓ.ord_le).unionSites X)
            (hX.realLabelData hL 𝔫 W B m) (2 * P.aStar) := by
  obtain ⟨a₀, δ, CX, ha₀, hδ, -, h⟩ := hS.exists_realLabelData hK hMc hc hb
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
    (hC₂₄ : 1 ≤ C₂₄) (hbox : K.IsBoxPairConstants hr hG Kd eMc c₉ B₈ c₁₀' c₁₄ C₂₄) :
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
        Z.data.toComplex = hX.lastStageData hL 𝔫 V.toConfig
          (ℓ.boxPairReferenceAt P X 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10)
            (ℓ.boxPairCentreAt P X 𝔫 R c₉ B₈ (Kd.trivialRadius K.a₁v) Kd.B₆ ε V) V.toConfig) Br
              F.toComplex ∧
        Z.coord = Ar ∧ hX.IsRegularCentre hL 𝔫 Kd (2 * a) Z ∧
        ∀ rc : ℝ, 0 < rc → rc ≤ ε →
          Kc ^ (P.depth + 1) * ((1 + C₂₄ * (C.M : ℝ) ^ 7) * rc) ≤ c →
          ∀ Vn B A, hX.IsNearRealFields hL V Br Ar rc Vn B A →
            hX.IsLabelDataDefined hL 𝔫 Z (hX.lastStageData hL 𝔫 Vn
              (ℓ.boxPairReferenceAt P X 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10)
                (ℓ.boxPairCentreAt P X 𝔫 R c₉ B₈ (Kd.trivialRadius K.a₁v) Kd.B₆ ε V) Vn) B
                  F.toComplex) A ∧
            ∀ m ≤ P.depth, hX.IsMovedStage hL 𝔫 Z (hX.lastStageData hL 𝔫 Vn
              (ℓ.boxPairReferenceAt P X 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10)
                (ℓ.boxPairCentreAt P X 𝔫 R c₉ B₈ (Kd.trivialRadius K.a₁v) Kd.B₆ ε V) Vn) B
                  F.toComplex) A Kd.B₆ Cgm m
              (Kc ^ (P.depth + 1 - m) * ((1 + C₂₄ * (C.M : ℝ) ^ 7) * rc)) := by
  obtain ⟨a₀, δ, ha₀, hδ, hreal⟩ := hS.exists_isRegularData_realLabelData hK hMc hc hb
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

end Statement

end CoreLean.WilsonLoop
