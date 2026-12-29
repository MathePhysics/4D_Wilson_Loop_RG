module

public import CoreLean.WilsonLoop.Core.BoxFieldLocality
public import CoreLean.WilsonLoop.Core.BoxFluctuationAction
public import CoreLean.WilsonLoop.Core.ChainBoxAtTermSmall
public import CoreLean.WilsonLoop.Core.LastStageTested
public import CoreLean.WilsonLoop.Core.OperationTestsSmall
public import CoreLean.WilsonLoop.Core.PreparatoryTests
public import CoreLean.WilsonLoop.Core.WilsonTermsExists
public import CoreLean.WilsonLoop.Core.WilsonTermsNumbers

/-!
# The Wilson terms of a treated component at the fields of the term

`prop:wilson-terms` of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`), the identities
`eq:wilson-terms` and `eq:wilson-terms-split`, at data `W = V^{(N)}` at which the factor `φ_Λ` of
`Π_X` and the test function `χ_n` of the label do not vanish, for small couplings of an admissible
system.  The proposition at a general real field is
`CoreLean.WilsonLoop.HasSupportMovedMinimiser.exists_wilsonTerms`.

## Main definitions

* `CoreLean.WilsonLoop.Label.IsSmallOld.boxZeroData`: the data `V^{(N)}` in the gauge of the box
  with `0` in the place of `B'`.

## Main statements

* `CoreLean.WilsonLoop.Label.IsSmallOld.isRealFields_boxGaugedData`: the fields of the term have the
  bounds of `lem:label-data-real`.
* `CoreLean.WilsonLoop.Label.IsSmallOld.lastStageData_zero_eq_toComplex`: the data of the last stage
  at `0` in the place of `B'`.
* `CoreLean.WilsonLoop.Label.IsSmallOld.exists_wilsonTerms_eq`: one remainder for both
  identities.
* `CoreLean.WilsonLoop.HasSupportMovedMinimiser.exists_wilsonTerms_of_boxFactor_ne_zero`: **the
  proposition**, with both identities.

## Implementation notes

* **The gauge.**  The field `B'` of `def:box-fluctuation`(i) is the logarithm of `V^{(N)}` relative
  to `V_0` in the gauge of (iv), in which `V^{(N)} = V_0` on the tree `T^r_0`.  This is the gauge of
  `Label.boxGaugedData`, and `B'` is `Label.boxFluctuation`, which is formed with it.  So the
  statement has the data `V^{(N)}` in any gauge, and "in the gauge of the box" is inside these two
  definitions.  In this gauge the data of the last stage are those of the general case at
  `F = V^{(N)}` and at an extension of `V_n` into the box with plaquettes of at most `5ε_n`
  (`prop:box-background`(i)).  The action of `U''_{n,X}` does not depend on the gauge.
* **The hypotheses on the fields.**  The Core assumes that `Π_X` does not vanish at the fields of
  the term.  The configurations `U''_{n,X}` and `U_0` are those of the last stage and do not read
  the fields of the earlier stages, so that two factors are enough: `φ_Λ = χ_{n,Λ}χ'χ_{h,1/2}` at
  `V^{(N)}`, which is a factor of `Π_X`
  (`Label.IsSmallOld.boxFactor_ne_zero_of_operationProduct_ne_zero`), and the tests of `χ_n` on the
  cubes of `X ∩ Ω_n^{∼4}`, which are factors of the test function of the label of the term
  (`Label.IsBoxTested`, with `χ_{n,Λ}`).  These are the hypotheses of `prop:last-tests`.

## References

* Core, `prop:wilson-terms`, `def:box-fluctuation`, `prop:box-background`(i), `prop:last-tests`,
  `lem:label-data-background`, `lem:stage-invariance`, `def:admissible`.
-/

@[expose] public section

noncomputable section

open Finset
open scoped Matrix.Norms.L2Operator

namespace CoreLean.WilsonLoop

open GaugeGroup SequenceIndex

variable {N : ℕ} {G : GaugeGroup N}

/-- `η_W` at a multiple `B ε` of the bound of the plaquettes, `B ≥ 1`, is at most `η_W` at `ε` with
the constant `B² C₀`. -/
theorem wilsonTermsBound_mul_le (C : CubeSystem) (P : ROperationParams) (n : ℕ) {C₀ B ε : ℝ}
    (c g : ℝ) (hC₀ : 0 ≤ C₀) (hB : 1 ≤ B) (hε : 0 ≤ ε) :
    wilsonTermsBound C P n C₀ c g (B * ε) ≤ wilsonTermsBound C P n (B ^ 2 * C₀) c g ε := by
  have hδ := (P.δ'_pos n).le
  have ha := P.aStar_pos.le
  have hB₀ : 0 ≤ B := zero_le_one.trans hB
  have h₁ : C₀ ≤ B ^ 2 * C₀ := le_mul_of_one_le_left hC₀ (one_le_pow₀ hB)
  have h₂ : C₀ * B ≤ B ^ 2 * C₀ := by nlinarith [mul_nonneg hC₀ hB₀]
  unfold wilsonTermsBound
  refine add_le_add (add_le_add (add_le_add (by gcongr) ?_) ?_) (by gcongr)
  · have h : (C.M : ℝ) ^ 7 * (B * ε) * (P.δ' n + (C.M : ℝ) ^ 7 * (B * ε)) ≤
        B ^ 2 * ((C.M : ℝ) ^ 7 * ε * (P.δ' n + (C.M : ℝ) ^ 7 * ε)) := by
      have : 0 ≤ (C.M : ℝ) ^ 7 * ε * P.δ' n * (B * (B - 1)) :=
        mul_nonneg (by positivity) (mul_nonneg hB₀ (sub_nonneg.2 hB))
      linarith
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have := mul_le_mul_of_nonneg_left h (by positivity :
      0 ≤ C₀ * (C.L * C.M * C.R (P.oldOrder n + 1)) ^ 4 * P.depth)
    linarith
  · refine div_le_div_of_nonneg_right ?_ (by positivity)
    have := mul_le_mul_of_nonneg_right h₂ (by positivity :
      0 ≤ (C.M * C.R (P.oldOrder n + 1) : ℝ) ^ 4 * P.depth * ((C.M : ℝ) ^ 6 * ε) * P.δ' n ^ 2)
    linarith

namespace Label.IsSmallOld

variable [CompactSpace G.carrier] {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
  {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : ℓ.IsSmallOld P.toOperationParams X) (hL : 28 ≤ C.L)
  {𝔫 : StageNumbers C G} {R : SignedPerm (Fin 4)}

/-- **The data `V^{(N)}` with `0` in the place of `B'`** (Core, `prop:wilson-terms`), in the gauge
of `def:box-fluctuation`(iv), for the reference data `W₀ = V_0` and the data `W = V^{(N)}`: they are
`V_0` on `𝐁_0`, and `W` in this gauge on the other bonds. -/
def boxZeroData (R : SignedPerm (Fin 4)) (W₀ W : Data G C.toScales) : Data G C.toScales :=
  .piecewise (hX.boxBonds hL) W₀ (ℓ.boxGaugedData P.toOperationParams X R W₀ W)

variable {W₀ W : Data G C.toScales} {V : GField G (C.cellNum n)} {V₀ : ComplexData N C.toScales}

/-- **The data of the last stage of `lem:label-data-real` at `0`** in the place of `B'` are those of
the last stage at `boxZeroData`. -/
theorem lastStageData_zero_eq_toComplex
    (hV : ∀ b ∈ C.outerBonds n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)
      (ℓ.treatedBox P.toOperationParams X), V b.1 b.2 = W n b.1 b.2)
    (hV₀ : ∀ i (hi : i ≤ C.k), ∀ b ∈ hX.boxBonds hL i hi, V₀ i b.1 b.2 = W₀ i b.1 b.2) :
    hX.lastStageData hL 𝔫 V.toConfig V₀ (fun _ _ ↦ 0)
        (ℓ.boxGaugedData P.toOperationParams X R W₀ W).toComplex =
      (hX.supportStageData hL 𝔫 P.depth (hX.boxZeroData hL R W₀ W)).toComplex := by
  refine hX.lastStageData_eq_toComplex hL 𝔫 (fun b hb ↦ congrArg Subtype.val ?_)
    (fun i hi b hb ↦ ?_) fun i hi _ b _ hb ↦ ?_
  · rw [boxZeroData, Data.piecewise_apply_of_notMem ℓ.ord_le fun h ↦ (mem_sdiff.1 hb).2
      (Scales.bondsMeeting_mono sdiff_subset ((hX.mem_boxBonds hL).1 h).2.1)]
    exact (hV b hb).trans (hX.boxGaugedData_apply_of_notMem hL W₀ W (mem_sdiff.1 hb).2).symm
  · rw [boxZeroData, Data.piecewise_apply_of_mem hi hb, smul_zero, hV₀ i hi b hb]
    exact (congrArg (· * _) (by ext1; simp)).trans (one_mul _)
  · exact (Data.piecewise_apply_of_notMem hi fun h ↦ ((hX.mem_boxBonds hL).1 h).2.2 hb).symm

include hX in
omit [CompactSpace G.carrier] in
/-- **The two identities of `prop:wilson-terms` with one remainder** (Core, `eq:wilson-terms`,
`eq:wilson-terms-split`): the bound of the difference of the two sides of the first, for
configurations `U'` (the Core's `U''_{n,X}`) and `U₀'` (the Core's `U^r_0`), gives a number `𝓞_in`
with which both hold, the second for all couplings `w` of the plaquettes. -/
theorem exists_wilsonTerms_eq (Z : Finset (Site C.size)) {g a η : ℝ}
    {U' U₀' U₀ : Config N C.size} {K : Form1 N C.size}
    (h : |g⁻¹ ^ 2 * (plaquetteActionOn Z (ℓ.boxActionWeight X) U₀').re -
        g⁻¹ ^ 2 * (plaquetteActionOn Z (ℓ.boxShellActionWeight P.toOperationParams X) U').re +
        g⁻¹ ^ 2 / 2 * ∑ p ∈ plaquettesIn Z, ℓ.boxShellActionWeight P.toOperationParams X p *
          (a ^ 2 * hs (D1 (a : ℂ) U₀ K p.2.1 p.2.2 p.1)) ^ 2| ≤ η) :
    ∃ O : ℝ, |O| ≤ η ∧
      g⁻¹ ^ 2 * (plaquetteActionOn Z (ℓ.boxActionWeight X) U₀').re -
          g⁻¹ ^ 2 * (plaquetteActionOn Z (ℓ.boxShellActionWeight P.toOperationParams X) U').re =
        -(g⁻¹ ^ 2 / 2 * ∑ p ∈ plaquettesIn Z, ℓ.boxShellActionWeight P.toOperationParams X p *
          (a ^ 2 * hs (D1 (a : ℂ) U₀ K p.2.1 p.2.2 p.1)) ^ 2) + O ∧
      ∀ w : Site C.size × Fin 4 × Fin 4 → ℝ,
        -(plaquetteActionOn Z (fun p ↦ w p * ℓ.boxActionWeight X p) U').re +
            g⁻¹ ^ 2 * (plaquetteActionOn Z (ℓ.boxActionWeight X) U₀').re =
          -(plaquetteActionOn Z (fun p ↦ (w p - g⁻¹ ^ 2) *
                ℓ.boxShellActionWeight P.toOperationParams X p) U').re -
              (plaquetteActionOn Z (fun p ↦ w p *
                ℓ.boxOldActionWeight P.toOperationParams X p) U').re -
            1 / 2 * ∑ p ∈ plaquettesIn Z, a ^ 4 * ℓ.boxShellActionWeight P.toOperationParams X p *
              hs (D1 (a : ℂ) U₀ (((g⁻¹ : ℝ) : ℂ) • K) p.2.1 p.2.2 p.1) ^ 2 + O :=
  ⟨_, h, by ring, fun w ↦ by rw [← hX.wilsonTerms_split Z w g a U' U₀' U₀ K]; ring⟩

variable {hL}

/-- **The fields of the term have the bounds of `lem:label-data-real`** (Core, `prop:wilson-terms`),
where `φ_Λ` does not vanish at `W = V^{(N)}`: the field `B'` of the box, `F = V^{(N)}` in its gauge,
and a field `V` with plaquettes in `X` of at most `ε`.  The coordinates of the stages do not enter
the configurations of the last stage, and are `0` here. -/
theorem isRealFields_boxGaugedData {r s ε : ℝ} (hr : G.IsLogRadius r) (hδ : P.δ' n ≤ r)
    (hε : 𝔫.ε (P.oldOrder n) ≠ ⊤) (h : hX.boxFactor hL 𝔫 R s W ≠ 0)
    (hV : C.PlaqSmallOn n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X) ε V)
    (hW₀ : W₀ = ℓ.boxReferenceData P X 𝔫 R s (W n)) :
    hX.IsRealFields hL 𝔫 ε V (ℓ.boxGaugedData P.toOperationParams X R W₀ W)
      (ℓ.boxFluctuation P.toOperationParams X R W₀ W) (fun _ _ ↦ 0) where
  plaqSmallOn := hV
  box i hi b hb := by
    subst hW₀
    exact (hX.boxFluctuation_mem_lie_and_norm_lt hL hr hδ
      (boxFluctuationTest_eq_one_of_boxFactor_ne_zero h) hi hb).imp_right le_of_lt
  norm_coord_le := (hX.isRealFields_one_one hL 𝔫 le_rfl).norm_coord_le
  isRegularData := by
    subst hW₀
    exact hX.isRegularData_boxHalfData_boxGaugedData hL hε h

variable [NeZero N]

/-- **The reference field of the box at a pair is `V_0`** (Core, `def:box-fluctuation`(i) with
`sec:free-data`): for a centre `z` of the box at the field `Vt`, on the bonds of `𝐁_0` and of the
tree `T^r_0`, the reference field at the outer field of `z` is the reference data of the box at
`Vt`. -/
theorem IsBoxAt.boxPairReferenceAt_eq {s B₃ ϑ εp εb α : ℝ} {z : BoxPairCentre C n G}
    {Vt : GField G (C.cellNum n)} (hz : hX.IsBoxAt hL 𝔫 R s B₃ ϑ εp εb α z Vt)
    (hdef : ℓ.IsBoxDefinedAt P X 𝔫 R s Vt) {i : ℕ} {hi : i ≤ C.k} {b : Fin 4 × Site (C.cellNum i)}
    (hb : b ∈ ℓ.boxTree P.toOperationParams X R i hi ∨ b ∈ hX.boxBonds hL i hi) :
    ℓ.boxPairReferenceAt P X 𝔫 R s z z.outer.toConfig i b.1 b.2 =
      ℓ.boxReferenceData P X 𝔫 R s Vt i b.1 b.2 := by
  rw [hz.isBoxPairCentreAt.boxPairReferenceAt_eq_boxReferenceData hz.isBoxGaugeAt hX hL hb,
    boxReferenceData, boxReferenceData, boxReferenceField, boxReferenceField,
    hX.boxMinimiserAt_congr_of_outerBonds hdef fun b hb ↦ hz.outer_eq hb]

/-- **The action of `U^{(l)}_{n,X}` does not depend on the gauge of the box** (Core,
`lem:stage-invariance`(i)), where the configuration is defined. -/
theorem plaquetteActionOn_stageMinimiser_boxGaugedData {l : ℕ} {B₃ : ℝ}
    (H : (hX.stageLocalSeq hL 𝔫 l).MinimiserUniquenessHyp 𝔫.cubeTest.hr
      (ℓ.componentSupport X) 𝔫.cubeTest.hG 𝔫.cubeTest.a₀v 𝔫.cubeTest.a₁v B₃)
    (hW : hX.IsStageRegular hL 𝔫 l W) (ζ : Site C.size × Fin 4 × Fin 4 → ℝ) :
    plaquetteActionOn (ℓ.componentSupport X) ζ ((hX.stageMinimiser hL 𝔫 l
        (ℓ.boxGaugedData P.toOperationParams X R W₀ W)).extend 1).toConfig =
      plaquetteActionOn (ℓ.componentSupport X) ζ
        ((hX.stageMinimiser hL 𝔫 l W).extend 1).toConfig := by
  rw [boxGaugedData_def, stageMinimiser_gauge H (fun _ ↦ hX.boxTreeGauge_centre hL W₀ W) hW]
  exact plaquetteActionOn_eq_of_eqOnBondsIn_gauge (SupportField.eqOnBondsIn_extend_gauge _ _)

end Label.IsSmallOld

variable [NeZero N] [CompactSpace G.carrier] [ConnectedSpace G.carrier] {r : ℝ}
  {hr : G.IsLogRadius r} {hG : G.LieInput} {L : ℕ} {K : MinimiserConstants G r L}
  {Kd : BackgroundFieldNumbers} {eMc : ℕ} {c₉ B₈ c₁₀ C₁₄ : ℝ}

/-- **The Wilson terms of a treated component at the fields of the term** (Core,
`prop:wilson-terms`, `eq:wilson-terms`, `eq:wilson-terms-split`).  For the numbers of
`HasSupportMovedMinimiser.exists_wilsonTerms` there are `a₀ > 0`, `C₀ ≥ 0` and `c > 0`, and for
every `a_⋆ ≤ a₀`, constants `a` of `def:admissible` and block size `M` a number `γ₀ > 0` with the
following property.  Let `S` be an admissible system with last coupling at most `γ₀` and
`κ_s ≤ ¼`, let the tests use the mean transports, let the operation have the thresholds `δ'_i` and
the depth of `def:admissible`, and let `X` be small and old.  Let `W = V^{(N)}` be data at which the
factor `φ_Λ` of `Π_X` and the tests of `χ_n` in `X ∩ Ω_n^{∼4}` do not vanish (as at the fields of a
term with `Π_X ≠ 0`, see the implementation notes), and `W₀ = V_0` the reference data of the box at
`V_n`.  The field `B'` is that of `def:box-fluctuation`(i), in the gauge of (iv), which is the gauge
of `Label.boxGaugedData`; `W` itself may be in any gauge.  Then `U''_{n,X} = U^{(N)}_{n,X}` is
defined at `W`.  Let `U''` be any continuation of it from the support `X ∩ W⁺` to the lattice (the
Core's has the data of the layer zero on the bonds of `X` which are not in `W⁺`).  Let `U₀` be any
continuation of the configuration `U''_{n,X}` at the data with `0` in the place of `B'`
(`Label.IsSmallOld.boxZeroData`), and `K` the part of the first
order in `B'` of the background field at the base `U₀`.  With `ζ = ζ_X(1 - ζ₁)` there is one number
`𝓞_in`, `|𝓞_in| ≤ η_W` at the plaquette bound `ε_n`, with

* `g_n⁻²A(ζ_X, U^r_0) - g_n⁻²A(ζ, U''_{n,X}) = -(2g_n²)⁻¹ Σ_p ζ(p)|a₀²(D_{U₀}K)(p)|² + 𝓞_in`;
* for every function `w` of the plaquettes (the Core's `g''_n(·)⁻²`), with `K_B = g_n⁻¹K`,
  `-A(wζ_X, U''_{n,X}) + g_n⁻²A(ζ_X, U^r_0)`
  `= -A((w - g_n⁻²)ζ, U''_{n,X}) - A(wζ₁, U''_{n,X}) - ½ Σ_p a₀⁴ζ(p)|(D_{U₀}K_B)(p)|² + 𝓞_in`.

The numbers `a₀`, `C₀`, `c` do not depend on `a_⋆`, `a` or `M`.  That `η_W` tends to zero with `γ₀`
is `AdmissibleConstants.exists_wilsonTermsBound_le`. -/
theorem HasSupportMovedMinimiser.exists_wilsonTerms_of_boxFactor_ne_zero (hL28 : 28 ≤ L)
    (hK : K.IsMinimalOrbit hr hG) (hS : HasSupportMovedMinimiser K hr hG Kd)
    (hMc : L * K.R₂ * K.M₁ ≤ L ^ eMc) (hc : K.IsFreeDataConstants hr hG eMc c₉ B₈)
    (hb : K.IsBoxGeneralConstants hr hG eMc c₉ B₈ c₁₀ C₁₄) {Q : LocalisedBackgroundConstants}
    (hQ : K.TwoMinimisersComparison hr hG eMc Kd Q)
    (hsum : summationR1 L (1 / 2) (Q.δ₂ / 2) ≤ 27 * (L : ℝ) ^ eMc) :
    ∃ a₀ C₀ c : ℝ, 0 < a₀ ∧ 0 ≤ C₀ ∧ 0 < c ∧ ∀ aStar : ℝ, 0 < aStar → aStar ≤ a₀ →
      ∀ (a : AdmissibleConstants) (M : ℕ), ∃ γ₀ > (0 : ℝ),
      ∀ (S : ParameterSystem) (ĝ : ℕ → ℝ), S.IsAdmissible a ĝ → S.M = M → ĝ S.k ≤ γ₀ →
      ∀ (hL : 28 ≤ S.L) (𝔫 : StageNumbers S.toCubeSystem G),
        𝔫.MinimiserSetting K hr hG eMc → 𝔫.UsesMeanTransports →
      ∀ (n : ℕ) (ℓ : Label S.toCubeSystem n) (P : ROperationParams)
        (X : Finset (S.pi n ℓ.ord_le).Idx) (hX : ℓ.IsSmallOld P.toOperationParams X),
        𝔫.HasSystemNumbers n → S.κs ≤ 1 / 4 → P.aStar = aStar → P.depth = S.depth a ĝ n →
        (∀ i ≤ n, P.δ' i = a.opThreshold ĝ i) →
      ∀ (R : SignedPerm (Fin 4)) (W W₀ : Data G S.toScales),
        hX.boxFactor hL 𝔫 R (c₉ * (S.M : ℝ)⁻¹ ^ 10) W ≠ 0 → ℓ.IsBoxTested P X 𝔫 (W n) →
        W₀ = ℓ.boxReferenceData P X 𝔫 R (c₉ * (S.M : ℝ)⁻¹ ^ 10) (W n) →
        hX.IsStageRegular hL 𝔫 P.depth W ∧
        ∀ (U₀ U'' : GField G S.size) (Kf : Form1 N S.size),
          SupportField.restrict (ℓ.componentSupport X) U₀ =
            hX.stageMinimiser hL 𝔫 P.depth (hX.boxZeroData hL R W₀ W) →
          SupportField.restrict (ℓ.componentSupport X) U'' = hX.stageMinimiser hL 𝔫 P.depth W →
          Kf = (hX.stageLocalSeq hL 𝔫 P.depth).supportBackgroundDeriv 𝔫.cubeTest.hG
            (ℓ.componentSupport X)
            (hX.supportStageData hL 𝔫 P.depth (hX.boxZeroData hL R W₀ W)) U₀
            (Kd.Cd * (2 * P.aStar)) Kd.B₆
            (hX.boxFieldRows hL 𝔫 (ℓ.boxFluctuation P.toOperationParams X R W₀ W)) →
          (hX.stageLocalSeq hL 𝔫 P.depth).IsSupportBackgroundBase 𝔫.cubeTest.hG
              (ℓ.componentSupport X) 𝔫.cubeTest.a₀v
              (hX.supportStageData hL 𝔫 P.depth (hX.boxZeroData hL R W₀ W)) U₀
              (Kd.Cd * (2 * P.aStar)) Kd.B₆ ∧
          ∃ O : ℝ, |O| ≤ wilsonTermsBound S.toCubeSystem P n C₀ c (S.coupling n) (S.ε n) ∧
            (S.coupling n)⁻¹ ^ 2 * (plaquetteActionOn ((S.pi n ℓ.ord_le).unionSites X)
                  (ℓ.boxActionWeight X)
                  ((ℓ.boxMinimiserAt P X 𝔫 R (c₉ * (S.M : ℝ)⁻¹ ^ 10) (W n)).extend 1).toConfig).re -
                (S.coupling n)⁻¹ ^ 2 * (plaquetteActionOn ((S.pi n ℓ.ord_le).unionSites X)
                  (ℓ.boxShellActionWeight P.toOperationParams X)
                  U''.toConfig).re =
              -((S.coupling n)⁻¹ ^ 2 / 2 * ∑ p ∈ plaquettesIn ((S.pi n ℓ.ord_le).unionSites X),
                ℓ.boxShellActionWeight P.toOperationParams X p * (S.spacing 0 ^ 2 *
                  hs (D1 ((S.spacing 0 : ℝ) : ℂ) U₀.toConfig Kf p.2.1 p.2.2 p.1)) ^ 2) + O ∧
            ∀ w : Site S.size × Fin 4 × Fin 4 → ℝ,
              -(plaquetteActionOn ((S.pi n ℓ.ord_le).unionSites X)
                  (fun p ↦ w p * ℓ.boxActionWeight X p)
                  U''.toConfig).re +
                (S.coupling n)⁻¹ ^ 2 * (plaquetteActionOn ((S.pi n ℓ.ord_le).unionSites X)
                  (ℓ.boxActionWeight X)
                  ((ℓ.boxMinimiserAt P X 𝔫 R (c₉ * (S.M : ℝ)⁻¹ ^ 10) (W n)).extend 1).toConfig).re =
              -(plaquetteActionOn ((S.pi n ℓ.ord_le).unionSites X)
                  (fun p ↦ (w p - (S.coupling n)⁻¹ ^ 2) *
                    ℓ.boxShellActionWeight P.toOperationParams X p)
                  U''.toConfig).re -
                (plaquetteActionOn ((S.pi n ℓ.ord_le).unionSites X)
                  (fun p ↦ w p * ℓ.boxOldActionWeight P.toOperationParams X p)
                  U''.toConfig).re -
                1 / 2 * ∑ p ∈ plaquettesIn ((S.pi n ℓ.ord_le).unionSites X),
                  S.spacing 0 ^ 4 * ℓ.boxShellActionWeight P.toOperationParams X p *
                    hs (D1 ((S.spacing 0 : ℝ) : ℂ) U₀.toConfig
                      ((((S.coupling n)⁻¹ : ℝ) : ℂ) • Kf) p.2.1 p.2.2 p.1) ^ 2 + O := by
  obtain ⟨cb, C₂₄, hcb, hC₂₄, Hbox⟩ := hS.exists_isBoxAt hL28 hK hMc hc hb
  obtain ⟨_, _, Hreg⟩ := hS.exists_lastStage_of_boxFactor_ne_zero hL28 hK hMc hc hb
  obtain ⟨a₀, δ, C₀, c, _, ha₀, hδ, hC₀, hc₀, -, H⟩ := hS.exists_wilsonTerms hK hMc hc hb hQ hsum
  have ha₁ := K.a₁v_pos
  have hrpos := hr.pos
  refine ⟨min a₀ (K.a₁v / 2), 5 ^ 2 * C₀, c, by positivity, by positivity, hc₀,
    fun aStar ha haa a M ↦ ?_⟩
  obtain ⟨haa₀, haa₁⟩ := le_min_iff.1 haa
  obtain ⟨c₁₀', cX, hc₁₀', -, hcX, H⟩ := H aStar ha haa₀
  obtain ⟨cr, hcr, -, Hreg⟩ := Hreg aStar ha
  obtain ⟨γ₁, hγ₁, G₁⟩ := a.exists_isBoxSmall_and_mul_le L M (c := min cb (min c₁₀' cr))
    (by positivity) (5 * C₂₄ * (M : ℝ) ^ 7) hcb
  obtain ⟨γ₂, hγ₂, G₂⟩ := a.exists_labelDataSize_le (L := L) (by omega) M hδ
    (c := min cX (min cr r)) (by positivity) aStar 5
  refine ⟨min γ₁ γ₂, by positivity, ?_⟩
  rintro S ĝ hadm rfl hγ hL 𝔫 h𝔫 h𝔱 n ℓ P X hX hnum hκ rfl hN hδ' R W W₀ hφ hbox hW₀
  obtain ⟨hg₁, hg₂⟩ := le_min_iff.1 hγ
  have hSL := h𝔫.L_eq
  have hn := ℓ.ord_le
  have hεn := S.ε_pos n hn
  have hεh : 𝔫.ε (P.oldOrder n) ≠ ⊤ := by
    rw [hnum.ε_eq _ (P.oldOrder_le n)]
    exact ENNReal.ofReal_ne_top
  obtain ⟨hsm, hϑ⟩ := G₁ hadm hSL rfl hg₁ n hn
  obtain ⟨hδc, hsize⟩ := G₂ hadm hSL rfl hg₂ P rfl n hn hX.oldOrder_lt hN hδ'
  have hsm₁ : S.IsBoxSmall c₁₀' n := hsm.mono ((min_le_right _ _).trans (min_le_left _ _))
  have hsm₂ : S.IsBoxSmall cr n := hsm.mono ((min_le_right _ _).trans (min_le_right _ _))
  have hδn : P.δ' n ≤ min cr r := (hδc n le_rfl).trans (min_le_right _ _)
  -- the last stage is defined at `W`
  have hstage : hX.IsStageRegular hL 𝔫 P.depth W := by
    have hreg := (Hreg S.toCubeSystem hL 𝔫 h𝔫 h𝔱 (hnum.κs_eq ▸ S.κs_pos) (hnum.κs_eq ▸ hκ) n ℓ P X
      hX rfl hsm.seven_le_R hεh (S.ε n) hεn (hnum.ε_eq n le_rfl) hsm₂.pow_sixteen_mul_ε_le
      hsm₂.pow_five_mul_R_mul_ε_le (hδn.trans (min_le_left _ _)) R W _ hφ hbox rfl).1.isRegularData
    refine (hX.isRegularData_stageLocalData_boxGaugedData_iff hL _ W
      𝔫.two_mul_L_le_mul_pow_eMc P.depth _).1 (hreg.mono ?_)
    rw [h𝔫.a₁v_eq]
    linarith
  refine ⟨hstage, ?_⟩
  -- the box
  obtain ⟨t, ht⟩ := h𝔫.exists_ofRetained_eq h𝔱.usesAxialOrMeanTransports
  have hden : ℓ.DenominatorHyp K hr hG eMc a (ĝ S.k) S ĝ 𝔫 P X (W n) :=
    { hbox with
      isAdmissible := hadm
      ref_le := le_rfl
      κs_le := hκ
      minimiserSetting := h𝔫
      κs_eq := hnum.κs_eq
      g_eq := hnum.g_eq n le_rfl
      ε_eq := hnum.ε_eq n le_rfl
      isSmallOld := hX }
  obtain ⟨Ve, hVe, hz⟩ := Hbox hden hL ht.symm (hsm.mono (min_le_left _ _)) hϑ
  specialize hz R
  have hout : ∀ b ∈ S.outerBonds n hn ((S.pi n hn).unionSites X)
      (ℓ.treatedBox P.toOperationParams X), Ve b.1 b.2 = W n b.1 b.2 := fun b hb ↦ hz.outer_eq hb
  have hdef := Label.IsSmallOld.isBoxDefinedAt_of_boxFactor_ne_zero hφ
  have hUr := hX.boxMinimiserAt_congr_of_outerBonds hdef hout
  have hV₀ : ∀ i (hi : i ≤ S.k), ∀ b ∈ hX.boxBonds hL i hi,
      ℓ.boxPairReferenceAt P X 𝔫 R (c₉ * (S.M : ℝ)⁻¹ ^ 10)
        (ℓ.boxPairCentreAt P X 𝔫 R c₉ B₈ (Kd.trivialRadius K.a₁v) Kd.B₆ (5 * S.ε n) Ve)
          Ve.toConfig i b.1 b.2 = W₀ i b.1 b.2 := fun i hi b hb ↦
    hW₀ ▸ hz.boxPairReferenceAt_eq hX hdef (.inr hb)
  -- the proposition at the fields in the gauge of the box
  obtain ⟨W₁, W₂, hW₁, hW₂, H⟩ := H S.toCubeSystem hL 𝔫 h𝔫 h𝔱 n ℓ P X hX rfl (5 * S.ε n)
    (by positivity) (by linarith [hsm₁.pow_sixteen_mul_ε_le])
    (by linarith [hsm₁.pow_five_mul_R_mul_ε_le]) (hsize.trans (min_le_left _ _)) R Ve _ _ _
    (hX.isRealFields_boxGaugedData hr (hδn.trans (min_le_right _ _)) hεh hφ hVe hW₀)
  have htest : hX.boxFluctuationTest hL R W₀ W = 1 :=
    hW₀ ▸ Label.IsSmallOld.boxFluctuationTest_eq_one_of_boxFactor_ne_zero hφ
  have e₁ : W₁ = hX.supportStageData hL 𝔫 P.depth (ℓ.boxGaugedData P.toOperationParams X R W₀ W) :=
    Data.toComplex_injective (hW₁.trans
      (hX.lastStageData_boxFluctuation_eq_toComplex hL htest hout hV₀))
  have e₂ : W₂ = hX.supportStageData hL 𝔫 P.depth (hX.boxZeroData hL R W₀ W) :=
    Data.toComplex_injective (hW₂.trans (hX.lastStageData_zero_eq_toComplex hL hout hV₀))
  clear hW₁ hW₂
  have hmin (V : Data G S.toScales) : hX.realLabelConfig hL 𝔫 (hX.supportStageData hL 𝔫 P.depth V)
      (fun _ _ ↦ 0) P.depth = hX.stageMinimiser hL 𝔫 P.depth V :=
    (hX.realLabelConfig_depth hL 𝔫 _ _).trans
      (Label.IsSmallOld.localMinimiser_congr hX hL 𝔫 (hX.supportStageData_eqOnLayers hL 𝔫 _ V))
  rintro U₀ U'' Kf hU₀ hU'' rfl
  obtain ⟨hbase, -, H⟩ := H U₀ (hU₀.trans ((hmin _).symm.trans (by rw [e₂])))
  rw [e₂] at hbase
  refine ⟨hbase, hX.exists_wilsonTerms_eq _ (le_trans ?_
    (wilsonTermsBound_mul_le _ P n _ _ hC₀ (by norm_num) hεn.le))⟩
  -- the plaquettes of `ζ` lie in the support, where `U''` is the configuration of the stage
  have hshell : plaquetteActionOn ((S.pi n ℓ.ord_le).unionSites X)
      (ℓ.boxShellActionWeight P.toOperationParams X) ((hX.stageMinimiser hL 𝔫 P.depth
        (ℓ.boxGaugedData P.toOperationParams X R W₀ W)).extend 1).toConfig =
      plaquetteActionOn ((S.pi n ℓ.ord_le).unionSites X)
        (ℓ.boxShellActionWeight P.toOperationParams X) U''.toConfig := by
    rw [hX.plaquetteActionOn_boxShellActionWeight_eq, hX.plaquetteActionOn_boxShellActionWeight_eq,
      hX.plaquetteActionOn_stageMinimiser_boxGaugedData
        (h𝔫.minimiserHyp_stageLocalSeq hX hL P.depth).toMinimiserUniquenessHyp hstage, ← hU'']
    refine plaquetteActionOn_eq_of_eqOnBondsIn_gauge (u := 1) fun b hb ↦ ?_
    rw [Config.gauge_one, SupportField.toConfig_extend_of_mem _ hb]
    rfl
  rwa [e₁, e₂, hmin, hUr, hshell, hnum.g_eq n le_rfl] at H

end CoreLean.WilsonLoop
