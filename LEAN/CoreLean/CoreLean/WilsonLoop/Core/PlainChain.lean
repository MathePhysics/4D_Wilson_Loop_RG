module

public import CoreLean.WilsonLoop.Core.ChainCollars
public import CoreLean.WilsonLoop.Core.ChainEntries
public import CoreLean.WilsonLoop.Core.ChainRealThird
public import CoreLean.WilsonLoop.Core.ChainThirdCentre

/-!
# The plain chain

The plain chain of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`, `def:plain-chain`) is the
chain at a pair in which the treated components contribute nothing: its configurations `c^p_3`,
`c^p_2`, `c^p_1` are formed with the same localised sequences and on the same supports as those of
`def:chain-pair`, but with vanishing forms and with the averages of `𝐔` on all the inner bonds.  The
boundary field at which a term is read outside the components compares the averages of `c₁` with
those of `c^p_1` (`eq:read-boundary-field`).

At the new background `U_n`, under the regularity and smallness hypotheses below, the three
configurations are the restrictions of `U_n`. Each link forms the axial minimiser for the averages
of `U_n`. The domains of the three sequences lie in those of the new sequence, so the restriction
theorem for minimisers applies on each support.

## Main definitions

* `CoreLean.WilsonLoop.PlainCentre`: the values at the real part of the pair, the regular data.
* `CoreLean.WilsonLoop.Label.AreSmallOld.plainFirst`, `.plainSecond`, `.plainThird`: `c^p_3`,
  `c^p_2`, `c^p_1`.
* `CoreLean.WilsonLoop.Label.AreSmallOld.IsPlainChainOf`: they are the restrictions of one field.

## Main statements

* `CoreLean.WilsonLoop.DomainSeq.exists_linkMinimiser_complexAverages_eq`: a link formed with the
  averages of a field which is the minimiser for its averages gives this field.
* `CoreLean.WilsonLoop.Label.AreSmallOld.firstConfig_eq_plainFirst`: `c^p_3` is `c₃` for the box
  fields which are averages of the pair and the vanishing form.
* `CoreLean.WilsonLoop.Label.AreSmallOld.exists_isPlainChainOf`: the plain chain at a field which
  is on `W⁺ ∪ 𝒵` a minimiser of the new sequence, for every centre satisfying `IsPlainCentreFor`.
* `CoreLean.WilsonLoop.Label.AreSmallOld.exists_isPlainCentreFor`: under the background field
  hypotheses and smallness bounds the field itself gives such a centre.
* `CoreLean.WilsonLoop.Label.RChoice.ChainHyp.exists_isPlainChainOf_newBackground`: the two for
  `U_n`.
* `CoreLean.WilsonLoop.Label.AreSmallOld.IsPlainChainOf.isFrame`: there `(U_n, 1)` is a frame of
  each configuration, over the base `U_n`.

## Implementation notes

* **Not a case of the chain.**  The data `𝖵^c[𝐔]` is `1` on the bonds in the cut
  (`Label.pairCutData`), and `𝖵^{(0)}[𝐔]` is the field of the label near the old regions
  (`Label.gluedLabelData`), whatever the arguments of the chain are.  So `c^p_2` and `c^p_1` are not
  `c₂` and `c₁` at special arguments; both chains are cases of the link `DomainSeq.linkMinimiser`.
* **The supports** are those of the chain (`Core/ChainAtPair.lean`).
* **The frames.**  The Core takes the frames `(W^p_i, k^p_i)` of `lem:chain-link`, and remarks that
  at the new background `W^p_i = U_n` and `k^p_i(y) = id` at the determining points far from `Y₁ᶜ`.
  Proved here is that `(U_n, 1)` is a frame.  `IsChainLink` gives a frame for each choice of the
  axial gauge and of the form of the minimiser, and does not say that the form vanishes at vanishing
  data; so the remark about the frames of that lemma is left open.

## References

* Core `def:plain-chain` and the remark after it, `def:chain-pair`(iii)–(v), `prop:chain-real`,
  `lem:axial-representative`, `def:chain-entries`(i), `def:term-pieces`(iii).
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open SupportField

variable {N : ℕ}

/-! ### A link formed with averages -/

namespace DomainSeq

variable {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ}

/-- **The averages of a minimiser are the holomorphic averages** (Core, `lem:average-domain`(ii)):
there is `c > 0`, depending on `G`, `r` and `L`, such that this holds for a field `F` which is on
`Y` the minimiser in the axial gauge for data regular with `ε`, `B₃ε ≤ c`. -/
theorem exists_averagesAgree_of_restrict_eq_axialMinimiser [NeZero N] (hr : G.IsLogRadius r)
    (L : ℕ) :
    ∃ c > (0 : ℝ), ∀ {S : Scales}, S.L = L → ∀ {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R]
      {D : DomainSeq S e he R} {hG : G.LieInput} {𝔱 : TransportRule G S} {Y : Finset (Site S.size)}
      {a₀v a₁v B₃ ε : ℝ}, D.MinimiserUniquenessHyp hr Y hG a₀v a₁v B₃ → D.HasCollar Y →
      0 ≤ B₃ → 0 ≤ ε → ε ≤ a₁v → B₃ * ε ≤ c → ∀ {V : Data G S}, IsRegularData hr D Y V ε →
      ∀ {F : GField G S.size}, restrict Y F = axialMinimiser hr D Y hG 𝔱 a₀v a₁v V →
      D.AveragesAgree hr Y F := by
  obtain ⟨c, hc, havg⟩ := exists_fieldAverage_extend_eq_complexAverage hr L
  refine ⟨c, hc, fun {S} hS {e he R _ D hG 𝔱 Y a₀v a₁v B₃ ε} H hY hB₃ hε hε₁ hεc {V} hV {F} hF
    i hi b hb hbY ↦ ?_⟩
  have hbY' := Scales.mem_bondsWithin.1 hbY
  have hreg := H.axialMinimiser_mem_regularFields 𝔱 hε hε₁ hV
  rw [← hF] at hreg
  rw [← havg hS D H.two_mul_L_le hG (mul_nonneg hB₃ hε) hεc hreg rfl F hi b
    (Scales.mem_bondsMeeting.2 (D.mem_layerBonds.1 hb).1)
    (hY.containsLayerBlocks H.two_mul_L_le i hi b hb hbY'.1 hbY'.2), extend_restrict]

variable {S : Scales} {e e' : ℕ} {he : e ≤ S.mT} {he' : e' ≤ S.mT} {R R' : ℕ}

/-- **Centre data for a link formed with averages** (Core, `def:plain-chain`). Use the averages
of `U₀` on the inner bonds and of `U₁` on the outer bonds. The condition that `F` continues the
axial minimiser is part of `IsRegularCentre`. -/
def averagesLink (D : DomainSeq S e he R) (hr : G.IsLogRadius r) (U₀ U₁ F : GField G S.size)
    (ρ B₆ : ℝ) : MinimiserCentre G S where
  data := D.realLinkData hr (Data.averages hr U₀) U₁
  field := F
  radius := ρ
  bound := B₆

/-- **A link formed with the averages of a minimiser gives this minimiser** (Core, the remark after
`def:plain-chain`): there is `c > 0`, depending on `G`, `r` and `L`, with the following property.
Let `F` be on `Y'` the minimiser in the axial gauge of `D'` for its own averages, regular with `ε`,
`B₃ε ≤ c`.  If the configuration `U` from which the inner data are formed is `F` on the bonds of
`Y'`, and the configuration `W` before the link is `F` on the blocks of the outer bonds, then the
link with the vanishing form is `F` on the bonds of `Y'` at every regular centre satisfying
`IsCentreFor`, including the polydisc and logarithm bounds for the averages of `F`. -/
theorem exists_linkMinimiser_complexAverages_eq [NeZero N] (hr : G.IsLogRadius r) (L : ℕ) :
    ∃ c > (0 : ℝ), ∀ {S : Scales}, S.L = L → ∀ {e e' : ℕ} {he : e ≤ S.mT} {he' : e' ≤ S.mT}
      {R R' : ℕ} [NeZero R] [NeZero R'] {D : DomainSeq S e he R} {D' : DomainSeq S e' he' R'}
      {hG : G.LieInput} {Y' : Finset (Site S.size)} {a₀v a₁v B₃ ε : ℝ},
      D'.MinimiserUniquenessHyp hr Y' hG a₀v a₁v B₃ → D'.HasCollar Y' → 0 ≤ B₃ → B₃ * ε ≤ c →
      ∀ {Z : MinimiserCentre G S} {F : GField G S.size},
      D'.IsCentreFor hr hG Y' a₀v a₁v Z F ε →
      restrict Y' F =
        axialMinimiser hr D' Y' hG (TransportRule.mean S hr hG) a₀v a₁v (Data.averages hr F) →
      ∀ {U W : Config N S.size}, EqOnBondsIn Y' U F.toConfig →
      (∀ i hi, ∀ b ∈ D'.layerBonds i hi, b ∈ S.bondsWithin i hi Y' → b ∉ D.layerBonds i hi →
        EqOnBondsIn (S.bondCells hi b) W F.toConfig) →
      EqOnBondsIn Y' (D.linkMinimiser D' hG Y' Z (S.complexAverages U) 0 W) F.toConfig := by
  obtain ⟨c₁, hc₁, hlink⟩ := exists_linkMinimiser_eq (G := G) hr L
  obtain ⟨c₂, hc₂, havg⟩ := exists_averagesAgree_of_restrict_eq_axialMinimiser (G := G) hr L
  refine ⟨min c₁ c₂, lt_min hc₁ hc₂, fun {S} hS {e e' he he' R R' _ _ D D' hG Y' a₀v a₁v B₃ ε} H hY
    hB₃ hεc {Z F} hZ hF {U W} hU hW b hb ↦ ?_⟩
  refine hlink hS H hY hZ.isRegularCentre hZ.nonneg hZ.le (hεc.trans (min_le_left _ _)) hB₃
    hZ.isRegularData hF hZ.dataRows_mem hZ.norm_lt (fun i hi b hb hbY _ ↦ ?_)
    (fun i hi b hb hbY hbD ↦ ?_) b hb
  · have hbY' := Scales.mem_bondsWithin.1 hbY
    rw [← Data.toComplex_apply, ← Scales.complexAverages_toConfig_apply
      (havg hS H hY hB₃ hZ.nonneg hZ.le (hεc.trans (min_le_right _ _)) hZ.isRegularData hF i hi b hb
        hbY), Scales.complexAverages_of_le _ hi, Scales.complexAverages_of_le _ hi]
    exact Scales.complexAverage_congr fun b' hb' ↦ hU b' (bondsIn_mono
      (hY.containsLayerBlocks H.two_mul_L_le i hi b hb hbY'.1 hbY'.2) hb')
  · rw [gaugedMove_zero]
    exact hW i hi b hb hbY hbD

end DomainSeq

/-- **A configuration is its own frame** (Core, `def:chain-entries`(i)). The pair `(W₀, 1)` is a
frame over the base `W₀` of every configuration which is `W₀` on the bonds of the domain. -/
theorem IsFrame.of_eqOnBondsIn {G : GaugeGroup N} (hG : G.LieInput) {n : ℕ} [NeZero n]
    {Y : Finset (Site n)} {W₀ c : Config N n} (a : ℂ) (h : EqOnBondsIn Y c W₀) :
    IsFrame G a Y W₀ c W₀ 1 where
  exists_form := ⟨0, fun _ _ ↦ (GaugeGroup.lieCSubmodule hG).zero_mem,
    fun _ _ ↦ by rw [expMul_zero_left]⟩
  mem_complexified _ _ := one_mem _
  eq_gauge b hb := by rw [Config.gauge_one, h b hb]

/-! ### The configurations of the plain chain -/

/-- **The centre of the plain chain at a pair** (Core, `def:plain-chain`: "with the regular data of
the same configurations at the pair `(U, J(U))`"): the gauge field `U` of the pair, continuations to
the torus of the configurations `c^p_3, c^p_2, c^p_1` at the centre, and the radius of the polydiscs
and the bound of `thm:background-field`. -/
structure PlainCentre (G : GaugeGroup N) (S : Scales) where
  /-- The gauge field `U`. -/
  base : GField G S.size
  /-- The continuation of `c^p_3` at the centre. -/
  field₃ : GField G S.size
  /-- The continuation of `c^p_2` at the centre. -/
  field₂ : GField G S.size
  /-- The continuation of `c^p_1` at the centre. -/
  field₁ : GField G S.size
  /-- The radius of the polydiscs of `thm:background-field`(ii). -/
  radius : ℝ
  /-- The bound `B₆` of `thm:background-field`(ii). -/
  bound : ℝ

namespace Label

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : OperationParams}
  {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {G : GaugeGroup N} [CompactSpace G.carrier]

variable (ℓ) in
/-- The centre of the third link of the plain chain (Core, `def:plain-chain`). -/
def plainLink₁ (𝔟 : BoundaryParams C G) (Z : PlainCentre G C.toScales) :
    MinimiserCentre G C.toScales :=
  ℓ.toDomainSeq.averagesLink 𝔟.hr Z.base Z.field₂ Z.field₁ Z.radius Z.bound

namespace AreSmallOld

section Defs

variable (h𝒳 : ℓ.AreSmallOld P 𝒳) (𝔟 : BoundaryParams C G) (hL : 28 ≤ C.L)
  (Wp Y₁ Y₂ Y₃ : Finset (Site C.size)) (Z : PlainCentre G C.toScales) (U : Config N C.size)

/-- The centre of the first link of the plain chain (Core, `def:plain-chain`). -/
def plainLink₃ : MinimiserCentre G C.toScales :=
  (h𝒳.chainNewSeq hL).averagesLink 𝔟.hr Z.base Z.base Z.field₃ Z.radius Z.bound

/-- The centre of the second link of the plain chain (Core, `def:plain-chain`). -/
def plainLink₂ : MinimiserCentre G C.toScales :=
  outerSeq[h𝒳, hL, 𝔟].averagesLink 𝔟.hr Z.base Z.field₃ Z.field₂ Z.radius Z.bound

variable [NeZero N]

/-- **The first configuration `c^p_3` of the plain chain** (Core, `def:plain-chain`): the link of
the new sequence on `Y₃ ∩ (W⁺ ∪ 𝒵)`, with the averages of `𝐔` on the inner bonds and the vanishing
form. -/
def plainFirst : Config N C.size :=
  (h𝒳.chainNewSeq hL).linkMinimiser (h𝒳.newSeqOn 𝔟 hL Y₃) 𝔟.hG
    (Y₃ ∩ (Wp ∪ ℓ.treatedRegion 𝒳)) (h𝒳.plainLink₃ 𝔟 hL Z) (C.complexAverages U) 0 U

/-- **The second configuration `c^p_2` of the plain chain** (Core, `def:plain-chain`): the link of
the outer part of the cut sequence on `Y₂ ∩ (𝒴 ∩ W⁺)`, with the averages of `𝐔` on the inner bonds
and those of `c^p_3` on the outer ones. -/
def plainSecond : Config N C.size :=
  outerSeq[h𝒳, hL, 𝔟].linkMinimiser (h𝒳.outerSeqOn 𝔟 hL Y₂) 𝔟.hG
    (Y₂ ∩ (ℓ.chainOuterRegion P 𝒳 ∩ Wp)) (h𝒳.plainLink₂ 𝔟 hL Z) (C.complexAverages U) 0
      (h𝒳.plainFirst 𝔟 hL Wp Y₃ Z U)

/-- **The third configuration `c^p_1` of the plain chain** (Core, `def:plain-chain`): the link of
the sequence of the label on `Y₁ ∩ (W⁺ ∪ 𝒵)`, with the averages of `𝐔` on the inner bonds and those
of `c^p_2` on the outer ones. -/
def plainThird : Config N C.size :=
  ℓ.toDomainSeq.linkMinimiser (ℓ.labelSeqOn 𝔟 Y₁) 𝔟.hG (Y₁ ∩ (Wp ∪ ℓ.treatedRegion 𝒳))
    (ℓ.plainLink₁ 𝔟 Z) (C.complexAverages U) 0 (h𝒳.plainSecond 𝔟 hL Wp Y₂ Y₃ Z U)

/-- **The configurations of the plain chain are the restrictions of one gauge field `F`** to their
supports (Core, the remark after `def:plain-chain`), as `IsChainOf` for the chain. -/
structure IsPlainChainOf (F : GField G C.size) : Prop where
  /-- `c^p_3` is the restriction of `F`. -/
  first_eq : EqOnBondsIn (Y₃ ∩ (Wp ∪ ℓ.treatedRegion 𝒳)) (h𝒳.plainFirst 𝔟 hL Wp Y₃ Z U) F.toConfig
  /-- `c^p_2` is the restriction of `F`. -/
  second_eq : EqOnBondsIn (Y₂ ∩ (ℓ.chainOuterRegion P 𝒳 ∩ Wp))
    (h𝒳.plainSecond 𝔟 hL Wp Y₂ Y₃ Z U) F.toConfig
  /-- `c^p_1` is the restriction of `F`. -/
  third_eq : EqOnBondsIn (Y₁ ∩ (Wp ∪ ℓ.treatedRegion 𝒳))
    (h𝒳.plainThird 𝔟 hL Wp Y₁ Y₂ Y₃ Z U) F.toConfig

end Defs

variable [NeZero N] {h𝒳 : ℓ.AreSmallOld P 𝒳} {𝔟 : BoundaryParams C G} {hL : 28 ≤ C.L}
  {Wp Y₁ Y₂ Y₃ : Finset (Site C.size)} {Z : PlainCentre G C.toScales}

/-- **`c^p_3` is the first configuration of the chain** for box fields which are the averages of the
pair, and the vanishing form (Core, the remark after `def:plain-chain`). -/
theorem firstConfig_eq_plainFirst {Z' : ℓ.ChainCentre G} {A : ℓ.ChainArguments N}
    (hbase : Z'.base = Z.base) (hbox : Z'.boxField = Data.averages 𝔟.hr Z.base n)
    (hfield : Z'.field₃ = Z.field₃) (hρ : Z'.radius = Z.radius) (hB : Z'.bound = Z.bound)
    (hA : A.boxField = C.complexAverages A.config n) (hform : A.form₃ = 0) :
    h𝒳.firstConfig 𝔟 hL Wp Y₃ Z' A = h𝒳.plainFirst 𝔟 hL Wp Y₃ Z A.config := by
  have hdata : ℓ.chainBoxData P 𝒳 (Data.averages 𝔟.hr Z.base) (Data.averages 𝔟.hr Z.base n) =
      Data.averages 𝔟.hr Z.base := by
    funext i μ y
    by_cases hin : i = n
    · subst hin
      by_cases h : (μ, y) ∈ C.bondsMeeting i ℓ.ord_le (ℓ.treatedBoxRegion P 𝒳)
      · exact chainBoxData_self_of_mem h
      · exact chainBoxData_of_notMem ℓ.ord_le h
    · rw [chainBoxData_of_ne hin]
  have hpair : ℓ.pairBoxData P 𝒳 (C.complexAverages A.config n) A.config =
      C.complexAverages A.config := by
    funext i μ y
    change ite _ _ _ = _
    split_ifs with h
    · obtain ⟨hi, h⟩ := h
      obtain ⟨rfl, -⟩ := mem_chainBoxBonds.1 h
      rw [ComplexData.ofLayer, Pi.mulSingle_eq_same]
    · rfl
  rw [firstConfig, plainFirst, hA, hform, hpair, firstLink, plainLink₃, DomainSeq.averagesLink,
    hbase, hbox, hfield, hρ, hB, hdata]

/-- **Where the plain chain is one field, it is its own frame** (Core, the remark after
`def:plain-chain`, for a field `F` in the place of `U_n`): `(F, 1)` is a frame, over the base `F`,
of each of the three configurations. -/
theorem IsPlainChainOf.isFrame {U : Config N C.size} {F : GField G C.size}
    (h : h𝒳.IsPlainChainOf 𝔟 hL Wp Y₁ Y₂ Y₃ Z U F) (a : ℂ) :
    IsFrame G a (Y₃ ∩ (Wp ∪ ℓ.treatedRegion 𝒳)) F.toConfig (h𝒳.plainFirst 𝔟 hL Wp Y₃ Z U)
        F.toConfig 1 ∧
      IsFrame G a (Y₂ ∩ (ℓ.chainOuterRegion P 𝒳 ∩ Wp)) F.toConfig
        (h𝒳.plainSecond 𝔟 hL Wp Y₂ Y₃ Z U) F.toConfig 1 ∧
      IsFrame G a (Y₁ ∩ (Wp ∪ ℓ.treatedRegion 𝒳)) F.toConfig
        (h𝒳.plainThird 𝔟 hL Wp Y₁ Y₂ Y₃ Z U) F.toConfig 1 :=
  ⟨.of_eqOnBondsIn 𝔟.hG a h.first_eq, .of_eqOnBondsIn 𝔟.hG a h.second_eq,
    .of_eqOnBondsIn 𝔟.hG a h.third_eq⟩

end AreSmallOld

/-! ### The plain chain at the new background -/

/-- **The centres of the three links of the plain chain are regular centres for `F`** (Core,
`def:chain-pair`). On each support the averages of `F` are regular with constant `ε ≤ a^v_1` and
satisfy the polydisc and logarithm bounds of `DomainSeq.IsCentreFor`. -/
structure AreSmallOld.IsPlainCentreFor (h𝒳 : ℓ.AreSmallOld P 𝒳) [NeZero N] (𝔟 : BoundaryParams C G)
    (hL : 28 ≤ C.L) (Y₁ Y₂ Y₃ : Finset (Site C.size)) (Z : PlainCentre G C.toScales)
    (F : GField G C.size) (ε : ℝ) : Prop where
  /-- The first link. -/
  first : (h𝒳.newSeqOn 𝔟 hL Y₃).IsCentreFor 𝔟.hr 𝔟.hG (Y₃ ∩ ℓ.chainNewSupport 𝒳) 𝔟.a₀v 𝔟.a₁v
    (h𝒳.plainLink₃ 𝔟 hL Z) F ε
  /-- The second link. -/
  second : (h𝒳.outerSeqOn 𝔟 hL Y₂).IsCentreFor 𝔟.hr 𝔟.hG
    (Y₂ ∩ (ℓ.chainOuterRegion P 𝒳 ∩ ℓ.supportPlus)) 𝔟.a₀v 𝔟.a₁v (h𝒳.plainLink₂ 𝔟 hL Z) F ε
  /-- The third link. -/
  third : (ℓ.labelSeqOn 𝔟 Y₁).IsCentreFor 𝔟.hr 𝔟.hG (Y₁ ∩ ℓ.chainNewSupport 𝒳) 𝔟.a₀v 𝔟.a₁v
    (ℓ.plainLink₁ 𝔟 Z) F ε

/-- **The plain chain at a minimiser of the new sequence** (Core, `def:plain-chain` and
`def:term-pieces`(iii): "the third configuration of the plain chain is the restriction of `U_n`"):
there is `c > 0`, depending on `G`, `r` and `L`, with the following property.  Let the numbers be
those of `thm:minimiser`, let `F` be on `W⁺ ∪ 𝒵` the minimiser of the new sequence in the axial
gauge for regular data `V`, and let the pair be that of `F` on `Y`.  Then the three
configurations of the plain chain are the restrictions of `F`, for all domains of `def:chain-pair`
and at every centre satisfying `IsPlainCentreFor` with `B₃ε ≤ c`. -/
theorem AreSmallOld.exists_isPlainChainOf [NeZero N] {r : ℝ} (hr : G.IsLogRadius r) (L : ℕ) :
    ∃ c > (0 : ℝ), ∀ {C : CubeSystem}, C.L = L → ∀ {n : ℕ} {ℓ : Label C n} {P : OperationParams}
      {𝔟 : BoundaryParams C G}, 𝔟.r = r → ∀ {hL : 28 ≤ C.L}
      {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {h𝒳 : ℓ.AreSmallOld P 𝒳}
      {K' : MinimiserConstants G 𝔟.r C.L}, 𝔟.IsOfMinimiser K' → K'.IsMinimalOrbit 𝔟.hr 𝔟.hG →
      𝔟.𝔱 = TransportRule.mean C.toScales 𝔟.hr 𝔟.hG →
      ∀ {Y₁ Y₂ Y₃ Y : Finset (Site C.size)}, ℓ.IsChainDomains 𝔟 𝒳 Y₁ Y₂ Y₃ Y →
      ∀ {ε : ℝ}, K'.B₃ * ε ≤ c → ∀ {V : Data G C.toScales},
      IsRegularData 𝔟.hr (h𝒳.chainNewSeq hL) (ℓ.chainNewSupport 𝒳) V 𝔟.a₁v →
      ∀ {F : GField G C.size}, restrict (ℓ.chainNewSupport 𝒳) F = axialMinimiser 𝔟.hr
        (h𝒳.chainNewSeq hL) (ℓ.chainNewSupport 𝒳) 𝔟.hG 𝔟.𝔱 𝔟.a₀v 𝔟.a₁v V →
      ∀ {Z : PlainCentre G C.toScales}, h𝒳.IsPlainCentreFor 𝔟 hL Y₁ Y₂ Y₃ Z F ε →
      ∀ {U : Config N C.size}, EqOnBondsIn Y U F.toConfig →
      h𝒳.IsPlainChainOf 𝔟 hL ℓ.supportPlus Y₁ Y₂ Y₃ Z U F := by
  obtain ⟨c, hc, hlink⟩ := DomainSeq.exists_linkMinimiser_complexAverages_eq (G := G) hr L
  refine ⟨c, hc, fun {C} hCL {n ℓ P 𝔟} h𝔟r {hL 𝒳 h𝒳 K'} h𝔟 hK h𝔱 {Y₁ Y₂ Y₃ Y} hY {ε} hεc {V} hV
    {F} hF {Z} hZ {U} hU ↦ ?_⟩
  subst h𝔟r
  have HU := h𝔟.minimiserHyp_chainNewSeq hK h𝒳 hL
  -- `F` is the minimiser for its averages on every support in `W⁺ ∪ 𝒵`
  have hmin {e : ℕ} {he : e ≤ C.mT} {R : ℕ} [NeZero R] {D' : DomainSeq C.toScales e he R}
      {W : Finset (Site C.size)} (H : D'.MinimiserHyp 𝔟.hr W 𝔟.hG 𝔟.a₀v 𝔟.a₁v K'.B₃)
      (hW : W ⊆ ℓ.chainNewSupport 𝒳) (hΩ : ∀ j, D'.Ω j ⊆ (h𝒳.chainNewSeq hL).Ω j)
      (hreg : IsRegularData 𝔟.hr D' W (Data.averages 𝔟.hr F) ε) (hε : ε ≤ 𝔟.a₁v) :
      restrict W F = axialMinimiser 𝔟.hr D' W 𝔟.hG (TransportRule.mean C.toScales 𝔟.hr 𝔟.hG)
        𝔟.a₀v 𝔟.a₁v (Data.averages 𝔟.hr F) :=
    h𝔱 ▸ HU.toMinimiserUniquenessHyp.restrict_eq_axialMinimiser_averages HU.hasCollar
      H.toMinimiserUniquenessHyp H.hasCollar hW hΩ hV hF (hreg.mono hε)
  have hΩ₁ (j : ℕ) : ℓ.toDomainSeq.Ω j ⊆ (h𝒳.chainNewSeq hL).Ω j :=
    (h𝒳.Ω_subset_chainOldΩ j).trans (chainOldΩ_subset_chainNewΩ j)
  have hsupp₂ : Y₂ ∩ (ℓ.chainOuterRegion P 𝒳 ∩ ℓ.supportPlus) ⊆ ℓ.chainNewSupport 𝒳 :=
    fun x hx ↦ subset_union_left (mem_inter.1 (mem_inter.1 hx).2).2
  have hY₃ : Y₃ ⊆ Y := (CubeGrid.subset_enlargeSites _ 1 _).trans hY.third
  have hY₂ : Y₂ ⊆ Y := hY.subset₂₃.trans hY₃
  have H₃ := h𝔟.minimiserHyp_newSeqOn hK h𝒳 hL hY.isUnion₃
  have H₂ := h𝔟.minimiserHyp_outerSeqOn hK h𝒳 hL hY.isUnion₂
  have H₁ := h𝔟.minimiserHyp_labelSeqOn_chainNewSupport hK h𝒳 hL
    (hg := by have := 𝔟.eMc_add_two_le; have := C.eM_le_mT; omega)
    (hY.isUnion₁.of_dvd (Scales.grid_side_dvd _ _ (Nat.le_add_right _ _)))
  have h₃ : EqOnBondsIn (Y₃ ∩ ℓ.chainNewSupport 𝒳) (h𝒳.plainFirst 𝔟 hL ℓ.supportPlus Y₃ Z U)
      F.toConfig :=
    hlink hCL H₃.toMinimiserUniquenessHyp H₃.hasCollar K'.B₃_nonneg hεc hZ.first
      (hmin H₃ inter_subset_right (fun j ↦ DomainSeq.localisedSeq_Ω_subset j)
        hZ.first.isRegularData hZ.first.le)
      (fun b hb ↦ hU b (bondsIn_mono (inter_subset_left.trans hY₃) hb))
      fun i hi b hb hbY _ b' hb' ↦ hU b' (bondsIn_mono ((H₃.containsLayerBlocks i hi b hb
        (Scales.mem_bondsWithin.1 hbY).1 (Scales.mem_bondsWithin.1 hbY).2).trans
          (inter_subset_left.trans hY₃)) hb')
  have h₂ : EqOnBondsIn (Y₂ ∩ (ℓ.chainOuterRegion P 𝒳 ∩ ℓ.supportPlus))
      (h𝒳.plainSecond 𝔟 hL ℓ.supportPlus Y₂ Y₃ Z U) F.toConfig :=
    hlink hCL H₂.toMinimiserUniquenessHyp H₂.hasCollar K'.B₃_nonneg hεc hZ.second
      (hmin H₂ hsupp₂ (fun j ↦ (DomainSeq.localisedSeq_Ω_subset j).trans
        (h𝒳.chainOuterSeq_Ω_subset_chainNewSeq_Ω hL 𝔟.M₁_le 𝔟.eMc_add_two_le j))
          hZ.second.isRegularData hZ.second.le)
      (fun b hb ↦ hU b (bondsIn_mono (inter_subset_left.trans hY₂) hb))
      fun i hi b hb hbY _ b' hb' ↦ h₃ b' (bondsIn_mono ((H₂.containsLayerBlocks i hi b hb
        (Scales.mem_bondsWithin.1 hbY).1 (Scales.mem_bondsWithin.1 hbY).2).trans
          (subset_inter (inter_subset_left.trans hY.subset₂₃) hsupp₂)) hb')
  refine ⟨h₃, h₂, hlink hCL H₁.toMinimiserUniquenessHyp H₁.hasCollar K'.B₃_nonneg hεc hZ.third
    (hmin H₁ inter_subset_right (fun j ↦ (DomainSeq.localisedSeq_Ω_subset j).trans (hΩ₁ j))
      hZ.third.isRegularData hZ.third.le)
    (fun b hb ↦ hU b (bondsIn_mono (inter_subset_left.trans (hY.subset₁₂.trans hY₂)) hb))
    fun i hi b hb hbY hbD b' hb' ↦ ?_⟩
  -- the blocks of an outer bond lie in `W⁺` and outside `𝒲₃`
  have hcY := (H₁.containsLayerBlocks i hi b hb (Scales.mem_bondsWithin.1 hbY).1
    (Scales.mem_bondsWithin.1 hbY).2).trans inter_subset_left
  refine h₂ b' (bondsIn_mono (subset_inter (hcY.trans hY.subset₁₂) (subset_inter
    ((h𝒳.bondCells_subset_compl_chainNbhd_of_mem_layerBonds_labelSeqOn hL hY.unionSites_subset hb
      hbD hcY).trans (compl_subset_compl.2 (chainNbhd_mono (by norm_num))))
        (bondCells_subset_supportPlus_of_mem_layerBonds_labelSeqOn hb hbD))) hb')

/-- **The centre of the plain chain at a background** (Core, `def:plain-chain` with the last
sentence of `def:chain-pair`): there are `c > 0` and `A ≥ 1`, depending on `G`, `r` and `L`, with
the following property. Let the numbers be those of `thm:minimiser` and `thm:background-field`, and
suppose `B₃a^v_1 ≤ c` and `15N ≤ C'_d`. Let `F` be on `W⁺ ∪ 𝒵` the axial minimiser for the mean
transport of the new sequence for regular data, in `𝔘(α)` with `0 ≤ α`, `Aα ≤ ε` and
`C'_dε ≤ a^v_1`. Then `F` itself, in the place of the four fields of the centre, with the radius
`C_dε` and the bound `B₆`, is a centre for `F`, whose averages are regular with `2L²α`, for all
domains of `def:chain-pair` with `Y ⊆ W⁺ ∪ 𝒵`. -/
theorem AreSmallOld.exists_isPlainCentreFor [NeZero N] {r : ℝ} (hr : G.IsLogRadius r) (L : ℕ) :
    ∃ c A : ℝ, 0 < c ∧ 1 ≤ A ∧ ∀ {C : CubeSystem}, C.L = L → ∀ {n : ℕ} {ℓ : Label C n}
      {P : OperationParams} {𝔟 : BoundaryParams C G}, 𝔟.r = r → ∀ {hL : 28 ≤ C.L}
      {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {h𝒳 : ℓ.AreSmallOld P 𝒳}
      {K' : MinimiserConstants G 𝔟.r C.L} {Kd : BackgroundFieldNumbers}
      {PN : PropagatorNumbers C.L K'.R₂}, 𝔟.IsOfMinimiser K' → K'.IsMinimalOrbit 𝔟.hr 𝔟.hG →
      HasSupportBackgroundField K' 𝔟.hr 𝔟.hG PN Kd →
      𝔟.𝔱 = TransportRule.mean C.toScales 𝔟.hr 𝔟.hG → K'.B₃ * 𝔟.a₁v ≤ c → 15 * N ≤ Kd.Cd' →
      ∀ {Y₁ Y₂ Y₃ Y : Finset (Site C.size)}, ℓ.IsChainDomains 𝔟 𝒳 Y₁ Y₂ Y₃ Y →
      Y ⊆ ℓ.chainNewSupport 𝒳 → ∀ {α ε : ℝ}, 0 ≤ α → A * α ≤ ε → Kd.Cd' * ε ≤ 𝔟.a₁v →
      ∀ {V : Data G C.toScales},
      IsRegularData 𝔟.hr (h𝒳.chainNewSeq hL) (ℓ.chainNewSupport 𝒳) V 𝔟.a₁v →
      ∀ {F : GField G C.size}, restrict (ℓ.chainNewSupport 𝒳) F = axialMinimiser 𝔟.hr
        (h𝒳.chainNewSeq hL) (ℓ.chainNewSupport 𝒳) 𝔟.hG 𝔟.𝔱 𝔟.a₀v 𝔟.a₁v V →
      restrict (ℓ.chainNewSupport 𝒳) F ∈
        regularFields (h𝒳.chainNewSeq hL) (ℓ.chainNewSupport 𝒳) 𝔟.hG α →
      h𝒳.IsPlainCentreFor 𝔟 hL Y₁ Y₂ Y₃ ⟨F, F, F, F, Kd.Cd * ε, Kd.B₆⟩ F
        (2 * ((L : ℝ) ^ 2 * α)) := by
  obtain ⟨c, A, hc, hA, hcentre⟩ := exists_isCentreFor_localisedSeq (G := G) hr L
  refine ⟨c, max A (2 * (L : ℝ) ^ 2), hc, hA.trans (le_max_left _ _), ?_⟩
  intro C hCL n ℓ P 𝔟 h𝔟r hL 𝒳 h𝒳 K' Kd PN h𝔟 hK hS h𝔱 hBc hN Y₁ Y₂ Y₃ Y hY hYW α ε hα hAε hε V hV F
    hF hreg
  subst h𝔟r hCL
  have HU := h𝔟.minimiserHyp_chainNewSeq hK h𝒳 hL
  have hL₀ : (0 : ℝ) ≤ (C.L : ℝ) ^ 2 := sq_nonneg _
  have hAα : A * (α + 0) ≤ ε := by
    rw [add_zero]
    exact (mul_le_mul_of_nonneg_right (le_max_left _ _) hα).trans hAε
  have hLα : 2 * ((C.L : ℝ) ^ 2 * α) ≤ ε := by
    rw [← mul_assoc]
    exact (mul_le_mul_of_nonneg_right (le_max_right _ _) hα).trans hAε
  have hε₀ : 0 ≤ ε := le_trans (by positivity) hLα
  have hε₁ : ε ≤ 𝔟.a₁v := Kd.le_of_Cd'_mul_le hε₀ hε
  have hεc : ε ≤ c := (hε₁.trans (le_mul_of_one_le_left (hε₀.trans hε₁) K'.one_le_B₃)).trans hBc
  have hεa₀ : 30 * N * K'.B₃ * ε ≤ 𝔟.a₀v :=
    h𝔟.a₀v_eq ▸ K'.thirty_mul_B₃_mul_le_a₀v hN hε₀ (h𝔟.a₁v_eq ▸ hε)
  -- on a support in `W⁺ ∪ 𝒵` the field is the minimiser for its averages, continued by itself
  have hfield {e : ℕ} {he : e ≤ C.mT} {R : ℕ} [NeZero R] {D' : DomainSeq C.toScales e he R}
      {W : Finset (Site C.size)} (H : D'.MinimiserHyp 𝔟.hr W 𝔟.hG 𝔟.a₀v 𝔟.a₁v K'.B₃)
      (hW : W ⊆ ℓ.chainNewSupport 𝒳) (hΩ : ∀ j, D'.Ω j ⊆ (h𝒳.chainNewSeq hL).Ω j) :
      F = (axialMinimiser 𝔟.hr D' W 𝔟.hG (TransportRule.mean C.toScales 𝔟.hr 𝔟.hG) 𝔟.a₀v 𝔟.a₁v
        (Data.averages 𝔟.hr F)).extend F := by
    have havg : IsRegularData 𝔟.hr D' W (Data.averages 𝔟.hr F) (2 * ((C.L : ℝ) ^ 2 * α)) := by
      have h := isRegularData_averages_extend_of_mem_regularFields 𝔟.hr D' H.two_mul_L_le
        H.hasCollar (h𝒳.chainNewSeq hL) hΩ hW 𝔟.hG hα
        (h𝔟.le_regAvgSmallConst_of_two_mul_le (hLα.trans hε₁)) hreg F
      rwa [extend_restrict] at h
    have h := HU.toMinimiserUniquenessHyp.restrict_eq_axialMinimiser_averages HU.hasCollar
      H.toMinimiserUniquenessHyp H.hasCollar hW hΩ hV hF (havg.mono (hLα.trans hε₁))
    rw [h𝔱] at h
    rw [← h, extend_restrict]
  have hdata {e : ℕ} {he : e ≤ C.mT} {R : ℕ} (D : DomainSeq C.toScales e he R) :
      D.realLinkData 𝔟.hr (Data.averages 𝔟.hr F) F = Data.averages 𝔟.hr F :=
    Data.piecewise_self _
  have hdev {e : ℕ} {he : e ≤ C.mT} {R : ℕ} (D : DomainSeq C.toScales e he R)
      (W : Finset (Site C.size)) : (Data.averages 𝔟.hr F).DeviationOnLayersLe D W
        (Data.averages 𝔟.hr F) 0 := fun j _ b _ _ _ ↦ by
    simp [bondDeviation]
  have hsupp₂ : Y₂ ∩ (ℓ.chainOuterRegion P 𝒳 ∩ ℓ.supportPlus) ⊆ ℓ.chainNewSupport 𝒳 :=
    fun x hx ↦ subset_union_left (mem_inter.1 (mem_inter.1 hx).2).2
  have hY₁ : (C.grid (𝔟.eMc + 1) (by
      have := 𝔟.eMc_add_two_le; have := C.eM_le_mT; omega)).IsUnion Y₁ :=
    hY.isUnion₁.of_dvd (Scales.grid_side_dvd _ _ (Nat.le_add_right _ _))
  have H₃ := h𝔟.minimiserHyp_newSeqOn hK h𝒳 hL hY.isUnion₃
  have H₂ := h𝔟.minimiserHyp_outerSeqOn hK h𝒳 hL hY.isUnion₂
  have H₁ := h𝔟.minimiserHyp_labelSeqOn_chainNewSupport hK h𝒳 hL hY₁
  have hΩ₁ (j : ℕ) : ℓ.toDomainSeq.Ω j ⊆ (h𝒳.chainNewSeq hL).Ω j :=
    (h𝒳.Ω_subset_chainOldΩ j).trans (chainOldΩ_subset_chainNewΩ j)
  have hΩ₂ := h𝒳.chainOuterSeq_Ω_subset_chainNewSeq_Ω hL 𝔟.M₁_le 𝔟.eMc_add_two_le
  obtain ⟨W, hW⟩ := h𝔟.exists_support_chainNewSeq_eq_chainNewSupport h𝒳 hL
  obtain ⟨Wp, hWp⟩ := h𝔟.exists_support_toDomainSeq_eq_supportPlus ℓ
  refine ⟨?_, ?_, ?_⟩
  · have hf := hfield H₃ inter_subset_right fun j ↦ DomainSeq.localisedSeq_Ω_subset j
    rw [← hW] at hf ⊢
    refine (hcentre rfl rfl h𝔟 hK hS W 𝔟.eMc_le_eM ℓ.ord_le
      (𝔟.isUnion_grid_of_isUnion_pi hY.isUnion₃) hε₀ hεc hε hεa₀
      (𝔟.eMc_le_eM.trans (Nat.le_add_right _ n))
      ((CubeGrid.enlargeSites_mono _ 1 inter_subset_left).trans (hY.third.trans hYW)) hα le_rfl hAα
      hreg ?_ ?_ rfl rfl).1
    · rw [plainLink₃, DomainSeq.averagesLink, hdata]
      exact hdev _ _
    · rw [plainLink₃, DomainSeq.averagesLink, hdata]
      exact hf
  · have hnbhd := h𝒳.enlargeSites_inter_chainOuterRegion_subset 𝔟.eMc_add_two_le
      (hm := 𝔟.eMc_le_eM.trans (C.eM_le_mT.trans (Nat.le_add_right _ _)))
      (hY.second.trans ((CubeGrid.subset_enlargeSites _ 1 _).trans (hY.third.trans hYW)))
    have hf := hfield H₂ hsupp₂ fun j ↦ (DomainSeq.localisedSeq_Ω_subset j).trans (hΩ₂ j)
    rw [← hWp] at hnbhd hf ⊢
    refine (hcentre rfl rfl h𝔟 hK hS (h𝒳.chainOuterInterSupport hL 𝔟.M₁_le 𝔟.eMc_add_two_le
      (h𝔟.M₁_eq.symm ▸ K'.M₁_pos) h𝔟.eM₁_le_eM h𝔟.R₂_mul_M₁_le Wp) le_rfl ℓ.ord_le
      (𝔟.isUnion_grid_of_isUnion_pi hY.isUnion₂) hε₀ hεc hε hεa₀ le_rfl hnbhd hα le_rfl hAα
      (regularFields_subset_of_Ω_subset hΩ₂ (restrict_mem_regularFields_of_subset
        (hWp.le.trans subset_union_left) hreg)) ?_ ?_ rfl rfl).1
    · rw [plainLink₂, DomainSeq.averagesLink, hdata]
      exact hdev _ _
    · rw [plainLink₂, DomainSeq.averagesLink, hdata]
      exact hf
  · have hf := hfield H₁ inter_subset_right fun j ↦
      (DomainSeq.localisedSeq_Ω_subset j).trans (hΩ₁ j)
    obtain ⟨W', hW'⟩ : ∃ W' : ℓ.toDomainSeq.Support K'.eM₁ h𝔟.eM₁_le K'.R₂,
        W'.sites = ℓ.chainNewSupport 𝒳 := ⟨W.ofΩOneSubset (hΩ₁ 1), hW⟩
    have hnbhd : (C.grid 𝔟.eMc (𝔟.eMc_le_eM.trans (C.eM_le_mT.trans
        (Nat.le_add_right _ _)))).enlargeSites 1 (Y₁ ∩ ℓ.chainNewSupport 𝒳) ⊆
          ℓ.chainNewSupport 𝒳 :=
      (CubeGrid.enlargeSites_mono _ 1 inter_subset_left).trans (hY.enlargeSites_subset.trans hYW)
    rw [← hW'] at hf hnbhd hreg ⊢
    refine (hcentre rfl rfl h𝔟 hK hS (D₀ := ℓ.toDomainSeq) W' 𝔟.eMc_le_eM ℓ.ord_le hY₁ hε₀ hεc hε
      hεa₀ le_rfl hnbhd hα le_rfl hAα (regularFields_subset_of_Ω_subset hΩ₁ hreg) ?_ ?_ rfl rfl).1
    · rw [plainLink₁, DomainSeq.averagesLink, hdata]
      exact hdev _ _
    · rw [plainLink₁, DomainSeq.averagesLink, hdata]
      exact hf

/-- **At the new background the three configurations of the plain chain are the restrictions of
`U_n`** (Core, the remark after `def:plain-chain`; `def:term-pieces`(iii): "the third configuration
of the plain chain is the restriction of `U_n`"): there are `c > 0` and `A ≥ 1`, depending on `G`,
`r_G` and `L`, with the following property. Use mean transport, `L ≥ 28`, (H1)–(H3), `thm:minimiser`
and `thm:background-field` at numbers with `B₃a^v_1 ≤ c`, `15N ≤ C'_d`, `A B₃ε₁ ≤ ε` and
`C'_dε ≤ a^v_1`, and let the domains be those of `def:chain-pair` with `Y ⊆ W⁺ ∪ 𝒵`.  Let `F`
continue `U_n`, and let the configuration of the pair be `F` on the bonds of `Y`.  Then the
plain chain with the centre `F` is `F`. -/
theorem RChoice.ChainHyp.exists_isPlainChainOf_newBackground [NeZero N] {r : ℝ}
    (hr : G.IsLogRadius r) (L : ℕ) :
    ∃ c A : ℝ, 0 < c ∧ 1 ≤ A ∧ ∀ {C : CubeSystem}, C.L = L → ∀ {n : ℕ} {ℓ : Label C n}
      {P : OperationParams} {𝔟 : BoundaryParams C G}, 𝔟.r = r → ∀ {hL : 28 ≤ C.L} {ρ : ℓ.RChoice}
      {hρ : ρ.TreatsSmallOld P} {K' : MinimiserConstants G 𝔟.r C.L} {Kd : BackgroundFieldNumbers}
      {K : CriticalExpansionNumbers} {ε₁ α₀ α₁ : ℝ} {V W₀ : Data G C.toScales}
      {VΛ Vn : GField G (C.cellNum n)}
      (_ : ρ.ChainHyp 𝔟 hL hρ K' Kd K ε₁ α₀ α₁ V W₀ VΛ Vn) {PN : PropagatorNumbers C.L K'.R₂},
      K'.IsMinimalOrbit 𝔟.hr 𝔟.hG → HasSupportBackgroundField K' 𝔟.hr 𝔟.hG PN Kd →
      𝔟.𝔱 = TransportRule.mean C.toScales 𝔟.hr 𝔟.hG → K'.B₃ * 𝔟.a₁v ≤ c → 15 * N ≤ Kd.Cd' →
      ∀ {Y₁ Y₂ Y₃ Y : Finset (Site C.size)}, ℓ.IsChainDomains 𝔟 ρ.treated Y₁ Y₂ Y₃ Y →
      Y ⊆ ℓ.chainNewSupport ρ.treated →
      ∀ {ε : ℝ}, A * (K'.B₃ * ε₁) ≤ ε → Kd.Cd' * ε ≤ 𝔟.a₁v →
      ∀ {F : GField G C.size},
      restrict (ℓ.chainNewSupport ρ.treated) F = ρ.chainNewMember 𝔟 hL hρ V Vn →
      ∀ {U : Config N C.size}, EqOnBondsIn Y U F.toConfig →
      hρ.IsPlainChainOf 𝔟 hL ℓ.supportPlus Y₁ Y₂ Y₃ ⟨F, F, F, F, Kd.Cd * ε, Kd.B₆⟩ U F := by
  obtain ⟨c₁, hc₁, hchain⟩ := AreSmallOld.exists_isPlainChainOf (G := G) hr L
  obtain ⟨c₂, A, hc₂, hA, hcentre⟩ := AreSmallOld.exists_isPlainCentreFor (G := G) hr L
  refine ⟨min c₁ c₂, A, lt_min hc₁ hc₂, hA, ?_⟩
  intro C hCL n ℓ P 𝔟 h𝔟r hL ρ hρ K' Kd K ε₁ α₀ α₁ V W₀ VΛ Vn H PN hK hS h𝔱 hBc hN Y₁ Y₂ Y₃ Y hY hYW
    ε hAε hε F hF U hU
  have HU := (H.isOfMinimiser.minimiserHyp_chainNewSeq hK hρ hL).toMinimiserUniquenessHyp
  have hV := H.isRegularData_new.mono H.ε₁_le_a₁v
  have hreg := H.restrict_mem_regularFields_of_eq_chainNewMember hK hF
  rw [RChoice.chainNewMember, HU.measurableAxialMinimiser_eq] at hF
  have hZ := hcentre hCL h𝔟r H.isOfMinimiser hK hS h𝔱 (hBc.trans (min_le_right _ _)) hN hY hYW
    (mul_nonneg K'.B₃_nonneg H.ε₁_pos.le) hAε hε hV hF hreg
  exact hchain hCL h𝔟r H.isOfMinimiser hK h𝔱 hY ((mul_le_mul_of_nonneg_left hZ.first.le
    K'.B₃_nonneg).trans (hBc.trans (min_le_left _ _))) hV hF hZ hU

end Label

end CoreLean.WilsonLoop
