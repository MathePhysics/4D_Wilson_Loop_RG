module

public import CoreLean.WilsonLoop.Core.BodyChainReal
public import CoreLean.WilsonLoop.Core.BodySecondConfig
public import CoreLean.WilsonLoop.Core.ChainCentreNumbers
public import CoreLean.WilsonLoop.Core.WilsonConfigurationMoves
public import CoreLean.WilsonLoop.Core.WilsonConfigurationsAtPair
public import CoreLean.WilsonLoop.Core.WilsonTailAtRealPair

/-!
# The centres and the links of the body at a pair of the evaluation set

The bound of `ω'_T` in the proof of `prop:lumped-real` (Core, `Continuum Limit
Drafts/BALABAN_CORE.tex`) has two hypotheses on the chain of the body of a component `X`: its
centres are regular (`Label.AreSmallOld.AreBodyCentresRegular`), and its links are real
(`Label.AreSmallOld.AreBodyLinksReal`).  This file proves them from the conditions of
`lem:component-hypotheses`(ii): the centres of the Wilson part at the field `U` of the base, the
hypotheses of `prop:first-configuration` and `prop:second-configuration` on the reference field, and
the explicit conditions of `def:evaluation-pairs` on a pair over `U`.

## Main statements

* `CoreLean.WilsonLoop.HasSupportMovedMinimiser.exists_fullCentre_and_defined`: the centre of
  `c₃^full` is regular, and `c₃^full` is defined at the pair.
* `CoreLean.WilsonLoop.Label.AreSmallOld.IsWilsonPartCentreAt.areBodyCentresRegular`: the four
  centres are regular.
* `CoreLean.WilsonLoop.Label.AreSmallOld.AreBodyConfigsReal.areBodyLinksReal`: the links are real at
  a pair at which `c₃` and `c₂` are.

## Implementation notes

The conditions on the centres say of the centre of `c₃^full` only that it is formed at the averages
of `U`.  That these are regular follows from the plaquettes of `U`, which a pair over `U` bounds.

The pair has small plaquettes on `𝖻_X^{∼2}`, the domain of the first configuration, on which its
explicit conditions are asked.  `Label.AreSmallOld.AreBodyLinksReal` asks no more.

## References

* Core, `lem:component-hypotheses`(ii), `def:chain-pair`(ii)–(v), `def:wilson-part`,
  `lem:wilson-configurations`, `prop:lumped-real`, `def:evaluation-pairs`.
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Label

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} {L eMc : ℕ}
  {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput}
  {Kd : BackgroundFieldNumbers}

/-- **`c₃^full` at a pair of the evaluation set** (Core, `lem:wilson-configurations`,
`def:wilson-part`, `def:evaluation-pairs`): there are `c > 0` and `C_τ ≥ 1` with the following
property.  Let `ε ≤ c`, let the centre of `c₃^full` be formed with the number `ε` at the averages of
a gauge field `U₀` whose restriction to `Y ⊇ 𝖻_X^{∼2}` is `U`, and let `𝐔 = e^{ia₀A'}U` be a pair
with the explicit conditions of `def:evaluation-pairs` for the new sequence, with plaquettes at most
`α`, `2L²α ≤ ε`, and forms at most `τ`, `C_ττ ≤ ε`.  Then the centre is regular and `c₃^full` is
defined at the pair. -/
theorem HasSupportMovedMinimiser.exists_fullCentre_and_defined
    (hS : HasSupportMovedMinimiser K hr hG Kd) (hK : K.IsMinimalOrbit hr hG)
    (hMc : L * K.R₂ * K.M₁ ≤ L ^ eMc) :
    ∃ c Cτ : ℝ, 0 < c ∧ 1 ≤ Cτ ∧ ∀ {C : CubeSystem} {𝔫 : StageNumbers C G},
      𝔫.MinimiserSetting K hr hG eMc → ∀ {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
      {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳}
      {hL : 28 ≤ C.L} {X : Finset (C.pi n ℓ.ord_le).Idx}, X ∈ 𝒳 →
      ∀ {𝒵 : ℓ.BodyCentre P.toOperationParams G 𝔫.cubeTest.hG} {ε α τ : ℝ}, 0 ≤ α →
      2 * ((C.L : ℝ) ^ 2 * α) ≤ ε → 0 ≤ τ → Cτ * τ ≤ ε → ε ≤ c →
      ∀ {Y : Finset (Site C.size)}, ℓ.bodyDomain X 2 ⊆ Y → ∀ {U₀ : GField G C.size}
        {U : SupportField G Y}, SupportField.restrict Y U₀ = U →
      (h𝒳.newSeqOn 𝔫.toBoundaryParams hL (ℓ.bodyDomain X 2)).IsCentreAt 𝔫.cubeTest.hr
        𝔫.cubeTest.hG (ℓ.bodyDomain X 2 ∩ ℓ.chainNewSupport 𝒳) 𝔫.cubeTest.a₀v 𝔫.cubeTest.a₁v Kd ε
          (Data.averages 𝔫.cubeTest.hr U₀) 𝒵.full →
      ∀ {βd Br : ℝ} {bd : LayerBounds} {q : PairOn N Y} {A' : Form1 N C.size}
        {E : SecondEntryForms N C.size},
      IsLayerPairRep C G βd Br (h𝒳.chainNewSeq hL).Ω n bd q U A' E →
      (∀ m ≤ n, bd.plaq m ≤ α) → (∀ m ≤ n, bd.form m ≤ τ) →
      (h𝒳.newSeqOn 𝔫.toBoundaryParams hL (ℓ.bodyDomain X 2)).IsRegularCentre 𝔫.cubeTest.hr
        𝔫.cubeTest.hG (ℓ.bodyDomain X 2 ∩ ℓ.chainNewSupport 𝒳) 𝔫.cubeTest.a₀v 𝔫.cubeTest.a₁v
          𝒵.full ∧
      (h𝒳.newSeqOn 𝔫.toBoundaryParams hL (ℓ.bodyDomain X 2)).IsCentredMinimiserDefined
        𝔫.cubeTest.hG (ℓ.bodyDomain X 2 ∩ ℓ.chainNewSupport 𝒳) 𝔫.cubeTest.a₀v 𝒵.full
          (C.complexAverages q.toConfig) := by
  obtain ⟨d₁, Cτ, hd₁, hCτ, HA⟩ := AreSmallOld.exists_averages_of_isLayerPairRep (N := N) hr hG L
  obtain ⟨d₂, Cg, hd₂, -, Hfull⟩ := hS.exists_isMovedConfig_fullConfig hK hMc
  have ha₁v := K.a₁v_pos
  have hB₃ := K.B₃_nonneg
  have hB₆ := Kd.B₆_nonneg
  have hCd := Kd.one_le_Cd
  have hCd' := Kd.one_le_Cd'
  refine ⟨min (min d₁ d₂) (min (K.a₁v / Kd.Cd') (min (d₂ / (K.B₃ + 1)) (d₂ / (Kd.B₆ + 1)))),
    max 1 Cτ, by positivity, le_max_left _ _, ?_⟩
  intro C 𝔫 h𝔫 n ℓ P 𝒳 h𝒳 hL X hX 𝒵 ε α τ hα hαε hτ hτε hεc Y hY U₀ U hU hZ βd Br bd q A' E hq hbα
    hbτ
  obtain rfl := h𝔫.L_eq
  obtain rfl := h𝔫.r_eq
  obtain rfl := h𝔫.eMc_eq
  have h𝔟 : 𝔫.toBoundaryParams.IsOfMinimiser K := ⟨h𝔫.cubeTest_eq, hMc⟩
  simp only [le_min_iff] at hεc
  rw [le_div_iff₀' (by linarith), le_div_iff₀' (by linarith), le_div_iff₀' (by linarith)] at hεc
  obtain ⟨⟨hε₁, hε₂⟩, hεa, hεB₃, hεB₆⟩ := hεc
  have hL₁ : (1 : ℝ) ≤ (C.L : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast C.L_pos)
  have hαL : α ≤ (C.L : ℝ) ^ 2 * α := le_mul_of_one_le_left hα hL₁
  have hε : 0 ≤ ε := by linarith
  have hττ : τ ≤ ε := (le_mul_of_one_le_left hτ (le_max_left _ _)).trans hτε
  have hη : Cτ * τ ≤ ε := (mul_le_mul_of_nonneg_right (le_max_right _ _) hτ).trans hτε
  have hη₀ : 0 ≤ Cτ * τ := by positivity
  obtain ⟨-, hreg, -, hmove, -⟩ :=
    HA rfl h𝔟 hK h𝒳 hL hX hY hU hq hα (by linarith) hτ (by linarith) hbα hbτ
  have hreg := hreg.mono hαε
  refine ⟨?_, (Hfull h𝔫 hε hεa (by nlinarith) hreg hZ hη₀ (by nlinarith) (by linarith)
    (by nlinarith) hmove).1⟩
  obtain ⟨W, hW⟩ := h𝔟.exists_support_newSeqOn h𝒳 hL (isUnion_bodyDomain (ℓ := ℓ) (X := X) (k := 2))
  rw [← hW] at hreg hZ ⊢
  rw [h𝔫.a₀v_eq, h𝔫.a₁v_eq] at hZ ⊢
  exact hZ.isRegularCentre hS hK (h𝔫.fits le_rfl (by norm_num) _) hMc le_rfl hε hεa hreg

namespace Label.AreSmallOld

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
  {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳}
  {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G}
  {R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)} {s : ℝ}
  {X : Finset (C.pi n ℓ.ord_le).Idx} {𝒵 : ℓ.BodyCentre P.toOperationParams G 𝔫.cubeTest.hG}
  {f : Finset (C.pi n ℓ.ord_le).Idx → ComponentFields C n P.toOperationParams G}

/-- **The centres of the four configurations of the body are regular** (Core, `def:chain-pair`(ii),
`lem:component-hypotheses`(ii)): those of `c₃` and `c₂` by the hypotheses of
`prop:first-configuration` and `prop:second-configuration`, that of `c₁` by
`lem:support-moved-minimiser`, since its data are regular with the constant `ε_⋆`,
`C'_dε_⋆ ≤ a^v_1`.  That of `c₃^full` is a hypothesis; at a pair over the field of the base it is
regular (`HasSupportMovedMinimiser.exists_fullCentre_and_defined`).  The polydiscs are small for
every number `c` for which those of the chain are. -/
theorem IsWilsonPartCentreAt.areBodyCentresRegular {hX : X ∈ 𝒳} {c₉ B₈ ε εs : ℝ}
    {U : GField G C.size} (h : h𝒳.IsWilsonPartCentreAt hL 𝔫 R hX 𝒵 f K Kd c₉ B₈ ε εs U)
    (hS : HasSupportMovedMinimiser K hr hG Kd) (h𝔫 : 𝔫.MinimiserSetting K hr hG eMc)
    (hMc : L * K.R₂ * K.M₁ ≤ L ^ eMc) (hεs : 0 ≤ εs) (hCd' : Kd.Cd' * εs ≤ K.a₁v)
    {ν : FlowNumbers} (hν₀ : ν.a₀v = K.a₀v) (hν₁ : ν.a₁v = K.a₁v) (hν : 0 ≤ ν.bound)
    {Zr Zr₂ : MinimiserCentre G C.toScales} {t t' tΛ : ℝ}
    (h₁ : h𝒳.IsFirstCentre hL 𝔫 R s ν (ℓ.bodyCubes X 2) 𝒵.box Zr (𝒵.chainAt (f X)) t)
    (h₂ : h𝒳.IsSecondCentre hL 𝔫 R s ν (ℓ.bodyCubes X 1) 𝒵.box Zr₂ (𝒵.chainAt (f X)) t' tΛ)
    (hfull : (h𝒳.newSeqOn 𝔫.toBoundaryParams hL (ℓ.bodyDomain X 2)).IsRegularCentre 𝔫.cubeTest.hr
      𝔫.cubeTest.hG (ℓ.bodyDomain X 2 ∩ ℓ.chainNewSupport 𝒳) 𝔫.cubeTest.a₀v 𝔫.cubeTest.a₁v 𝒵.full)
    {c : ℝ} (hc : (𝒵.chainAt (f X)).HasSmallPolydisc ν.a₀v c) :
    h𝒳.AreBodyCentresRegular hL 𝔫 X 𝒵 f c := by
  obtain rfl := h𝔫.L_eq
  obtain rfl := h𝔫.r_eq
  obtain rfl := h𝔫.eMc_eq
  have h𝔟 : 𝔫.toBoundaryParams.IsOfMinimiser K := ⟨h𝔫.cubeTest_eq, hMc⟩
  have ha₀ := hν₀.trans h𝔫.a₀v_eq.symm
  have ha₁ := hν₁.trans h𝔫.a₁v_eq.symm
  have z₃ := h₁.isRegularCentre
  have z₂ := h₂.isRegularCentre
  rw [ha₀, ha₁] at z₃ z₂
  refine ⟨?_, ?_, ?_, hfull, hν.trans_eq h₁.bound_eq.symm, ha₀ ▸ hc⟩
  · have hYe : (h𝒳.firstSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites (ℓ.bodyCubes X 2))).Y =
        ℓ.bodyDomain X 2 := h𝒳.bodyDomain_inter_linkSupport_union hX (k := 2) (by norm_num)
    rw [hYe] at z₃
    rw [inter_eq_left.2 (h𝒳.bodyDomain_subset_chainNewSupport hX (k := 2) (by norm_num))]
    exact z₃
  · rw [inter_chainOuterRegion_inter_eq (P := P) (𝒳 := 𝒳)
      (h𝒳.bodyDomain_sdiff_inter_supportPlus hX (k := 1) (by norm_num))]
    exact z₂
  · obtain ⟨W, hW⟩ := h𝔟.exists_support_labelSeqOn_supportPlus (ℓ := ℓ)
      (𝔫.toBoundaryParams.isUnion_grid_of_isUnion_pi
        (isUnion_bodyDomain (ℓ := ℓ) (X := X) (k := 0)))
    have hreg := h.body_isRegularData
    have hZ := h.body
    rw [← hW] at hreg hZ ⊢
    rw [h𝔫.a₀v_eq, h𝔫.a₁v_eq] at hZ ⊢
    exact hZ.isRegularCentre hS h𝔫.isMinimalOrbit (h𝔫.fits le_rfl (by norm_num) _) hMc le_rfl hεs
      hCd' hreg

/-- **The links of the body at a pair at which `c₃` and `c₂` are real** (Core,
`def:chain-pair`(iii)–(v), `def:wilson-part`): the conditions of
`Label.AreSmallOld.AreBodyLinksReal`, where the plaquettes of the pair are bounded by its explicit
conditions of `def:evaluation-pairs`, on `Y ⊇ 𝖻_X^{∼2}` for the new sequence. -/
theorem AreBodyConfigsReal.areBodyLinksReal {F F₃ F₂ : GField G C.size}
    {H₁ H₂ H₃ : Form1 N C.size} {α : ℝ}
    (H : h𝒳.AreBodyConfigsReal hL 𝔫 R s X 𝒵 f F.toConfig H₁ H₂ H₃ F₃ F₂ α) (hα : 0 ≤ α)
    {Y : Finset (Site C.size)} (hY : ℓ.bodyDomain X 2 ⊆ Y) {U : SupportField G Y} {βd Br : ℝ}
    {bd : LayerBounds} {q : PairOn N Y} {A' : Form1 N C.size} {E : SecondEntryForms N C.size}
    (hq : IsLayerPairRep C G βd Br (h𝒳.chainNewSeq hL).Ω n bd q U A' E)
    (hbα : ∀ m ≤ n, bd.plaq m ≤ α) (hqF : q.toConfig = F.toConfig)
    (third : h𝒳.IsBodyConfigDefined hL 𝔫 R s X 𝒵 f F.toConfig H₁ H₂ H₃)
    (full : (h𝒳.newSeqOn 𝔫.toBoundaryParams hL (ℓ.bodyDomain X 2)).IsCentredMinimiserDefined
      𝔫.cubeTest.hG (ℓ.bodyDomain X 2 ∩ ℓ.chainNewSupport 𝒳) 𝔫.cubeTest.a₀v 𝒵.full
        (C.complexAverages F.toConfig))
    (form₃_mem : ∀ b ∈ bondsIn (ℓ.bodyDomain X 2 \ ℓ.componentNbhd X 1), H₃ b.1 b.2 ∈ G.lie)
    (form₂_mem : ∀ b ∈ bondsIn (ℓ.bodyDomain X 1 \ ℓ.componentNbhd X 1), H₂ b.1 b.2 ∈ G.lie)
    (form₁_mem : ∀ b ∈ bondsIn (ℓ.bodyDomain X 0 \ ℓ.componentNbhd X 1), H₁ b.1 b.2 ∈ G.lie) :
    h𝒳.AreBodyLinksReal hL 𝔫 R s X 𝒵 f H₁ H₂ H₃ F F₃ F₂ α where
  toAreBodyConfigsReal := H
  plaqDev_le i _ p hp := by
    rcases le_or_gt i n with hin | hin
    · exact hq.plaqDev_pair_le_of_mem_Ω (D := h𝒳.chainNewSeq hL) hqF hα hbα hin p
        (plaquettesIn_mono (inter_subset_inter_right hY) hp)
    · have hempty := subset_empty.1
        (((h𝒳.chainNewSeq hL).Ω_anti hin).trans h𝒳.chainNewSeq_Ω_succ.subset)
      rw [hempty, inter_empty, plaquettesIn_empty] at hp
      exact absurd hp (notMem_empty _)
  third := third
  full := full
  form₃_mem := form₃_mem
  form₂_mem := form₂_mem
  form₁_mem := form₁_mem

end Label.AreSmallOld

end CoreLean.WilsonLoop
