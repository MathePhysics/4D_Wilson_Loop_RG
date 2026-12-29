module

public import CoreLean.WilsonLoop.Core.WilsonTailAtCentre
public import CoreLean.WilsonLoop.Core.WilsonTailComplexLayers
public import CoreLean.WilsonLoop.Core.WilsonTailComplexTop
public import CoreLean.WilsonLoop.Core.WilsonTailNear
public import CoreLean.WilsonLoop.Core.WilsonTailUniform

/-!
# The five brackets of the Wilson tail at a complex pair — `lem:wilson-tail-complex`

The tail of the Wilson part of a component is a sum of five differences of actions, the brackets of
`lem:wilson-tail` of the Core (`Label.wilsonBrackets`), and of the term with the change of the
coupling outside of the inner plaquettes.  Each bracket compares two of the five configurations of
`def:wilson-part`, on plaquettes at a distance of order `R_n` from the bonds where their data
differ.  At a complex pair the configurations are minimisers near regular data
(`Label.AreSmallOld.IsWilsonPartNear`), and each bracket is estimated about its value at the
centres.  This file puts the five estimates together, with the data of the Wilson part.

## Main definitions

* `CoreLean.WilsonLoop.Label.AreSmallOld.LayerZeroAgree`: `c₁` and `c^{(0)}_X` agree at the bonds of
  `X` with no end in `Ω₁`.

## Main statements

* `CoreLean.WilsonLoop.Label.AreSmallOld.IsWilsonPartNear.layerZeroAgree`: they do so where the
  configurations of the Wilson part are minimisers near regular data.
* `CoreLean.WilsonLoop.HasSupportMovedMinimiser.exists_norm_wilsonBrackets_centred_le`: the five
  brackets at one pair.

## References

* Core, `lem:wilson-tail`, `lem:wilson-tail-complex`, `def:wilson-part`.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Label _root_.CoreLean.GaugeGroup

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]

/-- **`c₁` and `c^{(0)}_X` agree on the layer `0` in `X`** (Core, the convention after
`def:successive-sequences`, `lem:wilson-tail`(1)): at a configuration `𝐔` and the forms `𝐇₁`, `𝐇₂`,
`𝐇₃`, the configurations `c₁` on `𝖻_X ∩ W⁺` and `c^{(0)}_X` on `X ∩ W⁺` have one value at every bond
of `X` with no end in `Ω₁`.  These are bonds of the layer `0`, where both are the datum of the layer
`0`: in `W⁺` by the constraint, off `W⁺` by the continuation.  It is the complex counterpart of
`AreSmallOld.IsWilsonTailAt.layerZero_eq`. -/
def Label.AreSmallOld.LayerZeroAgree {C : CubeSystem} {n : ℕ} {ℓ : Label C n}
    {P : ROperationParams} {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)}
    (h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳) (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G)
    (R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)) (s : ℝ)
    {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : X ∈ 𝒳)
    (𝒵 : ℓ.BodyCentre P.toOperationParams G 𝔫.cubeTest.hG)
    (f : Finset (C.pi n ℓ.ord_le).Idx → ComponentFields C n P.toOperationParams G)
    (U : Config N C.size) (H₁ H₂ H₃ : Form1 N C.size) : Prop :=
  ∀ c ∈ bondsIn ((C.pi n ℓ.ord_le).unionSites X), c.2 ∉ ℓ.Ω 1 → c.2 + unit _ c.1 ∉ ℓ.Ω 1 →
    h𝒳.bodyConfig hL 𝔫 R s X 𝒵 U f H₁ H₂ H₃ c.1 c.2 = h𝒳.labelConfig hL 𝔫 R s hX 𝒵 U f c.1 c.2

variable {r : ℝ} {L : ℕ} {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput}
  {Kd : BackgroundFieldNumbers}

/-- **`c₁` and `c^{(0)}_X` agree on the layer `0` in `X` at a pair** (Core, the convention after
`def:successive-sequences`, `lem:wilson-tail`(1)), where the configurations of the Wilson part are
minimisers near regular data with a move `C_dε ≤ 1/9`: in `X ∩ W⁺` both carry the data of the layer
`0`, which agree (`Label.AreSmallOld.wilsonTailPairAgree`), and off `W⁺` both are the fields of
their centres, which agree there (`IsWilsonPartCentreAt.body_field`). -/
theorem Label.AreSmallOld.IsWilsonPartNear.layerZeroAgree {C : CubeSystem} {n : ℕ}
    {ℓ : Label C n} {P : ROperationParams} {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)}
    {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳} {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G}
    {R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)} {s : ℝ}
    {X : Finset (C.pi n ℓ.ord_le).Idx} {hX : X ∈ 𝒳}
    {𝒵 : ℓ.BodyCentre P.toOperationParams G 𝔫.cubeTest.hG}
    {f : Finset (C.pi n ℓ.ord_le).Idx → ComponentFields C n P.toOperationParams G}
    {Kd₀ : BackgroundFieldNumbers} {c₉ B₈ ε₀ εs ε : ℝ} {U₀ : GField G C.size}
    {U : Config N C.size} {H₁ H₂ H₃ : Form1 N C.size}
    (h𝒵 : h𝒳.IsWilsonPartCentreAt hL 𝔫 R hX 𝒵 f K Kd₀ c₉ B₈ ε₀ εs U₀)
    (h : h𝒳.IsWilsonPartNear hL 𝔫 R s hX 𝒵 f K Kd hr hG ε U₀ U H₁ H₂ H₃) (hε : 0 ≤ ε)
    (hε9 : Kd.Cd * ε ≤ 1 / 9) : h𝒳.LayerZeroAgree hL 𝔫 R s hX 𝒵 f U H₁ H₂ H₃ := by
  rintro ⟨μ, x⟩ hc h₀ h₁
  rw [bodyConfig_eq_centredMinimiser,
    h𝒵.label.labelConfig_eq_centredMinimiser (H₁ := H₁) (H₂ := H₂) (H₃ := H₃)]
  have hΩB : (ℓ.labelSeqOn 𝔫.toBoundaryParams (ℓ.bodyDomain X 0)).Ω 1 ⊆ ℓ.Ω 1 :=
    DomainSeq.localisedSeq_Ω_subset 1
  have hΩD : (ℓ.labelSeqOn 𝔫.toBoundaryParams ((C.pi n ℓ.ord_le).unionSites X)).Ω 1 ⊆ ℓ.Ω 1 :=
    DomainSeq.localisedSeq_Ω_subset 1
  by_cases hcs : (μ, x) ∈ bondsIn (ℓ.componentSupport X)
  · -- in `X ∩ W⁺` both are the data of the layer zero, which agree
    have hcB : (μ, x) ∈ bondsIn (ℓ.bodyDomain X 0 ∩ ℓ.supportPlus) := bondsIn_mono
      (subset_inter ((ℓ.componentSupport_subset X).trans unionSites_subset_bodyDomain)
        (ℓ.componentSupport_subset_supportPlus X)) hcs
    have hlB := (DomainSeq.mem_layerBonds_zero_cast_iff (μ := μ) (x := x)).2
      ⟨fun h ↦ h₀ (hΩB h), fun h ↦ h₁ (hΩB h)⟩
    have hlD := (DomainSeq.mem_layerBonds_zero_cast_iff (μ := μ) (x := x)).2
      ⟨fun h ↦ h₀ (hΩD h), fun h ↦ h₁ (hΩD h)⟩
    rw [h.body.centredMinimiser_apply_eq_datum hε hε9 hcB (fun h ↦ h₀ (hΩB h))
        (fun h ↦ h₁ (hΩB h)) hlB,
      h.label.centredMinimiser_apply_eq_datum hε hε9 hcs (fun h ↦ h₀ (hΩD h))
        (fun h ↦ h₁ (hΩD h)) hlD]
    exact ((h𝒳.wilsonTailPairAgree hL 𝔫 R s hX 𝒵 f U H₁ H₂ H₃).innerBonds (h𝒳 X hX) hL).1 0
      (Nat.zero_le _) _ hlD (Scales.mem_bondsWithin.2
        ⟨(C.centre_cells_zero_cast x).symm ▸ (mem_bondsIn.1 hc).1,
          (C.centre_cells_zero_cast_add_unit x μ).symm ▸ (mem_bondsIn.1 hc).2⟩)
      ((DomainSeq.mem_layerBonds_zero_cast_iff (μ := μ) (x := x)).2 ⟨h₀, h₁⟩)
  · -- off `W⁺` both are the fields of their centres, which agree there
    have hcW : (μ, x) ∉ bondsIn ℓ.supportPlus := fun h ↦ hcs (mem_bondsIn.2
      ⟨mem_componentSupport.2 ⟨(mem_bondsIn.1 hc).1, (mem_bondsIn.1 h).1⟩,
        mem_componentSupport.2 ⟨(mem_bondsIn.1 hc).2, (mem_bondsIn.1 h).2⟩⟩)
    rw [h.body.centredMinimiser_apply_of_notMem_bondsIn
        fun h ↦ hcW (bondsIn_mono inter_subset_right h),
      h.label.centredMinimiser_apply_of_notMem_bondsIn hcs]
    exact congrArg Subtype.val (h𝒵.body_field (μ, x) hc hcW h₀ h₁)

/-- **The brackets of the Wilson tail at a complex pair** (Core, `lem:wilson-tail-complex`): there
are `c > 0`, `C₀`, a bound `ϱ` of the block size and the thresholds `C_s`, `c_s`, which depend on
the numbers of `thm:minimiser` and `lem:support-moved-minimiser` only, and for all numbers `Q` of
`lem:two-minimisers`(ii) an `A`, which depends on `Q` too, with the following property.  Let the
configurations of the Wilson part at a pair be minimisers near data which are regular with the
constant `ε ≤ c` (`Label.AreSmallOld.IsWilsonPartNear`), and let the centres be those of the Wilson
part at the gauge field `U₀`.  The minimisers `c₁` and `c^{(0)}_X` live on `𝖻_X ∩ W⁺` and
`X ∩ W⁺`; they agree at the bonds of `X` with no end in `Ω₁`
(`Label.AreSmallOld.IsWilsonPartNear.layerZeroAgree`), so the plaquettes of `X` off `W⁺` cancel in
the first bracket.  Then the five brackets together are at most

`A (g_n⁻²𝒩_𝖻 + N g_n⁻²(L M R_{h+1})⁴) ε² e^{-δ₂MR_n/32}`.

The data at the centres and at the pair agree by `IsWilsonPartCentreAt.wilsonTailDataAgree` and
`Label.AreSmallOld.wilsonTailPairAgree`, so the discrepancy `b` of `lem:wilson-tail` is `0`. -/
theorem HasSupportMovedMinimiser.exists_norm_wilsonBrackets_centred_le [ConnectedSpace G.carrier]
    (hS : HasSupportMovedMinimiser K hr hG Kd) (hK : K.IsMinimalOrbit hr hG) :
    ∃ c C₀ ϱ Cs cs : ℝ, 0 < c ∧ 1 ≤ C₀ ∧ 1 ≤ Cs ∧ 0 < cs ∧
    ∀ Q : LocalisedBackgroundConstants, ∃ A : ℝ, 0 ≤ A ∧
    ∀ {C : CubeSystem} {𝔫 : StageNumbers C G} {eMc : ℕ} {Kd' : BackgroundFieldNumbers},
      𝔫.MinimiserSetting K hr hG eMc → K.TwoMinimisersComparison hr hG eMc Kd' Q →
      ϱ ≤ (L : ℝ) ^ eMc →
    ∀ {ε : ℝ}, 0 < ε → ε ≤ c →
      K.IsWilsonTailNumbers Q Kd' C eMc K.M₁ Cs cs (C₀ * ε) (C₀ * ε) →
      128 * Real.log L ≤ 27 * Q.δ₂ * (L : ℝ) ^ eMc →
    ∀ {hL : 28 ≤ C.L} {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
      {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳}
      {X : Finset (C.pi n ℓ.ord_le).Idx} {hX : X ∈ 𝒳}
      {s : StepNumbers} {T : ThresholdData} {β : ℝ} {φ : ℕ → Site C.size → ℝ},
      ℓ.Separated → ℓ.AreCutoffs φ → s.IsAdmissible T C →
      (∀ i ≤ n, 𝔫.g i = s.g i) →
      (∀ i, P.oldOrder n ≤ i → i ≤ n → |(s.g (i - 1) ^ 2)⁻¹ - (s.g i ^ 2)⁻¹| ≤ β) →
      (1 + T.β₀) * Real.sqrt P.depth ≤ Real.log (s.ĝ n ^ (-2 : ℤ)) →
      T.γ ≤ Real.exp (-(9 * β)) →
    ∀ {R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)} {s₀ : ℝ}
      {𝒵 : ℓ.BodyCentre P.toOperationParams G 𝔫.cubeTest.hG}
      {f : Finset (C.pi n ℓ.ord_le).Idx → ComponentFields C n P.toOperationParams G}
      {Kd₀ : BackgroundFieldNumbers} {c₉ B₈ ε₀ εs : ℝ} {U₀ : GField G C.size}
      {U : Config N C.size} {H₁ H₂ H₃ : Form1 N C.size},
      h𝒳.IsWilsonPartCentreAt hL 𝔫 R hX 𝒵 f K Kd₀ c₉ B₈ ε₀ εs U₀ →
      h𝒳.IsWilsonPartNear hL 𝔫 R s₀ hX 𝒵 f K Kd hr hG ε U₀ U H₁ H₂ H₃ →
    ∀ (j : Site C.size → ℕ), (∀ x, j x ≤ n) → (∀ x ∈ (C.pi n ℓ.ord_le).unionSites X,
        j x ≤ ℓ.toDomainSeq.toDomSeq.sc x) →
      ‖ℓ.wilsonBrackets X 𝔫.g φ (h𝒳.bodyConfig hL 𝔫 R s₀ X 𝒵 U f H₁ H₂ H₃)
          (h𝒳.fullConfig hL 𝔫 X 𝒵 U) (h𝒳.labelConfig hL 𝔫 R s₀ hX 𝒵 U f)
          (𝒵.boxConfig 𝔫 R s₀ X U) (𝒵.freeConfig 𝔫 X U)‖ ≤
        A * ((𝔫.g n ^ 2)⁻¹ * ℓ.wilsonCount P.toOperationParams X j +
          P.depth * (𝔫.g n ^ 2)⁻¹ * (C.L * C.M * C.R (P.oldOrder n + 1) : ℝ) ^ 4) * ε ^ 2 *
            Real.exp (-(Q.δ₂ * C.M * C.R n / 32)) := by
  obtain ⟨c₁, C₁, ϱ₁, B₁, d₁, hc₁, hC₁, hB₁, hd₁, H₁⟩ :=
    hS.exists_norm_wilsonInner_centred_sub_le hK
  obtain ⟨c₂, C₂, ϱ₂, B₂, d₂, hc₂, hC₂, hB₂, hd₂, H₂⟩ :=
    hS.exists_norm_wilsonFree_centred_sub_le hK
  obtain ⟨c₃, C₃, ϱ₃, B₃, d₃, hc₃, hC₃, hB₃, hd₃, H₃⟩ :=
    hS.exists_norm_wilsonBox_centred_sub_le hK
  obtain ⟨c₄, C₄, ϱ₄, B₄, d₄, hc₄, hC₄, hB₄, hd₄, H₄⟩ :=
    hS.exists_norm_wilsonOuter_centred_sub_le hK
  obtain ⟨c₅, C₅, ϱ₅, B₅, d₅, hc₅, hC₅, hB₅, hd₅, H₅⟩ :=
    hS.exists_norm_wilsonCollar_centred_sub_le hK
  have hCd := Kd.Cd_pos
  refine ⟨min c₁ (min c₂ (min c₃ (min c₄ (min c₅ (1 / (9 * Kd.Cd)))))),
    max C₁ (max C₂ (max C₃ (max C₄ C₅))),
    max ϱ₁ (max ϱ₂ (max ϱ₃ (max ϱ₄ ϱ₅))), max B₁ (max B₂ (max B₃ (max B₄ B₅))),
    min d₁ (min d₂ (min d₃ (min d₄ d₅))), by positivity, hC₁.trans (le_max_left ..),
    hB₁.trans (le_max_left ..), by positivity, fun Q ↦ ?_⟩
  obtain ⟨A₁, ha₁, H₁⟩ := H₁ Q
  obtain ⟨A₂, ha₂, H₂⟩ := H₂ Q
  obtain ⟨A₃, ha₃, H₃⟩ := H₃ Q
  obtain ⟨A₄, ha₄, H₄⟩ := H₄ Q
  obtain ⟨A₅, ha₅, H₅⟩ := H₅ Q
  refine ⟨A₁ + A₂ + A₃ + A₄ + A₅, by positivity, ?_⟩
  intro C 𝔫 eMc Kd' h𝔫 hcomp hϱ ε hε hεc hnum hδ hL n ℓ P 𝒳 h𝒳 X hX s T β φ hsep hφ hs hg hβ
    hdepth hγ R s₀ 𝒵 f Kd₀ c₉ B₈ ε₀ εs U₀ U J₁ J₂ J₃ h𝒵 h j hj hjX
  obtain rfl := h𝔫.L_eq
  obtain rfl := h𝔫.r_eq
  obtain rfl := h𝔫.eMc_eq
  have hM₁ : 𝔫.cubeTest.M₁ = K.M₁ := h𝔫.M₁_eq
  simp only [max_le_iff, le_min_iff] at hϱ hεc
  obtain ⟨hϱ₁, hϱ₂, hϱ₃, hϱ₄, hϱ₅⟩ := hϱ
  obtain ⟨hε₁, hε₂, hε₃, hε₄, hε₅, hε₉⟩ := hεc
  have hε₉' : Kd.Cd * ε ≤ 1 / 9 := by
    rw [le_div_iff₀ (by positivity)] at hε₉
    linarith
  -- the numbers for each bracket
  have num {C' B' d' : ℝ} (hC' : 0 ≤ C') (hCC : C' ≤ max C₁ (max C₂ (max C₃ (max C₄ C₅))))
      (hB' : B' ≤ max B₁ (max B₂ (max B₃ (max B₄ B₅))))
      (hd' : min d₁ (min d₂ (min d₃ (min d₄ d₅))) ≤ d') :
      K.IsWilsonTailNumbers Q Kd' C 𝔫.cubeTest.eMc K.M₁ B' d' (C' * ε) (C' * ε) :=
    (hnum.mono hB' hd').mono_aStar (by positivity) (by gcongr) (by gcongr)
  -- the data at the centres and at the pair
  have hXs := h𝒳 X hX
  have hA := h𝒵.wilsonTailDataAgree (R X) s₀
  have hA' := h𝒳.wilsonTailPairAgree hL 𝔫 R s₀ hX 𝒵 f U J₁ J₂ J₃
  have two : 2 * (ε / 2) = ε := by ring
  have hr₁ := two.symm ▸ h.body.regular
  have hr₃ := two.symm ▸ h.full.regular
  have hr₀ := two.symm ▸ h.label.regular
  have hrB := two.symm ▸ h.box.regular
  have hrF := two.symm ▸ h.free.regular
  have hSn : (𝔫.cubeTest.freeSeq n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)).Ω (n + 1) = ∅ :=
    minimalSeq_Ω_succ
  have hzero := h.layerZeroAgree h𝒵 hε.le hε₉'
  unfold Label.AreSmallOld.LayerZeroAgree at hzero
  rw [h𝒵.label.labelConfig_eq_centredMinimiser (H₁ := J₁) (H₂ := J₂) (H₃ := J₃)] at hzero ⊢
  rw [ℓ.wilsonBrackets_congr X φ hg, hg n le_rfl]
  refine hXs.norm_wilsonBrackets_le j ha₂ ha₃ ha₄ ha₅ (by positivity) (by positivity)
    ?_ ?_ ?_ ?_ ?_
  · obtain ⟨h₁, h₂⟩ := hA.innerBonds hXs hL 0
    exact H₁ 𝔫.toBoundaryParams hcomp hϱ₁ hε hε₁
      (hM₁.symm ▸ num (by positivity) (by simp) (by simp) (by simp)) hδ h𝒳 hX hsep hφ hs hβ hdepth
      hγ h.body h.label hε.le (hA.inner hXs hL (ℓ.componentSupport_subset X) hr₁ hr₀)
      (fun i hi c hc hw hl ↦ ⟨h₁ i hi c hc hw hl, (hA'.innerBonds hXs hL).1 i hi c hc hw hl⟩) h₂
      hzero j hjX
  · exact H₂ 𝔫.toBoundaryParams hcomp hϱ₂ hε hε₂
      (hM₁.symm ▸ num (by positivity) (by simp) (by simp [le_max_iff]) (by simp [min_le_iff])) h𝒳 hX
      h.full h.free hε.le (h𝒳.isWilsonTailData_free hX hL hr₃ hrF)
      (fun _ _ _ ↦ ⟨by rw [cubeData_self], by rw [Scales.complexStraightData_self]⟩)
      (fun _ _ _ _ _ ↦ (bondDeviation_self _ _).trans_le zero_le) j hj (s.g n)
  · replace H₃ := @H₃ _ _ hcomp hϱ₃ C 𝔫.cubeTest.heMc ε hε hε₃
      (num (by positivity) (by simp [le_max_iff]) (by simp [le_max_iff]) (by simp [min_le_iff]))
    rw [← hM₁] at H₃
    exact H₃ hXs h.box h.free (fun i hi c hc hw ho ↦
      ⟨(hA.boxBonds hXs hSn i hi c hc hw ho).symm, (hA'.boxBonds hXs hSn i hi c hc hw ho).symm⟩)
      j hj (s.g n)
  · exact H₄ 𝔫.toBoundaryParams hcomp hϱ₄ hε hε₄
      (hM₁.symm ▸ num (by positivity) (by simp [le_max_iff]) (by simp [le_max_iff])
        (by simp [min_le_iff])) h𝒳 hX h.full h.body hε.le (hA.body h𝒳 hX hL hr₃ hr₁)
      (fun c hc ↦
        have hc := hXs.mem_layerBonds_of_mem_outerRegion 𝔫.toBoundaryParams hc
        ⟨(hA.body_top hL c hc.1 hc.2.1 hc.2.2).symm, (hA'.body_top hL c hc.1 hc.2.1 hc.2.2).symm⟩)
      j hj (s.g n)
  · exact H₅ 𝔫.toBoundaryParams hcomp hϱ₅ hε hε₅
      (hM₁.symm ▸ num (by positivity) (by simp [le_max_iff]) (by simp [le_max_iff])
        (by simp [min_le_iff])) hδ hXs h.label h.box hε.le
        (hA.collar hXs (ℓ.componentSupport_subset X) hr₀ hrB)
      (fun i hi c hc hw ho ↦ ⟨(hA.collarBonds hXs i hi c hc hw ho).symm,
        (hA'.collarBonds hXs i hi c hc hw ho).symm⟩) (s.g n)

end CoreLean.WilsonLoop
