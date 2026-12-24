module

public import CoreLean.RetainedSupportGeometry
public import CoreLean.RetainedVariationalSupportedChart
public import CoreLean.WilsonLoop.Core.LayerBondBridge
public import CoreLean.WilsonLoop.Core.SequenceSupport
public import CoreLean.WilsonLoop.Core.SupportedConfigBridge

@[expose] public section

/-!
# The problem on a support as upstream's supported problem — collars, data fibres, minimality

`def:support` of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`) poses the
variational problem on a support `W`: the fields on the bonds of `W`, the constraints
`M^j(U)(c) = V(c)` at the bonds `c` of the layers with both ends in `W`, the action `A_W`.  Ours
(`Core/Variational.lean`) has `fieldsWithData` (`𝔙_W(V)`), `constraintSet` and `IsMinimal`;
upstream's (`CoreLean/RetainedSupportRestriction.lean`) has `SupportCollar`,
`SupportedDataFibre`, `SupportedRegularField` and `SupportedMinimalField`, on which its
`lem:support` (`CoreLean.RetainedVariational.retained_support_restriction`) and `lem:critical` on
a support are stated.  This file identifies the two, completing the bridge of
`Core/SupportedConfigBridge.lean` (the fields, the regular fields, the action).

## Main statements

* `CoreLean.WilsonLoop.DomainSeq.supportCollar_iff`: upstream's collar `SupportCollar` of the
  transported support is the condition that `W` contains the fine sites within the
  `ℓ^∞`-distance `2L a₀ = 2 a₁` of `Ω₁`.
* `CoreLean.WilsonLoop.DomainSeq.supportCollar_of_distGE`: a set whose complement has the
  `ℓ^∞`-distance `d ≥ 2L` from `Ω₁` has upstream's collar.
* `CoreLean.WilsonLoop.DomainSeq.Support.supportCollar`: a support of `def:support` with
  `R₂ M₁ ≥ 2` satisfies upstream's `SupportCollar`.
* `CoreLean.WilsonLoop.DomainSeq.containsLayerBlocks_of_supportCollar`: a set with upstream's
  collar contains the blocks of the bonds of the layers it reads, for `2L ≤ RM`.
* `CoreLean.WilsonLoop.toSupported_mem_supportedDataFibre_iff`: on `𝔘_W(α)`, `0 ≤ α ≤ c₂`, our
  `𝔙_W(V)` is upstream's `SupportedDataFibre` with the data `V.toLayer`.
* `CoreLean.WilsonLoop.image_toSupported_constraintSet`: `𝔘_W(α) ∩ 𝔙_W(V)` is upstream's
  supported constraint set.
* `CoreLean.WilsonLoop.supportedMinimalField_toSupported_iff`: our minimal fields on `W` are
  upstream's `SupportedMinimalField`.
* `CoreLean.WilsonLoop.IsSupportedCritical`: the critical configurations of upstream's supported
  problem, pulled back to our fields on `W`.
* `CoreLean.RetainedVariational.SupportedRegularField.supportedChartPlaquettes`: upstream's
  regular supported fields satisfy the plaquette bounds of its supported constraint chart.

## Implementation notes

* **The continuation off `W`.**  Our `𝔙_W(V)` reads the averages of the field continued off `W`
  by the datum `V₀` (`Data.background`), and our average `M` takes the second branch of
  `eq:average` off its domain; upstream's `SupportedDataFibre` reads its holomorphic average
  `Mpow` (`RetainedGauge.layerData`) of the field continued by `1`.  Neither difference matters
  for the Core's problem: the constraints read only the field on `W`
  (`DomainSeq.ContainsLayerBlocks`, the remark after `def:support`; upstream's
  `CoreLean.RetainedVariational.support_layerData_local`), and on `𝔘_W(α)`, `α ≤ c₂`, the
  averages read take the first branch (`lem:average-domain`(i),
  `DomainSeq.ContainsLayerBlocks.extend_mem_layerAvgDomain`).  Off `𝔘_W(c₂)` the two sets of
  constraints differ, so the identifications are stated on `𝔘_W(α)`.
* **Where things live.**  `CoreLean.WilsonLoop.Scales.dinf_le_of_dist_le` is in
  `Core/SeqDomBridge.lean`, `CoreLean.WilsonLoop.DomainSeq.toLBond_mem_retainedLayerBonds_iff`
  (upstream's retained layer bonds of `W` are the bonds of the layers with both ends in `W`) in
  `Core/LayerBondBridge.lean`.
* **The collar.**  Upstream's `SupportCollar` asks that `W` contain the fine sites at the
  distance at most `2 a₁` from the closed union of the cells of `Ω₁`; the Core asks for the
  `R₂ M₁ a₁`-neighbourhood, `M₁ ≥ L²`.  `supportCollar_iff` reads the collar on the fine sites.

## References

* Core, `def:support` and the remark after it, `def:regular-fields`(ii), `def:minimal`,
  `lem:average-domain`(i), `lem:average`(ii).
-/

open Set

noncomputable section

namespace CoreLean

variable {N : ℕ}

local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

namespace WilsonLoop

open Lattices SequenceIndex RetainedVariational BlockFormDirichlet

/-! ### The collar of a support -/

namespace DomainSeq

open Scales

variable {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} {D : DomainSeq S e he R} [NeZero R]
  {W : Finset (Site S.size)}

/-- **Upstream's collar on the fine sites**: the transported support satisfies upstream's
`SupportCollar` (every fine site within the distance `2 a₁` of the closed union of the cells of
`Ω₁` lies in it) if and only if `W` contains the fine sites within the `ℓ^∞`-distance `2L` of
the sites of `Ω₁` (Core, `def:support`). -/
theorem supportCollar_iff :
    SupportCollar D.toSeqDom (Site.cast D.size_eq_N0 '' (W : Set (Site S.size))) ↔
      ∀ x y, y ∈ D.Ω 1 → Blocks.dinf x y ≤ 2 * S.L → x ∈ W := by
  have he : 0 < eta S.L S.k := eta_pos S.L_pos
  have h2 : 2 * sp D.toSeqDom.L D.toSeqDom.k 1 = ((2 * S.L : ℕ) : ℝ) * eta S.L S.k := by
    rw [sp_eq_natCast_mul_eta, pow_one, Nat.cast_mul, Nat.cast_ofNat, mul_assoc]
    rfl
  refine ⟨fun hW x y hy hxy ↦ ?_, fun hW x z hz hxz ↦ ?_⟩
  · refine Site.cast_mem_image_cast.1 (hW (Site.cast D.size_eq_N0 x) (S.emb y)
      (D.emb_mem_toSeqDom_Ω.2 hy) ?_)
    rw [h2, ef_eq_emb, Site.cast_symm_cast]
    exact (dist_eq_norm (S.emb x) (S.emb y)).trans_le ((norm_emb_sub x y).trans_le
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hxy) he.le))
  · obtain ⟨y, hy, hzy⟩ := mem_toTorus.1 (D.mem_toSeqDom_Ω.1 hz)
    rw [h2, ef_eq_emb] at hxz
    exact Site.mem_image_cast.2 (hW _ y hy (dinf_le_of_dist_le hzy hxz))

/-- **A set whose complement is far from `Ω₁` has upstream's collar**: if the closed unions of
cells of `Wᶜ` and of `Ω₁` have the `ℓ^∞`-distance `d ≥ 2L` (in units of `a₀`), then `W`
contains every fine site within the distance `2 a₁` of `Ω₁`, which is upstream's
`SupportCollar` of the transported set (`supportCollar_iff`). -/
theorem supportCollar_of_distGE {d : ℕ} (hd : 2 * S.L ≤ d) (hW : DistGE d Wᶜ (D.Ω 1)) :
    SupportCollar D.toSeqDom (Site.cast D.size_eq_N0 '' (W : Set (Site S.size))) :=
  supportCollar_iff.2 fun _ _ hy hxy ↦
    hW.mem_of_dinf_le (lt_of_lt_of_le (by have := S.L_pos; omega) hd) hy (hxy.trans hd)

/-- **A support of `def:support` has upstream's collar**, if `R₂ M₁ ≥ 2` (the Core has
`M₁ ≥ L²`). -/
theorem Support.supportCollar {eM₁ : ℕ} {heM₁ : eM₁ ≤ S.mT + S.k} {R₂ : ℕ}
    (W : D.Support eM₁ heM₁ R₂) (hM : 2 ≤ R₂ * S.L ^ eM₁) :
    SupportCollar D.toSeqDom (Site.cast D.size_eq_N0 '' (W.sites : Set (Site S.size))) :=
  supportCollar_iff.2 fun _ _ hy hxy ↦ W.mem_of_dinf_le_two_mul hM hy hxy

/-- **A set with upstream's collar contains the blocks of the bonds of the layers** with both
ends in it (Core, the remark after `def:support`), for a sequence with `2L ≤ RM`.  Upstream's
parallel is `CoreLean.RetainedVariational.support_row_inside` (`RetainedSupportGeometry.lean`),
for the rows `SFBounds.Xc` of the retained bonds. -/
theorem containsLayerBlocks_of_supportCollar (hRM : 2 * S.L ≤ R * S.L ^ e)
    (hW : SupportCollar D.toSeqDom (Site.cast D.size_eq_N0 '' (W : Set (Site S.size)))) :
    D.ContainsLayerBlocks W :=
  containsLayerBlocks_of_mem_of_dinf_le hRM (supportCollar_iff.1 hW)

end DomainSeq

/-! ### The chart plaquettes of a regular supported field -/

/-- Upstream's regular supported fields satisfy the plaquette bounds of upstream's supported
constraint chart, with the same constant (Core, `def:support`(i): the plaquette half of
`eq:plaquette-regular`).  Stated for upstream's objects; a candidate for upstream
(`RetainedVariationalSupportedChart.lean`). -/
theorem _root_.CoreLean.RetainedVariational.SupportedRegularField.supportedChartPlaquettes
    {S : Lattices.SeqDom} {G : GaugeGroup N} {hG : G.LieInput}
    {W : Set (Site (SequenceAverages.N0 S))} {U : SupportedConfig S W N} {ε : ℝ}
    (h : SupportedRegularField S hG W U ε) : SupportedChartPlaquettes S W U ε :=
  fun j hj μ ν x _ hx ↦ (h.2 j hj).1 μ ν x hx

/-! ### The data fibre -/

section Fibre

variable {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N] {r : ℝ} (hr : G.IsLogRadius r)
  {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} {D : DomainSeq S e he R} [NeZero R]
  {W : Finset (Site S.size)}

/-- Upstream's `layerData` of the supported configuration of a field on `W` at a bond of a layer
with both ends in `W` is our average `M^j` of the field continued by any background, on `𝒪_W`
(Core, `def:support`(ii), `lem:average`(ii)). -/
theorem layerData_supportedConfigValue_toLBond (hRM : 2 * S.L ≤ R * S.L ^ e)
    (hW : SupportCollar D.toSeqDom (Site.cast D.size_eq_N0 '' (W : Set (Site S.size))))
    {U : SupportField G W} {B : GField G S.size} (hU : U.extend B ∈ layerAvgDomain hr D W)
    {j : ℕ} (hj : j ≤ S.k) {b : Fin 4 × Site (S.cellNum j)} (hb : b ∈ D.layerBonds j hj)
    (hb₁ : (S.cells j hj).centre b.2 ∈ W) (hb₂ : (S.cells j hj).centre (b.2 + unit _ b.1) ∈ W) :
    RetainedGauge.layerData D.toSeqDom
        (supportedConfigValue D.toSeqDom (Site.cast D.size_eq_N0 '' (W : Set (Site S.size)))
          (U.toSupported D.toSeqDom D.size_eq_N0)) (D.toLBond hj b hb) =
      fieldAverage S hr j hj (U.extend B) b.1 b.2 := by
  have hagree : ∀ μ x, x ∈ SequenceOperators.bondsOf
      (Site.cast D.size_eq_N0 '' (W : Set (Site S.size))) μ →
      (U.extend 1).toConfig.cast D.size_eq_N0 μ x =
        (U.extend B).toConfig.cast D.size_eq_N0 μ x := by
    intro μ x hx
    have hb : (μ, x.cast D.size_eq_N0.symm) ∈ bondsIn W :=
      (mem_supportBondSet_iff D.toSeqDom D.size_eq_N0 W (b := (μ, x))).1 hx
    rw [← Site.cast_cast_symm D.size_eq_N0 x, Config.cast_apply_cast, Config.cast_apply_cast,
      GField.toConfig_apply, GField.toConfig_apply, SupportField.extend_of_mem _ _ hb,
      SupportField.extend_of_mem _ _ hb]
  rw [SupportField.supportedConfigValue_toSupported,
    support_layerData_local D.toSeqDom hW hRM _ _ hagree _
      ((DomainSeq.toLBond_mem_retainedLayerBonds_iff hj b hb).2 ⟨hb₁, hb₂⟩),
    ← GField.toConfig_cast, DomainSeq.layerData_toLBond hr hU hj hb hb₁ hb₂]

/-- **`𝔙_W(V)` is upstream's supported data fibre** (Core, `def:support`(ii)): for a set `W` with
upstream's collar, a sequence with `2L ≤ RM` and a field `U ∈ 𝔘_W(α)`, `0 ≤ α ≤ c₂`, the
constraints `M^j(U)(c) = V(c)` at the bonds of the layers with both ends in `W` (the field
continued by `V₀`) hold if and only if the supported configuration of `U` lies in upstream's
`SupportedDataFibre` with the data `V.toLayer` (the field continued by `1`, the holomorphic
averages). -/
theorem toSupported_mem_supportedDataFibre_iff (hRM : 2 * S.L ≤ R * S.L ^ e)
    (hW : SupportCollar D.toSeqDom (Site.cast D.size_eq_N0 '' (W : Set (Site S.size))))
    (hG : G.LieInput) {α : ℝ} (hα : 0 ≤ α) (hc : α ≤ regAvgSmallConst G r S.L) {V : Data G S}
    {U : SupportField G W} (hU : U ∈ regularFields D W hG α) :
    U.toSupported D.toSeqDom D.size_eq_N0 ∈
        SupportedDataFibre D.toSeqDom (Site.cast D.size_eq_N0 '' (W : Set (Site S.size)))
          (V.toLayer D) ↔
      U ∈ fieldsWithData hr D W V := by
  have hdom := (DomainSeq.containsLayerBlocks_of_supportCollar hRM hW).extend_mem_layerAvgDomain
    hr hRM hG hα hc hU V.background
  simp only [SupportedDataFibre, Set.mem_ofPred_eq]
  rw [← D.layerBondEquiv.forall_congr_right]
  simp only [Sigma.forall, Subtype.forall, DomainSeq.layerBondEquiv_apply, Data.toLayer_toLBond]
  refine ⟨fun h j hj b hb hb₁ hb₂ ↦ ?_, fun h j b hb hret ↦ ?_⟩
  · have := h ⟨j, Nat.lt_succ_of_le hj⟩ b hb
      ((DomainSeq.toLBond_mem_retainedLayerBonds_iff _ b hb).2 ⟨hb₁, hb₂⟩)
    rw [layerData_supportedConfigValue_toLBond hr hRM hW hdom _ hb hb₁ hb₂] at this
    exact Subtype.coe_inj.1 this
  · obtain ⟨hb₁, hb₂⟩ := (DomainSeq.toLBond_mem_retainedLayerBonds_iff _ b hb).1 hret
    rw [layerData_supportedConfigValue_toLBond hr hRM hW hdom _ hb hb₁ hb₂, h j _ b hb hb₁ hb₂]

/-- **The constraint set `𝔘_W(α) ∩ 𝔙_W(V)` is upstream's supported constraint set** (Core,
`def:support`(i), (ii)): for `0 ≤ α ≤ c₂`, a set `W` with upstream's collar and a sequence with
`2L ≤ RM`, a field on `W` lies in `𝔘_W(α) ∩ 𝔙_W(V)` if and only if its supported configuration
lies in `SupportedDataFibre` with the data `V.toLayer` and is a `SupportedRegularField`. -/
theorem toSupported_mem_supported_iff (hRM : 2 * S.L ≤ R * S.L ^ e)
    (hW : SupportCollar D.toSeqDom (Site.cast D.size_eq_N0 '' (W : Set (Site S.size))))
    (hG : G.LieInput) {α : ℝ} (hα : 0 ≤ α) (hc : α ≤ regAvgSmallConst G r S.L) {V : Data G S}
    (U : SupportField G W) :
    U.toSupported D.toSeqDom D.size_eq_N0 ∈
        SupportedDataFibre D.toSeqDom (Site.cast D.size_eq_N0 '' (W : Set (Site S.size)))
          (V.toLayer D) ∧
      SupportedRegularField D.toSeqDom hG (Site.cast D.size_eq_N0 '' (W : Set (Site S.size)))
        (U.toSupported D.toSeqDom D.size_eq_N0) α ↔
      U ∈ constraintSet hr D W hG α V := by
  rw [supportedRegularField_toSupported_iff hG α U hα, constraintSet, Set.mem_inter_iff]
  exact ⟨fun h ↦ ⟨h.2, (toSupported_mem_supportedDataFibre_iff hr hRM hW hG hα hc h.2).1 h.1⟩,
    fun h ↦ ⟨(toSupported_mem_supportedDataFibre_iff hr hRM hW hG hα hc h.1).2 h.2, h.1⟩⟩

/-- **The image of `𝔘_W(α) ∩ 𝔙_W(V)` is upstream's supported constraint set**:
`SupportField.toSupported` maps `constraintSet` onto the supported configurations in
`SupportedDataFibre` with the data `V.toLayer` which are `SupportedRegularField`s, for
`0 ≤ α ≤ c₂`, a set with upstream's collar and `2L ≤ RM` (it is injective,
`SupportField.toSupported_injective`). -/
theorem image_toSupported_constraintSet (hRM : 2 * S.L ≤ R * S.L ^ e)
    (hW : SupportCollar D.toSeqDom (Site.cast D.size_eq_N0 '' (W : Set (Site S.size))))
    (hG : G.LieInput) {α : ℝ} (hα : 0 ≤ α) (hc : α ≤ regAvgSmallConst G r S.L) (V : Data G S) :
    SupportField.toSupported D.toSeqDom D.size_eq_N0 '' constraintSet hr D W hG α V =
      SupportedDataFibre D.toSeqDom (Site.cast D.size_eq_N0 '' (W : Set (Site S.size)))
          (V.toLayer D) ∩
        {U' | SupportedRegularField D.toSeqDom hG
          (Site.cast D.size_eq_N0 '' (W : Set (Site S.size))) U' α} := by
  ext U'
  refine ⟨?_, fun hU' ↦ ?_⟩
  · rintro ⟨U, hU, rfl⟩
    exact (toSupported_mem_supported_iff hr hRM hW hG hα hc U).2 hU
  · obtain ⟨U, rfl⟩ : U' ∈ range (SupportField.toSupported (G := G) (D := W) D.toSeqDom
        D.size_eq_N0) :=
      (SupportField.range_toSupported D.toSeqDom D.size_eq_N0).symm ▸ hU'.2.1
    exact ⟨U, (toSupported_mem_supported_iff hr hRM hW hG hα hc U).1 hU', rfl⟩

/-! ### Minimality -/

/-- **Our minimal fields on `W` are upstream's supported minimal fields** (Core, `def:minimal`(ii),
`def:support`(iii)): for `0 ≤ ε₀ ≤ c₂`, a set `W` with upstream's collar and a sequence with
`2L ≤ RM`, a field on `W` is minimal in `𝔘_W(ε₀) ∩ 𝔙_W(V)` if and only if its supported
configuration is upstream's `SupportedMinimalField` with the data `V.toLayer`. -/
theorem supportedMinimalField_toSupported_iff (hRM : 2 * S.L ≤ R * S.L ^ e)
    (hW : SupportCollar D.toSeqDom (Site.cast D.size_eq_N0 '' (W : Set (Site S.size))))
    (hG : G.LieInput) {ε₀ : ℝ} (hε : 0 ≤ ε₀) (hc : ε₀ ≤ regAvgSmallConst G r S.L)
    {V : Data G S} {U : SupportField G W} :
    SupportedMinimalField D.toSeqDom hG (Site.cast D.size_eq_N0 '' (W : Set (Site S.size))) ε₀
        (V.toLayer D) (U.toSupported D.toSeqDom D.size_eq_N0) ↔
      IsMinimal hr D W hG ε₀ V U := by
  rw [SupportedMinimalField, ← and_assoc, toSupported_mem_supported_iff hr hRM hW hG hε hc,
    IsMinimal, isMinOn_iff]
  refine and_congr_right fun _ ↦ ⟨fun h U₁ hU₁ ↦ ?_, fun h U' h₁ h₂ ↦ ?_⟩
  · obtain ⟨h₁, h₂⟩ := (toSupported_mem_supported_iff hr hRM hW hG hε hc U₁).2 hU₁
    simpa only [SupportField.supportAction_toSupported] using h _ h₁ h₂
  · obtain ⟨U₁, hU₁, rfl⟩ : U' ∈ SupportField.toSupported D.toSeqDom D.size_eq_N0 ''
        constraintSet hr D W hG ε₀ V := by
      rw [image_toSupported_constraintSet hr hRM hW hG hε hc]
      exact ⟨h₁, h₂⟩
    simpa only [SupportField.supportAction_toSupported] using h U₁ hU₁

end Fibre

/-! ### Critical configurations of upstream's supported problem -/

section Critical

variable {G : GaugeGroup N} {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R]
  {D : DomainSeq S e he R} {W : Finset (Site S.size)}

variable (D W) in
/-- The supported configuration of a field `U` on `W` is a *critical configuration of upstream's
supported problem* (Core, `def:minimal`(i), `def:support`(iii)): it lies in upstream's
`SupportedDataFibre` with the data `V.toLayer`, is a `SupportedRegularField` with the constant
`ε₀`, and is a `SupportedCriticalField`.  Modelled on upstream's `SupportedMinimalField`.  On a
set with upstream's collar, for `2L ≤ RM` and `0 ≤ ε₀ ≤ c₂`, this is our `IsCritical`
(`CoreLean.WilsonLoop.isCritical_iff_supported`). -/
def IsSupportedCritical (hG : G.LieInput) (ε₀ : ℝ) (V : Data G S) (U : SupportField G W) :
    Prop :=
  U.toSupported D.toSeqDom D.size_eq_N0 ∈
      SupportedDataFibre D.toSeqDom (Site.cast D.size_eq_N0 '' (W : Set (Site S.size)))
        (V.toLayer D) ∧
    SupportedRegularField D.toSeqDom hG (Site.cast D.size_eq_N0 '' (W : Set (Site S.size)))
      (U.toSupported D.toSeqDom D.size_eq_N0) ε₀ ∧
    SupportedCriticalField D.toSeqDom hG (Site.cast D.size_eq_N0 '' (W : Set (Site S.size)))
      (U.toSupported D.toSeqDom D.size_eq_N0)

/-- Unfolding `IsSupportedCritical`. -/
theorem isSupportedCritical_iff {hG : G.LieInput} {ε₀ : ℝ} {V : Data G S}
    {U : SupportField G W} :
    IsSupportedCritical D W hG ε₀ V U ↔
      U.toSupported D.toSeqDom D.size_eq_N0 ∈
          SupportedDataFibre D.toSeqDom (Site.cast D.size_eq_N0 '' (W : Set (Site S.size)))
            (V.toLayer D) ∧
        SupportedRegularField D.toSeqDom hG (Site.cast D.size_eq_N0 '' (W : Set (Site S.size)))
          (U.toSupported D.toSeqDom D.size_eq_N0) ε₀ ∧
        SupportedCriticalField D.toSeqDom hG (Site.cast D.size_eq_N0 '' (W : Set (Site S.size)))
          (U.toSupported D.toSeqDom D.size_eq_N0) :=
  Iff.rfl

end Critical

end WilsonLoop

end CoreLean
