module

public import CoreLean.WilsonLoop.Core.PlainOperationLink
public import CoreLean.WilsonLoop.Core.PlainOperationSources
public import CoreLean.WilsonLoop.Core.RelicLayer
public import CoreLean.WilsonLoop.Core.SiteDistanceBoundary

/-!
# The three plain flows at a relic anchor

Core, `lem:kept-anchors`, `lem:anchor-reaction` and `def:plain-chain`.
The blocks of all three localisations at the anchor are contained in
the block of the new sequence. The first two incoming sources are
estimated on their whole domains. At the third link the sites of the
one-site enlargement in a component are treated by the link bound.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks SmallFieldBlocks

variable {N : ℕ} {G : GaugeGroup N} {S : Scales} {e e' R R' : ℕ}
  {he : e ≤ S.mT} {he' : e' ≤ S.mT}

namespace LocalisedSetting

variable [NeZero N] [NeZero R] [NeZero R'] {𝔖 : LocalisedSetting he R he' R'}
  {r : ℝ} {hr : G.IsLogRadius r} {hG : G.LieInput} {ν : FlowNumbers}
  {n : ℕ} {Y : Finset (Site S.size)} {U : SupportField G 𝔖.X} {Cfl cg s : ℝ}
  {A F : Form1 N S.size} {k k' : Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}

/-- A step of the plain chain, with the witnesses of `lem:chain-link`
and `lem:collar-flow`. The incoming fluctuation is the field of the
preceding step. There is no inner move, outer field or added exponent. -/
def IsPlainFlow [CompactSpace G.carrier] (𝔖 : LocalisedSetting he R he' R')
    (n : ℕ) (Y : Finset (Site S.size)) (hr : G.IsLogRadius r) (hG : G.LieInput)
    (ν : FlowNumbers) (U : SupportField G 𝔖.X) (Cfl cg s : ℝ)
    (A F : Form1 N S.size) (k k' : Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ) : Prop :=
  ∃ (Z : MinimiserCentre G S) (B : FlowBase N S) (χ : Site S.size → ℝ)
    (ϑcol ϑf ϑ Cl t τ₀ : ℝ) (Cβ : ℝ → ℝ) (M : Form1 N S.size)
    (E : LayerValues (Matrix (Fin N) (Fin N) ℂ) S)
    (υ g : Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ),
    let J : LinkArgument N S := ⟨B, A, 0, 0, fun _ _ _ ↦ 0⟩
    𝔖.IsLinkArgument n Y hG ν U Z τ₀ s J ∧
    𝔖.IsChainLink n Y hr hG ν ϑcol ϑf ϑ Cl U Z χ τ₀ s J M E υ ∧
    𝔖.IsCollarFlow hG ν Cfl cg Cβ U Z t τ₀ ⟨B, M, E⟩ F g ∧
    k' = 𝔖.plainLinkGauge k 1 υ g

variable [CompactSpace G.carrier]

/-- With no component terms only the incoming source remains. -/
theorem IsPlainFlow.plainFlowUnit (h : 𝔖.IsPlainFlow n Y hr hG ν U Cfl cg s A F k k')
    (hc : 0 ≤ Cfl) {x : Site S.size} (hx : x ∈ 𝔖.Y) :
    unitNorm (U.extend 1).toConfig F (𝔖.D.spacingAt x) x ≤
      2 * Cfl * 𝔖.weightedUnitNorm ν.rate (U.extend 1).toConfig A x := by
  obtain ⟨Z, B, χ, ϑcol, ϑf, ϑ, Cl, t, τ, Cβ, M, E, υ, g, -, hl, hf, -⟩ := h
  have h' := hl.unitNorm_le hc hf hx
  simpa only [← unitNormOn_plusSites, unitNormOn_zero, dataNorm_zero, mul_zero, add_zero] using h'

/-- The bound of `plainFlowUnit` next to the domain: at a site outside it, of the layer `0`,
with the factor `FlowNumbers.boundFactor`. -/
theorem IsPlainFlow.plainFlowUnitNear (h : 𝔖.IsPlainFlow n Y hr hG ν U Cfl cg s A F k k')
    (hδ : 0 ≤ ν.rate) (hc : 0 ≤ Cfl) (hR : (1 + 1) * S.L ≤ R' * S.L ^ e') {x x₀ : Site S.size}
    (hx₀ : x₀ ∈ 𝔖.Y) (hd : dinf x x₀ ≤ 1) (hsc : x ∉ 𝔖.Y → 𝔖.D.toDomSeq.sc x = 0)
    (hX : ∀ z, dinf z x₀ ≤ 3 → z ∈ 𝔖.X) :
    unitNorm (U.extend 1).toConfig F (𝔖.D.spacingAt x) x ≤
      ν.boundFactor S.L Cfl * 𝔖.weightedUnitNorm ν.rate (U.extend 1).toConfig A x := by
  by_cases hx : x ∈ 𝔖.Y
  · exact (h.plainFlowUnit hc hx).trans (mul_le_mul_of_nonneg_right
      (FlowNumbers.two_mul_le_boundFactor hδ hc) weightedUnitNorm_nonneg)
  have hu := fun z (hz : z ∈ 𝔖.Y) ↦ h.plainFlowUnit hc hz
  obtain ⟨Z, B, χ, ϑcol, ϑf, ϑ, Cl, t, τ, Cβ, M, E, υ, g, -, hl, hf, -⟩ := h
  refine hf.unitNorm_le_boundFactor_mul hδ hc hR
    (q := 𝔖.weightedUnitNorm ν.rate (U.extend 1).toConfig A) (fun _ ↦ weightedUnitNorm_nonneg)
      (fun z w ↦ exp_mul_unitNormOn_le hδ z w) (fun z hz ↦ ?_) hu hx₀ hd hx (hsc hx) hX
  have h' := hl.weightedUnitNorm_le z hz
  simpa only [← unitNormOn_plusSites, unitNormOn_zero, dataNorm_zero, mul_zero, add_zero] using h'

/-- At a determining point away from the boundary, the change in
the incoming gauge is bounded by the source on its block. -/
theorem IsPlainFlow.plainAnchorFactor (h : 𝔖.IsPlainFlow n Y hr hG ν U Cfl cg s A F k k')
    (hc : 0 ≤ cg) {x : Site S.size} (hx : x ∈ 𝔖.Y)
    (hb : bc 𝔖.D'.toDomSeq x = x) (hn : 𝔖.D'.Ω (n + 1) = ∅)
    (hd : ∀ z ∉ Y, (6 * S.L ^ e' + 1) * S.L ^ n < dinf x z)
    {q : ℝ} (hq : 0 ≤ q)
    (hA : ∀ y ∈ 𝔖.Y, bc 𝔖.D'.toDomSeq y = x →
      𝔖.weightedUnitNorm ν.rate (U.extend 1).toConfig A y ≤ q) :
    ∃ g : (Matrix (Fin N) (Fin N) ℂ)ˣ, k' x = k x * g⁻¹ ∧ ‖g.val - 1‖ ≤ 2 * cg * q := by
  obtain ⟨Z, B, χ, ϑcol, ϑf, ϑ, Cl, t, τ, Cβ, M, E, υ, g, -, hl, hf, hk⟩ := h
  refine ⟨g x, ?_, hl.plainFlow_sources hf hc hx hb hq ?_⟩
  · rw [hk, hl.plainLink_interior hx hb, Pi.one_apply, mul_one]
    intro i hi b hbd
    obtain ⟨hlay, hmeet⟩ := mem_inter.1 hbd
    have hin := DomainSeq.le_of_mem_layerBonds hn (mem_sdiff.1 hlay).1
    have hlen : dinf ((S.cells i hi).centre b.2) ((S.cells i hi).centre (b.2 + unit _ b.1)) ≤
        S.L ^ n := ((S.cells i hi).dinf_centre_add_unit_le b.2 b.1).trans
          ((S.cells_side i hi).trans_le (Nat.pow_le_pow_right S.L_pos hin))
    have hnot {y} (hy : y ∈ 𝔖.boundarySites n Y) (hxy : dinf x y ≤ S.L ^ n) : False := by
      obtain ⟨z, hz, hyz⟩ := mem_siteNbhd.1 (mem_inter.1 hy).2
      have hlt := hd z (mem_compl.1 hz)
      rw [add_mul, one_mul] at hlt
      have := dinf_triangle x y z
      omega
    rcases Scales.mem_bondsMeeting.1 hmeet with hy | hy
    · exact ⟨fun h ↦ hnot hy (by rw [h, dinf_self]; omega), fun h ↦ hnot hy
        (by rw [dinf_comm, ← h]; exact hlen)⟩
    · exact ⟨fun h ↦ hnot hy (by rw [← h]; exact hlen),
        fun h ↦ hnot hy (by rw [h, dinf_self]; omega)⟩
  · intro y hy heq
    simpa only [← unitNormOn_plusSites, unitNormOn_zero, dataNorm_zero, mul_zero, add_zero]
      using hA y hy heq

end LocalisedSetting

namespace Label.AreSmallOld

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
  {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳}
  {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G} {ν : FlowNumbers}
  {Y₃ Y₂ : Finset (C.pi n ℓ.ord_le).Idx} {Y₁ : Finset (Site C.size)} {Z : ℓ.ChainCentre G}

local notation "𝔖₃" => firstSetting h𝒳 (StageNumbers.toBoundaryParams 𝔫) hL
  (CubeGrid.unionSites (C.pi n ℓ.ord_le) Y₃)
local notation "𝔖₂" => secondSetting h𝒳 (StageNumbers.toBoundaryParams 𝔫) hL
  (CubeGrid.unionSites (C.pi n ℓ.ord_le) Y₂)
local notation "𝔖₁" => thirdSetting h𝒳 (StageNumbers.toBoundaryParams 𝔫) hL Y₁
local notation "U₃" => SupportField.restrict (LocalisedSetting.X 𝔖₃) (ChainCentre.base Z)
local notation "U₂" => SupportField.restrict (LocalisedSetting.X 𝔖₂) (ChainCentre.base Z)
local notation "U₁" => SupportField.restrict (LocalisedSetting.X 𝔖₁) (ChainCentre.base Z)

/-- The anchor is fixed by every refinement of the new sequence.
Its whole refined block lies in layer `m` of that sequence at
weighted distance at most two. -/
theorem plainAnchorBlock (h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳) (hL : 28 ≤ C.L)
    (f : ℓ.Formation) {r : ℕ × Finset (Site C.size)} (hr : r ∈ ℓ.relics) (hm : r.1 < n)
    {x : Site C.size} (hx : x ∈ C.relicAnchors r) (hout : x ∉ ℓ.treatedRegion 𝒳)
    {a Q : ℕ} {ha : a ≤ C.mT} {D : DomainSeq C.toScales a ha Q}
    (hD : ∀ i, D.Ω i ⊆ (h𝒳.chainNewSeq hL).Ω i) :
    let D₀ := h𝒳.chainNewSeq hL
    bc D.toDomSeq x = x ∧ ∀ z, bc D.toDomSeq z = x →
      D₀.toDomSeq.sc z = r.1 ∧ D₀.siteDist x z ≤ 2 := by
  intro D₀
  obtain ⟨hmem, hnot⟩ := f.anchor_layer hr hx
  have heq (i : ℕ) (hi : i ≤ n) : x ∈ D₀.Ω i ↔ x ∈ ℓ.Ω i := by
    change x ∈ ℓ.chainNewΩ P.toOperationParams 𝒳 i ↔ _
    rw [chainNewΩ, ite_eq_left hi, mem_union, or_iff_left hout]
    exact mem_chainOldΩ_of_notMem_treatedRegion hout
  have hsc : D₀.toDomSeq.sc x = r.1 :=
    le_antisymm (DomainSeq.sc_le_of_notMem (mt (heq _ hm).1 hnot))
      ((D₀.toDomSeq.mem_iff x _).1 ((heq _ hm.le).2 hmem))
  have hle (z) : D.toDomSeq.sc z ≤ D₀.toDomSeq.sc z :=
    (D₀.toDomSeq.mem_iff z _).1 (hD _ (D.toDomSeq.mem_sc z))
  have hlat : InLat C.L r.1 x := by
    rw [CubeSystem.relicAnchors, dite_eq_left (ℓ.relic_scale_le_k hr)] at hx
    obtain ⟨y, rfl⟩ := (mem_filter.1 hx).2.1
    exact CubeGrid.inLat_centre (C.cells_side _ _) y
  have hb : bc D₀.toDomSeq x = x := bc_eq_self_of_inLat _
    (inLat_of_le hsc.le hlat)
  refine ⟨bc_eq_self_of_inLat _ (inLat_of_le ((hle x).trans hsc.le) hlat), ?_⟩
  intro z hz
  have hbc : bc D₀.toDomSeq z = x := by
    have h := D₀.bc_centre_cubeOf (hle z)
    have hx' := (D.bc_toDomSeq_eq_centre_cubeOf z).symm.trans hz
    exact h.symm.trans ((congrArg (bc D₀.toDomSeq) hx').trans hb)
  exact ⟨(sc_bc D₀.toDomSeq z).symm.trans ((congrArg D₀.toDomSeq.sc hbc).trans hsc),
    (D₀.siteDist_comm x z).trans_le (by simpa only [hbc] using D₀.siteDist_bc_le z)⟩

variable [NeZero N] [CompactSpace G.carrier]

/-- The three factors at an anchor of a kept relic. The last numerical
margin pays for the one-site enlargement at the hole in the last link.
The estimate is uniform over the choices of the collar maps. -/
theorem plainAnchorBound
    (f : ℓ.Formation) {r : ℕ × Finset (Site C.size)} (hr : r ∈ ℓ.relics) (hm : r.1 < n)
    {x : Site C.size} (hx : x ∈ C.relicAnchors r) (hout : x ∉ ℓ.treatedRegion 𝒳)
    (hMc : 1 ≤ 𝔫.toBoundaryParams.eMc)
    (h₂₃ : (C.pi n ℓ.ord_le).enlargeSites 1 ((C.pi n ℓ.ord_le).unionSites Y₂) ⊆
      (C.pi n ℓ.ord_le).unionSites Y₃)
    (h₁₂ : siteNbhd Y₁ 1 ⊆ (C.pi n ℓ.ord_le).unionSites Y₂)
    (hfar : ∀ z ∉ Y₁, C.M * C.L ^ n ≤ dinf x z)
    {Cfl cg s₃ s₂ s₁ : ℝ} {A F₃ F₂ F₁ : Form1 N C.size}
    {k₃ k₂ k₁ : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    (h₃ : (𝔖₃).IsPlainFlow n ((C.pi n ℓ.ord_le).unionSites Y₃) 𝔫.cubeTest.hr 𝔫.cubeTest.hG ν U₃ Cfl cg s₃ A F₃ 1 k₃)
    (h₂ : (𝔖₂).IsPlainFlow n ((C.pi n ℓ.ord_le).unionSites Y₂) 𝔫.cubeTest.hr 𝔫.cubeTest.hG
      ν U₂ Cfl cg s₂ F₃ F₂ k₃ k₂)
    (h₁ : (𝔖₁).IsPlainFlow n Y₁ 𝔫.cubeTest.hr 𝔫.cubeTest.hG ν U₁ Cfl cg s₁ F₂ F₁ k₂ k₁)
    (hfl : 0 ≤ Cfl) (hcg : 0 ≤ cg) (hs : 0 ≤ s₁)
    {K c B D d : ℝ} {ρ : ℕ → ℝ} (hδ : 0 < ν.rate) (hK : 0 < K) (hc : 0 < c) (hB : 0 < B)
    (hρ : ∀ i, 0 ≤ ρ i) (hmono : ∀ i ≤ r.1, ρ i ≤ ρ r.1) (hgr : RadiusGrowth ρ)
    (hrm : Real.log 4 ≤ ν.rate / 4 * (27 * (C.L : ℝ) ^ C.eM))
    (hD : Real.log (2048 * B * K / c) ≤ ν.rate / 4 * (D - 2))
    (hA : ∀ z ∈ (𝔖₃).plusSites, let j := (𝔖₃).D.toDomSeq.sc z
      unitNorm ((U₃).extend 1).toConfig A ((𝔖₃).D.spacingAt z) z ≤ B * 2⁻¹ ^ (n - j) * ρ j)
    (hnear : ∀ z ∈ (𝔖₃).plusSites, (𝔖₃).D.siteDist x z < D →
      unitNorm ((U₃).extend 1).toConfig A ((𝔖₃).D.spacingAt z) z ≤
        1 / (64 * K) * (c * ρ r.1) * 4⁻¹ ^ (n - r.1))
    (hd : ∀ v ∈ ℓ.treatedRegion 𝒳, d ≤ (𝔖₃).D.siteDist x v)
    (ht : c * ρ r.1 ≤ 1) (hnum : 16 * cg * ((1 + ν.boundFactor C.L Cfl) ^ 2 + 1) ≤ K)
    (hroom : Real.exp (ν.rate * (4 * C.L)) * s₁ * Real.exp (-(ν.rate * (d - 2))) ≤
      1 / 32 * (c * ρ r.1) * 2⁻¹ ^ (n - r.1) / K) :
    AnchorBound (k₁ x) (1 / 32 * (c * ρ r.1) * 2⁻¹ ^ (n - r.1)) := by
  let T₂ := (C.pi n ℓ.ord_le).unionSites Y₂
  let T₃ := (C.pi n ℓ.ord_le).unionSites Y₃
  let D₀ := h𝒳.chainNewSeq hL
  let a := ν.boundFactor C.L Cfl
  let b := 1 / 32 * (c * ρ r.1) * 2⁻¹ ^ (n - r.1)
  let q := b / K
  let M := (1 + a) ^ 2 + 1
  have ha : 0 ≤ a := FlowNumbers.boundFactor_nonneg hfl
  have hcol : 28 ≤ C.L ^ 𝔫.toBoundaryParams.eMc := hL.trans (Nat.le_self_pow (Nat.one_le_iff_ne_zero.1 hMc) _)
  have hRM : (1 + 1) * C.L ≤ 27 * C.L ^ 𝔫.toBoundaryParams.eMc :=
    Nat.mul_le_mul (by norm_num) (Nat.le_self_pow (Nat.one_le_iff_ne_zero.1 hMc) _)
  have hθ := mul_nonneg hc.le (hρ r.1)
  have hb : 0 ≤ b := by unfold b; positivity
  have hq : 0 ≤ q := div_nonneg hb hK.le
  have hMq : 0 ≤ M * q := by unfold M; positivity
  have hy₂ : T₂ ⊆ T₃ := ((C.pi n ℓ.ord_le).subset_enlargeSites 1 _).trans h₂₃
  have hy₁ : Y₁ ⊆ T₂ := (subset_siteNbhd _ 1).trans h₁₂
  have hd₃ : ∀ i, (𝔖₃).D'.Ω i ⊆ D₀.Ω i := (𝔖₃).Ω_subset
  have hs₂ : ∀ i, (𝔖₂).D'.Ω i ⊆ (𝔖₃).D'.Ω i := outerSeqOn_Ω_subset_newSeqOn_Ω hy₂
  have hs₁ : ∀ i, (𝔖₁).D'.Ω i ⊆ (𝔖₃).D'.Ω i := plainThird_subset (hy₁.trans hy₂)
  have hd₂ (i) := (hs₂ i).trans (hd₃ i)
  have hd₁ (i) := (hs₁ i).trans (hd₃ i)
  have hx₁ : x ∈ Y₁ := by
    by_contra h
    have ht' := hfar x h
    rw [dinf_self] at ht'
    exact (Nat.mul_pos (pow_pos C.L_pos _) (pow_pos C.L_pos n)).not_ge ht'
  have hxW : x ∉ ℓ.chainNbhd P.toOperationParams 𝒳 2 := fun h ↦
    hout (h𝒳.siteNbhd_chainNbhd_subset_treatedRegion hL 𝔫.toBoundaryParams.eMc_add_two_le
      (subset_siteNbhd _ _ h))
  have hxs : x ∈ ℓ.linkSupport := ℓ.Ω_one_subset_linkSupport (by omega)
    (ℓ.toDomainSeq.Ω_anti (ℓ.relic_scale r hr).1 (f.anchor_layer hr hx).1)
  have dist {T : Finset (Site C.size)} (hT : Y₁ ⊆ T) (z) (hz : z ∉ T) :
      (6 * C.L ^ 𝔫.toBoundaryParams.eMc + 1) * C.L ^ n < dinf x z := by
    have hM := 𝔫.toBoundaryParams.sq_mul_le_pi_side hL ℓ.ord_le
    rw [CubeSystem.pi_side] at hM
    have hp : 0 < C.L ^ 𝔫.toBoundaryParams.eMc := pow_pos C.L_pos _
    refine lt_of_lt_of_le ?_ (hfar _ (mt (@hT z) hz))
    refine lt_of_lt_of_le ?_ hM
    exact Nat.mul_lt_mul_of_pos_right (by omega) (pow_pos C.L_pos _)
  have hsource {z} (hz : D₀.toDomSeq.sc z = r.1 ∧ D₀.siteDist x z ≤ 2) :
      (𝔖₃).weightedUnitNorm ν.rate ((U₃).extend 1).toConfig A z ≤ q := by
    have hbound := LocalisedSetting.anchorReaction_sources (𝔖 := 𝔖₃) (T := ∅)
      (KZ := 0) (ε := 0) (t := 0) hδ hK hc hB hρ hmono hgr (by simpa using hrm)
      hz.1 hz.2 hD hA hnear (by simp)
      (f := (𝔖₃).weightedUnitNorm ν.rate ((U₃).extend 1).toConfig A z) (by
        intro l _
        rw [zero_mul, add_zero]
        refine (LocalisedSetting.weightedUnitNorm_le_iff
          LocalisedSetting.weightedUnitNorm_nonneg).2 fun y hy ↦ ?_
        refine le_trans ?_ (LocalisedSetting.le_weightedUnitNorm hy)
        refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_)
          (unitNorm_nonneg (DomainSeq.spacingAt_pos _ _).le)
        linarith only [mul_nonneg hδ.le ((𝔖₃).D'.siteDist_nonneg z y)])
    rw [mul_zero, zero_mul, zero_mul, add_zero] at hbound
    exact (le_div_iff₀' hK).2 hbound
  have hpass (z) : (𝔖₂).weightedUnitNorm ν.rate ((U₂).extend 1).toConfig F₃ z ≤
      a * (𝔖₃).weightedUnitNorm ν.rate ((U₃).extend 1).toConfig A z := by
    have h := LocalisedSetting.plainSource_transfer (𝔖 := 𝔖₂) (𝔗 := 𝔖₃) (D := D₀)
      (T := ∅) (x := z) (A := A) (F := F₃) (U := ((U₃).extend 1).toConfig)
      (V := ((U₂).extend 1).toConfig) (d := 0) (B := 0)
      hd₂ hs₂ hδ.le le_rfl ha le_rfl (by simp) (by
        intro y hy _ _
        rw [zero_mul, add_zero]
        refine (unitNorm_secondSetting_le h₂₃ F₃ hy).trans ?_
        obtain ⟨hyX, hyY⟩ := mem_inter.1 hy
        obtain ⟨x₀, hx₀, hdy⟩ := mem_siteNbhd.1 hyY
        have hy₀ : x₀ ∈ (𝔖₃).Y := mem_inter.2 ⟨hy₂ (mem_sdiff.1 (mem_inter.1 hx₀).1).1,
          mem_union_left _ (mem_inter.1 hx₀).2⟩
        refine h₃.plainFlowUnitNear hδ.le hfl hRM hy₀ hdy (fun hyn ↦ ?_) fun w hw ↦
          h𝒳.mem_firstSetting_X 𝔫.toBoundaryParams hL _ (i := 0) hy₀
            ((h𝒳.chainNewSeq hL).Ω_zero ▸ mem_univ x₀) (by rw [pow_zero, mul_one]; omega)
        by_contra h
        exact hyn (h𝒳.mem_firstSetting_Y_of_mem_Ω 𝔫.toBoundaryParams hL _ le_rfl
          (((h𝒳.chainNewSeq hL).toDomSeq.mem_iff y 1).2 (Nat.one_le_iff_ne_zero.2 h))
            (h₂₃ (mem_inter.1 hyX).1)))
    rwa [zero_mul, add_zero] at h
  obtain ⟨hc₃, hblock₃⟩ := plainAnchorBlock h𝒳 hL f hr hm hx hout hd₃
  obtain ⟨hc₂, hblock₂⟩ := plainAnchorBlock h𝒳 hL f hr hm hx hout hd₂
  obtain ⟨hc₁, hblock₁⟩ := plainAnchorBlock h𝒳 hL f hr hm hx hout hd₁
  have hn (D : DomainSeq C.toScales 𝔫.toBoundaryParams.eMc 𝔫.toBoundaryParams.heMc 27)
      (hle : ∀ i, D.Ω i ⊆ D₀.Ω i) : D.Ω (n + 1) = ∅ :=
    subset_empty.1 ((hle _).trans_eq (chainNewSeq_Ω_succ (h𝒳 := h𝒳) (hL := hL)))
  obtain ⟨g₃, hg₃, he₃⟩ := h₃.plainAnchorFactor hcg (mem_inter.2 ⟨hy₂ (hy₁ hx₁), mem_union_left _ hxs⟩) hc₃
    (hn _ hd₃) (dist (hy₁.trans hy₂)) hMq (fun z _ hz ↦
      (hsource (hblock₃ z hz)).trans
        (le_mul_of_one_le_left hq (le_add_of_nonneg_left (sq_nonneg _))))
  obtain ⟨g₂, hg₂, he₂⟩ := h₂.plainAnchorFactor hcg (mem_inter.2 ⟨mem_sdiff.2 ⟨hy₁ hx₁, hxW⟩, hxs⟩)
    hc₂ (hn _ hd₂) (dist hy₁) hMq (fun z _ hz ↦ (hpass z).trans
      (mul_le_mul (by unfold M; linarith only [ha, sq_nonneg a] : a ≤ M)
        (hsource (hblock₂ z hz)) LocalisedSetting.weightedUnitNorm_nonneg (by unfold M; positivity)))
  obtain ⟨g₁, hg₁, he₁⟩ := h₁.plainAnchorFactor hcg (mem_inter.2 ⟨mem_sdiff.2 ⟨hx₁, hxW⟩, hxs⟩)
    hc₁ (hn _ hd₁) (dist Subset.rfl) hMq (by
      intro z _ hz
      have hdist := hblock₁ z hz
      have hdz : ∀ v ∈ ℓ.treatedRegion 𝒳, d - 2 ≤ D₀.siteDist z v := fun v hv ↦ by
        have ht' : d ≤ D₀.siteDist x v := hd v hv
        linarith only [ht', D₀.siteDist_triangle x z v, hdist.2]
      obtain ⟨Zr, B₀, χ, ϑcol, ϑf, ϑ, Cl, t, τ, Cβ, M₀, E, υ, g, hJ, -⟩ := h₁
      have h := plainThird_transfer (h𝒳 := h𝒳) (hL := hL) (𝔫 := 𝔫) (Z := Z)
        (𝔄 := A) (B := 0) (K := a * a) hJ h₁₂ (hy₁.trans hy₂) hMc hδ.le le_rfl
        (mul_nonneg ha ha) le_rfl hs hdz (by
          intro y hy hyW _ _
          rw [zero_mul, add_zero, mul_assoc]
          obtain ⟨x₀, hx₀, hdy⟩ := mem_siteNbhd.1 (mem_inter.1 hy).2
          refine (h₂.plainFlowUnitNear hδ.le hfl hRM hx₀ hdy (fun hyn ↦ ?_) fun w hw ↦ ?_).trans
            (mul_le_mul_of_nonneg_left (hpass y) ha)
          · by_contra h
            exact hyn (mem_inter.2 ⟨hyW, ℓ.mem_linkSupport_of_sc_ne_zero (R := 27) (h𝒳.chainOldSeq hL)
              h𝒳.chainOldΩ_one.subset (by omega) (by have := C.eM₂_add_two_le; omega) h
                ((dinf_self y).trans_le (Nat.zero_le _))⟩)
          · refine mem_inter.2 ⟨(C.pi n ℓ.ord_le).siteNbhd_subset_enlargeSites 1 _
              (mem_siteNbhd.2 ⟨x₀, (mem_sdiff.1 (mem_inter.1 hx₀).1).1, hw.trans ?_⟩),
                mem_union_left _ (ℓ.mem_supportPlus_of_mem_linkSupport_of_dinf_le (mem_inter.1 hx₀).2
                  ((Nat.add_le_add_right hw _).trans (by
                    have hM : C.M * 28 ≤ C.M * C.L := Nat.mul_le_mul_left C.M hL
                    have hM₀ : 0 < C.M := pow_pos C.L_pos _
                    omega)))⟩
            have h₁ : 28 * 1 ≤ C.M * C.L ^ n := Nat.mul_le_mul (hL.trans (Nat.le_self_pow
              (by have := C.eM₂_add_two_le; omega) _)) (pow_pos C.L_pos _)
            rw [CubeSystem.pi_side]
            omega)
      rw [zero_add] at h
      refine h.trans ((add_le_add (mul_le_mul_of_nonneg_left (hsource hdist)
        (mul_nonneg ha ha)) hroom).trans ?_)
      rw [← add_one_mul]
      exact mul_le_mul_of_nonneg_right (by unfold M; linarith only [ha]) hq)
  have hnum' : 8 * (2 * cg * (M * q)) ≤ b := by
    calc _ = 16 * cg * M * q := by ring
      _ ≤ K * q := mul_le_mul_of_nonneg_right hnum hq
      _ = b := mul_div_cancel₀ _ hK.ne'
  have hb' : b ≤ 1 / 32 := by
    unfold b
    exact (mul_le_of_le_one_right (by positivity)
      (pow_le_one₀ (by norm_num) (by norm_num))).trans (by linarith only [ht])
  rw [hg₁, hg₂, hg₃, Pi.one_apply, one_mul]
  simpa only [add_zero] using anchorReaction (Θ := c * ρ r.1) (a := n - r.1) (E := 0)
    (by linarith only [hb', hnum']) he₃ he₂ he₁ (by rw [add_zero]; exact hnum')

end Label.AreSmallOld

end CoreLean.WilsonLoop

end
