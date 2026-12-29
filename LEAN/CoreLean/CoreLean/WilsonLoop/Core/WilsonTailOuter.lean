module

public import CoreLean.WilsonLoop.Core.BoxTests
public import CoreLean.WilsonLoop.Core.WilsonTailFree

/-!
# The outer plaquettes of the Wilson tail — `lem:wilson-tail`(4)

## Main statements

* `Label.IsSmallOld.bodyDomain_sdiff_subset_Ω`: the body off the second shrink has the layer `n`.
* `MinimiserConstants.exists_norm_wilsonOuter_sub_le` compares the full and body configurations.

## Implementation notes

Use the top minimal domain of the body minus the second shrink of the component. It is a
union of blocks of side `M_c a_n`, so its free sequence is supported there, and both original
sequences have the top layer throughout. All shrinks are on the grid `𝗋_n`.

## References

Core, `lem:wilson-tail`(4), `def:chain-pair`(i),(v), `def:label-data`(i),(iii).
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks SupportField _root_.CoreLean.GaugeGroup

variable {N : ℕ} {G : GaugeGroup N} {C : CubeSystem} {n : ℕ} {ℓ : Label C n}
  {P : OperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx}

local notation "W" => CubeGrid.unionSites (C.pi n ℓ.ord_le) X
local notation "R" => C.r n ℓ.ord_le
local notation "width" => C.M * C.R n * C.L ^ n

/-- **The two margins of the outer plaquettes** (Core, `lem:wilson-tail`(4)).
The base is a full width from the exterior of the body. Some corner is less than half
a width from the exterior of `X`, hence far from the second shrink. -/
theorem Label.IsSmallOld.wilsonOuter_margin (hX : ℓ.IsSmallOld P X)
    (𝔟 : BoundaryParams C G) (hL : 28 ≤ C.L) (p : Site C.size × Fin 4 × Fin 4)
    (hp : p.2.1 < p.2.2) (hn : ℓ.wilsonOuterWeight X p ≠ 0) :
    p.1 ∈ ℓ.componentNbhd X 1 ∧ ℓ.wilsonOuterWeight X p = 1 ∧
    ∀ z ∈ plaqCorners p.1 p.2.1 p.2.2, ∀ y ∈
      (minimalDomain C.toScales 𝔟.eMc 𝔟.M₁ (ℓ.bodyDomain X 0) n \ ℓ.componentInterior X 2)ᶜ,
      width ≤ 2 * dinf z y := by
  obtain ⟨hx, -, hi⟩ := hX.mem_sdiff_of_indicator_sub_wilsonInnerWeight_ne_zero (p := p)
    (A := p.1 ∈ ℓ.componentNbhd X 1)
    (fun h ↦ ℓ.unionSites_subset_componentNbhd X (h (mem_plaqCorners_self _ _ _))) hp
    (by simpa [wilsonOuterWeight, Set.indicator] using hn)
  refine ⟨hx, by simp [wilsonOuterWeight, hx, hi], ?_⟩
  have hb := (R).distGE_enlargeSites_compl 1 (ℓ.componentNbhd X 1)
  rw [one_mul, CubeSystem.r_side, componentNbhd, CubeGrid.enlargeSites_enlargeSites] at hb
  have hsh := Label.distGE_componentInterior (ℓ := ℓ) X 1
  rw [one_mul] at hsh
  have hm := 𝔟.thirtyTwo_mul_le_width hL n
  have hpos := Nat.mul_pos (pow_pos C.L_pos 𝔟.eMc) (pow_pos C.L_pos n)
  have near (u) (hu : u ∈ plaqCorners p.1 p.2.1 p.2.2) : dinf p.1 u ≤ 1 :=
    dinf_le_iff.2 (Cubes.near_iff.1 (touch_of_corners hp.ne (.inl rfl)
      (by simpa [plaqCorners] using hu)))
  have ho : p.1 ∉ ℓ.componentInterior X := by
    intro h
    unfold wilsonInnerWeight at hi
    split_ifs at hi with hnear
    · exact one_ne_zero hi
    push Not at hnear
    obtain ⟨u, hu, v, hv, huv⟩ := hnear
    have h₁ := hsh p.1 h v hv
    have h₂ := dinf_triangle p.1 u v
    have := near u hu
    omega
  intro z hz y hy
  have h₁ := dinf_triangle p.1 z y
  have h₃ := near z hz
  by_contra! hd
  apply mem_compl.1 hy
  refine mem_sdiff.2 ⟨mem_minimalDomain_of_distGE (Nat.add_le_add 𝔟.heMc ℓ.ord_le) ?_, ?_⟩
  · intro u hu v hv
    obtain rfl := (mem_singleton.1 hv).symm
    have hd' := hb p.1 hx u (mem_compl.2 fun h ↦
      mem_compl.1 hu (componentNbhd_two_subset_bodyDomain h))
    have h₂ := dinf_triangle p.1 y u
    rw [dinf_comm y u] at h₂
    have h₄ := minimalDepth_le_four_mul (S := C.toScales) (by omega) 𝔟.M₁_le n
    rw [mul_assoc 4] at h₄
    omega
  · exact fun h ↦ ho (Label.mem_componentInterior_of_dinf_le h (by rw [dinf_comm]; omega))

open Label

/-- **The body of a component without its second shrink lies in `Ω_n`** (Core, the proofs of
`lem:wilson-tail`(4) and `lem:component-hypotheses`(ii)): `X ∖ Ω_n = X^{∼-2}`, and near `X` the
complement of `X` lies in `Λ_n`. -/
theorem Label.IsSmallOld.bodyDomain_sdiff_subset_Ω (hX : ℓ.IsSmallOld P X)
    {k : ℕ} (hk : k ≤ 3) : ℓ.bodyDomain X k \ ℓ.componentInterior X 2 ⊆ ℓ.Ω n := by
  intro x hx
  obtain ⟨hxB, hxI⟩ := mem_sdiff.1 hx
  by_cases hxX : x ∈ W
  · exact by_contra fun h ↦ hxI
      (hX.unionSites_sdiff_Ω_eq_componentInterior_two.subset (mem_sdiff.2 ⟨hxX, h⟩))
  · exact hX.mem_Ω_of_mem_bodyDomain_of_notMem hk hxB hxX

/-- The last domain `Ω_n(𝖻_X)` of the localisation to the body lies in the body. -/
theorem Label.minimalDomain_sdiff_componentInterior_subset (hn : 1 ≤ n)
    (𝔟 : BoundaryParams C G) :
    minimalDomain C.toScales 𝔟.eMc 𝔟.M₁ (ℓ.bodyDomain X 0) n \ ℓ.componentInterior X 2 ⊆
      ℓ.bodyDomain X 0 \ ℓ.componentInterior X 2 :=
  sdiff_subset_sdiff (minimalDomain_subset hn) subset_rfl

/-- **The region of the fourth bracket** (Core, `lem:wilson-tail`(4)): the last domain `Ω_n(𝖻_X)` of
the localisation to the body, without the second shrink of `X`, consists of sites of the layer `n`
of the label. -/
theorem Label.IsSmallOld.outerRegion_subset_Ω (hX : ℓ.IsSmallOld P X)
    (𝔟 : BoundaryParams C G) :
    minimalDomain C.toScales 𝔟.eMc 𝔟.M₁ (ℓ.bodyDomain X 0) n \ ℓ.componentInterior X 2 ⊆ ℓ.Ω n :=
  (Label.minimalDomain_sdiff_componentInterior_subset (Nat.one_le_of_lt hX.oldOrder_lt) 𝔟).trans
    (hX.bodyDomain_sdiff_subset_Ω (Nat.zero_le 3))

/-- **The bonds of `T^{(n)}` in the body off the second shrink of `X`** (Core,
`lem:wilson-tail`(4)) are bonds of the layer `n` of the label, in the body, with no end in the
second shrink. -/
theorem Label.IsSmallOld.mem_layerBonds_of_mem_bodyDomain_sdiff (hX : ℓ.IsSmallOld P X)
    {c : Fin 4 × Site (C.cellNum n)}
    (hc : c ∈ C.bondsWithin n ℓ.ord_le (ℓ.bodyDomain X 0 \ ℓ.componentInterior X 2)) :
    c ∈ ℓ.toDomainSeq.layerBonds n ℓ.ord_le ∧ c ∈ C.bondsWithin n ℓ.ord_le (ℓ.bodyDomain X 0) ∧
      c ∉ C.bondsMeeting n ℓ.ord_le (ℓ.componentInterior X 2) :=
  ⟨DomainSeq.mem_layerBonds_of_mem_bondsWithin_Ω (ℓ.Ω_of_lt _ (Nat.lt_succ_self n))
      (Scales.bondsWithin_mono (hX.bodyDomain_sdiff_subset_Ω (Nat.zero_le 3)) hc),
    Scales.bondsWithin_mono sdiff_subset hc,
    disjoint_right.1 (Scales.disjoint_bondsMeeting_bondsWithin disjoint_sdiff) hc⟩

/-- **The bonds of `T^{(n)}` in the region of the fourth bracket** (Core, `lem:wilson-tail`(4)) are
bonds of the layer `n` of the label, in the body, with no end in the second shrink of `X`. -/
theorem Label.IsSmallOld.mem_layerBonds_of_mem_outerRegion (hX : ℓ.IsSmallOld P X)
    (𝔟 : BoundaryParams C G) {c : Fin 4 × Site (C.cellNum n)}
    (hc : c ∈ C.bondsWithin n ℓ.ord_le
      (minimalDomain C.toScales 𝔟.eMc 𝔟.M₁ (ℓ.bodyDomain X 0) n \ ℓ.componentInterior X 2)) :
    c ∈ ℓ.toDomainSeq.layerBonds n ℓ.ord_le ∧ c ∈ C.bondsWithin n ℓ.ord_le (ℓ.bodyDomain X 0) ∧
      c ∉ C.bondsMeeting n ℓ.ord_le (ℓ.componentInterior X 2) :=
  hX.mem_layerBonds_of_mem_bodyDomain_sdiff (Scales.bondsWithin_mono
    (Label.minimalDomain_sdiff_componentInterior_subset (Nat.one_le_of_lt hX.oldOrder_lt) 𝔟) hc)

/-- The region of the fourth bracket lies in the last domain of the label localised to the body
(Core, `lem:wilson-tail`(4)). -/
theorem Label.IsSmallOld.outerRegion_subset_labelSeqOn_Ω (hX : ℓ.IsSmallOld P X)
    (𝔟 : BoundaryParams C G) :
    minimalDomain C.toScales 𝔟.eMc 𝔟.M₁ (ℓ.bodyDomain X 0) n \ ℓ.componentInterior X 2 ⊆
      (ℓ.labelSeqOn 𝔟 (ℓ.bodyDomain X 0)).Ω n := by
  rw [Label.labelSeqOn, DomainSeq.localisedSeq_Ω_of_le le_rfl]
  exact subset_inter (hX.outerRegion_subset_Ω 𝔟) sdiff_subset

/-- The region of the fourth bracket lies in the last domain of the new sequence localised to the
enlarged body (Core, `lem:wilson-tail`(4)). -/
theorem Label.AreSmallOld.outerRegion_subset_newSeqOn_Ω
    {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} (h𝒳 : ℓ.AreSmallOld P 𝒳) (hX : X ∈ 𝒳)
    (𝔟 : BoundaryParams C G) (hL : 28 ≤ C.L) :
    minimalDomain C.toScales 𝔟.eMc 𝔟.M₁ (ℓ.bodyDomain X 0) n \ ℓ.componentInterior X 2 ⊆
      (h𝒳.newSeqOn 𝔟 hL (ℓ.bodyDomain X 2)).Ω n := by
  rw [AreSmallOld.newSeqOn, DomainSeq.localisedSeq_Ω_of_le le_rfl]
  exact subset_inter (((h𝒳 X hX).outerRegion_subset_Ω 𝔟).trans
    ((h𝒳.Ω_subset_chainOldΩ n).trans (chainOldΩ_subset_chainNewΩ n)))
    (sdiff_subset.trans (minimalDomain_mono (bodyDomain_mono (by norm_num)) n))

variable [CompactSpace G.carrier] {r : ℝ}

/-- **The fourth bracket of the Wilson tail** (Core, `lem:wilson-tail`(4)).
The data `V₁` of the full configuration and `V` of the third link are arbitrary data which agree
on the bonds in `Ω_n(𝖻_X)` off the second shrink. These are bonds of the original layer `n` in the
body (`Label.IsSmallOld.mem_layerBonds_of_mem_outerRegion`), and for the configurations of
`def:wilson-part` there both are the averages of one gauge field (`def:chain-pair`(i),(v),
`def:label-data`(i),(iii), `Label.WilsonTailDataAgree.body_top`). No data on the outer bonds of the
localisation are identified. -/
theorem MinimiserConstants.exists_norm_wilsonOuter_sub_le [NeZero N] (hr : G.IsLogRadius r)
    (hG : G.LieInput) {L : ℕ} (K : MinimiserConstants G r L) :
    ∃ Cs : ℝ, 1 ≤ Cs ∧ ∃ cs : ℝ, 0 < cs ∧ ∀ Q : LocalisedBackgroundConstants, ∃ A : ℝ, 0 ≤ A ∧
    ∀ {C : CubeSystem} (𝔟 : BoundaryParams C G) {Kd : BackgroundFieldNumbers},
      K.IsMinimalOrbit hr hG → K.TwoMinimisersComparison hr hG 𝔟.eMc Kd Q →
    ∀ {aStar b : ℝ} (hnum : K.IsWilsonTailNumbers Q Kd C 𝔟.eMc 𝔟.M₁ Cs cs aStar b),
    ∀ {n : ℕ} {ℓ : Label C n} {P : OperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx}
      {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} (h𝒳 : ℓ.AreSmallOld P 𝒳), X ∈ 𝒳 →
    ∀ {V₁ V : Data G C.toScales},
      (∀ c ∈ C.bondsWithin n ℓ.ord_le (minimalDomain C.toScales 𝔟.eMc 𝔟.M₁ (ℓ.bodyDomain X 0) n \
          ℓ.componentInterior X 2), V n c.1 c.2 = V₁ n c.1 c.2) →
      ℓ.IsWilsonTailData X hr hG aStar b (h𝒳.newSeqOn 𝔟 hnum.le_L (ℓ.bodyDomain X 2))
        (ℓ.labelSeqOn 𝔟 (ℓ.bodyDomain X 0))
        (ℓ.bodyDomain X 2 ∩ ℓ.chainNewSupport 𝒳) (ℓ.bodyDomain X 0 ∩ ℓ.supportPlus)
        V₁ V →
    ∀ {U U' : GField G C.size} {t t' : RetainedGauge.TransportRule},
      IsMinimal hr (h𝒳.newSeqOn 𝔟 hnum.le_L (ℓ.bodyDomain X 2))
        (ℓ.bodyDomain X 2 ∩ ℓ.chainNewSupport 𝒳)
        hG K.a₀v V₁ (restrict (ℓ.bodyDomain X 2 ∩ ℓ.chainNewSupport 𝒳) U) →
      IsMinimal hr (ℓ.labelSeqOn 𝔟 (ℓ.bodyDomain X 0))
        (ℓ.bodyDomain X 0 ∩ ℓ.supportPlus) hG K.a₀v V
        (restrict (ℓ.bodyDomain X 0 ∩ ℓ.supportPlus) U') →
      (h𝒳.newSeqOn 𝔟 hnum.le_L (ℓ.bodyDomain X 2)).IsAxialGaugeOn
        (ℓ.bodyDomain X 2 ∩ ℓ.chainNewSupport 𝒳)
        (TransportRule.ofRetained C.toScales hr hG t) hr V₁
        (restrict (ℓ.bodyDomain X 2 ∩ ℓ.chainNewSupport 𝒳) U) →
      (ℓ.labelSeqOn 𝔟 (ℓ.bodyDomain X 0)).IsAxialGaugeOn
        (ℓ.bodyDomain X 0 ∩ ℓ.supportPlus) (TransportRule.ofRetained C.toScales hr hG t') hr
        V (restrict (ℓ.bodyDomain X 0 ∩ ℓ.supportPlus) U') →
    ∀ (j : Site C.size → ℕ), (∀ x, j x ≤ n) → ∀ g : ℝ,
      ‖((g ^ 2)⁻¹ : ℝ) * (plaquetteAction (ℓ.wilsonOuterWeight X) U.toConfig -
        plaquetteAction (ℓ.wilsonOuterWeight X) U'.toConfig)‖ ≤
        A * (g ^ 2)⁻¹ * ℓ.wilsonCount P X j * (aStar + b) ^ 2 *
          Real.exp (-(Q.δ₂ * C.M * C.R n / 8)) := by
  obtain ⟨Cs, hCs, cs, hcs, H⟩ := exists_norm_wilsonTop_sub_le hr hG K
  refine ⟨Cs, hCs, cs, hcs, fun Q ↦ ?_⟩
  obtain ⟨A, hA, H⟩ := H Q
  refine ⟨A, hA, ?_⟩
  intro C 𝔟 Kd hK hcomp a b hnum
    n ℓ P X 𝒳 h𝒳 hX V₁ V heq hdata U U' t t' hU hU' hax hax' j hj g
  obtain rfl := hnum.L_eq
  have hs := h𝒳 X hX
  have hn := hs.oldOrder_lt
  let B := ℓ.bodyDomain X 0
  let I := ℓ.componentInterior X 2
  let Z := minimalDomain C.toScales 𝔟.eMc 𝔟.M₁ B n \ I
  have hZ : Z ⊆ B :=
    (minimalDomain_sdiff_componentInterior_subset (Nat.one_le_of_lt hn) 𝔟).trans sdiff_subset
  have hgrid := Nat.add_le_add 𝔟.heMc ℓ.ord_le
  have hU₀ : (C.grid (𝔟.eMc + n) hgrid).IsUnion Z := by
    refine (isUnion_minimalDomain hgrid).sdiff
      (((C.r n ℓ.ord_le).isUnion_shrinkSites _ 2).of_dvd ?_)
    exact (Scales.grid_side_dvd hgrid (Nat.add_le_add C.eM_le_mT ℓ.ord_le)
      (Nat.add_le_add_right 𝔟.eMc_le_eM n)).trans (C.pi_side_dvd_r ℓ.ord_le)
  have he := (K.eM₁_le_of_mul_le hnum.R₂_mul_M₁_le).trans (𝔟.heMc.trans (Nat.le_add_right _ C.k))
  -- the region lies in `Ω_n`, hence in `W⁺`
  have hZP : Z ⊆ ℓ.supportPlus := (hs.outerRegion_subset_Ω 𝔟).trans
    ((ℓ.toDomainSeq.Ω_anti (Nat.one_le_of_lt hn)).trans ℓ.hasCollar_supportPlus.Ω_one_subset)
  refine H 𝔟 hK hcomp hnum h𝒳 hX (hnum.supportPlusOn ℓ isUnion_bodyDomain he) hU₀
    (DomainSeq.localisedSeq_Ω_of_lt (Nat.lt_succ_self n))
    (hZ.trans (bodyDomain_mono (by norm_num : 0 ≤ 2))) (subset_inter hZ hZP)
    (h𝒳.outerRegion_subset_newSeqOn_Ω hX 𝔟 hnum.le_L)
    (.inl ⟨hs.outerRegion_subset_labelSeqOn_Ω 𝔟, heq⟩)
    (hs.wilsonOuter_margin 𝔟 hnum.le_L) hdata hU hU' hax hax' j hj g

end CoreLean.WilsonLoop
