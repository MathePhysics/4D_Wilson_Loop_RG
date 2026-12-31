module

public import CoreLean.WilsonLoop.Core.BodyLinkData
public import CoreLean.WilsonLoop.Core.ChainSecondExists
public import CoreLean.WilsonLoop.Core.SecondConfigReal
public import CoreLean.WilsonLoop.Core.WilsonPartFields

/-!
# The first two configurations of the body at a real pair — `lem:component-hypotheses`(ii)

This file applies `prop:first-configuration` and `prop:second-configuration` of the Core
(`Continuum Limit Drafts/BALABAN_CORE.tex`) on the domains `𝖻_X^{∼1}`, `𝖻_X^{∼2}` of the body at a
real pair: there `c₃` and `c₂` are gauge fields with small plaquettes on the supports of their links
(`DomainSeq.IsRealMinimiser`).

## Main statements

* `CoreLean.WilsonLoop.Label.AreSmallOld.areConfigDomains_bodyCubes`: the domains of the body are
  domains of the second and of the first configuration.
* `CoreLean.WilsonLoop.Label.AreSmallOld.IsFirstConfig.exists_isRealMinimiser`,
  `IsSecondConfig.exists_isRealMinimiser`: `c₃` and `c₂` are real minimisers, from the conclusions
  of the two propositions at real data.

## References

* Core, `lem:component-hypotheses`(ii), `prop:first-configuration`, `prop:second-configuration`,
  `def:chain-pair`, `def:wilson-part`.
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

variable {N : ℕ} {G : GaugeGroup N}

namespace Label.AreSmallOld

/-! ### The domains of the body -/

section Domains

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : OperationParams}
  {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {X : Finset (C.pi n ℓ.ord_le).Idx}
  (h𝒳 : ℓ.AreSmallOld P 𝒳) (hX : X ∈ 𝒳)
include h𝒳 hX

/-- **The domains of the body are domains of the chain** (Core, `def:chain-pair`,
`def:wilson-part`): they are nonempty and contain the components with which they share a cube. -/
theorem isConfigDomain_bodyCubes {k : ℕ} (hk : k ≤ 3) :
    ℓ.IsConfigDomain 𝒳 (ℓ.bodyCubes X k) where
  nonempty := by
    refine Cubes.IsConn.nonempty ?_
    rw [bodyCubes, componentNbhd, ← (h𝒳 X hX).unionSites_cover, CubeGrid.enlargeSites_unionSites,
      ← CubeGrid.unionSites_refine (C.pi_side_dvd_r ℓ.ord_le), CubeGrid.meeting_unionSites]
    exact (CubeGrid.IsConn.refine (C.pi_side_dvd_r ℓ.ord_le)
      (((isTouchConn_of_mem_largeComponents (h𝒳 X hX).mem_largeComponents).cover
        (C.pi_side_dvd_r ℓ.ord_le)).isConn_enlargeIter two_ne_zero)).enlargeIter k
  subset_of_nonempty_inter := h𝒳.subset_bodyCubes hX hk

/-- **The domains of the body lie in `W' ∪ 𝒵`** (Core, `def:wilson-part`, `lem:wilson-part`): a site
of the region of large fields in them lies in `X`, and the other sites lie in `Λ_n ⊆ Ω₁ ⊆ W`. -/
theorem bodyDomain_subset_linkSupport_union {k : ℕ} (hk : k ≤ 3) :
    ℓ.bodyDomain X k ⊆ ℓ.linkSupport ∪ ℓ.treatedRegion 𝒳 := fun x hx ↦ by
  have hn : 1 ≤ n := (Nat.zero_le _).trans_lt (h𝒳 X hX).oldOrder_lt
  by_cases hZ : x ∈ ℓ.Z n
  · refine mem_union_right _ ?_
    obtain ⟨X', hX', hxX'⟩ := ℓ.exists_mem_largeComponents_of_mem_Z hZ
    rcases eq_or_ne X' X with rfl | hne
    · exact unionSites_subset_treatedRegion hX hxX'
    · exact (disjoint_left.1 ((h𝒳 X hX).disjoint_bodyDomain hX' hne hk) hx hxX').elim
  · have hxΛ : x ∈ ℓ.Λ n := by simpa [Z] using hZ
    exact mem_union_left _ (ℓ.Ω_one_subset_linkSupport hn
      (ℓ.toDomainSeq.Ω_anti hn (ℓ.Λ_subset_Ω n hxΛ)))

/-- The domains of the first link of the body are the domains of the body. -/
theorem bodyDomain_inter_linkSupport_union {k : ℕ} (hk : k ≤ 3) :
    ℓ.bodyDomain X k ∩ (ℓ.linkSupport ∪ ℓ.treatedRegion 𝒳) = ℓ.bodyDomain X k :=
  inter_eq_left.2 (h𝒳.bodyDomain_subset_linkSupport_union hX hk)

/-- **`𝖻_X^{∼1}` and `𝖻_X^{∼2}` are the domains of the second and of the first configuration**
(Core, `def:chain-pair`, `def:wilson-part`), for a pair given on `W⁺`. -/
theorem areConfigDomains_bodyCubes :
    ℓ.AreConfigDomains 𝒳 ℓ.supportPlus (ℓ.bodyCubes X 1) (ℓ.bodyCubes X 2) where
  second := h𝒳.isConfigDomain_bodyCubes hX (by norm_num)
  first := h𝒳.isConfigDomain_bodyCubes hX (by norm_num)
  enlargeSites_subset := (enlargeSites_bodyDomain (l := 1) (k := 1)).subset
  inter_union_treatedRegion :=
    (inter_eq_left.2 (h𝒳.bodyDomain_subset_chainNewSupport hX (k := 2) (by norm_num))).trans
      (h𝒳.bodyDomain_inter_linkSupport_union hX (k := 2) (by norm_num)).symm

/-- **The domains of the body off `𝒲₂` lie in `W'`** (Core, `def:chain-pair`(iv)): a site of the
treated components off the old regions lies in `Ω₁`. -/
theorem bodyDomain_sdiff_chainNbhd_subset {k : ℕ} (hk : k ≤ 3) :
    ℓ.bodyDomain X k \ ℓ.chainNbhd P 𝒳 2 ⊆ ℓ.linkSupport := fun x hx ↦ by
  obtain ⟨hxY, hxW⟩ := mem_sdiff.1 hx
  rcases mem_union.1 (h𝒳.bodyDomain_subset_linkSupport_union hX hk hxY) with h | h
  · exact h
  · refine ℓ.Ω_one_subset_linkSupport
      ((Nat.zero_le _).trans_lt (h𝒳 X hX).oldOrder_lt) (by_contra fun hΩ ↦ hxW ?_)
    exact chainNbhd_mono (Nat.zero_le 2)
      (h𝒳.treatedRegion_sdiff_Ω_one_subset (mem_sdiff.2 ⟨h, hΩ⟩))

/-- Off `𝒲₂` the sets `W⁺` and `W` have the same part in a domain of the body. -/
theorem bodyDomain_sdiff_inter_supportPlus {k : ℕ} (hk : k ≤ 3) :
    (ℓ.bodyDomain X k \ ℓ.chainNbhd P 𝒳 2) ∩ ℓ.supportPlus =
      (ℓ.bodyDomain X k \ ℓ.chainNbhd P 𝒳 2) ∩ ℓ.linkSupport := by
  have h := h𝒳.bodyDomain_sdiff_chainNbhd_subset hX hk
  rw [inter_eq_left.2 h, inter_eq_left.2 (h.trans ℓ.linkSupport_subset_supportPlus)]

end Domains

/-! ### The two configurations -/

section Real

variable [NeZero N] [CompactSpace G.carrier] {C : CubeSystem} {n : ℕ} {ℓ : Label C n}
  {P : ROperationParams} {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)}
  {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳} {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G}
  {X : Finset (C.pi n ℓ.ord_le).Idx} {R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)} {s : ℝ}
  {𝒵 : ℓ.BodyCentre P.toOperationParams G 𝔫.cubeTest.hG}
  {f : Finset (C.pi n ℓ.ord_le).Idx → ComponentFields C n P.toOperationParams G}
  {ν : FlowNumbers} {U : Config N C.size} {H₁ H₂ H₃ : Form1 N C.size}
  {Cfl Cl e βd t τ₀ m : ℝ} {𝔄 y : Form1 N C.size}
  {k : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}

/-- The setting of the first link. -/
local notation "𝔖₃" =>
  firstSetting h𝒳 (StageNumbers.toBoundaryParams 𝔫) hL (bodyDomain ℓ X 2)

/-- The setting of the second link. -/
local notation "𝔖₂" =>
  secondSetting h𝒳 (StageNumbers.toBoundaryParams 𝔫) hL (bodyDomain ℓ X 1)

/-- The restriction of the reference field to `𝖻_X^{∼3}`. -/
local notation "U₃" =>
  SupportField.restrict (LocalisedSetting.X 𝔖₃) (ChainCentre.base (BodyCentre.chain 𝒵))

/-- The restriction of the reference field to `𝖻_X^{∼2}`. -/
local notation "U₂" =>
  SupportField.restrict (LocalisedSetting.X 𝔖₂) (ChainCentre.base (BodyCentre.chain 𝒵))

/-- **The first configuration of the body at real data is a real minimiser** (Core,
`prop:first-configuration` on `𝖻_X^{∼2}`): the theorem `IsFirstConfig.exists_gField` on the support
of the link. -/
theorem IsFirstConfig.exists_isRealMinimiser {B : FlowBase N C.toScales}
    (h : h𝒳.IsFirstConfig hL 𝔫 ν (ℓ.bodyCubes X 2) (𝒵.chainAt (f X)) ℓ.supportPlus Cfl Cl e B 𝔄
      (h𝒳.pairArguments hL 𝔫 R s 𝒵 U f H₁ H₂ H₃) y k) (hX : X ∈ 𝒳) (hν : ν.a₀v = 𝔫.cubeTest.a₀v)
    (hU : IsReferenceField 𝔖₃ 𝔫.cubeTest.hG t U₃)
    (hB : IsBaseRep 𝔖₃ 𝔫.cubeTest.hG βd τ₀ ((U₃).extend 1).toConfig B.form B.config)
    (hm : ∀ x ∈ (𝔖₃).Y, unitNorm ((U₃).extend 1).toConfig y ((𝔖₃).D.spacingAt x) x ≤ m)
    (ht : 0 ≤ t) (htN : √N * t ≤ 1 / 512) (hτm : τ₀ + m ≤ 1 / 1024)
    (hW : ∀ b ∈ bondsIn (𝔖₃).X, B.config b.1 b.2 ∈ G.carrier)
    (hy : ∀ b ∈ bondsIn (𝔖₃).X, y b.1 b.2 ∈ G.lie) (hk : ∀ x ∈ (𝔖₃).Y, k x ∈ G.carrier) :
    ∃ F : GField G C.size,
      (h𝒳.newSeqOn 𝔫.toBoundaryParams hL (ℓ.bodyDomain X 2)).IsRealMinimiser 𝔫.cubeTest.hG
        (ℓ.bodyDomain X 2 ∩ ℓ.chainNewSupport 𝒳) 𝔫.cubeTest.a₀v
          (h𝒳.firstLink 𝔫.toBoundaryParams hL (𝒵.chainAt (f X)))
            (h𝒳.bodyFirstData hL 𝔫 R s 𝒵 f U H₁ H₂ H₃) F (t + 20 * (τ₀ + m)) := by
  have hsub : ℓ.bodyDomain X 2 ∩ ℓ.chainNewSupport 𝒳 ⊆ (𝔖₃).Y :=
    inter_subset_left.trans (h𝒳.bodyDomain_inter_linkSupport_union hX (k := 2) (by norm_num)).symm.subset
  obtain ⟨F, hF, hFp⟩ := h.exists_gField hU hB hm ht htN hτm hW hy hk
  exact ⟨F, hν ▸ h.isDefined, hF.mono hsub, fun i hi p hp ↦ hFp i hi p
    (plaquettesIn_mono (inter_subset_inter hsub (DomainSeq.localisedSeq_Ω_subset i)) hp)⟩

/-- **The second configuration of the body at real data is a real minimiser** (Core,
`prop:second-configuration` on `𝖻_X^{∼1}`, `𝖻_X^{∼2}`; the proof of
`lem:component-hypotheses`(ii)): the theorem `IsSecondConfig.exists_gField` on the support of the
link, which is `𝖻_X^{∼1} ∖ 𝒲₂`. -/
theorem IsSecondConfig.exists_isRealMinimiser {J : LinkArgument N C.toScales}
    (h : h𝒳.IsSecondConfig hL 𝔫 ν (ℓ.bodyCubes X 2) (ℓ.bodyCubes X 1) (𝒵.chainAt (f X))
      ℓ.supportPlus Cfl Cl e 𝔄 (h𝒳.pairArguments hL 𝔫 R s 𝒵 U f H₁ H₂ H₃) J y k) (hX : X ∈ 𝒳)
    (hν : ν.a₀v = 𝔫.cubeTest.a₀v) (hU : IsReferenceField 𝔖₂ 𝔫.cubeTest.hG t U₂)
    (hB : IsBaseRep 𝔖₂ 𝔫.cubeTest.hG βd τ₀ ((U₂).extend 1).toConfig J.form J.config)
    (hm : ∀ x ∈ (𝔖₂).Y, unitNorm ((U₂).extend 1).toConfig y ((𝔖₂).D.spacingAt x) x ≤ m)
    (ht : 0 ≤ t) (htN : √N * t ≤ 1 / 512) (hτm : τ₀ + m ≤ 1 / 1024)
    (hW : ∀ b ∈ bondsIn (𝔖₂).X, J.config b.1 b.2 ∈ G.carrier)
    (hy : ∀ b ∈ bondsIn (𝔖₂).X, y b.1 b.2 ∈ G.lie) (hk : ∀ x ∈ (𝔖₂).Y, k x ∈ G.carrier) :
    ∃ F : GField G C.size,
      (h𝒳.outerSeqOn 𝔫.toBoundaryParams hL (ℓ.bodyDomain X 1)).IsRealMinimiser 𝔫.cubeTest.hG
        (ℓ.bodyDomain X 1 ∩ (ℓ.chainOuterRegion P.toOperationParams 𝒳 ∩ ℓ.supportPlus))
          𝔫.cubeTest.a₀v (h𝒳.secondLink 𝔫.toBoundaryParams hL (𝒵.chainAt (f X)))
            (h𝒳.bodySecondData hL 𝔫 R s X 𝒵 f U H₁ H₂ H₃) F (t + 20 * (τ₀ + m)) := by
  have hsupp := inter_chainOuterRegion_inter_eq (P := P) (𝒳 := 𝒳)
    (h𝒳.bodyDomain_sdiff_inter_supportPlus hX (k := 1) (by norm_num))
  obtain ⟨F, hF, hFp⟩ := h.exists_gField hU hB hm ht htN hτm hW hy hk
  exact ⟨F, hν ▸ h.isDefined, hF.mono hsupp.subset, fun i hi p hp ↦ hFp i hi p
    (plaquettesIn_mono (inter_subset_inter hsupp.subset (DomainSeq.localisedSeq_Ω_subset i)) hp)⟩

end Real

end Label.AreSmallOld

end CoreLean.WilsonLoop
