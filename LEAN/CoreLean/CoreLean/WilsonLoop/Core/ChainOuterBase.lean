module

public import CoreLean.WilsonLoop.Core.ChainHypotheses
public import CoreLean.WilsonLoop.Core.ChainNewBase
public import CoreLean.WilsonLoop.Core.ChainSupports
public import CoreLean.WilsonLoop.Core.EnlargeSitesDistance
public import CoreLean.WilsonLoop.Core.HistoryRegular
public import CoreLean.WilsonLoop.Core.SupportComparisonCritical
public import CoreLean.WilsonLoop.Core.SupportContinuation

/-!
# The base of the identity (i) of the chain — the remark after `def:chain-members`

The identity (i) of `prop:chain-identities` expresses `U_1` through the function `𝓗_𝒴` of the outer
part of the cut sequence at the pair of `U_{n,Λ}`.  The Core forms these operators "with the
Dirichlet domain `𝒴 ∩ W`" (the remark after `def:chain-members`), where `W` is the support of the
label, at the continuation `U_{n,Λ}` on `W⁺`; `thm:background-field` on the support `𝒴 ∩ W`
(`thm:support`) then applies at the numbers of `thm:minimiser`, `thm:propagators` and
`thm:background-field`, once

* (a) the numbers of the members are those of `thm:minimiser`;
* (b) the outer part fits these numbers, with the block size `M_c ≥ L R₂ M₁` and the separation
  `27`;
* (c) `W⁺` is a set `𝒩` as in `lem:base-setting` for the Dirichlet domain `𝒴 ∩ W` ("the three
  cases above show that `W⁺` is a set `𝒩` for this Dirichlet domain");
* (d) the continuation has the bounds `eq:base-setting` on `W⁺` ("the domains of the outer part are
  contained in those of the cut sequence … the bounds `eq:base-setting` for the outer part on `W⁺`
  … follow from `U_{1,2} ∈ 𝔘_{W⁺}(α)`"; here the member is `U_{n,Λ} ∈ 𝔘_{W⁺ ∪ 𝒵}(a^v_0)` of the new
  sequence, whose domains contain those of the outer part);
* (e) the restriction of `U_{n,Λ}` to `𝒴 ∩ W` is a minimal configuration of the outer part for the
  averages `𝖵^Λ_𝒴` (`prop:comparison`(i), with the new sequence as the first and the outer part as
  the second, and `lem:support` for `𝒴 ∩ W ⊂ 𝒴`).

This file proves (b)–(e) and assembles them with `HasSupportBackgroundField` into the base of (i)
(`ChainHyp.isSupportBackgroundBase_chainOuter`); (a) is the field `ChainHyp.isOfMinimiser`.

## Main statements

* `CoreLean.WilsonLoop.Label.AreSmallOld.chainOuterSeq_Ω_subset_chainNewSeq_Ω`: `Ω^𝒴_j ⊂ Ω^n_j`.
* `CoreLean.WilsonLoop.Label.AreSmallOld.chainOuterSeq_Ω_subset_chainCutSeq_Ω`,
  `.mem_chainOuterSeq_Ω_iff_mem_chainCutSeq_Ω`: `Ω^𝒴_j ⊂ Ω^c_j`, with equality on `𝒴`.
* `CoreLean.WilsonLoop.Label.AreSmallOld.retainedBaseNeighbourhood_chainOuterSeq_supportPlus`:
  (c).
* `CoreLean.WilsonLoop.Label.RChoice.ChainHyp.retainedBaseFieldBounds_chainOuterSeq_supportPlus`:
  (d).
* `CoreLean.WilsonLoop.Label.RChoice.ChainHyp.hasCollar_chainCutSupportPlus`,
  `.hasCollar_chainOuterInter`: `W⁺` and `𝒴 ∩ W` have the collar of `def:support` for the cut
  sequence and for the outer part.
* `CoreLean.WilsonLoop.Label.RChoice.ChainHyp.isMinimal_restrict_chainOuter`: (e).
* `CoreLean.WilsonLoop.Label.RChoice.ChainHyp.isSupportBackgroundBase_chainOuter`: a continuation of
  `U_{n,Λ}` is a base of the background field of the outer part on `𝒴 ∩ W`.

## Implementation notes

* **The numbers.**  `BoundaryParams` carries the numbers `r_G`, `M_c`, `M₁`, `a^v_0`, `a^v_1` of the
  members, not the numbers `K'` of `thm:minimiser` from which they come; `ChainHyp` takes `K'` with
  `BoundaryParams.IsOfMinimiser` (the numbers of the members are those of `K'`, as
  `DensityConstants.boundaryParams` makes them, and `M_c ≥ L R₂ M₁` of `eq:layer-condition`).
  TODO(api): the pattern recurs (`LocalisedBackground`, `BoundaryChangeStep`), which could take
  the predicate too.
* **The minimality (e)** is shown in the class `𝔘(a^v_0)` of the numbers of `thm:minimiser`, as
  the Core's `prop:comparison`(i) is: the restriction is critical
  (`IsCritical.restrict_of_Ω_subset`, upstream's `retained_comparison_restrict_critical`), and
  minimal by `thm:minimiser`(ii) for the outer part (`CriticalOrbit.isMinimal_of_isCritical`).
  The numbers of `prop:comparison` (`HasRestrictionComparison`), whose class `𝔘(a₀)` is not that
  of the members, are not used.
* **The support `W`** of the label is a support of the sequence of the label at the numbers of
  `thm:minimiser` (`BoundaryParams.IsOfMinimiser.exists_support_toDomainSeq_eq_support`), from which
  `𝒴 ∩ W` is a support of the outer part (`Label.AreSmallOld.chainOuterInterSupport`).

## References

* Core, `def:chain-members` and the remark after it, `prop:chain-identities`(i) and its proof,
  `prop:comparison`(i), `lem:support`, `thm:support`, `lem:base-setting`, `eq:base-setting`,
  `eq:layer-condition`, `eq:layer-condition-operators`, `eq:separation`.
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ} {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : OperationParams}
  {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)}

namespace Label

namespace AreSmallOld

variable (h𝒳 : ℓ.AreSmallOld P 𝒳) {eMc M₁ : ℕ} (hL : 28 ≤ C.L) (hM₁ : M₁ ≤ C.L ^ eMc)
  (heMc : eMc + 2 ≤ C.eM)
include h𝒳

/-- **The domains of the outer part lie in those of the new sequence** (Core, the proof of
`prop:chain-identities`(i): "the domains of the second are contained in those of the first by
`lem:chain-sequences`(i)"): `Ω^c_j ∩ 𝒴 ⊂ Ω^c_j ⊂ Ω''_j ⊂ Ω^n_j` for `j ≥ 1`, and both are the torus
for `j = 0`. -/
theorem chainOuterSeq_Ω_subset_chainNewSeq_Ω (j : ℕ) :
    (h𝒳.chainOuterSeq hL M₁ hM₁ heMc).Ω j ⊆ (h𝒳.chainNewSeq hL).Ω j := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp only [DomainSeq.Ω_zero, subset_refl]
  rw [h𝒳.chainOuterSeq_Ω hL hM₁ heMc hj, chainNewSeq_Ω]
  exact inter_subset_left.trans
    ((chainCutΩ_subset_chainOldΩ j).trans (chainOldΩ_subset_chainNewΩ j))

/-- **The domains of the outer part lie in those of the cut sequence** (Core,
`def:chain-sequences`(iii)): `Ω^𝒴_j = Ω^c_j ∩ 𝒴 ⊂ Ω^c_j` for `j ≥ 1`, and both are the torus for
`j = 0`. -/
theorem chainOuterSeq_Ω_subset_chainCutSeq_Ω (j : ℕ) :
    (h𝒳.chainOuterSeq hL M₁ hM₁ heMc).Ω j ⊆ (h𝒳.chainCutSeq hL M₁ hM₁ heMc).Ω j := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp only [DomainSeq.Ω_zero, subset_refl]
  rw [h𝒳.chainOuterSeq_Ω hL hM₁ heMc hj, chainCutSeq_Ω]
  exact inter_subset_left

/-- **On `𝒴` the outer part and the cut sequence have the same domains** (Core,
`def:chain-sequences`(iii)): `Ω^𝒴_j ∩ 𝒴 = Ω^c_j ∩ 𝒴`. -/
theorem mem_chainOuterSeq_Ω_iff_mem_chainCutSeq_Ω {x : Site C.size}
    (hx : x ∈ ℓ.chainOuterRegion P 𝒳) (j : ℕ) :
    x ∈ (h𝒳.chainOuterSeq hL M₁ hM₁ heMc).Ω j ↔ x ∈ (h𝒳.chainCutSeq hL M₁ hM₁ heMc).Ω j := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp only [DomainSeq.Ω_zero]
  rw [h𝒳.chainOuterSeq_Ω hL hM₁ heMc hj, chainCutSeq_Ω, mem_inter, and_iff_left hx]

/-- **`W⁺` is a set `𝒩` as in `lem:base-setting` for the outer part with the Dirichlet domain
`𝒴 ∩ W`** (Core, the remark after `def:chain-members`), for the numbers `M₁ = L^{eM₁}`, `R₂` and
the range `R₁` of `thm:propagators` with `L(20 + 5R₁) + 6 ≤ R₂` (`PropagatorNumbers`), under
`M_c ≥ L R₂ M₁` (`eq:layer-condition`): for a point `y` of the layer `j` of the outer part within
`4a₀` of `𝒴 ∩ W`, every site within `(20 + 5R₁)M₁a_j` of `y` lies in `W⁺`.

The proof is the Core's (`DomainSeq.retainedBaseNeighbourhood_of_siteNbhd`), with
`(20 + 5R₁)M₁L ≤ L R₂ M₁ ≤ M_c ≤ M`.  At the order `0`, `W⁺ = 𝕋`.  Otherwise `W = Ω₁^∼` and
`W⁺ = Ω₁^{∼2}` with the cubes of `π₁`, of the side `M a₁`, so that `W⁺` contains the sites within
`M a₁` of `W`, and `Ω^𝒴_1 ⊂ Ω_1 ⊂ W`. -/
theorem retainedBaseNeighbourhood_chainOuterSeq_supportPlus {eM₁ R₂ : ℕ}
    (PN : PropagatorNumbers C.L R₂)
    (hMc : C.L * R₂ * C.L ^ eM₁ ≤ C.L ^ eMc) :
    WalkLocal.RetainedBaseNeighbourhood (h𝒳.chainOuterSeq hL M₁ hM₁ heMc).toSeqDom eM₁ PN.R₁
      (C.toTorus (ℓ.chainOuterRegion P 𝒳 ∩ ℓ.support))
      (Site.cast (h𝒳.chainOuterSeq hL M₁ hM₁ heMc).size_eq_N0 ''
        (ℓ.supportPlus : Set (Site C.size))) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [ℓ.supportPlus_of_ord_eq_zero rfl]
    exact (h𝒳.chainOuterSeq hL M₁ hM₁ heMc).retainedBaseNeighbourhood_of_siteNbhd PN hMc
      (subset_univ _) (subset_univ _)
  replace hn : 1 ≤ n := hn
  set g := C.pi 1 (hn.trans ℓ.ord_le)
  -- `W⁺ = W^∼`, the union of `W` and of the cubes of `π₁` which touch it, of the side `M L`
  have hWplus : ℓ.supportPlus = g.enlargeSites 1 ℓ.support := by
    rw [ℓ.support_of_one_le hn, g.enlargeSites_unionSites, ℓ.supportPlus_of_one_le hn]
    rfl
  have hMcM : C.L ^ eMc ≤ g.side * 1 := by
    rw [mul_one, C.pi_side]
    exact (Nat.pow_le_pow_right C.L_pos (by omega : eMc ≤ C.eM)).trans
      (Nat.le_mul_of_pos_right _ (pow_pos C.L_pos _))
  have hnbhd {A : Finset (Site C.size)} {ρ : ℕ} (hA : A ⊆ ℓ.support) (hρ : ρ ≤ C.L ^ eMc) :
      siteNbhd A ρ ⊆ ℓ.supportPlus := by
    rw [hWplus]
    exact (siteNbhd_mono hA (hρ.trans hMcM)).trans (g.siteNbhd_subset_enlargeSites 1 _)
  have h₀ : siteNbhd (ℓ.chainOuterRegion P 𝒳 ∩ ℓ.support) (PN.baseRadius (C.L ^ eM₁)) ⊆
      ℓ.supportPlus :=
    hnbhd inter_subset_right (PN.baseRadius_le C.three_le_L (pow_pos C.L_pos _) hMc)
  have h₁ : siteNbhd ((h𝒳.chainOuterSeq hL M₁ hM₁ heMc).Ω 1) (C.L ^ eMc) ⊆ ℓ.supportPlus :=
    hnbhd ((h𝒳.chainOuterSeq_Ω_one_subset hL hM₁ heMc).trans (ℓ.Ω_one_subset_support hn)) le_rfl
  exact (h𝒳.chainOuterSeq hL M₁ hM₁ heMc).retainedBaseNeighbourhood_of_siteNbhd PN hMc h₀ h₁

end AreSmallOld

/-! ### The bounds and the minimality of the continuation -/

variable {G : GaugeGroup N} [CompactSpace G.carrier] {𝔟 : BoundaryParams C G} {hL : 28 ≤ C.L}

namespace RChoice

variable [NeZero N] {ρ : ℓ.RChoice} {hρ : ρ.TreatsSmallOld P}
  {K' : MinimiserConstants G 𝔟.r C.L} {Kd : BackgroundFieldNumbers}
  {K : CriticalExpansionNumbers} {ε₁ α₀ α₁ : ℝ} {V W₀ : Data G C.toScales}
  {VΛ Vn : GField G (C.cellNum n)} {B₃ : ℝ}

namespace ChainHyp

/-- **A continuation of `U_{n,Λ}` has the bounds `eq:base-setting` on `W⁺` for the outer part**
(Core, the remark after `def:chain-members`): `U_{n,Λ}` lies in `𝔘_{W⁺ ∪ 𝒵}(a^v_0)` of the new
sequence (`isMinimal_chainBoxMember`), so its restriction to `W⁺` lies in `𝔘_{W⁺}(a^v_0)`
(`SupportField.restrict_extend_mem_regularFields`), also for the outer part, whose domains lie in
those of the new sequence (`regularFields_subset_of_Ω_subset`); these are upstream's bounds
(`retainedBaseFieldBounds_iff_restrict_mem_regularFields`). -/
theorem retainedBaseFieldBounds_chainOuterSeq_supportPlus
    (H : ρ.ChainHyp 𝔟 hL hρ K' Kd K ε₁ α₀ α₁ V W₀ VΛ Vn)
    (HUn : (hρ.chainNewSeq hL).MinimiserUniquenessHyp 𝔟.hr (ℓ.chainNewSupport ρ.treated) 𝔟.hG
      𝔟.a₀v 𝔟.a₁v B₃) {U : GField G C.size}
    (hU : SupportField.restrict (ℓ.chainNewSupport ρ.treated) U = hρ.chainBoxMember 𝔟 hL V VΛ) :
    WalkLocal.RetainedBaseFieldBounds 𝔟.hG
      (Site.cast (hρ.chainOuterSeq hL 𝔟.M₁ 𝔟.M₁_le 𝔟.eMc_add_two_le).size_eq_N0 ''
        (ℓ.supportPlus : Set (Site C.size)))
      (U.toConfig.cast (hρ.chainOuterSeq hL 𝔟.M₁ 𝔟.M₁_le 𝔟.eMc_add_two_le).size_eq_N0) 𝔟.a₀v := by
  rw [retainedBaseFieldBounds_iff_restrict_mem_regularFields HUn.a₀v_nonneg]
  refine regularFields_subset_of_Ω_subset
    (hρ.chainOuterSeq_Ω_subset_chainNewSeq_Ω hL 𝔟.M₁_le 𝔟.eMc_add_two_le) ?_
  have h : SupportField.restrict (ℓ.chainNewSupport ρ.treated) U ∈ _ :=
    hU ▸ (H.isMinimal_chainBoxMember HUn).1.1
  exact restrict_mem_regularFields_of_subset subset_union_left h

/-- **`W⁺` has the collar of `def:support` for the cut sequence** (Core, the remark after
`def:chain-members`): `W⁺` is a support of the sequence of the label at the numbers of
`thm:minimiser` (`BoundaryParams.IsOfMinimiser.exists_support_toDomainSeq_eq_supportPlus`), hence of
the cut sequence (`chainCutSupport`), and a support has the collar since `R₂ M₁ ≥ 2`. -/
theorem hasCollar_chainCutSupportPlus (H : ρ.ChainHyp 𝔟 hL hρ K' Kd K ε₁ α₀ α₁ V W₀ VΛ Vn) :
    (hρ.chainCutSeq hL 𝔟.M₁ 𝔟.M₁_le 𝔟.eMc_add_two_le).HasCollar ℓ.supportPlus := by
  obtain ⟨W, hW⟩ := H.isOfMinimiser.exists_support_toDomainSeq_eq_supportPlus ℓ
  have hc := (hρ.chainCutSupport hL 𝔟.M₁_le 𝔟.eMc_add_two_le W).hasCollar K'.two_le_R₂_mul_M₁
  rw [← hW]
  exact hc

/-- **`𝒴 ∩ W` has the collar of `def:support` for the outer part** (Core, the remark after
`def:chain-members`): `𝒴 ∩ W` is the support `chainOuterInterSupport` of the outer part at the
support `W` of the sequence of the label at the numbers of `thm:minimiser`
(`BoundaryParams.IsOfMinimiser.exists_support_toDomainSeq_eq_support`), and a support has the
collar since `R₂ M₁ ≥ 2`. -/
theorem hasCollar_chainOuterInter (H : ρ.ChainHyp 𝔟 hL hρ K' Kd K ε₁ α₀ α₁ V W₀ VΛ Vn) :
    (hρ.chainOuterSeq hL 𝔟.M₁ 𝔟.M₁_le 𝔟.eMc_add_two_le).HasCollar
      (ℓ.chainOuterRegion P ρ.treated ∩ ℓ.support) := by
  have h𝔟 := H.isOfMinimiser
  obtain ⟨W, hW⟩ := h𝔟.exists_support_toDomainSeq_eq_support ℓ
  have hc : (hρ.chainOuterSeq hL 𝔟.M₁ 𝔟.M₁_le 𝔟.eMc_add_two_le).HasCollar
      (ℓ.chainOuterRegion P ρ.treated ∩ W.sites) :=
    (hρ.chainOuterInterSupport hL 𝔟.M₁_le 𝔟.eMc_add_two_le (h𝔟.M₁_eq ▸ K'.M₁_pos)
      h𝔟.eM₁_le_eM h𝔟.R₂_mul_M₁_le W).hasCollar K'.two_le_R₂_mul_M₁
  rwa [hW] at hc

/-- **The restriction of `U_{n,Λ}` to `𝒴 ∩ W` is a minimal configuration of the outer part for
`𝖵^Λ_𝒴`** (Core, the proof of `prop:chain-identities`(i): `prop:comparison` "applies with the new
sequence as the first, the outer part of the cut sequence as the second, with the support `𝒴`,
and `U ≔ U_{n,Λ}`", whose part (i) makes the restriction to `𝒴` minimal for its averages, and
`lem:support` for the supports `𝒴 ∩ W ⊂ 𝒴`); `W` is a support of the sequence of the label
(`BoundaryParams.IsOfMinimiser.exists_support_toDomainSeq_eq_support`).  The restriction does not
read the continuation `U` off `W⁺ ∪ 𝒵`.

`U_{n,Λ}` is minimal, hence critical, on `W⁺ ∪ 𝒵` for the new sequence (`isMinimal_chainBoxMember`,
`thm:minimiser`(ii) and (i′): `HUn`); its restriction to `𝒴 ∩ W` is critical for the outer part,
whose domains lie in those of the new sequence, for its averages `𝖵^Λ_𝒴`, both sets having the
collar of `def:support` (`IsCritical.restrict_of_Ω_subset`: `W⁺ ∪ 𝒵` contains the support
`W ∪ 𝒵` of the new sequence, `chainNewUnionSupport`, and `𝒴 ∩ W` is a support of the outer part,
`chainOuterInterSupport`); and a critical field is minimal by `thm:minimiser`(ii) for the outer
part on `𝒴 ∩ W` (`HU`), since `𝖵^Λ_𝒴` is regular there with `ε₁ ≤ a^v_1` (H1).  The criticality
is the Core's, in the class `𝔘(a^v_0)` of the numbers of `thm:minimiser`; the numbers of
`prop:comparison` are not needed. -/
theorem isMinimal_restrict_chainOuter (H : ρ.ChainHyp 𝔟 hL hρ K' Kd K ε₁ α₀ α₁ V W₀ VΛ Vn)
    (HU : (hρ.chainOuterSeq hL 𝔟.M₁ 𝔟.M₁_le 𝔟.eMc_add_two_le).MinimiserUniquenessHyp 𝔟.hr
      (ℓ.chainOuterRegion P ρ.treated ∩ ℓ.support) 𝔟.hG 𝔟.a₀v 𝔟.a₁v B₃)
    (HUn : (hρ.chainNewSeq hL).MinimiserUniquenessHyp 𝔟.hr (ℓ.chainNewSupport ρ.treated) 𝔟.hG
      𝔟.a₀v 𝔟.a₁v B₃) {U : GField G C.size}
    (hU : SupportField.restrict (ℓ.chainNewSupport ρ.treated) U = hρ.chainBoxMember 𝔟 hL V VΛ) :
    IsMinimal 𝔟.hr (hρ.chainOuterSeq hL 𝔟.M₁ 𝔟.M₁_le 𝔟.eMc_add_two_le)
      (ℓ.chainOuterRegion P ρ.treated ∩ ℓ.support) 𝔟.hG 𝔟.a₀v (hρ.chainOuterAverages 𝔟 hL V VΛ)
      (SupportField.restrict (ℓ.chainOuterRegion P ρ.treated ∩ ℓ.support) U) := by
  -- `U_{n,Λ}` continued by its datum, whose averages are `𝖵^Λ_𝒴`
  set X := (hρ.chainBoxMember 𝔟 hL V VΛ).extend (ℓ.chainBoxData P ρ.treated V VΛ).background
  have hYW₁ : ℓ.chainOuterRegion P ρ.treated ∩ ℓ.support ⊆ ℓ.chainNewSupport ρ.treated :=
    inter_subset_right.trans (ℓ.support_subset_supportPlus.trans subset_union_left)
  rw [SupportField.restrict_congr_of_subset hYW₁ (V' := X)
    (hU.trans (SupportField.restrict_extend _ _).symm)]
  exact HUn.minimalOrbit.isMinimal_restrict_extend_of_Ω_subset HU.minimalOrbit.criticalOrbit
    (hρ.chainOuterSeq_Ω_subset_chainNewSeq_Ω hL 𝔟.M₁_le 𝔟.eMc_add_two_le) HUn.two_mul_L_le
    HU.two_mul_L_le (hρ.hasCollar_chainNewSupport hL) H.hasCollar_chainOuterInter hYW₁
    HU.containsLayerBlocks H.ε₁_pos.le H.ε₁_le_a₁v H.isRegularData_box
    (H.isRegularData_chainOuterAverages.mono_set
      (inter_subset_inter subset_rfl ℓ.support_subset_supportPlus))
    (H.isMinimal_chainBoxMember HUn) (hρ.restrict_mem_fieldsWithData_chainOuterAverages 𝔟 hL
      (inter_subset_inter subset_rfl ℓ.support_subset_supportPlus) HU.containsLayerBlocks)

/-- **`𝖵^c` is regular on `𝒴 ∩ W` for the outer part** (Core, (H1) of `prop:chain-identities`):
`𝖵^c` is regular with `ε₁` on `W⁺` for the cut sequence (H1), and the domains of the outer part
are those of the cut sequence on `𝒴` (`mem_chainOuterSeq_Ω_iff_mem_chainCutSeq_Ω`;
`IsRegularData.of_forall_mem_Ω_iff`). -/
theorem isRegularData_chainCutData_chainOuter (H : ρ.ChainHyp 𝔟 hL hρ K' Kd K ε₁ α₀ α₁ V W₀ VΛ Vn) :
    IsRegularData 𝔟.hr (hρ.chainOuterSeq hL 𝔟.M₁ 𝔟.M₁_le 𝔟.eMc_add_two_le)
      (ℓ.chainOuterRegion P ρ.treated ∩ ℓ.support) (ℓ.chainCutData P ρ.treated V W₀) ε₁ :=
  H.isRegularData_cut.of_forall_mem_Ω_iff
    (fun j _ hx ↦ hρ.mem_chainOuterSeq_Ω_iff_mem_chainCutSeq_Ω hL _ _ (mem_inter.1 hx).1 j)
    (inter_subset_right.trans ℓ.support_subset_supportPlus)

/-- **The restriction of `U_{1,2}` to `𝒴 ∩ W` is a minimal configuration of the outer part for
`𝖵^c`** (Core, the proof of `prop:chain-identities`(i): `lem:chain-sequences`(iii), the outer part
being the cut sequence made minimal on `𝒴` alone, with `lem:support` for `𝒴 ∩ W ⊂ W⁺`).
`U_{1,2}` is minimal, hence critical, on `W⁺` for the cut sequence (`isMinimal_chainCutMember`,
`thm:minimiser`(ii) and (i′): `HUc`); its restriction to `𝒴 ∩ W` is critical for the outer part,
whose domains lie in those of the cut sequence (`IsCritical.restrict_of_Ω_subset`), with the data
`𝖵^c`, which it has there since the two sequences have the same domains on `𝒴`
(`DomainSeq.ContainsLayerBlocks.restrict_extend_mem_fieldsWithData_of_forall_mem_Ω_iff`); and a
critical field is minimal by `thm:minimiser`(ii) for the outer part on `𝒴 ∩ W` (`HU`), `𝖵^c` being
regular there with `ε₁ ≤ a^v_1` (`isRegularData_chainCutData_chainOuter`). -/
theorem isMinimal_restrict_chainCutMember (H : ρ.ChainHyp 𝔟 hL hρ K' Kd K ε₁ α₀ α₁ V W₀ VΛ Vn)
    (HUc : (hρ.chainCutSeq hL 𝔟.M₁ 𝔟.M₁_le 𝔟.eMc_add_two_le).MinimiserUniquenessHyp 𝔟.hr
      ℓ.supportPlus 𝔟.hG 𝔟.a₀v 𝔟.a₁v B₃)
    (HU : (hρ.chainOuterSeq hL 𝔟.M₁ 𝔟.M₁_le 𝔟.eMc_add_two_le).MinimiserUniquenessHyp 𝔟.hr
      (ℓ.chainOuterRegion P ρ.treated ∩ ℓ.support) 𝔟.hG 𝔟.a₀v 𝔟.a₁v B₃) :
    IsMinimal 𝔟.hr (hρ.chainOuterSeq hL 𝔟.M₁ 𝔟.M₁_le 𝔟.eMc_add_two_le)
      (ℓ.chainOuterRegion P ρ.treated ∩ ℓ.support) 𝔟.hG 𝔟.a₀v (ℓ.chainCutData P ρ.treated V W₀)
      (SupportField.restrict (ℓ.chainOuterRegion P ρ.treated ∩ ℓ.support)
        ((hρ.chainCutMember 𝔟 hL V W₀).extend (ℓ.chainCutData P ρ.treated V W₀).background)) := by
  have hYW : ℓ.chainOuterRegion P ρ.treated ∩ ℓ.support ⊆ ℓ.supportPlus :=
    inter_subset_right.trans ℓ.support_subset_supportPlus
  have hmin := H.isMinimal_chainCutMember HUc
  exact HUc.minimalOrbit.isMinimal_restrict_extend_of_Ω_subset HU.minimalOrbit.criticalOrbit
    (hρ.chainOuterSeq_Ω_subset_chainCutSeq_Ω hL 𝔟.M₁_le 𝔟.eMc_add_two_le) HUc.two_mul_L_le
    HU.two_mul_L_le H.hasCollar_chainCutSupportPlus H.hasCollar_chainOuterInter hYW
    HU.containsLayerBlocks H.ε₁_pos.le H.ε₁_le_a₁v H.isRegularData_cut
    H.isRegularData_chainCutData_chainOuter hmin
    (HU.containsLayerBlocks.restrict_extend_mem_fieldsWithData_of_forall_mem_Ω_iff 𝔟.hr hYW
      (fun j _ hx ↦ hρ.mem_chainOuterSeq_Ω_iff_mem_chainCutSeq_Ω hL _ _ (mem_inter.1 hx).1 j)
      hmin.1.2)

/-- **A continuation of `U_{n,Λ}` is a base of the background field of the outer part on
`𝒴 ∩ W`** (Core, the remark after `def:chain-members` with `thm:support` and
`thm:background-field`): at the numbers `K'` of `thm:minimiser` from which the numbers of the
members come (`ChainHyp.isOfMinimiser`), the range `R₁` of `thm:propagators` (`PN`) and the
numbers `Kd` of `thm:background-field`, under the theorem `HasSupportBackgroundField` at these
numbers, every continuation `U` of `U_{n,Λ}` off `W⁺ ∪ 𝒵` is a base of the background field of the
outer part on the support `𝒴 ∩ W` for the averages `𝖵^Λ_𝒴`, on the polydisc `‖B‖_∞ ≤ C_dε₁`.

The support `𝒴 ∩ W` is `chainOuterInterSupport` at the support `W` of the sequence of the label
(`BoundaryParams.IsOfMinimiser.exists_support_toDomainSeq_eq_support`); the outer part fits the
numbers (`MinimiserConstants.fits_of_le`); the data `𝖵^Λ_𝒴` are regular on `𝒴 ∩ W ⊂ 𝒴 ∩ W⁺`
with `ε₁` (H1); the restriction of `U` is minimal (`isMinimal_restrict_chainOuter`, from
`thm:minimiser` for the outer part, `HU`); `W⁺` is a set
`𝒩` (`retainedBaseNeighbourhood_chainOuterSeq_supportPlus`) on which `U` has the bounds
`eq:base-setting` (`retainedBaseFieldBounds_chainOuterSeq_supportPlus`). -/
theorem isSupportBackgroundBase_chainOuter
    (H : ρ.ChainHyp 𝔟 hL hρ K' Kd K ε₁ α₀ α₁ V W₀ VΛ Vn)
    {PN : PropagatorNumbers C.L K'.R₂}
    (hS : HasSupportBackgroundField K' 𝔟.hr 𝔟.hG PN Kd)
    (HU : (hρ.chainOuterSeq hL 𝔟.M₁ 𝔟.M₁_le 𝔟.eMc_add_two_le).MinimiserUniquenessHyp 𝔟.hr
      (ℓ.chainOuterRegion P ρ.treated ∩ ℓ.support) 𝔟.hG 𝔟.a₀v 𝔟.a₁v B₃)
    (HUn : (hρ.chainNewSeq hL).MinimiserUniquenessHyp 𝔟.hr (ℓ.chainNewSupport ρ.treated) 𝔟.hG
      𝔟.a₀v 𝔟.a₁v B₃) {U : GField G C.size}
    (hU : SupportField.restrict (ℓ.chainNewSupport ρ.treated) U = hρ.chainBoxMember 𝔟 hL V VΛ) :
    (hρ.chainOuterSeq hL 𝔟.M₁ 𝔟.M₁_le 𝔟.eMc_add_two_le).IsSupportBackgroundBase 𝔟.hG
      (ℓ.chainOuterRegion P ρ.treated ∩ ℓ.support) 𝔟.a₀v (hρ.chainOuterAverages 𝔟 hL V VΛ) U
      (Kd.Cd * ε₁) Kd.B₆ := by
  have h𝔟 := H.isOfMinimiser
  have hM₁ := h𝔟.M₁_eq
  have ha₀ := h𝔟.a₀v_eq
  have hRM := h𝔟.R₂_mul_M₁_le
  have he₁ := h𝔟.eM₁_le_eM
  obtain ⟨W, hW⟩ := h𝔟.exists_support_toDomainSeq_eq_support ℓ
  -- the support `𝒴 ∩ W` of the outer part
  set Y := hρ.chainOuterInterSupport hL 𝔟.M₁_le 𝔟.eMc_add_two_le (hM₁ ▸ K'.M₁_pos) he₁ hRM W
  have hYs : Y.sites = ℓ.chainOuterRegion P ρ.treated ∩ ℓ.support := by
    rw [← hW]
    rfl
  have hreg : IsRegularData 𝔟.hr (hρ.chainOuterSeq hL 𝔟.M₁ 𝔟.M₁_le 𝔟.eMc_add_two_le) Y.sites
      (hρ.chainOuterAverages 𝔟 hL V VΛ) ε₁ := by
    rw [hYs]
    exact H.isRegularData_chainOuterAverages.mono_set
      (inter_subset_inter subset_rfl ℓ.support_subset_supportPlus)
  have hmin : IsMinimal 𝔟.hr (hρ.chainOuterSeq hL 𝔟.M₁ 𝔟.M₁_le 𝔟.eMc_add_two_le) Y.sites 𝔟.hG
      K'.a₀v (hρ.chainOuterAverages 𝔟 hL V VΛ) (SupportField.restrict Y.sites U) := by
    rw [hYs, ← ha₀]
    exact H.isMinimal_restrict_chainOuter HU HUn hU
  have h𝒩 :=
    hρ.retainedBaseNeighbourhood_chainOuterSeq_supportPlus hL 𝔟.M₁_le 𝔟.eMc_add_two_le PN
      h𝔟.L_mul_R₂_mul_M₁_le
  rw [← hYs] at h𝒩
  have hb := H.retainedBaseFieldBounds_chainOuterSeq_supportPlus HUn hU
  rw [ha₀] at hb
  rw [← hYs, ha₀]
  exact hS.isSupportBackgroundBase (K'.fits_of_le rfl 𝔟.heMc hRM (by norm_num) le_rfl _)
    h𝔟.L_mul_R₂_mul_M₁_le le_rfl Y H.ε₁_pos.le (h𝔟.a₁v_eq ▸ H.Cd'_mul_le) hreg hmin h𝒩 hb

end ChainHyp

end RChoice

end Label

end WilsonLoop

end CoreLean
