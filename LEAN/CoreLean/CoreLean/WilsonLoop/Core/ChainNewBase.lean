module

public import CoreLean.WilsonLoop.Core.StepRegionSupport
public import CoreLean.WilsonLoop.Core.BaseNeighbourhoodSites
public import CoreLean.WilsonLoop.Core.ChainHypotheses
public import CoreLean.WilsonLoop.Core.ChainSupports
public import CoreLean.WilsonLoop.Core.EnlargeSitesDistance
public import CoreLean.WilsonLoop.Core.HistoryRegular
public import CoreLean.WilsonLoop.Core.LabelBackgroundLocality
public import CoreLean.WilsonLoop.Core.RegularFieldsRestrict
public import CoreLean.WilsonLoop.Core.SupportBackgroundBase
public import CoreLean.WilsonLoop.Core.SupportComparisonCritical
public import CoreLean.WilsonLoop.Core.SupportMovedMinimiser

/-!
# The base of the identity (ii) of the chain — `prop:chain-identities`(ii) on `W ∪ 𝒵`

The identity (ii) of `prop:chain-identities` expresses `U_{n,Λ}` through the function `𝓗_n` of the
new sequence at the pair of `U_n`: "By (H1), `thm:background-field` applies to the new sequence
with `V₀ ≔ 𝖵^n` and the base `U_n`".  The Core gives `U_n` on `W⁺ ∪ 𝒵` and no set `𝒩` as in
`lem:base-setting` for that Dirichlet domain; `thm:support` closes with the convention that
`thm:background-field` "holds also without a continuation, with the operators … taken with the
Dirichlet domain `W°`, the inner domain of `W`, at the gauge field `U₀` on `W`, for the functions
`B` which vanish on the bonds of the layers that are not bonds of `W°`", in the form of
`lem:support-moved-minimiser`.  The field `B = -B_Λ` of (ii) is supported on the bonds of
`T^{(n)}` with an end in `Λ_𝒳 ⊂ 𝒵`, whose neighbourhood lies in `𝒵 ∪ Λ_n`.

Here (ii) is formed with the Dirichlet domain `W ∪ 𝒵` (a support of the new sequence,
`Label.AreSmallOld.chainNewUnionSupport`) and the set `𝒩 = W⁺ ∪ 𝒵`, on which `U_n` is given, as
(i) is with the Dirichlet domain `𝒴 ∩ W` and `𝒩 = W⁺`.  `thm:background-field` on the support
(`HasSupportBackgroundField`, proved in the regime of `thm:minimiser` by
`MinimiserConstants.eventually_hasSupportBackgroundField`) then applies once

* the new sequence fits the numbers of `thm:minimiser`, with the block size `M ≥ M_c` and the
  separation `27`;
* `W⁺ ∪ 𝒵` is a set `𝒩` for the Dirichlet domain `W ∪ 𝒵`;
* the continuation has the bounds `eq:base-setting` on `W⁺ ∪ 𝒵` (`U_n ∈ 𝔘_{W⁺ ∪ 𝒵}(a^v_0)`);
* the restriction of `U_n` to `W ∪ 𝒵` is minimal for `𝖵^n` (`prop:comparison`(i) for the new
  sequence and the supports `W ∪ 𝒵 ⊂ W⁺ ∪ 𝒵`, `lem:support`).

## Main statements

* `CoreLean.WilsonLoop.Label.AreSmallOld.hasCollar_chainNewSupport`: `W⁺ ∪ 𝒵` has the collar of
  `def:support` for the new sequence, with no condition on the numbers.
* `CoreLean.WilsonLoop.Label.AreSmallOld.retainedBaseNeighbourhood_chainNewSeq_chainNewSupport`:
  `W⁺ ∪ 𝒵` is a set `𝒩` for the new sequence with the Dirichlet domain `W ∪ 𝒵`.
* `CoreLean.WilsonLoop.Label.RChoice.ChainHyp.hasCollar_chainNewUnion`: `W ∪ 𝒵` has the collar of
  `def:support` for the new sequence.
* `CoreLean.WilsonLoop.Label.RChoice.ChainHyp.retainedBaseFieldBounds_chainNewSeq_chainNewSupport`:
  the bounds `eq:base-setting` of a continuation of `U_n` on `W⁺ ∪ 𝒵`.
* `CoreLean.WilsonLoop.Label.RChoice.ChainHyp.isMinimal_restrict_chainNew`,
  `ChainHyp.isMinimal_restrict_chainBoxMember`: the restrictions of `U_n` and `U_{n,Λ}` to `W ∪ 𝒵`
  are minimal for `𝖵^n` and `𝖵^Λ`.
* `CoreLean.WilsonLoop.Label.RChoice.ChainHyp.isSupportBackgroundBase_chainNew`: a continuation of
  `U_n` is a base of the background field of the new sequence on `W ∪ 𝒵`.

## References

* Core, `prop:chain-identities`(ii) and its proof, `def:chain-members`, `thm:support` and the
  convention at its end, `lem:support-moved-minimiser`, `lem:base-setting`, `eq:base-setting`,
  `prop:comparison`(i), `lem:support`, `eq:separation`.
-/

@[expose] public section

open Finset

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ} {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : OperationParams}
  {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)}

namespace Label

namespace AreSmallOld

variable (h𝒳 : ℓ.AreSmallOld P 𝒳) (hL : 28 ≤ C.L)
include h𝒳

/-- **`W⁺ ∪ 𝒵` has the collar of `def:support` for the new sequence** (Core, `def:chain-members`,
`def:support`), with no condition on the numbers: `Ω^n_1 ⊆ Ω_1 ∪ 𝒵`, the sites near `Ω_1` lie in
`W⁺` (`hasCollar_supportPlus`), and those near `𝒵` in `𝒵` or in `Λ_n ⊆ Ω_1`. -/
theorem hasCollar_chainNewSupport : (h𝒳.chainNewSeq hL).HasCollar (ℓ.chainNewSupport 𝒳) := by
  intro x y hy hxy
  rcases mem_union.1 (h𝒳.chainNewSeq_Ω_one_subset hL hy) with h | h
  · exact mem_union_left _ (ℓ.hasCollar_supportPlus x y h hxy)
  · have hM : 2 ≤ C.M := by
      have h : C.L ^ 1 ≤ C.M := Nat.pow_le_pow_right C.L_pos (by have := C.eM₂_add_two_le; omega)
      rw [pow_one] at h
      omega
    obtain ⟨X, hX, -⟩ := mem_treatedRegion.1 h
    have hn : 1 ≤ n := Nat.one_le_of_lt (h𝒳 X hX).oldOrder_lt
    rcases h𝒳.mem_treatedRegion_or_mem_Λ_of_le h (hxy.trans (Nat.mul_le_mul_right _ hM))
      with h' | h'
    · exact mem_union_right _ h'
    · exact mem_union_left _ (ℓ.support_subset_supportPlus
        (ℓ.Ω_one_subset_support hn (ℓ.toDomainSeq.Ω_anti hn (ℓ.Λ_subset_Ω n h'))))

/-- **`W⁺ ∪ 𝒵` is a set `𝒩` as in `lem:base-setting` for the new sequence with the Dirichlet domain
`W ∪ 𝒵`** (Core, `prop:chain-identities`(ii) with `thm:support`), for the numbers `M₁ = L^{eM₁}`,
`R₂` and the range `R₁` of `thm:propagators` with `L(20 + 5R₁) + 6 ≤ R₂` (`PropagatorNumbers`),
under `L R₂ M₁ ≤ M`: for a point `y` of the layer `j` of the new sequence within `4a₀` of
`W ∪ 𝒵`, every site within `(20 + 5R₁)M₁a_j` of `y` lies in `W⁺ ∪ 𝒵`.

The proof is that of `retainedBaseNeighbourhood_chainOuterSeq_supportPlus`, with the sites near
`𝒵`, which lie in `𝒵` or in `Λ_n ⊂ W⁺` (`mem_treatedRegion_or_mem_Λ_of_le`).  At the order `0`,
`W⁺ = 𝕋`.  For `j = 0` the site is within `(20 + 5R₁)M₁a₀ + 5a₀ ≤ M a₁` of `W` or of `𝒵`; for
`j = 1`, `y ∈ Ω^n_1 ⊂ Ω_1 ∪ 𝒵` and the site is within `M a₁` of `y`; for `j ≥ 2` the site lies in
`Ω^n_{j-1} ⊂ Ω^n_1 ⊂ Ω_1 ∪ 𝒵` by the separation `27` of the new sequence (`eq:separation`). -/
theorem retainedBaseNeighbourhood_chainNewSeq_chainNewSupport {eM₁ R₂ : ℕ}
    (PN : PropagatorNumbers C.L R₂) (hM : C.L * R₂ * C.L ^ eM₁ ≤ C.M) :
    WalkLocal.RetainedBaseNeighbourhood (h𝒳.chainNewSeq hL).toSeqDom eM₁ PN.R₁
      (C.toTorus (ℓ.support ∪ ℓ.treatedRegion 𝒳))
      (Site.cast (h𝒳.chainNewSeq hL).size_eq_N0 ''
        (ℓ.chainNewSupport 𝒳 : Set (Site C.size))) := by
  refine (h𝒳.chainNewSeq hL).retainedBaseNeighbourhood_of_dinf
    fun j hj y hy _ ⟨v, hv, hvy⟩ x hx ↦ ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [chainNewSupport, ℓ.supportPlus_of_ord_eq_zero rfl]
    exact mem_union_left _ (mem_univ x)
  replace hn : 1 ≤ n := hn
  set g := C.pi 1 (hn.trans ℓ.ord_le)
  -- `W⁺ = W^∼`, the union of `W` and of the cubes of `π₁` which touch it, of the side `M L`
  have hWplus : ℓ.supportPlus = g.enlargeSites 1 ℓ.support := by
    rw [ℓ.support_of_one_le hn, g.enlargeSites_unionSites, ℓ.supportPlus_of_one_le hn]
    rfl
  have hside : g.side = C.M * C.L := by rw [C.pi_side, pow_one]
  -- the sites within `M a₁` of `W` or of `𝒵` lie in `W⁺ ∪ 𝒵`
  have hW : ∀ {x y : Site C.size}, y ∈ ℓ.support → Blocks.dinf x y ≤ C.M * C.L →
      x ∈ ℓ.chainNewSupport 𝒳 := fun hy hxy ↦ mem_union_left _ (hWplus ▸
    g.siteNbhd_subset_enlargeSites 1 _ (mem_siteNbhd.2 ⟨_, hy, by rw [hside, mul_one]; exact hxy⟩))
  have hZ : ∀ {x y : Site C.size}, y ∈ ℓ.treatedRegion 𝒳 → Blocks.dinf x y ≤ C.M * C.L →
      x ∈ ℓ.chainNewSupport 𝒳 := fun hy hxy ↦
    (h𝒳.mem_treatedRegion_or_mem_Λ_of_le hy hxy).elim (mem_union_right _)
      fun h ↦ mem_union_left _ (ℓ.Λ_subset_supportPlus h)
  -- the numbers: `(20 + 5R₁) M₁ L ≤ M`
  have hL₀ : 0 < C.L := C.L_pos
  have hkey : (20 + 5 * PN.R₁) * C.L ^ eM₁ * C.L ≤ C.M := by
    have h₁ := PN.twenty_add_five_mul_le_R₂ hL₀
    calc (20 + 5 * PN.R₁) * C.L ^ eM₁ * C.L = C.L * (20 + 5 * PN.R₁) * C.L ^ eM₁ := by ring
      _ ≤ C.L * R₂ * C.L ^ eM₁ := by gcongr
      _ ≤ _ := hM
  rcases j with _ | _ | j
  · -- `j = 0`: the site is within `(20 + 5R₁)M₁ + 5 ≤ M L` of `v ∈ W ∪ 𝒵`
    have hd : Blocks.dinf x v ≤ C.M * C.L := by
      have h₁ := Blocks.dinf_triangle x y v
      have h₂ := Blocks.dinf_comm y v
      have : (20 + 5 * PN.R₁) * C.L ^ eM₁ + 5 ≤ C.M * C.L := by
        have : 1 ≤ C.L ^ eM₁ := Nat.one_le_pow _ _ hL₀
        nlinarith
      simp only [pow_zero, mul_one] at hx
      omega
    rcases mem_union.1 hv with hv | hv
    · exact hW hv hd
    · exact hZ hv hd
  · -- `j = 1`: `y ∈ Ω^n_1 ⊆ Ω₁ ∪ 𝒵`, and the site is within `M ≤ M L` of it
    have hd : Blocks.dinf x y ≤ C.M * C.L := by
      rw [pow_one] at hx
      exact hx.trans (hkey.trans (Nat.le_mul_of_pos_right _ hL₀))
    rcases mem_union.1 (h𝒳.chainNewSeq_Ω_one_subset hL hy) with hy | hy
    · exact hW (ℓ.Ω_one_subset_support hn hy) hd
    · exact hZ hy hd
  · -- `j ≥ 2`: `x ∈ Ω^n_{j-1} ⊆ Ω^n_1 ⊆ Ω₁ ∪ 𝒵` by the separation of the new sequence
    have hx₁ : x ∈ (h𝒳.chainNewSeq hL).Ω 1 := by
      refine (h𝒳.chainNewSeq hL).Ω_anti (by omega : 1 ≤ j + 1) ?_
      by_contra hxΩ
      have hsep := (h𝒳.chainNewSeq hL).sep (j + 1) (by omega) (by omega) x
        (mem_compl.2 hxΩ) y hy
      have : (20 + 5 * PN.R₁) * C.L ^ eM₁ * C.L ^ (j + 1 + 1) ≤ C.M * C.L ^ (j + 1) := by
        rw [pow_succ C.L (j + 1), ← mul_assoc, mul_right_comm]
        exact Nat.mul_le_mul_right _ hkey
      have := hx.trans this
      rw [show C.M = C.L ^ C.eM from rfl] at this
      rw [mul_assoc] at hsep
      omega
    rcases mem_union.1 (h𝒳.chainNewSeq_Ω_one_subset hL hx₁) with h | h
    · exact mem_union_left _ (ℓ.support_subset_supportPlus (ℓ.Ω_one_subset_support hn h))
    · exact mem_union_right _ h

end AreSmallOld

/-! ### The base of (ii) -/

variable {G : GaugeGroup N} [CompactSpace G.carrier] {𝔟 : BoundaryParams C G} {hL : 28 ≤ C.L}

namespace RChoice

variable [NeZero N] {ρ : ℓ.RChoice} {hρ : ρ.TreatsSmallOld P}
  {K' : MinimiserConstants G 𝔟.r C.L} {Kd : BackgroundFieldNumbers}
  {K : CriticalExpansionNumbers} {ε₁ α₀ α₁ : ℝ} {V W₀ : Data G C.toScales}
  {VΛ Vn : GField G (C.cellNum n)} {B₃ : ℝ}

namespace ChainHyp

/-- **`W ∪ 𝒵` has the collar of `def:support` for the new sequence**: it is the support
`chainNewUnionSupport` at the support `W` of the sequence of the label
(`BoundaryParams.IsOfMinimiser.exists_support_toDomainSeq_eq_support`), with `R₂ M₁ ≥ 2`. -/
theorem hasCollar_chainNewUnion (H : ρ.ChainHyp 𝔟 hL hρ K' Kd K ε₁ α₀ α₁ V W₀ VΛ Vn) :
    (hρ.chainNewSeq hL).HasCollar (ℓ.support ∪ ℓ.treatedRegion ρ.treated) := by
  have h𝔟 := H.isOfMinimiser
  obtain ⟨W, hW⟩ := h𝔟.exists_support_toDomainSeq_eq_support ℓ
  have hc : (hρ.chainNewSeq hL).HasCollar (W.sites ∪ ℓ.treatedRegion ρ.treated) :=
    (hρ.chainNewUnionSupport hL h𝔟.eM₁_le_eM
      (h𝔟.R₂_mul_M₁_le.trans (Nat.pow_le_pow_right C.L_pos 𝔟.eMc_le_eM)) W).hasCollar
      K'.two_le_R₂_mul_M₁
  rwa [hW] at hc

/-- **`W⁺ ∪ 𝒵` has the collar of `def:support` for the new sequence**, whatever the hypotheses of
the chain: use `Label.AreSmallOld.hasCollar_chainNewSupport`. -/
@[deprecated Label.AreSmallOld.hasCollar_chainNewSupport +typeChanged (since := "2026-12-26")]
theorem hasCollar_chainNewSupport (_ : ρ.ChainHyp 𝔟 hL hρ K' Kd K ε₁ α₀ α₁ V W₀ VΛ Vn) :
    (hρ.chainNewSeq hL).HasCollar (ℓ.chainNewSupport ρ.treated) :=
  hρ.hasCollar_chainNewSupport hL

/-- **A continuation of `U_n` has the bounds `eq:base-setting` on `W⁺ ∪ 𝒵`** (Core, `thm:support`
for the new sequence): `U_n` lies in `𝔘_{W⁺ ∪ 𝒵}(a^v_0)` (`isMinimal_chainNewMember`); these are
upstream's bounds (`retainedBaseFieldBounds_iff_restrict_mem_regularFields`). -/
theorem retainedBaseFieldBounds_chainNewSeq_chainNewSupport
    (H : ρ.ChainHyp 𝔟 hL hρ K' Kd K ε₁ α₀ α₁ V W₀ VΛ Vn)
    (HUn : (hρ.chainNewSeq hL).MinimiserUniquenessHyp 𝔟.hr (ℓ.chainNewSupport ρ.treated) 𝔟.hG
      𝔟.a₀v 𝔟.a₁v B₃) {U : GField G C.size}
    (hU : SupportField.restrict (ℓ.chainNewSupport ρ.treated) U = ρ.chainNewMember 𝔟 hL hρ V Vn) :
    WalkLocal.RetainedBaseFieldBounds 𝔟.hG
      (Site.cast (hρ.chainNewSeq hL).size_eq_N0 ''
        (ℓ.chainNewSupport ρ.treated : Set (Site C.size)))
      (U.toConfig.cast (hρ.chainNewSeq hL).size_eq_N0) 𝔟.a₀v := by
  rw [retainedBaseFieldBounds_iff_restrict_mem_regularFields HUn.a₀v_nonneg, hU]
  exact (H.isMinimal_chainNewMember HUn).1.1

/-- **The restriction of `U_n` to `W ∪ 𝒵` is minimal for `𝖵^n`** (Core, `prop:comparison`(i) for
the new sequence and the supports `W ∪ 𝒵 ⊂ W⁺ ∪ 𝒵`, and `lem:support`): `U_n` is minimal, hence
critical, on `W⁺ ∪ 𝒵` (`isMinimal_chainNewMember`, `thm:minimiser`(ii) and (i′): `HUn`); its
restriction to `W ∪ 𝒵`, which contains the blocks of the bonds of the layers which it reads, has
the data `𝖵^n` (`DomainSeq.ContainsLayerBlocks.restrict_extend_mem_fieldsWithData`) and is critical
(`IsCritical.restrict_of_Ω_subset`), hence minimal by `thm:minimiser`(ii) on `W ∪ 𝒵` (`HU`), the
data being regular there with `ε₁ ≤ a^v_1` (H1).  The restriction does not read the continuation
`U` off `W⁺ ∪ 𝒵`. -/
theorem isMinimal_restrict_chainNew (H : ρ.ChainHyp 𝔟 hL hρ K' Kd K ε₁ α₀ α₁ V W₀ VΛ Vn)
    (HU : (hρ.chainNewSeq hL).MinimiserUniquenessHyp 𝔟.hr
      (ℓ.support ∪ ℓ.treatedRegion ρ.treated) 𝔟.hG 𝔟.a₀v 𝔟.a₁v B₃)
    (HUn : (hρ.chainNewSeq hL).MinimiserUniquenessHyp 𝔟.hr (ℓ.chainNewSupport ρ.treated) 𝔟.hG
      𝔟.a₀v 𝔟.a₁v B₃) {U : GField G C.size}
    (hU : SupportField.restrict (ℓ.chainNewSupport ρ.treated) U = ρ.chainNewMember 𝔟 hL hρ V Vn) :
    IsMinimal 𝔟.hr (hρ.chainNewSeq hL) (ℓ.support ∪ ℓ.treatedRegion ρ.treated) 𝔟.hG 𝔟.a₀v
      (ρ.newData V Vn)
      (SupportField.restrict (ℓ.support ∪ ℓ.treatedRegion ρ.treated) U) := by
  have hYW : ℓ.support ∪ ℓ.treatedRegion ρ.treated ⊆ ℓ.chainNewSupport ρ.treated :=
    union_subset_union_left ℓ.support_subset_supportPlus
  rw [SupportField.restrict_congr_of_subset hYW
    (V' := (ρ.chainNewMember 𝔟 hL hρ V Vn).extend (ρ.newData V Vn).background)
    (hU.trans (SupportField.restrict_extend _ _).symm)]
  exact HUn.minimalOrbit.isMinimal_restrict_extend HU.minimalOrbit.criticalOrbit HUn.two_mul_L_le
    (hρ.hasCollar_chainNewSupport hL) H.hasCollar_chainNewUnion hYW HU.containsLayerBlocks
    H.ε₁_pos.le H.ε₁_le_a₁v H.isRegularData_new (H.isMinimal_chainNewMember HUn)

/-- **The restriction of `U_{n,Λ}` to `W ∪ 𝒵` is minimal for `𝖵^Λ`** (Core, `lem:support` for the
new sequence and the supports `W ∪ 𝒵 ⊂ W⁺ ∪ 𝒵`, as in `isMinimal_restrict_chainNew`):
`U_{n,Λ}` is minimal on `W⁺ ∪ 𝒵` (`isMinimal_chainBoxMember`, `HUn`), and its restriction to
`W ∪ 𝒵`, continued by the datum, is minimal by `thm:minimiser`(ii) on `W ∪ 𝒵` (`HU`), the data
`𝖵^Λ` being regular there with `ε₁ ≤ a^v_1` (H1). -/
theorem isMinimal_restrict_chainBoxMember (H : ρ.ChainHyp 𝔟 hL hρ K' Kd K ε₁ α₀ α₁ V W₀ VΛ Vn)
    (HU : (hρ.chainNewSeq hL).MinimiserUniquenessHyp 𝔟.hr
      (ℓ.support ∪ ℓ.treatedRegion ρ.treated) 𝔟.hG 𝔟.a₀v 𝔟.a₁v B₃)
    (HUn : (hρ.chainNewSeq hL).MinimiserUniquenessHyp 𝔟.hr (ℓ.chainNewSupport ρ.treated) 𝔟.hG
      𝔟.a₀v 𝔟.a₁v B₃) :
    IsMinimal 𝔟.hr (hρ.chainNewSeq hL) (ℓ.support ∪ ℓ.treatedRegion ρ.treated) 𝔟.hG 𝔟.a₀v
      (ℓ.chainBoxData P ρ.treated V VΛ)
      (SupportField.restrict (ℓ.support ∪ ℓ.treatedRegion ρ.treated)
        ((hρ.chainBoxMember 𝔟 hL V VΛ).extend (ℓ.chainBoxData P ρ.treated V VΛ).background)) :=
  HUn.minimalOrbit.isMinimal_restrict_extend HU.minimalOrbit.criticalOrbit HUn.two_mul_L_le
    (hρ.hasCollar_chainNewSupport hL) H.hasCollar_chainNewUnion
    (union_subset_union_left ℓ.support_subset_supportPlus) HU.containsLayerBlocks H.ε₁_pos.le
    H.ε₁_le_a₁v H.isRegularData_box (H.isMinimal_chainBoxMember HUn)

/-- **A continuation of `U_n` is a base of the background field of the new sequence on `W ∪ 𝒵`**
(Core, the proof of `prop:chain-identities`(ii), "`thm:background-field` applies to the new
sequence with `V₀ ≔ 𝖵^n` and the base `U_n`", with `thm:support`): at the numbers `K'` of
`thm:minimiser` from which the numbers of the members come (`ChainHyp.isOfMinimiser`), the range
`R₁` of `thm:propagators` (`PN`) and the numbers `Kd` of `thm:background-field`, under
`HasSupportBackgroundField` at these numbers, every continuation `U` of `U_n` off `W⁺ ∪ 𝒵` is a
base of the background field of the new sequence on the support `W ∪ 𝒵` for the data `𝖵^n`, on the
polydisc `‖B‖_∞ ≤ C_dε₁`.

The support `W ∪ 𝒵` is `chainNewUnionSupport`; the new sequence fits the numbers
(`MinimiserConstants.fits_of_le`, with the block size `M ≥ M_c`); `𝖵^n` is regular on
`W ∪ 𝒵 ⊂ W⁺ ∪ 𝒵` with `ε₁` (H1); the restriction of `U` is minimal (`isMinimal_restrict_chainNew`);
`W⁺ ∪ 𝒵` is a set `𝒩` (`retainedBaseNeighbourhood_chainNewSeq_chainNewSupport`) on which `U` has
the bounds `eq:base-setting` (`retainedBaseFieldBounds_chainNewSeq_chainNewSupport`). -/
theorem isSupportBackgroundBase_chainNew
    (H : ρ.ChainHyp 𝔟 hL hρ K' Kd K ε₁ α₀ α₁ V W₀ VΛ Vn)
    {PN : PropagatorNumbers C.L K'.R₂}
    (hS : HasSupportBackgroundField K' 𝔟.hr 𝔟.hG PN Kd)
    (HU : (hρ.chainNewSeq hL).MinimiserUniquenessHyp 𝔟.hr
      (ℓ.support ∪ ℓ.treatedRegion ρ.treated) 𝔟.hG 𝔟.a₀v 𝔟.a₁v B₃)
    (HUn : (hρ.chainNewSeq hL).MinimiserUniquenessHyp 𝔟.hr (ℓ.chainNewSupport ρ.treated) 𝔟.hG
      𝔟.a₀v 𝔟.a₁v B₃) {U : GField G C.size}
    (hU : SupportField.restrict (ℓ.chainNewSupport ρ.treated) U = ρ.chainNewMember 𝔟 hL hρ V Vn) :
    (hρ.chainNewSeq hL).IsSupportBackgroundBase 𝔟.hG (ℓ.support ∪ ℓ.treatedRegion ρ.treated)
      𝔟.a₀v (ρ.newData V Vn) U (Kd.Cd * ε₁) Kd.B₆ := by
  have h𝔟 := H.isOfMinimiser
  have ha₀ := h𝔟.a₀v_eq
  have hMcM : C.L ^ 𝔟.eMc ≤ C.M := Nat.pow_le_pow_right C.L_pos 𝔟.eMc_le_eM
  have hM : C.L * K'.R₂ * K'.M₁ ≤ C.L ^ C.eM := h𝔟.L_mul_R₂_mul_M₁_le.trans hMcM
  obtain ⟨W, hW⟩ := h𝔟.exists_support_toDomainSeq_eq_support ℓ
  -- the support `W ∪ 𝒵` of the new sequence
  set Y := hρ.chainNewUnionSupport hL h𝔟.eM₁_le_eM (h𝔟.R₂_mul_M₁_le.trans hMcM) W
  have hYs : Y.sites = ℓ.support ∪ ℓ.treatedRegion ρ.treated := by
    rw [← hW]
    rfl
  have hreg : IsRegularData 𝔟.hr (hρ.chainNewSeq hL) Y.sites (ρ.newData V Vn) ε₁ := by
    rw [hYs]
    exact H.isRegularData_new.mono_set (union_subset_union_left ℓ.support_subset_supportPlus)
  have hmin : IsMinimal 𝔟.hr (hρ.chainNewSeq hL) Y.sites 𝔟.hG K'.a₀v (ρ.newData V Vn)
      (SupportField.restrict Y.sites U) := by
    rw [hYs, ← ha₀]
    exact H.isMinimal_restrict_chainNew HU HUn hU
  have h𝒩 := hρ.retainedBaseNeighbourhood_chainNewSeq_chainNewSupport hL PN hM
  rw [← hYs] at h𝒩
  have hb := H.retainedBaseFieldBounds_chainNewSeq_chainNewSupport HUn hU
  rw [ha₀] at hb
  rw [← hYs, ha₀]
  exact hS.isSupportBackgroundBase (K'.fits_of_le rfl 𝔟.heMc h𝔟.R₂_mul_M₁_le (by norm_num)
    𝔟.eMc_le_eM _) hM (by norm_num) Y H.ε₁_pos.le (h𝔟.a₁v_eq ▸ H.Cd'_mul_le) hreg hmin h𝒩 hb

end ChainHyp

end RChoice

end Label

end WilsonLoop

end CoreLean
