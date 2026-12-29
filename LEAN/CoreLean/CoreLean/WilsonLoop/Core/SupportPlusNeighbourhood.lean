module

public import CoreLean.WilsonLoop.Core.SupportRestriction
public import CoreLean.WilsonLoop.Core.BaseNeighbourhoodSites
public import CoreLean.WilsonLoop.Core.ChainSupports
public import CoreLean.WilsonLoop.Core.EnlargeSitesDistance
public import CoreLean.WilsonLoop.Core.PropagatorNumbers

/-!
# The support `W⁺` of a label is a set `𝒩` for the operators on `W`

The operators of a support `W` at a base `U₀` read the base in a neighbourhood of `W`, a set `𝒩` as
in `lem:plaquette-fields` (Core, `Continuum Limit Drafts/BALABAN_CORE.tex`;
`WalkLocal.RetainedBaseNeighbourhood`).  In the chain the bases are given on the support `W⁺` of the
label (`def:density`(i), the remark after `def:chain-members`).  This file proves that `W⁺` is such
a set, for every sequence of domains whose first domain lies in that of the label and every support
in `W`.

## Main statements

* `Label.mem_supportPlus_of_mem_support_of_dinf_le`: `W⁺` contains the sites within `M a₁` of `W`.
* `Label.retainedBaseNeighbourhood_supportPlus`: `W⁺` is a set `𝒩`.  The sequence may be that of the
  label itself (`Label.toDomainSeq`), or one with smaller domains.

## References

* Core, `lem:plaquette-fields`, `thm:support`, `def:density`(i), `def:chain-members`.
-/

@[expose] public section

open Finset

noncomputable section

namespace CoreLean

namespace WilsonLoop

namespace Label

variable {C : CubeSystem} {n : ℕ} (ℓ : Label C n)

/-- **`W⁺` contains the sites within `M a₁` of `W`** (Core, `def:density`(i): `W⁺ = W^∼`, formed
with the cubes of `π₁`, of the side `M a₁`). -/
theorem mem_supportPlus_of_mem_support_of_dinf_le {x y : Site C.size} (hy : y ∈ ℓ.support)
    (hxy : Blocks.dinf x y ≤ C.M * C.L) : x ∈ ℓ.supportPlus := by
  rcases Nat.eq_zero_or_pos n with h0 | hn
  · rw [ℓ.supportPlus_of_ord_eq_zero h0]
    exact mem_univ x
  replace hn : 1 ≤ n := hn
  set g := C.pi 1 (hn.trans ℓ.ord_le)
  have hWplus : ℓ.supportPlus = g.enlargeSites 1 ℓ.support := by
    rw [ℓ.support_of_one_le hn, g.enlargeSites_unionSites, ℓ.supportPlus_of_one_le hn]
    rfl
  rw [hWplus]
  refine g.siteNbhd_subset_enlargeSites 1 _ (mem_siteNbhd.2 ⟨y, hy, hxy.trans_eq ?_⟩)
  rw [C.pi_side, pow_one, mul_one]

/-- **`W⁺` is a set `𝒩` as in `lem:plaquette-fields` for the supports in `W`** (Core, the remark
after `def:chain-members`), for a sequence of domains `D` with the block size `L^e ≤ M` and
`Ω₁(D) ⊆ Ω₁`, if `L R₂ M₁ ≤ L^e` for the numbers of the propagators: the neighbourhoods have the
width `(20 + 5R₁)M₁ a_j`, those of the points of `Ω₂(D)` stay in `Ω₁` by the separation of the
domains, and the others are within `M a₁` of `W`. -/
theorem retainedBaseNeighbourhood_supportPlus {e : ℕ} {he : e ≤ C.mT} (heM : e ≤ C.eM)
    (D : DomainSeq C.toScales e he 27) (hD : 1 ≤ n → D.Ω 1 ⊆ ℓ.Ω 1) {eM₁ R₂ : ℕ}
    (PN : PropagatorNumbers C.L R₂) (hMc : C.L * R₂ * C.L ^ eM₁ ≤ C.L ^ e)
    {W : Finset (Site C.size)} (hW : W ⊆ ℓ.support) :
    WalkLocal.RetainedBaseNeighbourhood D.toSeqDom eM₁ PN.R₁ (C.toTorus W)
      (Site.cast D.size_eq_N0 '' (ℓ.supportPlus : Set (Site C.size))) := by
  refine D.retainedBaseNeighbourhood_of_dinf fun j hj y hy _ ⟨v, hv, hvy⟩ x hx ↦ ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [ℓ.supportPlus_of_ord_eq_zero rfl]
    exact mem_univ x
  replace hn : 1 ≤ n := hn
  have hΩ₁ : D.Ω 1 ⊆ ℓ.support := (hD hn).trans (ℓ.Ω_one_subset_support hn)
  have hL₀ : 0 < C.L := C.L_pos
  have hkey : (20 + 5 * PN.R₁) * C.L ^ eM₁ * C.L ≤ C.L ^ e := by
    have h₁ := PN.twenty_add_five_mul_le_R₂ hL₀
    calc (20 + 5 * PN.R₁) * C.L ^ eM₁ * C.L = C.L * (20 + 5 * PN.R₁) * C.L ^ eM₁ := by ring
      _ ≤ C.L * R₂ * C.L ^ eM₁ := by gcongr
      _ ≤ _ := hMc
  have hMcM : C.L ^ e ≤ C.M := Nat.pow_le_pow_right hL₀ heM
  have h28 := PN.twenty_add_five_mul_le_R₂ hL₀
  rcases j with _ | _ | j
  · refine ℓ.mem_supportPlus_of_mem_support_of_dinf_le (hW hv) ?_
    have h₁ := Blocks.dinf_triangle x y v
    have h₂ := Blocks.dinf_comm y v
    have : (20 + 5 * PN.R₁) * C.L ^ eM₁ + 5 ≤ C.M * C.L := by
      have h1 : 1 ≤ C.L ^ eM₁ := Nat.one_le_pow _ _ hL₀
      have h2 : 1 < C.L := C.one_lt_L
      nlinarith
    simp only [pow_zero, mul_one] at hx
    omega
  · refine ℓ.mem_supportPlus_of_mem_support_of_dinf_le (hΩ₁ hy) (hx.trans ?_)
    rw [zero_add, pow_one]
    nlinarith
  · refine ℓ.support_subset_supportPlus (hΩ₁ (D.Ω_anti (by omega : 1 ≤ j + 1) ?_))
    by_contra hxΩ
    have hsep := D.sep (j + 1) (by omega) (by omega) x (mem_compl.2 hxΩ) y hy
    have : (20 + 5 * PN.R₁) * C.L ^ eM₁ * C.L ^ (j + 1 + 1) ≤ C.L ^ e * C.L ^ (j + 1) := by
      rw [pow_succ C.L (j + 1), ← mul_assoc, mul_right_comm]
      exact Nat.mul_le_mul_right _ hkey
    have := hx.trans this
    rw [mul_assoc] at hsep
    omega

end Label

end WilsonLoop

end CoreLean
