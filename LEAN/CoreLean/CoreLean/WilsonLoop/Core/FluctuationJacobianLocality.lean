module

public import CoreLean.WilsonLoop.Core.FluctuationJacobian
public import CoreLean.WilsonLoop.Core.MovedFieldBlocks

/-!
# The Jacobian of the coordinates of the fluctuation reads the reference field on the blocks only

The coordinates `Ψ(W, B̃) = e^{iB'_W(B̃)} V^ref_W` of the fluctuation (Core,
`Continuum Limit Drafts/BALABAN_CORE.tex`, `eq:fluctuation-coordinates`) read the reference field on
the blocks `B¹(c)`, `c ∈ 𝖼'`, only, that is on `𝖻' ∪ 𝖿'` (`fluctCoord_congr`).  This file shows the
same for their Jacobian `𝒥(W, B̃)` (`eq:jacobian`): each of its factors is built from the maps
`q_c`, `h_W`, `C_W` and `D̃_W` of the unit average at the bonds of `𝖼'`, which read the
configuration on these blocks only (`unitQc_congr_config`, `unitH_congr_config`,
`unitProj_congr_config`, `unitD_apply_congr_config`).

## Main statements

* `CoreLean.WilsonLoop.centralFactor_congr_config`: the factor `z` of a set of bonds reads the
  configuration on their blocks only.
* `CoreLean.WilsonLoop.linearisingDet_congr_config`: so does the determinant of the linearising
  transformation.
* `CoreLean.WilsonLoop.fluctJacobian_congr_config`, `CoreLean.WilsonLoop.fluctJacobian_congr`: the
  Jacobian reads the reference configuration on the blocks `B¹(c)`, `c ∈ 𝖼'`, only, so the
  reference field on `𝖻' ∪ 𝖿'` only.

## References

* Core, `eq:jacobian`, `eq:fluctuation-coordinates`, `def:coordinate-setting`, `def:unit-average`,
  `prop:unit-linearising`(ii).
-/

@[expose] public section

open Finset

noncomputable section

namespace CoreLean

variable {N : ℕ}

namespace WilsonLoop

variable {G : GaugeGroup N} {hG : G.LieInput} {m : ℕ} {r : ℝ} {L : ℕ} [NeZero (L * m)]
  {V V' : Config N (L * m)}

/-- **The factor `z = ∏_{c ∈ s} |det(L q_c)|⁻¹` of a set `s` of bonds reads the configuration on
the blocks `B¹(c)`, `c ∈ s`, only** (Core, `eq:step-constant`; `unitQc_congr_config`). -/
theorem centralFactor_congr_config (hL : Odd L) (hm : 2 ≤ m) {s : Finset (Fin 4 × Site m)}
    (hV : ∀ c ∈ s, ∀ σ w, blockPair L c.1 c.2 w → blockPair L c.1 c.2 (w + unit _ σ) →
      V σ w = V' σ w) :
    centralFactor hG r L V s = centralFactor hG r L V' s :=
  prod_congr rfl fun c hc ↦ by rw [unitQcLie, unitQcLie, unitQc_congr_config hL hm (hV c hc)]

variable (S : CoordinateSets L m)

/-- **The determinant `det(I - h_W ∂D̃_W/∂B (C_W B̃))` reads the reference configuration on the
blocks `B¹(c)`, `c ∈ 𝖼'`, only** (Core, `eq:jacobian`, `prop:unit-linearising`(ii)): the map
`B ↦ h_W D̃_W(B)` (`unitH_congr_config`, `unitH_congr`, `unitD_apply_congr_config`) and the point
`C_W B̃` (`unitProj_congr_config`) do. -/
theorem linearisingDet_congr_config (hL : Odd L) (hm : 2 ≤ m)
    (hV : ∀ c ∈ S.coarse, ∀ σ w, blockPair L c.1 c.2 w → blockPair L c.1 c.2 (w + unit _ σ) →
      V σ w = V' σ w)
    (B : S.starBonds → GaugeGroup.LieSpace hG) :
    linearisingDet hG r L S V B = linearisingDet hG r L S V' B := by
  have e : (fun B ↦ unitH r L V S.coarse (unitD r L V B)) =
      fun B ↦ unitH r L V' S.coarse (unitD r L V' B) := funext fun B ↦ by
    rw [unitH_congr_config hL hm hV]
    exact unitH_congr fun c hc ↦ unitD_apply_congr_config hL hm (hV c hc) B
  rw [linearisingDet, linearisingDet, e, unitProj_congr_config hL hm hV]

/-- **The Jacobian `𝒥(W, B̃)` reads the reference configuration on the blocks `B¹(c)`, `c ∈ 𝖼'`,
only** (Core, `eq:jacobian`): so do its three factors (`centralFactor_congr_config`,
`linearisedForm_congr_config`, `linearisingDet_congr_config`). -/
theorem fluctJacobian_congr_config [CompactSpace G.carrier] (hL : Odd L) (hm : 2 ≤ m)
    (hV : ∀ c ∈ S.coarse, ∀ σ w, blockPair L c.1 c.2 w → blockPair L c.1 c.2 (w + unit _ σ) →
      V σ w = V' σ w)
    (B : S.starBonds → GaugeGroup.LieSpace hG) :
    fluctJacobian hG r L S V B = fluctJacobian hG r L S V' B := by
  rw [fluctJacobian, fluctJacobian, centralFactor_congr_config hL hm hV,
    linearisingDet_congr_config S hL hm hV, linearisedField_eq_lieRestrict,
    linearisedField_eq_lieRestrict, linearisedForm_congr_config hL hm hV]

/-- **The Jacobian `𝒥(W, B̃)` reads the reference field on `𝖻' ∪ 𝖿'` only** (Core, `eq:jacobian`,
`def:coordinate-setting`): the bonds of the blocks `B¹(c)`, `c ∈ 𝖼'`, lie in `𝖻'` or in `𝖿'`
(`CoordinateSets.mem_fine_or_mem_fixedBonds`).  The counterpart of `fluctCoord_congr`. -/
theorem fluctJacobian_congr [CompactSpace G.carrier] (hL : Odd L) (hm : 2 ≤ m)
    {V V' : GField G (L * m)} (h : ∀ b ∈ S.fine, V b.1 b.2 = V' b.1 b.2)
    (h' : ∀ b ∈ S.fixedBonds, V b.1 b.2 = V' b.1 b.2)
    (B : S.starBonds → GaugeGroup.LieSpace hG) :
    fluctJacobian hG r L S V.toConfig B = fluctJacobian hG r L S V'.toConfig B :=
  fluctJacobian_congr_config S hL hm (fun _ hc σ w h₁ h₂ ↦ congrArg Subtype.val
    ((S.mem_fine_or_mem_fixedBonds hc (b := (σ, w)) ⟨h₁, h₂⟩).elim (h (σ, w)) (h' (σ, w)))) B

end WilsonLoop

end CoreLean
