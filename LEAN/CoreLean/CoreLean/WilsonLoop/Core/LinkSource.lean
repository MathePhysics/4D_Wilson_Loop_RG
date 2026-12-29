module

public import CoreLean.WilsonLoop.Core.CollarFlow

/-!
# The sum of the sources of a link, and the bounds of its field

Core (`Continuum Limit Drafts/BALABAN_CORE.tex`), before `eq:chain-sources`: for a link of a chain
with the field `𝒜` and the function `E` one writes `S(x) = n^β_𝒜(x) + e'_E(x)`, with the suprema
`eq:flow-holder-sources`, whose rate is `½δ_⋆`.  The field `𝔶` of the link is that of
`lem:collar-flow` at these data.  By the first bound of `eq:flow`, `N(𝔶; x) ≤ C_fl S(x)`, and with
the second bound of `eq:flow-closeness` this gives `eq:link-field-holder` in the form
`N(𝔶; x) + [𝔶]_β(x) ≤ (C_fl + C_fl(β)) m` for every bound `m` of `S` at the sites within `a(x)` of
`x`.

**The supremum over the sites near `x`.**  For the second and the third link the Core states
`eq:link-field-holder` with `S(x)` in the place of `m`, at all the sites of the domain, since the
values of `S` at two sites within `2a(x)` of each other are comparable.  This is so where the
weighted distance `d'` of the two sites is bounded, for instance where the spacing is the unit.
Next to the boundary of the domain the spacing is smaller than the unit, and `d'` is not bounded at
the distance `a(x)`; the bound of `lem:collar-flow` is the one with `m`.  The applications of
`lem:two-moves` take the supremum of `S` for `m`.

## Main definitions

* `LocalisedSetting.linkSource`: `S(x) = n^β_𝒜(x) + e'_E(x)`.

## Main statements

* `LocalisedSetting.unitNorm_add_unitHolder_le_linkSource`: `N(𝒜; x) + [𝒜]_β(x) ≤ S(x)`.
* `LocalisedSetting.weightedUnitNorm_add_dataNorm_le_linkSource`: `n_𝒜(x) + e_E(x) ≤ S(x)`.
* `LocalisedSetting.IsCollarFlow.unitNorm_le_linkSource`: `N(𝔶; x) ≤ C_fl S(x)`.
* `LocalisedSetting.IsCollarFlow.unitNorm_add_unitHolder_le`: `eq:link-field-holder`.

## References

* Core, `eq:flow`, `eq:flow-holder-sources`, `eq:flow-closeness`, `eq:chain-sources`,
  `eq:link-field-holder`.
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop.LocalisedSetting

open Blocks

variable {N : ℕ} {S : Scales} {e e' : ℕ} {he : e ≤ S.mT} {he' : e' ≤ S.mT} {R R' : ℕ} [NeZero R']

section Sources

variable (𝔖 : LocalisedSetting he R he' R')

/-- **The sum `S(x) = n^β_𝒜(x) + e'_E(x)` of the sources of a link** (Core, before
`eq:chain-sources`), with the suprema `eq:flow-holder-sources` of the field `𝒜` and of the function
`E` of the link, of the rate `½δ`. -/
def linkSource (δ β : ℝ) (U : Config N S.size) (A : Form1 N S.size)
    (E : LayerValues (Matrix (Fin N) (Fin N) ℂ) S) (x : Site S.size) : ℝ :=
  𝔖.holderUnitNorm δ β U A x + 𝔖.dataNorm (δ / 2) E x

variable {𝔖} {δ β : ℝ} {U : Config N S.size} {A : Form1 N S.size}
  {E : LayerValues (Matrix (Fin N) (Fin N) ℂ) S} {x : Site S.size}

/-- The weights `e^{-δd}` are at most `e^{-½δd}`. -/
private theorem exp_neg_mul_siteDist_le_half (hδ : 0 ≤ δ) (x y : Site S.size) :
    Real.exp (-δ * 𝔖.D'.siteDist x y) ≤ Real.exp (-(δ / 2) * 𝔖.D'.siteDist x y) := by
  refine Real.exp_le_exp.2 ?_
  have := mul_nonneg hδ (𝔖.D'.siteDist_nonneg x y)
  linarith

theorem holderUnitNorm_nonneg : 0 ≤ 𝔖.holderUnitNorm δ β U A x :=
  Real.sSup_nonneg <| by
    rintro _ ⟨y, -, rfl⟩
    exact mul_nonneg (Real.exp_nonneg _)
      (add_nonneg (unitNorm_nonneg (𝔖.D.spacingAt_pos y).le) unitHolder_nonneg)

/-- `n_𝒜(x) ≤ n^β_𝒜(x)`. -/
theorem weightedUnitNorm_le_holderUnitNorm (hδ : 0 ≤ δ) :
    𝔖.weightedUnitNorm δ U A x ≤ 𝔖.holderUnitNorm δ β U A x := by
  refine (weightedUnitNorm_le_iff holderUnitNorm_nonneg).2 fun y hy ↦ ?_
  refine le_trans ?_ (le_csSup ((𝔖.plusSites.finite_toSet.image _).bddAbove)
    (Set.mem_image_of_mem _ (show y ∈ {y | y ∈ 𝔖.plusSites} from hy)))
  exact mul_le_mul (exp_neg_mul_siteDist_le_half hδ x y)
    (le_add_of_nonneg_right unitHolder_nonneg) (unitNorm_nonneg (𝔖.D.spacingAt_pos y).le)
    (Real.exp_nonneg _)

/-- `e_E(x) ≤ e'_E(x)`. -/
theorem dataNorm_le_dataNorm_half (hδ : 0 ≤ δ) : 𝔖.dataNorm δ E x ≤ 𝔖.dataNorm (δ / 2) E x :=
  (dataNorm_le_iff dataNorm_nonneg).2 fun i hi b hb hbY ↦
    (mul_le_mul_of_nonneg_right (exp_neg_mul_siteDist_le_half hδ x _) (norm_nonneg _)).trans
      ((dataNorm_le_iff dataNorm_nonneg).1 le_rfl i hi b hb hbY)

theorem linkSource_nonneg : 0 ≤ 𝔖.linkSource δ β U A E x :=
  add_nonneg holderUnitNorm_nonneg dataNorm_nonneg

/-- **The field of the move of a link at a site is at most the sum `S(x)` of the sources**:
`N(𝒜; x) + [𝒜]_β(x) ≤ S(x)`, the term `y = x` of the supremum. -/
theorem unitNorm_add_unitHolder_le_linkSource (hx : x ∈ 𝔖.Y) :
    unitNorm U A (𝔖.D.spacingAt x) x + 𝔖.unitHolder β U A x ≤ 𝔖.linkSource δ β U A E x := by
  have hx' : x ∈ 𝔖.plusSites :=
    mem_inter.2 ⟨𝔖.Y_subset_X hx, mem_siteNbhd.2 ⟨x, hx, by simp⟩⟩
  refine le_trans ?_ (le_add_of_nonneg_right dataNorm_nonneg)
  refine le_trans (le_of_eq ?_) (le_csSup ((𝔖.plusSites.finite_toSet.image _).bddAbove)
    (Set.mem_image_of_mem _ (show x ∈ {y | y ∈ 𝔖.plusSites} from hx')))
  rw [DomainSeq.siteDist_self, mul_zero, Real.exp_zero, one_mul]

/-- **The sources of `eq:flow` are at most the sum `S(x)`** (Core, the proof of
`prop:chain-excess`, the fact (b)): `n_𝒜(x) + e_E(x) ≤ S(x)`. -/
theorem weightedUnitNorm_add_dataNorm_le_linkSource (hδ : 0 ≤ δ) :
    𝔖.weightedUnitNorm δ U A x + 𝔖.dataNorm δ E x ≤ 𝔖.linkSource δ β U A E x :=
  add_le_add (weightedUnitNorm_le_holderUnitNorm hδ) (dataNorm_le_dataNorm_half hδ)

end Sources

namespace IsCollarFlow

variable [NeZero N] {𝔖 : LocalisedSetting he R he' R'} {G : GaugeGroup N}
  {hG : G.LieInput} {ν : FlowNumbers} {Cfl cg : ℝ} {Cβ : ℝ → ℝ} {U : SupportField G 𝔖.X}
  {Z : MinimiserCentre G S} {t τ₀ β : ℝ} {I : FlowArgument N S} {y : Form1 N S.size}
  {g : Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ} {x : Site S.size}

/-- **The field of a link and the sum of its sources** (Core, the first bound of `eq:flow`):
`N(𝔶; x) ≤ C_fl S(x)`. -/
theorem unitNorm_le_linkSource (h : 𝔖.IsCollarFlow hG ν Cfl cg Cβ U Z t τ₀ I y g)
    (hδ : 0 ≤ ν.rate) (hCfl : 0 ≤ Cfl) (hx : x ∈ 𝔖.Y) :
    unitNorm (U.extend 1).toConfig y (𝔖.D.spacingAt x) x ≤
      Cfl * 𝔖.linkSource ν.rate β (U.extend 1).toConfig I.move I.exponent x :=
  (h.isFormBoundAt x hx).1.trans
    (mul_le_mul_of_nonneg_left (weightedUnitNorm_add_dataNorm_le_linkSource hδ) hCfl)

/-- **`eq:link-field-holder`** (Core, the proof of `prop:chain-excess`), at every site of the domain
of a link: `N(𝔶; x) + [𝔶]_β(x) ≤ (C_fl + C_fl(β)) m`, if `S ≤ m` at the sites of the domain within
`a(x)` of `x`.  With the supremum of `S` for `m` these are the bounds which `lem:two-moves` supposes
of `𝔶`; see the module docstring for the form with `S(x)`. -/
theorem unitNorm_add_unitHolder_le (h : 𝔖.IsCollarFlow hG ν Cfl cg Cβ U Z t τ₀ I y g)
    (hδ : 0 ≤ ν.rate) (hCfl : 0 ≤ Cfl) (hβ : 0 < β) (hβd : β ≤ ν.βd) (hx : x ∈ 𝔖.Y) {m : ℝ}
    (hm : ∀ x' ∈ 𝔖.Y, d1 x' x ≤ S.L ^ 𝔖.D.toDomSeq.sc x →
      𝔖.linkSource ν.rate β (U.extend 1).toConfig I.move I.exponent x' ≤ m) :
    unitNorm (U.extend 1).toConfig y (𝔖.D.spacingAt x) x +
      𝔖.unitHolder β (U.extend 1).toConfig y x ≤ (Cfl + Cβ β) * m := by
  rw [add_mul]
  refine add_le_add ((h.unitNorm_le_linkSource hδ hCfl hx).trans
    (mul_le_mul_of_nonneg_left (hm x hx ?_) hCfl)) (h.unitHolder_le β hβ hβd x hx m hm)
  simp [d1, cd_zero]

end IsCollarFlow

end CoreLean.WilsonLoop.LocalisedSetting

end
