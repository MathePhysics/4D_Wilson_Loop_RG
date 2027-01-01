module

public import CoreLean.WilsonLoop.Core.AverageStepCongr
public import CoreLean.WilsonLoop.Core.ChangeOfBaseCurrent
public import CoreLean.WilsonLoop.Core.ChangeOfBaseLocalAverages
public import CoreLean.WilsonLoop.Core.PairQuadAdmissible

/-!
# The averaged forms of a local change of base

The data of Supplement `lem:change-of-base` at a real point of a regular family carry the field,
the move and the forms of the family near the sites of `S` only, and the `2`-form `K` with its
diagonal set to `0`.  The three averaged forms `(Q^{(2)}_1(W)K, Q'_1(W)ψ, 𝓛(W)ᵀp)` at a site read
the configuration `W` within `5L` lattice units of the site, `L = 2h + 1`.  So at the sites of `S`
and next to it those of the data are those of the family, up to the diagonal of the `2`-form.

## Main statements

* `ChangeOfBase.averageForms_offDiag`: the averages commute with setting the diagonal to `0`.
* `ChangeOfBase.averageForms_K_congr_config`, `ChangeOfBase.averageForms_ψ_congr_config`,
  `ChangeOfBase.averageForms_p_congr_config`: the averaged forms read the configuration near the
  site.
* `ChangeOfBase.averageForms_p_congr_form`: the third averaged form reads `p` near the site.
* `ChangeOfBase.Data.averageForms_p_eq_of_local`: the third averaged forms of the data, at the
  field and at the moved field.
* `ChangeOfBase.Data.averageForms_ψ_K_eq_of_local`: the first two averaged forms at two
  configurations which agree on the bonds of the fine set of the data.
* `ChangeOfBase.Data.averageForms_eq_of_local`: all three averaged forms of the data, at the field
  and at the moved field, if the field, the move and the forms of the data are those of the family
  on the bonds of the fine set, up to the diagonal of `K`.

## Implementation notes

The form `p''` of the data is `SecondEntryForms.withConfig`, which is `0` off the interior bonds of
the fine set.  The form `p + (D^*_U - D^*_{U'})K + (D_U - D_{U'})ψ` of a family is not cut off.  The
two agree at the interior bonds, which are all that the transposed lift reads.

## References

Supplement `eq:pull-back`, `def:regular-families`, `lem:change-of-base`(iii),
`lem:regular-real-points`, `lem:form-lift`(ii), (iv).
-/

@[expose] public section

noncomputable section

open scoped Matrix.Norms.L2Operator
open Finset

namespace CoreLean.WilsonLoop

open MultiscaleAverages RelativeAverage AverageHolo SpaceStability LatticePaths LatticeKappa
  Transports Blocks

variable {N : ℕ}

namespace ChangeOfBase

variable {h m k : ℕ}

local notation "Fine" => nn h m (k + 1) 0
local notation "Coarse" => nn h m (k + 1) 1
local notation "liftSite" => up h m (k + 1) 0
local notation "L" => (2 * h + 1 : ℕ)

/-! ### The diagonal of the `2`-form -/

/-- **The averages commute with setting the diagonal of `K` to `0`** (Supplement `eq:pull-back`):
the component `(μ, ν)` of `Q^{(2)}_1(U)K` reads only the component `(μ, ν)` of `K`, and the other
two averaged forms do not read `K`. -/
theorem averageForms_offDiag (U : Config N Fine) (F : SecondEntryForms N Fine) :
    averageForms U F.offDiag = (averageForms U F).offDiag := by
  have key {K K' : Form2 N Fine} {μ ν : Fin 4} (hK : K μ ν = K' μ ν) (y : Site Coarse) :
      Q2step h m (k + 1) 0 U K μ ν y = Q2step h m (k + 1) 0 U K' μ ν y := by
    rw [Q2step_apply, Q2step_apply, hK]
  refine SecondEntryForms.ext (funext fun μ ↦ funext fun ν ↦ funext fun y ↦ ?_) rfl rfl
  obtain rfl | hμν := eq_or_ne μ ν
  · rw [SecondEntryForms.offDiag_K_self]
    refine (key (K' := 0) (funext fun x ↦ F.offDiag_K_self μ x) y).trans ?_
    exact (Q2step_apply ..).trans ((congrArg _ meanTransport_zero).trans (smul_zero _))
  · rw [SecondEntryForms.offDiag_K_of_ne _ hμν]
    exact key (funext fun x ↦ F.offDiag_K_of_ne hμν x) y

/-! ### The configuration near a site -/

section Config

variable {W W' : Config N (nn h m (k + 1) 0)} {X : Finset (Site (nn h m (k + 1) 0))}
  {z : Site (nn h m (k + 1) 1)}

/-- **The first averaged form reads the configuration within `4L` of the site** (Supplement
`eq:two-form-average`, `eq:pull-back`). -/
theorem averageForms_K_congr_config (hW : EqOnBondsIn X W W')
    (hX : ∀ x, dinf x (liftSite z) ≤ 4 * L → x ∈ X) (F : SecondEntryForms N Fine) (μ ν : Fin 4) :
    (averageForms W F).K μ ν z = (averageForms W' F).K μ ν z :=
  Q2step_congr_of_dinf_le hW hX rfl

/-- **The second averaged form reads the configuration within `4L` of the site** (Core
`eq:block-average`, Supplement `eq:pull-back`). -/
theorem averageForms_ψ_congr_config (hW : EqOnBondsIn X W W')
    (hX : ∀ x, dinf x (liftSite z) ≤ 4 * L → x ∈ X) (F : SecondEntryForms N Fine) :
    (averageForms W F).ψ z = (averageForms W' F).ψ z :=
  QpStep_congr_of_dinf_le (four_mul_add_two_le_nn h m (k + 1) 0 (Nat.succ_pos k)) hW hX F.ψ

/-- **The third averaged form reads the configuration within `9h + 3` of the site** (Supplement
`lem:form-lift`(ii), (iv)). -/
theorem averageForms_p_congr_config [NeZero h] [NeZero m] (hW : EqOnBondsIn X W W')
    (hX : ∀ x, dinf x (liftSite z) ≤ 9 * h + 3 → x ∈ X) (F : SecondEntryForms N Fine) (μ : Fin 4) :
    (averageForms W F).p μ z = (averageForms W' F).p μ z := by
  rw [averageForms_p, averageForms_p]
  exact straightLiftT_congr_config_of_dinf (m := m) (k := k + 1) (j := 0) (Nat.succ_pos k)
    (four_mul_add_four_le_nn (NeZero.pos h) (NeZero.pos m) (Nat.succ_pos k)) z
    (hW.mono fun x hx ↦ hX x (mem_siteBox.1 hx)) μ

/-- **The third averaged form reads `p` within `9h + 3` of the site**, and neither `K` nor `ψ`
(Supplement `lem:form-lift`(ii), (iv)). -/
theorem averageForms_p_congr_form (W : Config N Fine) {F F' : SecondEntryForms N Fine}
    (hF : ∀ κ x, dinf x (liftSite z) ≤ 9 * h + 3 → F.p κ x = F'.p κ x) (μ : Fin 4) :
    (averageForms W F).p μ z = (averageForms W F').p μ z := by
  rw [averageForms_p, averageForms_p]
  exact straightLiftT_congr_form (m := m) (k := k + 1) (j := 0) (Nat.succ_pos k) W z hF μ

end Config

/-! ### The forms of the data -/

namespace Data

variable [NeZero h] [NeZero m] {G : GaugeGroup N} {β c : ℝ}
  (D : ChangeOfBase.Data (h := h) (m := m) (k := k) G β c)

local notation "a₋₁" => Scales.spacing (grid h m (k + 1)) 0

/-- **The third averaged forms of local data** (Supplement `lem:change-of-base`(iii),
`lem:regular-real-points`): let the forms of the data be `𝔰 = (K, ψ, p)` with the diagonal of `K`
set to `0`, and let the field and the moved field of the data agree with `U` and
`U' = e^{ia_{-1}A}U` on the bonds of the fine set.  Then, at the sites of `S` and next to it, the
third averaged forms of the data are `𝓛(U)ᵀp` and `𝓛(U')ᵀp''`, with
`p'' = p + (D^*_U - D^*_{U'})K + (D_U - D_{U'})ψ` on the whole torus.  No bound and no reality of
`U`, `A` or `𝔰` off the fine set is used. -/
theorem averageForms_p_eq_of_local (U : Config N Fine) (A : Form1 N Fine)
    (F : SecondEntryForms N Fine) (hF : D.F = F.offDiag) (hU : EqOnBondsIn D.X D.U U)
    (hmoved : EqOnBondsIn D.X D.moved (expMul a₋₁ A U)) :
    ∀ z ∈ D.nbhd, ∀ μ, (averageForms D.U D.F).p μ z = (averageForms U F).p μ z ∧
      D.movedForms.p μ z = (averageForms (expMul a₋₁ A U)
        ⟨F.K, F.ψ, F.p + (Ds2 a₋₁ U F.K - Ds2 a₋₁ (expMul a₋₁ A U) F.K) +
          (D0 a₋₁ U F.ψ - D0 a₋₁ (expMul a₋₁ A U) F.ψ)⟩).p μ z := by
  intro z hz μ
  have hX (x : Site Fine) (hx : dinf x (liftSite z) ≤ 9 * h + 3) : x ∈ D.X :=
    mem_X_of_dinf_le hz (hx.trans (by omega))
  refine ⟨(averageForms_p_congr_config hU hX _ μ).trans
    (averageForms_p_congr_form U (fun κ x _ ↦ by rw [hF, F.offDiag_p]) μ),
    (averageForms_p_congr_config hmoved hX _ μ).trans
      (averageForms_p_congr_form _ (fun κ x hx ↦ ?_) μ)⟩
  have hb : (κ, x) ∈ innerBondsIn D.X := mem_innerBondsIn_X hz hx κ
  have hb' := innerBondsIn_subset_bondsIn _ hb
  refine (D.forms.withConfig_p hb).trans ?_
  rw [Ds2_congr _ hU _ hb, Ds2_congr _ hmoved _ hb, D0_congr _ hU _ hb', D0_congr _ hmoved _ hb',
    hF, F.Ds2_offDiag, F.Ds2_offDiag, F.offDiag_ψ, F.offDiag_p]
  rfl

/-- **The first two averaged forms at the sites which the second entry reads** (Supplement
`lem:change-of-base`(iii), `lem:regular-real-points`): `Q'_1(W)ψ` and `Q^{(2)}_1(W)K` at the sites
of `S` and next to it read `W` on the bonds of the fine set of the data only.  This applies to the
field and to the moved field. -/
theorem averageForms_ψ_K_eq_of_local (F : SecondEntryForms N Fine) :
    ∀ W W' : Config N Fine, EqOnBondsIn D.X W W' → ∀ z ∈ D.nbhd,
      (averageForms W F).ψ z = (averageForms W' F).ψ z ∧
      ∀ μ ν, (averageForms W F).K μ ν z = (averageForms W' F).K μ ν z := by
  intro W W' hW z hz
  have hX (x : Site Fine) (hx : dinf x (liftSite z) ≤ 4 * L) : x ∈ D.X :=
    mem_X_of_dinf_le hz (hx.trans (by omega))
  exact ⟨averageForms_ψ_congr_config hW hX F, averageForms_K_congr_config hW hX F⟩

/-- **The averaged forms of local data are those of the family** (Supplement
`lem:change-of-base`(iii), `lem:regular-real-points`): let the field and the move of the data agree
with `U` and `A` on the bonds of the fine set, and let the forms of the data be `𝔰 = (K, ψ, p)` with
the diagonal of `K` set to `0`.  Put `U' = e^{ia_{-1}A}U` and
`p'' = p + (D^*_U - D^*_{U'})K + (D_U - D_{U'})ψ`.  Then, at the sites of `S` and next to it, the
averaged forms of the data at the field are `(Q^{(2)}_1(U)K, Q'_1(U)ψ, 𝓛(U)ᵀp)` and those at the
moved field are `(Q^{(2)}_1(U')K, Q'_1(U')ψ, 𝓛(U')ᵀp'')`, with the diagonals of the two `2`-forms
set to `0`. -/
theorem averageForms_eq_of_local (U : Config N Fine) (A : Form1 N Fine)
    (F : SecondEntryForms N Fine) (hF : D.F = F.offDiag) (hU : EqOnBondsIn D.X D.U U)
    (hA : EqOnBondsIn D.X D.A A) {z : Site Coarse} (hz : z ∈ D.nbhd) :
    ((∀ μ ν, (averageForms D.U D.F).K μ ν z = (averageForms U F).offDiag.K μ ν z) ∧
      (averageForms D.U D.F).ψ z = (averageForms U F).ψ z ∧
      ∀ μ, (averageForms D.U D.F).p μ z = (averageForms U F).p μ z) ∧
    (∀ μ ν, D.movedForms.K μ ν z = (averageForms (expMul a₋₁ A U) F).offDiag.K μ ν z) ∧
      D.movedForms.ψ z = (averageForms (expMul a₋₁ A U) F).ψ z ∧
      ∀ μ, D.movedForms.p μ z = (averageForms (expMul a₋₁ A U)
        ⟨F.K, F.ψ, F.p + (Ds2 a₋₁ U F.K - Ds2 a₋₁ (expMul a₋₁ A U) F.K) +
          (D0 a₋₁ U F.ψ - D0 a₋₁ (expMul a₋₁ A U) F.ψ)⟩).p μ z := by
  have hmoved : EqOnBondsIn D.X D.moved (expMul a₋₁ A U) := hU.expMul_of_eqOnBondsIn _ hA
  have hp := D.averageForms_p_eq_of_local U A F hF hU hmoved z hz
  obtain ⟨hψ, hK⟩ := D.averageForms_ψ_K_eq_of_local F.offDiag _ _ hU z hz
  obtain ⟨hψ', hK'⟩ := D.averageForms_ψ_K_eq_of_local F.offDiag _ _ hmoved z hz
  have hKm : D.movedForms.K = (averageForms D.moved F.offDiag).K := by rw [← hF]; rfl
  have hψm : D.movedForms.ψ = (averageForms D.moved F.offDiag).ψ := by rw [← hF]; rfl
  rw [← averageForms_offDiag, ← averageForms_offDiag, hKm, hψm, hF]
  rw [hF] at hp
  exact ⟨⟨hK, hψ, fun μ ↦ (hp μ).1⟩, hK', hψ', fun μ ↦ (hp μ).2⟩

end Data

end ChangeOfBase

end CoreLean.WilsonLoop
