module

public import CoreLean.RelativeAverageRef
public import CoreLean.RetainedUnitBondTrivial
public import CoreLean.WilsonLoop.Core.LevelGaugeAverage
public import CoreLean.WilsonLoop.Core.SequenceBondAverageOne

/-!
# The averages of a gradient plus a constant at the trivial configuration

At the trivial configuration the linear part of the relative average maps a gradient to the
gradient of the block average (Core `prop:relative-average`(iv), `Q(V)D_V = D_{M(V)}Q'(V)`, at
`V = 1` where `M(1) = 1`), at the spacings `a` and `aL`, and it reproduces the constant `1`-forms
(`prop:relative-average`(v): `L·Q(1)B = L⁻⁴Σ_xB([x, x'])`, and a constant form has the sum `L c_μ`
along a straight line of `L` bonds).  So the composite averages of a gradient plus a constant are
`Q_j(1)(D_1λ + c) = D_1Q'_j(1)λ + c` at the spacing `a_j = aL^j` of the level `j ≤ k`, for a
logarithm with `log 1 = 0`.

## Main statements

* `CoreLean.MultiscaleAverages.Qstep_one_D0L`: `Q(1)D_1 = D_1Q'(1)` at the spacings `a`, `aL`.
* `CoreLean.MultiscaleAverages.Qstep_one_const`: `Q(1)` reproduces the constant `1`-forms.
* `CoreLean.MultiscaleAverages.Qcomp_one_D0L_add_const`: `Q_j(1)(D_1λ + c) = D_1Q'_j(1)λ + c`.

## References

* Core `prop:relative-average`(iv), (v), `eq:composite-linear-part`, `def:operators`(i).
-/

@[expose] public section

noncomputable section

namespace CoreLean

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

open RelativeAverage SequenceOperators LatticePaths

namespace MultiscaleAverages

variable {h m k j : ℕ}

/-- **The linear part of the relative average at the trivial configuration after a gradient**
(Core `prop:relative-average`(iv) at `V = 1`, `M(1) = 1`): `Q(1)D_1λ = D_1Q'(1)λ` with the
spacing `a` on `T^{(j)}` and `aL` on `T^{(j+1)}`, for `j < k` (`RelativeAverage.Qlin_D` at the
trivial configuration, where it holds without conditions). -/
theorem Qstep_one_D0L (hj : j < k) (a : ℂ) (lam : Form0 N (nn h m k j)) :
    Qstep h m k j 1 (D0L a 1 lam) = D0L (a * (2 * h + 1 : ℕ)) 1 (QpStep h m k j 1 lam) := by
  funext κ y
  have hplus : cPlus (up h m k j y) κ h = up h m k j (y + unit _ κ) :=
    SFCov.ofs_up_single h m k j hj y κ
  rw [Qstep_apply, D0L_eq_smul_Dfine, ContinuousLinearMap.map_smul,
    show (1 : Config N (nn h m k j)) = oneC from rfl,
    Qlin_D (goodAt_oneC _ h) (goodAt_oneC _ h) (loopsGood_oneC _ κ h), avgM_oneC, Ad_one,
    D0L_eq_smul_Dfine, Pi.smul_apply, Pi.smul_apply, smul_smul, mul_inv, hplus]
  simp only [Dfine, QpStep_apply, Pi.one_apply, Ad_one]

/-- **The linear part of the relative average at the trivial configuration reproduces the
constant `1`-forms** (Core `prop:relative-average`(v): `L·Q(1)B = L⁻⁴Σ_xB([x, x'])`, and the
sum of the constant form `c` along the straight line `[x, x']` of `L` bonds of the direction `κ`
is `L c_κ`). -/
theorem Qstep_one_const (c : Fin 4 → Mat) :
    Qstep h m k j 1 (fun μ _ ↦ c μ) = fun μ _ ↦ c μ := by
  funext κ y
  have hL : ((2 * h + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hseg (z : Site (nn h m k j)) :
      BsumL (N := N) (segZ κ z ((2 * h + 1 : ℕ) : ℤ)) (fun μ _ ↦ c μ) = (2 * h + 1) • c κ := by
    rw [RegularAverages.segZ_nat, RetainedUnit.BsumL_seg_true]
    simp
  have hT := congrArg (fun F ↦ F (fun μ _ ↦ c μ)) (Qlin_oneC (N := N) (up h m k j y) κ h)
  simp only [smul_apply, TsumL, FunLike.coe_sum, Finset.sum_apply, hseg, Finset.sum_const,
    Finset.card_univ, BlockPaths.card_pts] at hT
  rw [Qstep_apply, show (1 : Config N (nn h m k j)) = oneC from rfl]
  rw [← Nat.cast_smul_eq_nsmul ℂ, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, smul_smul,
    Nat.cast_pow, inv_mul_cancel₀ (pow_ne_zero 4 hL), one_mul] at hT
  exact smul_right_injective _ hL hT

variable {inN : (Matrix (Fin N) (Fin N) ℂ)ˣ → Prop}
  {log : (Matrix (Fin N) (Fin N) ℂ)ˣ → Matrix (Fin N) (Fin N) ℂ}

/-- **The composite averages of a gradient plus a constant at the trivial configuration**
(Core `eq:composite-linear-part`, `prop:relative-average`(iv), (v)): for a logarithm with
`log 1 = 0` and `j ≤ k`, `Q_j(1)(D_1λ + c) = D_1Q'_j(1)λ + c`, the gradient of `T^{(0)}` at the
spacing `a` and that of `T^{(j)}` at `aL^j`. -/
theorem Qcomp_one_D0L_add_const (hlog : log 1 = 0) (a : ℂ) (lam : Form0 N (nn h m k 0))
    (c : Fin 4 → Mat) : ∀ j ≤ k, Qcomp h m k inN log 1 j (D0L a 1 lam + fun μ _ ↦ c μ) =
      D0L (a * (2 * h + 1 : ℕ) ^ j) 1 (Qpcomp h m k inN log 1 j lam) + fun μ _ ↦ c μ
  | 0, _ => by simp [Qpcomp]
  | j + 1, hj => by
    rw [Qcomp_succ, LinearMap.comp_apply, Qcomp_one_D0L_add_const hlog a lam c j (by omega),
      map_add, Mpow_one hlog, Qstep_one_D0L (by omega), Qstep_one_const, Qpcomp_succ,
      LinearMap.comp_apply, Mpow_one hlog, pow_succ, mul_assoc]

end MultiscaleAverages

end CoreLean
