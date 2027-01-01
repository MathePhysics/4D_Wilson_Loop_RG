module

public import CoreLean.WilsonLoop.Core.ChangeOfBaseForms
import CoreLean.WilsonLoop.Core.AverageStepCongr
import CoreLean.WilsonLoop.Core.ChangeOfBaseDefectSplit

/-!
# The site factor and the first averages read from the local data of the change of base

## Main statements

* `EqOnBondsIn.expMul_of_eqOnBondsIn`: the moved configuration on the bonds of a set reads the
  configuration and the field on these bonds.
* `MultiscaleAverages.siteFactor_congr_of_near`: the site factor at `Ly` reads the configuration
  and the field on the bonds between the sites within `h` of `Ly`, those of its block.
* `MultiscaleAverages.firstAverage_congr_of_near`,
  `MultiscaleAverages.firstMovedField_congr_of_near`: the first average and the first moved field
  at the bonds from `y` read the bonds between the sites within `3h + 1` of `Ly`.
* `ChangeOfBase.Data.local_firstAverages_eq`: if the data of the change of base agree with a
  configuration `U` and a field `A` on the bonds of `X`, then the site factors, the averages of `U`
  and of the moved configuration, and the first moved field of the data are those of `U` and `A`
  at the sites of `S` and next to them.
* `ChangeOfBase.exists_averages_mem`: the averages `Ũ` and `V` of the data have their values in
  `G` at the bonds from these sites.

## Implementation notes

The block of `y` lies within `h` fine bonds of `Ly`, and the two blocks of a coarse bond from `y`
within `3h + 1`. At a site next to `S` the set `X` is only known to contain the sites within `5L`
of `Ly`, `L = 2h + 1`, so a collar of radius `6L` is not available there.

## References

Supplement `lem:change-of-base`, `lem:regular-real-points`, `eq:pull-back`, `lem:moved-average`,
`eq:moved-average-field`. Core `eq:site-factor`, `prop:relative-average`(i), `lem:average`(ii).
-/

@[expose] public section

noncomputable section

open scoped Matrix.Norms.L2Operator

namespace CoreLean

open AxialReference Blocks LatticePaths LatticeKappa Transports RelativeAverage RegularAverages
open MultiscaleAverages WilsonLoop

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- The moved configurations `e^{iaA}U` and `e^{iaA'}U'` agree on the bonds on which the
configurations and the fields agree. -/
theorem WilsonLoop.EqOnBondsIn.expMul_of_eqOnBondsIn {n : ℕ} [NeZero n] (a : ℂ)
    {X : Finset (Site n)} {U U' : Config N n} {A A' : Form1 N n} (hU : EqOnBondsIn X U U')
    (hA : EqOnBondsIn X A A') : EqOnBondsIn X (expMul a A U) (expMul a A' U') :=
  fun b hb ↦ by simp only [CoreLean.expMul, hU b hb, hA b hb]

/-- A site of the block `B(y)` is within `h` of its centre. -/
theorem RelativeAverage.dinf_le_of_bm {n h : ℕ} [NeZero n] {y z : Site n} (hz : Bm y h z) :
    dinf z y ≤ h := by
  refine dinf_le_iff.2 fun i ↦ ?_
  rw [← rep_cast y h z i]
  refine (cd_intCast_le _).trans ?_
  have := hz i
  omega

namespace MultiscaleAverages

/-- **The site factor `v_U(A)(Ly)`** (Core `eq:site-factor`, `prop:relative-average`(i)) reads `U`
and `A` on the bonds between the sites within `h` of `Ly`, those of the block of `y`. -/
theorem siteFactor_congr_of_near {h m k j : ℕ} (hj : j < k) {Y : Finset (Site (nn h m k j))}
    {U U' : Config N (nn h m k j)} {A A' : Form1 N (nn h m k j)} {y : Site (nn h m k (j + 1))}
    (hU : EqOnBondsIn Y U U') (hA : EqOnBondsIn Y A A')
    (hY : ∀ x, dinf x (up h m k j y) ≤ h → x ∈ Y) (a : ℂ) :
    siteFactor U (a • A) (up h m k j y) h = siteFactor U' (a • A') (up h m k j y) h :=
  siteFactor_local (four_mul_add_two_le_nn h m k j hj) fun ν z hz hz' ↦
    have hb : (ν, z) ∈ bondsIn Y :=
      mem_bondsIn.2 ⟨hY z (dinf_le_of_bm hz), hY _ (dinf_le_of_bm hz')⟩
    ⟨hU _ hb, congrArg (a • ·) (hA _ hb)⟩

variable {h m k : ℕ} {Y : Finset (Site (nn h m (k + 1) 0))}
  {U U' : Config N (nn h m (k + 1) 0)} {A A' : Form1 N (nn h m (k + 1) 0)}
  {y : Site (nn h m (k + 1) 1)}

/-- **The first average `M(U)` at a bond from `y`** (Core `lem:average`(ii)) reads `U` on the
bonds between the sites within `3h + 1` of `Ly`. -/
theorem firstAverage_congr_of_near (hU : EqOnBondsIn Y U U')
    (hY : ∀ x, dinf x (up h m (k + 1) 0 y) ≤ 3 * h + 1 → x ∈ Y) (μ : Fin 4) :
    firstAverage (fun _ ↦ True) (fun W : GLN ↦ LogM (W : Mat)) U μ
        (y.cast (nn_succ_succ h m k 0)) =
      firstAverage (fun _ ↦ True) (fun W : GLN ↦ LogM (W : Mat)) U' μ
        (y.cast (nn_succ_succ h m k 0)) := by
  rw [firstAverage, firstAverage, Config.cast_apply_cast, Config.cast_apply_cast, Mcfg_LogM,
    Mcfg_LogM]
  exact avgM_congr_of_near (four_mul_add_two_le_nn h m (k + 1) 0 k.succ_pos) hU hY μ

/-- **The first moved field `Y_U(A)` at a bond from `y`** (Supplement `eq:moved-average-field`)
reads `U` and `A` on the bonds between the sites within `3h + 1` of `Ly`. -/
theorem firstMovedField_congr_of_near (hU : EqOnBondsIn Y U U') (hA : EqOnBondsIn Y A A')
    (hY : ∀ x, dinf x (up h m (k + 1) 0 y) ≤ 3 * h + 1 → x ∈ Y) (a : ℂ) (μ : Fin 4) :
    firstMovedField U a A μ (y.cast (nn_succ_succ h m k 0)) =
      firstMovedField U' a A' μ (y.cast (nn_succ_succ h m k 0)) := by
  have hb {ν z} (hz : BoxBond (up h m (k + 1) 0 y) h μ ν z) : (ν, z) ∈ bondsIn Y :=
    mem_bondsIn.2 ⟨hY z (dinf_le_of_inBoxB_up hz.1), hY _ (dinf_le_of_inBoxB_up hz.2)⟩
  rw [firstMovedField_apply, firstMovedField_apply]
  exact congrArg _ (relLog_congr (four_mul_add_two_le_nn h m (k + 1) 0 k.succ_pos)
    (fun _ _ hz ↦ hU _ (hb hz)) fun _ _ hz ↦ congrArg (a • ·) (hA _ (hb hz)))

end MultiscaleAverages

namespace WilsonLoop.ChangeOfBase.Data

variable {h m k : ℕ} [NeZero h] [NeZero m] {G : GaugeGroup N} {β c : ℝ}

local notation "a₋₁" => Scales.spacing (grid h m (k + 1)) 0
local notation "M₁" => firstAverage (h := h) (m := m) (k := k)
  (fun _ ↦ True) (fun W : GLN ↦ LogM (W : Mat))

/-- **The configurations of the change of base read from local data** (Supplement
`lem:change-of-base` and `eq:pull-back`, for the application in `lem:regular-real-points`). If the
gauge field and the move of the data agree with `U` and `A` on the bonds of `X`, then the moved
configurations agree there; and at the sites of `S` and next to them the site factors `v`, the
averages `M(U)` and `M(e^{ia₋₁A}U)` and the field `Y_U(A)` of `eq:moved-average-field` are those
formed from `U` and `A`. Nothing is asserted at the other sites. -/
theorem local_firstAverages_eq (D : ChangeOfBase.Data (h := h) (m := m) (k := k) G β c)
    (U : Config N (nn h m (k + 1) 0)) (A : Form1 N (nn h m (k + 1) 0))
    (hU : EqOnBondsIn D.X D.U U) (hA : EqOnBondsIn D.X D.A A) :
    EqOnBondsIn D.X D.moved (expMul a₋₁ A U) ∧ ∀ z ∈ D.nbhd,
      D.v z = siteFactor U ((a₋₁ : ℂ) • A) (up h m (k + 1) 0 z) h ∧
      ∀ μ, D.avgU μ z = M₁ U μ z ∧ D.avgMoved μ z = M₁ (expMul a₋₁ A U) μ z ∧
        firstMovedField (h := h) (m := m) (k := k) D.U a₋₁ D.A μ z =
          firstMovedField (h := h) (m := m) (k := k) U a₋₁ A μ z := by
  have hmoved : EqOnBondsIn D.X D.moved (expMul a₋₁ A U) := hU.expMul_of_eqOnBondsIn _ hA
  refine ⟨hmoved, fun z hz ↦ ?_⟩
  have hX (x) (hx : dinf x (up h m (k + 1) 0 z) ≤ 3 * h + 1) : x ∈ D.X :=
    mem_X_of_dinf_le hz (hx.trans (by omega))
  have hX' (x) (hx : dinf x (up h m (k + 1) 0 z) ≤ h) : x ∈ D.X := hX x (hx.trans (by omega))
  exact ⟨siteFactor_congr_of_near k.succ_pos hU hA hX' _, fun μ ↦
    ⟨firstAverage_congr_of_near hU hX μ, firstAverage_congr_of_near hmoved hX μ,
      firstMovedField_congr_of_near hU hA hX _ μ⟩⟩

end WilsonLoop.ChangeOfBase.Data

namespace WilsonLoop.ChangeOfBase

/-- The averages `Ũ` and `V` have their values in `G` at the bonds which the second entry reads
(Supplement `lem:change-of-base`(i)). -/
theorem exists_averages_mem [NeZero N] (G : GaugeGroup N) (hG : IsClosed G.mats) (h : ℕ)
    [NeZero h] :
    ∃ d : ℝ, 0 < d ∧ ∀ {c β : ℝ}, 0 < c → c ≤ d →
      ∀ {m k : ℕ} [NeZero m] (D : Data (h := h) (m := m) (k := k) G β c), ∀ z ∈ D.nbhd, ∀ ν,
        D.avgU ν z ∈ G.carrier ∧ D.V ν z ∈ G.carrier := by
  obtain ⟨r, _, hr, -, H⟩ := RetainedVariational.retained_background_one_step_data_bound hG h
  obtain ⟨b, _, _, hb, -, -, M⟩ := exists_movedAverageAt G hG h (NeZero.pos h)
  refine ⟨min (r / 4) (b / 8), by positivity, ?_⟩
  intro c β hc hcd m k _ D z hz ν
  have hc₁ : 4 * c ≤ r := by linarith [hcd.trans (min_le_left _ _)]
  have hc₂ : 8 * c ≤ b := by linarith [hcd.trans (min_le_right _ _)]
  have ha := (grid h m (k + 1)).spacing_pos 0
  have hn := four_mul_add_four_le_nn (m := m) (NeZero.pos h) (NeZero.pos m) (Nat.succ_pos k)
  have hP := D.plaqBoundHS hz ν
  have hU : D.avgU ν z ∈ G.carrier := by
    have h₁ := (H D.U D.U D.gauge D.gauge hn (up h m (k + 1) 0 z) ν 0 (4 * c) 0 (by positivity)
      hc₁ le_rfl hr.le hP (fun _ _ _ ↦ norm_zero.le)
      fun _ _ _ ↦ by rw [AverageHolo.moveC_zero]).1
    rw [← Mcfg_apply_eq_avgM_of_loopsIn (inN := fun _ ↦ True)
      (log := fun W ↦ LogM (W : Mat)) (fun _ _ _ ↦ trivial) fun _ _ ↦ rfl] at h₁
    exact h₁
  refine ⟨hU, G.carrier.mul_mem ?_ hU⟩
  have hA : ‖((grid h m (k + 1)).spacing 0 : ℂ) • D.A‖ < b := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg ha.le]
    refine (mul_le_mul_of_nonneg_right ((grid h m (k + 1)).spacing_monotone
      (Nat.zero_le (D.j + 1))) (norm_nonneg _)).trans_lt (D.move.trans_lt ?_)
    linarith [D.ρ_le]
  have hm : 1 ≤ m + k := by have := NeZero.pos m; omega
  exact ((((M hm D.U D.gauge _ _ hP (by linarith) _ _ ha
    ((grid h m (k + 1)).spacing_pos (D.j + 1)) D.A hA ν z (Set.Subset.refl _)).real
      D.real).1).2 _)

end WilsonLoop.ChangeOfBase

end CoreLean
