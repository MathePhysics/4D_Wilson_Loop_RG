module

public import CoreLean.UnitLatticeIVLandau
public import CoreLean.WilsonLoop.Core.AverageLatticeSymmComplex
public import CoreLean.WilsonLoop.Core.BondLoops
public import CoreLean.WilsonLoop.Core.MeanBaseChange

/-!
# The averages and the relative averages of a level under the isometries, from one side

Let `r : x ↦ P x + t` be an isometry of a lattice `T^{(j)}` (upstream's
`RetainedSmallField.SignedPerm` with a translation).  The average `M` of the Core
(`Continuum Limit Drafts/BALABAN_CORE.tex`, `def:average`) and the relative average `𝓜` with its
logarithm `(1/i) log 𝓜` (`def:relative-average`) are carried by `r` (`lem:average`(iv),
`def:grid-maps`(iii) and the remark after it, `lem:permuted-grid-maps`).  Upstream proves this for
its holomorphic average (the domain `True`, the series `LogM`) under conditions at both
configurations `V` and `rV`, among them the loops of the reflected bonds within `1/4` of `1`
(`SignedPerm.Mcfg_config`, `relLog_config`, `relLog_config_neg`).  This file proves it

* for the average with any domain and logarithm at which the reversal of the bonds holds at `rV`
  (`Mcfg_config_of_avgG_neg`), in particular for the Core's average (the ball of radius `r_G`, the
  logarithm `logU`) at every configuration with values in `G` (`Mcfg_inBall_config`);
* for `(1/i) log 𝓜` near `B = 0` from conditions at `V` only: the transports from the two ends of
  the bond are means (`GoodAt`, carried to `rV` by `SignedPerm.trans_config_of_goodAt`), the loops
  of the bond lie in the domain of the logarithm series, and, at a bond whose orientation `r`
  reverses, the configuration has values in `G` and the loops lie in the ball of radius `r_G`, so
  that `log W⁻¹ = -log W` at the loops of the moved configurations `e^{iB} V` near `B = 0`
  (`ContinuousAt.eventually_LogM_inv_eq_neg_of_mem`).

## Main statements

* `CoreLean.RetainedSmallField.SignedPerm.isGField_config`: the transport of a configuration with
  values in `G` has values in `G`.
* `CoreLean.RetainedSmallField.SignedPerm.Mcfg_config_of_avgG_neg`, `Mcfg_inBall_config`:
  `M(rV) = r'M(V)` for the isometry `r = (P, Lt')` of `T^{(j)}` and `r' = (P, t')` of `T^{(j+1)}`.
* `CoreLean.RetainedSmallField.SignedPerm.avgM_config_neg_of_LogM_inv`: at a bond whose orientation
  `r` reverses, `M(rX)(c') = M(X)(c)⁻¹`, from the oddness of the logarithm at the loops of `c` at
  `X`.
* `CoreLean.RetainedSmallField.SignedPerm.siteFactor_config_of_goodAt`: the site factors are
  carried near `B = 0`.
* `CoreLean.RetainedSmallField.SignedPerm.relLog_config_of_goodAt`,
  `relLog_config_neg_of_goodAt`, `relLog_config_cImg_of_goodAt`: `(1/i) log 𝓜` is carried near
  `B = 0`, with the weight `-Ad_{M(V)(c)}⁻¹` at a bond whose orientation `r` reverses.

## Implementation notes

* **From one side.**  Upstream's `relLog_config` and `relLog_config_neg` ask the transports to be
  means at `rV` as well (`SignedPerm.BondIso`), and the loops of the image of a reflected bond
  within `1/4` of `1`.  The transports are carried from `V` (`MeanBaseChange.lean`), and the
  reversal of the average at the image is read at the source: the image of a reflected bond `c` is
  the reversal of the image of the reversed bond `c⁻¹` (`avgG_config` at `c⁻¹`), whose average is
  `M(X)(c)⁻¹` by `lem:average`(i) at `X` (`AverageHolo.avgZ_neg_of_loop`).
* **The radius.**  The radius `r_G` of `def:average` is any number below `1`
  (`GaugeGroup.IsLogRadius`), so the oddness of the logarithm at the loops comes from the values
  in `G` (`Average.logU_inv_of_mem`), not from upstream's bound `1/4` (`AverageHolo.LogM_inv`).

## References

* Core, `def:average`, `lem:average`(i), (iv), `def:group-mean`, `def:relative-average`,
  `def:grid-maps`(iii) and the remark after it, `lem:permuted-grid-maps`.
-/

@[expose] public section

open Filter Topology

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.RetainedSmallField.SignedPerm

open AverageHolo LatticePaths BlockPaths RelativeAverage MultiscaleAverages

variable {N : ℕ} (P : SignedPerm)

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- **The transport of a configuration with values in `G` has values in `G`**: its values are
those of the configuration or their inverses.  (Upstream's `SignedPerm.config_isGField`, in a
module far above this one in the import graph.) -/
theorem isGField_config {G : GaugeGroup N} {n : ℕ} [NeZero n] (t : Site n) {U : Config N n}
    (hU : LatticeKappa.IsGField G U) : LatticeKappa.IsGField G (P.config t U) := fun μ x ↦ by
  simp only [config]
  split_ifs
  · exact G.carrier.inv_mem (hU _ _)
  · exact hU _ _

/-! ### The average of a level -/

section Level

variable {h m k : ℕ}

/-- **The averaged configuration is transported** (Core `lem:average`(iv)): `M(rV) = r'M(V)` for
the isometry `r = (P, Lt')` of `T^{(j)}` and `r' = (P, t')` of `T^{(j+1)}`, for an average with any
domain `inN` and logarithm `log` at which the reversal of the bonds of `rV` in the reflected
directions holds (`lem:average`(i) at `rV`).  The image of a bond `c` in a direction `κ` with
`ε_κ = 1` is the positive bond `(L r'y, σκ)` (`avgG_config`); for `ε_κ = -1` it is the reversal of
that bond, whose average is the inverse.  Upstream's `SignedPerm.Mcfg_config` is the case
`inN = True`, `log = LogM` with the loops within `1/4` of `1`. -/
theorem Mcfg_config_of_avgG_neg {inN : GLN → Prop} {log : GLN → Mat} (j : ℕ) (hj : j < k)
    (t' : Site (nn h m k (j + 1))) (V : Config N (nn h m k j))
    (hneg : ∀ (κ' : Fin 4) (y' : Site (nn h m k (j + 1))), P.neg (P.σ.symm κ') = true →
      avgG inN log (P.config (up h m k j t') V) (ofs (up h m k j y') (Pi.single κ' (2 * h + 1)))
          κ' h (-(2 * h + 1)) =
        (avgG inN log (P.config (up h m k j t') V) (up h m k j y') κ' h (2 * h + 1))⁻¹) :
    Mcfg h m k inN log j (P.config (up h m k j t') V) = P.config t' (Mcfg h m k inN log j V) := by
  have hL : ((2 * h + 1 : ℕ) : ℤ) = 2 * (h : ℤ) + 1 := by push_cast; ring
  funext κ' y'
  obtain ⟨κ, rfl⟩ : ∃ κ, κ' = P.σ κ := ⟨P.σ.symm κ', (Equiv.apply_symm_apply _ _).symm⟩
  simp only [config, Mcfg, Equiv.symm_apply_apply]
  by_cases hf : P.neg κ = true
  · simp only [hf, ↓reduceIte]
    have hP := P.avgG_config inN log (up h m k j t')
      (up h m k j (P.inv (y' + unit _ (P.σ κ) - t'))) V κ h (2 * h + 1)
    simp only [hf, ↓reduceIte] at hP
    have e2 : P.apply (up h m k j (P.inv (y' + unit _ (P.σ κ) - t'))) + up h m k j t' =
        ofs (up h m k j y') (Pi.single (P.σ κ) (2 * h + 1)) := by
      rw [← P.up_applyP h m k j hj, ← LevelsBridge.up_add h m k j hj, apply_inv', sub_add_cancel,
        LevelsBridge.up_add h m k j hj, RetainedUnit.up_unit, ofs_single, ← hL, natCast_zsmul]
    have hl := hneg (P.σ κ) y' (by rw [Equiv.symm_apply_apply]; exact hf)
    rw [e2, hl] at hP
    rw [← hP, inv_inv]
  · simp only [hf, Bool.false_eq_true, ↓reduceIte]
    have hP := P.avgG_config inN log (up h m k j t') (up h m k j (P.inv (y' - t'))) V κ h
      (2 * h + 1)
    simp only [hf, Bool.false_eq_true, ↓reduceIte] at hP
    have e1 : up h m k j y' = P.apply (up h m k j (P.inv (y' - t'))) + up h m k j t' := by
      rw [← P.up_applyP h m k j hj, ← LevelsBridge.up_add h m k j hj, apply_inv', sub_add_cancel]
    rw [e1]
    exact hP

/-- **The Core's averaged configuration of a gauge field is transported** (Core `lem:average`(iv)
for the average of `def:average`, the ball of radius `r_G` and the logarithm `logU`):
`M(rV) = r'M(V)` for every configuration `V` with values in `G`, at which the ball and the
logarithm behave under the reversal at every loop (`Average.reversibleLoop_of_mem`). -/
theorem Mcfg_inBall_config {G : GaugeGroup N} {r : ℝ} (hr : G.IsLogRadius r) (j : ℕ) (hj : j < k)
    (t' : Site (nn h m k (j + 1))) {V : Config N (nn h m k j)} (hV : LatticeKappa.IsGField G V) :
    Mcfg h m k (Average.InBall r) Average.logU j (P.config (up h m k j t') V) =
      P.config t' (Mcfg h m k (Average.InBall r) Average.logU j V) :=
  P.Mcfg_config_of_avgG_neg j hj t' V fun _ _ _ ↦ avgZ_neg_of_loopsWith fun _ _ _ ↦
    Average.reversibleLoop_of_mem hr ((P.isGField_config _ hV).hol_mem _)
      ((P.isGField_config _ hV).hol_mem _)

end Level

/-! ### The holomorphic average at a reflected bond, from the source -/

variable {n : ℕ} [NeZero n]

/-- **The holomorphic average of the image of a reflected bond, from the source** (Core
`lem:average`(i), (iv)): `M(rX)(c') = M(X)(c)⁻¹` for the positive representative `c'` of the image
of a bond `c = (y, y + Le_μ)` with `ε_μ = -1`, when `log W⁻¹ = -log W` at the loops `W` of `c` at
`X`.  The bond `c'` is the image of the reversed bond `c⁻¹` (`avgG_config`), whose average is the
inverse (`avgZ_neg_of_loop`).  Upstream's `avgM_config_neg` asks the loops of `c'` at `rX` within
`1/4` of `1`. -/
theorem avgM_config_neg_of_LogM_inv (t y : Site n) (X : Config N n) (μ : Fin 4) (h : ℕ)
    (hf : P.neg μ = true)
    (hl : ∀ x Γ Γ', LogM ((((X.hol (lpath y μ (2 * h + 1) (offP h) (ordG h) x Γ Γ'))⁻¹ : GLN) :
      Mat)) = -LogM ((X.hol (lpath y μ (2 * h + 1) (offP h) (ordG h) x Γ Γ') : GLN) : Mat)) :
    avgM (P.config t X) (P.cNeg t y μ h) (P.σ μ) h = (avgM X y μ h)⁻¹ := by
  have hc : P.cNeg t y μ h = P.apply (ofs y (Pi.single μ ((2 * h + 1 : ℕ) : ℤ))) + t := by
    unfold cNeg
    rw [P.apply_ofs, P.intP_single, ofs_add_right]
    simp only [hf, ↓reduceIte]
  have e1 := P.avgG_config (fun _ ↦ True) (fun W ↦ LogM (W : Mat)) t
    (ofs y (Pi.single μ ((2 * h + 1 : ℕ) : ℤ))) X μ h (-((2 * h + 1 : ℕ) : ℤ))
  simp only [hf, ↓reduceIte, neg_neg] at e1
  rw [avgM_eq_avgG, avgM_eq_avgG, hc, e1]
  refine avgZ_neg_of_loop X y μ _ (offP h) (ordG h) (fun _ _ _ ↦ Iff.rfl) fun x Γ Γ' _ ↦ ?_
  have e : (((X.hol (segZ μ y ((2 * h + 1 : ℕ) : ℤ)))⁻¹ *
      (X.hol (lpathZ y μ ((2 * h + 1 : ℕ) : ℤ) (offP h) (ordG h) x Γ Γ'))⁻¹ *
        X.hol (segZ μ y ((2 * h + 1 : ℕ) : ℤ)) : GLN) : Mat) =
      Ad (X.hol (segZ μ y ((2 * h + 1 : ℕ) : ℤ)))⁻¹
        (((X.hol (lpathZ y μ ((2 * h + 1 : ℕ) : ℤ) (offP h) (ordG h) x Γ Γ'))⁻¹ : GLN) : Mat) := by
    simp only [Ad, Units.val_mul, inv_inv]
  rw [e, CoreLean.LogM_Ad]
  exact (congrArg _ (hl x Γ Γ')).trans (Ad_neg _ _)

/-! ### The relative averages near `B = 0` -/

/-- **The site factors are transported near `B = 0`, from one side** (`eq:site-factor`, the
remark after `def:grid-maps`): `v_{rV}(B')(ry) = v_V(B)(y)` for the transport `B'` of `B` at `V`,
when the transports from `y` at `V` are means.  Near `B = 0` the transports at `e^{iB} V` stay
means (`eventually_goodAt`) and are carried to `r(e^{iB} V) = e^{iB'} rV` (`moveC_config`,
`trans_config_of_goodAt`).  Upstream's `siteFactor_config` asks `GoodAt` at `rV` as well. -/
theorem siteFactor_config_of_goodAt (t y : Site n) (V : Config N n) (h : ℕ) (hg : GoodAt V y h) :
    ∀ᶠ B in 𝓝 (0 : Form1 N n),
      siteFactor (P.config t V) (RetainedUnit.isoForm P t V B) (P.apply y + t) h =
        siteFactor V B y h := by
  filter_upwards [eventually_goodAt hg] with B hB
  unfold siteFactor
  rw [← moveC_config]
  refine congrArg (fun Z ↦ expU ((((2 * h + 1 : ℕ) : ℂ) ^ 4)⁻¹ • Z)) ?_
  refine (Fintype.sum_equiv (P.ptsEquiv h) _ _ fun x ↦ ?_).symm
  simp only [ptsEquiv, Equiv.coe_fn_mk]
  rw [P.trans_config_of_goodAt t y (moveC V B) h x hB, P.trans_config_of_goodAt t y V h x hg]

/-- **`(1/i) log 𝓜` at a bond in a direction which is not reflected is transported near `B = 0`,
from one side** (`def:relative-average`, `lem:permuted-grid-maps`): the site factors at both ends
(`siteFactor_config_of_goodAt`) and the averages (`avgM_config`).  Upstream's `relLog_config` asks
the conditions `BondIso` at both sides. -/
theorem relLog_config_of_goodAt (t y : Site n) (V : Config N n) (μ : Fin 4) (h : ℕ)
    (hf : P.neg μ = false) (hg₀ : GoodAt V y h) (hg₁ : GoodAt V (cPlus y μ h) h) :
    ∀ᶠ B in 𝓝 (0 : Form1 N n),
      relLog (P.config t V) (RetainedUnit.isoForm P t V B) (P.apply y + t) (P.σ μ) h =
        relLog V B y μ h := by
  filter_upwards [P.siteFactor_config_of_goodAt t y V h hg₀,
    P.siteFactor_config_of_goodAt t (cPlus y μ h) V h hg₁] with B h0 h1
  unfold relLog relAvg
  rw [P.cPlus_iso t y μ h hf, h0, h1, ← moveC_config, P.avgM_config t y (moveC V B) μ h hf,
    P.avgM_config t y V μ h hf]

/-- **`(1/i) log 𝓜` at a bond in a reflected direction is transported near `B = 0`, from one
side** (`def:relative-average`, `lem:average`(i), `lem:permuted-grid-maps`):
`(1/i) log 𝓜_{rV}(B')(c') = -Ad_{M(V)(c)⁻¹} (1/i) log 𝓜_V(B)(c)` for the positive representative
`c'` of the image of `c`, at a configuration `V` with values in `G` whose transports from both ends
of `c` are means and whose loops of `c` lie in the ball of radius `r_G`.  The two ends are
exchanged, and `M(r(e^{iB}V))(c') = M(e^{iB}V)(c)⁻¹` near `B = 0`
(`avgM_config_neg_of_LogM_inv`: the logarithm is odd at the loops of `e^{iB} V` near `B = 0`,
`ContinuousAt.eventually_LogM_inv_eq_neg_of_mem`).  Upstream's `relLog_config_neg` asks the
conditions `BondIso` at both sides, with the loops of `c'` at `rV` within `1/4` of `1`. -/
theorem relLog_config_neg_of_goodAt {G : GaugeGroup N} {r : ℝ} (hr : G.IsLogRadius r)
    (t y : Site n) {V : Config N n} (hV : LatticeKappa.IsGField G V) (μ : Fin 4) (h : ℕ)
    (hf : P.neg μ = true) (hg₀ : GoodAt V y h) (hg₁ : GoodAt V (cPlus y μ h) h)
    (hl : LoopsGood V y μ h) (hin : LoopsIn (Average.InBall r) V y μ h) :
    ∀ᶠ B in 𝓝 (0 : Form1 N n),
      relLog (P.config t V) (RetainedUnit.isoForm P t V B) (P.cNeg t y μ h) (P.σ μ) h =
        -Ad (avgM V y μ h)⁻¹ (relLog V B y μ h) := by
  have hloops : ∀ᶠ B in 𝓝 (0 : Form1 N n), ∀ x Γ Γ',
      LogM (((((moveC V B).hol (lpath y μ (2 * h + 1) (offP h) (ordG h) x Γ Γ'))⁻¹ : GLN) :
        Mat)) =
        -LogM (((moveC V B).hol (lpath y μ (2 * h + 1) (offP h) (ordG h) x Γ Γ') : GLN) : Mat) := by
    simp only [eventually_all]
    intro x Γ Γ'
    have hc := (hol_analyticAt (fun B : Form1 N n ↦ moveC V B) (fun ν z ↦ moveC_analyticAt V 0 ν z)
      (lpath y μ (2 * h + 1) (offP h) (ordG h) x Γ Γ')).continuousAt
    refine hc.eventually_LogM_inv_eq_neg_of_mem hr ?_ ?_ <;> rw [moveC_zero]
    exacts [hV.hol_mem _, hin x Γ Γ']
  have hR : ∀ᶠ B in 𝓝 (0 : Form1 N n), ‖((relAvg V B y μ h : GLN) : Mat) - 1‖ < 1 / 4 := by
    have hc := (relAvg_differentiableAt_zero hg₀ hg₁ hl).continuousAt
    refine ContinuousAt.eventually_lt (hc.sub continuousAt_const).norm continuousAt_const ?_
    simp only [relAvg_zero, Units.val_one, sub_self, norm_zero]
    norm_num
  have hM0 : avgM (P.config t V) (P.cNeg t y μ h) (P.σ μ) h = (avgM V y μ h)⁻¹ :=
    P.avgM_config_neg_of_LogM_inv t y V μ h hf fun x Γ Γ' ↦
      Average.logU_inv_of_mem hr (hV.hol_mem _) (hin x Γ Γ')
  filter_upwards [hloops, hR, P.siteFactor_config_of_goodAt t y V h hg₀,
    P.siteFactor_config_of_goodAt t (cPlus y μ h) V h hg₁] with B hB hRB h0 h1
  have hMB := P.avgM_config_neg_of_LogM_inv t y (moveC V B) μ h hf hB
  have h1' : siteFactor (P.config t V) (RetainedUnit.isoForm P t V B) (P.cNeg t y μ h) h =
      siteFactor V B (cPlus y μ h) h := by
    rw [← P.iso_cPlus_neg t y μ h hf]
    exact h1
  have key : ∀ a b MB M : GLN, ((b⁻¹ * MB⁻¹ * a * M⁻¹⁻¹ : GLN) : Mat) =
      Ad M⁻¹ (((a⁻¹ * MB * b * M⁻¹)⁻¹ : GLN) : Mat) := by
    intro a b MB M
    rw [Ad, ← Units.val_mul, ← Units.val_mul]
    exact congrArg Units.val (by group)
  have hrel : ((relAvg (P.config t V) (RetainedUnit.isoForm P t V B) (P.cNeg t y μ h) (P.σ μ) h :
      GLN) : Mat) = Ad (avgM V y μ h)⁻¹ (((relAvg V B y μ h)⁻¹ : GLN) : Mat) := by
    unfold relAvg
    rw [P.cPlus_cNeg, h1', h0, ← moveC_config, hMB, hM0]
    exact key _ _ _ _
  unfold relLog
  rw [hrel, CoreLean.LogM_Ad, LogM_inv hRB.le, Ad_neg, smul_neg, ← Ad_smul]

/-- **`(1/i) log 𝓜` is transported near `B = 0`, from one side** (`def:relative-average`,
`def:grid-maps`(iii), `lem:permuted-grid-maps`): at the image `(cImg, σμ)` of a bond `c = (y, μ)`,
`(1/i) log 𝓜_{rV}(B') = w_c (1/i) log 𝓜_V(B)(c)`, the weight `w_c` being the identity where `r`
keeps the orientation of `c` and `-Ad_{M(V)(c)}⁻¹` where it reverses it, at a configuration with
values in `G` whose transports from both ends of `c` are means and whose loops of `c` lie in the
ball of radius `r_G` (`relLog_config_of_goodAt`, `relLog_config_neg_of_goodAt`). -/
theorem relLog_config_cImg_of_goodAt {G : GaugeGroup N} {r : ℝ} (hr : G.IsLogRadius r)
    (t y : Site n) {V : Config N n} (hV : LatticeKappa.IsGField G V) (μ : Fin 4) (h : ℕ)
    (hg₀ : GoodAt V y h) (hg₁ : GoodAt V (cPlus y μ h) h) (hl : LoopsGood V y μ h)
    (hin : LoopsIn (Average.InBall r) V y μ h) :
    ∀ᶠ B in 𝓝 (0 : Form1 N n),
      relLog (P.config t V) (RetainedUnit.isoForm P t V B) (P.cImg t y μ h) (P.σ μ) h =
        if P.neg μ then -Ad (avgM V y μ h)⁻¹ (relLog V B y μ h) else relLog V B y μ h := by
  by_cases hf : P.neg μ = true
  · simp only [cImg, hf, ↓reduceIte]
    exact P.relLog_config_neg_of_goodAt hr t y hV μ h hf hg₀ hg₁ hl hin
  · have hf' : P.neg μ = false := by simpa using hf
    simp only [cImg, hf', Bool.false_eq_true, ↓reduceIte]
    exact P.relLog_config_of_goodAt t y V μ h hf' hg₀ hg₁

end CoreLean.RetainedSmallField.SignedPerm
