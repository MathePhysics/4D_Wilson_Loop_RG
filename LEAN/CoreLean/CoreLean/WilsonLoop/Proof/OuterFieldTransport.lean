module

public import CoreLean.WilsonLoop.Core.BoundaryChange
public import CoreLean.WilsonLoop.Core.BoundaryTransport
public import CoreLean.WilsonLoop.Core.ProductRemainder
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Analytic.Units
public import CoreLean.WilsonLoop.GaugeGroup.ExponentRadius

/-!
# The transport of an outer field

[WL] (`Continuum Limit Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex`) `lem:outer-transport`.  The
outer field `σ` of an earlier step and its boundary field `h`, at a bond, are functions of pending
variables and of the background (`eq:slot-values`).  When the average of the background at the bond
changes from `m` to `m''`, the pair `(σ, h)` becomes (`eq:outer-transport`)

`h'' = (1/i) log(ρ⁻¹ e^{ih})`, `σ'' = (1/ig) log(e^{igσ} e^{iθh} e^{-iθh''})`, `ρ = m m''⁻¹`,

which makes sense at complex configurations.

## Main definitions

* `transportedBoundaryField ρ h`, `transportedOuterField g θ ρ σ h`: the fields `h''` and `σ''`.
* `outerSlotField g θ A' h`: the first formula of `eq:slot-values`.  The second one is
  `boundaryValue 1 1 m 𝔳` (Core `eq:boundary-field`).

## Main statements

* `lem:outer-transport`(i): `norm_transportedBoundaryField_sub_le`,
  `norm_transportedOuterField_sub_le`, `analyticAt_transportedBoundaryField`,
  `analyticAt_transportedOuterField`, and the values in `𝔤^c`, `transportedBoundaryField_mem_lieC`,
  `transportedOuterField_mem_lieC`.
* (ii): `transportedBoundaryField_boundaryValue`, `transportedOuterField_outerSlotField`.
* (iii): `transportedBoundaryField_conj`, `transportedOuterField_conj`, for every invertible matrix.
* (iv): `norm_LogM_mul_mul_le`.
* `exists_outerFieldTransport`: the lemma with its two constants, (i) and (iv).

## Implementation notes

* `LogM` is the series of the logarithm, with a junk value where it diverges.  The condition
  `|log ρ| ≤ c_T` of [WL] on an element of the domain of the chart is `‖ρ - 1‖ < 1` and
  `‖LogM ρ‖ ≤ c_T`.
* `h''` is the field `boundaryTransport` of Core `lem:boundary-transport` with trivial rotations
  (`transportedBoundaryField_eq_boundaryTransport`), from which it has its holomorphy, covariance
  and values.  The bound here is by `log ρ`, with the constant `2`.
* The norms are operator norms, as in the Core, and the numbers `c_T = 1/512` and `C_T = 5` of the
  bounds are absolute; the group enters only through the values in `𝔤^c`.  For the norm `|·|` of
  [WL], `|X| ≤ ‖X‖ ≤ √N |X|`, the bounds of (i) follow with constants which depend on `N`.

## References

* [WL] `lem:outer-transport`, `eq:outer-transport`, `eq:slot-values`.
* Core `lem:product`, `lem:boundary-transport`, `def:boundary-field`(iv).
-/

@[expose] public section

open Complex

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-! ### Products of two and three exponentials -/

/-- `(1/i) log(e^{iX} e^{iY}) = Ψ(X, Y)`. -/
theorem neg_I_smul_LogM_expU_mul (X Y : Mat) :
    (-I) • LogM ((expU (I • X) * expU (I • Y) : GLN) : Mat) = psi X Y := by
  rw [psi_eq_Log, inv_I, Units.val_mul, expU_val, expU_val]

/-- `(1/i) log(e^{iX} e^{iY} e^{iZ}) = Ψ(Ψ(X, Y), Z)` for `‖X‖ + ‖Y‖ < log 2`. -/
theorem neg_I_smul_LogM_expU_mul_mul {X Y : Mat} (h : ‖X‖ + ‖Y‖ < Real.log 2) (Z : Mat) :
    (-I) • LogM ((expU (I • X) * expU (I • Y) * expU (I • Z) : GLN) : Mat) =
      psi (psi X Y) Z := by
  rw [LatticeKappa.expU_mul_expU h, neg_I_smul_LogM_expU_mul]

/-- `‖Ψ(X, Y)‖ ≤ (1 + 64 ‖Y‖) ‖X‖ + ‖Y‖` for `‖X‖, ‖Y‖ ≤ 1/8`. -/
theorem norm_psi_le_mul_add {X Y : Mat} (hX : ‖X‖ ≤ 1 / 8) (hY : ‖Y‖ ≤ 1 / 8) :
    ‖psi X Y‖ ≤ (1 + 64 * ‖Y‖) * ‖X‖ + ‖Y‖ := by
  linarith [norm_psi_sub_right_le_mul hX hY, norm_le_insert' (psi X Y) Y]

/-- **[WL] `lem:outer-transport`(iv)**: `‖log(e^{iX₁} e^{iX₂} e^{iX₃})‖ ≤ 2 (‖X₁‖ + ‖X₂‖ + ‖X₃‖)`
for matrices of norm at most `2 c_T = 1/256`. -/
theorem norm_LogM_mul_mul_le {X₁ X₂ X₃ : Mat} (h₁ : ‖X₁‖ ≤ 1 / 256) (h₂ : ‖X₂‖ ≤ 1 / 256)
    (h₃ : ‖X₃‖ ≤ 1 / 256) :
    ‖LogM ((expU (I • X₁) * expU (I • X₂) * expU (I • X₃) : GLN) : Mat)‖ ≤
      2 * (‖X₁‖ + ‖X₂‖ + ‖X₃‖) := by
  have k1 := norm_psi_le_mul_add (h₁.trans (by norm_num)) (h₂.trans (by norm_num))
  have n1 := norm_nonneg X₁
  have n2 := norm_nonneg X₂
  have n3 := norm_nonneg X₃
  have k2 : ‖psi X₁ X₂‖ ≤ 5 / 4 * ‖X₁‖ + ‖X₂‖ := by nlinarith
  have k3 := norm_psi_le_mul_add (X := psi X₁ X₂) (Y := X₃) (by linarith) (h₃.trans (by norm_num))
  have k4 : ‖psi (psi X₁ X₂) X₃‖ ≤ 5 / 4 * ‖psi X₁ X₂‖ + ‖X₃‖ := by
    nlinarith [norm_nonneg (psi X₁ X₂)]
  rw [← neg_I_smul_LogM_expU_mul_mul (by linarith [Real.log_two_gt_d9]), norm_smul, norm_neg,
    norm_I, one_mul] at k4
  linarith

/-! ### The transported pair -/

/-- **The transported boundary field** `h'' = (1/i) log(ρ⁻¹ e^{ih})` ([WL] `eq:outer-transport`). -/
def transportedBoundaryField (ρ : GLN) (h : Mat) : Mat :=
  (-I) • LogM ((ρ⁻¹ * expU (I • h) : GLN) : Mat)

/-- **The transported outer field** `σ'' = (1/ig) log(e^{igσ} e^{iθh} e^{-iθh''})` ([WL]
`eq:outer-transport`). -/
def transportedOuterField (g θ : ℝ) (ρ : GLN) (σ h : Mat) : Mat :=
  (g : ℂ)⁻¹ • (-I) • LogM ((expU (I • (g : ℂ) • σ) * expU (I • (θ : ℂ) • h) *
    expU (I • -((θ : ℂ) • transportedBoundaryField ρ h)) : GLN) : Mat)

/-- `h''` is the transported boundary field of Core `lem:boundary-transport` with trivial rotations
at the ends of the bond. -/
theorem transportedBoundaryField_eq_boundaryTransport (ρ : GLN) (h : Mat) :
    transportedBoundaryField ρ h = boundaryTransport ρ⁻¹ 1 1 1 h := by
  simp [transportedBoundaryField, boundaryTransport]

section Bounds

variable {g θ : ℝ} {ρ : (Matrix (Fin N) (Fin N) ℂ)ˣ} {σ h : Matrix (Fin N) (Fin N) ℂ}

/-- `ρ⁻¹ = e^{-iZ}` for `Z = (1/i) log ρ`. -/
private theorem inv_eq_expU_of_norm_sub_one_lt (hρ : ‖(ρ : Mat) - 1‖ < 1) :
    ρ⁻¹ = expU (I • -((-I) • LogM (ρ : Mat))) := by
  rw [smul_neg, ← expU_inv, inv_inj]
  ext1
  rw [expU_val, smul_smul, mul_neg, I_mul_I, neg_neg, one_smul, exp_LogM hρ]

/-- `h'' = Ψ(-Z, h)` for `ρ = e^{iZ}`, `Z = (1/i) log ρ`. -/
theorem transportedBoundaryField_eq_psi (hρ : ‖(ρ : Mat) - 1‖ < 1) (h : Mat) :
    transportedBoundaryField ρ h = psi (-((-I) • LogM (ρ : Mat))) h := by
  rw [transportedBoundaryField, inv_eq_expU_of_norm_sub_one_lt hρ, neg_I_smul_LogM_expU_mul]

/-- `g σ'' = Ψ(Ψ(gσ, θh), -θh'')`. -/
theorem ofReal_smul_transportedOuterField (hg : g ≠ 0)
    (hσ : ‖(g : ℂ) • σ‖ + ‖(θ : ℂ) • h‖ < Real.log 2) :
    (g : ℂ) • transportedOuterField g θ ρ σ h =
      psi (psi ((g : ℂ) • σ) ((θ : ℂ) • h)) (-((θ : ℂ) • transportedBoundaryField ρ h)) := by
  rw [transportedOuterField, smul_inv_smul₀ (by exact_mod_cast hg),
    neg_I_smul_LogM_expU_mul_mul hσ]

/-- **`‖h'' - h‖ ≤ 2 ‖log ρ‖`** ([WL] `lem:outer-transport`(i)). -/
theorem norm_transportedBoundaryField_sub_le (hh : ‖h‖ ≤ 1 / 128) (hρ : ‖(ρ : Mat) - 1‖ < 1)
    (hρ' : ‖LogM (ρ : Mat)‖ ≤ 1 / 128) :
    ‖transportedBoundaryField ρ h - h‖ ≤ 2 * ‖LogM (ρ : Mat)‖ := by
  have hZ : ‖-((-I) • LogM (ρ : Mat))‖ = ‖LogM (ρ : Mat)‖ := by
    rw [norm_neg, norm_smul, norm_neg, norm_I, one_mul]
  have k := norm_psi_sub_right_le_mul (hZ.trans_le (hρ'.trans (by norm_num)))
    (hh.trans (by norm_num : (1 / 128 : ℝ) ≤ 1 / 8))
  rw [hZ] at k
  rw [transportedBoundaryField_eq_psi hρ]
  nlinarith [norm_nonneg (LogM (ρ : Mat))]

private theorem norm_ofReal_smul_le_of_mem (hθ : θ ∈ Set.Icc (0 : ℝ) 1) (Z : Mat) :
    ‖(θ : ℂ) • Z‖ ≤ ‖Z‖ := by
  rw [norm_smul, norm_real, Real.norm_of_nonneg hθ.1]
  exact mul_le_of_le_one_left (norm_nonneg _) hθ.2

private theorem norm_ofReal_smul_of_pos (hg : 0 < g) (Z : Mat) : ‖(g : ℂ) • Z‖ = g * ‖Z‖ := by
  rw [norm_smul, norm_real, Real.norm_of_nonneg hg.le]

/-- **`g ‖σ'' - σ‖ ≤ 5 ‖log ρ‖`** ([WL] `lem:outer-transport`(i)). -/
theorem norm_transportedOuterField_sub_le (hg : 0 < g) (hθ : θ ∈ Set.Icc (0 : ℝ) 1)
    (hσ : g * ‖σ‖ ≤ 1 / 128) (hh : ‖h‖ ≤ 1 / 128) (hρ : ‖(ρ : Mat) - 1‖ < 1)
    (hρ' : ‖LogM (ρ : Mat)‖ ≤ 1 / 128) :
    g * ‖transportedOuterField g θ ρ σ h - σ‖ ≤ 5 * ‖LogM (ρ : Mat)‖ := by
  have hlog := Real.log_two_gt_d9
  have k0 := norm_transportedBoundaryField_sub_le hh hρ hρ'
  set h'' := transportedBoundaryField ρ h with hh''
  have kσ : ‖(g : ℂ) • σ‖ ≤ 1 / 128 := (norm_ofReal_smul_of_pos hg σ).trans_le hσ
  have kh : ‖(θ : ℂ) • h‖ ≤ 1 / 128 := (norm_ofReal_smul_le_of_mem hθ h).trans hh
  have kh'' : ‖(θ : ℂ) • h''‖ ≤ 3 / 128 :=
    (norm_ofReal_smul_le_of_mem hθ h'').trans (by linarith [norm_le_insert' h'' h])
  have kP : ‖psi ((g : ℂ) • σ) ((θ : ℂ) • h)‖ ≤ 3 / 128 :=
    (norm_psi_le_mul (by linarith)).trans (by linarith)
  set P := psi ((g : ℂ) • σ) ((θ : ℂ) • h) with hP
  have eσ : psi P (-((θ : ℂ) • h)) = (g : ℂ) • σ := RetainedUnit.psi_psi_neg (by linarith)
  have k := norm_psi_sub_psi_sub_sub_le (X := P) (Y := -((θ : ℂ) • h)) (X' := P)
    (Y' := -((θ : ℂ) • h'')) (by linarith) (by rw [norm_neg]; linarith) (by linarith)
    (by rw [norm_neg]; linarith)
  have eD : ‖-((θ : ℂ) • h'') - -((θ : ℂ) • h)‖ ≤ 2 * ‖LogM (ρ : Mat)‖ := by
    rw [neg_sub_neg, ← smul_sub]
    exact (norm_ofReal_smul_le_of_mem hθ _).trans (by rwa [norm_sub_rev])
  rw [eσ, sub_self, sub_zero, norm_zero, mul_zero, zero_add] at k
  have k1 := norm_le_insert' (psi P (-((θ : ℂ) • h'')) - (g : ℂ) • σ)
    (-((θ : ℂ) • h'') - -((θ : ℂ) • h))
  have k2 : ‖P‖ * ‖-((θ : ℂ) • h'') - -((θ : ℂ) • h)‖ ≤ 3 / 128 * (2 * ‖LogM (ρ : Mat)‖) := by
    gcongr
  rw [← norm_ofReal_smul_of_pos hg, smul_sub,
    ofReal_smul_transportedOuterField hg.ne' (by linarith)]
  linarith

/-- `h''` has its values in `𝔤^c` ([WL] `lem:outer-transport`). -/
theorem transportedBoundaryField_mem_lieC {G : GaugeGroup N} (hG : G.LieInput) {r : ℝ}
    (hr : G.IsExponentRadius r) (hh : h ∈ G.lieC) (hhn : ‖h‖ ≤ 1 / 128)
    (hρG : ρ ∈ G.complexified ⊔ G.carrier) (hρ : ‖(ρ : Mat) - 1‖ ≤ r)
    (hρ' : ‖LogM (ρ : Mat)‖ ≤ 1 / 128) : transportedBoundaryField ρ h ∈ G.lieC := by
  have hZ := hr.mem_lieC ρ hρG hρ
  rw [one_div, inv_I] at hZ
  rw [transportedBoundaryField_eq_psi (hρ.trans_lt hr.lt_one)]
  refine psi_mem_lieC hG ((GaugeGroup.lieCSubmodule hG).neg_mem hZ) hh ?_
    (hhn.trans_lt (by norm_num))
  rw [norm_neg, norm_smul, norm_neg, norm_I, one_mul]
  exact hρ'.trans_lt (by norm_num)

/-- `σ''` has its values in `𝔤^c` ([WL] `lem:outer-transport`). -/
theorem transportedOuterField_mem_lieC {G : GaugeGroup N} (hG : G.LieInput) {r : ℝ}
    (hr : G.IsExponentRadius r) (hg : 0 < g) (hθ : θ ∈ Set.Icc (0 : ℝ) 1) (hσ : σ ∈ G.lieC)
    (hσn : g * ‖σ‖ ≤ 1 / 128) (hh : h ∈ G.lieC) (hhn : ‖h‖ ≤ 1 / 128)
    (hρG : ρ ∈ G.complexified ⊔ G.carrier) (hρ : ‖(ρ : Mat) - 1‖ ≤ r)
    (hρ' : ‖LogM (ρ : Mat)‖ ≤ 1 / 128) : transportedOuterField g θ ρ σ h ∈ G.lieC := by
  have hlog := Real.log_two_gt_d9
  have k0 := norm_transportedBoundaryField_sub_le hhn (hρ.trans_lt hr.lt_one) hρ'
  have k1 := transportedBoundaryField_mem_lieC hG hr hh hhn hρG hρ hρ'
  have kσ : ‖(g : ℂ) • σ‖ ≤ 1 / 128 := (norm_ofReal_smul_of_pos hg σ).trans_le hσn
  have kh : ‖(θ : ℂ) • h‖ ≤ 1 / 128 := (norm_ofReal_smul_le_of_mem hθ h).trans hhn
  have kh'' : ‖(θ : ℂ) • transportedBoundaryField ρ h‖ ≤ 3 / 128 :=
    (norm_ofReal_smul_le_of_mem hθ _).trans
      (by linarith [norm_le_insert' (transportedBoundaryField ρ h) h])
  have kP : ‖psi ((g : ℂ) • σ) ((θ : ℂ) • h)‖ ≤ 3 / 128 :=
    (norm_psi_le_mul (by linarith)).trans (by linarith)
  let V := GaugeGroup.lieCSubmodule hG
  have k := psi_mem_lieC hG (psi_mem_lieC hG (V.smul_mem (g : ℂ) hσ) (V.smul_mem (θ : ℂ) hh)
    (by linarith) (by linarith)) (V.neg_mem (V.smul_mem (θ : ℂ) k1)) (by linarith)
    (by rw [norm_neg]; linarith)
  rw [← ofReal_smul_transportedOuterField hg.ne' (by linarith)] at k
  have k2 := V.smul_mem (g : ℂ)⁻¹ k
  rwa [inv_smul_smul₀ (by exact_mod_cast hg.ne')] at k2

end Bounds

/-! ### The holomorphy -/

section Analytic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {g θ : ℝ}
  {ρ : E → (Matrix (Fin N) (Fin N) ℂ)ˣ} {σ h : E → Matrix (Fin N) (Fin N) ℂ} {e₀ : E}

/-- **`h''` is a holomorphic function of `(h, ρ)`** ([WL] `lem:outer-transport`(i)), along families
which are analytic at a point. -/
theorem analyticAt_transportedBoundaryField (hρa : AnalyticAt ℂ (fun e ↦ (ρ e : Mat)) e₀)
    (hha : AnalyticAt ℂ h e₀) (hh : ‖h e₀‖ ≤ 1 / 128) (hρ : ‖(ρ e₀ : Mat) - 1‖ < 1)
    (hρ' : ‖LogM (ρ e₀ : Mat)‖ ≤ 1 / 128) :
    AnalyticAt ℂ (fun e ↦ transportedBoundaryField (ρ e) (h e)) e₀ := by
  -- `ρ⁻¹ e^{ih}` is a product of two exponentials of small matrices at `e₀`
  have hnear : ‖(((ρ e₀)⁻¹ * expU (I • h e₀) : GLN) : Mat) - 1‖ < 1 := by
    rw [inv_eq_expU_of_norm_sub_one_lt hρ, Units.val_mul, expU_val, expU_val]
    refine BakerCampbellHausdorff.norm_exp_mul_exp_sub_one_lt ℂ ?_
    rw [CoreLean.norm_I_smul, CoreLean.norm_I_smul, norm_neg, norm_smul, norm_neg, norm_I, one_mul]
    linarith [Real.log_two_gt_d9]
  simp only [transportedBoundaryField_eq_boundaryTransport]
  exact analyticAt_boundaryTransport hρa.val_units_inv (by simpa using analyticAt_const)
    (by simpa using analyticAt_const) (by simpa using analyticAt_const) hha (by simpa using hnear)

/-- **`σ''` is a holomorphic function of `(σ, h, ρ)`** ([WL] `lem:outer-transport`(i)), along
families which are analytic at a point. -/
theorem analyticAt_transportedOuterField (hg : 0 < g) (hθ : θ ∈ Set.Icc (0 : ℝ) 1)
    (hρa : AnalyticAt ℂ (fun e ↦ (ρ e : Mat)) e₀) (hσa : AnalyticAt ℂ σ e₀)
    (hha : AnalyticAt ℂ h e₀) (hσ : g * ‖σ e₀‖ ≤ 1 / 128) (hh : ‖h e₀‖ ≤ 1 / 128)
    (hρ : ‖(ρ e₀ : Mat) - 1‖ < 1) (hρ' : ‖LogM (ρ e₀ : Mat)‖ ≤ 1 / 128) :
    AnalyticAt ℂ (fun e ↦ transportedOuterField g θ (ρ e) (σ e) (h e)) e₀ := by
  have hlog := Real.log_two_gt_d9
  have ha'' := analyticAt_transportedBoundaryField hρa hha hh hρ hρ'
  have k0 := norm_transportedBoundaryField_sub_le hh hρ hρ'
  have kσ : ‖(g : ℂ) • σ e₀‖ ≤ 1 / 128 := (norm_ofReal_smul_of_pos hg _).trans_le hσ
  have kh : ‖(θ : ℂ) • h e₀‖ ≤ 1 / 128 := (norm_ofReal_smul_le_of_mem hθ _).trans hh
  have kh'' : ‖(θ : ℂ) • transportedBoundaryField (ρ e₀) (h e₀)‖ ≤ 3 / 128 :=
    (norm_ofReal_smul_le_of_mem hθ _).trans
      (by linarith [norm_le_insert' (transportedBoundaryField (ρ e₀) (h e₀)) (h e₀)])
  have kP := norm_psi_le_mul (X := (g : ℂ) • σ e₀) (Y := (θ : ℂ) • h e₀) (by linarith)
  have ha₁ : AnalyticAt ℂ (fun e ↦ (g : ℂ) • σ e) e₀ := hσa.fun_const_smul
  have ha₂ : AnalyticAt ℂ (fun e ↦ (θ : ℂ) • h e) e₀ := hha.fun_const_smul
  have hev : ∀ᶠ e in nhds e₀, ‖(g : ℂ) • σ e‖ + ‖(θ : ℂ) • h e‖ < Real.log 2 :=
    (ha₁.continuousAt.norm.add ha₂.continuousAt.norm).eventually_lt continuousAt_const
      (show ‖(g : ℂ) • σ e₀‖ + ‖(θ : ℂ) • h e₀‖ < Real.log 2 by linarith)
  have hP : AnalyticAt ℂ (fun e ↦ psi ((g : ℂ) • σ e) ((θ : ℂ) • h e)) e₀ :=
    (analyticOnNhd_psi ((g : ℂ) • σ e₀, (θ : ℂ) • h e₀) hev.self_of_nhds).comp₂ ha₁ ha₂
  have ha₃ : AnalyticAt ℂ (fun e ↦ -((θ : ℂ) • transportedBoundaryField (ρ e) (h e))) e₀ :=
    ha''.fun_const_smul.neg
  have hall := ((analyticOnNhd_psi (psi ((g : ℂ) • σ e₀) ((θ : ℂ) • h e₀),
    -((θ : ℂ) • transportedBoundaryField (ρ e₀) (h e₀)))
      (by rw [Set.mem_ofPred_eq, norm_neg]; linarith)).comp₂ hP ha₃).fun_const_smul (c := (g : ℂ)⁻¹)
  refine hall.congr (hev.mono fun e he ↦ ?_)
  change (g : ℂ)⁻¹ • psi (psi ((g : ℂ) • σ e) ((θ : ℂ) • h e)) _ = _
  rw [← ofReal_smul_transportedOuterField hg.ne' he, inv_smul_smul₀ (by exact_mod_cast hg.ne')]

end Analytic

/-! ### The covariance -/

/-- `(1/i) log(v W v⁻¹) = Ad_v((1/i) log W)`. -/
private theorem neg_I_smul_LogM_conj (v W : GLN) :
    (-I) • LogM ((v * W * v⁻¹ : GLN) : Mat) = Ad v ((-I) • LogM (W : Mat)) := by
  rw [Ad_smul, ← LogM_Ad, Units.val_mul, Units.val_mul, Ad]

/-- **[WL] `lem:outer-transport`(iii) for `h''`**, for every invertible matrix `v` and without a
condition of smallness. -/
theorem transportedBoundaryField_conj (v ρ : GLN) (h : Mat) :
    transportedBoundaryField (v * ρ * v⁻¹) (Ad v h) = Ad v (transportedBoundaryField ρ h) := by
  simpa [transportedBoundaryField_eq_boundaryTransport, mul_assoc] using
    boundaryTransport_conj ρ⁻¹ 1 1 1 v v h

/-- **[WL] `lem:outer-transport`(iii) for `σ''`**, for every invertible matrix `v` and without a
condition of smallness. -/
theorem transportedOuterField_conj (g θ : ℝ) (v ρ : GLN) (σ h : Mat) :
    transportedOuterField g θ (v * ρ * v⁻¹) (Ad v σ) (Ad v h) =
      Ad v (transportedOuterField g θ ρ σ h) := by
  have e (X Y Z : GLN) : v * X * v⁻¹ * (v * Y * v⁻¹) * (v * Z * v⁻¹) = v * (X * Y * Z) * v⁻¹ := by
    group
  rw [transportedOuterField, transportedOuterField, transportedBoundaryField_conj, Ad_smul v,
    ← neg_I_smul_LogM_conj, ← e]
  simp only [← Ad_smul, ← Ad_neg, ← expU_conj]

/-! ### The values of the slots -/

/-- **The outer field as a function of the pending variable `A'` and the boundary field `h`** ([WL]
`eq:slot-values`): `σ = (1/ig) log(e^{igA'} e^{-iθh})`, the change of variables `Ψ_{n+1}(A'; h)` of
Core `def:boundary-field`(iv) at a bond (`outerSlotField_val`). -/
def outerSlotField (g θ : ℝ) (A' h : Mat) : Mat :=
  (g : ℂ)⁻¹ • psi ((g : ℂ) • A') (-((θ : ℂ) • h))

/-- At fields with values in `𝔤` the outer field is the map `boundaryShift` of the change of
variables of a step (Core `def:boundary-field`(iv)). -/
theorem outerSlotField_val {G : GaugeGroup N} {hG : G.LieInput} {g θ : ℝ}
    {X H : GaugeGroup.LieSpace hG}
    (h : |g| * ‖GaugeGroup.LieSpace.val X‖ + |θ| * ‖GaugeGroup.LieSpace.val H‖ < 1 / 10) :
    outerSlotField g θ (GaugeGroup.LieSpace.val X) (GaugeGroup.LieSpace.val H) =
      GaugeGroup.LieSpace.val (boundaryShift hG g θ H X) := by
  have e (t : ℝ) (Z : Mat) : (t : ℂ) • Z = t • Z := Complex.coe_smul t Z
  rw [boundaryShift, map_smul, GaugeGroup.LieSpace.val_psi (by simpa [norm_smul] using h), map_neg,
    map_smul, map_smul, outerSlotField, e, e, ← ofReal_inv, e]

/-- **[WL] `lem:outer-transport`(ii) for the boundary field**: the transport by `ρ = m m''⁻¹` takes
the boundary field `(1/i) log(m 𝔳⁻¹)` at the average `m` to that at the average `m''`, if `m 𝔳⁻¹`
lies in the domain of the logarithm. -/
theorem transportedBoundaryField_boundaryValue {m 𝔳 : GLN}
    (hm : ‖((m * 𝔳⁻¹ : GLN) : Mat) - 1‖ < 1) (m'' : GLN) :
    transportedBoundaryField (m * m''⁻¹) (boundaryValue 1 1 m 𝔳) = boundaryValue 1 1 m'' 𝔳 := by
  simpa [transportedBoundaryField, boundaryTransport, Ad_one] using
    (boundaryValue_eq_Ad_boundaryTransport m'' m 1 1 𝔳 hm).symm

/-- **[WL] `lem:outer-transport`(ii) for the outer field**: with the same pending variables `A'`,
`θ` and `𝔳`, the transport by `ρ = m m''⁻¹` takes the outer field at the average `m` to that at
the average `m''`.  In [WL] `m = M^j(U)(b)` and `m'' = M^j(U'')(b)`.  The conditions `hm` and `hA`
say that the two logarithms of `eq:slot-values` at `m` are those of matrices in the domain of the
logarithm; `hA` holds if `‖gA'‖ + ‖θh‖ < log 2`
(`BakerCampbellHausdorff.norm_exp_mul_exp_sub_one_lt`). -/
theorem transportedOuterField_outerSlotField {g θ : ℝ} (hg : g ≠ 0) {A' : Mat} {m 𝔳 : GLN}
    (hm : ‖((m * 𝔳⁻¹ : GLN) : Mat) - 1‖ < 1)
    (hA : ‖((expU (I • (g : ℂ) • A') * expU (I • -((θ : ℂ) • boundaryValue 1 1 m 𝔳)) : GLN) : Mat)
      - 1‖ < 1) (m'' : GLN) :
    transportedOuterField g θ (m * m''⁻¹) (outerSlotField g θ A' (boundaryValue 1 1 m 𝔳))
        (boundaryValue 1 1 m 𝔳) =
      outerSlotField g θ A' (boundaryValue 1 1 m'' 𝔳) := by
  -- `e^{igσ} = e^{igA'} e^{-iθh}`, the exponential of a logarithm
  have e : expU (I • psi ((g : ℂ) • A') (-((θ : ℂ) • boundaryValue 1 1 m 𝔳))) =
      expU (I • (g : ℂ) • A') * expU (I • -((θ : ℂ) • boundaryValue 1 1 m 𝔳)) := by
    ext1
    rw [← neg_I_smul_LogM_expU_mul, expU_val, smul_smul, mul_neg, I_mul_I, neg_neg, one_smul,
      exp_LogM hA]
  rw [transportedOuterField, transportedBoundaryField_boundaryValue hm, outerSlotField,
    smul_inv_smul₀ (by exact_mod_cast hg), e, outerSlotField, ← neg_I_smul_LogM_expU_mul]
  congr 5
  rw [smul_neg, ← expU_inv, inv_mul_cancel_right]

/-! ### The lemma with its constants -/

/-- **[WL] `lem:outer-transport`**, the parts (i) (the bounds and the values in `𝔤^c`) and (iv) with
the numbers `c_T` and `C_T` of the group.  The holomorphy of (i) and the parts (ii) and (iii) hold
for the same `c_T ≤ 1/512`, by `analyticAt_transportedOuterField`,
`transportedOuterField_outerSlotField` and `transportedOuterField_conj`. -/
theorem exists_outerFieldTransport (G : GaugeGroup N) [CompactSpace G.carrier] :
    ∃ cT ∈ Set.Ioc (0 : ℝ) (1 / 512), ∃ CT : ℝ, 1 ≤ CT ∧
      (∀ g : ℝ, 0 < g → ∀ θ ∈ Set.Icc (0 : ℝ) 1, ∀ σ ∈ G.lieC, ∀ h ∈ G.lieC,
        ∀ ρ ∈ G.complexified ⊔ G.carrier, g * ‖σ‖ ≤ cT → ‖h‖ ≤ cT → ‖(ρ : Mat) - 1‖ < 1 →
        ‖LogM (ρ : Mat)‖ ≤ cT →
          transportedBoundaryField ρ h ∈ G.lieC ∧ transportedOuterField g θ ρ σ h ∈ G.lieC ∧
          ‖transportedBoundaryField ρ h - h‖ ≤ CT * ‖LogM (ρ : Mat)‖ ∧
          g * ‖transportedOuterField g θ ρ σ h - σ‖ ≤ CT * ‖LogM (ρ : Mat)‖) ∧
      ∀ X₁ X₂ X₃ : Mat, ‖X₁‖ ≤ 2 * cT → ‖X₂‖ ≤ 2 * cT → ‖X₃‖ ≤ 2 * cT →
        ‖LogM ((expU (I • X₁) * expU (I • X₂) * expU (I • X₃) : GLN) : Mat)‖ ≤
          2 * (‖X₁‖ + ‖X₂‖ + ‖X₃‖) := by
  obtain ⟨r, hr⟩ := G.exists_isExponentRadius
  have hG := G.lieInput_of_compactSpace
  have hcT : min (1 / 512) (r / 2) ≤ 1 / 512 := min_le_left _ _
  refine ⟨min (1 / 512) (r / 2), ⟨lt_min (by norm_num) (half_pos hr.pos), hcT⟩, 5, by norm_num,
    fun g hg θ hθ σ hσ h hh ρ hρG hσn hhn hρ hρ' ↦ ?_, fun X₁ X₂ X₃ h₁ h₂ h₃ ↦
      norm_LogM_mul_mul_le (by linarith) (by linarith) (by linarith)⟩
  have hρr : ‖(ρ : Mat) - 1‖ ≤ r := by
    have k := BakerCampbellHausdorff.norm_exp_sub_one_le ℂ (LogM (ρ : Mat))
    have k' := Real.abs_exp_sub_one_le (x := ‖LogM (ρ : Mat)‖)
      (by rw [abs_of_nonneg (norm_nonneg _)]; linarith)
    rw [exp_LogM hρ] at k
    rw [abs_of_nonneg (norm_nonneg _)] at k'
    linarith [le_abs_self (Real.exp ‖LogM (ρ : Mat)‖ - 1), min_le_right (1 / 512) (r / 2)]
  have k1 : g * ‖σ‖ ≤ 1 / 128 := by linarith
  have k2 : ‖h‖ ≤ 1 / 128 := by linarith
  have k3 : ‖LogM (ρ : Mat)‖ ≤ 1 / 128 := by linarith
  exact ⟨transportedBoundaryField_mem_lieC hG hr hh k2 hρG hρr k3,
    transportedOuterField_mem_lieC hG hr hg hθ hσ k1 hh k2 hρG hρr k3,
    (norm_transportedBoundaryField_sub_le k2 hρ k3).trans (by gcongr; norm_num),
    norm_transportedOuterField_sub_le hg hθ k1 k2 hρ k3⟩

end CoreLean.WilsonLoop
