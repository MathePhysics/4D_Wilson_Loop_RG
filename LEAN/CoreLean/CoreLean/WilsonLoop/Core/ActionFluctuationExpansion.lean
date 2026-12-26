module

public import CoreLean.WilsonLoop.Core.StepActionChange
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Calculus.FDeriv.TaylorTwo

/-!
# The expansion of the action in the fluctuation — `eq:action-fluctuation`

In the setting of a step (Core, `Continuum Limit Drafts/BALABAN_CORE.tex`, `def:step-setting`),
let `B'` be a function on the bonds `𝖻(𝒪)` of the unit lattice with values in `𝔤`, and
`V_n = e^{iB'}V^{(n)}` the moved field of the layer `n`.  `prop:action-fluctuation` expands the
action of the minimal configuration `U_n(V_n)` of the old sequence in the constraint field
`𝔟 = a_n⁻¹ B'`:

`A(U_n(V_n)) = A(U_{n+1}) + ⟨H₁𝔟, J(U_{n+1})⟩ + ½ ⟨H₁𝔟, (Δ(U_{n+1}) - Δ'_π - Δ^{(2)}_π) H₁𝔟⟩ + 𝖶(𝔟)`

(`eq:action-fluctuation`), with `𝖶` holomorphic and vanishing to the third order at `𝔟 = 0`.  At
the background `RD^*H₁ = 0`, and `eq:unit-first-term` writes the quadratic term as
`½ ⟨𝔟, ((QG₁Q^*)⁻¹ - 𝖺) 𝔟⟩`, the first term of the form of the unit lattice (`unitFormBlock`).

This file states the expansion (`exists_stepMovedAction_expansion`, not proved here) and reads
off the derivatives of the first and the second order of the action at `B' = 0`, the inputs of the
proof of `lem:remainder-local`(i).

## Main definitions

* `DomainSeq.stepFineMove`: a function on `𝖻(𝒪)` as a move of the field of the layer `n`, zero off
  `𝖻(𝒪)`.
* `DomainSeq.stepMovedAction`: `A(U_n(e^{iB'}V^{(n)}))`, the action of the minimal configuration
  of the old sequence for the moved data.
* `UnitFormData.currentPairing`: the linear form `B ↦ ⟨H₁ B, 𝐉⟩` of a unit lattice.

## Main statements

* `DomainSeq.stepMove_eq_stepFineMove`, `DomainSeq.stepActionChange_eq_stepMovedAction`: the move
  of the coordinates is `B'_W(gA)` on `𝖻(𝒪)`, and `E(g; A)` is the moved action at it, less
  `A(U_{n+1})`, plus the gauge fixing.
* `UnitFormData.unitFormCurrent_apply_eq_currentPairing`: the second term of the form of the unit
  lattice is `⟨H₁ h C̃^{(2)}(B, B'), 𝐉⟩`.
* `DomainSeq.exists_stepMovedAction_expansion`: **`eq:action-fluctuation`** (stated, not proved).
* `DomainSeq.exists_stepMovedAction_taylor`: the moved action is of class `C²` at `0`, with the
  derivative `Re ⟨H₁𝔟, J⟩` and the second derivative `Re ⟨𝔟, ((QG₁Q^*)⁻¹ - 𝖺) 𝔟⟩` on the diagonal.

## Implementation notes

* **The statement.**  `eq:action-fluctuation` is stated for real `B'` near `0`, with the remainder
  `𝖶` read on the real moves: a real analytic function which is `O(‖B'‖³)`, as the restriction of a
  holomorphic function vanishing to the third order.  The quadratic term is written with
  `eq:unit-first-term` and `RD^*H₁ = 0` at the background (`thm:landau-operators`(iv)), the form
  in which `lem:remainder-local`(i) reads it.  The operators are those of upstream's model of the
  old sequence at the pair `(U_{n+1}, J(U_{n+1}))` (`DomainSeq.stepBackgroundData`), and the
  statement holds for every transport rule (the axial gauge of `U_{n+1}`).
* **Upstream.**  Upstream proves the expansion at one chart of the old sequence, with its own
  operators (`RetainedUnit.action_fluctuation_step_abc`, `prop:action-fluctuation` (a)–(c)); the
  bridge from it to the statement here is the proof of `exists_stepMovedAction_expansion`.

## References

* Core, `prop:action-fluctuation`, `eq:action-fluctuation`, `eq:fluctuation-potential`,
  `def:unit-form`, `eq:unit-form`, `eq:unit-first-term`, `thm:landau-operators`(iv),
  `lem:remainder-local`(i).
-/

@[expose] public section

open Finset Asymptotics Filter

open scoped Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean.WilsonLoop

variable {N : ℕ}

open _root_.CoreLean.GaugeGroup

/-! ### The pairing with the current -/

namespace UnitFormData

open SequenceAverages ConcretePairing PairConcrete

variable [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) {L m : ℕ} (d : UnitFormData N L m)

/-- **The pairing `B ↦ ⟨H₁ B, 𝐉⟩`** (Core, `eq:action-fluctuation`, `eq:unit-form`) of a form
`B` of the unit lattice, read on the bonds of the layers (`d.embed`, `a_n⁻¹ B` on the layer `n`),
with the operator `H₁ = G₁Q^*(QG₁Q^*)⁻¹` and the current `𝐉` of the pair of the data. -/
def currentPairing : Form1 N (L * m) →ₗ[ℂ] ℂ :=
  (pairForm1 (aC d.S)).flip d.J ∘ₗ H1 d.S hG d.pair ∘ₗ d.embed

variable {hG d}

theorem currentPairing_apply (B : Form1 N (L * m)) :
    d.currentPairing hG B = pairForm1 (aC d.S) (H1 d.S hG d.pair (d.embed B)) d.J :=
  rfl

variable [NeZero (L * m)] in
/-- **The second term of the form of the unit lattice is a pairing with the current**:
`⟨H₁ h C̃^{(2)}(B, B'), 𝐉⟩` (`unitFormCurrent`). -/
theorem unitFormCurrent_apply_eq_currentPairing (B B' : Form1 N (L * m)) :
    unitFormCurrent hG d B B' =
      d.currentPairing hG (unitH d.r L d.config d.sets.coarse (unitC2Bilin d.r L d.config B B')) :=
  rfl

end UnitFormData

namespace DomainSeq

/-! ### The moves carried by `𝖻(𝒪)` -/

section FineMove

variable {G : GaugeGroup N} {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ}
  (D : DomainSeq S e he R) (hG : G.LieInput) (n : ℕ) (hn : n + 1 ≤ S.k)

/-- **A function on `𝖻(𝒪)` as a move of the field of the layer `n`** (Core,
`prop:action-fluctuation`: "`V_n = e^{iB'}V^{(n)}` on `𝖻(𝒪)` and `V_n = V^{(n)}` on the other bonds
of `T^{(n)}`"): the function `Y` on the bonds `𝖻'` of the coordinates of the step (`fine`), read on
`T^{(n)}` through `L · cellNum (n + 1) = cellNum n`, and `0` on the other bonds. -/
def stepFineMove :
    ((D.stepCoordinateSets n hn).fine → LieSpace hG) →ₗ[ℝ]
      (Fin 4 × Site (S.cellNum n) → LieSpace hG) where
  toFun Y b := if h : (b.1, b.2.cast (S.L_mul_cellNum_succ (by omega)).symm) ∈
      (D.stepCoordinateSets n hn).fine then Y ⟨_, h⟩ else 0
  map_add' Y Y' := by
    funext b
    split_ifs <;> simp_all
  map_smul' a Y := by
    funext b
    split_ifs <;> simp_all

theorem stepFineMove_apply (Y : (D.stepCoordinateSets n hn).fine → LieSpace hG)
    (b : Fin 4 × Site (S.cellNum n)) :
    D.stepFineMove hG n hn Y b =
      if h : (b.1, b.2.cast (S.L_mul_cellNum_succ (by omega)).symm) ∈
        (D.stepCoordinateSets n hn).fine then Y ⟨_, h⟩ else 0 :=
  rfl

end FineMove

section MovedAction

variable {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} (hr : G.IsLogRadius r)
  {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} (D : DomainSeq S e he R)
  (hG : G.LieInput) (𝔱 : TransportRule G S) (a₀v a₁v : ℝ) (n : ℕ) (hn : n + 1 ≤ S.k)
  (V : Data G S)

/-- **The move of the coordinates is `B'_W(gA)` on `𝖻(𝒪)`** (`stepMove`, `linearisedField`). -/
theorem stepMove_eq_stepFineMove (g : ℝ) (A : D.StepFluct hG n hn) :
    D.stepMove hr hG 𝔱 a₀v a₁v n hn V g A =
      D.stepFineMove hG n hn (linearisedField hG r S.L (D.stepCoordinateSets n hn)
        (D.stepReference hr hG 𝔱 a₀v a₁v n hn V).toConfig (g • A)) :=
  rfl

/-- **The action `A(U_n(e^{iB'}V^{(n)}))` of a move on `𝖻(𝒪)`** (Core, `prop:action-fluctuation`):
the real part of the action of the minimal configuration of the old sequence `Ω_1 ⊃ ⋯ ⊃ Ω_n`, in
the axial gauge of the rule `𝔱` (`orderBackground`), for the data `oldMovedData` with the field
`e^{iB'}M^n(U_{n+1})` on the layer `n`, `B'` the move `stepFineMove Y` of a function `Y` on
`𝖻(𝒪)`. -/
def stepMovedAction (Y : (D.stepCoordinateSets n hn).fine → LieSpace hG) : ℝ :=
  (CoreLean.action (D.orderBackground hr hG 𝔱 a₀v a₁v n (oldMovedData hr hG n (by omega) V
    (stepBackgroundField hr D univ hG 𝔱 a₀v a₁v V) (D.stepFineMove hG n hn Y))).toConfig).re

/-- **`E(g; A)` is the moved action at `B'_W(gA)`**, less `A(U_{n+1})`, plus the gauge fixing
(`stepActionChange`, `stepOldBackground_eq_orderBackground`). -/
theorem stepActionChange_eq_stepMovedAction (g : ℝ) (A : D.StepFluct hG n hn) :
    D.stepActionChange hr hG 𝔱 a₀v a₁v n hn V g A =
      D.stepMovedAction hr hG 𝔱 a₀v a₁v n hn V
          (linearisedField hG r S.L (D.stepCoordinateSets n hn)
            (D.stepReference hr hG 𝔱 a₀v a₁v n hn V).toConfig (g • A)) -
        (CoreLean.action (stepBackgroundField hr D univ hG 𝔱 a₀v a₁v V).toConfig).re +
        D.stepGaugeFixing hr hG 𝔱 a₀v a₁v n hn V g A := by
  rw [stepActionChange, stepOldBackground_eq_orderBackground]
  rfl

end MovedAction

/-! ### `eq:action-fluctuation` -/

variable [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]

/-- **The expansion of the action in the fluctuation** (Core, `prop:action-fluctuation`,
`eq:action-fluctuation` and `eq:fluctuation-potential`, with `eq:unit-first-term` and
`RD^*H₁ = 0` at the background, `thm:landau-operators`(iv)): for a connected `G` and `L ≥ 28`
there is a block size `M_c` such that for the logarithm radius `r_G` and the numbers
`a^v_0, a^v_1 > 0` and `B₃` of `thm:minimiser` there is a bound `ε₀ > 0` on `ε₁` with the following
property.  In the setting of a step of the order `n` with `ε₁ ≤ ε₀`, in which `thm:minimiser`
holds for the old sequence, for every transport rule `𝔱` there is a real analytic function `𝖶` of
the functions `B'` on `𝖻(𝒪)` with values in `𝔤`, `𝖶(B') = O(‖B'‖³)`, such that for `B'` near `0`

`A(U_n(e^{iB'}V^{(n)})) = A(U_{n+1}) + Re ⟨H₁𝔟, J(U_{n+1})⟩ + ½ Re ⟨𝔟, ((QG₁Q^*)⁻¹ - 𝖺) 𝔟⟩ + 𝖶(B')`,

`𝔟 = a_n⁻¹ B'` the constraint field on the bonds of the layers (`UnitFormData.embed`), the operators
and the pairings being those of the old sequence at the pair `(U_{n+1}, J(U_{n+1}))` of the rule
(`stepBackgroundData`, `UnitFormData.currentPairing`, `unitFormBlock`).

The Core's `𝖶 = ½ ⟨𝒜₁, Γ𝒜₁⟩ + 𝖵_π(𝒜₁ + H₁𝔟)` is holomorphic in `𝔟` and vanishes to the third
order; its restriction to the real moves is the `𝖶` here.  By `eq:unit-first-term`,
`⟨H₁𝔟, (Δ(U_{n+1}) - Δ'_π - Δ^{(2)}_π) H₁𝔟⟩ = ⟨𝔟, ((QG₁Q^*)⁻¹ - 𝖺) 𝔟⟩ - ⟨RD^*H₁𝔟, RD^*H₁𝔟⟩`,
and the last term vanishes at the background.  Upstream's `RetainedUnit.action_fluctuation_step_abc`
is the expansion at one chart of the old sequence with upstream's operators. -/
theorem exists_stepMovedAction_expansion [ConnectedSpace G.carrier] (hG : G.LieInput) {L : ℕ}
    (hL : 28 ≤ L) :
    ∃ Mc : ℕ, ∀ {r : ℝ} (hr : G.IsLogRadius r) (a₀v a₁v B₃ : ℝ), 0 < a₀v → 0 < a₁v →
      ∃ ε₀ > (0 : ℝ),
      ∀ {S : Scales}, S.L = L → ∀ {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R]
        {D : DomainSeq S e he R} {n : ℕ} (hn : n + 1 ≤ S.k) {V : Data G S} {ε₁ : ℝ},
        D.IsStepSetting hr hG a₀v a₁v B₃ Mc n V ε₁ →
        MinimalOrbit hr (D.truncate n) univ hG a₀v a₁v B₃ → ε₁ ≤ ε₀ →
        ∀ 𝔱 : TransportRule G S,
          ∃ W : ((D.stepCoordinateSets n hn).fine → LieSpace hG) → ℝ,
            AnalyticAt ℝ W 0 ∧ W =O[𝓝 0] (fun Y ↦ ‖Y‖ ^ 3) ∧
            ∀ᶠ Y in 𝓝 0, D.stepMovedAction hr hG 𝔱 a₀v a₁v n hn V Y =
              (CoreLean.action (D.stepBackground hr hG 𝔱 a₀v a₁v V)).re +
                ((D.stepBackgroundData hr hG 𝔱 a₀v a₁v n hn V).currentPairing hG
                  (lieForm hG _ Y)).re +
                (unitFormBlock hG (D.stepBackgroundData hr hG 𝔱 a₀v a₁v n hn V)
                  (lieForm hG _ Y) (lieForm hG _ Y)).re / 2 +
                W Y := by
  sorry

/-- **The derivatives of the moved action at `0`** (Core, `eq:action-fluctuation` read at
`B' = 0`): for a connected `G` and `L ≥ 28` there is a block size `M_c` such that for the logarithm
radius `r_G` and the numbers `a^v_0, a^v_1 > 0` and `B₃` of `thm:minimiser` there is a bound
`ε₀ > 0` on `ε₁` with the following property.  In the setting of a step of the order `n` with
`ε₁ ≤ ε₀`, in which `thm:minimiser` holds for the old sequence, for every rule the action
`B' ↦ A(U_n(e^{iB'}V^{(n)}))` of the moves on `𝖻(𝒪)` is of class `C²` at `0`, its derivative is
`B' ↦ Re ⟨H₁𝔟, J(U_{n+1})⟩` and its second derivative on the diagonal is
`B' ↦ Re ⟨𝔟, ((QG₁Q^*)⁻¹ - 𝖺) 𝔟⟩`, `𝔟 = a_n⁻¹ B'` (`exists_stepMovedAction_expansion`,
`fderiv_eq_of_eventuallyEq_taylor_two`, `fderiv_fderiv_apply_eq_of_eventuallyEq_taylor_two`). -/
theorem exists_stepMovedAction_taylor [ConnectedSpace G.carrier] (hG : G.LieInput) {L : ℕ}
    (hL : 28 ≤ L) :
    ∃ Mc : ℕ, ∀ {r : ℝ} (hr : G.IsLogRadius r) (a₀v a₁v B₃ : ℝ), 0 < a₀v → 0 < a₁v →
      ∃ ε₀ > (0 : ℝ),
      ∀ {S : Scales}, S.L = L → ∀ {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R]
        {D : DomainSeq S e he R} {n : ℕ} (hn : n + 1 ≤ S.k) {V : Data G S} {ε₁ : ℝ},
        D.IsStepSetting hr hG a₀v a₁v B₃ Mc n V ε₁ →
        MinimalOrbit hr (D.truncate n) univ hG a₀v a₁v B₃ → ε₁ ≤ ε₀ →
        ∀ 𝔱 : TransportRule G S,
          ContDiffAt ℝ 2 (D.stepMovedAction hr hG 𝔱 a₀v a₁v n hn V) 0 ∧
          (∀ Y, fderiv ℝ (D.stepMovedAction hr hG 𝔱 a₀v a₁v n hn V) 0 Y =
            ((D.stepBackgroundData hr hG 𝔱 a₀v a₁v n hn V).currentPairing hG
              (lieForm hG _ Y)).re) ∧
          ∀ Y, fderiv ℝ (fderiv ℝ (D.stepMovedAction hr hG 𝔱 a₀v a₁v n hn V)) 0 Y Y =
            (unitFormBlock hG (D.stepBackgroundData hr hG 𝔱 a₀v a₁v n hn V)
              (lieForm hG _ Y) (lieForm hG _ Y)).re := by
  obtain ⟨Mc, h⟩ := exists_stepMovedAction_expansion hG hL
  refine ⟨Mc, fun {r} hr a₀v a₁v B₃ ha₀ ha₁ ↦ ?_⟩
  obtain ⟨ε₀, hε₀, h⟩ := h hr a₀v a₁v B₃ ha₀ ha₁
  refine ⟨ε₀, hε₀, fun {S} hSL {e he R} _ {D n} hn {V ε₁} hset hold hε 𝔱 ↦ ?_⟩
  obtain ⟨W, hWa, hWO, hexp⟩ := h hSL hn hset hold hε 𝔱
  set d := D.stepBackgroundData hr hG 𝔱 a₀v a₁v n hn V
  set ℓ : ((D.stepCoordinateSets n hn).fine → LieSpace hG) →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap
      (Complex.reLm ∘ₗ (d.currentPairing hG).restrictScalars ℝ ∘ₗ lieForm hG _)
  set b : ((D.stepCoordinateSets n hn).fine → LieSpace hG) →L[ℝ]
      ((D.stepCoordinateSets n hn).fine → LieSpace hG) →L[ℝ] ℝ :=
    LinearMap.toContinuousBilinearMap
      ((unitFormBlock hG d).re.compl₁₂ (lieForm hG _) (lieForm hG _))
  have hWO' : W =O[𝓝 0] fun Y ↦ ‖Y - 0‖ ^ 3 := by simpa using hWO
  have hf : D.stepMovedAction hr hG 𝔱 a₀v a₁v n hn V =ᶠ[𝓝 0] fun Y ↦
      (CoreLean.action (D.stepBackground hr hG 𝔱 a₀v a₁v V)).re + ℓ (Y - 0) +
        (2 : ℝ)⁻¹ • b (Y - 0) (Y - 0) + W Y := hexp.mono fun Y hY ↦ by
    rw [hY]
    simp only [sub_zero, ℓ, b, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_comp,
      Function.comp_apply, LinearMap.toContinuousBilinearMap_apply, LinearMap.compl₁₂_apply,
      LinearMap.BilinForm.re_apply, LinearMap.restrictScalars_apply, Complex.reLm_coe,
      smul_eq_mul]
    ring
  refine ⟨contDiffAt_of_eventuallyEq_taylor_two hWa.contDiffAt hf,
    fun Y ↦ by rw [fderiv_eq_of_eventuallyEq_taylor_two hWO' hf]; rfl, fun Y ↦ ?_⟩
  rw [fderiv_fderiv_apply_eq_of_eventuallyEq_taylor_two hWa.contDiffAt hWO' hf,
    ← two_smul ℝ (b Y Y), smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]
  rfl

end DomainSeq

end CoreLean.WilsonLoop
