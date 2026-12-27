module

public import CoreLean.WilsonLoop.Core.CubeAction
public import CoreLean.WilsonLoop.Core.LieFormComplex
public import CoreLean.WilsonLoop.Core.LocalisationNumbers
public import CoreLean.WilsonLoop.Core.StepActionChange
public import CoreLean.WilsonLoop.Core.TorusComparison

/-!
# The field of the fluctuation with parameters at a step

The proof of Balaban Core `lem:remainder-local` ("The parameters") moves the background `U_{n+1}`
of a step (`def:step-setting`) by the field `𝓗_n(s; 𝔟(A))` of `prop:parameter-field`, formed with
the operators with parameters `s` on the cubes of `π_n` (`def:parameter-operators`), at the
constraint field `𝔟(A) = a_n⁻¹B'(A)` of the move `B'(A) = CA - hD̃(CA)` of a fluctuation `A`
(`eq:fluctuation-coordinates`), and divides the change of the action over the cubes.  This file
states what that proof uses of the field, as a structure `DomainSeq.IsStepParamField` of a field
of the localisation expansion `H(s, B')` ([WL] `sec:localisation-expansion`,
`CoreLean.WilsonLoop.LocalisationField`) on `T^{(n)}` and a holomorphic extension `b(A)` of the
move to the complex fluctuations, and the existence of such a pair in the setting of a step
(`DomainSeq.exists_stepParamField`, stated, not proved).

## Main definitions

* `DomainSeq.IsStepParamField`: `H` is local for the walls of `π_n` (`prop:parameter-field`(iii),
  (iv)), with the parameter radius `e^{κ₁}`; `b` is holomorphic on the polydisc `‖A‖_∞ < r_*`
  and
  is the move `B'(A)` at real `A`; at parameters supported in a union `Y` of cubes, `H(s, b(A))`
  reads `A` on the bonds of `Y` only; `H(1, ·)` is a field of the moves of `prop:action-fluctuation`
  (`DomainSeq.IsStepMoveField`); and the action of the weights supported in `Y` at the moved
  background is bounded by `C #Y`.

## Main statements

* `DomainSeq.IsStepMoveField.actionW_expMul_eq`: the weighted action of the moved configuration
  `e^{ia₀𝓗(B')}U` does not depend on the field `𝓗` of the moves, under `thm:minimiser`(i′) for the
  old sequence: the moved configurations of two such fields are minimal for the same data, hence
  gauge equivalent (`MinimalOrbit.isMinimal_orbit`); `IsStepMoveField.phiBox_eq` for the actions of
  the cubes.
* `DomainSeq.exists_stepParamField`: the field of the fluctuation with parameters exists in the
  setting of a step (Core `prop:parameter-field`, `lem:step-field`, `prop:action-fluctuation` and
  the bound of the proof of `lem:remainder-local`, "The parameters"); stated, not proved.

## Implementation notes

* **The field.**  `H(s, B')` is a field of the localisation expansion
  (`CoreLean.WilsonLoop.LocalisationField`) of the fine lattice, of the parameters on the cubes of
  `π_n` and of a `1`-form `B'` of `T^{(n)}`: [WL]'s `𝐇(s, B') = 𝓗_n(s; 𝔟) - 𝓗_n(s; 0)`, the field
  of the Core centred at `𝔟 = 0`.  At `s = 1` the two agree, `𝓗_n(1; 0) = 0` since `U_{n+1}` is
  critical (Core `thm:critical`(iii)); [WL]'s `HistoryTests.BoundaryChangeStep.IsLocalisationField`
  is the same object at the data of a step of the tests.
* **The locality in `A`.**  `IsLocal` asks that the field reads `B'` on the bonds of `Y(𝔖)`; the
  move `b(A)` at a bond reads `A` within `2La_n` of it, so `H(s, b(A))` reads `A` beyond `Y(𝔖)`
  unless the field reads `B'` well inside `Y(𝔖)`.  It does: it reads `𝔟` in `Z(𝔖)`, at a distance
  `5M_w a_n` from the complement of `Y(𝔖)` (the proof of `lem:remainder-local`, "The parameters").
  The structure asks the composite property, `IsStepParamField.toFun_congr`.
* **The bound.**  The bound `norm_phiBox_le` of the action of the cubes is the estimate of the proof
  of `lem:remainder-local` ("each summand costs at most `Ce^{112κ₁}r_*(a₀/a_n)⁴`"), from the bounds
  of the field in the units of the layers (`prop:parameter-field`(vii), (viii)) and the Lipschitz
  bound of the plaquettes (`DirectAction.phiBox_lipschitz`); the structure records the estimate
  itself, for every weight with values in `[0, 1]` supported in a union `Y` of cubes of `π_n`.

## References

* Balaban Core (`Continuum Limit Drafts/BALABAN_CORE.tex`), `def:parameter-operators`,
  `prop:parameter-field`, `lem:step-field`, `prop:action-fluctuation`, `thm:minimiser`, the proof of
  `lem:remainder-local` ("The parameters").
* [WL] (`WILSON_LOOPS_CONTINUUM_LIMIT.tex`), `sec:localisation-expansion` (a)–(c).
-/

@[expose] public section

open Finset Metric

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

variable {N : ℕ}

open _root_.CoreLean.GaugeGroup

namespace DomainSeq

variable {G : GaugeGroup N} [CompactSpace G.carrier]

section Fields

variable {r : ℝ} {hr : G.IsLogRadius r} {S : Scales}
  {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R] {D : DomainSeq S e he R} {hG : G.LieInput}

/-! ### The action of the moved configuration -/

section MoveField

variable {a₀v a₁v B₃ : ℝ} {n : ℕ} {hn : n ≤ S.k} {V : Data G S} {U : GField G S.size}
  {a₈ B₆ δ a₈' B₆' δ' : ℝ}
  {𝓗 𝓗' : (Fin 4 × Site (S.cellNum n) → G.lieCSubmodule hG) → Form1 N S.size}

/-- **The weighted action of the moved configuration does not depend on the field of the moves**
(Core, `prop:action-fluctuation` with `thm:minimiser`(i′) for the old sequence and
`lem:action`(ii)): for two fields `𝓗`, `𝓗'` of the moves at `U` (`IsStepMoveField`) and a real move
`B'` in both polydiscs, the configurations `e^{ia₀𝓗(B')}U` and `e^{ia₀𝓗'(B')}U` have the same
weighted action `A(ζ, ·)` for every weight `ζ`: up to gauge transformations both are minimal for
the old sequence and the moved data, which are regular with the constant `a^v_1`, so they lie in
one orbit of `𝒢_𝐁` (`MinimalOrbit.isMinimal_orbit`), and the weighted action is gauge invariant
(`actionW_gauge`). -/
theorem IsStepMoveField.actionW_expMul_eq
    (h𝓗 : D.IsStepMoveField hr hG a₀v a₁v n hn V U a₈ B₆ δ 𝓗)
    (h𝓗' : D.IsStepMoveField hr hG a₀v a₁v n hn V U a₈' B₆' δ' 𝓗')
    (hold : MinimalOrbit hr (D.truncate n) univ hG a₀v a₁v B₃) (ha₁ : 0 ≤ a₁v)
    {B : Fin 4 × Site (S.cellNum n) → LieSpace hG}
    (hB : (fun c ↦ LieSpace.toLieC hG (B c)) ∈ ball 0 a₈)
    (hB' : (fun c ↦ LieSpace.toLieC hG (B c)) ∈ ball 0 a₈') (ζ : Site S.size → ℝ) :
    actionW ζ (expMul (S.spacing 0 : ℂ) (𝓗' fun c ↦ LieSpace.toLieC hG (B c)) U.toConfig) =
      actionW ζ (expMul (S.spacing 0 : ℂ) (𝓗 fun c ↦ LieSpace.toLieC hG (B c)) U.toConfig) := by
  obtain ⟨hH, w, hmin⟩ := h𝓗.isMinimal B hB
  obtain ⟨hH', w', hmin'⟩ := h𝓗'.isMinimal B hB'
  obtain ⟨g, -, hg⟩ := DomainSeq.restrict_univ_mem_orbit_detGauges_iff.1
    (hold.isMinimal_orbit _ a₁v ha₁ le_rfl (h𝓗.isRegularData B hB) _ _ hmin hmin')
  have hconf := congrArg GField.toConfig hg
  rw [GField.toConfig_smul_eq_gauge, GField.spacingMove, GField.spacingMove,
    GField.toConfig_gauge, GField.toConfig_gauge, GField.toConfig_move_smul U hH',
    GField.toConfig_move_smul U hH] at hconf
  rw [← actionW_gauge ζ _ fun x ↦ (w' x : (Matrix (Fin N) (Fin N) ℂ)ˣ), hconf, actionW_gauge,
    actionW_gauge]

/-- **The action of a cube at the moved configuration does not depend on the field of the moves**
(`IsStepMoveField.actionW_expMul_eq`): `Φ_□(𝓗'(B')) = Φ_□(𝓗(B'))` for the action `Φ_□` of a cube
(`DirectAction.phiBox`) at `U` with the fine spacing `a₀`. -/
theorem IsStepMoveField.phiBox_eq
    (h𝓗 : D.IsStepMoveField hr hG a₀v a₁v n hn V U a₈ B₆ δ 𝓗)
    (h𝓗' : D.IsStepMoveField hr hG a₀v a₁v n hn V U a₈' B₆' δ' 𝓗')
    (hold : MinimalOrbit hr (D.truncate n) univ hG a₀v a₁v B₃) (ha₁ : 0 ≤ a₁v)
    {B : Fin 4 × Site (S.cellNum n) → LieSpace hG}
    (hB : (fun c ↦ LieSpace.toLieC hG (B c)) ∈ ball 0 a₈)
    (hB' : (fun c ↦ LieSpace.toLieC hG (B c)) ∈ ball 0 a₈') (ζ : Site S.size → ℝ) :
    DirectAction.phiBox ζ U.toConfig (S.spacing 0) (𝓗' fun c ↦ LieSpace.toLieC hG (B c)) =
      DirectAction.phiBox ζ U.toConfig (S.spacing 0) (𝓗 fun c ↦ LieSpace.toLieC hG (B c)) := by
  rw [DirectAction.phiBox, DirectAction.phiBox, h𝓗.actionW_expMul_eq h𝓗' hold ha₁ hB hB']

end MoveField

/-! ### The field of the fluctuation with parameters -/

section ParamField

variable [NeZero N] {n : ℕ}

variable (hr D hG) in
/-- **The field of the fluctuation with parameters of a step** (Balaban Core, the proof of
`lem:remainder-local`, "The parameters", with `prop:parameter-field`(iii), (iv), `lem:step-field`
and `prop:action-fluctuation`): a field `H(s, B')` of the localisation expansion of the fine
lattice, of the parameters `s` on the cubes of `π_n` and of a `1`-form `B'` of `T^{(n)}` (in the
Core `𝓗_n(s; 𝔟)` at `𝔟 = a_n⁻¹B'`, [WL]'s `𝐇(s, B')`), and a map `b` of the `𝔤^c`-valued
functions `A` on `𝖻^*(𝒪)` to the `1`-forms of `T^{(n)}` (the move `B'(A) = CA - hD̃(CA)` of
`eq:fluctuation-coordinates`, continued to complex `A`), such that, with `U = U_{n+1}` the
background of the step and the mean rule,
* the parameters have the radius `e^{κ₁}`, and the field is local for the walls of `π_n`, the
  cube of a bond of `T^{(n)}` being the cube of the centre of its initial block
  (`prop:parameter-field`(iii), (iv));
* `b` is holomorphic on the polydisc `‖A‖_∞ < r_*`, maps it into the field ball of `H`, and is the
  move `B'(A)` (`stepMove`) at real `A`, which lies in the polydisc `‖B'‖_∞ < a₈`;
* at parameters vanishing outside a union `Y` of cubes, `H(s, b(A))` depends on the values of `A`
  at the bonds in `Y` only (the end of "The parameters": the field reads `𝔟` in `Z(σ)`, at a
  distance `5M_w a_n` from the complement of `Y(σ)`, where `𝔟(A)` reads `A` in `Y(σ)`);
* `H(1, ·)` is a field of the moves of `prop:action-fluctuation` (`IsStepMoveField`) on a polydisc
  containing the real moves `B'(A)` (Core `lem:step-field`: at `s = 1` the field is the background
  field `𝓗(𝔟)`);
* for every weight `ζ` with values in `[0, 1]` which vanishes outside a union `Y` of cubes of `π_n`,
  the action `Φ(ζ)` (`DirectAction.phiBox`) of the moved configuration `e^{ia₀H(s, b(A))}U` is
  bounded by `C #(Y)` on the polydiscs ("The parameters": "each summand costs at most
  `Ce^{112κ₁}r_*(a₀/a_n)⁴`", with `C = C'M⁴`). -/
structure IsStepParamField (a₀v a₁v : ℝ) (hn : n + 1 ≤ S.k) (V : Data G S) (a₈ rstar κ₁ C : ℝ)
    (H : LocalisationField G S.size (S.cellNum n) (S.grid (e + n) (by omega)).Idx)
    (b : ((D.stepCoordinateSets n hn).starBonds → G.lieCSubmodule hG) → Form1 N (S.cellNum n)) :
    Prop where
  /-- The radius of the parameters is `e^{κ₁}`. -/
  paramRadius_eq : H.paramRadius = Real.exp κ₁
  /-- The field is local for the walls of `π_n` (`prop:parameter-field`(iii), (iv)). -/
  isLocal : H.IsLocal (wallGraph (ZMod (S.grid (e + n) (by omega)).num))
    (fun _ x ↦ (S.grid (e + n) (by omega)).cubeOf x)
    (fun _ y ↦ (S.grid (e + n) (by omega)).cubeOf ((S.cells n (by omega)).centre y))
  /-- The move is holomorphic on the polydisc. -/
  analyticOnNhd_move : AnalyticOnNhd ℂ b (ball 0 rstar)
  /-- The move maps the polydisc into the field ball of `H`. -/
  norm_move_lt : ∀ A ∈ ball 0 rstar, ‖b A‖ < H.fieldRadius
  /-- At parameters vanishing outside `Y`, `H(s, b(A))` reads `A` on the bonds of `Y` only. -/
  toFun_congr : ∀ (Y : Finset (S.grid (e + n) (by omega)).Idx)
    (s : (S.grid (e + n) (by omega)).Idx → ℂ), ‖s‖ < H.paramRadius → (∀ i ∉ Y, s i = 0) →
    ∀ A ∈ ball 0 rstar, ∀ A' ∈ ball 0 rstar,
    (∀ c ∈ (D.stepFluctGeometry n hn).bondsIn Y, A c = A' c) → H s (b A) = H s (b A')
  /-- At real `A`, `b(A)` is the move `B'(A)`. -/
  move_apply : ∀ A : D.StepFluct hG n hn, ‖lieForm hG _ A‖ < rstar →
    b (fun c ↦ LieSpace.toLieC hG (A c)) = fun μ x ↦
      (LieSpace.toLieC hG
        (D.stepMove hr hG (TransportRule.mean S hr hG) a₀v a₁v n hn V 1 A (μ, x)) :
        Matrix (Fin N) (Fin N) ℂ)
  /-- At real `A`, the move `B'(A)` lies in the polydisc `‖B'‖_∞ < a₈`. -/
  move_mem_ball : ∀ A : D.StepFluct hG n hn, ‖lieForm hG _ A‖ < rstar →
    (fun c ↦ LieSpace.toLieC hG
      (D.stepMove hr hG (TransportRule.mean S hr hG) a₀v a₁v n hn V 1 A c)) ∈ ball 0 a₈
  /-- `H(1, ·)` is a field of the moves (`prop:action-fluctuation`, `lem:step-field`) on a polydisc
  containing the real moves `B'(A)`. -/
  exists_isStepMoveField : ∃ a B₆ δ : ℝ,
    D.IsStepMoveField hr hG a₀v a₁v n (by omega) V
      (stepBackgroundField hr D univ hG (TransportRule.mean S hr hG) a₀v a₁v V) a B₆ δ
      (fun B ↦ H 1 fun μ x ↦ (B (μ, x) : Matrix (Fin N) (Fin N) ℂ)) ∧
    ∀ A : D.StepFluct hG n hn, ‖lieForm hG _ A‖ < rstar →
      (fun c ↦ LieSpace.toLieC hG
        (D.stepMove hr hG (TransportRule.mean S hr hG) a₀v a₁v n hn V 1 A c)) ∈ ball 0 a
  /-- The action of a weight supported in `Y` at the moved background is at most `C #(Y)`. -/
  norm_phiBox_le : ∀ (Y : Finset (S.grid (e + n) (by omega)).Idx) (ζ : Site S.size → ℝ),
    (∀ x, 0 ≤ ζ x ∧ ζ x ≤ 1) → (∀ x ∉ (S.grid (e + n) (by omega)).unionSites Y, ζ x = 0) →
    ∀ s : (S.grid (e + n) (by omega)).Idx → ℂ, ‖s‖ < H.paramRadius → ∀ A ∈ ball 0 rstar,
      ‖DirectAction.phiBox ζ (D.stepBackground hr hG (TransportRule.mean S hr hG) a₀v a₁v V)
        (S.spacing 0) (H s (b A))‖ ≤ C * #Y

end ParamField

end Fields

/-- **The field of the fluctuation with parameters exists in the setting of a step** (Balaban
Core `prop:parameter-field`, `lem:step-field`, `prop:action-fluctuation` and the proof of
`lem:remainder-local`, "The fluctuation" and "The parameters"): for a connected `G` and `L ≥ 28`
there is a block size `M_*(κ₁)` for each `κ₁ ≥ 1` such that for the logarithm radius `r_G`, the
numbers `a^v_0, a^v_1, B₃` of `thm:minimiser` and every radius `a₈ > 0` of the moves there are
numbers `ρ > 0` and `C' ≥ 0` with the following property, for every `κ₁ ≥ 1` and every block size
`M = L^e ≥ M_*(κ₁)`, with a bound `ε₀ > 0` on `ε₁`.  In the setting of a step of the order `n` with
`ε₁ ≤ ε₀`, in which `thm:minimiser` holds for the old sequence, for the mean rule and in presence of
a field of the moves at `U_{n+1}` on the polydisc `‖B'‖_∞ < a₈`, there are a field `H` and a move
`b` with the properties of `DomainSeq.IsStepParamField` at `r_* = ρ e^{-128κ₁}` and `C = C'M⁴`.

The hypotheses are those of `DomainSeq.exists_stepCubeTerms`, which this statement serves.  In the
Core: `c_rl = ρ` is small enough for the construction at `16r_*`, `B'` is holomorphic with
`‖B'‖_∞ ≤ 2(1 + 2L³C_um)r_*` ("The fluctuation"), within the radius `c₁₂e^{-112κ₁}` of
`prop:parameter-field`(iii); the locality is `prop:parameter-field`(iv) with the margin `Z(σ)`;
at `s = 1` the field is `𝓗(𝔟)` (`lem:step-field`), the field of the moves of
`prop:action-fluctuation`; and the bound is that of "The parameters", from
`prop:parameter-field`(vii), (viii) and `DirectAction.phiBox_lipschitz`.

**The route of the proof.**  The field should come from
`HistoryTests.BoundaryChangeStep.IsLocalisationField` of `exists_stepLocalisationField`
(`Core/LocalisationNumbers.lean`), with its value at `s = 1`
(`StepLocalisationChart.AtBackground.field_one`) and its locality (`paramField_congr_reach`); the
move `b` from the linearised move of the coordinates of the fluctuation, continued to complex `A`.
The missing piece is a bridge from the setting of a step of a domain sequence
(`DomainSeq.IsStepSetting`) to the setting `HistoryTests.BoundaryChangeStep.IsLocalisationSetting`
of that field, and the graded bounds of the field from which the bound of the cube actions
follows. -/
theorem exists_stepParamField [NeZero N] [ConnectedSpace G.carrier] (hG : G.LieInput) {L : ℕ}
    (hL : 28 ≤ L) :
    ∃ Mstar : ℝ → ℕ, ∀ {r : ℝ} (hr : G.IsLogRadius r) (a₀v a₁v B₃ : ℝ), 0 < a₁v →
      ∀ a₈ > (0 : ℝ), ∃ ρ > (0 : ℝ), ∃ C' ≥ (0 : ℝ), ∀ κ₁ : ℝ, 1 ≤ κ₁ → ∀ e : ℕ,
      Mstar κ₁ ≤ L ^ e → ∃ ε₀ > (0 : ℝ),
      ∀ {S : Scales}, S.L = L → ∀ {he : e ≤ S.mT} {R : ℕ} [NeZero R] {D : DomainSeq S e he R}
        {n : ℕ} (hn : n + 1 ≤ S.k) {V : Data G S} {ε₁ : ℝ},
        D.IsStepSetting hr hG a₀v a₁v B₃ (Mstar κ₁) n V ε₁ →
        MinimalOrbit hr (D.truncate n) univ hG a₀v a₁v B₃ → ε₁ ≤ ε₀ →
        ∀ {B₆ δ : ℝ} {𝓗}, D.IsStepMoveField hr hG a₀v a₁v n (by omega) V
          (stepBackgroundField hr D univ hG (TransportRule.mean S hr hG) a₀v a₁v V) a₈ B₆ δ 𝓗 →
        ∃ (H : LocalisationField G S.size (S.cellNum n) (S.grid (e + n) (by omega)).Idx)
          (b : ((D.stepCoordinateSets n hn).starBonds → G.lieCSubmodule hG) →
            Form1 N (S.cellNum n)),
          D.IsStepParamField hr hG a₀v a₁v hn V a₈ (ρ * Real.exp (-(128 * κ₁))) κ₁
            (C' * ((L ^ e : ℕ) : ℝ) ^ 4) H b := by
  -- the field of the localisation expansion in the setting of [WL], which the field is to come
  -- from once the setting of a step is shown to give that setting
  have _ := @exists_stepLocalisationField
  sorry

end DomainSeq

end CoreLean.WilsonLoop
