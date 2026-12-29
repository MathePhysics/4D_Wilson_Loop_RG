module

public import CoreLean.WilsonLoop.Core.StepParamFieldChart

/-!
# The field of the fluctuation with parameters at a step

The proof of Balaban Core `lem:remainder-local` ("The parameters") moves the background `U_{n+1}`
of a step (`def:step-setting`) by the field `𝓗_n(s; 𝔟(A))` of `prop:parameter-field`, formed with
the operators with parameters `s` on the cubes of `π_n` (`def:parameter-operators`), at the
constraint field `𝔟(A) = a_n⁻¹B'(A)` of the move `B'(A) = CA - hD̃(CA)` of a fluctuation `A`
(`eq:fluctuation-coordinates`), and divides the change of the action over the cubes.  The move and
its holomorphic extension to the complex fluctuations are defined and estimated in
`CoreLean.WilsonLoop.Core.StepMoveComplex` (`DomainSeq.stepMoveC`).  This file states what that
proof uses of the field, as a structure `DomainSeq.IsStepParamField` of a field of the localisation
expansion `H(s, B')` ([WL] `sec:localisation-expansion`, `CoreLean.WilsonLoop.LocalisationField`)
on `T^{(n)}`, derives the properties of the composite `H(s, stepMoveC A)`, and states the existence
of such a field in the setting of a step (`DomainSeq.exists_stepParamField`), from the chart of the
step, with the locality in the moves, the bound of the action and the field at one of
`CoreLean.WilsonLoop.Core.StepParamFieldChart`.

## Main definitions

* `DomainSeq.IsStepParamField`: `H` is local for the walls of `π_n` (`prop:parameter-field`(iii),
  (iv)), with the parameter radius `e^{κ₁}` and a field radius at least `ε`; at parameters
  supported in a union `Y` of cubes, `H(s, B')` reads `B'` only at the bonds where the move reads
  the fluctuation on the bonds of `Y` (`DomainSeq.stepMoveReads`); `H(1, ·)` is a field of the
  moves of `prop:action-fluctuation` (`DomainSeq.IsStepMoveField`); and the action of the weights
  supported in `Y` at the moved background is bounded by `C #Y`.

## Main statements

* `DomainSeq.IsStepMoveField.actionW_expMul_eq`: the weighted action of the moved configuration
  `e^{ia₀𝓗(B')}U` does not depend on the field `𝓗` of the moves, under `thm:minimiser`(i′) for the
  old sequence: the moved configurations of two such fields are minimal for the same data, hence
  gauge equivalent (`MinimalOrbit.isMinimal_orbit`); `IsStepMoveField.phiBox_eq` for the actions of
  the cubes.
* `DomainSeq.IsStepParamField.toFun_stepMoveC_congr`: at parameters supported in `Y`, the
  composite `H(s, stepMoveC A)` reads `A` on the bonds of `Y` only.
* `DomainSeq.IsStepParamField.norm_phiBox_stepMoveC_le`: the bound `C #Y` of the action of the
  cubes at the moved background, for the move of a fluctuation in the polydisc `‖A‖_∞ < r_*`.
* `DomainSeq.exists_stepParamField`: the field of the fluctuation with parameters exists in the
  setting of a step (Core `prop:parameter-field`, `lem:step-field`, `prop:action-fluctuation` and
  the bound of the proof of `lem:remainder-local`, "The parameters"), from the chart of the step
  with its numbers (`LocalisationWalkConstants.exists_supplies_and_localisationChart`) and
  `DomainSeq.exists_stepParamField_of_localisationChart`: `a_n⁻¹` times the field of the chart with
  the selection of all bonds of `T^{(n)}` (`LocalisationChart.toLocalisationField`), from the
  locality in the moves (`LocalisationChart.field_eq_of_stepMoveReads`) and the two other
  statements of `Core/StepParamFieldChart.lean`, all proved.

## Implementation notes

* **The field.**  `H(s, B')` is a field of the localisation expansion
  (`CoreLean.WilsonLoop.LocalisationField`) of the fine lattice, of the parameters on the cubes of
  `π_n` and of a `1`-form `B'` of `T^{(n)}`: [WL]'s `𝐇(s, B') = 𝓗_n(s; 𝔟) - 𝓗_n(s; 0)`, the field
  of the Core centred at `𝔟 = 0`.  At `s = 1` the two agree, `𝓗_n(1; 0) = 0` since `U_{n+1}` is
  critical (Core `thm:critical`(iii)); [WL]'s `HistoryTests.BoundaryChangeStep.IsLocalisationField`
  is the same object at the data of a step of the tests.  The predicate
  `HistoryTests.BoundaryChangeStep.IsLocalisationSetting` of those tests presupposes a step without
  large fields, so it does not apply to the general sequences of domains quantified here.
* **The locality in `A`.**  `IsLocal` asks that the field reads `B'` on the bonds of `Y(𝔖)`; the
  move at a bond reads `A` within `2La_n` of it, so `H(s, B'(A))` reads `A` beyond `Y(𝔖)` unless the
  field reads `B'` well inside `Y(𝔖)`.  It does: it reads `𝔟` in `Z(𝔖)`, at a distance `5M_w a_n`
  from the complement of `Y(𝔖)` (the proof of `lem:remainder-local`, "The parameters").  The field
  `toFun_congr` states this through the set of the bonds which the construction of the move reads,
  `DomainSeq.stepMoveReads` (an upper bound of the dependence), which the source's margin implies;
  the composite property is then a theorem.
* **The bound.**  The bound `norm_phiBox_le` of the action of the cubes holds on the whole ball of
  `prop:parameter-field`(iii), `e^{112κ₁}‖𝔟‖_{∞,(-1)} ≤ c₁₂`: by `lem:step-field`(i) the field in
  the units of the layers is bounded by `η₀ ≤ Ce^{112κ₁}‖𝔟‖_{∞,(-1)}`, so by `Cc` on the ball, and
  with the Lipschitz bound of the plaquettes (`DirectAction.phiBox_lipschitz`) the sum over the
  `6(Ma_n/a₀)⁴` plaquettes of a cube of `π_n` is at most `C'M⁴`.  The structure records the
  estimate itself, for every weight with values in `[0, 1]` supported in a union `Y` of cubes of
  `π_n` and every complex `B'` in the ball of radius `ε`.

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
`B'` of the layer `n` (`IsLevelMove`) in both polydiscs, the configurations `e^{ia₀𝓗(B')}U` and
`e^{ia₀𝓗'(B')}U` have the same weighted action `A(ζ, ·)` for every weight `ζ`: up to gauge
transformations both are minimal for the old sequence and the moved data, which are regular with
the constant `a^v_1`, so they lie in one orbit of `𝒢_𝐁` (`MinimalOrbit.isMinimal_orbit`), and the
weighted action is gauge invariant (`actionW_gauge`). -/
theorem IsStepMoveField.actionW_expMul_eq
    (h𝓗 : D.IsStepMoveField hr hG a₀v a₁v n hn V U a₈ B₆ δ 𝓗)
    (h𝓗' : D.IsStepMoveField hr hG a₀v a₁v n hn V U a₈' B₆' δ' 𝓗')
    (hold : MinimalOrbit hr (D.truncate n) univ hG a₀v a₁v B₃) (ha₁ : 0 ≤ a₁v)
    {B : Fin 4 × Site (S.cellNum n) → LieSpace hG}
    (hB : (fun c ↦ LieSpace.toLieC hG (B c)) ∈ ball 0 a₈)
    (hB' : (fun c ↦ LieSpace.toLieC hG (B c)) ∈ ball 0 a₈') (hBl : D.IsLevelMove n hn B)
    (ζ : Site S.size → ℝ) :
    actionW ζ (expMul (S.spacing 0 : ℂ) (𝓗' fun c ↦ LieSpace.toLieC hG (B c)) U.toConfig) =
      actionW ζ (expMul (S.spacing 0 : ℂ) (𝓗 fun c ↦ LieSpace.toLieC hG (B c)) U.toConfig) := by
  obtain ⟨hH, w, hmin⟩ := h𝓗.isMinimal B hB hBl
  obtain ⟨hH', w', hmin'⟩ := h𝓗'.isMinimal B hB' hBl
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
(`DirectAction.phiBox`) at `U` with the fine spacing `a₀`, at a real move `B'` of the layer `n`
(`IsLevelMove`). -/
theorem IsStepMoveField.phiBox_eq
    (h𝓗 : D.IsStepMoveField hr hG a₀v a₁v n hn V U a₈ B₆ δ 𝓗)
    (h𝓗' : D.IsStepMoveField hr hG a₀v a₁v n hn V U a₈' B₆' δ' 𝓗')
    (hold : MinimalOrbit hr (D.truncate n) univ hG a₀v a₁v B₃) (ha₁ : 0 ≤ a₁v)
    {B : Fin 4 × Site (S.cellNum n) → LieSpace hG}
    (hB : (fun c ↦ LieSpace.toLieC hG (B c)) ∈ ball 0 a₈)
    (hB' : (fun c ↦ LieSpace.toLieC hG (B c)) ∈ ball 0 a₈') (hBl : D.IsLevelMove n hn B)
    (ζ : Site S.size → ℝ) :
    DirectAction.phiBox ζ U.toConfig (S.spacing 0) (𝓗' fun c ↦ LieSpace.toLieC hG (B c)) =
      DirectAction.phiBox ζ U.toConfig (S.spacing 0) (𝓗 fun c ↦ LieSpace.toLieC hG (B c)) := by
  rw [DirectAction.phiBox, DirectAction.phiBox, h𝓗.actionW_expMul_eq h𝓗' hold ha₁ hB hB' hBl]

end MoveField

/-! ### The field of the fluctuation with parameters -/

section ParamField

variable {n : ℕ}

variable (hr D hG) in
/-- **The field of the fluctuation with parameters of a step** (Balaban Core, the proof of
`lem:remainder-local`, "The parameters", with `prop:parameter-field`(iii), (iv), (vii), (viii),
`lem:step-field` and `prop:action-fluctuation`): a field `H(s, B')` of the localisation expansion of
the fine lattice, of the parameters `s` on the cubes of `π_n` and of a `1`-form `B'` of `T^{(n)}`
(in the Core `𝓗_n(s; 𝔟) - 𝓗_n(s; 0)` at `𝔟 = a_n⁻¹B'`, [WL]'s `𝐇(s, B')`), such that, with
`U = U_{n+1}` the background of the step and the mean rule, on the ball `‖B'‖_∞ < ε`,
* the parameters have the radius `e^{κ₁}`, the fields at least the radius `ε`, and the field is
  local for the walls of `π_n`, the cube of a bond of `T^{(n)}` being the cube of the centre of its
  initial block (`prop:parameter-field`(iii), (iv));
* at parameters vanishing outside a union `Y` of cubes, `H(s, B')` reads `B'` only at the bonds `c`
  of `T^{(n)}` at which the move of the fluctuation reads the fluctuation on the bonds of `Y` only
  (`stepMoveReads c ⊆ 𝖻^*(𝒪) ∩ Y`): in the Core the field reads `𝔟` at the bonds whose first end
  lies in `Z(σ)`, at a distance `5M_w a_n` from the complement of `Y(σ)` (the end of "The
  parameters"), and the move reads the fluctuation within `2La_n` of the bond ("The fluctuation");
* `H(1, ·)` is a field of the moves of `prop:action-fluctuation` (`IsStepMoveField`) on the ball
  (the proof of `lem:remainder-local`(i): at `s = 1` the field is `𝓗_n(𝔟)`, and
  `𝓗_n(0) = 0` since `U_{n+1}` is critical, `thm:critical`);
* for every weight `ζ` with values in `[0, 1]` which vanishes outside a union `Y` of cubes of `π_n`,
  the action `Φ(ζ)` (`DirectAction.phiBox`) of the moved configuration `e^{ia₀H(s, B')}U` is
  bounded by `C #(Y)`: the increment of the field is at most `Ce^{112κ₁}‖𝔟‖_{∞,(-1)}`
  (`lem:step-field`(i), the number `η₀`), so at most `Cc` on the ball of
  `prop:parameter-field`(iii), and the sum over the `6(Ma_n/a₀)⁴` plaquettes of a cube of `π_n`
  is at most `C'M⁴` ("The parameters", with the Lipschitz bound of the plaquettes).

The move of the fluctuation is the defined map `stepMoveC`, not a datum of the structure: the
properties of the field at the moves `H(s, B'(A))` are derived
(`IsStepCoordinateSetting.norm_stepMoveC_lt`, `IsStepParamField.toFun_stepMoveC_congr`,
`IsStepParamField.norm_phiBox_stepMoveC_le`). -/
structure IsStepParamField (a₀v a₁v : ℝ) (hn : n + 1 ≤ S.k) (V : Data G S) (ε κ₁ C : ℝ)
    (H : LocalisationField G S.size (S.cellNum n) (S.grid (e + n) (by omega)).Idx) : Prop where
  /-- The radius of the parameters is `e^{κ₁}`. -/
  paramRadius_eq : H.paramRadius = Real.exp κ₁
  /-- The radius of the fields is at least `ε`. -/
  le_fieldRadius : ε ≤ H.fieldRadius
  /-- The field is local for the walls of `π_n` (`prop:parameter-field`(iii), (iv)). -/
  isLocal : H.IsLocal (wallGraph (ZMod (S.grid (e + n) (by omega)).num))
    (fun _ x ↦ (S.grid (e + n) (by omega)).cubeOf x)
    (fun _ y ↦ (S.grid (e + n) (by omega)).cubeOf ((S.cells n (by omega)).centre y))
  /-- At parameters vanishing outside `Y`, `H(s, B')` reads `B'` at the bonds at which the move
  reads the fluctuation on the bonds of `Y` only. -/
  toFun_congr : ∀ (Y : Finset (S.grid (e + n) (by omega)).Idx)
    (s : (S.grid (e + n) (by omega)).Idx → ℂ), ‖s‖ < H.paramRadius → (∀ i ∉ Y, s i = 0) →
    ∀ B₁ B₂ : Form1 N (S.cellNum n), ‖B₁‖ < ε → ‖B₂‖ < ε →
    (∀ c, D.stepMoveReads n hn c ⊆ ((D.stepFluctGeometry n hn).bondsIn Y : Set _) →
      B₁ c.1 c.2 = B₂ c.1 c.2) → H s B₁ = H s B₂
  /-- `H(1, ·)` is a field of the moves (`prop:action-fluctuation`; the proof of
  `lem:remainder-local`(i)) on the ball.  The constants `B₆`, `δ` are chosen here, inside the step,
  so the decay bound `IsStepMoveField.norm_le` carries no content: it holds with `δ = 0` for every
  map holomorphic near the closed polydisc and vanishing at `0`
  (`DomainSeq.exists_norm_le_of_analyticOnNhd`).  What this field asks is the holomorphy,
  `𝓗(0) = 0`, the regularity of the moved data and the minimality; the Core's decay with `B₆`, `δ`
  uniform in the step is `DomainSeq.exists_isStepMoveField`. -/
  exists_isStepMoveField : ∃ B₆ δ : ℝ,
    D.IsStepMoveField hr hG a₀v a₁v n (by omega) V
      (stepBackgroundField hr D univ hG (TransportRule.mean S hr hG) a₀v a₁v V) ε B₆ δ
      (fun B ↦ H 1 (lieCBondForm hG _ B))
  /-- The action of a weight supported in `Y` at the moved background is at most `C #(Y)`. -/
  norm_phiBox_le : ∀ (Y : Finset (S.grid (e + n) (by omega)).Idx) (ζ : Site S.size → ℝ),
    (∀ x, 0 ≤ ζ x ∧ ζ x ≤ 1) → (∀ x ∉ (S.grid (e + n) (by omega)).unionSites Y, ζ x = 0) →
    ∀ s : (S.grid (e + n) (by omega)).Idx → ℂ, ‖s‖ < H.paramRadius →
    ∀ B' : Form1 N (S.cellNum n), ‖B'‖ < ε →
      ‖DirectAction.phiBox ζ (D.stepBackground hr hG (TransportRule.mean S hr hG) a₀v a₁v V)
        (S.spacing 0) (H s B')‖ ≤ C * #Y

/-! ### The field at the moves of the fluctuation -/

namespace IsStepParamField

variable {a₀v a₁v ε κ₁ C rstar : ℝ} {hn : n + 1 ≤ S.k} {V : Data G S}
  {H : LocalisationField G S.size (S.cellNum n) (S.grid (e + n) (by omega)).Idx}

variable (hH : D.IsStepParamField hr hG a₀v a₁v hn V ε κ₁ C H)
  (hcs : D.IsStepCoordinateSetting hr hG (TransportRule.mean S hr hG) a₀v a₁v n hn V)
  (hρ : rstar ≤ coordMoveRadius r S.L) (hε : coordMoveConst r S.L * rstar ≤ ε)
include hH hcs hρ hε

/-- **At parameters vanishing outside `Y`, the field at the move reads the fluctuation on the bonds
of `Y` only** (Core, the end of the proof of `lem:remainder-local`, "The parameters", with
`prop:parameter-field`(iv)): the field reads the move at the bonds at which the move reads the
fluctuation on `Y` only (`IsStepParamField.toFun_congr`), where two fluctuations which agree on
`Y` have the same move (`stepMoveC_apply_congr`). -/
theorem toFun_stepMoveC_congr (Y : Finset (S.grid (e + n) (by omega)).Idx)
    {s : (S.grid (e + n) (by omega)).Idx → ℂ} (hs : ‖s‖ < H.paramRadius)
    (hY : ∀ i ∉ Y, s i = 0)
    {A A' : (D.stepCoordinateSets n hn).starBonds → G.lieCSubmodule hG} (hA : A ∈ ball 0 rstar)
    (hA' : A' ∈ ball 0 rstar) (h : ∀ b ∈ (D.stepFluctGeometry n hn).bondsIn Y, A b = A' b) :
    H s (D.stepMoveC hr hG (TransportRule.mean S hr hG) a₀v a₁v n hn V A) =
      H s (D.stepMoveC hr hG (TransportRule.mean S hr hG) a₀v a₁v n hn V A') :=
  hH.toFun_congr Y s hs hY _ _ (hcs.norm_stepMoveC_lt hρ hε hA) (hcs.norm_stepMoveC_lt hρ hε hA')
    fun _ hc ↦ stepMoveC_apply_congr fun b hb ↦ h b (hc hb)

/-- **The action of a weight supported in `Y` at the field of a move is at most `C #(Y)`** (Core,
the proof of `lem:remainder-local`, "The parameters"; `IsStepParamField.norm_phiBox_le` at the
moves of the polydisc of the fluctuations). -/
theorem norm_phiBox_stepMoveC_le (Y : Finset (S.grid (e + n) (by omega)).Idx)
    {ζ : Site S.size → ℝ} (hζ : ∀ x, 0 ≤ ζ x ∧ ζ x ≤ 1)
    (hζY : ∀ x ∉ (S.grid (e + n) (by omega)).unionSites Y, ζ x = 0)
    {s : (S.grid (e + n) (by omega)).Idx → ℂ} (hs : ‖s‖ < H.paramRadius)
    {A : (D.stepCoordinateSets n hn).starBonds → G.lieCSubmodule hG} (hA : A ∈ ball 0 rstar) :
    ‖DirectAction.phiBox ζ (D.stepBackground hr hG (TransportRule.mean S hr hG) a₀v a₁v V)
      (S.spacing 0) (H s (D.stepMoveC hr hG (TransportRule.mean S hr hG) a₀v a₁v n hn V A))‖ ≤
      C * #Y :=
  hH.norm_phiBox_le Y ζ hζ hζY s hs _ (hcs.norm_stepMoveC_lt hρ hε hA)

end IsStepParamField

end ParamField

end Fields

/-- **The field of the fluctuation with parameters from the chart of a step** (Balaban Core
`prop:parameter-field`, `lem:step-field`, `prop:action-fluctuation` and the proof of
`lem:remainder-local`, "The parameters"): `exists_stepParamField` for given constants `W` of the
walks whose block exponent carries a uniform family of critical balls (`HasCriticalBalls`), in the
settings of a step in which, for the mean rule and the selection of all bonds of `T^{(n)}`, the
chart of the field with parameters of `W` exists on the grid of the old sequence at the background
`U_{n+1}` (`LocalisationChart.AtBackground`).  The chart is supplied by
`LocalisationWalkConstants.exists_supplies_and_localisationChart`; what is left is the field `H` of
the chart at the constraint field `𝔟 = a_n⁻¹B'`: its value at one as a field of the moves of
`prop:action-fluctuation` (`IsStepMoveField`), its locality in the moves, and the bound of the
action of the cubes.  The statement is `exists_stepParamField` with the chart as a further
hypothesis, so it follows from it.

The field is `a_n⁻¹` times that of the chart with the selection of all bonds of `T^{(n)}`
(`LocalisationChart.toLocalisationField`, `LocalisationField.constSMul`) on the ball
`‖B'‖_∞ < c e^{-112κ₁}`, `c` below `c₁₂/√N` and the radii of the two statements below: the chart
writes `𝓗_n(s; 𝔟) - 𝓗_n(s; 0)` in the units of the step (`LocalisationChart.field`), and the moves
`e^{ia₀𝐇}` read it in the units of the fine lattice.  Its constant (`LocalisationField.normConst`)
is accordingly `a_n⁻¹` times the constant `L^n C_𝐇` of the chart
(`LocalisationChart.norm_field_le`), that is `L^k C_𝐇` with `a_n = L^{n-k}`: the constant of
`eq:localised-h-bound` in the units of the fine lattice.  It is local for the walls of `π_n`
(`LocalisationChart.isLocal_toLocalisationField`).  The three remaining properties are those of
`Core/StepParamFieldChart.lean`: the locality in the moves
(`LocalisationChart.field_eq_of_stepMoveReads`), the bound of the action of the cubes
(`exists_norm_phiBox_localisationChart_le`), both proved, and the field at one as a field of the
moves (`exists_isStepMoveField_localisationChart`, reduced there to the critical solution of
`thm:critical`). -/
theorem exists_stepParamField_of_localisationChart [NeZero N] [ConnectedSpace G.carrier]
    (hG : G.LieInput) {L : ℕ} (hL : 28 ≤ L) (W : LocalisationWalkConstants L) {ρ : ℝ}
    (hs : HasCriticalBalls hG L W.w ρ) :
    ∃ Mstar : ℝ → ℕ, ∀ {r : ℝ} (hr : G.IsLogRadius r) (a₀v a₁v B₃ : ℝ), 0 < a₀v → 0 < a₁v →
      ∃ c > (0 : ℝ), ∃ C' ≥ (0 : ℝ), ∀ κ₁ : ℝ, 1 ≤ κ₁ → ∀ e : ℕ,
      Mstar κ₁ ≤ L ^ e → ∃ ε₀ > (0 : ℝ),
      ∀ {S : Scales}, S.L = L → ∀ {he : e ≤ S.mT} {R : ℕ} [NeZero R] {D : DomainSeq S e he R}
        {n : ℕ} (hn : n + 1 ≤ S.k) {V : Data G S} {ε₁ : ℝ},
        D.IsStepSetting hr hG a₀v a₁v B₃ (Mstar κ₁) n V ε₁ →
        MinimalOrbit hr (D.truncate n) univ hG a₀v a₁v B₃ → ε₁ ≤ ε₀ →
        (∃ (hw : W.w ≤ e)
          (X : LocalisationChart S e (by omega) (S.grid (e + n) (by omega)) hG κ₁ univ),
          X.toStepLocalisationGrid =
            StepLocalisationGrid.ofDomainSeq D (by omega) hw (by omega) ∧
          X.AtBackground W (D.stepBackground hr hG (TransportRule.mean S hr hG) a₀v a₁v V)) →
        ∃ H : LocalisationField G S.size (S.cellNum n) (S.grid (e + n) (by omega)).Idx,
          D.IsStepParamField hr hG a₀v a₁v hn V (c * Real.exp (-(112 * κ₁))) κ₁
            (C' * ((L ^ e : ℕ) : ℝ) ^ 4) H := by
  obtain ⟨M₁, hmove⟩ := exists_isStepMoveField_localisationChart hG hL W hs
  obtain ⟨M₂, hphi⟩ := exists_norm_phiBox_localisationChart_le hG hL W
  refine ⟨fun κ ↦ max (M₁ κ) (M₂ κ), fun {r} hr a₀v a₁v B₃ h₀ h₁ ↦ ?_⟩
  obtain ⟨c₁, hc₁, hmove⟩ := hmove hr a₀v a₁v B₃ h₀ h₁
  obtain ⟨c₂, hc₂, C', hC', hphi⟩ := hphi hr a₀v a₁v B₃ h₀ h₁
  -- the radius: below those of the two statements and the radius `c₁₂/√N` of the chart
  have hN : 0 < Real.sqrt N := Real.sqrt_pos.2 (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N))
  set c := min (min c₁ c₂) (W.c₁₂ / Real.sqrt N) with hc
  have hc0 : 0 < c := lt_min (lt_min hc₁ hc₂) (div_pos W.c₁₂_pos hN)
  refine ⟨c, hc0, C', hC', fun κ₁ hκ₁ e he ↦ ?_⟩
  obtain ⟨ε₁', hε₁', hmove⟩ := hmove κ₁ hκ₁ e ((le_max_left _ _).trans he)
  obtain ⟨ε₂', hε₂', hphi⟩ := hphi κ₁ hκ₁ e ((le_max_right _ _).trans he)
  refine ⟨min ε₁' ε₂', lt_min hε₁' hε₂',
    fun {S} hSL {he'} {R} _ {D} {n} hn {V} {ε₁} hset hold hε hchart ↦ ?_⟩
  obtain ⟨hw, X, hX, hat⟩ := hchart
  -- the field of the chart on the ball `‖B'‖_∞ < c e^{-112κ₁}`
  have hκ : 0 < κ₁ := zero_lt_one.trans_le hκ₁
  have hε0 : 0 < c * Real.exp (-(112 * κ₁)) := mul_pos hc0 (Real.exp_pos _)
  have hradius := hat.exp_mul_sqrt_mul_le_c₁₂ (c := c) (min_le_right _ _) κ₁
  -- the field of the chart in the units of the fine lattice, `a_n⁻¹` times that of the chart
  let H := (X.toLocalisationField hκ hε0 hradius _
    (mul_nonneg (by positivity) (X.normConst_nonneg le_rfl))
    fun _ _ hs hB ↦ X.norm_field_le hradius le_rfl hs hB).constSMul (S.spacing n)⁻¹
  refine ⟨H, rfl, le_rfl, X.isLocal_toLocalisationField.constSMul _, ?_, ?_, ?_⟩
  · intro Y s hs hsY B₁ B₂ hB₁ hB₂ h
    exact congrArg (_ • ·) (X.field_eq_of_stepMoveReads hn hw hX hradius Y hs hsY hB₁ hB₂ h)
  · obtain ⟨B₆, δ, h⟩ := hmove hSL hn (hset.mono_blockSize (le_max_left _ _)) hold
      (hε.trans (min_le_left _ _)) hw X hX hat
    exact ⟨B₆, δ, h.mono (mul_le_mul_of_nonneg_right ((min_le_left _ _).trans (min_le_left _ _))
      (Real.exp_pos _).le)⟩
  · intro Y ζ hζ hζY s hs B' hB'
    exact hphi hSL hn (hset.mono_blockSize (le_max_right _ _)) (hε.trans (min_le_right _ _)) hw X
      hX hat Y ζ hζ hζY s hs B' (hB'.trans_le (mul_le_mul_of_nonneg_right
        ((min_le_left _ _).trans (min_le_right _ _)) (Real.exp_pos _).le))

/-- **The field of the fluctuation with parameters exists in the setting of a step** (Balaban
Core `prop:parameter-field`, `lem:step-field`, `prop:action-fluctuation` and the proof of
`lem:remainder-local`, "The parameters"): for a connected `G` and `L ≥ 28` there is a block size
`M_*(κ₁)` for each `κ₁ ≥ 1` such that for the logarithm radius `r_G` and the numbers
`a^v_0, a^v_1, B₃` of `thm:minimiser` there are numbers `c > 0` and `C' ≥ 0` with the following
property, for every `κ₁ ≥ 1` and every block size `M = L^e ≥ M_*(κ₁)`, with a bound `ε₀ > 0` on
`ε₁`.  In the setting of a step of the order `n` with `ε₁ ≤ ε₀`, in which `thm:minimiser` holds for
the old sequence, for the mean rule, there is a field `H` with the properties of
`DomainSeq.IsStepParamField` on the ball `‖B'‖_∞ < c e^{-112κ₁}`, with `C = C'M⁴`.

In the Core: the ball is that of `prop:parameter-field`(iii), `e^{112κ₁}‖𝔟‖_{∞,(-1)} ≤ c₁₂`, with
`‖𝔟‖_{∞,(-1)} = ‖B'‖_∞` in the units of the layer `n`, intersected with the polydisc of
`prop:action-fluctuation`; the locality is `prop:parameter-field`(iv) with the margin `Z(σ)`; at
`s = 1` the field is `𝓗_n(𝔟)` (the proof of `lem:remainder-local`(i), with `𝓗_n(0) = 0` by
`thm:critical`), the field of the moves of `prop:action-fluctuation`; and the bound is that of
"The parameters", from `lem:step-field`(i) (`η₀ ≤ Ce^{112κ₁}‖𝔟‖_{∞,(-1)}`) and
`DirectAction.phiBox_lipschitz`, on the whole ball.
The move of the fluctuation, "The fluctuation" of that proof, is `stepMoveC`, with its holomorphy,
its bound and its locality (`Core/StepMoveComplex.lean`); the parts of `lem:remainder-local` which
combine the two are `IsStepParamField.toFun_stepMoveC_congr` and
`IsStepParamField.norm_phiBox_stepMoveC_le`.

**The route of the proof.**  On a step whose old sequence is full (no large-field regions), the
field is that of the chart of `StepLocalisationChart` (`exists_stepLocalisationField`,
`Core/LocalisationNumbers.lean`), with its value at `s = 1`
(`LocalisationChart.AtBackground.field_one`) and its locality (`paramField_congr_reach`).  For
a general sequence of domains the operators with parameters live on the layers of the old sequence.
The constraint field `𝔟` is defined on the layer `n` of any sequence
(`Lattices.SeqDom.localisationRows`), and the chart `LocalisationChart`, on the grid
`StepLocalisationGrid.ofDomainSeq` of any old sequence, carries the field with its holomorphy, its
bounds in the units of the layer `n` and its locality.  The chart exists in the setting of a step
(`LocalisationWalkConstants.Supplies.exists_localisationChart`) at a block size of
`def:block-size` and with the numbers of `eq:background-admissible`; the block size `M_*(κ₁)` and
the bound `ε₀` which supply them are chosen in
`LocalisationWalkConstants.exists_supplies_and_localisationChart`.  The proof takes the larger of
that block size and the one of `exists_stepParamField_of_localisationChart`, which states what is
left: the field of the chart, in the units of the fine lattice, as a field of the moves at one,
its locality in the moves and the bound of the action of the cubes (the three statements of
`Core/StepParamFieldChart.lean`, of which the locality and the bound of the action are proved and
the field at one is reduced to the critical solution of `thm:critical`).
The setting of the localisation expansion `HistoryTests.BoundaryChangeStep.IsLocalisationSetting`
is a setting of a step of the tests without large fields, so that the general setting of a step
does not reduce to it. -/
theorem exists_stepParamField [NeZero N] [ConnectedSpace G.carrier] (hG : G.LieInput) {L : ℕ}
    (hL : 28 ≤ L) :
    ∃ Mstar : ℝ → ℕ, ∀ {r : ℝ} (hr : G.IsLogRadius r) (a₀v a₁v B₃ : ℝ), 0 < a₀v → 0 < a₁v →
      ∃ c > (0 : ℝ), ∃ C' ≥ (0 : ℝ), ∀ κ₁ : ℝ, 1 ≤ κ₁ → ∀ e : ℕ,
      Mstar κ₁ ≤ L ^ e → ∃ ε₀ > (0 : ℝ),
      ∀ {S : Scales}, S.L = L → ∀ {he : e ≤ S.mT} {R : ℕ} [NeZero R] {D : DomainSeq S e he R}
        {n : ℕ} (hn : n + 1 ≤ S.k) {V : Data G S} {ε₁ : ℝ},
        D.IsStepSetting hr hG a₀v a₁v B₃ (Mstar κ₁) n V ε₁ →
        MinimalOrbit hr (D.truncate n) univ hG a₀v a₁v B₃ → ε₁ ≤ ε₀ →
        ∃ H : LocalisationField G S.size (S.cellNum n) (S.grid (e + n) (by omega)).Idx,
          D.IsStepParamField hr hG a₀v a₁v hn V (c * Real.exp (-(112 * κ₁))) κ₁
            (C' * ((L ^ e : ℕ) : ℝ) ^ 4) H := by
  -- an even `L` is the scale factor of no sequence
  by_cases hodd : Odd L
  swap
  · exact ⟨0, fun _ _ _ _ _ _ ↦ ⟨1, one_pos, 0, le_rfl, fun _ _ _ _ ↦ ⟨1, one_pos,
      fun {S} hSL ↦ absurd (hSL ▸ S.odd_L) hodd⟩⟩⟩
  -- the constants of the walks and the block size at which the chart exists
  -- (`def:block-size`, `eq:background-admissible`), and the block size of the rest
  obtain ⟨W, -, ⟨ρ, hs⟩, Mc, -, hchart⟩ :=
    LocalisationWalkConstants.exists_supplies_and_localisationChart hG hL hodd
  obtain ⟨M', hrest⟩ := exists_stepParamField_of_localisationChart hG hL W hs
  refine ⟨fun κ ↦ max (Mc κ) (M' κ), fun {r} hr a₀v a₁v B₃ h₀ h₁ ↦ ?_⟩
  obtain ⟨c, hc, C', hC', h⟩ := hrest hr a₀v a₁v B₃ h₀ h₁
  refine ⟨c, hc, C', hC', fun κ₁ hκ₁ e he ↦ ?_⟩
  obtain ⟨ε₀, hε₀, hX⟩ := hchart B₃ κ₁ hκ₁ e ((le_max_left _ _).trans he)
  obtain ⟨ε₀', hε₀', hH⟩ := h κ₁ hκ₁ e ((le_max_right _ _).trans he)
  refine ⟨min ε₀ ε₀', lt_min hε₀ hε₀',
    fun {S} hSL {he'} {R} _ {D} {n} hn {V} {ε₁} hset hold hε ↦ ?_⟩
  exact hH hSL hn (hset.mono_blockSize (le_max_right _ _)) hold (hε.trans (min_le_right _ _))
    (hX hr hSL (by omega) (hset.mono_blockSize (le_max_left _ _)) (hε.trans (min_le_left _ _))
      (TransportRule.mean S hr hG) univ)

end DomainSeq

end CoreLean.WilsonLoop
