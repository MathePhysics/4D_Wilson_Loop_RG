module

public import CoreLean.WilsonLoop.Core.CubeAction
public import CoreLean.WilsonLoop.Core.LieFormComplex
public import CoreLean.WilsonLoop.Core.LocalisationGridRows
public import CoreLean.WilsonLoop.Core.LocalisationNumbers
public import CoreLean.WilsonLoop.Core.StepActionChange
public import CoreLean.WilsonLoop.Core.StepMoveBprime
public import CoreLean.WilsonLoop.Core.StepMoveComplex
public import CoreLean.WilsonLoop.Core.StepSettingChart
public import CoreLean.WilsonLoop.Core.TorusComparison

/-!
# The field of the localisation expansion of a chart of a step

A chart of the field with parameters (`LocalisationChart`, Core `prop:parameter-field`,
`lem:step-field`) on the grid of a general old sequence of a step carries a field of the
localisation expansion ([WL] `sec:localisation-expansion`, `LocalisationField`), local for the walls
of the grid `π_n` (`prop:parameter-field`(iii), (iv)).  This file builds that field and states what
the proof of Core `lem:remainder-local` ("The parameters") asks further of it, at the chart of a
step at its background `U_{n+1}` with the selection of all bonds of `T^{(n)}`: the locality in the
moves of the fluctuation, the field at the parameters one as a field of the moves of
`prop:action-fluctuation`, and the bound of the action of the cubes.  These three are the open
branches of `DomainSeq.exists_stepParamField_of_localisationChart`.

## Main definitions

* `LocalisationChart.toLocalisationField`: the field `𝐇(s, B') = a_n(𝓗_n(s; 𝔟) - 𝓗_n(s; 0))` of a
  chart, on the polydisc `‖s‖ < e^κ`, `‖B'‖ < ε` with `e^{112κ}√N ε ≤ c₁₂`.

## Main statements

* `DomainSeq.IsStepMoveField.mono`: a field of the moves on a polydisc is one on every smaller
  polydisc.
* `LocalisationChart.isLocal_toLocalisationField`: the field is local for the walls of `π_n`
  (Core `prop:parameter-field`(iii), (iv); [WL] `sec:localisation-expansion`(b)).
* `LocalisationChart.field_eq_of_stepMoveReads`: the locality in the moves (the end of "The
  parameters"); not proved.
* `DomainSeq.exists_isStepMoveField_localisationChart`: the field at the parameters one is a field
  of the moves (`prop:action-fluctuation`, the proof of `lem:remainder-local`(i)); not proved.
* `DomainSeq.exists_norm_phiBox_localisationChart_le`: the bound `C'M⁴ #(Y)` of the action of the
  cubes ("The parameters"); not proved.

## Implementation notes

* **The constant of the field.**  The chart bounds the field in the units `a_j` of the layer of a
  site, `a_j ‖𝐇(s, B')(x)‖ ≤ a_n C_𝐇 ‖B'‖`
  (`LocalisationChart.vectorBlockSpacing_mul_norm_field_apply_le`); with `a_j ≥ a_0` this gives
  the constant `L^n C_𝐇` of `toLocalisationField`.  On a full sequence (the steps of a label) the
  units are those of the step and the constant is `C_𝐇` (`StepLocalisationChart`); a constant
  uniform in `n` for a general sequence comes from the decay `ω_M^{max(0, n - j - 1)}` of
  `LocalisationChart.yNorm_increment_le` with `L ω_M ≤ 1`.  The predicate
  `DomainSeq.IsStepParamField` does not read the constant.
* **The selection.**  The chart of the step is taken with the selection of all bonds of `T^{(n)}`:
  the moves of the fluctuation are forms on all of `T^{(n)}`, and the old sequence reads at the
  layer `n` exactly the bonds of its layer.
* **The uniformity.**  The two statements on the step quantify as `exists_stepParamField`: the
  block size, the radius `c e^{-112κ₁}` and the constant `C'` are chosen before the step.

## References

* Balaban Core (`Continuum Limit Drafts/BALABAN_CORE.tex`), `prop:parameter-field`(iii), (iv),
  `lem:step-field`(i), `prop:action-fluctuation`, the proof of `lem:remainder-local`
  ("The parameters").
* [WL] (`WILSON_LOOPS_CONTINUUM_LIMIT.tex`), `sec:localisation-expansion` (a)–(c).
-/

@[expose] public section

open Finset Metric

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

variable {N : ℕ}

open _root_.CoreLean.GaugeGroup

/-! ### Fields of the moves on smaller polydiscs -/

namespace DomainSeq

variable {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} {hr : G.IsLogRadius r} {S : Scales}
  {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R] {D : DomainSeq S e he R} {hG : G.LieInput}
  {a₀v a₁v : ℝ} {n : ℕ} {hn : n ≤ S.k} {V : Data G S} {U : GField G S.size} {a₈ a₈' B₆ δ : ℝ}
  {𝓗 : (Fin 4 × Site (S.cellNum n) → G.lieCSubmodule hG) → Form1 N S.size}

/-- **A field of the moves on a polydisc is a field of the moves on every smaller polydisc**
(`IsStepMoveField`, Core `prop:action-fluctuation`). -/
theorem IsStepMoveField.mono (h : D.IsStepMoveField hr hG a₀v a₁v n hn V U a₈ B₆ δ 𝓗)
    (ha : a₈' ≤ a₈) : D.IsStepMoveField hr hG a₀v a₁v n hn V U a₈' B₆ δ 𝓗 where
  analyticOnNhd := h.analyticOnNhd.mono (ball_subset_ball ha)
  map_zero := h.map_zero
  norm_le B hB := h.norm_le B (ball_subset_ball ha hB)
  isRegularData B hB := h.isRegularData B (ball_subset_ball ha hB)
  isMinimal B hB := h.isMinimal B (ball_subset_ball ha hB)

end DomainSeq

/-! ### The field of the localisation expansion of a chart -/

namespace LocalisationChart

variable [NeZero N] {S : Scales} {e n : ℕ} {G : GaugeGroup N} {hn : n ≤ S.k}
  {g : CubeGrid S.size} {hG : G.LieInput} {κ ε CH : ℝ} {E : Finset (Fin 4 × Site (S.cellNum n))}
  (X : LocalisationChart S e hn g hG κ E)

/-- **The field in the units of the fine lattice** (Core `lem:step-field`(i)): with `a_j ≥ a_0`,
`‖𝐇(s, B')‖ ≤ L^n C_𝐇 ‖B'‖` on the polydisc of the chart. -/
theorem norm_field_le (hradius : Real.exp (112 * κ) * (Real.sqrt N * ε) ≤ X.c₁₂)
    (hbound : 4 * X.C₁₉ * X.T.toContSeq.c1 (1 / 2) (X.θ / 2) * Real.exp (112 * κ) *
      Real.sqrt N ≤ CH) {s : g.Idx → ℂ} {B : Form1 N (S.cellNum n)} (hs : ‖s‖ < Real.exp κ)
    (hB : ‖B‖ < ε) : ‖X.field s B‖ ≤ (X.T.L : ℝ) ^ n * CH * ‖B‖ := by
  have hη := SequenceAverages.a0_pos X.T
  have h0 : 0 ≤ (X.T.L : ℝ) ^ n * CH * ‖B‖ :=
    mul_nonneg (mul_nonneg (by positivity) (X.normConst_nonneg hbound)) (norm_nonneg B)
  refine (pi_norm_le_iff_of_nonneg h0).2 fun μ ↦ (pi_norm_le_iff_of_nonneg h0).2 fun x ↦ ?_
  have hx := X.vectorBlockSpacing_mul_norm_field_apply_le hradius hbound hs hB μ x
  have hv : SequenceAverages.a0 X.T ≤ WalkLocal.vectorBlockSpacing X.T (x.cast X.size_eq) :=
    le_mul_of_one_le_right hη.le (one_le_pow₀ (Nat.one_le_cast.mpr X.T.Lpos))
  have hsp : Lattices.sp X.T.L X.T.k n = SequenceAverages.a0 X.T * (X.T.L : ℝ) ^ n := by
    rw [Lattices.sp, mul_comm]
  rw [hsp] at hx
  refine le_of_mul_le_mul_left ?_ hη
  calc SequenceAverages.a0 X.T * ‖X.field s B μ x‖
      ≤ WalkLocal.vectorBlockSpacing X.T (x.cast X.size_eq) * ‖X.field s B μ x‖ :=
        mul_le_mul_of_nonneg_right hv (norm_nonneg _)
    _ ≤ _ := hx.trans_eq (by ring)

/-- **The field of the localisation expansion of a chart** ([WL] `sec:localisation-expansion`,
Core `prop:parameter-field`, `lem:step-field`(i)): `𝐇(s, B') = a_n(𝓗_n(s; 𝔟) - 𝓗_n(s; 0))`
(`LocalisationChart.field`) on the polydisc `‖s‖ < e^κ`, `‖B'‖ < ε` with `e^{112κ}√N ε ≤ c₁₂`,
holomorphic, with values in `𝔤^c`, vanishing at `s = 0`, and bounded by `L^n C_𝐇 ‖B'‖`
(`norm_field_le`). -/
def toLocalisationField (hκ : 0 < κ) (hε : 0 < ε)
    (hradius : Real.exp (112 * κ) * (Real.sqrt N * ε) ≤ X.c₁₂)
    (hbound : 4 * X.C₁₉ * X.T.toContSeq.c1 (1 / 2) (X.θ / 2) * Real.exp (112 * κ) *
      Real.sqrt N ≤ CH) :
    LocalisationField G S.size (S.cellNum n) g.Idx where
  toFun := X.field
  paramRadius := Real.exp κ
  fieldRadius := ε
  normConst := (X.T.L : ℝ) ^ n * CH
  one_lt_paramRadius := Real.one_lt_exp_iff.mpr hκ
  fieldRadius_pos := hε
  normConst_nonneg := mul_nonneg (by positivity) (X.normConst_nonneg hbound)
  differentiableOn := by
    rintro ⟨t, B⟩ ⟨ht, hB⟩
    exact (X.differentiableAt_field hradius (mem_ball_zero_iff.mp ht)
      (mem_ball_zero_iff.mp hB)).differentiableWithinAt
  mem_lieC := fun t B _ _ _ ↦ X.field_mem_lieC t B
  norm_le := fun _ _ ht hB ↦ X.norm_field_le hradius hbound ht hB
  toFun_zero_left := fun B hB ↦ funext fun μ ↦ funext fun x ↦ X.field_eq_zero hradius
    (s := 0) (A := ∅) (by rw [norm_zero]; exact Real.exp_pos _) hB (fun _ _ ↦ rfl) μ x
    (Finset.notMem_empty _)

variable {hκ : 0 < κ} {hε : 0 < ε} {hradius : Real.exp (112 * κ) * (Real.sqrt N * ε) ≤ X.c₁₂}
  {hbound : 4 * X.C₁₉ * X.T.toContSeq.c1 (1 / 2) (X.θ / 2) * Real.exp (112 * κ) *
    Real.sqrt N ≤ CH}

@[simp]
theorem toLocalisationField_apply (s : g.Idx → ℂ) (B : Form1 N (S.cellNum n)) :
    X.toLocalisationField hκ hε hradius hbound s B = X.field s B :=
  rfl

@[simp]
theorem paramRadius_toLocalisationField :
    (X.toLocalisationField hκ hε hradius hbound).paramRadius = Real.exp κ :=
  rfl

@[simp]
theorem fieldRadius_toLocalisationField :
    (X.toLocalisationField hκ hε hradius hbound).fieldRadius = ε :=
  rfl

/-- **The field of a chart is local for the walls of `π_n`** (Core `prop:parameter-field`(iii),
(iv); [WL] `sec:localisation-expansion`(b)): it vanishes at the sites outside the cubes which carry
parameters, and on a wall component `Y` it reads the parameters on `Y` and the form at the bonds
whose point lies in a cube of `Y` (`field_eq_zero`, `field_eq_of_mem_component`). -/
theorem isLocal_toLocalisationField :
    (X.toLocalisationField hκ hε hradius hbound).IsLocal (wallGraph (ZMod g.num))
      (fun _ x ↦ g.cubeOf x) (fun _ y ↦ S.pointCube n hn g y) := by
  set F := X.toLocalisationField hκ hε hradius hbound
  refine ⟨fun A s B hp hs ↦ ?_, ?_⟩
  · exact X.field_eq_zero hradius (F.mem_domain.mp hp).1 (F.mem_domain.mp hp).2 hs
  · intro A Y s t B B' hp hp' hs ht hY hst hBB μ x hx
    obtain ⟨hs', hB⟩ := F.mem_domain.mp hp
    obtain ⟨ht', hB'⟩ := F.mem_domain.mp hp'
    exact X.field_eq_of_mem_component hradius hs' ht' hB hB' hs ht hY hst hBB μ x hx

end LocalisationChart

/-! ### The chart of a step: what the parameters ask of it -/

section StepChart

variable [NeZero N] {G : GaugeGroup N} {S : Scales} {e : ℕ}
  {he : e ≤ S.mT} {R : ℕ} [NeZero R] {hG : G.LieInput} {κ ε : ℝ}

/-- **The field of a chart of a step reads the moves at the bonds whose move reads the
fluctuation inside the cubes of its parameters** (Balaban Core `prop:parameter-field`(iv) and the
end of the proof of `lem:remainder-local`, "The parameters"): for the chart of the field with
parameters on the grid of the old sequence of a step (`StepLocalisationGrid.ofDomainSeq`), with
the selection of all bonds of `T^{(n)}`, at parameters `s` vanishing outside a union `Y` of cubes of
`π_n`, the field `𝐇(s, B')` reads `B'` only at the bonds `c` of `T^{(n)}` at which the move of the
fluctuation reads the fluctuation on the bonds of `Y` (`DomainSeq.stepMoveReads`).  In the Core
the field reads the constraint field `𝔟` at the bonds whose first end lies in `Z(σ)`, at a distance
`5M_w a_n` from the complement of `Y(σ)`, and the move reads the fluctuation within `2La_n` of
the bond.  Not proved. -/
theorem LocalisationChart.field_eq_of_stepMoveReads {D : DomainSeq S e he R} {n w : ℕ}
    (hn : n + 1 ≤ S.k) (hw : w ≤ e)
    (X : LocalisationChart S e (by omega) (S.grid (e + n) (by omega)) hG κ univ)
    (hX : X.toStepLocalisationGrid = StepLocalisationGrid.ofDomainSeq D (by omega) hw (by omega))
    (hradius : Real.exp (112 * κ) * (Real.sqrt N * ε) ≤ X.c₁₂)
    (Y : Finset (S.grid (e + n) (by omega)).Idx) {s : (S.grid (e + n) (by omega)).Idx → ℂ}
    (hs : ‖s‖ < Real.exp κ) (hsY : ∀ i ∉ Y, s i = 0) {B₁ B₂ : Form1 N (S.cellNum n)}
    (hB₁ : ‖B₁‖ < ε) (hB₂ : ‖B₂‖ < ε)
    (h : ∀ c, D.stepMoveReads n hn c ⊆ ((D.stepFluctGeometry n hn).bondsIn Y : Set _) →
      B₁ c.1 c.2 = B₂ c.1 c.2) :
    X.field s B₁ = X.field s B₂ := by
  -- the field reads the rows of the constraint field on the selection only, and the nonzero rows
  -- lie on the layer `n` of the old sequence
  have _ := @LocalisationChart.field_eq_of_eqOn
  have _ := @Lattices.SeqDom.scale_eq_and_sc_eq_of_localisationRows_ne_zero
  sorry

end StepChart

namespace DomainSeq

variable [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]

/-- **The field of the chart of a step at the parameters one is a field of the moves** (Balaban
Core `prop:action-fluctuation` and the proof of `lem:remainder-local`(i): at `s = 1` the field is
`𝓗_n(𝔟)`, `𝓗_n(0) = 0` since `U_{n+1}` is critical, `thm:critical`(iii)): for constants `W` of the
walks there is a block size `M_*(κ₁)` such that for the logarithm radius `r_G` and the numbers
`a^v_0, a^v_1, B₃` of `thm:minimiser` there is `c > 0` with the following property, for every
`κ₁ ≥ 1` and every block size `M = L^e ≥ M_*(κ₁)`, with a bound `ε₀ > 0` on `ε₁`.  In the setting
of a step of the order `n` with `ε₁ ≤ ε₀`, in which `thm:minimiser` holds for the old sequence, a
chart of `W` with the selection of all bonds of `T^{(n)}` on the grid of the old sequence at the
background `U_{n+1}` of the mean rule has, at `s = 1`, a field of the moves on the polydisc
`‖B'‖_∞ < c e^{-112κ₁}` (`IsStepMoveField`, with some constants `B₆`, `δ`): holomorphic, zero at
zero, decaying away from the moved bonds, and with `e^{ia₀𝐇(1, B')}U_{n+1}` minimal, up to a gauge
transformation, for the old sequence and the moved data at real `B'`.  Not proved. -/
theorem exists_isStepMoveField_localisationChart [ConnectedSpace G.carrier] (hG : G.LieInput)
    {L : ℕ} (hL : 28 ≤ L) (W : LocalisationWalkConstants L) :
    ∃ Mstar : ℝ → ℕ, ∀ {r : ℝ} (hr : G.IsLogRadius r) (a₀v a₁v B₃ : ℝ), 0 < a₀v → 0 < a₁v →
      ∃ c > (0 : ℝ), ∀ κ₁ : ℝ, 1 ≤ κ₁ → ∀ e : ℕ, Mstar κ₁ ≤ L ^ e → ∃ ε₀ > (0 : ℝ),
      ∀ {S : Scales}, S.L = L → ∀ {he : e ≤ S.mT} {R : ℕ} [NeZero R] {D : DomainSeq S e he R}
        {n : ℕ} (hn : n + 1 ≤ S.k) {V : Data G S} {ε₁ : ℝ},
        D.IsStepSetting hr hG a₀v a₁v B₃ (Mstar κ₁) n V ε₁ →
        MinimalOrbit hr (D.truncate n) univ hG a₀v a₁v B₃ → ε₁ ≤ ε₀ →
        ∀ (hw : W.w ≤ e)
          (X : LocalisationChart S e (by omega) (S.grid (e + n) (by omega)) hG κ₁ univ),
          X.toStepLocalisationGrid =
            StepLocalisationGrid.ofDomainSeq D (by omega) hw (by omega) →
          X.AtBackground W (D.stepBackground hr hG (TransportRule.mean S hr hG) a₀v a₁v V) →
          ∃ B₆ δ : ℝ, D.IsStepMoveField hr hG a₀v a₁v n (by omega) V
            (stepBackgroundField hr D univ hG (TransportRule.mean S hr hG) a₀v a₁v V)
            (c * Real.exp (-(112 * κ₁))) B₆ δ
            (fun B ↦ X.field 1 fun μ x ↦ (B (μ, x) : Matrix (Fin N) (Fin N) ℂ)) := by
  -- on a step whose old sequence is full the field at one is the critical solution
  -- (`StepLocalisationChart.AtBackground.field_one`), which moves the background to the minimiser
  -- (`realisesBlockField_of_criticalBall`); `prop:action-fluctuation` for upstream's background
  -- field (`exists_isStepMoveField`) gives the moved data and the minimiser of a general step
  have _ := @exists_stepLocalisationField
  have _ := @StepLocalisationChart.AtBackground.field_one
  have _ := @realisesBlockField_of_criticalBall
  have _ := @exists_isStepMoveField
  have _ := @IsStepMoveField.mono
  -- on the old sequence the rows at the bonds `𝖻(𝒪)` are the source's `𝔟`
  have _ := @DomainSeq.isLevelRow_walkSeq_iff
  -- upstream's `B'` of the step at a complex fluctuation is the move `stepMoveC`, and its value
  -- on the coordinates of the step (the proof of `lem:remainder-local`, "The fluctuation")
  have _ := @IsStepCoordinateSetting.cast_Bprime_eq_stepMoveC
  have _ := @IsStepCoordinateSetting.moveC_stepMoveC_cast_apply_eq_Psi
  have _ := @RetainedUnit.CoordSetting.CastsTo.cast_Bprime_eq_linearisedFormC
  have _ := @RetainedUnit.CoordSetting.cast_Bprime_eq_linearisedFormC_of_eqOn
  sorry

/-- **The action of the cubes at the field of the chart of a step** (Balaban Core, the proof of
`lem:remainder-local`, "The parameters", with `lem:step-field`(i) and the Lipschitz bound of the
plaquettes, `DirectAction.phiBox_lipschitz`): for constants `W` of the walks there is a block size
`M_*(κ₁)` such that for the logarithm radius `r_G` and the numbers `a^v_0, a^v_1, B₃` there are
`c > 0` and `C' ≥ 0` with the following property, for every `κ₁ ≥ 1` and every block size
`M = L^e ≥ M_*(κ₁)`, with a bound `ε₀ > 0` on `ε₁`.  In the setting of a step of the order `n` with
`ε₁ ≤ ε₀`, for a chart of `W` with the selection of all bonds of `T^{(n)}` on the grid of the old
sequence at the background `U_{n+1}` of the mean rule, for every weight `ζ` with values in
`[0, 1]` which vanishes outside a union `Y` of cubes of `π_n`, every `s` in the polydisc
`‖s‖ < e^{κ₁}` and every `B'` with `‖B'‖_∞ < c e^{-112κ₁}`, the action `Φ(ζ)` of
`e^{ia₀𝐇(s, B')}U_{n+1}` (`DirectAction.phiBox`) is at most `C'M⁴ #(Y)`: the field in the units of
the layers is at most `η₀ ≤ Ce^{112κ₁}‖𝔟‖_{∞,(-1)} ≤ Cc` (`lem:step-field`(i)), and the sum over
the `6(Ma_n/a₀)⁴` plaquettes of a cube of `π_n` is at most `C'M⁴`.  Not proved. -/
theorem exists_norm_phiBox_localisationChart_le [ConnectedSpace G.carrier] (hG : G.LieInput)
    {L : ℕ} (hL : 28 ≤ L) (W : LocalisationWalkConstants L) :
    ∃ Mstar : ℝ → ℕ, ∀ {r : ℝ} (hr : G.IsLogRadius r) (a₀v a₁v B₃ : ℝ), 0 < a₀v → 0 < a₁v →
      ∃ c > (0 : ℝ), ∃ C' ≥ (0 : ℝ), ∀ κ₁ : ℝ, 1 ≤ κ₁ → ∀ e : ℕ, Mstar κ₁ ≤ L ^ e →
      ∃ ε₀ > (0 : ℝ),
      ∀ {S : Scales}, S.L = L → ∀ {he : e ≤ S.mT} {R : ℕ} [NeZero R] {D : DomainSeq S e he R}
        {n : ℕ} (hn : n + 1 ≤ S.k) {V : Data G S} {ε₁ : ℝ},
        D.IsStepSetting hr hG a₀v a₁v B₃ (Mstar κ₁) n V ε₁ → ε₁ ≤ ε₀ →
        ∀ (hw : W.w ≤ e)
          (X : LocalisationChart S e (by omega) (S.grid (e + n) (by omega)) hG κ₁ univ),
          X.toStepLocalisationGrid =
            StepLocalisationGrid.ofDomainSeq D (by omega) hw (by omega) →
          X.AtBackground W (D.stepBackground hr hG (TransportRule.mean S hr hG) a₀v a₁v V) →
          ∀ (Y : Finset (S.grid (e + n) (by omega)).Idx) (ζ : Site S.size → ℝ),
          (∀ x, 0 ≤ ζ x ∧ ζ x ≤ 1) →
          (∀ x ∉ (S.grid (e + n) (by omega)).unionSites Y, ζ x = 0) →
          ∀ s : (S.grid (e + n) (by omega)).Idx → ℂ, ‖s‖ < Real.exp κ₁ →
          ∀ B' : Form1 N (S.cellNum n), ‖B'‖ < c * Real.exp (-(112 * κ₁)) →
            ‖DirectAction.phiBox ζ
              (D.stepBackground hr hG (TransportRule.mean S hr hG) a₀v a₁v V)
              (S.spacing 0) (X.field s B')‖ ≤ C' * ((L ^ e : ℕ) : ℝ) ^ 4 * #Y := by
  -- the bound `eq:step-field-block` with its decay, at most `ω_M` on a step, in the units of the
  -- layers, and the Lipschitz bound of the plaquettes
  have _ := @LocalisationChart.yNorm_increment_le
  have _ := @LocalisationChart.vectorBlockSpacing_mul_norm_field_apply_le
  have _ := @StepLocalisationGrid.exp_neg_separation_le
  have _ := @DirectAction.phiBox_lipschitz
  sorry

end DomainSeq

end CoreLean.WilsonLoop

end
