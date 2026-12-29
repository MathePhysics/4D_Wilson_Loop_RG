module

public import CoreLean.WilsonLoop.Core.LocalQuadraticSum
public import CoreLean.WilsonLoop.Core.MinimiserLocality
public import CoreLean.WilsonLoop.Core.SequenceTruncate
public import CoreLean.WilsonLoop.Core.TorusFluctIntegral

/-!
# The remainder of the fluctuation in the setting of a step

In the setting of a step of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`,
`def:step-setting`): a sequence of domains `D` of the order `n + 1` with data `V`, the background
`U_{n+1}`, the field `V^{(n)} = M^n(U_{n+1})` and the coordinates `B̃ ↦ e^{iB'}V^{(n)}` of
`thm:fluctuation-coordinates`, this file defines the remainder `𝐏^{(n)}(g; A)` of the fluctuation
(`def:fluctuation-remainder`) as the remainder of `eq:fluctuation-weight`, for real `A`:

`𝐏^{(n)}(g; A) = ½ ⟨A, C^*Δ^{(n)}C A⟩
  - g⁻² [A(U_n(e^{iB'}V^{(n)})) - A(U_{n+1}) + 𝐆(Γ_{n+1}, e^{iB'}V^{(n)})] + log(𝒥 / 𝒥|_{A=0})`,

`B' = B'(gA)`, `U_n(·)` the minimal configuration of the old sequence `Ω_1 ⊃ ⋯ ⊃ Ω_n` for the data
with the given field on the layer `n`.  It splits as `𝐏 = 𝐏_g + log(𝒥/𝒥|_{A=0})`, the part
`𝐏_g` of the action and the gauge fixing being `Σ_Y 𝐕_g(Y; A)` and the Jacobian `Σ_Y 𝐕_J(Y; A)`
in `lem:remainder-local`(i).

## Main definitions

In the namespace `DomainSeq`, for a sequence `D`, a transport rule `𝔱` and data `V`:
* `D.StepFluct hG n hn`: the functions on `𝖻^*(𝒪)` with values in `𝔤`;
* `D.stepReference`: `V^{(n)}` on the unit lattice of `T^{(n+1)}`;
* `D.stepMovedField g A`: the field `e^{iB'(gA)} V^{(n)}` of `T^{(n)}`;
* `D.orderBackground p V'`: `U_p(V')`, the minimal configuration of `D.truncate p` (the field
  itself at `p = 0`); `D.stepOldBackground g A`: `U_n(e^{iB'}V^{(n)})`;
* `D.stepGaugeFixing g A`, `D.stepJacobianRatio g A`, `D.stepGaussForm`;
* `D.stepActionRemainder g A`: `𝐏_g`; `D.stepRemainder g A`: `𝐏^{(n)}(g; A)`.
* `D.stepFluctGeometry n hn`: the domains `Y ∈ 𝐃_n` of the step, the connected unions of cubes of
  `π_n`, on the bonds `𝖻^*(𝒪)` (`Scales.stepGeometry` through `D.stepStarBond`), a geometry of the
  Core's estimates with the block size `M` (`isCoreGeometry_stepFluctGeometry`).

## Main statements

* `DomainSeq.neg_half_stepGaussForm_add_stepRemainder`: `eq:fluctuation-weight`.
* `DomainSeq.sq_mul_stepActionRemainder`, `DomainSeq.stepJacobianRatio_eq_one_smul`:
  `lem:remainder-local`(iv), `g² 𝐏_g(g; A) = 𝐏_g(1; gA)` and `𝒥` reads `gA` only.
* `torusRemainder_eq_stepRemainder`: the remainder of the torus (`torusRemainder`) is that of the
  torus sequence.

## Implementation notes

* **The definition.**  As `torusRemainder` and `HistoryTests.BoundaryChangeStep.fluctRemainder`,
  `𝐏^{(n)}` is defined by `eq:fluctuation-weight` at real `A`.  The Core's explicit formula
  `eq:fluctuation-remainder` is upstream's `RetainedUnit.fluctRemainder` (`RemP.lean`); that it
  agrees with the present one is not proved: upstream's `RetainedUnit.fluctuation_weight_core`
  (`RemWeight.lean`) takes the expansion of the action as a hypothesis.  The torus remainder is
  the present one at the torus sequence (`torusRemainder_eq_stepRemainder`);
  `HistoryTests.BoundaryChangeStep.fluctRemainder` (with values in `ℂ`, at a step of a history)
  is not yet connected to it.
* **The local terms.**  The local form of `𝐏_g` (`lem:remainder-local`) and its bound are in
  `Core/StepRemainderLocal.lean`.
* **The rule.**  The objects are defined for every transport rule `𝔱`, the background and the
  gauge fixing being formed with the same rule.

## References

* Core, `def:step-setting`, `def:fluctuation-remainder`, `eq:fluctuation-weight`,
  `lem:remainder-local`, `eq:remainder-local-bounds`, `eq:domain-sum`,
  `thm:fluctuation-coordinates`, `eq:jacobian`, `def:unit-form`.
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

variable {N : ℕ}

open _root_.CoreLean.GaugeGroup

namespace DomainSeq

section Objects

variable [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} (hr : G.IsLogRadius r)
  {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} (D : DomainSeq S e he R) [NeZero R]
  (hG : G.LieInput) (𝔱 : TransportRule G S) (a₀v a₁v : ℝ) (n : ℕ) (hn : n + 1 ≤ S.k)
  (V : Data G S)

/-- **The fluctuation fields of a step** (Core, `def:step-setting`(ii),
`def:fluctuation-remainder`): the functions on the bonds `𝖻^*(𝒪)` of the unit lattice of
`T^{(n+1)}` with values in `𝔤`. -/
abbrev StepFluct : Type _ := (D.stepCoordinateSets n hn).starBonds → LieSpace hG

/-- **The field `V^{(n)} = M^n(U_{n+1})` of a step** on the unit lattice of `T^{(n+1)}` (Core,
`def:step-setting`(iii), `eq:evaluation-field`): the reference field of the coordinates of the
fluctuation. -/
def stepReference : GField G (S.L * S.cellNum (n + 1)) :=
  (evaluationField hr D univ hG 𝔱 a₀v a₁v n hn V).cast (S.L_mul_cellNum_succ (by omega)).symm

/-- **The field `e^{iB'(gA)} V^{(n)}` of a fluctuation** (Core, `eq:fluctuation-coordinates`,
`eq:fluctuation-weight`): the coordinates `Ψ(W, gA)` about `V^{(n)}` (`fluctCoord`) on the bonds
`𝖻'` of the step, `V^{(n)}` on the other bonds, a gauge field of `T^{(n)}`. -/
def stepMovedField (g : ℝ) (A : D.StepFluct hG n hn) : GField G (S.cellNum n) :=
  (GField.glue (D.stepCoordinateSets n hn).fine
    (fluctCoord hG r S.L (D.stepCoordinateSets n hn) (D.stepReference hr hG 𝔱 a₀v a₁v n hn V)
      (g • A))
    (D.stepReference hr hG 𝔱 a₀v a₁v n hn V)).cast (S.L_mul_cellNum_succ (by omega))

/-- **The minimal configuration `U_p(V')` of the sequence of the order `p`** (Core,
`def:step-setting`, `eq:fluctuation-weight`): the minimal configuration of the sequence
`Ω_1 ⊃ ⋯ ⊃ Ω_p` (`D.truncate p`) for the data `V'` in the axial gauge of the rule `𝔱`; at the
order `0` the field `V'_0` itself. -/
def orderBackground (p : ℕ) (V' : Data G S) : GField G S.size :=
  if p = 0 then V'.background
  else stepBackgroundField hr (D.truncate p) univ hG 𝔱 a₀v a₁v V'

variable {hr D hG 𝔱 a₀v a₁v} in
omit [NeZero N] [NeZero R] in
/-- **`U_p(V')` reads the data up to the order `p` only** (`axialMinimiser_congr_of_forall_le`):
the sequence `D.truncate p` has no layer above `p`. -/
theorem orderBackground_congr {p : ℕ} {V' V'' : Data G S} (h : ∀ i ≤ p, V' i = V'' i) :
    D.orderBackground hr hG 𝔱 a₀v a₁v p V' = D.orderBackground hr hG 𝔱 a₀v a₁v p V'' := by
  have hb : V'.background = V''.background := by
    rw [Data.background, Data.background, h 0 p.zero_le]
  unfold orderBackground
  split_ifs with hp
  · exact hb
  · rw [stepBackgroundField, stepBackgroundField,
      axialMinimiser_congr_of_forall_le h (by simp [truncate]), hb]

/-- **The configuration `U_n(e^{iB'}V^{(n)})`** (Core, `eq:fluctuation-weight`): the minimal
configuration of the old sequence `Ω_1 ⊃ ⋯ ⊃ Ω_n` for the data `V` with the field
`e^{iB'}V^{(n)}` (`stepMovedField`) on the layer `n`. -/
def stepOldBackground (g : ℝ) (A : D.StepFluct hG n hn) : GField G S.size :=
  D.orderBackground hr hG 𝔱 a₀v a₁v n
    (Function.update V n (D.stepMovedField hr hG 𝔱 a₀v a₁v n hn V g A))

/-- **The gauge-fixing function `𝐆(Γ_{n+1}, e^{iB'}V^{(n)})` of a step** (Core,
`eq:gauge-fixing-function`, `eq:fluctuation-weight`): at the points `Γ_{n+1}` of `T^{(n+1)}` in
`Ω_{n+1}`, with the transports of the rule `𝔱`. -/
def stepGaugeFixing (g : ℝ) (A : D.StepFluct hG n hn) : ℝ :=
  𝔱.gaugeFixingFunction n hn ((S.cells (n + 1) hn).pointsIn (D.Ω (n + 1)))
    (D.stepMovedField hr hG 𝔱 a₀v a₁v n hn V g A)

/-- **The Jacobian ratio `𝒥(gA) / 𝒥(0)` of a step** (Core, `eq:jacobian`, `eq:fluctuation-weight`)
of the coordinates about `V^{(n)}`. -/
def stepJacobianRatio (g : ℝ) (A : D.StepFluct hG n hn) : ℝ :=
  fluctJacobian hG r S.L (D.stepCoordinateSets n hn)
      (D.stepReference hr hG 𝔱 a₀v a₁v n hn V).toConfig (g • A) /
    fluctJacobian hG r S.L (D.stepCoordinateSets n hn)
      (D.stepReference hr hG 𝔱 a₀v a₁v n hn V).toConfig 0

/-- **The form `⟨A, C^*Δ^{(n)}C A⟩` of a step** (Core, `def:unit-form`, `thm:small-field-step`(iii))
at the background `(U_{n+1}, J(U_{n+1}))` (`stepBackgroundData`), on the functions on `𝖻^*(𝒪)`. -/
def stepGaussForm : QuadraticForm ℝ (D.StepFluct hG n hn) :=
  unitRealForm hG (D.stepBackgroundData hr hG 𝔱 a₀v a₁v n hn V)
    (D.stepCoordinateSets n hn).starBonds

/-- **The part `𝐏_g` of the remainder of the action and the gauge fixing** (Core,
`def:fluctuation-remainder`, `eq:fluctuation-weight`; `Σ_Y 𝐕_g(Y; A)` of `lem:remainder-local`(i)):
`½ ⟨A, C^*Δ^{(n)}C A⟩ - g⁻² [A(U_n(e^{iB'}V^{(n)})) - A(U_{n+1}) + 𝐆(Γ_{n+1}, e^{iB'}V^{(n)})]`,
the remainder `𝐏^{(n)}` without the Jacobian. -/
def stepActionRemainder (g : ℝ) (A : D.StepFluct hG n hn) : ℝ :=
  D.stepGaussForm hr hG 𝔱 a₀v a₁v n hn V A / 2 -
    (g ^ 2)⁻¹ * ((action (D.stepOldBackground hr hG 𝔱 a₀v a₁v n hn V g A).toConfig).re -
      (action (D.stepBackground hr hG 𝔱 a₀v a₁v V)).re +
      D.stepGaugeFixing hr hG 𝔱 a₀v a₁v n hn V g A)

/-- **The remainder `𝐏^{(n)}(g; A)` of the fluctuation of a step** (Core,
`def:fluctuation-remainder`), as the remainder of `eq:fluctuation-weight` at real `A`:
`𝐏_g + log(𝒥 / 𝒥|_{A=0})` (`stepActionRemainder`, `stepJacobianRatio`).  The Core's explicit
formula `eq:fluctuation-remainder` is upstream's `RetainedUnit.fluctRemainder`; that the two agree
is not proved (upstream's `RetainedUnit.fluctuation_weight_core` assumes the expansion of the
action).  `Real.log` gives a junk value where `𝒥(gA) / 𝒥(0) ≤ 0`. -/
def stepRemainder (g : ℝ) (A : D.StepFluct hG n hn) : ℝ :=
  D.stepActionRemainder hr hG 𝔱 a₀v a₁v n hn V g A +
    Real.log (D.stepJacobianRatio hr hG 𝔱 a₀v a₁v n hn V g A)

/-- **`eq:fluctuation-weight` in the setting of a step** (Core, `def:fluctuation-remainder`):
`-g⁻² [A(U_n(e^{iB'}V^{(n)})) - A(U_{n+1}) + 𝐆(Γ_{n+1}, e^{iB'}V^{(n)})] + log(𝒥 / 𝒥|_{A=0})
  = -½ ⟨A, C^*Δ^{(n)}C A⟩ + 𝐏^{(n)}(g; A)`. -/
theorem neg_half_stepGaussForm_add_stepRemainder (g : ℝ) (A : D.StepFluct hG n hn) :
    -(g ^ 2)⁻¹ * ((action (D.stepOldBackground hr hG 𝔱 a₀v a₁v n hn V g A).toConfig).re -
        (action (D.stepBackground hr hG 𝔱 a₀v a₁v V)).re +
        D.stepGaugeFixing hr hG 𝔱 a₀v a₁v n hn V g A) +
      Real.log (D.stepJacobianRatio hr hG 𝔱 a₀v a₁v n hn V g A) =
    -(D.stepGaussForm hr hG 𝔱 a₀v a₁v n hn V A / 2) +
      D.stepRemainder hr hG 𝔱 a₀v a₁v n hn V g A := by
  rw [stepRemainder, stepActionRemainder]
  ring

/-- The part of the action and the gauge fixing is the remainder without the Jacobian. -/
theorem stepActionRemainder_eq_sub (g : ℝ) (A : D.StepFluct hG n hn) :
    D.stepActionRemainder hr hG 𝔱 a₀v a₁v n hn V g A =
      D.stepRemainder hr hG 𝔱 a₀v a₁v n hn V g A -
        Real.log (D.stepJacobianRatio hr hG 𝔱 a₀v a₁v n hn V g A) := by
  rw [stepRemainder, add_sub_cancel_right]

/-! ### The scaling, `lem:remainder-local`(iv) -/

omit [NeZero N] [NeZero R] in
/-- The field `e^{iB'(gA)} V^{(n)}` reads `g` and `A` through `gA` only. -/
theorem stepMovedField_eq_one_smul (g : ℝ) (A : D.StepFluct hG n hn) :
    D.stepMovedField hr hG 𝔱 a₀v a₁v n hn V g A =
      D.stepMovedField hr hG 𝔱 a₀v a₁v n hn V 1 (g • A) := by
  rw [stepMovedField, stepMovedField, one_smul]

omit [NeZero N] [NeZero R] in
/-- `U_n(e^{iB'}V^{(n)})` reads `g` and `A` through `gA` only. -/
theorem stepOldBackground_eq_one_smul (g : ℝ) (A : D.StepFluct hG n hn) :
    D.stepOldBackground hr hG 𝔱 a₀v a₁v n hn V g A =
      D.stepOldBackground hr hG 𝔱 a₀v a₁v n hn V 1 (g • A) := by
  rw [stepOldBackground, stepOldBackground, stepMovedField_eq_one_smul]

omit [NeZero N] [NeZero R] in
/-- `𝐆(Γ_{n+1}, e^{iB'}V^{(n)})` reads `g` and `A` through `gA` only. -/
theorem stepGaugeFixing_eq_one_smul (g : ℝ) (A : D.StepFluct hG n hn) :
    D.stepGaugeFixing hr hG 𝔱 a₀v a₁v n hn V g A =
      D.stepGaugeFixing hr hG 𝔱 a₀v a₁v n hn V 1 (g • A) := by
  rw [stepGaugeFixing, stepGaugeFixing, stepMovedField_eq_one_smul]

omit [NeZero N] [NeZero R] in
/-- **The Jacobian ratio reads `g` and `A` through `gA` only** (Core, `lem:remainder-local`(iv),
for `𝐕_J`). -/
theorem stepJacobianRatio_eq_one_smul (g : ℝ) (A : D.StepFluct hG n hn) :
    D.stepJacobianRatio hr hG 𝔱 a₀v a₁v n hn V g A =
      D.stepJacobianRatio hr hG 𝔱 a₀v a₁v n hn V 1 (g • A) := by
  rw [stepJacobianRatio, stepJacobianRatio, one_smul]

/-- **`g² 𝐏_g(g; A) = 𝐏_g(1; gA)`** (Core, `lem:remainder-local`(iv), for `𝐕_g`): the part of the
action and the gauge fixing times `g²` reads `g` and `A` through `gA` only. -/
theorem sq_mul_stepActionRemainder {g : ℝ} (hg : g ≠ 0) (A : D.StepFluct hG n hn) :
    g ^ 2 * D.stepActionRemainder hr hG 𝔱 a₀v a₁v n hn V g A =
      D.stepActionRemainder hr hG 𝔱 a₀v a₁v n hn V 1 (g • A) := by
  rw [stepActionRemainder, stepActionRemainder, QuadraticMap.map_smul,
    stepOldBackground_eq_one_smul, stepGaugeFixing_eq_one_smul, smul_eq_mul, one_pow, inv_one,
    one_mul]
  field_simp

/-! ### The domains of a step -/

omit [NeZero R] in
/-- A star bond of the coordinates of a step is a bond of `𝖻^*(𝒪)` (`stepStarBonds`) of `T^{(n)}`
(`starBonds_stepCoordinateSets`). -/
theorem unitBond_symm_mem_stepStarBonds (b : (D.stepCoordinateSets n hn).starBonds) :
    (S.unitBond n hn).symm b ∈ S.stepStarBonds n hn (D.Ω (n + 1)) := by
  rw [← Scales.mem_unitStarBonds, Equiv.apply_symm_apply, ← starBonds_stepCoordinateSets]
  exact b.2

/-- **The bond of `T^{(n)}` of a star bond of the coordinates of a step**: the star bonds of the
unit lattice of `T^{(n+1)}` are the bonds `𝖻^*(𝒪)` of `T^{(n)}` (`Scales.unitBond`). -/
def stepStarBond (b : (D.stepCoordinateSets n hn).starBonds) :
    S.stepStarBonds n hn (D.Ω (n + 1)) :=
  ⟨(S.unitBond n hn).symm b, D.unitBond_symm_mem_stepStarBonds n hn b⟩

omit [NeZero R] in
theorem stepStarBond_injective : Function.Injective (D.stepStarBond n hn) :=
  fun _ _ h ↦ Subtype.ext ((S.unitBond n hn).symm.injective (congrArg Subtype.val h))

/-- **The domains of a step** (Core, `def:step-setting`, `lem:remainder-local`): the cube geometry
of a step (`Scales.stepGeometry`) on the star bonds `𝖻^*(𝒪)` of the coordinates, with the domains
`Y ∈ 𝐃_n`, the connected unions of cubes of the grid `π_n` of side `M a_n`, their linear sizes, and
no marked sets; a bond lies in a domain if its two ends do. -/
def stepFluctGeometry :
    FluctuationGeometry (D.stepCoordinateSets n hn).starBonds
      (Cubes.domains (S.grid (e + n) (by omega)).num) Empty (S.grid (e + n) (by omega)).Idx :=
  (S.stepGeometry n (by omega) (S.grid (e + n) (by omega)) (S.stepStarBonds n hn (D.Ω (n + 1)))
    isEmptyElim).comapBonds (D.stepStarBond n hn)

omit [NeZero R] in
/-- **The domains of a step are a geometry of the Core's estimates with the block size `M`**
(`Scales.isCoreGeometry_stepGeometry`): a union of `k` cubes of `π_n` carries at most
`8M⁴k` bonds of `𝖻^*(𝒪)`, and for `κ ≥ κ_c` the sum of `e^{-κ d_n(Y)}` over the domains through a
cube is at most `c_dom` (`eq:domain-sum`). -/
theorem isCoreGeometry_stepFluctGeometry {κ : ℝ} (hκ : kappaC ≤ κ) :
    (D.stepFluctGeometry n hn).IsCoreGeometry ((S.L ^ e : ℕ) : ℝ) κ PolymerGrid.D7 :=
  (Scales.isCoreGeometry_stepGeometry (pow_dvd_pow S.L (Nat.le_add_left n e)) (by
    rw [show (S.grid (e + n) (by omega)).side = S.L ^ (e + n) from rfl,
      Nat.pow_div (by omega) S.L_pos, Nat.add_sub_cancel]) hκ).comapBonds
    (D.stepStarBond_injective n hn)

omit [NeZero R] in
/-- The linear size of a domain of a step is at most its number of cubes. -/
theorem size_stepFluctGeometry_le_card (Y : Cubes.domains (S.grid (e + n) (by omega)).num) :
    (D.stepFluctGeometry n hn).size Y ≤ #((D.stepFluctGeometry n hn).domainCubes Y) :=
  Scales.size_stepGeometry_le_card (hj := by omega) (B₀ := S.stepStarBonds n hn (D.Ω (n + 1)))
    (markedCubes := (isEmptyElim : Empty → _)) Y

end Objects

/-! ### The old sequence of a step -/

/-- **A truncation fits the same numbers**: the conditions of `FitsBlock` read the scales, the
block size and the separation only, which `D.truncate n` keeps. -/
theorem FitsBlock.truncate {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} {D : DomainSeq S e he R}
    {L eM₁ R₂ : ℕ} (h : D.FitsBlock L eM₁ R₂) (n : ℕ) : (D.truncate n).FitsBlock L eM₁ R₂ :=
  ⟨h.L_eq, h.eM₁_le, h.R₂_mul_le, h.ten_mul_lt⟩

end DomainSeq

namespace MinimiserConstants

variable [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} {hr : G.IsLogRadius r}
  {hG : G.LieInput} {L : ℕ} {K : MinimiserConstants G r L}

/-- **`thm:minimiser`(ii) for the old sequence of a step** (Core, the remark after
`def:step-setting`): at the numbers of the theorem, the old sequence `Ω_1 ⊃ ⋯ ⊃ Ω_n` of a
sequence which fits them (`D.truncate n`) has its minimal orbit on the torus. -/
theorem IsMinimalOrbit.minimalOrbit_truncate (h : K.IsMinimalOrbit hr hG) {S : Scales} {e : ℕ}
    {he : e ≤ S.mT} {R : ℕ} [NeZero R] {D : DomainSeq S e he R} (hK : K.Fits D) (n : ℕ) :
    MinimalOrbit hr (D.truncate n) univ hG K.a₀v K.a₁v K.B₃ :=
  h.minimalOrbit_univ (hK.truncate n)

end MinimiserConstants

/-! ### The torus -/

section Torus

variable [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} (hr : G.IsLogRadius r)
  (hG : G.LieInput) (S : Scales) (e : ℕ) (he : e ≤ S.mT) (R : ℕ) [NeZero R] (a₀v a₁v : ℝ)

omit [NeZero N] [NeZero R] in
/-- **`U_p(W)` of the torus is the minimal configuration of the order `p`** of every torus
sequence of an order `q ≥ p` (`DomainSeq.orderBackground`), with the mean rule. -/
theorem torusBackground_eq_orderBackground {q : ℕ} (hq : q ≤ S.k) {p : ℕ} (hpq : p ≤ q)
    (W : GField G (S.cellNum p)) :
    torusBackground hr hG S e he R a₀v a₁v p (hpq.trans hq) W =
      (DomainSeq.torus S e he R q hq).orderBackground hr hG (TransportRule.mean S hr hG) a₀v a₁v p
        (Data.ofLayer p W) := by
  unfold torusBackground DomainSeq.orderBackground
  split_ifs
  · rfl
  · rw [DomainSeq.truncate_torus hq hpq]

variable (n : ℕ) (hn : n + 1 ≤ S.k)

/-- **The remainder of the torus is that of the torus sequence** (Core, `def:fluctuation-remainder`,
`def:step-setting`): `torusRemainder` is `DomainSeq.stepRemainder` at the torus sequence of the
order `n + 1`, the data `W` on the layer `n + 1` and the mean rule. -/
theorem torusRemainder_eq_stepRemainder (g : ℝ) (W : GField G (S.cellNum (n + 1)))
    (A : TorusFluct hG S e he R n hn) :
    torusRemainder hr hG S e he R a₀v a₁v n hn g W A =
      (DomainSeq.torus S e he R (n + 1) hn).stepRemainder hr hG (TransportRule.mean S hr hG) a₀v
        a₁v n hn (Data.ofLayer (n + 1) W) g A := by
  have hold : torusBackground hr hG S e he R a₀v a₁v n (by omega)
      (torusMovedField hr hG S e he R a₀v a₁v n hn g W A) =
      (DomainSeq.torus S e he R (n + 1) hn).stepOldBackground hr hG (TransportRule.mean S hr hG)
        a₀v a₁v n hn (Data.ofLayer (n + 1) W) g A := by
    rw [torusBackground_eq_orderBackground hr hG S e he R a₀v a₁v hn n.le_succ,
      DomainSeq.stepOldBackground]
    refine DomainSeq.orderBackground_congr fun i hi ↦ ?_
    rcases hi.lt_or_eq with hi | rfl
    · rw [Function.update_of_ne hi.ne, Data.ofLayer, Data.ofLayer, Pi.mulSingle_eq_of_ne hi.ne,
        Pi.mulSingle_eq_of_ne (by omega)]
    · rw [Function.update_self, Data.ofLayer_same]
      rfl
  have hP : (S.cells (n + 1) hn).pointsIn ((DomainSeq.torus S e he R (n + 1) hn).Ω (n + 1)) =
      univ := by
    ext z
    simp
  rw [torusRemainder_eq, DomainSeq.stepRemainder, DomainSeq.stepActionRemainder, hold,
    torusBackground_of_ne_zero hr hG S e he R a₀v a₁v hn n.succ_ne_zero, torusGaugeFixing,
    DomainSeq.stepGaugeFixing, hP]
  have hΓ : torusGaussForm hr hG S e he R a₀v a₁v n hn W A =
      (DomainSeq.torus S e he R (n + 1) hn).stepGaussForm hr hG (TransportRule.mean S hr hG) a₀v
        a₁v n hn (Data.ofLayer (n + 1) W) A := by
    rw [torusGaussForm, torusBackground_of_ne_zero hr hG S e he R a₀v a₁v hn n.succ_ne_zero]
    -- `rfl` checks the definitional equality by unfolding the sets of bonds; `congr` compares
    -- the arguments
    congr 1
  have hV : torusMovedField hr hG S e he R a₀v a₁v n hn g W A =
      (DomainSeq.torus S e he R (n + 1) hn).stepMovedField hr hG (TransportRule.mean S hr hG) a₀v
        a₁v n hn (Data.ofLayer (n + 1) W) g A := rfl
  have hJ : torusJacobianRatio hr hG S e he R a₀v a₁v n hn g W A =
      (DomainSeq.torus S e he R (n + 1) hn).stepJacobianRatio hr hG (TransportRule.mean S hr hG)
        a₀v a₁v n hn (Data.ofLayer (n + 1) W) g A := rfl
  rw [hΓ, hV, hJ, DomainSeq.stepBackground]
  ring

end Torus

end CoreLean.WilsonLoop
