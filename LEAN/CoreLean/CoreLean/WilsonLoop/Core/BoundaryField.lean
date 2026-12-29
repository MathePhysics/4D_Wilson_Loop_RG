module

public import CoreLean.BoundaryCovariance
public import CoreLean.WilsonLoop.Core.BoundaryGeometry
public import CoreLean.WilsonLoop.Core.CubeProblem
public import CoreLean.WilsonLoop.Core.LocalisedSequence
public import CoreLean.WilsonLoop.Core.StepBackground
public import CoreLean.WilsonLoop.Core.StepRegions

/-!
# The boundary field of a step — `def:boundary-field`(i)–(iii), `eq:covariant-boundary-field`

A step of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`, `sec:boundary-change`) replaces, on
the bonds `𝖲` near the set `S_{n+1}`, the field `V^{(n)}` of `eq:evaluation-field` by the
corresponding field of a minimiser determined by the fields in the complement of `Λ_{n+1}`, and
the difference is the *boundary field*:

* (i) `𝖸 = cl(Λ_n \ Λ_{n+1})` (at the order `n = 0`, its part in `Ω₁^∼`: `Label.boundaryRegion`),
  and `U_𝖸` is the minimal configuration, on the support `𝖸` and in the axial gauge, of
  the sequence `{Ω_i ∩ Ω_i(𝖸)}_{i ≤ n+1}` of the new label localised to `𝖸`
  (`def:localised-sequence`), for the data which on the bonds of the layer `i` are
  `M^i(Q^{s*}_{n+1} V_{n+1})` in `Ω_{n+1}` and `M^i(Q^{s*}_n V_n)` elsewhere;
  `V^{(n)}_𝖸 = M^n(U_𝖸)`;
* (ii) `𝐇^{(n)}(b) = (1/i) log(V^{(n)}(b) V^{(n)}_𝖸(b)⁻¹)` on `𝖲` (`eq:boundary-field`);
* (iii) for a configuration `𝐔` on `T^{(0)}`, `U_𝖸(𝐔)` and `V^{(n)}_𝖸(𝐔)` are formed with
  `V_{n+1} = M^{n+1}(𝐔)`, `V_n = M^n(𝐔)`, `τ_x(𝐔) = τ_{y,x}(𝐔)` for an end `x ∈ Ω_{n+1}` of a bond
  of `𝖲`, `y` the point of `T^{(n+1)}` whose block contains `x`, and `τ_x(𝐔) = 1` otherwise, and

  `𝐇^{(n)}(𝐔)(b) = Ad_{τ_{b₋}(𝐔)}⁻¹ (1/i) log(τ_{b₋}(𝐔) M^n(𝐔)(b) τ_{b₊}(𝐔)⁻¹ V^{(n)}_𝖸(𝐔)(b)⁻¹)`
  (`eq:covariant-boundary-field`).

This file defines these objects for a general sequence of domains `D` (the sequence of the new
label) and a set `Y` (the set `𝖸`); `Core/LabelBoundaryField.lean` specialises them to a label
formed by a step and to the formation of a label.

## Main definitions

* `CoreLean.WilsonLoop.mixedData`: the data `M^i(Q^{s*}_{n+1} V_{n+1})` on the bonds in `Ω` and
  `M^i(Q^{s*}_n V_n)` on the others.
* `CoreLean.WilsonLoop.BoundaryNumbers`: the numbers of the boundary field of a step (the log
  radius, `𝔤`, the transport rule, `M_c`, `M₁`, `a^v_0`, `a^v_1`), for a sequence with the block
  size `M ≥ M_c` and the separation `R ≥ 27`.
* `CoreLean.WilsonLoop.DomainSeq.boundarySeq`, `DomainSeq.boundaryData`: the localised sequence of
  the order `n + 1` and its mixed data.
* `CoreLean.WilsonLoop.DomainSeq.localisedMinimiser`: `U_𝖸`, the axial minimiser of the localised
  sequence on the support `Y` for the mixed data, made measurable (`measurableAxialMinimiser`);
  `DomainSeq.localisedField`: `V^{(n)}_𝖸 = M^n(U_𝖸)`.
* `CoreLean.WilsonLoop.DomainSeq.stepTransport`: `τ_x(𝐔)`.
* `CoreLean.WilsonLoop.boundaryValue`: the value `Ad_{τ₋}⁻¹ (1/i) log(τ₋ M τ₊⁻¹ V⁻¹)` at a bond.
* `CoreLean.WilsonLoop.DomainSeq.boundaryFieldOfFields`: `𝐇^{(n)}` of `eq:boundary-field`, at given
  fields `V_{n+1}`, `V_n` and `V^{(n)}`; `DomainSeq.covariantBoundaryField`: `𝐇^{(n)}(𝐔)` of
  `eq:covariant-boundary-field`, a function of the configuration `𝐔`.

## Main statements

* `CoreLean.WilsonLoop.boundaryValue_gauge`: the algebra of `lem:boundary-covariance`(i), from
  upstream's `CoreLean.BoundaryCov.boundary_covariance`.
* `Measurable.boundaryValue`: the value at a bond is a Borel function (with
  `CoreLean.measurable_LogM` of `GaugeGroup/Logarithm.lean`).
* `CoreLean.WilsonLoop.DomainSeq.localisedMinimiser_eq_axialMinimiser`: under the hypotheses of
  `thm:minimiser` on `Y` and `0 ≤ a^v_0 ≤ c₂`, `U_𝖸` is the axial minimiser of the Core.
* `CoreLean.WilsonLoop.measurable_mixedData`, `DomainSeq.measurable_localisedMinimiser`,
  `DomainSeq.measurable_localisedField`, `DomainSeq.measurable_stepTransport`,
  `DomainSeq.measurable_covariantBoundaryField`: `U_𝖸`, `V^{(n)}_𝖸`, `τ_x` and `𝐇^{(n)}(𝐔)` are
  Borel functions of the fields, with no hypothesis.
* `CoreLean.WilsonLoop.DomainSeq.stepTransport_gauge`: `τ_x(𝐔^w) = ŵ(x) τ_x(𝐔) w(x)⁻¹`
  (`lem:chain-transport`(i) for the transports of the step).
* `CoreLean.WilsonLoop.DomainSeq.covariantBoundaryField_eq_boundaryFieldOfFields`:
  `lem:boundary-covariance`(ii), first statement: where the transports are trivial, `𝐇^{(n)}(𝐔)` is
  `eq:boundary-field` at the data of `𝐔`; `.covariantBoundaryField_eq_of_notMem`: the same off
  `Ω_{n+1}`.

## Implementation notes

* **Real configurations.**  The configurations are gauge fields with values in `G`, as the axial
  minimiser (`axialMinimiser`, ledger #117); the analytic continuation of `𝐇^{(n)}(𝐔)` to complex
  configurations, along which the boundary terms are holomorphic in the boundary field, is not
  formalised.  The densities read `𝐇` at the background, a gauge field (`def:other-terms`(ii)).
* **Total functions.**  The Core defines `𝐇^{(n)}(𝐔)` "wherever the configurations and the
  logarithm are defined".  Here the minimiser takes its junk value off regular data
  (`axialMinimiser`), the averages theirs off their domains (`fieldAverage`), and the logarithm is
  the series `CoreLean.LogM`, a total function; the definitions are total, and the statements say
  where they are the Core's objects.
* **Measurability.**  The Core integrates functions of `𝐇^{(n)}(𝐔)` (the boundary terms of a
  density, `def:other-terms`(ii)) and leaves its measurability implicit.  The localised minimiser
  is `measurableAxialMinimiser`, the axial minimiser if it is a Borel function of the data and the
  trivial field otherwise, so that `𝐇^{(n)}(𝐔)` is a Borel function of `𝐔` with no hypothesis
  (`DomainSeq.measurable_covariantBoundaryField`); under the hypotheses of `thm:minimiser` on `Y`
  and `0 ≤ a^v_0 ≤ c₂` the axial minimiser is Borel (`measurable_axialMinimiser_of_le`) and the two
  agree (`DomainSeq.localisedMinimiser_eq_axialMinimiser`), which is where the statements on
  `U_𝖸` (`lem:boundary-covariance`) read it.
* **The mixed data.**  A bond of a layer "in `Ω_{n+1}`" is read as a bond with an end in `Ω_{n+1}`
  (`Scales.bondsMeeting`): on the layer `n + 1` these are the bonds `𝖼(Ω_{n+1})` of the data
  `V_{n+1}` of the new label.  For the data of a configuration the two readings agree on this
  layer (`M^{n+1}(Q^{s*}_n M^n 𝐔) = M(M^n 𝐔) = M^{n+1} 𝐔` there, by the remark after
  `def:cube-minimiser` and `fieldAverage_succ`), and in the geometry of a step the bonds of the
  lower layers of the localised sequence which have an end in `Ω_{n+1}` have both
  (`Label.distGE_step_Ω_sdiff_boundarySeq`; the proof of `lem:boundary-covariance` uses only such
  bonds).  The data are given on all the lattices
  `T^{(i)}`, `i ≤ k`, as everywhere in the Core files (`CoreLean.WilsonLoop.Data`); only their
  values on the bonds of the layers enter.
* **The continuation of `U_𝖸`.**  `M^n` is applied to the minimiser on `Y` continued off `Y` by
  the datum of the layer `0`, as in `evaluationField`; on the bonds of `𝖲` the continuation does
  not matter once the averages are shown to be local.
* **The bonds.**  The boundary field is first a function on the positive bonds `(μ, y)` of
  `T^{(n)}`; `Label.stepBoundaryField` records it at the records `(μ, x)`, `x` the fine site of the
  first end (`Scales.fineBond`), of the bonds of `𝖲`, and puts `0` elsewhere (the terms read the
  boundary field on `𝖲` only, `def:other-terms`(ii)).
* **The group.**  The statements do not assume the group connected; the Core's group is compact and
  connected (`sec:group`).  Where `thm:minimiser` enters, it is the hypothesis `MinimalOrbit`, which
  `exists_isMinimalOrbit` proves for a connected group.

## References

* Core, `def:localised-sequence`, `def:chain-transport`, `lem:chain-transport`,
  `def:boundary-field`(i)–(iii), `eq:boundary-field`, `eq:covariant-boundary-field`,
  `lem:boundary-covariance`, `def:other-terms`(ii).
-/

@[expose] public section

open Finset

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

open CoreLean.Average (logU logU_conj)

/-! ### The value at a bond -/

/-- **The boundary field at a bond** (Core, `eq:covariant-boundary-field`): for the transports
`τ₋`, `τ₊` at the ends of the bond, the average `M` of the configuration and the field `V` of the
localised minimiser at the bond, `Ad_{τ₋}⁻¹ (1/i) log(τ₋ M τ₊⁻¹ V⁻¹)`, with the logarithm series
`CoreLean.LogM`.  With trivial transports it is `(1/i) log(M V⁻¹)` (`eq:boundary-field`,
`boundaryValue_one_one`). -/
def boundaryValue (τm τp M V : GLN) : Mat :=
  Ad τm⁻¹ ((-Complex.I) • logU (τm * M * τp⁻¹ * V⁻¹))

/-- **The boundary field at a bond is a Borel function** of the transports, the average and the
field of the localised minimiser (`measurable_LogM`; the rest is continuous). -/
@[fun_prop]
theorem _root_.Measurable.boundaryValue {α : Type*} [MeasurableSpace α] {τm τp M V : α → GLN}
    (hτm : Measurable τm) (hτp : Measurable τp) (hM : Measurable M) (hV : Measurable V) :
    Measurable fun a ↦ boundaryValue (τm a) (τp a) (M a) (V a) := by
  unfold WilsonLoop.boundaryValue Ad
  fun_prop

/-- With trivial transports the boundary field at a bond is `(1/i) log(M V⁻¹)`
(`eq:boundary-field`). -/
@[simp]
theorem boundaryValue_one_one (M V : GLN) :
    boundaryValue 1 1 M V = (-Complex.I) • logU (M * V⁻¹) := by
  simp [boundaryValue]

/-- **The algebra of `lem:boundary-covariance`(i)**: if the average is conjugated by the gauge
transformation `w` at the ends, the field of the localised minimiser by the transformation `ŵ`
constant on the blocks, and the transports change as `τ ↦ ŵ τ w⁻¹`
(`lem:chain-transport`(i)), then the boundary field at the bond is conjugated by `w(b₋)`.  This is
upstream's `CoreLean.BoundaryCov.boundary_covariance` for the conjugation action of
`GL(N, ℂ)` on the matrices (`ConjAct`), with the logarithm `(1/i) log` (`logU_conj`). -/
theorem boundaryValue_gauge (τm τp M V wm wp ŵm ŵp : GLN) :
    boundaryValue (ŵm * τm * wm⁻¹) (ŵp * τp * wp⁻¹) (wm * M * wp⁻¹) (ŵm * V * ŵp⁻¹) =
      Ad wm (boundaryValue τm τp M V) := by
  let log : ConjAct GLN → Mat := fun g ↦ (-Complex.I) • logU (ConjAct.ofConjAct g)
  have hlog : ∀ g W : ConjAct GLN, log (g * W * g⁻¹) = g • log W := fun g W ↦ by
    simp only [log, ConjAct.ofConjAct_mul, ConjAct.ofConjAct_inv, ConjAct.units_smul_def]
    rw [logU_conj, ← Ad_smul]
    rfl
  have h := BoundaryCov.boundary_covariance log hlog (τ := ConjAct.toConjAct τm)
    (M := ConjAct.toConjAct (τm * M * τp⁻¹)) (V := ConjAct.toConjAct V)
    (τ' := ConjAct.toConjAct (ŵm * τm * wm⁻¹))
    (M' := ConjAct.toConjAct (ŵm * τm * wm⁻¹ * (wm * M * wp⁻¹) * (ŵp * τp * wp⁻¹)⁻¹))
    (V' := ConjAct.toConjAct (ŵm * V * ŵp⁻¹)) (w := ConjAct.toConjAct wm)
    (ŵ := ConjAct.toConjAct ŵm) (ŵ' := ConjAct.toConjAct ŵp)
    (by apply ConjAct.ofConjAct.injective; simp only [map_mul, map_inv,
      ConjAct.ofConjAct_toConjAct]; group)
    (by simp only [← map_inv, ← map_mul])
    (by simp only [← map_inv, ← map_mul])
  simp only [BoundaryCov.Hfield, log, ConjAct.units_smul_def, ← map_inv, ← map_mul,
    ConjAct.ofConjAct_toConjAct] at h
  simpa only [boundaryValue, Ad, mul_assoc] using h

/-! ### The data and the minimiser of the localised sequence -/

section Localised

variable {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} (S : Scales)
  (hr : G.IsLogRadius r)

/-- **The data of the localised minimiser** (Core, `def:boundary-field`(i)): on the lattice
`T^{(i)}`, `i ≤ k`, the average `M^i(Q^{s*}_{n+1} V_{n+1})` of the straight extension of the field
`V_{n+1}` of `T^{(n+1)}` on the bonds with an end in `Ω` (the region `Ω_{n+1}`), and the average
`M^i(Q^{s*}_n V_n)` of the straight extension of the field `V_n` of `T^{(n)}` on the others; `1`
beyond `k`: the averages of the two straight extensions pieced together (`Data.piecewise`).  See
the module docstring for the reading of "in `Ω_{n+1}`". -/
def mixedData (Ω : Finset (Site S.size)) (n : ℕ) (hn : n + 1 ≤ S.k)
    (V' : GField G (S.cellNum (n + 1))) (Vn : GField G (S.cellNum n)) : Data G S :=
  Data.piecewise (fun i hi ↦ S.bondsMeeting i hi Ω)
    (Data.averages hr (straightExt S (n + 1) hn V'))
    (Data.averages hr (straightExt S n (Nat.le_of_succ_le hn) Vn))

variable {S hr}

theorem mixedData_of_mem {Ω : Finset (Site S.size)} {n : ℕ} {hn : n + 1 ≤ S.k}
    {V' : GField G (S.cellNum (n + 1))} {Vn : GField G (S.cellNum n)} {i : ℕ} (hi : i ≤ S.k)
    {μ : Fin 4} {y : Site (S.cellNum i)} (h : (μ, y) ∈ S.bondsMeeting i hi Ω) :
    mixedData S hr Ω n hn V' Vn i μ y = fieldAverage S hr i hi (straightExt S (n + 1) hn V') μ y :=
  by rw [mixedData, Data.piecewise_apply_of_mem hi h, Data.averages_apply_of_le]

theorem mixedData_of_notMem {Ω : Finset (Site S.size)} {n : ℕ} {hn : n + 1 ≤ S.k}
    {V' : GField G (S.cellNum (n + 1))} {Vn : GField G (S.cellNum n)} {i : ℕ} (hi : i ≤ S.k)
    {μ : Fin 4} {y : Site (S.cellNum i)} (h : (μ, y) ∉ S.bondsMeeting i hi Ω) :
    mixedData S hr Ω n hn V' Vn i μ y =
      fieldAverage S hr i hi (straightExt S n (Nat.le_of_succ_le hn) Vn) μ y :=
  by rw [mixedData, Data.piecewise_apply_of_notMem hi h, Data.averages_apply_of_le]

/-- With the empty region, the data are those of `V_n` alone on every lattice `T^{(i)}`,
`i ≤ k`. -/
theorem mixedData_empty {n : ℕ} {hn : n + 1 ≤ S.k} (V' : GField G (S.cellNum (n + 1)))
    (Vn : GField G (S.cellNum n)) {i : ℕ} (hi : i ≤ S.k) :
    mixedData S hr ∅ n hn V' Vn i =
      fieldAverage S hr i hi (straightExt S n (Nat.le_of_succ_le hn) Vn) := by
  funext μ y
  exact mixedData_of_notMem hi (by simp [Scales.bondsMeeting_empty])

variable (S hr) in
/-- **The mixed data are a Borel function of the fields `V_{n+1}` and `V_n`**: they are pieced
together from the averages of the straight extensions (`Measurable.data_piecewise`,
`Data.measurable_averages`, `continuous_straightExt`). -/
theorem measurable_mixedData (Ω : Finset (Site S.size)) (n : ℕ) (hn : n + 1 ≤ S.k) :
    Measurable fun p : GField G (S.cellNum (n + 1)) × GField G (S.cellNum n) ↦
      mixedData S hr Ω n hn p.1 p.2 :=
  Measurable.data_piecewise
    ((Data.measurable_averages hr).comp ((continuous_straightExt S (n + 1) hn).measurable.comp
      measurable_fst))
    ((Data.measurable_averages hr).comp ((continuous_straightExt S n _).measurable.comp
      measurable_snd))

end Localised

/-! ### The numbers of the localised minimiser -/

/-- **The numbers of the boundary field of a step** (Core, `def:boundary-field`), for a sequence of
domains with the block size `M = L^e` and the separation `R`: a log radius `r_G` of the gauge
group (`hr`, `lem:logarithm`(ii)), the closure of `𝔤` under sums and `i[·, ·]` (`hG`,
`lem:lie-algebra`), the transport rule `𝔱` of the axial gauge and of the transports `τ_x`
(`def:chain-transport`), the block size `M_c = L^{eMc}` and the distance `M₁` of the localised
sequences (`def:localised-sequence`), with the conditions `M_c ≤ M` and `R ≥ 27` of that
definition, and the numbers `a^v_0`, `a^v_1` of the minimiser (`thm:minimiser`). -/
structure BoundaryNumbers (G : GaugeGroup N) (S : Scales) (e R : ℕ) where
  /-- The log radius `r_G` of the gauge group. -/
  r : ℝ
  /-- `r_G` is a log radius of the group (Core, `lem:logarithm`(ii)). -/
  hr : G.IsLogRadius r
  /-- `𝔤` is closed under sums and `i[·, ·]` (Core, `lem:lie-algebra`). -/
  hG : G.LieInput
  /-- The transport rule of the axial gauge and of the transports `τ_x`. -/
  𝔱 : TransportRule G S
  /-- The exponent of the block size `M_c = L^{eMc}` of the localised sequences. -/
  eMc : ℕ
  /-- `eMc ≤ m_𝕋`, the bound on the block exponent of a sequence of domains. -/
  heMc : eMc ≤ S.mT
  /-- `M_c ≤ M` (Core, `def:localised-sequence`). -/
  eMc_le : eMc ≤ e
  /-- `R ≥ 27` (Core, `def:localised-sequence`). -/
  le_R : 27 ≤ R
  /-- The distance `M₁` of the first domain of the minimal sequences from the complement. -/
  M₁ : ℕ
  /-- The number `a^v_0` of the minimiser. -/
  a₀v : ℝ
  /-- The number `a^v_1` of the minimiser. -/
  a₁v : ℝ

namespace DomainSeq

variable {G : GaugeGroup N} [CompactSpace G.carrier] {S : Scales} {e : ℕ} {he : e ≤ S.mT}
  {R : ℕ} (D : DomainSeq S e he R) (P : BoundaryNumbers G S e R) (Y : Finset (Site S.size))
  (n : ℕ) (hn : n + 1 ≤ S.k)

/-- **The sequence localised to `Y`, of the order `n + 1`**, with the numbers `P`
(`def:localised-sequence`, `def:boundary-field`(i)). -/
def boundarySeq : DomainSeq S P.eMc P.heMc 27 :=
  D.localisedSeq P.eMc P.M₁ Y P.heMc P.eMc_le P.le_R (n + 1) hn

/-- The data of the localised minimiser: the mixed data of the fields `V_{n+1}` and `V_n` with the
region `Ω_{n+1}` of the sequence. -/
def boundaryData (V' : GField G (S.cellNum (n + 1))) (Vn : GField G (S.cellNum n)) : Data G S :=
  mixedData S P.hr (D.Ω (n + 1)) n hn V' Vn

/-- **The localised minimiser `U_𝖸`** (Core, `def:boundary-field`(i)): the minimal configuration,
on the support `Y` and in the axial gauge of the rule `𝔱`, of the sequence localised to `Y` of the
order `n + 1` (`boundarySeq`), for the mixed data of the fields `V_{n+1}` and `V_n`, with the
region `Ω_{n+1}` of the sequence.

It is the axial minimiser made measurable (`measurableAxialMinimiser`): a measurable function of the
fields with no hypothesis (`measurable_localisedMinimiser`), which is the axial minimiser
`axialMinimiser` (with its junk value `1` off regular data) under the hypotheses of `thm:minimiser`
on `Y` and `0 ≤ a^v_0 ≤ c₂` (`localisedMinimiser_eq_axialMinimiser`). -/
def localisedMinimiser (V' : GField G (S.cellNum (n + 1))) (Vn : GField G (S.cellNum n)) :
    SupportField G Y :=
  measurableAxialMinimiser P.hr (D.boundarySeq P Y n hn) Y P.hG P.𝔱 P.a₀v P.a₁v
    (D.boundaryData P n hn V' Vn)

/-- **The field `V^{(n)}_𝖸 = M^n(U_𝖸)`** (Core, `def:boundary-field`(i)): the average of the order
`n` of the localised minimiser, continued off `Y` by the datum of the layer `0`. -/
def localisedField (V' : GField G (S.cellNum (n + 1))) (Vn : GField G (S.cellNum n)) :
    GField G (S.cellNum n) :=
  fieldAverage S P.hr n (Nat.le_of_succ_le hn)
    ((D.localisedMinimiser P Y n hn V' Vn).extend (D.boundaryData P n hn V' Vn).background)

/-- **The transport `τ_x(𝐔)`** (Core, `def:boundary-field`(iii), `def:chain-transport`): for a fine
site `x` in `Ω_{n+1}`, the transport `M^n(𝐔)_𝔱(x_{n+1}, x_n)` from the centre of the cell of scale
`n + 1` of `x` to the cell `x_n` of scale `n` of `x` (`TransportRule.chainStep`, the transport
`τ_{y,x}` of `eq:chain-transport` with `j = m + 1 = n + 1`); `1` off `Ω_{n+1}`. -/
def stepTransport (F : GField G S.size) (x : Site S.size) : G.carrier :=
  if x ∈ D.Ω (n + 1) then P.𝔱.chainStep P.hr F n x else 1

/-- **The boundary field `𝐇^{(n)}` at given fields** (Core, `def:boundary-field`(ii),
`eq:boundary-field`) at the fields `V_{n+1}`, `V_n` of the layers and the field `V^{(n)}` of
`eq:evaluation-field` (for the step, `evaluationField`): `(1/i) log(V^{(n)}(b) V^{(n)}_𝖸(b)⁻¹)`
at the positive bonds `b` of `T^{(n)}`. -/
def boundaryFieldOfFields (Vev : GField G (S.cellNum n)) (V' : GField G (S.cellNum (n + 1)))
    (Vn : GField G (S.cellNum n)) (b : Fin 4 × Site (S.cellNum n)) : Mat :=
  boundaryValue 1 1 (Vev b.1 b.2) (D.localisedField P Y n hn V' Vn b.1 b.2)

/-- **The boundary field of a configuration `𝐇^{(n)}(𝐔)`** (Core, `def:boundary-field`(iii),
`eq:covariant-boundary-field`): at a positive bond `b` of `T^{(n)}` with the ends `b₋`, `b₊`
(fine sites, the centres of their cells),
`Ad_{τ_{b₋}(𝐔)}⁻¹ (1/i) log(τ_{b₋}(𝐔) M^n(𝐔)(b) τ_{b₊}(𝐔)⁻¹ V^{(n)}_𝖸(𝐔)(b)⁻¹)`, where
`V^{(n)}_𝖸(𝐔)` is `localisedField` at `V_{n+1} = M^{n+1}(𝐔)` and `V_n = M^n(𝐔)`. -/
def covariantBoundaryField (F : GField G S.size) (b : Fin 4 × Site (S.cellNum n)) : Mat :=
  boundaryValue
    (D.stepTransport P n F ((S.cells n (Nat.le_of_succ_le hn)).centre b.2))
    (D.stepTransport P n F ((S.cells n (Nat.le_of_succ_le hn)).centre (b.2 + unit _ b.1)))
    (fieldAverage S P.hr n (Nat.le_of_succ_le hn) F b.1 b.2)
    (D.localisedField P Y n hn (fieldAverage S P.hr (n + 1) hn F)
      (fieldAverage S P.hr n (Nat.le_of_succ_le hn) F) b.1 b.2)

variable {D P Y n hn}

omit [CompactSpace G.carrier] in
@[simp]
theorem boundarySeq_Ω (i : ℕ) :
    (D.boundarySeq P Y n hn).Ω i = D.Ω i ∩ minimalΩ S P.eMc P.M₁ Y (n + 1) i :=
  rfl

omit [CompactSpace G.carrier] in
/-- The domains of the localised sequence lie in those of the sequence. -/
theorem boundarySeq_Ω_subset (i : ℕ) : (D.boundarySeq P Y n hn).Ω i ⊆ D.Ω i :=
  localisedSeq_Ω_subset i

theorem boundaryData_of_mem {V' : GField G (S.cellNum (n + 1))} {Vn : GField G (S.cellNum n)}
    {i : ℕ} (hi : i ≤ S.k) {μ : Fin 4} {y : Site (S.cellNum i)}
    (h : (μ, y) ∈ S.bondsMeeting i hi (D.Ω (n + 1))) :
    D.boundaryData P n hn V' Vn i μ y =
      fieldAverage S P.hr i hi (straightExt S (n + 1) hn V') μ y :=
  mixedData_of_mem hi h

theorem boundaryData_of_notMem {V' : GField G (S.cellNum (n + 1))} {Vn : GField G (S.cellNum n)}
    {i : ℕ} (hi : i ≤ S.k) {μ : Fin 4} {y : Site (S.cellNum i)}
    (h : (μ, y) ∉ S.bondsMeeting i hi (D.Ω (n + 1))) :
    D.boundaryData P n hn V' Vn i μ y =
      fieldAverage S P.hr i hi (straightExt S n (Nat.le_of_succ_le hn) Vn) μ y :=
  mixedData_of_notMem hi h

theorem stepTransport_of_mem {F : GField G S.size} {x : Site S.size} (hx : x ∈ D.Ω (n + 1)) :
    D.stepTransport P n F x = P.𝔱.chainStep P.hr F n x :=
  by simp [stepTransport, hx]

theorem stepTransport_of_notMem {F : GField G S.size} {x : Site S.size}
    (hx : x ∉ D.Ω (n + 1)) : D.stepTransport P n F x = 1 :=
  by simp [stepTransport, hx]

/-- **`lem:boundary-covariance`(ii), first statement**: where the transports at the ends of the
bond are trivial, `𝐇^{(n)}(𝐔)(b) = (1/i) log(M^n(𝐔)(b) V^{(n)}_𝖸(𝐔)(b)⁻¹)`, the boundary field of
`eq:boundary-field` at the data of `𝐔`. -/
theorem covariantBoundaryField_eq_boundaryFieldOfFields {F : GField G S.size}
    {b : Fin 4 × Site (S.cellNum n)}
    (hm : D.stepTransport P n F ((S.cells n (Nat.le_of_succ_le hn)).centre b.2) = 1)
    (hp : D.stepTransport P n F
      ((S.cells n (Nat.le_of_succ_le hn)).centre (b.2 + unit _ b.1)) = 1) :
    D.covariantBoundaryField P Y n hn F b =
      D.boundaryFieldOfFields P Y n hn (fieldAverage S P.hr n (Nat.le_of_succ_le hn) F)
        (fieldAverage S P.hr (n + 1) hn F) (fieldAverage S P.hr n (Nat.le_of_succ_le hn) F) b := by
  rw [covariantBoundaryField, boundaryFieldOfFields, hm, hp, Subgroup.coe_one]

/-- Off `Ω_{n+1}` the transports are trivial, and `𝐇^{(n)}(𝐔)` is `eq:boundary-field` at the data
of `𝐔`. -/
theorem covariantBoundaryField_eq_of_notMem {F : GField G S.size}
    {b : Fin 4 × Site (S.cellNum n)}
    (hm : (S.cells n (Nat.le_of_succ_le hn)).centre b.2 ∉ D.Ω (n + 1))
    (hp : (S.cells n (Nat.le_of_succ_le hn)).centre (b.2 + unit _ b.1) ∉ D.Ω (n + 1)) :
    D.covariantBoundaryField P Y n hn F b =
      D.boundaryFieldOfFields P Y n hn (fieldAverage S P.hr n (Nat.le_of_succ_le hn) F)
        (fieldAverage S P.hr (n + 1) hn F) (fieldAverage S P.hr n (Nat.le_of_succ_le hn) F) b :=
  covariantBoundaryField_eq_boundaryFieldOfFields (stepTransport_of_notMem hm)
    (stepTransport_of_notMem hp)

/-- **The localised minimiser is the axial minimiser** of the localised sequence on `Y` for the
mixed data (Core, `def:boundary-field`(i)) under the hypotheses of `thm:minimiser` on the support
`Y` (those of `eq_axialMinimiser`: `2L ≤ 27 M_c`, the blocks of the layer bonds and the bonds about
`Ω₁` in `Y`, `MinimalOrbit`) and `0 ≤ a^v_0 ≤ c₂`, under which the axial
minimiser is a Borel function of the data (`measurableAxialMinimiser_eq_of_le`). -/
theorem localisedMinimiser_eq_axialMinimiser [NeZero N] (hRM : 2 * S.L ≤ 27 * S.L ^ P.eMc)
    (hWL : (D.boundarySeq P Y n hn).ContainsLayerBlocks Y)
    (hW : (D.boundarySeq P Y n hn).ContainsΩOneBonds Y) {B₃ : ℝ}
    (hM : MinimalOrbit P.hr (D.boundarySeq P Y n hn) Y P.hG P.a₀v P.a₁v B₃) (ha₁ : 0 ≤ P.a₁v)
    (ha₀ : 0 ≤ P.a₀v) (hc : P.a₀v ≤ regAvgSmallConst G P.r S.L)
    (V' : GField G (S.cellNum (n + 1))) (Vn : GField G (S.cellNum n)) :
    D.localisedMinimiser P Y n hn V' Vn = axialMinimiser P.hr (D.boundarySeq P Y n hn) Y P.hG P.𝔱
      P.a₀v P.a₁v (D.boundaryData P n hn V' Vn) := by
  rw [localisedMinimiser, measurableAxialMinimiser_eq_of_le hRM hWL hW hM ha₁ ha₀ hc]

/-- **The localised minimiser is the axial minimiser** under the hypotheses of `thm:minimiser` on
the localised sequence and the support `Y` (`localisedMinimiser_eq_axialMinimiser`). -/
theorem MinimiserUniquenessHyp.localisedMinimiser_eq_axialMinimiser [NeZero N] {B₃ : ℝ}
    (H : (D.boundarySeq P Y n hn).MinimiserUniquenessHyp P.hr Y P.hG P.a₀v P.a₁v B₃)
    (V' : GField G (S.cellNum (n + 1))) (Vn : GField G (S.cellNum n)) :
    D.localisedMinimiser P Y n hn V' Vn = axialMinimiser P.hr (D.boundarySeq P Y n hn) Y P.hG P.𝔱
      P.a₀v P.a₁v (D.boundaryData P n hn V' Vn) :=
  DomainSeq.localisedMinimiser_eq_axialMinimiser H.two_mul_L_le H.containsLayerBlocks
    H.containsΩOneBonds H.minimalOrbit H.a₁v_nonneg H.a₀v_nonneg H.a₀v_le V' Vn

/-! #### Measurability -/

variable (D P n hn) in
/-- The data of the localised minimiser are a Borel function of the fields `V_{n+1}` and `V_n`. -/
theorem measurable_boundaryData :
    Measurable fun p : GField G (S.cellNum (n + 1)) × GField G (S.cellNum n) ↦
      D.boundaryData P n hn p.1 p.2 :=
  measurable_mixedData S P.hr _ n hn

variable (D P Y n hn) in
/-- **The localised minimiser `U_𝖸` is a Borel function of the fields `V_{n+1}` and `V_n`**, with
no hypothesis (`measurable_measurableAxialMinimiser`). -/
theorem measurable_localisedMinimiser :
    Measurable fun p : GField G (S.cellNum (n + 1)) × GField G (S.cellNum n) ↦
      D.localisedMinimiser P Y n hn p.1 p.2 :=
  (measurable_measurableAxialMinimiser ..).comp (measurable_boundaryData D P n hn)

variable (D P Y n hn) in
/-- **The field `V^{(n)}_𝖸 = M^n(U_𝖸)` is a Borel function of the fields `V_{n+1}` and `V_n`**. -/
theorem measurable_localisedField :
    Measurable fun p : GField G (S.cellNum (n + 1)) × GField G (S.cellNum n) ↦
      D.localisedField P Y n hn p.1 p.2 :=
  (measurable_fieldAverage S P.hr n _).comp
    ((Data.continuous_background.measurable.comp
      (measurable_boundaryData D P n hn)).supportFieldExtend
        (measurable_localisedMinimiser D P Y n hn))

variable (D P n) in
/-- The transport `τ_x(𝐔)` is a Borel function of the configuration `𝐔` (`measurable_chainStep`). -/
theorem measurable_stepTransport (x : Site S.size) :
    Measurable fun F : GField G S.size ↦ D.stepTransport P n F x := by
  by_cases hx : x ∈ D.Ω (n + 1)
  · simpa only [stepTransport, hx, ↓reduceIte] using P.𝔱.measurable_chainStep P.hr n x
  · simpa only [stepTransport, hx, ↓reduceIte] using measurable_const

variable (D P Y n hn) in
/-- **The boundary field `𝐇^{(n)}(𝐔)` is a Borel function of the configuration `𝐔`** (Core,
`eq:covariant-boundary-field`; implicit in the Core, which integrates functions of it): the
transports, the average `M^n(𝐔)` and the field `V^{(n)}_𝖸(𝐔)` are Borel functions of `𝐔`, and the
boundary field at a bond is a Borel function of them (`Measurable.boundaryValue`). -/
@[fun_prop]
theorem measurable_covariantBoundaryField : Measurable (D.covariantBoundaryField P Y n hn) := by
  have hc : ∀ {m : ℕ} {f : GField G S.size → GField G m}, Measurable f → ∀ μ y,
      Measurable fun F ↦ ((f F μ y : G.carrier) : GLN) := fun hf μ y ↦
    measurable_subtype_coe.comp ((measurable_pi_apply y).comp ((measurable_pi_apply μ).comp hf))
  have hn' := Nat.le_of_succ_le hn
  refine measurable_pi_iff.2 fun b ↦ Measurable.boundaryValue
    (measurable_subtype_coe.comp (measurable_stepTransport D P n _))
    (measurable_subtype_coe.comp (measurable_stepTransport D P n _))
    (hc (measurable_fieldAverage S P.hr n hn') b.1 b.2)
    (hc ((measurable_localisedField D P Y n hn).comp
      ((measurable_fieldAverage S P.hr (n + 1) hn).prodMk (measurable_fieldAverage S P.hr n hn')))
      b.1 b.2)

variable (D n hn) in
/-- The point `c(z)` of the proof of `lem:boundary-covariance`(i), as a fine site: the centre of the
cell of scale `n + 1` of `z` if `z ∈ Ω_{n+1}`, and the centre of its cell of scale `n` otherwise.
The transformation `ŵ = w ∘ c` is constant on these cells. -/
def stepCentre (z : Site S.size) : Site S.size :=
  if z ∈ D.Ω (n + 1) then (S.cells (n + 1) hn).centre ((S.cells (n + 1) hn).cubeOf z)
  else (S.cells n (Nat.le_of_succ_le hn)).centre ((S.cells n (Nat.le_of_succ_le hn)).cubeOf z)

theorem stepCentre_of_mem {z : Site S.size} (hz : z ∈ D.Ω (n + 1)) :
    D.stepCentre n hn z = (S.cells (n + 1) hn).centre ((S.cells (n + 1) hn).cubeOf z) := by
  simp [stepCentre, hz]

theorem stepCentre_of_notMem {z : Site S.size} (hz : z ∉ D.Ω (n + 1)) :
    D.stepCentre n hn z =
      (S.cells n (Nat.le_of_succ_le hn)).centre ((S.cells n (Nat.le_of_succ_le hn)).cubeOf z) := by
  simp [stepCentre, hz]

/-- **`lem:chain-transport`(i) for the transports of the step**: at a point `x` of `T^{(n)}` (the
centre of its cell of scale `n`), `τ_x(𝐔^w) = ŵ(x) τ_x(𝐔) w(x)⁻¹` with `ŵ = w ∘ c`
(`stepCentre`). -/
theorem stepTransport_gauge (F : GField G S.size) (w : Site S.size → G.carrier)
    (c : (S.cells n (Nat.le_of_succ_le hn)).Idx) :
    D.stepTransport P n (F.gauge w) ((S.cells n (Nat.le_of_succ_le hn)).centre c) =
      w (D.stepCentre n hn ((S.cells n (Nat.le_of_succ_le hn)).centre c)) *
        D.stepTransport P n F ((S.cells n (Nat.le_of_succ_le hn)).centre c) *
        (w ((S.cells n (Nat.le_of_succ_le hn)).centre c))⁻¹ := by
  by_cases hx : (S.cells n (Nat.le_of_succ_le hn)).centre c ∈ D.Ω (n + 1)
  · rw [stepTransport_of_mem hx, stepTransport_of_mem hx, stepCentre_of_mem hx,
      TransportRule.chainStep_gauge _ _ _ _ hn, CubeGrid.cubeOf_centre]
  · rw [stepTransport_of_notMem hx, stepTransport_of_notMem hx, stepCentre_of_notMem hx,
      CubeGrid.cubeOf_centre, mul_one, mul_inv_cancel]

end DomainSeq

end WilsonLoop

end CoreLean

end
