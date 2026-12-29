module

public import CoreLean.WilsonLoop.Core.StepBlockField
public import CoreLean.WilsonLoop.Core.OldTestsHolds
public import CoreLean.WilsonLoop.Core.NewDataConstantBounds
public import CoreLean.WilsonLoop.Core.LabelBoundaryRegion
public import CoreLean.WilsonLoop.Core.MinimiserSettingLocalised
public import CoreLean.WilsonLoop.Core.LabelBoundaryDistance
public import CoreLean.WilsonLoop.Core.BoundaryChangeStepValues
public import CoreLean.WilsonLoop.Core.CubeSystemSides
public import CoreLean.WilsonLoop.Core.BoundaryChangeStep
public import CoreLean.WilsonLoop.Core.NewDataConstant
public import CoreLean.WilsonLoop.Core.MinimiserSetting
public import CoreLean.WilsonLoop.Core.SmallerSupport
public import CoreLean.WilsonLoop.Core.StepInnerOuter
public import CoreLean.WilsonLoop.GaugeGroup.LogChartAnalytic

/-!
# The background on the localised support at a step — `lem:localised-background` for the boundary

The Core (`Continuum Limit Drafts/BALABAN_CORE.tex`) proves `prop:boundary-change`(i), the bound
`‖𝐇^{(n)}(b)‖ ≤ C₁₃ ε̂ e^{-δ₂ M₂ R_{n+1}}` on the bonds `𝖲` of a step, from three facts about the
background `U_{n+1}` of the step (`lem:old-tests`(ii)) and the minimiser `U_𝖸` of the sequence
localised to the region `𝖸` of `def:boundary-field`(i) (`Label.boundaryRegion`):

* the transports `τ_x(U_{n+1})` of `eq:covariant-boundary-field` are trivial, the background being
  in the axial gauge (`lem:boundary-covariance`(ii), second statement), so that the boundary field
  is `(1/i) log(V^{(n)}(b) V^{(n)}_𝖸(b)⁻¹)` (`eq:boundary-field`);
* at the bonds of `𝖲`, `‖V^{(n)}(b) V^{(n)}_𝖸(b)⁻¹ - 1‖ ≤ C ε̂ e^{-δ₂ M₂ R_{n+1}}`
  (`lem:localised-background`(iii) with `d = 2 M₂ R_{n+1}`, and the distance of `𝖲` from the
  boundary of `𝖸` in the proof of `prop:boundary-change`(i));
* at the bonds of the tests of the deviation with no end in `Ω_{n+1}`,
  `V^{(n)}_𝖸(b) = V_n(b)` (the proof of `prop:boundary-change`(iii)).

This file states them at the steps of `prop:boundary-change` (`HistoryTests.BoundaryChangeStep`),
under the hypotheses of the proposition which they read (`HistoryTests.LocalisedBackgroundHyp`,
`Core/OldTests.lean`),
and derives from the first the identity `e^{i 𝐇^{(n)}(b)} V^{(n)}_𝖸(b) = V^{(n)}(b)` and the bound
`‖𝐇^{(n)}(b)‖ ≤ (π/2) ‖V^{(n)}(b) V^{(n)}_𝖸(b)⁻¹ - 1‖` near `1` (`lem:logarithm`(ii), (iii)).

## Main definitions

* `HistoryTests.BoundaryChangeStep.LocalisedBackgroundHyp`: the hypotheses of
  `prop:boundary-change` which the facts read (`HistoryTests.LocalisedBackgroundHyp`) at the data
  of a step.
* `HistoryTests.BoundaryChangeStep.backgroundTransport`: `τ_x(U_{n+1})` of a step.
* `HistoryTests.MinimiserSetting.boundarySupport`: `𝖸` as a support of the sequence localised to
  it.
* `CoreLean.WilsonLoop.OldTestsConstants.BackgroundTransportsTrivial`,
  `OldTestsConstants.LocalisedFieldDeviationLe`, `OldTestsConstants.LocalisedFieldEqOfNotMem`: the
  three facts at the steps of the tests of a cube system.

## Main statements

* `CoreLean.WilsonLoop.boundaryValue_one_one_eq_smul_logM`: the boundary value at trivial
  transports is `(1/i) log(M V⁻¹)`.
* `HistoryTests.BoundaryChangeStep.boundaryField_eq_logChart`,
  `.expChart_boundaryField_mul`, `.norm_val_boundaryField_le`: `eq:boundary-field` and its
  consequences, at the bonds of `𝖲` at whose ends the transports are trivial and where the
  deviation is within `r_G`.
* `HistoryTests.BoundaryChangeStep.fieldAverage_background_eq_evaluationField`:
  `V^{(n)} = M^n(U_{n+1})` at the log radius of the boundary field.
* `HistoryTests.MinimiserSetting.minimiserHyp_boundarySeq`: the hypotheses of `thm:minimiser` hold
  for the localised sequence on `𝖸`.
* `HistoryTests.BoundaryChangeStep.mem_boundaryRegion_inter_minimalDomain_of_mem_deviationBonds`:
  the ends of the bonds of the tests of the deviation off `Ω_{n+1}` lie deep in `𝖸`.
* `HistoryTests.MinimiserSetting.backgroundTransportsTrivial`: the first fact, in the setting of
  `thm:minimiser` for the tests.  The second and the third,
  `MinimiserConstants.IsOldTestsConstants.exists_localisedFieldDeviationLe` and
  `HistoryTests.MinimiserSetting.localisedFieldEqOfNotMem`, are in
  `Core/LocalisedBackgroundStep.lean`: they read the step as a setting of
  `lem:localised-background`.

## Implementation notes

* **The numbers.**  The facts are stated in the setting of `thm:minimiser` for the tests
  (`HistoryTests.MinimiserSetting`: numbers `K` at which the theorem holds, the block size
  `M_c = L^{eMc}` with `R₂ M₁ ≤ M_c ≤ M₂`, the plaquette tests of `K` and `M_c`), the setting of
  `thm:step-identity` and `prop:boundary-change`, for numbers `O` of `lem:old-tests`
  (`IsOldTestsConstants`), uniformly in the cube system; the minimiser of the new sequence is the
  axial minimiser because the sequence fits `K`, which uses `R₂ M₁ ≤ M_c ≤ M₂`.  The Core takes
  `c₈` so small that `ε' = 2 L² (1 + κ_s) ε̂ ≤ 3 L² c₈` satisfies `4 B₃ ε' ≤ a^v_1` and
  `ε' ≤ a_∘` (the proof of `prop:boundary-change`(i)); `IsOldTestsConstants` records this choice
  (`MinimiserConstants.IsC₈Choice`).  A consequence of `3 L² c₈ ≤ a_∘` is the regularity of the
  localised data (`BoundaryChangeStep.isRegularData_mixedData`, in
  `Core/LocalisedBackgroundStep.lean`, from the regularity of the data of `U_Y`, proved in the
  proof of `lem:localised-background`); without it the localised minimiser `U_𝖸` may be the
  value `1` of `axialMinimiser`, and the second and third facts fail.
* **The rate.**  The rate of `lem:localised-background` is that of `prop:comparison`; the bound is
  stated with a rate `0 < δ ≤ δ₂` (ledger #513), as `prop:boundary-change` in Lean.
* **The objects** are those of `Core/BoundaryChangeStep.lean`: `V^{(n)}_𝖸` is formed with the
  averages `M^{n+1}(U_{n+1})` and `M^n(U_{n+1})` of the background, which on the layers are the
  fields of the label (`U_𝖸(U_{n+1}) = U_𝖸`, `lem:boundary-covariance`(ii)).

## References

* Core, `lem:localised-background`, `def:boundary-field`, `eq:boundary-field`,
  `eq:covariant-boundary-field`, `lem:boundary-covariance`(ii), `prop:boundary-change` and its
  proof, `lem:logarithm`(ii), (iii).
-/

@[expose] public section

open Finset

open scoped ENNReal Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

namespace WilsonLoop

open Cubes CubeGrid GaugeGroup GaugeGroup.LieSpace

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-! ### The boundary value at trivial transports -/

/-- **The boundary value at trivial transports** (Core, `eq:boundary-field`): for elements `M`, `V`
of `G`, `boundaryValue 1 1 M V = (1/i) log(M V⁻¹)` (`boundaryValue_one_one`). -/
theorem boundaryValue_one_one_eq_smul_logM {G : GaugeGroup N} (M V : G.carrier) :
    boundaryValue 1 1 (M : GLN) (V : GLN) =
      (1 / Complex.I : ℂ) • LogM (((M * V⁻¹ : G.carrier) : GLN) : Mat) := by
  rw [boundaryValue_one_one]
  simp [Average.logU, Complex.inv_I]

namespace HistoryTests

variable {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem} {H : HistoryTests C G}

/-! ### The hypotheses of `prop:boundary-change`(i) -/

variable (H) (O : OldTestsConstants)

/-- **The hypotheses of `prop:boundary-change` which its proof of (i) reads** (Core), for the
numbers `O` of `lem:old-tests`, at the step of the label `ℓ` with the choice `σ`, the field `V_n`,
the data `V` of the label, the support `W` of the new sequence and the number `ε̂`: the regularity
of the data of the new sequence with the constant `ε' = 2 L² (1 + κ_s) ε̂` on `W`
(`OldTestsNewRegular`), the hypotheses of `lem:old-tests` on the numbers, and `Λ_n ∩ Ω₁^∼ ⊆ W`
(`Label.boundaryHull`), which is `𝖸 ⊆ W` for the region `𝖸 = (Λ_n ∩ Ω₁^∼) \ Λ_{n+1}` of the boundary
field (`Label.boundaryRegion_step_subset_iff`).  The Core asks `Λ_n ⊆ W`; for `n ≥ 1` this is the
same, and for `n = 0` the clause has no content (`Label.boundaryHull_subset_iff`), as
`Ω^∼_{n+1} ⊆ W`: `Λ₀ = 𝕋` cannot lie in a support on which a field `V₀` with large plaquettes is
regular (see `Label.boundaryRegion`).  They read neither the numbers of `prop:boundary-change` nor
the coupling; `BoundaryChangeHyp` extends them. -/
structure LocalisedBackgroundHyp {n : ℕ} (ℓ : Label C n) {hk : n < C.k} (σ : ℓ.StepChoice hk)
    (hLR : 27 < 8 * C.L * C.R (n + 1)) (Vn : GField G (C.cellNum n)) (V : Data G C.toScales)
    {eM₁ : ℕ} {heM₁ : eM₁ ≤ C.mT + C.k} {R₂ : ℕ}
    (W : (ℓ.step σ hLR).toDomainSeq.Support eM₁ heM₁ R₂) (ε : ℝ) : Prop
    extends H.OldTestsNewRegular O ℓ σ hLR Vn V W ε where
  /-- The hypotheses of `lem:old-tests` on the numbers. -/
  numbers : H.OldTestsNumbers O n
  /-- The support contains `Λ_n ∩ Ω₁^∼`, and so the region `𝖸` of the boundary field
  (`LocalisedBackgroundHyp.boundaryRegion_subset`). -/
  boundaryHull_subset : ℓ.boundaryHull hLR σ.region ⊆ W.sites

variable {H} {O : OldTestsConstants}

section LocalisedBackgroundHyp

variable {n : ℕ} {ℓ : Label C n} {hk : n < C.k} {σ : ℓ.StepChoice hk}
  {hLR : 27 < 8 * C.L * C.R (n + 1)} {Vn : GField G (C.cellNum n)} {V : Data G C.toScales} {eM₁ : ℕ}
  {heM₁ : eM₁ ≤ C.mT + C.k} {R₂ : ℕ} {W : (ℓ.step σ hLR).toDomainSeq.Support eM₁ heM₁ R₂} {ε : ℝ}

/-- **The support contains the region `𝖸 = (Λ_n ∩ Ω₁^∼) \ Λ_{n+1}` of the boundary field** (Core,
the proof of `prop:boundary-change`(i): `lem:localised-background` with `Y = 𝖸`). -/
theorem LocalisedBackgroundHyp.boundaryRegion_subset
    (h : H.LocalisedBackgroundHyp O ℓ σ hLR Vn V W ε) :
    (ℓ.step σ hLR).boundaryRegion n ⊆ W.sites :=
  (Label.boundaryRegion_step.trans_subset Finset.sdiff_subset).trans h.boundaryHull_subset

/-- The hypotheses of `prop:boundary-change` which (i) reads are weaker at larger numbers. -/
theorem LocalisedBackgroundHyp.mono {O' : OldTestsConstants}
    (h : H.LocalisedBackgroundHyp O' ℓ σ hLR Vn V W ε) (hle : O' ≤ O) :
    H.LocalisedBackgroundHyp O ℓ σ hLR Vn V W ε :=
  ⟨h.toOldTestsNewRegular.mono hle, h.numbers.mono hle, h.boundaryHull_subset⟩

end LocalisedBackgroundHyp

/-! ### The background of a step -/

namespace BoundaryChangeStep

variable {eM₁ R₂ n : ℕ} {ℓ : Label C n} {hk : n < C.k} {σ : ℓ.StepChoice hk}
  (S : H.BoundaryChangeStep eM₁ R₂ σ)

/-- The hypotheses `LocalisedBackgroundHyp` at the data of the step. -/
abbrev LocalisedBackgroundHyp (O : OldTestsConstants) : Prop :=
  H.LocalisedBackgroundHyp O ℓ σ S.hLR S.Vn S.V S.W S.ε

/-- The transport `τ_x(U_{n+1})` of `eq:covariant-boundary-field` at a point `x` of `T^{(n)}`
(`DomainSeq.stepTransport` of the background at the centre of the cell of `x`). -/
abbrev backgroundTransport (x : Site (C.cellNum n)) : G.carrier :=
  (ℓ.step σ S.hLR).toDomainSeq.stepTransport S.P.toBoundaryNumbers n S.background
    ((C.cells n hk.le).centre x)

/-- `V^{(n)} = M^n(U_{n+1})` with any proof that the log radius of the tests is one, such as that of
the numbers of the boundary field (`P_r_eq_cubeTest_r`). -/
theorem fieldAverage_background_eq_evaluationField {r' : ℝ} (hr' : G.IsLogRadius r')
    (h : r' = H.cubeTest.r) :
    fieldAverage C.toScales hr' n hk.le S.background = S.evaluationField := by
  subst h
  exact S.evaluationField_eq.symm

/-- **`eq:boundary-field` at a step** (Core, `def:boundary-field`(ii),
`lem:boundary-covariance`(ii)): at a bond `b ∈ 𝖲` at whose ends the transports of the background
are trivial and at which `‖V^{(n)}(b) V^{(n)}_𝖸(b)⁻¹ - 1‖ ≤ r_G`, the boundary field is
`(1/i) log(V^{(n)}(b) V^{(n)}_𝖸(b)⁻¹)`, read in `𝔤` (`LieSpace.logChart`). -/
theorem boundaryField_eq_logChart {b : Fin 4 × Site (C.cellNum n)}
    (hτ : S.backgroundTransport b.2 = 1)
    (hτ' : S.backgroundTransport (b.2 + unit _ b.1) = 1) (hb : b ∈ S.boundaryBonds)
    (hW : ‖(((S.evaluationField b.1 b.2 * (S.localisedField b.1 b.2)⁻¹ : G.carrier) : GLN) :
      Mat) - 1‖ ≤ S.P.r) :
    S.boundaryField b =
      logChart S.P.hG (S.evaluationField b.1 b.2 * (S.localisedField b.1 b.2)⁻¹) := by
  have hfine : C.fineBond n hk.le b ∈ (ℓ.step σ S.hLR).boundaryBonds (n + 1) := hb
  rw [HistoryTests.BoundaryChangeStep.boundaryField, stepBoundaryChangeField,
    Label.stepBoundaryFieldLie, Label.stepBoundaryField_fineBond hfine,
    DomainSeq.covariantBoundaryField_eq_boundaryFieldOfFields hτ hτ',
    DomainSeq.boundaryFieldOfFields, logChart_eq_proj_smul_logM S.P.hr hW]
  rw [boundaryValue_one_one_eq_smul_logM,
    congrFun (congrFun (S.fieldAverage_background_eq_evaluationField S.P.toBoundaryNumbers.hr
      S.P_r_eq_cubeTest_r) b.1) b.2]; rfl

/-- **`e^{i 𝐇^{(n)}(b)} V^{(n)}_𝖸(b) = V^{(n)}(b)`** (Core, the proof of
`prop:boundary-change`(iii)): `eq:boundary-field` read through the exponential, at a bond `b ∈ 𝖲`
at whose ends the transports of the background are trivial and at which
`‖V^{(n)}(b) V^{(n)}_𝖸(b)⁻¹ - 1‖ ≤ r_G` (`lem:logarithm`(ii)). -/
theorem expChart_boundaryField_mul {b : Fin 4 × Site (C.cellNum n)}
    (hτ : S.backgroundTransport b.2 = 1)
    (hτ' : S.backgroundTransport (b.2 + unit _ b.1) = 1) (hb : b ∈ S.boundaryBonds)
    (hW : ‖(((S.evaluationField b.1 b.2 * (S.localisedField b.1 b.2)⁻¹ : G.carrier) : GLN) :
      Mat) - 1‖ ≤ S.P.r) :
    expChart (S.boundaryField b) * S.localisedField b.1 b.2 = S.evaluationField b.1 b.2 := by
  rw [S.boundaryField_eq_logChart hτ hτ' hb hW, expChart_logChart S.P.hG S.P.hr hW,
    inv_mul_cancel_right]

/-- **`‖𝐇^{(n)}(b)‖ ≤ (π/2) ‖V^{(n)}(b) V^{(n)}_𝖸(b)⁻¹ - 1‖`** (Core, the proof of
`prop:boundary-change`(i), by `lem:logarithm`(ii), (iii)), at a bond `b ∈ 𝖲` at whose ends the
transports of the background are trivial and the deviation is at most `r_G`. -/
theorem norm_val_boundaryField_le {b : Fin 4 × Site (C.cellNum n)}
    (hτ : S.backgroundTransport b.2 = 1)
    (hτ' : S.backgroundTransport (b.2 + unit _ b.1) = 1) (hb : b ∈ S.boundaryBonds)
    (hW : ‖(((S.evaluationField b.1 b.2 * (S.localisedField b.1 b.2)⁻¹ : G.carrier) : GLN) :
      Mat) - 1‖ ≤ S.P.r) :
    ‖val (S.boundaryField b)‖ ≤ Real.pi / 2 *
      ‖(((S.evaluationField b.1 b.2 * (S.localisedField b.1 b.2)⁻¹ : G.carrier) : GLN) :
        Mat) - 1‖ := by
  rw [S.boundaryField_eq_logChart hτ hτ' hb hW]
  exact norm_val_logChart_le S.P.hG S.P.hr hW

omit [CompactSpace G.carrier] in
/-- **The ends of the bonds of the tests of the deviation with no end in `Ω_{n+1}` lie deep in `𝖸`**
(Core, the proof of `prop:boundary-change`(iii)): such a bond has its ends within
`(s - 1)/2 + 2 m + a_n` of the centre of a cube `□''` of `𝗌_{n+1}` in `S_{n+1} ⊆ Ω_{n+1}`
(`dinf_centre_le_of_mem_deviationBonds`), and outside `Ω_{n+1}`.  As `Ω_{n+1}` lies a cube of
`𝗋_{n+1}` from the complement of `Λ_n ∩ Ω₁^∼` and `Λ_{n+1} ⊂ Ω^{∼-2}_{n+1}` two cubes of `𝗋_{n+1}`
from `Ω_{n+1}ᶜ`, they lie in `𝖸 = (Λ_n ∩ Ω₁^∼) \ Λ_{n+1}` at the distance
`M R_{n+1} a_{n+1} - ((s - 1)/2 + 2 m + a_n)` from its complement.  For `M_c ≤ M₂` and
`R_{n+1} ≥ 50` this exceeds the depth `t_n ≤ 20 M_c a_n` of the domain `Ω_n(𝖸)` of the minimal
sequence of `𝖸` (`CubeSystem.margin_add_s_side_add_m_side_le_r_side`,
`Label.mem_boundaryRegion_inter_minimalDomain_of_dinf_le`).  The other hypotheses of the
proposition are not needed. -/
theorem mem_boundaryRegion_inter_minimalDomain_of_mem_deviationBonds
    (hP : S.P.eMc ≤ C.eM₂) (hR : 50 ≤ C.R (n + 1))
    {c : (C.s (n + 1) hk).Idx} (hc : c ∈ S.testCubes) {b : Fin 4 × Site (C.cellNum n)}
    (hb : b ∈ deviationBonds n hk c) (hbΩ : b ∉ C.stepBonds hk σ.region) {x : Site C.size}
    (hx : x ∈ ({(C.cells n hk.le).centre b.2, (C.cells n hk.le).centre (b.2 + unit _ b.1)} :
      Finset (Site C.size))) :
    x ∈ (ℓ.step σ S.hLR).boundaryRegion n ∩
      minimalDomain C.toScales S.P.eMc S.P.M₁ ((ℓ.step σ S.hLR).boundaryRegion n) n := by
  -- the centre of `□''` lies in `S_{n+1} ⊆ Ω_{n+1}`, the end `x` outside `Ω_{n+1}`
  have hy : (C.s (n + 1) hk).centre c ∈ (ℓ.step σ S.hLR).Ω (n + 1) := by
    rw [Label.step_Ω_succ]
    exact σ.newS_subset_region (mem_inner.1 hc (centre_mem_sites c))
  have hxΩ : x ∉ (ℓ.step σ S.hLR).Ω (n + 1) := by
    rw [CubeSystem.mem_stepBonds, not_or] at hbΩ
    rw [Label.step_Ω_succ]
    rcases mem_insert.1 hx with rfl | hx
    · exact hbΩ.1
    · exact mem_singleton.1 hx ▸ hbΩ.2
  -- `x` is the centre of an end of `b`, within `(s - 1)/2 + 2 m + a_n` of the centre of
  -- `□''`
  obtain ⟨y, hyb, rfl⟩ : ∃ y ∈ bondEnds b, (C.cells n hk.le).centre y = x := by
    rcases mem_insert.1 hx with rfl | hx
    exacts [⟨_, Sym2.mem_mk_left _ _, rfl⟩, ⟨_, Sym2.mem_mk_right _ _, (mem_singleton.1 hx).symm⟩]
  have hd := dinf_centre_le_of_mem_deviationBonds hb hyb
  have hmar := C.margin_add_s_side_add_m_side_le_r_side (j := n + 1) hk hP hR
  have hn : C.L ^ n ≤ C.L ^ (n + 1) := Nat.pow_le_pow_right C.L_pos n.le_succ
  have hdepth : minimalDepth C.toScales S.P.eMc S.P.M₁ n ≤ 21 * C.L ^ S.P.eMc * C.L ^ (n + 1) :=
    (minimalDepth_le_twenty_mul (S := C.toScales) S.P.M₁_le n).trans
      (Nat.mul_le_mul (Nat.mul_le_mul_right _ (by norm_num)) hn)
  exact Label.mem_boundaryRegion_inter_minimalDomain_of_dinf_le
    (by have := S.P.eMc_add_two_le; have := C.eM_le_mT; omega) (by omega) (d' := 0) (by omega)
    hy hd hxΩ (Blocks.dinf_self _).le

end BoundaryChangeStep

end HistoryTests

/-! ### The three facts at the steps -/

namespace OldTestsConstants

variable {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem} (O : OldTestsConstants)
  (H : HistoryTests C G) (eM₁ R₂ : ℕ)

/-- **The transports of the background are trivial** at the steps (Core,
`lem:boundary-covariance`(ii), second statement): at every step under the hypotheses
`LocalisedBackgroundHyp`, `τ_x(U_{n+1}) = 1` at the points `x` of `T^{(n)}`.  Off `Ω_{n+1}` this
is the definition (`DomainSeq.stepTransport_of_notMem`); in `Ω_{n+1}` the background is in the
axial gauge of the rule of the tests (`def:step-setting`(iii)), so that
`M^n(U_{n+1})_𝔱(y, x) = 1` for `y ∈ T^{(n+1)} ∩ Ω_{n+1}` and `x ∈ B¹(y)` (`eq:axial-gauge`). -/
def BackgroundTransportsTrivial : Prop :=
  ∀ ⦃n : ℕ⦄ ⦃ℓ : Label C n⦄ ⦃hk : n < C.k⦄ ⦃σ : ℓ.StepChoice hk⦄
    (S : H.BoundaryChangeStep eM₁ R₂ σ), S.LocalisedBackgroundHyp O →
    ∀ x, S.backgroundTransport x = 1

/-- **`lem:localised-background`(iii) at the bonds `𝖲`** (Core, the proof of
`prop:boundary-change`(i)), with the constant `C₀` and the rate `δ`: at every step under the
hypotheses `LocalisedBackgroundHyp`, `‖V^{(n)}(b) V^{(n)}_𝖸(b)⁻¹ - 1‖ ≤ C₀ ε̂ e^{-δ M₂ R_{n+1}}`
at the bonds `b ∈ 𝖲`. -/
def LocalisedFieldDeviationLe (C₀ δ : ℝ) : Prop :=
  ∀ ⦃n : ℕ⦄ ⦃ℓ : Label C n⦄ ⦃hk : n < C.k⦄ ⦃σ : ℓ.StepChoice hk⦄
    (S : H.BoundaryChangeStep eM₁ R₂ σ), S.LocalisedBackgroundHyp O → ∀ b ∈ S.boundaryBonds,
    bondDeviation S.evaluationField S.localisedField b ≤
      ENNReal.ofReal (C₀ * S.ε * Real.exp (-(δ * C.M₂ * C.R (n + 1))))

/-- **`V^{(n)}_𝖸 = V_n` on the bonds of the tests of the deviation with no end in `Ω_{n+1}`**
(Core, the proof of `prop:boundary-change`(iii)): at every step under the hypotheses
`LocalisedBackgroundHyp`, at the bonds `b ∉ 𝖻(Ω_{n+1})` of the sets `(□''^{∼2})^*` of the cubes
`□''` of `𝗌_{n+1}` in `S_{n+1}`, `V^{(n)}_𝖸(b) = V_n(b)`: the bond is one of the layer `n` of the
localised sequence away from the boundary of `𝖸`, where the minimiser `U_𝖸` has the datum `V_n(b)`
as its average, and so has `U_{n+1}`. -/
def LocalisedFieldEqOfNotMem : Prop :=
  ∀ ⦃n : ℕ⦄ ⦃ℓ : Label C n⦄ ⦃hk : n < C.k⦄ ⦃σ : ℓ.StepChoice hk⦄
    (S : H.BoundaryChangeStep eM₁ R₂ σ), S.LocalisedBackgroundHyp O →
    ∀ c ∈ S.testCubes, ∀ b ∈ deviationBonds n hk c, b ∉ C.stepBonds hk σ.region →
      S.localisedField b.1 b.2 = S.Vn b.1 b.2

variable {O H eM₁ R₂}

/-- The transports are trivial at numbers `O' ≤ O` if they are at `O`: the hypotheses are
stronger at `O'` (`HistoryTests.LocalisedBackgroundHyp.mono`). -/
theorem BackgroundTransportsTrivial.mono {O' : OldTestsConstants}
    (h : O.BackgroundTransportsTrivial H eM₁ R₂) (hle : O' ≤ O) :
    O'.BackgroundTransportsTrivial H eM₁ R₂ :=
  fun _ _ _ _ S hS ↦ h S (hS.mono hle)

/-- The localised field is `V_n` off `Ω_{n+1}` at numbers `O' ≤ O` if it is at `O`. -/
theorem LocalisedFieldEqOfNotMem.mono {O' : OldTestsConstants}
    (h : O.LocalisedFieldEqOfNotMem H eM₁ R₂) (hle : O' ≤ O) :
    O'.LocalisedFieldEqOfNotMem H eM₁ R₂ :=
  fun _ _ _ _ S hS ↦ h S (hS.mono hle)

/-- The bound of `lem:localised-background`(iii) holds at numbers `O' ≤ O` if it holds at `O`. -/
theorem LocalisedFieldDeviationLe.mono {O' : OldTestsConstants} {C₀ δ : ℝ}
    (h : O.LocalisedFieldDeviationLe H eM₁ R₂ C₀ δ) (hle : O' ≤ O) :
    O'.LocalisedFieldDeviationLe H eM₁ R₂ C₀ δ :=
  fun _ _ _ _ S hS ↦ h S (hS.mono hle)

end OldTestsConstants

/-! ### The localised sequence of a step in the setting of `thm:minimiser` -/

namespace HistoryTests.MinimiserSetting

variable {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N] {C : CubeSystem}
  {H : HistoryTests C G} {r : ℝ} {L : ℕ} {K : MinimiserConstants G r L} {hr : G.IsLogRadius r}
  {hG : G.LieInput} {eMc : ℕ} {O : OldTestsConstants}

/-- The block size of numbers `P` of the boundary field which extend those of the tests is that of
the setting. -/
theorem boundaryParams_eMc_eq (hS : H.MinimiserSetting K hr hG eMc) {P : BoundaryParams C G}
    (hP : P.toCubeTestParams = H.cubeTest) : P.eMc = eMc :=
  (congrArg CubeTestParams.eMc hP).trans hS.eMc_eq

/-- **`𝖸` as a support of the localised sequence** (Core, the remark after
`def:minimal-sequence` and `def:localised-sequence`, `def:boundary-field`(i)): in the setting of
`thm:minimiser` for the tests, for numbers `P` of the boundary field which extend those of the
tests, `𝖸`, a union of cubes of the grids finer than `π_n` (`Label.isUnion_grid_boundaryRegion`),
is a support of the sequence localised to it of a label of an order above `n`
(`MinimiserSetting.localisedSupport`), for the numbers `M₁`, `R₂` of `K`. -/
def boundarySupport (hS : H.MinimiserSetting K hr hG eMc) {ord : ℕ} (ℓ : Label C ord) {n : ℕ}
    (hn : n + 1 ≤ ord) {hnk : n + 1 ≤ C.k} {P : BoundaryParams C G}
    (hP : P.toCubeTestParams = H.cubeTest) :
    (ℓ.boundarySeq P n hnk).Support K.eM₁ hS.eM₁_le K.R₂ :=
  hS.localisedSupport (heMc'_le := P.eMc_le_eM) (hR := le_rfl) (hS.boundaryParams_eMc_eq hP).ge
    (show 0 < P.M₁ from congrArg CubeTestParams.M₁ hP ▸ hS.cubeTest_M₁_pos)
    (ℓ.isUnion_grid_boundaryRegion hn
      (by have := P.eMc_add_two_le; have := C.eM_le_mT; omega)
      (by have := P.eMc_add_two_le; omega))

/-- The sites of the support `boundarySupport` are `𝖸`. -/
@[simp]
theorem boundarySupport_sites (hS : H.MinimiserSetting K hr hG eMc) {ord : ℕ} (ℓ : Label C ord)
    {n : ℕ} (hn : n + 1 ≤ ord) {hnk : n + 1 ≤ C.k} {P : BoundaryParams C G}
    (hP : P.toCubeTestParams = H.cubeTest) :
    (hS.boundarySupport ℓ hn (hnk := hnk) hP).sites = ℓ.boundaryRegion n :=
  rfl

/-- **The hypotheses of `thm:minimiser` hold for the localised sequence on `𝖸`** (Core,
`def:boundary-field`(i): `U_𝖸` is the minimal configuration of the localised sequence on the
support `𝖸`, by `thm:support`): in the setting of `thm:minimiser` for the tests, for numbers `P`
of the boundary field which extend those of the tests, the sequence localised to
`𝖸 = (Λ_n ∩ Ω₁^∼) \ Λ_{n+1}` of a label of an order above `n` fits the numbers `K`, and `𝖸` is a
support of it (`boundarySupport`). -/
theorem minimiserHyp_boundarySeq (hS : H.MinimiserSetting K hr hG eMc) {ord : ℕ}
    (ℓ : Label C ord) {n : ℕ} (hn : n + 1 ≤ ord) {hnk : n + 1 ≤ C.k} {P : BoundaryParams C G}
    (hP : P.toCubeTestParams = H.cubeTest) :
    (ℓ.boundarySeq P n hnk).MinimiserHyp P.hr (ℓ.boundaryRegion n) P.hG P.a₀v P.a₁v K.B₃ := by
  -- the numbers of `P` are those of the tests; `boundarySeq` reads `P.eMc` only
  have key : ∀ Q : CubeTestParams C G, Q = H.cubeTest →
      (ℓ.boundarySeq P n hnk).MinimiserHyp Q.hr (ℓ.boundaryRegion n) Q.hG Q.a₀v Q.a₁v K.B₃ := by
    rintro Q rfl
    exact hS.minimiserHyp (hS.boundaryParams_eMc_eq hP).ge _ (hS.boundarySupport ℓ hn hP)
  exact key _ hP

end HistoryTests.MinimiserSetting

/-! ### The facts in the setting of `thm:minimiser` -/

namespace HistoryTests.MinimiserSetting

variable {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N] {C : CubeSystem}
  {H : HistoryTests C G} {r : ℝ} {L : ℕ} {K : MinimiserConstants G r L} {hr : G.IsLogRadius r}
  {hG : G.LieInput} {eMc : ℕ} {O : OldTestsConstants}

/-- **`ε' ≤ a^v_1` in the setting** (`MinimiserConstants.IsC₈Choice.newDataConstant_le_a₁v`): for
numbers `O` of `lem:old-tests`, under the hypotheses `LocalisedBackgroundHyp` of a step, the
constant `ε' = 2 L² (1 + κ_s) ε̂` of the regularity of the new data is at most the number `a^v_1`
of the tests. -/
theorem newDataConstant_le_a₁v (hS : H.MinimiserSetting K hr hG eMc) (hO : K.IsOldTestsChoice hr hG eMc O)
    {n : ℕ} {ℓ : Label C n} {hk : n < C.k} {σ : ℓ.StepChoice hk}
    {hLR : 27 < 8 * C.L * C.R (n + 1)} {Vn : GField G (C.cellNum n)} {V : Data G C.toScales}
    {eM₁ : ℕ} {heM₁ : eM₁ ≤ C.mT + C.k} {R₂ : ℕ}
    {W : (ℓ.step σ hLR).toDomainSeq.Support eM₁ heM₁ R₂} {ε : ℝ}
    (hB : H.LocalisedBackgroundHyp O ℓ σ hLR Vn V W ε) :
    H.newDataConstant ε ≤ H.cubeTest.a₁v :=
  (hO.isC₈Choice.newDataConstant_le_a₁v hS.L_eq hB.numbers hB.toOldTestsParams).trans_eq
    hS.a₁v_eq.symm

/-- **The background is in the axial gauge** (Core, `lem:boundary-covariance`(ii), second
statement, `def:step-setting`(iii)): in the setting of `thm:minimiser` for the tests
(`HistoryTests.MinimiserSetting`), for numbers `O` of `lem:old-tests`, the transports
`τ_x(U_{n+1})` are trivial at every step.  The data of the new sequence are regular with
`ε' ≤ 3 L² c₈` on `W`, and `ε' ≤ a^v_1` by the choice of `c₈` (`MinimiserConstants.IsC₈Choice`),
so that `U_{n+1}` is the axial minimiser on `W` (`thm:minimiser`(ii)), in the axial gauge of the
rule of the tests: `M^n(U_{n+1})_𝔱(y, x) = 1` for `y ∈ T^{(n+1)} ∩ Ω_{n+1}` and `x ∈ B¹(y)`
(`eq:axial-gauge`).  Off `Ω_{n+1}` the transports are `1` by definition. -/
theorem backgroundTransportsTrivial (hS : H.MinimiserSetting K hr hG eMc)
    (hO : K.IsOldTestsChoice hr hG eMc O) : O.BackgroundTransportsTrivial H K.eM₁ K.R₂ := by
  intro n ℓ hk σ S hB x
  have hax := hS.isAxialGauge_stepBackgroundField _ S.W H.𝔱 (hS.newDataConstant_le_a₁v hO hB)
    hB.isRegularData
  -- the radius of the boundary field is that of the tests, up to the proof of `IsLogRadius`
  have key : ∀ {r'} (hr' : G.IsLogRadius r'), r' = H.cubeTest.r → ∀ y,
      y ∈ (ℓ.step σ S.hLR).toDomainSeq.Ω (n + 1) → H.𝔱.chainStep hr' S.background n y = 1 := by
    rintro r' hr' rfl y hy
    exact hax y n (((ℓ.step σ S.hLR).toDomainSeq.toDomSeq.mem_iff y (n + 1)).1 hy)
  rw [BoundaryChangeStep.backgroundTransport, DomainSeq.stepTransport]
  split_ifs with hx
  · rw [BoundaryParams.toBoundaryNumbers_𝔱, S.𝔱_eq]
    exact key _ S.P_r_eq_cubeTest_r _ hx
  · rfl

end HistoryTests.MinimiserSetting

end WilsonLoop

end CoreLean
