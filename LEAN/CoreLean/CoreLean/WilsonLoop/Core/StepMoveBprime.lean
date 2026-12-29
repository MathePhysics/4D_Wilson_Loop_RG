module

public import CoreLean.WilsonLoop.Core.MovedFieldBlocks
public import CoreLean.WilsonLoop.Core.StepMoveComplex

/-!
# Upstream's `B'` of a step at a complex fluctuation, and ours

The proof of `lem:remainder-local` of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`, "The
fluctuation", "The gauge fixing and the Jacobian") takes the fluctuation `A` of a step with values
in `𝔤^c` and reads it through one move `B'(A) = CA - hD̃(CA)` in all the terms of the step.  Our
field terms use the move `DomainSeq.stepMoveC` (`Core/StepMoveComplex.lean`); the gauge fixing terms
(`DomainSeq.stepGaugeFixingPointTerm`) use upstream's `RetainedUnit.gaugeY`, written with
`Bprime σ X` and `Psi σ X = e^{iB'(X)} σ.Vref` at a coordinate setting `σ` of upstream and the form
`X` of upstream's lattice equal to `A` on `𝖻^*(𝒪)` and to zero elsewhere.  This file identifies the
two encodings of the complex move, as `Core/MovedFieldBlocks.lean` does at real fluctuations.

## Main statements

* `CoreLean.RetainedUnit.CoordSetting.CastsTo.restrictStar_eq_self_of_cast_apply_eq_zero`,
  `CastsTo.restrictStar_eq_self_of_cast_eq_lieCForm`: a form which vanishes off our `𝖻'^*` is fixed
  by upstream's restriction to `𝖻'^*`.
* `CoreLean.RetainedUnit.CoordSetting.CastsTo.cast_Bprime_eq_linearisedFormC`,
  `CoreLean.RetainedUnit.CoordSetting.cast_Bprime_eq_linearisedFormC_of_eqOn`: upstream's
  `Bprime σ X` at the extension by zero of a `𝔤^c`-valued function is our continuation
  `linearisedFormC`, at every reference configuration which agrees with `σ.Vref` on the blocks of
  the coarse bonds.
* `CoreLean.WilsonLoop.DomainSeq.IsStepCoordinateSetting.cast_Bprime_eq_stepMoveC`: at the step,
  upstream's `Bprime σ X` is the complex move `stepMoveC A`, on all of `T^{(n)}`.
* `CoreLean.WilsonLoop.DomainSeq.IsStepCoordinateSetting.moveC_stepMoveC_cast_apply_eq_Psi`: the
  configuration `e^{iB'(A)}V^{(n)}` is upstream's `Psi σ X` on the blocks `B(L y)`, `y ∈ Γ_{n+1}`.

## Implementation notes

* **Where the equalities hold.**  `B'` reads the reference configuration on the blocks `B¹(c)` of
  the coarse bonds only (`unitBprime_congr_config`), where upstream's `σ.Vref` is `V^{(n)}`; so the
  two forms `B'` agree everywhere.  The moved configurations `e^{iB'}V^{(n)}` and `e^{iB'}σ.Vref`
  agree only where the reference configurations do, on the blocks of `Γ_{n+1}` among others, which
  is where the gauge fixing reads them.
* **The smallness.**  As at real fluctuations, `‖C X‖_∞` is assumed at most both numbers `a_7`,
  upstream's and ours; upstream's `norm_Cmap_le` bounds `‖C X‖_∞` by `(1 + 2L³C_ul(r_M))‖A‖_∞`, a
  constant uniform in the block size.

## References

* Core, `eq:fluctuation-coordinates`, `def:step-setting`(iii), `prop:unit-linearising`(ii),
  `eq:gauge-fixing-function`, the proof of `lem:remainder-local`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

variable {N : ℕ}

open Lattices SequenceIndex SequenceAverages MultiscaleAverages RetainedGauge GaugeGroup

/-! ### A setting which casts to the sets of our coordinates -/

namespace RetainedUnit.CoordSetting.CastsTo

open WilsonLoop

variable {G : GaugeGroup N} {S : SeqDom} {n m : ℕ} [NeZero (S.L * m)]

section Sets

variable {r₀ : ℝ} {σ : CoordSetting G r₀ (hS S) S.mT S.k n}
  {em : nn (hS S) S.mT S.k (n + 1) = m} {e : nn (hS S) S.mT S.k n = S.L * m}
  {sets : CoordinateSets S.L m} {V : Config N (S.L * m)} (H : σ.CastsTo em e sets V)
include H

/-- **A form which vanishes off our `𝖻'^*` is a form on upstream's `𝖻'^*`**: upstream's
restriction to `𝖻'^*` fixes it (`CoordSetting.restrictStar_eq_self`, the two sets `𝖻'^*` being the
same, `CastsTo.mem_bStar_iff`). -/
theorem restrictStar_eq_self_of_cast_apply_eq_zero (hn : n < S.k)
    {X : Form1 N (nn (hS S) S.mT S.k n)}
    (hX : ∀ b ∉ sets.starBonds, Form1.cast e X b.1 b.2 = 0) : σ.restrictStar X = X :=
  σ.restrictStar_eq_self fun b hb ↦ by
    rw [← Form1.cast_apply_cast e X]
    exact hX _ ((H.mem_bStar_iff hn b).not.1 hb)

/-- **A function on `𝖻'^*` with values in `𝔤^c`, as a form of upstream's lattice, is a form on
upstream's `𝖻'^*`** (the complex counterpart of `CastsTo.restrictStar_eq_self`). -/
theorem restrictStar_eq_self_of_cast_eq_lieCForm (hn : n < S.k) {hG : G.LieInput}
    {X : Form1 N (nn (hS S) S.mT S.k n)} {B : sets.starBonds → G.lieCSubmodule hG}
    (hX : Form1.cast e X = lieCForm hG sets.starBonds B) : σ.restrictStar X = X :=
  H.restrictStar_eq_self_of_cast_apply_eq_zero hn fun b hb ↦ by
    rw [hX, lieCForm_apply_of_notMem B hb]

end Sets

section Form

variable [NeZero N] {rM r : ℝ} {σ : CoordSetting G (r0 (hS S) rM) (hS S) S.mT S.k n}
  {em : nn (hS S) S.mT S.k (n + 1) = m} {e : nn (hS S) S.mT S.k n = S.L * m}
  {sets : CoordinateSets S.L m} {V F : Config N (S.L * m)} (H : σ.CastsTo em e sets V)
  (hn : n < S.k) (hr : G.IsLogRadius r) (hV : IsCoordinateSetting G r sets F V) (hrM : 0 < rM)
include H hn hr hV hrM

/-- **`B'` of the setting at a complex function is our continuation** (Core,
`eq:fluctuation-coordinates`, continued to `𝔤^c` in the proof of `lem:remainder-local`): for a
function `B` on `𝖻'^*` with values in `𝔤^c`, `X` the form of upstream's lattice equal to `B` on
`𝖻'^*` and to zero elsewhere, and `‖C X‖_∞` at most both numbers `a_7`, upstream's `Bprime σ X`,
read on the unit lattice, is `linearisedFormC` at `B` (`CastsTo.cast_Bprime_eq_unitLinearising`).
At real `B` this is `CastsTo.cast_Bprime_eq_linearisedForm`. -/
theorem cast_Bprime_eq_linearisedFormC {hG : G.LieInput} {X : Form1 N (nn (hS S) S.mT S.k n)}
    {B : sets.starBonds → G.lieCSubmodule hG} (hXB : Form1.cast e X = lieCForm hG sets.starBonds B)
    (hX : ‖σ.Cmap X‖ ≤ a7 (hS S) rM) (hX' : ‖σ.Cmap X‖ ≤ unitFixedRadius r S.L) :
    Form1.cast e (Bprime σ X) = linearisedFormC hG r S.L sets V B := by
  rw [H.cast_Bprime_eq_unitLinearising hn hr hV hrM hX hX',
    H.restrictStar_eq_self_of_cast_eq_lieCForm hn hXB, hXB]
  rfl

end Form

end RetainedUnit.CoordSetting.CastsTo

/-! ### Upstream's `B'` where the reference configurations agree -/

namespace RetainedUnit.CoordSetting

open WilsonLoop

variable [NeZero N] {G : GaugeGroup N} {S : SeqDom} {n m : ℕ} [NeZero (S.L * m)] {rM r : ℝ}
  {σ : CoordSetting G (r0 (hS S) rM) (hS S) S.mT S.k n} {em : nn (hS S) S.mT S.k (n + 1) = m}
  {e : nn (hS S) S.mT S.k n = S.L * m} {sets : CoordinateSets S.L m}
  {W : Config N (nn (hS S) S.mT S.k n)} {F : Config N (S.L * m)} {hG : G.LieInput}
  {X : Form1 N (nn (hS S) S.mT S.k n)} {B : sets.starBonds → G.lieCSubmodule hG}

/-- **Upstream's `B'` at a complex function is our continuation at every reference configuration
which agrees with `σ.Vref` on the blocks of the coarse bonds** (Core, `eq:fluctuation-coordinates`,
`prop:unit-linearising`(ii)): the complex counterpart of `cast_Bprime_eq_linearisedForm_of_eqOn`,
through `CastsTo.cast_Bprime_eq_linearisedFormC` at `σ.Vref` and `linearisedFormC_congr_config`. -/
theorem cast_Bprime_eq_linearisedFormC_of_eqOn
    (hc : ∀ c, c ∈ σ.cset ↔ (c.1, c.2.cast em) ∈ sets.coarse)
    (hb : ∀ b, b ∈ σ.bset ↔ (b.1, b.2.cast e) ∈ sets.fine)
    (hW : ∀ c ∈ σ.cset, ∀ b ∈ Form1.bondsIn (InBc (cm (hS S) S.mT S.k n c) (hS S) c.1),
      σ.Vref b.1 b.2 = W b.1 b.2)
    (hn : n < S.k) (hr : G.IsLogRadius r) (hV : IsCoordinateSetting G r sets F (W.cast e))
    (hrM : 0 < rM) (hXB : Form1.cast e X = lieCForm hG sets.starBonds B)
    (hX : ‖σ.Cmap X‖ ≤ a7 (hS S) rM) (hX' : ‖σ.Cmap X‖ ≤ unitFixedRadius r S.L) :
    Form1.cast e (Bprime σ X) = linearisedFormC hG r S.L sets (W.cast e) B := by
  have hm : 2 ≤ m := em ▸ two_le_nn (hS S) S.mT S.k (n + 1)
  have hagree := cast_Vref_apply_eq_of_eqOn e hc hW hn
  have H : σ.CastsTo em e sets (σ.Vref.cast e) := ⟨hc, hb, rfl⟩
  rw [H.cast_Bprime_eq_linearisedFormC hn hr
    (hV.congr_config fun c hc σ w hw hw' ↦ (hagree c hc σ w hw hw').symm) hrM hXB hX hX',
    linearisedFormC_congr_config S.L_odd hm hagree]

end RetainedUnit.CoordSetting

/-! ### The step of a sequence of domains -/

namespace WilsonLoop.DomainSeq

open RetainedUnit

variable [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} {hr : G.IsLogRadius r}
  {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} {D : DomainSeq S e he R} [NeZero R]
  {hG : G.LieInput} {𝔱 : TransportRule G S} {a₀v a₁v : ℝ} {n : ℕ} {hn : n + 1 ≤ S.k}
  {V : Data G S} {rM : ℝ}
  {σ : CoordSetting G (r0 (hS D.toSeqDom) rM) (hS D.toSeqDom) D.toSeqDom.mT D.toSeqDom.k n}
  {X : Form1 N (nn (hS D.toSeqDom) D.toSeqDom.mT D.toSeqDom.k n)}
  {A : (D.stepCoordinateSets n hn).starBonds → G.lieCSubmodule hG}

/-- **Upstream's `B'` of a step at a complex fluctuation is the move `stepMoveC`** (Core,
`eq:fluctuation-coordinates`, `def:step-setting`, the proof of `lem:remainder-local`, "The
fluctuation"): at the background of a step whose field `V^{(n)}` is a setting of the coordinates,
let `σ` be a setting of upstream with the fine bonds `𝖻(𝒪)` which is a coordinate setting of the
data of the step at the background (`CoordSetting.IsUnitFormSetting`).  For a fluctuation `A` with
values in `𝔤^c` and the form `X` of upstream's lattice equal to `A` on `𝖻^*` and to zero elsewhere,
with `‖C X‖_∞` at most both numbers `a_7`, the move `B'(A)` of the step, read on upstream's lattice
`T^{(n)}`, is upstream's `Bprime σ X`, on every bond
(`CoordSetting.cast_Bprime_eq_linearisedFormC_of_eqOn`).  At real `A` this is
`IsStepCoordinateSetting.cast_Bprime_eq_linearisedForm`. -/
theorem IsStepCoordinateSetting.cast_Bprime_eq_stepMoveC
    (hcs : D.IsStepCoordinateSetting hr hG 𝔱 a₀v a₁v n hn V)
    (hσ : σ.IsUnitFormSetting hn r
      ((D.stepBackground hr hG 𝔱 a₀v a₁v V).cast (D.size_eq_N0_oldSeq n))
      ((D.stepCoordinateSets n hn).cast D.toSeqDom_L.symm (D.cellNum_eq_nn hn)))
    (hb : ∀ b, b ∈ σ.bset ↔ b ∈ bO D.toSeqDom n) (hrM : 0 < rM)
    (hXA : Form1.cast (D.nn_toSeqDom_eq_L_mul_cellNum hn) X =
      lieCForm hG (D.stepCoordinateSets n hn).starBonds A)
    (hX : ‖σ.Cmap X‖ ≤ a7 (hS D.toSeqDom) rM) (hX' : ‖σ.Cmap X‖ ≤ unitFixedRadius r S.L) :
    Form1.cast (D.cellNum_eq_nn (by omega)) (D.stepMoveC hr hG 𝔱 a₀v a₁v n hn V A) =
      Bprime σ X := by
  have h : Form1.cast (D.nn_toSeqDom_eq_L_mul_cellNum hn) (Bprime σ X) =
      linearisedFormC hG r S.L (D.stepCoordinateSets n hn)
        (D.stepReference hr hG 𝔱 a₀v a₁v n hn V).toConfig A := by
    rw [D.toConfig_stepReference hr hG 𝔱 a₀v a₁v hn V]
    refine CoordSetting.cast_Bprime_eq_linearisedFormC_of_eqOn (em := (D.cellNum_eq_nn hn).symm)
      (F := (D.stepReference hr hG 𝔱 a₀v a₁v n hn V).toConfig)
      (fun c ↦ by rw [hσ.cset_eq, CoordinateSets.mem_coarse_cast])
      (fun b ↦ (hb b).trans (D.cast_mem_fine_stepCoordinateSets_iff hn b).symm)
      hσ.Vref_eqOn_coarse hn hr ?_ hrM hXA hX hX'
    exact D.toConfig_stepReference hr hG 𝔱 a₀v a₁v hn V ▸ hcs.isCoordinateSetting
  rw [stepMoveC, ← h, Form1.cast_cast, Form1.cast_cast, Form1.cast_rfl]

/-- **The configuration `e^{iB'(A)}V^{(n)}` of a complex fluctuation is upstream's `Ψ` on the
blocks of `Γ_{n+1}`** (Core, `eq:fluctuation-coordinates`, `eq:gauge-fixing-function`, the proof
of `lem:remainder-local`, "The gauge fixing and the Jacobian"): under the hypotheses of
`IsStepCoordinateSetting.cast_Bprime_eq_stepMoveC`, the field `V^{(n)}` of the step moved by
`B'(A)` (`stepMoveC`), read on upstream's lattice `T^{(n)}`, is upstream's
`Psi σ X = e^{iB'(X)} σ.Vref` on the bonds of the blocks `B(L y)` of the points `y` of `Γ_{n+1}`:
the two forms are equal, and there `σ.Vref` is `V^{(n)}`
(`CoordSetting.IsUnitFormSetting.Vref_eqOn_layer`).  These are the bonds on which the gauge fixing
`𝐆(Γ_{n+1}, ·)` reads the moved field; at real `A` this is
`IsStepCoordinateSetting.stepMovedField_cast_apply_eq_Psi`. -/
theorem IsStepCoordinateSetting.moveC_stepMoveC_cast_apply_eq_Psi
    (hcs : D.IsStepCoordinateSetting hr hG 𝔱 a₀v a₁v n hn V)
    (hσ : σ.IsUnitFormSetting hn r
      ((D.stepBackground hr hG 𝔱 a₀v a₁v V).cast (D.size_eq_N0_oldSeq n))
      ((D.stepCoordinateSets n hn).cast D.toSeqDom_L.symm (D.cellNum_eq_nn hn)))
    (hb : ∀ b, b ∈ σ.bset ↔ b ∈ bO D.toSeqDom n) (hrM : 0 < rM)
    (hXA : Form1.cast (D.nn_toSeqDom_eq_L_mul_cellNum hn) X =
      lieCForm hG (D.stepCoordinateSets n hn).starBonds A)
    (hX : ‖σ.Cmap X‖ ≤ a7 (hS D.toSeqDom) rM) (hX' : ‖σ.Cmap X‖ ≤ unitFixedRadius r S.L)
    {y : Site (nn (hS D.toSeqDom) D.toSeqDom.mT D.toSeqDom.k (n + 1))}
    (hy : y ∈ stepLayerSites D.toSeqDom n)
    {b : Fin 4 × Site (nn (hS D.toSeqDom) D.toSeqDom.mT D.toSeqDom.k n)}
    (hbB : b ∈ Form1.bondsIn
      (AxialReference.Bm (up (hS D.toSeqDom) D.toSeqDom.mT D.toSeqDom.k n y) (hS D.toSeqDom))) :
    (AverageHolo.moveC (evaluationField hr D Finset.univ hG 𝔱 a₀v a₁v n hn V).toConfig
        (D.stepMoveC hr hG 𝔱 a₀v a₁v n hn V A)).cast (D.cellNum_eq_nn (by omega)) b.1 b.2 =
      Psi σ X b.1 b.2 := by
  rw [AverageHolo.moveC_cast, hcs.cast_Bprime_eq_stepMoveC hσ hb hrM hXA hX hX',
    D.cast_toConfig_evaluationField hr hG 𝔱 a₀v a₁v hn V]
  simp only [Psi, AverageHolo.moveC, hσ.Vref_eqOn_layer y hy b hbB]
  rfl

end WilsonLoop.DomainSeq

end CoreLean
