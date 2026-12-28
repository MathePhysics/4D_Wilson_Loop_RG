module

public import CoreLean.RAF28
public import CoreLean.WilsonLoop.Core.StepUnitFormSetting
public import CoreLean.WilsonLoop.Core.TorusMovedField
public import CoreLean.WilsonLoop.Core.TorusStepMeasurable
public import CoreLean.WilsonLoop.Core.UnitCovarianceBridge
public import CoreLean.WilsonLoop.Core.LinearisingLink
public import CoreLean.WilsonLoop.Lattice.ConfigCastMove

/-!
# Upstream's form `B'` and moved field of a step, and ours

The fluctuation of a step of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`) enters through
the form `B'_W(B̃) = C_W B̃ - h_W D̃_W(C_W B̃)` and the field `e^{iB'_W(B̃)} V^ref_W`
(`eq:fluctuation-coordinates`).  Both formalisations have them:

* upstream (`RetainedFluctuationCoordinates.lean`) `RetainedUnit.Bprime σ X` and
  `RetainedUnit.Psi σ X`, at a coordinate setting `σ` of a sequence of domains and forms `X` of its
  lattice `T^{(n)}`, with the solution `D̃` of `lem:unit-average-bond`(iii) in the ball of radius
  `a_7(r_M)` for a number `r_M > 0`;
* ours (`Core/FluctuationCoordinates.lean`, `Core/TorusFluctIntegral.lean`) `linearisedForm`,
  `fluctCoord` and, for the step on the torus, `torusMovedField`, at a configuration of the unit
  lattice of `T^{(n+1)}` and functions on `𝖻^*` with values in `𝔤`, with the solution `D̃` in the
  ball of radius `a_7` at `r_M = r_G/(16L)`.

This file identifies them.  Upstream's step (`CoreLean/StepDensity.lean`, `CoreLean/RAF28.lean`)
is written with `Bprime σ` and the data `movedData`, our fluctuation integral with the others.

## Main definitions

* `CoreLean.RetainedUnit.CoordSetting.CastsTo`: the coarse and fine bonds and the reference
  configuration of `σ`, read on the unit lattice, are given sets of the coordinates and a given
  configuration.

## Main statements

* `CoreLean.WilsonLoop.IsNearTrivialWith.unitD_apply_eq_Dt_of_bondHyp`: at one bond, our `D̃` is
  upstream's `Dt` at any `r_M > 0`.
* `CoreLean.RetainedUnit.unitCentralBond_cast_eq_cb`: the central bonds of a step agree.
* `CoreLean.RetainedUnit.CoordSetting.CastsTo.unitD_apply_eq_Dset`, `CastsTo.cast_Cmap`,
  `CastsTo.cast_Bprime_eq_unitLinearising`, `CastsTo.cast_Bprime_eq_linearisedForm`: `D̃`, `C` and
  `B'` of a setting are ours.
* `CoreLean.RetainedUnit.CoordSetting.CastsTo.toConfig_glue_fluctCoord`: our coordinates completed
  by the reference field are upstream's `Psi`.
* `CoreLean.WilsonLoop.norm_Cmap_ofReal_smul_le`: the smallness of `C` at a small fluctuation.
* `CoreLean.WilsonLoop.DomainSeq.castsTo_stepCoordinateSets`: upstream's settings of a step are
  settings of our sets of the step.
* `CoreLean.WilsonLoop.DomainSeq.HasSmallPlaquettes.averaged_eq_toConfig_fieldAverage`: for a
  field with small plaquettes on the whole torus, upstream's average `V^{(n)}` is `M^n(U)`.
* `CoreLean.WilsonLoop.exists_castsTo_torusReference`: at the regular configurations of a level of
  the torus, upstream's settings of the step have our reference field `torusReference`.
* `CoreLean.WilsonLoop.toConfig_torusMovedField_cast_eq_Psi`,
  `movedData_Bprime_eq_oldData_torusMovedField`: `torusMovedField` is upstream's `Psi`, and
  upstream's moved data are its data.

## Implementation notes

* **The two radii.**  Upstream's `r_M` is a number of its step and is not compared with
  `r_G/(16L)`.  The solution `z` of `z = C̃(B - h z)(c)` is unique in each of the two balls, and one
  ball contains the other, so the two solutions agree where `‖B‖` is at most both numbers `a_7`.
  The statements assume the smallness against both.
* **The lattices.**  `CastsTo` takes the two identifications `nn_{n+1} = m` and `nn_n = L m` as
  arguments: for a step of `D.toSeqDom` they are `DomainSeq.cellNum_eq_nn` and
  `DomainSeq.nn_toSeqDom_eq_L_mul_cellNum`.
* **The fluctuation.**  A function `B` on `𝖻^*` with values in `𝔤` and a form `X` of upstream's
  lattice correspond if `X`, read on the unit lattice, is `lieForm hG 𝖻^* B`.  Every form with
  values in `𝔤` which vanishes off `σ.bStar` is of this kind (`CastsTo.cast_eq_lieForm`), such as
  the real fields of `FluctStep.dens_eq`.

## References

* Core, `eq:fluctuation-coordinates`, `thm:fluctuation-coordinates`, `def:unit-average`,
  `lem:unit-average-bond`(iii), `prop:unit-linearising`(ii), `def:coordinate-setting`,
  `def:step-setting`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

open Lattices SequenceIndex SequenceAverages MultiscaleAverages RetainedGauge GaugeGroup

/-! ### `D̃` at one bond, for any radius -/

namespace WilsonLoop

open RetainedUnit

section Bond

variable [NeZero N] {G : GaugeGroup N} {m L h : ℕ} [NeZero (L * m)] {r rM : ℝ}
  {V : Config N (L * m)} {c : Fin 4 × Site m} {u u' : Site (L * m) → (Matrix (Fin N) (Fin N) ℂ)ˣ}
  {A A' : Form1 N (L * m)}

/-- **`D̃` is upstream's `Dt` at any `r_M > 0`** (Core, `lem:unit-average-bond`(iii)): under the
hypotheses of the lemma of both formalisations, upstream's at `r_M` and ours at `r_G/(16L)`, and
for `‖B‖_c` at most both numbers `a_7`, the fixed point `D̃(B)(c)` is upstream's
`Dt V (scaleSite L y) μ h (a7 h r_M) B`, `h = L / 2`.  Each is the only solution in its ball, and
one ball contains the other.  The case `r_M = r_G/(16L)` is
`IsNearTrivialWith.unitD_apply_eq_Dt`. -/
theorem IsNearTrivialWith.unitD_apply_eq_Dt_of_bondHyp
    (H : IsNearTrivialWith L G V c (unitNearRadius r L) u A) (hr : G.IsLogRadius r) (hL : Odd L)
    (hm : 2 ≤ m) (hh : h = L / 2) (K : BondHyp G h rM (scaleSite L c.2) c.1 V u' A')
    (hrM : 0 < rM) {B : Form1 N (L * m)} (hB : blockNorm L c B ≤ a7 h rM)
    (hB' : blockNorm L c B ≤ unitFixedRadius r L) :
    unitD r L V B c.1 c.2 = Dt V (scaleSite L c.2) c.1 h (a7 h rM) B := by
  subst hh
  have hBn := (blockNorm_eq_normC c B).symm.trans_le hB
  rcases le_total (a7 (L / 2) rM) (unitFixedRadius r L) with h | h
  · obtain ⟨h₁, h₂⟩ := Dt_spec K hrM B hBn
    exact unitD_apply_eq_of_le hr hL hm H hB' (h₁.trans h)
      ((H.unitFixedMap_eq_Ct hr hL hm hB' (h₁.trans h)).trans h₂).symm
  · obtain ⟨h₁, h₂⟩ := unitD_apply_spec_of_le hr hL hm H hB'
    exact (WalkLocal.retainedDivergenceSelectedFixed_eq_of_existsUnique
      (fixed_exists K hrM B hBn).1 (h₁.trans h)
      ((H.unitFixedMap_eq_Ct hr hL hm hB' h₁).symm.trans h₂.symm)).symm

end Bond

end WilsonLoop

/-! ### Upstream's settings read on the unit lattice -/

namespace RetainedUnit

open WilsonLoop

section Cast

variable {n n' : ℕ} (e : n = n')

/-- Upstream's central bond `b₀` commutes with the identification of the lattices. -/
theorem bZero_cast (y : Site n) (μ : Fin 4) (h : ℕ) :
    bZero (y.cast e) μ h = Site.bondCastEquiv e (bZero y μ h) := by
  subst e
  rfl



end Cast

/-- **Upstream's central bond `b₀(c)` of a step is ours**, along the identifications
`nn_{n+1} = m` and `nn_n = L m` of the lattices (Core, `def:unit-average`(i)). -/
theorem unitCentralBond_cast_eq_cb {S : SeqDom} {n m : ℕ} [NeZero (S.L * m)]
    (em : nn (hS S) S.mT S.k (n + 1) = m) (e : nn (hS S) S.mT S.k n = S.L * m) (hn : n < S.k)
    (c : Fin 4 × Site (nn (hS S) S.mT S.k (n + 1))) :
    unitCentralBond S.L (c.1, c.2.cast em) =
      Site.bondCastEquiv e (cb (hS S) S.mT S.k n c) := by
  subst em
  change unitCentralBond S.L c = _
  rw [unitCentralBond_eq_bZero, scaleSite_eq_cast_up hn e, bZero_cast, ← hS_eq_div_two]

/-- **The setting `σ`, read on the unit lattice, is the setting of the sets `sets` at the
configuration `V`** (Core, `def:coordinate-setting`): along the identifications `nn_{n+1} = m` and
`nn_n = L m`, the coarse bonds of `σ` are those of `sets`, the fine bonds of `σ` are those of
`sets`, and the reference configuration of `σ` is `V`. -/
structure CoordSetting.CastsTo {G : GaugeGroup N} {S : SeqDom} {n m : ℕ} {r₀ : ℝ}
    (σ : CoordSetting G r₀ (hS S) S.mT S.k n) (em : nn (hS S) S.mT S.k (n + 1) = m)
    (e : nn (hS S) S.mT S.k n = S.L * m) (sets : CoordinateSets S.L m)
    (V : Config N (S.L * m)) : Prop where
  /-- The coarse bonds are those of `sets`. -/
  mem_cset_iff : ∀ c, c ∈ σ.cset ↔ (c.1, c.2.cast em) ∈ sets.coarse
  /-- The fine bonds are those of `sets`. -/
  mem_bset_iff : ∀ b, b ∈ σ.bset ↔ (b.1, b.2.cast e) ∈ sets.fine
  /-- The reference configuration is `V`. -/
  cast_Vref : σ.Vref.cast e = V

namespace CoordSetting.CastsTo

variable {G : GaugeGroup N} {S : SeqDom} {n m : ℕ} [NeZero (S.L * m)]

section Sets

variable {r₀ : ℝ} {σ : CoordSetting G r₀ (hS S) S.mT S.k n}
  {em : nn (hS S) S.mT S.k (n + 1) = m} {e : nn (hS S) S.mT S.k n = S.L * m}
  {sets : CoordinateSets S.L m} {V F : Config N (S.L * m)} (H : σ.CastsTo em e sets V)
include H

/-- **The bonds `𝖻'^*` of the setting are those of the sets**: the central bonds agree. -/
theorem mem_bStar_iff (hn : n < S.k) (b : Fin 4 × Site (nn (hS S) S.mT S.k n)) :
    b ∈ σ.bStar ↔ (b.1, b.2.cast e) ∈ sets.starBonds := by
  rw [CoordinateSets.mem_starBonds]
  refine and_congr (H.mem_bset_iff b) ⟨fun h c hc he ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨c, rfl⟩ := (Site.bondCastEquiv em).surjective c
    exact h ⟨c, (H.mem_cset_iff c).2 hc, (Site.bondCastEquiv e).injective
      ((unitCentralBond_cast_eq_cb em e hn c).symm.trans he)⟩
  · rintro ⟨c, hc, rfl⟩
    exact h _ ((H.mem_cset_iff c).1 hc) (unitCentralBond_cast_eq_cb em e hn c)

variable {hG : G.LieInput}

/-- **A function on `𝖻'^*` with values in `𝔤`, as a form of upstream's lattice, is a form on
upstream's `𝖻'^*`.** -/
theorem restrictStar_eq_self (hn : n < S.k) {X : Form1 N (nn (hS S) S.mT S.k n)}
    {B : sets.starBonds → LieSpace hG} (hX : Form1.cast e X = lieForm hG sets.starBonds B) :
    σ.restrictStar X = X :=
  σ.restrictStar_eq_self fun b hb ↦ by
    rw [← Form1.cast_apply_cast e X, hX,
      lieForm_apply_of_notMem B ((H.mem_bStar_iff hn b).not.1 hb)]

/-- **A form with values in `𝔤` which vanishes off upstream's `𝖻'^*` is a function on our `𝖻'^*`**:
its restriction, extended by zero. -/
theorem cast_eq_lieForm (hn : n < S.k) {X : Form1 N (nn (hS S) S.mT S.k n)}
    (hX : ∀ μ x, X μ x ∈ G.lie) (h₀ : ∀ b ∉ σ.bStar, X b.1 b.2 = 0) :
    Form1.cast e X =
      lieForm hG sets.starBonds (lieRestrict hG sets.starBonds (Form1.cast e X)) := by
  refine (lieForm_lieRestrict (fun b _ ↦ Form1.cast_apply_mem e hX b.1 b.2) fun μ x hx ↦ ?_).symm
  obtain ⟨x, rfl⟩ := Site.cast_surjective e x
  rw [Form1.cast_apply_cast]
  exact h₀ (μ, x) ((H.mem_bStar_iff hn (μ, x)).not.2 hx)

/-- The loops of the reference configuration at the coarse bonds lie strictly inside the ball of
radius `r`, if it is a setting of the coordinates. -/
theorem avgLoopsLtAt {r : ℝ} (hr : G.IsLogRadius r) (hV : IsCoordinateSetting G r sets F V)
    {c : Fin 4 × Site (nn (hS S) S.mT S.k (n + 1))} (hc : c ∈ σ.cset) :
    V.AvgLoopsLtAt r S.L c.1 (c.2.cast em) := by
  have hm : 2 ≤ m := em ▸ two_le_nn (hS S) S.mT S.k (n + 1)
  obtain ⟨u, A, h⟩ := hV.near _ ((H.mem_cset_iff c).1 hc)
  exact h.avgLoopsLtAt hr S.L_odd hm (unitNearRadius_le_unitRadius hr.pos S.L_odd.pos)

/-- **`C` of the setting is our `unitProj`** (Core, `def:unit-average`(iii)), on the restriction to
`𝖻'^*` (`cast_Cmap_eq_unitProj`). -/
theorem cast_Cmap (hn : n < S.k) {r : ℝ} (hr : G.IsLogRadius r)
    (hV : IsCoordinateSetting G r sets F V) (X : Form1 N (nn (hS S) S.mT S.k n)) :
    Form1.cast e (σ.Cmap X) =
      unitProj r S.L V sets.coarse (Form1.cast e (σ.restrictStar X)) := by
  have hloops := fun c hc ↦ H.avgLoopsLtAt (c := c) hr hV hc
  obtain ⟨hcs, -, rfl⟩ := H
  subst em
  rw [cast_Cmap_eq_unitProj e hn σ hloops X, show σ.cset = sets.coarse from Finset.ext hcs]

/-- **`C` of the setting is `C B`** for a function `B` on `𝖻'^*` with values in `𝔤` and the form `X`
of upstream's lattice equal to `B` on `𝖻'^*` and to zero elsewhere (`cast_Cmap`). -/
theorem cast_Cmap_eq_unitProj_lieForm (hn : n < S.k) {r : ℝ} (hr : G.IsLogRadius r)
    (hV : IsCoordinateSetting G r sets F V) {X : Form1 N (nn (hS S) S.mT S.k n)}
    {B : sets.starBonds → LieSpace hG} (hX : Form1.cast e X = lieForm hG sets.starBonds B) :
    Form1.cast e (σ.Cmap X) = unitProj r S.L V sets.coarse (lieForm hG sets.starBonds B) := by
  rw [H.cast_Cmap hn hr hV, H.restrictStar_eq_self hn hX, hX]

end Sets

section Form

variable [NeZero N] {rM r : ℝ} {σ : CoordSetting G (r0 (hS S) rM) (hS S) S.mT S.k n}
  {em : nn (hS S) S.mT S.k (n + 1) = m} {e : nn (hS S) S.mT S.k n = S.L * m}
  {sets : CoordinateSets S.L m} {V F : Config N (S.L * m)} (H : σ.CastsTo em e sets V)
  (hn : n < S.k) (hr : G.IsLogRadius r) (hV : IsCoordinateSetting G r sets F V) (hrM : 0 < rM)
include H hn hr hV hrM

/-- **`D̃` of the setting is ours** (Core, `prop:unit-linearising`(ii)): at a coarse bond `c`, for a
form `B` with `‖B‖_∞` at most both numbers `a_7`, the fixed point `D̃(B)(c)` at `V` is upstream's
`Dset σ`. -/
theorem unitD_apply_eq_Dset {B : Form1 N (nn (hS S) S.mT S.k n)} (hB : ‖B‖ ≤ a7 (hS S) rM)
    (hB' : ‖B‖ ≤ unitFixedRadius r S.L) {c : Fin 4 × Site (nn (hS S) S.mT S.k (n + 1))}
    (hc : c ∈ σ.cset) :
    unitD r S.L V (Form1.cast e B) c.1 (c.2.cast em) = Dset σ (a7 (hS S) rM) B c := by
  obtain ⟨hcs, -, rfl⟩ := H
  subst em
  obtain ⟨u, A, h⟩ := hV.near c ((hcs c).1 hc)
  have hy : scaleSite S.L c.2 = (cm (hS S) S.mT S.k n c).cast e := scaleSite_eq_cast_up hn e c.2
  have K := (coordBondHyp σ (SFBounds.one_le_hS S S.three_le_L) S.one_le_mT hn hc).cast e
  rw [← hy] at K
  have hle : blockNorm S.L c (Form1.cast e B) ≤ ‖B‖ :=
    (blockNorm_le_norm c _).trans_eq (Form1.norm_cast e B)
  have key := h.unitD_apply_eq_Dt_of_bondHyp hr S.L_odd (two_le_nn _ _ _ _) (hS_eq_div_two S) K hrM
    (hle.trans hB) (hle.trans hB')
  rw [hy, Dt_cast] at key
  exact key.trans (Dset_of_mem σ hc).symm

/-- **`B'` of the setting is the linearising transformation of `C`** (Core,
`eq:fluctuation-coordinates`), on the restriction to `𝖻'^*`, for `‖C X‖_∞` at most both numbers
`a_7`. -/
theorem cast_Bprime_eq_unitLinearising {X : Form1 N (nn (hS S) S.mT S.k n)}
    (hX : ‖σ.Cmap X‖ ≤ a7 (hS S) rM) (hX' : ‖σ.Cmap X‖ ≤ unitFixedRadius r S.L) :
    Form1.cast e (Bprime σ X) = unitLinearising r S.L V sets.coarse
      (unitProj r S.L V sets.coarse (Form1.cast e (σ.restrictStar X))) := by
  have hloops := fun c hc ↦ H.avgLoopsLtAt (c := c) hr hV hc
  have hD := fun c hc ↦ H.unitD_apply_eq_Dset hn hr hV hrM hX hX' (c := c) hc
  rw [← H.cast_Cmap hn hr hV]
  obtain ⟨hcs, -, rfl⟩ := H
  subst em
  rw [Bprime, ← Form1.castₗ_apply, map_sub, Form1.castₗ_apply, Form1.castₗ_apply,
    cast_hmap_eq_unitH e hn σ hloops, unitLinearising_apply,
    show σ.cset = sets.coarse from Finset.ext hcs]
  exact congrArg (_ - ·) (unitH_congr fun c hc ↦ (hD c ((hcs c).2 hc)).symm)

variable {hG : G.LieInput}

/-- **`B'` of the setting is our `linearisedForm`** (Core, `eq:fluctuation-coordinates`): for a
function `B` on `𝖻'^*` with values in `𝔤`, `X` the form of upstream's lattice equal to `B` on
`𝖻'^*` and to zero elsewhere, and `‖C X‖_∞` at most both numbers `a_7`, upstream's `Bprime σ X`,
read on the unit lattice, is `B'_W(B)`. -/
theorem cast_Bprime_eq_linearisedForm {X : Form1 N (nn (hS S) S.mT S.k n)}
    {B : sets.starBonds → LieSpace hG} (hXB : Form1.cast e X = lieForm hG sets.starBonds B)
    (hX : ‖σ.Cmap X‖ ≤ a7 (hS S) rM) (hX' : ‖σ.Cmap X‖ ≤ unitFixedRadius r S.L) :
    Form1.cast e (Bprime σ X) = linearisedForm hG r S.L sets V B := by
  rw [H.cast_Bprime_eq_unitLinearising hn hr hV hrM hX hX', H.restrictStar_eq_self hn hXB, hXB,
    linearisedForm]

end Form

section Field

variable [NeZero N] {rM r : ℝ} {σ : CoordSetting G (r0 (hS S) rM) (hS S) S.mT S.k n}
  {em : nn (hS S) S.mT S.k (n + 1) = m} {e : nn (hS S) S.mT S.k n = S.L * m}
  {sets : CoordinateSets S.L m} {F : Config N (S.L * m)} {hG : G.LieInput}

/-- **Our coordinates completed by the reference field are upstream's `Ψ`** (Core,
`eq:fluctuation-coordinates`): at a reference gauge field `V`, for `B` and `X` as in
`cast_Bprime_eq_linearisedForm`, the gauge field `e^{iB'_W(B)} V` on `𝖻'`, completed by `V`, is
upstream's `Psi σ X = e^{iB'(X)} V^ref`, read on the unit lattice. -/
theorem toConfig_glue_fluctCoord {V : GField G (S.L * m)} (H : σ.CastsTo em e sets V.toConfig)
    (hn : n < S.k) (hr : G.IsLogRadius r) (hV : IsCoordinateSetting G r sets F V.toConfig)
    (hrM : 0 < rM) {X : Form1 N (nn (hS S) S.mT S.k n)} {B : sets.starBonds → LieSpace hG}
    (hXB : Form1.cast e X = lieForm hG sets.starBonds B)
    (hX : ‖σ.Cmap X‖ ≤ a7 (hS S) rM) (hX' : ‖σ.Cmap X‖ ≤ unitFixedRadius r S.L) :
    (GField.glue sets.fine (fluctCoord hG r S.L sets V B) V).toConfig = (Psi σ X).cast e := by
  have hm : 2 ≤ m := em ▸ two_le_nn (hS S) S.mT S.k (n + 1)
  have hC : ‖unitProj r S.L V.toConfig sets.coarse (lieForm hG sets.starBonds B)‖ ≤
      unitFixedRadius r S.L := by
    rwa [← H.cast_Cmap_eq_unitProj_lieForm hn hr hV hXB, Form1.norm_cast]
  rw [GField.glue_fluctCoord, GField.toConfig_move,
    (IsRealCoordinateSetting.of_gField hV).lieForm_linearisedField hr S.L_odd hm hC,
    ← H.cast_Bprime_eq_linearisedForm hn hr hV hrM hXB hX hX', Psi, AverageHolo.moveC_cast,
    H.cast_Vref]

end Field

end CoordSetting.CastsTo

end RetainedUnit

/-! ### The step of a sequence of domains -/

namespace WilsonLoop

open RetainedUnit

/-- A real multiple of a form of functions with values in `𝔤` is the form of the multiple, along an
identification of the lattices. -/
theorem cast_ofReal_smul_eq_lieForm {G : GaugeGroup N} {hG : G.LieInput} {n n' : ℕ} (e : n = n')
    {T : Finset (Fin 4 × Site n')} {X : Form1 N n} {B : T → LieSpace hG}
    (h : Form1.cast e X = lieForm hG T B) (g : ℝ) :
    Form1.cast e ((g : ℂ) • X) = lieForm hG T (g • B) := by
  rw [← Form1.castₗ_apply, map_smul, Form1.castₗ_apply, h, map_smul, Complex.coe_smul]

/-- **The bound of `C` at a small fluctuation** (Core, the proof of `thm:fluctuation-coordinates`):
for a setting `σ` of upstream of the radius `r_0(r_M)`, a function `B` on a set of bonds with values
in `𝔤` and `g ‖B(b)‖ ≤ t`, and the form `X` of upstream's lattice equal to `B` on these bonds and to
zero elsewhere, `‖C (gX)‖_∞ ≤ (1 + 2L³C_ul(r_M)) t`.  With `t` small against the two numbers `a_7`
this gives the smallness which the statements of this file assume at `gX`. -/
theorem norm_Cmap_ofReal_smul_le [NeZero N] {G : GaugeGroup N} {hG : G.LieInput} {S : SeqDom}
    {n n' : ℕ} [NeZero n'] {rM : ℝ} (σ : CoordSetting G (r0 (hS S) rM) (hS S) S.mT S.k n)
    (hn : n < S.k) (hrM : 0 < rM) (e : nn (hS S) S.mT S.k n = n') {T : Finset (Fin 4 × Site n')}
    {X : Form1 N (nn (hS S) S.mT S.k n)} {B : T → LieSpace hG}
    (hXB : Form1.cast e X = lieForm hG T B) {g t : ℝ} (hg : 0 ≤ g) (ht : 0 ≤ t)
    (hB : B ∈ fluctDomain hG g t) :
    ‖σ.Cmap ((g : ℂ) • X)‖ ≤ (1 + 2 * Lr (hS S) ^ 3 * Cul (hS S) rM) * t := by
  have hL := Lr_pos (hS S)
  have hCul : 0 ≤ Cul (hS S) rM := by unfold Cul; positivity
  refine (norm_Cmap_le σ (SFBounds.one_le_hS S S.three_le_L) S.one_le_mT hn hrM _).trans
    (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rw [← Form1.norm_cast e, cast_ofReal_smul_eq_lieForm e hXB]
  exact norm_lieForm_smul_le_of_mem_fluctDomain hg ht hB

namespace DomainSeq

variable {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} (D : DomainSeq S e he R) [NeZero R]
  {G : GaugeGroup N}

/-- **Upstream's settings of a step are settings of our sets of the step** (Core,
`def:step-setting`(i), (ii)): a coordinate setting of `D.toSeqDom` whose coarse and fine bonds are
`𝖼(𝒪)` and `𝖻(𝒪)`, read on the unit lattice of `T^{(n+1)}`, has the sets
`D.stepCoordinateSets`. -/
theorem castsTo_stepCoordinateSets {n : ℕ} (hn : n + 1 ≤ S.k) {r₀ : ℝ}
    {σ : CoordSetting G r₀ (hS D.toSeqDom) D.toSeqDom.mT D.toSeqDom.k n}
    (hc : ∀ c, c ∈ σ.cset ↔ c ∈ cO D.toSeqDom n) (hb : ∀ b, b ∈ σ.bset ↔ b ∈ bO D.toSeqDom n)
    {V : Config N (S.L * S.cellNum (n + 1))}
    (hV : σ.Vref.cast (D.nn_toSeqDom_eq_L_mul_cellNum hn) = V) :
    σ.CastsTo (D.cellNum_eq_nn hn).symm (D.nn_toSeqDom_eq_L_mul_cellNum hn)
      (D.stepCoordinateSets n hn) V where
  mem_cset_iff c := (hc c).trans
    ((D.mem_coarse_cast_stepCoordinateSets hn).symm.trans CoordinateSets.mem_coarse_cast)
  mem_bset_iff b := (hb b).trans (D.cast_mem_fine_stepCoordinateSets_iff hn b).symm
  cast_Vref := hV

variable [NeZero N] [CompactSpace G.carrier] {r : ℝ} (hr : G.IsLogRadius r)
include hr

variable {D} in
omit [NeZero R] in
/-- **Upstream's average `V^{(n)}` is `M^n(U)` on the whole torus** (Core, `def:average`,
`lem:average-domain`(i), `prop:regular-averages`(ii)): if `Ω_n` is the torus and the plaquettes of
the gauge field `U` are at most `α (a₀/a_n)²`, `0 ≤ α ≤ c₂`, then the holomorphic average
`averaged` of `U` of the order `n` is the average `M^n(U)` of the Core.  On the blocks of a step of
any sequence this is `DomainSeq.Mpow_eq_averaged_of_inBc`. -/
theorem HasSmallPlaquettes.averaged_eq_toConfig_fieldAverage [NeZero R] {n : ℕ}
    (hn : n + 1 ≤ S.k) {U : GField G S.size} {α : ℝ} (hU : D.HasSmallPlaquettes n U α)
    (hα : 0 ≤ α) (hc : α ≤ regAvgSmallConst G r S.L) (hΩ : D.Ω n = Finset.univ) :
    averaged D.toSeqDom (U.toConfig.cast D.size_eq_N0) n =
      (fieldAverage S hr n (by omega) U).toConfig.cast (D.cellNum_eq_nn (by omega)) := by
  have hX := hU.agreeCone_centresIn (J := n + 1) hr hα hc hn CubeGrid.isUnion_univ hΩ.ge
  have hM := toConfig_fieldAverage_cast hr S (by omega : n ≤ S.k) U
  rw [GField.toConfig_cast, GField.toConfig_cast] at hM
  refine Eq.trans ?_ hM.symm
  funext μ z
  obtain ⟨y, rfl⟩ := Site.cast_surjective (Scales.cellNum_eq_nn (by omega : n ≤ S.k)) z
  exact (hX.Mpow_eq n n.lt_succ_self _ ((Scales.cast_mem_bondsIn_centresIn_iff (by omega)).2
    ⟨Finset.mem_univ _, Finset.mem_univ _⟩)).symm

end DomainSeq

/-! ### The step on the torus -/

section Torus

variable [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} {hr : G.IsLogRadius r}
  {hG : G.LieInput}

/-- **Upstream's sequence of the step `n → n + 1` on the torus**: that of the torus sequence of the
order `n + 1` (`DomainSeq.torus`), whose sets of the coordinates are `torusStepSets`. -/
abbrev torusStepSeqDom (S : Scales) (e : ℕ) (he : e ≤ S.mT) (R : ℕ) [NeZero R] (n : ℕ)
    (hn : n + 1 ≤ S.k) : SeqDom :=
  (DomainSeq.torus S e he R (n + 1) hn).toSeqDom

section Setting

variable (hG) in
/-- **Upstream's settings of the step at the regular configurations of a level have our reference
field** (Core, `def:step-setting`(iii), `prop:unit-linearising`(iv), `lem:average-domain`(i)): there
is a number `β > 0`, depending on `L`, `G` and `r` only, such that for every torus with the scale
factor `L` and `2L ≤ RM`, and every regular configuration `U` of the level `n + 1` with a constant
`0 ≤ α ≤ β`, the reference field `V^{(n)} = M^n(U)` of our step at `M^{n+1} U` is a setting of the
coordinates, and every coordinate setting of upstream with the bonds `𝖼(𝒪)` and `𝖻(𝒪)` and
upstream's holomorphic average `V^{(n)}` of `U` as its reference configuration has the sets
`torusStepSets` and this reference field.  Upstream's step (`FluctStep.dens_eq`) is given with such
a setting. -/
theorem exists_castsTo_torusReference (hr : G.IsLogRadius r) (L : ℕ) :
    ∃ β > (0 : ℝ), ∀ {S : Scales}, S.L = L → ∀ {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R],
      2 * S.L ≤ R * S.L ^ e → ∀ {a₀v a₁v α : ℝ}, 0 ≤ α → α ≤ β →
      ∀ {n : ℕ} (hn : n + 1 ≤ S.k), ∀ U ∈ torusRegularLevel hr hG S e he R a₀v a₁v α (n + 1) hn,
      IsCoordinateSetting G r (torusStepSets S e he R n hn)
          (torusReference hr hG S e he R a₀v a₁v n hn (fieldAverage S hr (n + 1) hn U)).toConfig
          (torusReference hr hG S e he R a₀v a₁v n hn
            (fieldAverage S hr (n + 1) hn U)).toConfig ∧
        ∀ {r₀ : ℝ} {σ : CoordSetting G r₀ (hS (torusStepSeqDom S e he R n hn))
            (torusStepSeqDom S e he R n hn).mT (torusStepSeqDom S e he R n hn).k n},
          (∀ c, c ∈ σ.cset ↔ c ∈ cO (torusStepSeqDom S e he R n hn) n) →
          (∀ b, b ∈ σ.bset ↔ b ∈ bO (torusStepSeqDom S e he R n hn) n) →
          σ.Vref = averaged (torusStepSeqDom S e he R n hn)
            (U.toConfig.cast (DomainSeq.torus S e he R (n + 1) hn).size_eq_N0) n →
          σ.CastsTo ((DomainSeq.torus S e he R (n + 1) hn).cellNum_eq_nn hn).symm
            ((DomainSeq.torus S e he R (n + 1) hn).nn_toSeqDom_eq_L_mul_cellNum hn)
            (torusStepSets S e he R n hn)
            (torusReference hr hG S e he R a₀v a₁v n hn
              (fieldAverage S hr (n + 1) hn U)).toConfig := by
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · exact ⟨1, one_pos, fun {S} hS ↦ absurd hS S.L_pos.ne'⟩
  obtain ⟨β, hβ, h⟩ := exists_isCoordinateSetting_torusReference hG hr L
  refine ⟨min β (regAvgSmallConst G r L), lt_min hβ (regAvgSmallConst_pos G hr.pos hL),
    fun {S} hS e he R _ hRM a₀v a₁v α hα hαβ n hn U hU ↦
      ⟨h hS hRM hα (hαβ.trans (min_le_left _ _)) hn U hU, fun {r₀ σ} hc hb hVref ↦ ?_⟩⟩
  subst hS
  refine (DomainSeq.torus S e he R (n + 1) hn).castsTo_stepCoordinateSets hn hc hb ?_
  have hsmall := DomainSeq.HasSmallPlaquettes.of_restrict_mem_regularFields_univ hG hα hU.2
    (by omega : n ≤ S.k)
  rw [hVref, hsmall.averaged_eq_toConfig_fieldAverage hr hn hα (hαβ.trans (min_le_right _ _))
    (DomainSeq.torus_Ω_of_le n.le_succ), torusReference_fieldAverage hn hU.1, GField.toConfig_cast,
    Config.cast_cast]

end Setting

section Moved

variable {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R] {a₀v a₁v : ℝ} {n : ℕ}
  {hn : n + 1 ≤ S.k} {rM : ℝ}
  {σ : CoordSetting G (r0 (hS (torusStepSeqDom S e he R n hn)) rM)
    (hS (torusStepSeqDom S e he R n hn)) (torusStepSeqDom S e he R n hn).mT
    (torusStepSeqDom S e he R n hn).k n}
  {W : GField G (S.cellNum (n + 1))}
  (H : σ.CastsTo ((DomainSeq.torus S e he R (n + 1) hn).cellNum_eq_nn hn).symm
    ((DomainSeq.torus S e he R (n + 1) hn).nn_toSeqDom_eq_L_mul_cellNum hn)
    (torusStepSets S e he R n hn) (torusReference hr hG S e he R a₀v a₁v n hn W).toConfig)
  {F : Config N (S.L * S.cellNum (n + 1))}
  (hV : IsCoordinateSetting G r (torusStepSets S e he R n hn) F
    (torusReference hr hG S e he R a₀v a₁v n hn W).toConfig)
  (hrM : 0 < rM)
  {X : Form1 N (nn (hS (torusStepSeqDom S e he R n hn)) (torusStepSeqDom S e he R n hn).mT
    (torusStepSeqDom S e he R n hn).k n)} {A : TorusFluct hG S e he R n hn}
  (hXA : Form1.cast ((DomainSeq.torus S e he R (n + 1) hn).nn_toSeqDom_eq_L_mul_cellNum hn) X =
    lieForm hG (torusStepSets S e he R n hn).starBonds A) {g : ℝ}
  (hX : ‖σ.Cmap ((g : ℂ) • X)‖ ≤ a7 (hS (torusStepSeqDom S e he R n hn)) rM)
  (hX' : ‖σ.Cmap ((g : ℂ) • X)‖ ≤ unitFixedRadius r S.L)
include H hV hrM hXA hX hX'

/-- **The field of a fluctuation of the step on the torus is upstream's `Ψ`** (Core,
`eq:fluctuation-coordinates`, `def:step-setting`(iii)): for a setting `σ` with the sets of the step
and the reference field `V^{(n)}` of the field `W` (`exists_castsTo_torusReference`), for a
fluctuation `A` and the form `X` of upstream's lattice equal to `A` on `𝖻^*` and to zero elsewhere,
and for `‖C (gX)‖_∞` at most both numbers `a_7`, the field `torusMovedField g W A`, read on
upstream's `T^{(n)}`, is `Psi σ (g X)`. -/
theorem toConfig_torusMovedField_cast_eq_Psi :
    (torusMovedField hr hG S e he R a₀v a₁v n hn g W A).toConfig.cast
        ((DomainSeq.torus S e he R (n + 1) hn).cellNum_eq_nn (by omega)) =
      Psi σ ((g : ℂ) • X) := by
  have h := H.toConfig_glue_fluctCoord hn hr hV hrM (cast_ofReal_smul_eq_lieForm _ hXA g) hX hX'
  rw [torusMovedField, GField.toConfig_cast, Config.cast_cast]
  exact (congrArg _ h).trans (Config.cast_cast _ _ _)

/-- **Upstream's moved data of the step on the torus are the data of our moved field** (Core,
`def:step-setting`(iii), `eq:fluctuation-coordinates`): if in addition the reference configuration
of `σ` is upstream's average `V^{(n)}` of `U'`, the data `movedData` at the form `Bprime σ (g X)`,
at which upstream's step takes the minimal field of the order `n` (`FluctStep.dens_eq`), are the
data of the old sequence with `torusMovedField g W A` at the scale `n`. -/
theorem movedData_Bprime_eq_oldData_torusMovedField
    {U' : Config N (SequenceAverages.N0 (torusStepSeqDom S e he R n hn))}
    (hU' : σ.Vref = averaged (torusStepSeqDom S e he R n hn) U' n) :
    movedData (torusStepSeqDom S e he R n hn) n U' (Bprime σ ((g : ℂ) • X)) =
      oldData (torusStepSeqDom S e he R n hn) n (layerData (torusStepSeqDom S e he R n hn) U')
        ((torusMovedField hr hG S e he R a₀v a₁v n hn g W A).toConfig.cast
          ((DomainSeq.torus S e he R (n + 1) hn).cellNum_eq_nn (by omega))) := by
  rw [toConfig_torusMovedField_cast_eq_Psi H hV hrM hXA hX hX', movedData, ← hU', Psi]

end Moved

end Torus

end WilsonLoop

end CoreLean
