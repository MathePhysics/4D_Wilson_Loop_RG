module

public import CoreLean.WilsonLoop.Core.LinearisedFormBridge
public import CoreLean.WilsonLoop.Core.StepActionChange

/-!
# Upstream's moved field of a step on the blocks where the reference fields agree

The coordinates of the fluctuation of a step of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`,
`eq:fluctuation-coordinates`) are the form `B'_W(B̃) = C_W B̃ - h_W D̃_W(C_W B̃)` and the field
`e^{iB'_W(B̃)} V^ref_W`.  `Core/LinearisedFormBridge.lean` identifies them with upstream's
`RetainedUnit.Bprime σ` and `RetainedUnit.Psi σ` at a coordinate setting `σ` whose reference
configuration *is* ours (`CoordSetting.CastsTo`).  At the background of a step of a general sequence
upstream's setting has the reference configuration `σ.Vref = M^n(U_{n+1})` with upstream's
holomorphic averages, which agree with the Core's only on the blocks which the coordinates and the
gauge fixing read (`CoordSetting.IsUnitFormSetting`): the blocks `B¹(c)` of the coarse bonds and
the blocks `B(L y)`, `y ∈ Γ_{n+1}`.

This file shows that this is enough: `B'` reads the reference configuration on the blocks `B¹(c)`
only, so that the two forms `B'` agree everywhere, and the two moved fields agree on every bond at
which the two reference configurations do, in particular on the blocks `B(L y)` of the points of
`Γ_{n+1}`, where the gauge fixing of the step reads the moved field.

## Main statements

* `CoreLean.WilsonLoop.IsCoordinateSetting.congr_config`,
  `CoreLean.WilsonLoop.unitLinearising_congr_config`,
  `CoreLean.WilsonLoop.linearisedForm_congr_config`: a setting of the coordinates and the form
  `B'_W` read the reference configuration on the blocks `B¹(c)`, `c ∈ 𝖼'`, only.
* `CoreLean.RetainedUnit.CoordSetting.cast_Bprime_eq_linearisedForm_of_eqOn`: upstream's
  `Bprime σ X`, read on the unit lattice, is our `B'_W(B)` at every reference configuration `W`
  which agrees with `σ.Vref` on the blocks `B¹(c)` of the coarse bonds of `σ`.
* `CoreLean.RetainedUnit.CoordSetting.cast_toConfig_glue_fluctCoord_apply_eq_Psi`: our moved field
  is upstream's `Psi σ X` at every bond at which `W` and `σ.Vref` agree.
* `CoreLean.WilsonLoop.DomainSeq.toConfig_stepReference`,
  `CoreLean.WilsonLoop.DomainSeq.cast_toConfig_evaluationField`: the field `V^{(n)}` of a step,
  read on the unit lattice of `T^{(n+1)}` or on upstream's lattice `T^{(n)}`, is the average
  `M^n(U_{n+1})` with the logarithm on the ball.
* `CoreLean.WilsonLoop.DomainSeq.IsStepCoordinateSetting.cast_Bprime_eq_linearisedForm`,
  `CoreLean.WilsonLoop.DomainSeq.IsStepCoordinateSetting.stepMovedField_cast_apply_eq_Psi`: at the
  background of a step of any sequence of domains and a setting `σ` of upstream which is a
  coordinate setting of the data of the step, `B'` is upstream's, and the moved field
  `e^{iB'(gA)} V^{(n)}` of the step (`DomainSeq.stepMovedField`) is upstream's `Psi σ (gX)` on the
  blocks `B(L y)`, `y ∈ Γ_{n+1}`.

## Implementation notes

* **The general form.**  The statements of `Core/LinearisedFormBridge.lean` at `CastsTo` are the
  case where the two configurations agree everywhere; the present ones reduce to them at the
  setting `σ` and its own reference configuration (`CastsTo` with `σ.Vref`), through the locality
  of the setting and of `B'` in the reference configuration.
* **The lattices.**  As for `CastsTo`, the identifications `nn_{n+1} = m` and `nn_n = L m` are
  arguments, the agreement being stated on upstream's lattice `T^{(n)}` with upstream's blocks
  `InBc` and `Bm`.

## References

* Core, `eq:fluctuation-coordinates`, `def:coordinate-setting`, `def:unit-average`,
  `prop:unit-linearising`(ii), `def:step-setting`(iii), `eq:gauge-fixing-function`,
  `lem:remainder-local` (the proof, "The gauge fixing and the Jacobian").
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

variable {N : ℕ}

open Lattices SequenceIndex SequenceAverages MultiscaleAverages RetainedGauge GaugeGroup

/-! ### The locality of a setting and of `B'` in the reference configuration -/

namespace WilsonLoop

section Locality

variable {G : GaugeGroup N} {m : ℕ} {r : ℝ} {L : ℕ} [NeZero (L * m)] {S : CoordinateSets L m}
  {V V' : Config N (L * m)}

/-- **A setting of the coordinates reads the reference configuration on the blocks `B¹(c)`,
`c ∈ 𝖼'`, only** (Core, `def:coordinate-setting`): the bonds `𝖿'` of the fixed field lie in these
blocks, and the hypothesis of `lem:unit-average-bond` at `c` reads the configuration on `B¹(c)`
(`IsNearTrivialWith.congr_config`). -/
theorem IsCoordinateSetting.congr_config {F : Config N (L * m)}
    (h : IsCoordinateSetting G r S F V)
    (hV : ∀ c ∈ S.coarse, ∀ σ w, blockPair L c.1 c.2 w → blockPair L c.1 c.2 (w + unit _ σ) →
      V σ w = V' σ w) :
    IsCoordinateSetting G r S F V' where
  fixed_mem := h.fixed_mem
  eq_fixed b hb := by
    obtain ⟨-, c, hc, hbc⟩ := id hb
    exact (hV c hc b.1 b.2 hbc.1 hbc.2).symm.trans (h.eq_fixed b hb)
  near c hc := by
    obtain ⟨u, A, H⟩ := h.near c hc
    exact ⟨u, A, H.congr_config fun σ w hw hw' ↦ (hV c hc σ w hw hw').symm⟩

variable (hL : Odd L) (hm : 2 ≤ m) {cs : Finset (Fin 4 × Site m)}
  (hV : ∀ c ∈ cs, ∀ σ w, blockPair L c.1 c.2 w → blockPair L c.1 c.2 (w + unit _ σ) →
    V σ w = V' σ w)
include hL hm hV

/-- **The linearising transformation reads the configuration on the blocks `B¹(c)`, `c ∈ cs`,
only** (Core, `prop:unit-linearising`(ii)): `h` and `D̃(B)(c)` do (`unitH_congr_config`,
`unitD_apply_congr_config`). -/
theorem unitLinearising_congr_config (B : Form1 N (L * m)) :
    unitLinearising r L V cs B = unitLinearising r L V' cs B := by
  rw [unitLinearising_apply, unitLinearising_apply, unitH_congr_config hL hm hV]
  exact congrArg (B - ·) (unitH_congr fun c hc ↦ unitD_apply_congr_config hL hm (hV c hc) B)

omit hV in
/-- **`B'_W(B̃)` reads the reference configuration on the blocks `B¹(c)`, `c ∈ 𝖼'`, only** (Core,
`eq:fluctuation-coordinates`, `def:unit-average`(iii), `prop:unit-linearising`(ii)): so do `C_W`
(`unitProj_congr_config`) and the linearising transformation (`unitLinearising_congr_config`). -/
theorem linearisedForm_congr_config {hG : G.LieInput}
    (hV : ∀ c ∈ S.coarse, ∀ σ w, blockPair L c.1 c.2 w → blockPair L c.1 c.2 (w + unit _ σ) →
      V σ w = V' σ w)
    (B : S.starBonds → LieSpace hG) :
    linearisedForm hG r L S V B = linearisedForm hG r L S V' B := by
  rw [linearisedForm, linearisedForm, unitProj_congr_config hL hm hV,
    unitLinearising_congr_config hL hm hV]

end Locality

end WilsonLoop

/-! ### Upstream's `B'` and `Ψ` where the reference configurations agree -/

namespace RetainedUnit.CoordSetting

open WilsonLoop

variable [NeZero N] {G : GaugeGroup N} {S : SeqDom} {n m : ℕ} [NeZero (S.L * m)] {rM r : ℝ}
  {σ : CoordSetting G (r0 (hS S) rM) (hS S) S.mT S.k n} {em : nn (hS S) S.mT S.k (n + 1) = m}
  {e : nn (hS S) S.mT S.k n = S.L * m} {sets : CoordinateSets S.L m}
  {W : Config N (nn (hS S) S.mT S.k n)} {F : Config N (S.L * m)} {hG : G.LieInput}
  {X : Form1 N (nn (hS S) S.mT S.k n)} {B : sets.starBonds → LieSpace hG}

omit [NeZero N] in
variable (e) in
/-- **Agreement on upstream's blocks `B¹(c)` of the coarse bonds is agreement on our blocks**: if
the coarse bonds of `σ`, read on the unit lattice, are those of `sets`, and `σ.Vref` agrees with `W`
on the blocks `B¹(c)` of the coarse bonds of `σ`, the two configurations, read on the unit lattice,
agree on the bonds of the two blocks of every `c ∈ 𝖼'` (`cast_apply_eq_of_inBc_cm`). -/
theorem cast_Vref_apply_eq_of_eqOn (hc : ∀ c, c ∈ σ.cset ↔ (c.1, c.2.cast em) ∈ sets.coarse)
    (hW : ∀ c ∈ σ.cset, ∀ b ∈ Form1.bondsIn (InBc (cm (hS S) S.mT S.k n c) (hS S) c.1),
      σ.Vref b.1 b.2 = W b.1 b.2)
    (hn : n < S.k) : ∀ c ∈ sets.coarse, ∀ ν w, blockPair S.L c.1 c.2 w →
      blockPair S.L c.1 c.2 (w + unit _ ν) → σ.Vref.cast e ν w = W.cast e ν w := by
  subst em
  exact fun c hc' ↦ cast_apply_eq_of_inBc_cm e hn (hW c ((hc c).2 (by simpa using hc')))

variable (hc : ∀ c, c ∈ σ.cset ↔ (c.1, c.2.cast em) ∈ sets.coarse)
  (hb : ∀ b, b ∈ σ.bset ↔ (b.1, b.2.cast e) ∈ sets.fine)
  (hW : ∀ c ∈ σ.cset, ∀ b ∈ Form1.bondsIn (InBc (cm (hS S) S.mT S.k n c) (hS S) c.1),
    σ.Vref b.1 b.2 = W b.1 b.2)
  (hn : n < S.k) (hr : G.IsLogRadius r) (hV : IsCoordinateSetting G r sets F (W.cast e))
  (hrM : 0 < rM) (hXB : Form1.cast e X = lieForm hG sets.starBonds B)
  (hX : ‖σ.Cmap X‖ ≤ a7 (hS S) rM) (hX' : ‖σ.Cmap X‖ ≤ unitFixedRadius r S.L)
include hc hb hW hn hr hV hrM hXB hX hX'

/-- **Upstream's `B'` is ours at every reference configuration which agrees with `σ.Vref` on the
blocks of the coarse bonds** (Core, `eq:fluctuation-coordinates`, `prop:unit-linearising`(ii)): let
the coarse and fine bonds of `σ`, read on the unit lattice, be those of `sets`, and let the
configuration `W` of upstream's `T^{(n)}` agree with `σ.Vref` on the blocks `B¹(c)` of the coarse
bonds `c` of `σ` and form, read on the unit lattice, a setting of the coordinates.  For a function
`B` on `𝖻'^*` with values in `𝔤`, the form `X` of upstream's lattice equal to `B` on `𝖻'^*` and to
zero elsewhere, and `‖C X‖_∞` at most both numbers `a_7`, upstream's `Bprime σ X`, read on the unit
lattice, is `B'_W(B)`.  This is `CastsTo.cast_Bprime_eq_linearisedForm` at `σ.Vref`, which `B'`
reads on these blocks only (`linearisedForm_congr_config`). -/
theorem cast_Bprime_eq_linearisedForm_of_eqOn :
    Form1.cast e (Bprime σ X) = linearisedForm hG r S.L sets (W.cast e) B := by
  have hm : 2 ≤ m := em ▸ two_le_nn (hS S) S.mT S.k (n + 1)
  have hagree := cast_Vref_apply_eq_of_eqOn e hc hW hn
  have H : σ.CastsTo em e sets (σ.Vref.cast e) := ⟨hc, hb, rfl⟩
  rw [H.cast_Bprime_eq_linearisedForm hn hr
    (hV.congr_config fun c hc σ w hw hw' ↦ (hagree c hc σ w hw hw').symm) hrM hXB hX hX']
  exact linearisedForm_congr_config S.L_odd hm hagree B

/-- **Our moved field is upstream's `Ψ` at every bond at which the reference configurations agree**
(Core, `eq:fluctuation-coordinates`): under the hypotheses of
`cast_Bprime_eq_linearisedForm_of_eqOn`, for a reference gauge field `V` equal to `W` read on the
unit lattice, the gauge field `e^{iB'_V(B)} V` on `𝖻'`, completed by `V` and read on upstream's
lattice, is upstream's `Psi σ X = e^{iB'(X)} σ.Vref` at every bond at which `σ.Vref` is `W`.  The
two moves are by the same form (`cast_Bprime_eq_linearisedForm_of_eqOn`). -/
theorem cast_toConfig_glue_fluctCoord_apply_eq_Psi {V : GField G (S.L * m)}
    (hVW : V.toConfig = W.cast e) {μ : Fin 4} {x : Site (nn (hS S) S.mT S.k n)}
    (hμx : σ.Vref μ x = W μ x) :
    (GField.glue sets.fine (fluctCoord hG r S.L sets V B) V).toConfig.cast e.symm μ x =
      Psi σ X μ x := by
  have hm : 2 ≤ m := em ▸ two_le_nn (hS S) S.mT S.k (n + 1)
  have hagree := cast_Vref_apply_eq_of_eqOn e hc hW hn
  have H : σ.CastsTo em e sets (σ.Vref.cast e) := ⟨hc, hb, rfl⟩
  have hC : ‖unitProj r S.L V.toConfig sets.coarse (lieForm hG sets.starBonds B)‖ ≤
      unitFixedRadius r S.L := by
    rwa [hVW, ← unitProj_congr_config S.L_odd hm hagree,
      ← H.cast_Cmap_eq_unitProj_lieForm hn hr
        (hV.congr_config fun c hc σ w hw hw' ↦ (hagree c hc σ w hw hw').symm) hXB,
      Form1.norm_cast]
  rw [GField.glue_fluctCoord, GField.toConfig_move,
    (IsRealCoordinateSetting.of_gField (hVW ▸ hV)).lieForm_linearisedField hr S.L_odd hm hC, hVW,
    ← cast_Bprime_eq_linearisedForm_of_eqOn hc hb hW hn hr hV hrM hXB hX hX',
    ← AverageHolo.moveC_cast, Config.cast_cast, Config.cast_rfl]
  simp only [Psi, AverageHolo.moveC, hμx]

end RetainedUnit.CoordSetting

/-! ### The step of a sequence of domains -/

namespace WilsonLoop.DomainSeq

open RetainedUnit

variable [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} {hr : G.IsLogRadius r}
  {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} {D : DomainSeq S e he R} [NeZero R]
  {hG : G.LieInput} {𝔱 : TransportRule G S} {a₀v a₁v : ℝ} {n : ℕ} {hn : n + 1 ≤ S.k}
  {V : Data G S}

variable (hr D hG 𝔱 a₀v a₁v hn V) in
omit [NeZero N] in
/-- **The field `V^{(n)}` of a step is the Core's average `M^n(U_{n+1})` read on the unit lattice**
(Core, `def:step-setting`(iii), `eq:evaluation-field`): the reference field of the coordinates of
the step (`stepReference`) is the iterated average with the logarithm on the ball (`Mpow` with
`Average.InBall r` and `Average.logU`) of the background `U_{n+1}`, read on the unit lattice of
`T^{(n+1)}` along `nn_n = L · cellNum (n + 1)` (`config_stepData_stepBackground`). -/
theorem toConfig_stepReference :
    (D.stepReference hr hG 𝔱 a₀v a₁v n hn V).toConfig =
      (Mpow (hS D.toSeqDom) D.toSeqDom.mT D.toSeqDom.k (Average.InBall r) Average.logU
        ((D.stepBackground hr hG 𝔱 a₀v a₁v V).cast (D.size_eq_N0_oldSeq n)) n).cast
        (D.nn_toSeqDom_eq_L_mul_cellNum hn) :=
  (D.config_stepData_stepBackground hr hG 𝔱 a₀v a₁v n hn V 0).symm

variable (hr D hG 𝔱 a₀v a₁v hn V) in
omit [NeZero N] in
/-- **`V^{(n)}` of a step on upstream's lattice** (Core, `def:step-setting`(iii),
`eq:evaluation-field`): the field `V^{(n)}` of a step, read on upstream's lattice `T^{(n)}`, is the
iterated average `M^n(U_{n+1})` with the logarithm on the ball (`toConfig_stepReference`). -/
theorem cast_toConfig_evaluationField :
    (evaluationField hr D Finset.univ hG 𝔱 a₀v a₁v n hn V).toConfig.cast
        (D.cellNum_eq_nn (by omega)) =
      Mpow (hS D.toSeqDom) D.toSeqDom.mT D.toSeqDom.k (Average.InBall r) Average.logU
        ((D.stepBackground hr hG 𝔱 a₀v a₁v V).cast (D.size_eq_N0_oldSeq n)) n := by
  have h := congrArg (Config.cast (D.nn_toSeqDom_eq_L_mul_cellNum hn).symm)
    (D.toConfig_stepReference hr hG 𝔱 a₀v a₁v hn V)
  rwa [stepReference, GField.toConfig_cast, Config.cast_cast, Config.cast_cast, Config.cast_rfl]
    at h

variable {rM : ℝ}
  {σ : CoordSetting G (r0 (hS D.toSeqDom) rM) (hS D.toSeqDom) D.toSeqDom.mT D.toSeqDom.k n}
  {X : Form1 N (nn (hS D.toSeqDom) D.toSeqDom.mT D.toSeqDom.k n)} {A : D.StepFluct hG n hn}

/-- **Upstream's `B'` of a step is ours** (Core, `eq:fluctuation-coordinates`, `def:step-setting`,
`prop:unit-linearising`(ii)): at the background of a step whose field `V^{(n)}` is a setting of the
coordinates, let `σ` be a setting of upstream with the fine bonds `𝖻(𝒪)` which is a coordinate
setting of the data of the step at the background (`CoordSetting.IsUnitFormSetting`, given by
`IsStepSetting.isUnitFormSetting` for upstream's settings of the step).  For a fluctuation `A` and
the form `X` of upstream's lattice equal to `A` on `𝖻^*` and to zero elsewhere, with `‖C X‖_∞` at
most both numbers `a_7`, upstream's `Bprime σ X`, read on the unit lattice, is `B'_{V^{(n)}}(A)`
(`CoordSetting.cast_Bprime_eq_linearisedForm_of_eqOn`): `σ.Vref` is `V^{(n)}` on the blocks
`B¹(c)`, `c ∈ 𝖼(𝒪)`, which is all `B'` reads. -/
theorem IsStepCoordinateSetting.cast_Bprime_eq_linearisedForm
    (hcs : D.IsStepCoordinateSetting hr hG 𝔱 a₀v a₁v n hn V)
    (hσ : σ.IsUnitFormSetting hn r
      ((D.stepBackground hr hG 𝔱 a₀v a₁v V).cast (D.size_eq_N0_oldSeq n))
      ((D.stepCoordinateSets n hn).cast D.toSeqDom_L.symm (D.cellNum_eq_nn hn)))
    (hb : ∀ b, b ∈ σ.bset ↔ b ∈ bO D.toSeqDom n) (hrM : 0 < rM)
    (hXA : Form1.cast (D.nn_toSeqDom_eq_L_mul_cellNum hn) X =
      lieForm hG (D.stepCoordinateSets n hn).starBonds A)
    (hX : ‖σ.Cmap X‖ ≤ a7 (hS D.toSeqDom) rM) (hX' : ‖σ.Cmap X‖ ≤ unitFixedRadius r S.L) :
    Form1.cast (D.nn_toSeqDom_eq_L_mul_cellNum hn) (Bprime σ X) =
      linearisedForm hG r S.L (D.stepCoordinateSets n hn)
        (D.stepReference hr hG 𝔱 a₀v a₁v n hn V).toConfig A := by
  rw [D.toConfig_stepReference hr hG 𝔱 a₀v a₁v hn V]
  refine CoordSetting.cast_Bprime_eq_linearisedForm_of_eqOn (em := (D.cellNum_eq_nn hn).symm)
    (F := (D.stepReference hr hG 𝔱 a₀v a₁v n hn V).toConfig)
    (fun c ↦ by rw [hσ.cset_eq, CoordinateSets.mem_coarse_cast])
    (fun b ↦ (hb b).trans (D.cast_mem_fine_stepCoordinateSets_iff hn b).symm)
    hσ.Vref_eqOn_coarse hn hr ?_ hrM hXA hX hX'
  exact D.toConfig_stepReference hr hG 𝔱 a₀v a₁v hn V ▸ hcs.isCoordinateSetting

/-- **The moved field of a step is upstream's `Ψ` on the blocks of `Γ_{n+1}`** (Core,
`eq:fluctuation-coordinates`, `eq:gauge-fixing-function`, `def:step-setting`(iii)): under the
hypotheses of `IsStepCoordinateSetting.cast_Bprime_eq_linearisedForm` at the form `gX` of the
fluctuation `gA`, the field `e^{iB'(gA)} V^{(n)}` of the step (`stepMovedField`), read on upstream's
lattice `T^{(n)}`, is upstream's `Psi σ (gX) = e^{iB'(gX)} σ.Vref` on the bonds of the blocks
`B(L y)` of the points `y` of `Γ_{n+1}` (`CoordSetting.cast_toConfig_glue_fluctCoord_apply_eq_Psi`):
there `σ.Vref` is `V^{(n)}` (`CoordSetting.IsUnitFormSetting.Vref_eqOn_layer`).  These are the bonds
on which the gauge fixing `𝐆(Γ_{n+1}, ·)` reads the moved field. -/
theorem IsStepCoordinateSetting.stepMovedField_cast_apply_eq_Psi
    (hcs : D.IsStepCoordinateSetting hr hG 𝔱 a₀v a₁v n hn V)
    (hσ : σ.IsUnitFormSetting hn r
      ((D.stepBackground hr hG 𝔱 a₀v a₁v V).cast (D.size_eq_N0_oldSeq n))
      ((D.stepCoordinateSets n hn).cast D.toSeqDom_L.symm (D.cellNum_eq_nn hn)))
    (hb : ∀ b, b ∈ σ.bset ↔ b ∈ bO D.toSeqDom n) (hrM : 0 < rM)
    (hXA : Form1.cast (D.nn_toSeqDom_eq_L_mul_cellNum hn) X =
      lieForm hG (D.stepCoordinateSets n hn).starBonds A) {g : ℝ}
    (hX : ‖σ.Cmap ((g : ℂ) • X)‖ ≤ a7 (hS D.toSeqDom) rM)
    (hX' : ‖σ.Cmap ((g : ℂ) • X)‖ ≤ unitFixedRadius r S.L)
    {y : Site (nn (hS D.toSeqDom) D.toSeqDom.mT D.toSeqDom.k (n + 1))}
    (hy : y ∈ stepLayerSites D.toSeqDom n)
    {b : Fin 4 × Site (nn (hS D.toSeqDom) D.toSeqDom.mT D.toSeqDom.k n)}
    (hbB : b ∈ Form1.bondsIn
      (AxialReference.Bm (up (hS D.toSeqDom) D.toSeqDom.mT D.toSeqDom.k n y) (hS D.toSeqDom))) :
    (D.stepMovedField hr hG 𝔱 a₀v a₁v n hn V g A).toConfig.cast (D.cellNum_eq_nn (by omega))
        b.1 b.2 =
      Psi σ ((g : ℂ) • X) b.1 b.2 := by
  have h := CoordSetting.cast_toConfig_glue_fluctCoord_apply_eq_Psi
    (em := (D.cellNum_eq_nn hn).symm)
    (fun c ↦ by rw [hσ.cset_eq, CoordinateSets.mem_coarse_cast])
    (fun b ↦ (hb b).trans (D.cast_mem_fine_stepCoordinateSets_iff hn b).symm)
    hσ.Vref_eqOn_coarse hn hr
    ((D.toConfig_stepReference hr hG 𝔱 a₀v a₁v hn V) ▸ hcs.isCoordinateSetting) hrM
    (cast_ofReal_smul_eq_lieForm _ hXA g) hX hX' (D.toConfig_stepReference hr hG 𝔱 a₀v a₁v hn V)
    (hσ.Vref_eqOn_layer y hy b hbB)
  rw [stepMovedField, GField.toConfig_cast, Config.cast_cast]
  exact h

end WilsonLoop.DomainSeq

end CoreLean
