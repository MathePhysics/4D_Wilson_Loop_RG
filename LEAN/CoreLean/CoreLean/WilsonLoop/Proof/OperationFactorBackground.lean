module

public import CoreLean.WilsonLoop.Core.OperationFactorLocality
public import CoreLean.WilsonLoop.Proof.HistoryJointLaw
public import CoreLean.WilsonLoop.Proof.RunOuterVariables
public import CoreLean.WilsonLoop.Proof.StageRoomStep

/-!
# The factors of the operation read a term through its background and its outer variables

The products `Π^Θ_X`, `P_X` and `Π_X` of the operation `𝐑` of the Core
(`Continuum Limit Drafts/BALABAN_CORE.tex`, `eq:operation-factors`) are functions of the data `V_j`
of the label and of the outer variables `A'_j` of the steps.  They read the data on the bonds `𝖣_X`
of the component only, and there the data of a term are the averages of its background wherever its
integrand does not vanish.  So a product of the operation on a term is a function of the background
and of the outer variables.

The outer variables remain an argument: the test `χ^{(j)}_cpl` of `def:preparatory-tests`(iv) reads
them, and it separates the value `0` from a value which fails it.
The operation on a run tests the recorded fields of Core `lem:step-term`.

## Main statements

* `CoreTerm.BackgroundHasData.apply_averages_eq`: a function which reads the data of a term where
  the term has them is the same at the averages of the background.
* `CoreTerm.operationFactor_eq_background`: a product of the operation on a term, read at the
  averages of its background and at its outer variables.
* `CoreTerm.operationGaugeFactor_eq_background`, `CoreTerm.operationAverageFactor_eq_background`:
  this for `Π^Θ_X` and `P_X`.
* `RunData.operationFactor_fresh_eq_background`, `RunData.operationFactor_run_eq_background`: the
  same for the terms of a run before and after the operation, at their recorded fields.
* `Label.stageOuterTest_zero_eq_one_and_eq_zero`: `χ^{(j)}_cpl` is `1` at the outer variable `0` and
  `0` at one which fails a test.

## References

* Core, `def:preparatory-tests`(iv), `def:r-operation`(i), (ii), `eq:operation-factors`,
  `def:density`(i), `def:regular-fields`(ii), `lem:step-term`, `thm:r-operation`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

variable {N n : ℕ} {C : CubeSystem} {G : GaugeGroup N}

/-! ### The test of the outer variables separates `0` from a failing value -/

namespace Label

variable (ℓ : Label C n) (X : Finset (C.pi n ℓ.ord_le).Idx) (𝔫 : StageNumbers C G) {j : ℕ}
  (hj : j < n)

variable {ℓ X 𝔫 hj}

/-- **`χ^{(j)}_cpl = 0` at an outer variable which fails one of its tests** (Core,
`def:preparatory-tests`(iv)): `g_j‖A'_j(b)‖ ≥ ϑ_j` at a bond `b` of the test of a cube of
`X ∩ (Ω_{j+1} \ Ω_{j+1}^{∼-1})`. -/
theorem stageOuterTest_eq_zero {A : Form1 N (C.cellNum j)}
    {c : (C.s (j + 1) (hj.trans_le ℓ.ord_le)).Idx}
    (hc : c ∈ (C.s (j + 1) (hj.trans_le ℓ.ord_le)).inner ((C.pi n ℓ.ord_le).unionSites X ∩
      (ℓ.Ω (j + 1) \ (C.r (j + 1) (hj.trans_le ℓ.ord_le)).shrinkSites (ℓ.Ω (j + 1)) 1)))
    {b : Fin 4 × Site (C.cellNum j)}
    (hb : b ∈ deviationBonds j (hj.trans_le ℓ.ord_le) c ∩
      C.bondsMeeting j (hj.trans_le ℓ.ord_le).le (ℓ.Ω (j + 1)))
    (hA : 𝔫.ϑ j ≤ ENNReal.ofReal (𝔫.g j * ‖A b.1 b.2‖)) : ℓ.stageOuterTest X 𝔫 j hj A = 0 := by
  classical
  exact Finset.prod_eq_zero hc (ite_eq_right fun h ↦ hA.not_gt (h b hb))

/-- **`χ^{(j)}_cpl` separates the outer variable `0` from one which fails a test** (Core,
`def:preparatory-tests`(iv)): this factor of the products of the operation may not be read at `0` in
place of the outer variable of a term. -/
theorem stageOuterTest_zero_eq_one_and_eq_zero (hϑ : 0 < 𝔫.ϑ j) {A : Form1 N (C.cellNum j)}
    {c : (C.s (j + 1) (hj.trans_le ℓ.ord_le)).Idx}
    (hc : c ∈ (C.s (j + 1) (hj.trans_le ℓ.ord_le)).inner ((C.pi n ℓ.ord_le).unionSites X ∩
      (ℓ.Ω (j + 1) \ (C.r (j + 1) (hj.trans_le ℓ.ord_le)).shrinkSites (ℓ.Ω (j + 1)) 1)))
    {b : Fin 4 × Site (C.cellNum j)}
    (hb : b ∈ deviationBonds j (hj.trans_le ℓ.ord_le) c ∩
      C.bondsMeeting j (hj.trans_le ℓ.ord_le).le (ℓ.Ω (j + 1)))
    (hA : 𝔫.ϑ j ≤ ENNReal.ofReal (𝔫.g j * ‖A b.1 b.2‖)) :
    ℓ.stageOuterTest X 𝔫 j hj 0 = 1 ∧ ℓ.stageOuterTest X 𝔫 j hj A = 0 :=
  ⟨ℓ.stageOuterTest_zero X 𝔫 hj hϑ, stageOuterTest_eq_zero hc hb hA⟩

end Label

variable [CompactSpace G.carrier]

/-! ### The products of the operation on a term -/

namespace CoreTerm

variable {t : CoreTerm C G n} {r : ℝ} {hr : G.IsLogRadius r}

/-- **A function which reads the data where the term has them reads them through the background**
(Core, `def:density`(i), `def:regular-fields`(ii)): where the integrand does not vanish, it is the
same at the averages of the background as at the data of the term, at any outer variables. -/
theorem BackgroundHasData.apply_averages_eq (hbg : t.BackgroundHasData hr)
    (ha : t.HasAveragedData hr) {α : Type*}
    {g : Data G C.toScales → ((j : ℕ) → Form1 N (C.cellNum j)) → α} (hg : t.label.ReadsTermData g)
    {x : t.Field} (hx : t.integrand x ≠ 0) (A : (j : ℕ) → Form1 N (C.cellNum j)) :
    g (Data.averages hr (t.backgroundField x)) A = g (t.data x) A :=
  hg A (Label.liveData_eq_iff.1 (hbg.liveData_averages ha hx))

/-- **A product of the operation reads a term through its background and its outer variables**
(Core, `def:r-operation`(i), `eq:operation-factors`): where the integrand does not vanish, the
product `χ^{(0)}_X ∏_{m<N} φ_m F_m · φ_Λ` of a small and old component `X` on the fields of the term
is the product at the averages of the background and at the outer variables of the term.  The
functions `F_m` of the stages are Borel and read the data on `𝖣_X` only; `IsBoxMeasurable` makes the
product a Borel function, so that it is the one which `operationFactor` reads. -/
theorem operationFactor_eq_background (hbg : t.BackgroundHasData hr) (ha : t.HasAveragedData hr)
    (P : ROperationParams) (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G)
    (F : (X : Finset (C.pi n t.label.ord_le).Idx) → t.label.IsSmallOld P.toOperationParams X →
      (m : ℕ) → P.oldOrder n + m < n → Data G C.toScales →
        Form1 N (C.cellNum (P.oldOrder n + m)) → ℝ)
    {X : Finset (C.pi n t.label.ord_le).Idx} (hX : t.label.IsSmallOld P.toOperationParams X)
    (hF : ∀ m hm, Measurable fun p : Data G C.toScales ×
      Form1 N (C.cellNum (P.oldOrder n + m)) ↦ F X hX m hm p.1 p.2)
    (hFd : ∀ m hm A, Data.DependsOnBonds (fun W ↦ F X hX m hm W A) (t.label.dataBonds X))
    {R : SignedPerm (Fin 4)} {s : ℝ} (H : t.label.IsBoxMeasurable P X 𝔫 R s) {x : t.Field}
    (hx : t.integrand x ≠ 0) :
    t.operationFactor P hL 𝔫 F X R s x =
      hX.operationProduct hL 𝔫 (F X hX) R s (Data.averages hr (t.backgroundField x))
        (t.outerVariables x) :=
  (t.operationFactor_eq P hL 𝔫 F hX hF H x).trans
    (hbg.apply_averages_eq ha (.of_dataBonds (hX.dependsOnBonds_operationProduct hL 𝔫 hFd R s))
      hx _).symm

section Instances

variable (hbg : t.BackgroundHasData hr) (ha : t.HasAveragedData hr) {P : ROperationParams}
  (hL : 28 ≤ C.L) {𝔫 : StageNumbers C G} {X : Finset (C.pi n t.label.ord_le).Idx}
  (hX : t.label.IsSmallOld P.toOperationParams X) {R : SignedPerm (Fin 4)} {s : ℝ}
  (H : t.label.IsBoxMeasurable P X 𝔫 R s) {x : t.Field} (hx : t.integrand x ≠ 0)
include hbg ha H hx

/-- **`Π^Θ_X` reads a term through its background and its outer variables** (Core,
`eq:operation-factors`), where the integrand does not vanish. -/
theorem operationGaugeFactor_eq_background :
    t.operationGaugeFactor P hL 𝔫 X R s x =
      hX.operationGaugeProduct hL 𝔫 R s (Data.averages hr (t.backgroundField x))
        (t.outerVariables x) :=
  operationFactor_eq_background hbg ha P hL 𝔫 (fun _ hX ↦ hX.stageWeight hL 𝔫) hX
    (hX.measurable_stageWeight hL 𝔫) (hX.dependsOnBonds_stageWeight hL 𝔫) H hx

/-- **`P_X` reads a term through its background and its outer variables** (Core,
`eq:operation-factors`), where the integrand does not vanish. -/
theorem operationAverageFactor_eq_background :
    t.operationAverageFactor P hL 𝔫 X R s x =
      hX.operationAverageProduct hL 𝔫 R s (Data.averages hr (t.backgroundField x))
        (t.outerVariables x) :=
  operationFactor_eq_background hbg ha P hL 𝔫 (fun _ hX ↦ hX.stageGaugeAverage hL 𝔫) hX
    (hX.measurable_stageGaugeAverage hL 𝔫) (hX.dependsOnBonds_stageGaugeAverage hL 𝔫) H hx

end Instances

end CoreTerm

/-! ### The terms of a run -/

namespace RunData

variable [NeZero N] (𝔇 : RunData C G)

/-- On the support of a fresh term, Core `eq:operation-factors` reads the background and
the recorded outer variables of `lem:step-term`, assuming averaged data before the step. -/
theorem operationFactor_fresh_eq_background {ϱ : Density C G n}
    (f : ∀ i, (ϱ.term i).ComponentForm) (hk : n < C.k) (a : ℝ)
    (ha : ∀ i, (ϱ.term i).HasAveragedData 𝔇.c.cubeTest.hr)
    (i : (𝔇.fresh f hk a).Index)
    (P : ROperationParams) (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G)
    (F : (X : Finset (C.pi (n + 1) ((𝔇.fresh f hk a).term i).label.ord_le).Idx) →
      ((𝔇.fresh f hk a).term i).label.IsSmallOld P.toOperationParams X →
      (m : ℕ) → P.oldOrder (n + 1) + m < n + 1 → Data G C.toScales →
        Form1 N (C.cellNum (P.oldOrder (n + 1) + m)) → ℝ)
    {X : Finset (C.pi (n + 1) ((𝔇.fresh f hk a).term i).label.ord_le).Idx}
    (hX : ((𝔇.fresh f hk a).term i).label.IsSmallOld P.toOperationParams X)
    (hF : ∀ m hm, Measurable fun p : Data G C.toScales ×
      Form1 N (C.cellNum (P.oldOrder (n + 1) + m)) ↦ F X hX m hm p.1 p.2)
    (hFd : ∀ m hm A, Data.DependsOnBonds (fun W ↦ F X hX m hm W A)
      (((𝔇.fresh f hk a).term i).label.dataBonds X))
    {R : SignedPerm (Fin 4)} {s : ℝ}
    (H : ((𝔇.fresh f hk a).term i).label.IsBoxMeasurable P X 𝔫 R s)
    {x : ((𝔇.fresh f hk a).term i).Field} (hx : ((𝔇.fresh f hk a).term i).integrand x ≠ 0) :
    ((𝔇.fresh f hk a).term i).operationFactor P hL 𝔫 F X R s x =
      hX.operationProduct hL 𝔫 (F X hX) R s
        (Data.averages 𝔇.c.hr (((𝔇.fresh f hk a).term i).backgroundField x))
        (((𝔇.fresh f hk a).term i).outerVariables x) :=
  CoreTerm.operationFactor_eq_background (𝔇.backgroundHasData_fresh f hk a i)
    (𝔇.hasAveragedData_term_fresh (f := f) (hk := hk) ha a i) P hL 𝔫 F hX hF hFd H hx

/-- Core `eq:operation-factors` on the support of a run term with averaged initial data.
The background is assumed to realise the data, as in `TubeSetting.backgroundHasData_historyDensity`.
The operation also reads the surviving outer variables of Core `thm:r-operation`(v). -/
theorem operationFactor_run_eq_background {ϱ₀ : Density C G 0}
    (f₀ : ∀ i, (ϱ₀.term i).ComponentForm) (a : ℕ → ℝ)
    (ha : ∀ i, (ϱ₀.term i).HasAveragedData 𝔇.c.cubeTest.hr)
    (hn : n ≤ C.k) (i : (𝔇.run f₀ a n hn).Index)
    (hbg : ((𝔇.run f₀ a n hn).term i).BackgroundHasData 𝔇.c.hr)
    (P : ROperationParams) (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G)
    (F : (X : Finset (C.pi n ((𝔇.run f₀ a n hn).term i).label.ord_le).Idx) →
      ((𝔇.run f₀ a n hn).term i).label.IsSmallOld P.toOperationParams X →
      (m : ℕ) → P.oldOrder n + m < n → Data G C.toScales →
        Form1 N (C.cellNum (P.oldOrder n + m)) → ℝ)
    {X : Finset (C.pi n ((𝔇.run f₀ a n hn).term i).label.ord_le).Idx}
    (hX : ((𝔇.run f₀ a n hn).term i).label.IsSmallOld P.toOperationParams X)
    (hF : ∀ m hm, Measurable fun p : Data G C.toScales ×
      Form1 N (C.cellNum (P.oldOrder n + m)) ↦ F X hX m hm p.1 p.2)
    (hFd : ∀ m hm A, Data.DependsOnBonds (fun W ↦ F X hX m hm W A)
      (((𝔇.run f₀ a n hn).term i).label.dataBonds X))
    {R : SignedPerm (Fin 4)} {s : ℝ}
    (H : ((𝔇.run f₀ a n hn).term i).label.IsBoxMeasurable P X 𝔫 R s)
    {x : ((𝔇.run f₀ a n hn).term i).Field} (hx : ((𝔇.run f₀ a n hn).term i).integrand x ≠ 0) :
    ((𝔇.run f₀ a n hn).term i).operationFactor P hL 𝔫 F X R s x =
      hX.operationProduct hL 𝔫 (F X hX) R s
        (Data.averages 𝔇.c.hr (((𝔇.run f₀ a n hn).term i).backgroundField x))
        (((𝔇.run f₀ a n hn).term i).outerVariables x) :=
  CoreTerm.operationFactor_eq_background hbg (𝔇.hasAveragedData_run f₀ a ha n hn i) P hL 𝔫 F
    hX hF hFd H hx

end RunData

end CoreLean.WilsonLoop
