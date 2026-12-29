module

public import CoreLean.WilsonLoop.Core.SupportBackgroundField

/-!
# The expansion field at a base which is regular and not critical — `lem:critical-expansion`

`thm:background-field` expands the minimal configurations about a base `U₀` which is critical, and
there `𝓗(0) = 0`.  `lem:critical-expansion` (in `Continuum Limit Drafts/BALABAN_CORE.tex`) has a
base which is regular only: `𝓗(0)` is the field which carries `U₀` to the critical configuration
with its averages, and it begins with the term `-G̃J(U₀)` (the remark after the lemma).

This file defines the function `B ↦ 𝓗(𝔟_B)` for such a base, on a sequence `SeqDom` of upstream
with a Dirichlet domain, as a holomorphic family on a polydisc of the rows `B`:
`IsExpansionFamilyOn` has the defining properties of `backgroundFieldOn` (`IsLandauFamilyOn`), with
the bound `‖A‖_{∞,*} ≤ B₆‖B‖`, which is false at such a base, replaced by `‖A‖_{∞,*} ≤ a`, the ball
in which `thm:critical`(ii) gives the uniqueness.

## Main definitions

* `CoreLean.RetainedVariational.IsExpansionFamilyOn`: the families of Landau critical fields of the
  moved data `e^{iB}V₀` about `U₀`, in the ball of radius `a`.
* `CoreLean.RetainedVariational.IsExpansionUniqueOn`: the uniqueness of these fields at each `B`.
* `CoreLean.RetainedVariational.expansionFieldOn`: such a family, chosen.

## Main statements

* `CoreLean.RetainedVariational.isExpansionFamilyOn_retainedSupportedComparisonSolution`: upstream's
  solution of the critical equation is such a family (`thm:critical`(i)).
* `CoreLean.RetainedVariational.RetainedPlaquetteCriticalSupportedConclusion.isExpansionUniqueOn`:
  the uniqueness (`thm:critical`(ii)).
* `CoreLean.RetainedVariational.IsLandauFamilyOn.isExpansionFamilyOn`,
  `CoreLean.RetainedVariational.backgroundFieldOn_eqOn_expansionFieldOn`: at a critical base the
  Landau families are such families, and the background field of `def:background-field`
  (`backgroundFieldOn`) is the expansion field.
* `CoreLean.RetainedVariational.expansionFieldOn_retainedBaseReblock`: the field does not read the
  block size of the sequence.

## Implementation notes

* **The complex rows.**  `thm:critical` gives the support and the Landau gauge of the solution at
  real rows.  Both are linear conditions, so they hold at the complex rows by the identity theorem
  on the polydisc (`forall_mem_rowPolydiscC_of_forall_mem_rowPolydisc`).
* **The choice.**  `expansionFieldOn` is `0` if there is no family.  That there is one, and that it
  is unique, are part of the conclusion of `lem:critical-expansion` in this library.

## References

* Core, `lem:critical-expansion` and the remark after it, `thm:critical`(i), (ii),
  `def:background-field`, `thm:support`, `eq:constraint-field`.
-/

@[expose] public section

open Filter Set

open scoped Topology Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.RetainedVariational

open Lattices SeqDom SequenceIndex SequenceOperators RetainedGauge WalkLocal BlockFormDirichlet
  SFBounds PairConcrete

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ
local notation "Cfg[" S "]" => Config N (SequenceAverages.N0 S)
local notation "Forms[" S "]" => Form1 N (SequenceAverages.N0 S)
local notation "Torus[" S "]" => Tor (ellT (SeqDom.L S) (SeqDom.mT S))

/-! ### The definitions -/

/-- **A form on the support in the Landau gauge** (Core, `thm:critical`(ii), `thm:support`), the
linear conditions on the values of `𝓗`, which hold at the complex rows: `A` is supported on the
bonds of `ΩD` and is in the Landau gauge of `U₀` there.  They are two of the three conditions of
`LandauBoundOn`. -/
abbrev LandauFormOn (S : SeqDom) (hG : G.LieInput) (ΩD : Set Torus[S]) (U₀ : Cfg[S])
    (A : Forms[S]) : Prop :=
  piF1 hG (S.ef ⁻¹' ΩD) A = A ∧ InLandauGauge S hG ΩD U₀ A

/-- **A Landau critical field of the moved data `e^{iB}V₀` in the ball of `thm:critical`(ii)**
(Core): a `LandauCriticalFieldOn` with `‖A‖_{∞,*} ≤ a`. -/
abbrev LandauCriticalFieldInBallOn (S : SeqDom) (hG : G.LieInput) (ΩD : Set Torus[S])
    (V₀ : LBond S → GLN) (U₀ : Cfg[S]) (a : ℝ) (B : LBond S → Mat) (A : Forms[S]) : Prop :=
  LandauCriticalFieldOn S hG ΩD V₀ U₀ B A ∧ landauFieldNorm U₀ (fun _ ↦ 1) A ≤ a

/-- **The families of `lem:critical-expansion`** (Core; `thm:critical`, `def:background-field`), at
the base `U₀` with the Dirichlet domain `ΩD`, for the reference data `V₀` (in the lemma the averages
of `U₀`): holomorphic functions `A(B)` of the rows on the complex polydisc `‖B‖_∞ ≤ r`,
`B(c) ∈ 𝔤^c`, supported on the bonds of `ΩD` and in the Landau gauge of `U₀` (`LandauFormOn`),
such that at real rows `A(B)` is a Landau critical field of the moved data `e^{iB}V₀` with
`‖A(B)‖_{∞,*} ≤ a` (`LandauCriticalFieldInBallOn`).  The base is not assumed critical, and `A(0)`
need not vanish. -/
abbrev IsExpansionFamilyOn (S : SeqDom) (hG : G.LieInput) (ΩD : Set Torus[S]) (V₀ : LBond S → GLN)
    (U₀ : Cfg[S]) (r a : ℝ) : ((LBond S → Mat) → Forms[S]) → Prop :=
  IsHoloFamilyOn G (fun _ ↦ LandauFormOn S hG ΩD U₀)
    (LandauCriticalFieldInBallOn S hG ΩD V₀ U₀ a) r

/-- **The uniqueness of `thm:critical`(ii) at the rows of a polydisc** (Core): for each real `B`
with `‖B‖_∞ ≤ r` the ball `‖A‖_{∞,*} ≤ a` has at most one Landau critical field of the data
`e^{iB}V₀` about `U₀`. -/
abbrev IsExpansionUniqueOn (S : SeqDom) (hG : G.LieInput) (ΩD : Set Torus[S]) (V₀ : LBond S → GLN)
    (U₀ : Cfg[S]) (r a : ℝ) : Prop :=
  HoloUniqueOn G (fun _ ↦ LandauFormOn S hG ΩD U₀)
    (LandauCriticalFieldInBallOn S hG ΩD V₀ U₀ a) r

/-- **The expansion field** `B ↦ 𝓗(𝔟_B)` at the pair `(U₀, J(U₀))` (Core, `def:background-field`,
`lem:critical-expansion`): a family as in `IsExpansionFamilyOn`, chosen; `0` if there is none.
Under the uniqueness it is every such family on the polydisc (`IsHoloFamilyOn.holoFamily_eqOn`). -/
def expansionFieldOn (S : SeqDom) (hG : G.LieInput) (ΩD : Set Torus[S]) (V₀ : LBond S → GLN)
    (U₀ : Cfg[S]) (r a : ℝ) : (LBond S → Mat) → Forms[S] :=
  holoFamily G (fun _ ↦ LandauFormOn S hG ΩD U₀) (LandauCriticalFieldInBallOn S hG ΩD V₀ U₀ a) r

/-! ### The solution of the critical equation -/

variable {S : SeqDom} {hG : G.LieInput} {ΩD : Set (Tor (ellT S.L S.mT))}
  {V₀ : LBond S → (Matrix (Fin N) (Fin N) ℂ)ˣ} {U₀ : Config N (SequenceAverages.N0 S)}
  {B : LBond S → Matrix (Fin N) (Fin N) ℂ} {A : Form1 N (SequenceAverages.N0 S)} {r a : ℝ}
  {D : Form1 N (SequenceAverages.N0 S) → (retainedLayerBonds S ΩD → Matrix (Fin N) (Fin N) ℂ)}
  {F₀ F₁ : lieForms (n := SequenceAverages.N0 S) hG → Form1 N (SequenceAverages.N0 S)}
  {α a₅ B₅ : ℝ}

/-- **The uniqueness of the expansion field** (Core, `thm:critical`(ii) on a support): two Landau
critical fields of the same moved data in the ball `‖A‖_{∞,*} ≤ a ≤ a₅` are both upstream's solution
of the critical equation. -/
theorem RetainedPlaquetteCriticalSupportedConclusion.isExpansionUniqueOn
    (hd : RetainedPlaquetteCriticalSupportedConclusion hG ΩD U₀ D F₀ F₁ α a₅ B₅) (ha : a ≤ a₅) :
    IsExpansionUniqueOn S hG ΩD V₀ U₀ r a := by
  rintro B - A ⟨-, hA, hAn⟩ A' ⟨-, hA', hAn'⟩
  rw [hA.eq_retainedSupportedComparisonSolution hd (hAn.trans ha),
    hA'.eq_retainedSupportedComparisonSolution hd (hAn'.trans ha)]

/-! ### A critical base

At a critical base both `backgroundFieldOn` (`def:background-field`) and `expansionFieldOn` encode
the function `𝓗` of the Core: they agree on the polydisc on which both are determined. -/

/-- **A Landau family is an expansion family** (Core, `thm:background-field`(ii) and
`thm:critical`(ii)): at a critical base the bound `‖A(B)‖ ≤ B₆‖B‖` of `eq:background-bounds` puts
the family into the ball of radius `a ≥ B₆ r`. -/
theorem IsLandauFamilyOn.isExpansionFamilyOn {φ : (LBond S → Mat) → Forms[S]} {B₆ : ℝ}
    (h : IsLandauFamilyOn S hG ΩD V₀ U₀ r B₆ φ) (hB₆ : 0 ≤ B₆) (ha : B₆ * r ≤ a) :
    IsExpansionFamilyOn S hG ΩD V₀ U₀ r a φ where
  analyticOnNhd := h.analyticOnNhd
  complex B hB := ⟨(h.complex B hB).piF1_eq, (h.complex B hB).inLandauGauge⟩
  real B hB := ⟨h.real B hB, (landauFieldNorm_le_backgroundFieldNorm _ _).trans <|
    (h.complex B (rowPolydisc_subset_rowPolydiscC hB)).backgroundFieldNorm_le.trans <|
      (mul_le_mul_of_nonneg_left hB.2 hB₆).trans ha⟩

/-- **At a critical base the background field is the expansion field** (Core,
`def:background-field`), on the complex polydisc, if there is a Landau family and the Landau
critical fields in the ball of radius `a ≥ B₆ r` are unique (`thm:critical`(ii)). -/
theorem backgroundFieldOn_eqOn_expansionFieldOn {B₆ : ℝ}
    (h : ∃ φ, IsLandauFamilyOn S hG ΩD V₀ U₀ r B₆ φ) (hB₆ : 0 ≤ B₆) (ha : B₆ * r ≤ a)
    (hu : IsExpansionUniqueOn S hG ΩD V₀ U₀ r a) :
    EqOn (backgroundFieldOn S hG ΩD V₀ U₀ r B₆) (expansionFieldOn S hG ΩD V₀ U₀ r a)
      (rowPolydiscC G (LBond S) r) :=
  (((isLandauFamilyOn_backgroundFieldOn h).isExpansionFamilyOn hB₆ ha).holoFamily_eqOn hG hu).symm

omit [NeZero N] in
/-- **The constraint field `𝔟_B` at complex rows takes its values in `𝔤^c`** (Core,
`thm:background-field`(i)): it is holomorphic in `B`, with values in `𝔤` at the real rows.  `ρ` is
less than the radius `r₀` of the constraint chart. -/
theorem retainedBackgroundConstraint_mem_lieC {r₀ Ccf ρ : ℝ}
    (hChart : RetainedBackgroundConstraintAt V₀ r₀ Ccf)
    (hData : ∀ B : LBond S → Mat, ‖B‖ < r₀ → (∀ c, B c ∈ G.lie) →
      ∀ c, retainedBackgroundConstraint V₀ B c ∈ G.lie) (hG : G.LieInput) (hρ : ρ < r₀)
    (hB : B ∈ rowPolydiscC G (LBond S) ρ) (c : LBond S) :
    retainedBackgroundConstraint V₀ B c ∈ G.lieC :=
  forall_mem_rowPolydiscC_of_forall_mem_rowPolydisc hG
    (fun B hB ↦ analyticAt_pi_iff.1 (hChart.2.1 B (hB.2.trans hρ.le)).2.1 c) (G.lieCSubmodule hG)
    (fun B hB ↦ GaugeGroup.lie_subset_lieC (hData B (hB.2.trans_lt hρ) hB.1 c)) B hB

/-- **The solution of the critical equation is the expansion field** (Core, `thm:critical`(i), (ii)
on a support, `def:background-field`): upstream's solution `𝓗(𝔟_B)`, a composition of its fixed
point with the constraint field `𝔟_B` of the moved data, is a family as in `IsExpansionFamilyOn`,
if the radii of the fixed point (`a₄`, `a₅`) are above the norm `C ρ` of the constraint field.  The
base enters through its constant `α`: `𝓗(0)` need not vanish. -/
theorem isExpansionFamilyOn_retainedSupportedComparisonSolution {Bd θ c₄ κ κ' a₄ r₀ Ccf ρ : ℝ}
    (hfix : RetainedSupportedBackgroundFixedChart hG ΩD U₀ Bd θ c₄ κ κ' a₄ D F₀)
    (hd : RetainedPlaquetteCriticalSupportedConclusion hG ΩD U₀ D F₀ F₁ α a₅ B₅)
    (hChart : RetainedBackgroundConstraintAt V₀ r₀ Ccf) (hCcf : 0 ≤ Ccf)
    (hData : ∀ B : LBond S → Mat, ‖B‖ < r₀ → (∀ c, B c ∈ G.lie) →
      ∀ c, retainedBackgroundConstraint V₀ B c ∈ G.lie)
    (hBd : 0 ≤ Bd) (hB₅ : 0 ≤ B₅)
    (hρ : ρ < r₀) (h₄ : Bd * (Ccf * ρ) ≤ a₄) (h₅ : Ccf * ρ ≤ a₅) (ha : B₅ * (α + Ccf * ρ) ≤ a) :
    IsExpansionFamilyOn S hG ΩD V₀ U₀ ρ a
      (retainedSupportedComparisonSolution hG ΩD U₀ V₀ D F₀) := by
  have hnorm {B : LBond S → Mat} (hB : ‖B‖ ≤ ρ) : retainedLinearisingLayerNorm ΩD (fun _ ↦ 1)
      (retainedLayerRestrictL ΩD (retainedBackgroundConstraint V₀ B)) ≤ Ccf * ρ :=
    (retained_supported_principal_row_norm ΩD V₀ hCcf hChart B (hB.trans hρ.le)).trans
      (mul_le_mul_of_nonneg_left hB hCcf)
  have han : AnalyticOnNhd ℂ (retainedSupportedComparisonSolution hG ΩD U₀ V₀ D F₀)
      (rowPolydiscC G (LBond S) ρ) := fun B hB ↦ by
    have h1 := hfix.analytic (retainedLayerRestrictL ΩD (retainedBackgroundConstraint V₀ B))
      (fun c ↦ retainedBackgroundConstraint_mem_lieC hChart hData hG hρ hB c.val)
      ((mul_le_mul_of_nonneg_left (hnorm hB.2) hBd).trans h₄)
    have h2 : AnalyticAt ℂ
        (fun B ↦ retainedLayerRestrictL ΩD (retainedBackgroundConstraint V₀ B)) B :=
      ((retainedLayerRestrictL (N := N) ΩD).toContinuousLinearMap.analyticAt _).comp
        (hChart.2.1 B (hB.2.trans hρ.le)).2.1
    exact h1.comp_of_eq h2 rfl
  have hreal {B : LBond S → Mat} (hB : B ∈ rowPolydisc G (LBond S) ρ) :
      LandauCriticalFieldOn S hG ΩD V₀ U₀ B
          (retainedSupportedComparisonSolution hG ΩD U₀ V₀ D F₀ B) ∧
        landauFieldNorm U₀ (fun _ ↦ 1)
          (retainedSupportedComparisonSolution hG ΩD U₀ V₀ D F₀ B) ≤ a := by
    obtain ⟨-, hP, hLie, hRD, hQ, hC, hn⟩ := hd.1 _
      (fun c ↦ hData B (hB.2.trans_lt hρ) hB.1 c.val) ((hnorm hB.2).trans h₅)
    refine ⟨⟨hP, hLie, (inLandauGauge_iff_retainedFluctuationDs hP).2 hRD, hC, hQ⟩, ?_⟩
    refine le_trans ?_ (hn.trans ((mul_le_mul_of_nonneg_left
      (add_le_add_right (hnorm hB.2) _) hB₅).trans ha))
    exact (le_add_of_nonneg_right (landauValueNorm_nonneg _ (fun _ ↦ zero_le_one) _ _)).trans
      (le_add_of_nonneg_right (landauValueNorm_nonneg _ (fun _ ↦ zero_le_one) _ _))
  -- the support and the gauge are linear conditions, so they pass from the real rows to the complex
  refine ⟨han, fun B hB ↦ ?_, fun B hB ↦ hreal hB⟩
  have hP := forall_mem_rowPolydiscC_of_forall_mem_rowPolydisc hG han
    (LinearMap.ker (piF1 hG (S.ef ⁻¹' ΩD) - LinearMap.id))
    (fun B hB ↦ LinearMap.mem_ker.2 (sub_eq_zero.2 (hreal hB).1.piF1_eq)) B hB
  replace hP := sub_eq_zero.1 (LinearMap.mem_ker.1 hP)
  have hRD := forall_mem_rowPolydiscC_of_forall_mem_rowPolydisc hG han
    (LinearMap.ker (RsD S hG (fun _ ↦ True) (fun W : GLN ↦ LogM (W : Mat)) U₀ 1 (S.ef ⁻¹' ΩD) ∘ₗ
      retainedFluctuationDs hG ΩD U₀))
    (fun B hB ↦ (inLandauGauge_iff_retainedFluctuationDs (hreal hB).1.piF1_eq).1
      (hreal hB).1.inLandauGauge) B hB
  exact ⟨hP, (inLandauGauge_iff_retainedFluctuationDs hP).2 hRD⟩

/-! ### Reblocked sequences

Upstream's theorems are applied to a sequence reblocked with a fixed block size; the expansion field
does not read the block size and the separation. -/

/-- **The Landau critical fields of a reblocked sequence are those of the sequence** (Core, the
first remark after `thm:minimiser`), on a support; see
`landauCriticalField_retainedBaseReblock_iff`. -/
theorem landauCriticalFieldOn_retainedBaseReblock_iff {m : ℕ} (hm : m ≤ S.mM)
    (hC : RetainedBaseCells S m) :
    LandauCriticalFieldOn (retainedBaseReblock S m hm hC) hG ΩD V₀ U₀ B A ↔
      LandauCriticalFieldOn S hG ΩD V₀ U₀ B A :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4, h.5⟩, fun h ↦ ⟨h.1, h.2, h.3, h.4, h.5⟩⟩

/-- The expansion families of a reblocked sequence are those of the sequence. -/
theorem isExpansionFamilyOn_retainedBaseReblock_iff {m : ℕ} (hm : m ≤ S.mM)
    (hC : RetainedBaseCells S m) {φ : (LBond S → Mat) → Forms[S]} :
    IsExpansionFamilyOn (retainedBaseReblock S m hm hC) hG ΩD V₀ U₀ r a φ ↔
      IsExpansionFamilyOn S hG ΩD V₀ U₀ r a φ :=
  ⟨fun h ↦ ⟨h.1, h.2,
      fun B hB ↦ (h.3 B hB).imp_left (landauCriticalFieldOn_retainedBaseReblock_iff hm hC).1⟩,
    fun h ↦ ⟨h.1, h.2,
      fun B hB ↦ (h.3 B hB).imp_left (landauCriticalFieldOn_retainedBaseReblock_iff hm hC).2⟩⟩

/-- The uniqueness of the expansion field on a reblocked sequence is that on the sequence. -/
theorem isExpansionUniqueOn_retainedBaseReblock_iff {m : ℕ} (hm : m ≤ S.mM)
    (hC : RetainedBaseCells S m) :
    IsExpansionUniqueOn (retainedBaseReblock S m hm hC) hG ΩD V₀ U₀ r a ↔
      IsExpansionUniqueOn S hG ΩD V₀ U₀ r a :=
  ⟨fun h B hB ↦ (h B hB).anti fun _ hA ↦
      ⟨hA.1, (landauCriticalFieldOn_retainedBaseReblock_iff hm hC).2 hA.2.1, hA.2.2⟩,
    fun h B hB ↦ (h B hB).anti fun _ hA ↦
      ⟨hA.1, (landauCriticalFieldOn_retainedBaseReblock_iff hm hC).1 hA.2.1, hA.2.2⟩⟩

/-- **The expansion field of a reblocked sequence is that of the sequence.** -/
theorem expansionFieldOn_retainedBaseReblock {m : ℕ} (hm : m ≤ S.mM) (hC : RetainedBaseCells S m) :
    expansionFieldOn (retainedBaseReblock S m hm hC) hG ΩD V₀ U₀ r a =
      expansionFieldOn S hG ΩD V₀ U₀ r a := by
  have h (B : LBond S → Mat) (A : Forms[S]) :=
    landauCriticalFieldOn_retainedBaseReblock_iff (hG := hG) (ΩD := ΩD) (V₀ := V₀) (U₀ := U₀)
      (B := B) (A := A) hm hC
  unfold expansionFieldOn
  congr 1
  funext B A
  exact propext (and_congr_left' (h B A))

end CoreLean.RetainedVariational
