module

public import CoreLean.WilsonLoop.Core.MovedFamilyBase
public import CoreLean.WilsonLoop.Core.MovedFamilyConstants
public import CoreLean.WilsonLoop.Core.MovedFamilyForms
public import CoreLean.WilsonLoop.Core.MovedFamilyHolo
public import CoreLean.WilsonLoop.Core.MovedFamilyPoint
public import CoreLean.WilsonLoop.Core.MovedFieldBounds
public import CoreLean.WilsonLoop.Core.PullFormsBounds
public import CoreLean.WilsonLoop.Core.RegularAverageField
public import CoreLean.WilsonLoop.Core.RegularAverageLift
public import CoreLean.WilsonLoop.Core.RegularAverageRemainder
public import CoreLean.WilsonLoop.Core.RegularAverageSource
public import CoreLean.WilsonLoop.Core.RegularAverageValues

/-!
# The moved pairs of a regular family

Supplement `lem:moved-families`: the moved pairs of a regular family of the scale `n + 1` on `X`,
moved by a family of forms of size `ρ ≤ c_mf min(α₀, α₁)`, form a regular family of the scale
`j ≤ n` on `X' ⊆ X`.

## Main statements

* `exists_regularAverageConstants` provides the norm bounds of Supplement
  `lem:regular-averages`(i)–(iii).
* `moved_families` proves Supplement `lem:moved-families` for certified constants
  `a₆, c₁₅` of Core `prop:space-stability`(ii) and `C, c` of Supplement `lem:regular-averages`.
* `exists_moved_families_threshold` supplies a common threshold for all choices of
  `C, c` satisfying the norm bounds, keeping `C` and the radius of the move fixed.
* `exists_moved_families` chooses these constants and the radius of the move.

## Implementation notes

The proof of Supplement `lem:regular-averages` chooses `c_ra ≤ c₄` with `c₄` from Core
`prop:relative-average`. At the common radius `c`, `moved_families` assumes both the norm bounds
(`hR : RegularAverageConstants G R.L C c`) and the values in `𝔤^c` of `Y_U(Z)` for small forms
`Z` and of the pulled-back second entry (`hV : RegularAverageValues G R.L c`).

Consumers sharing constants, as in Supplement `prop:two-run-potentials`, can shrink `c` using
`RegularAverageConstants.mono` and `RegularAverageValues.mono`. In
`exists_moved_families_threshold` we take the minimum of the prescribed `c` and
the radius from `exists_regularAverageValues`.

`MovedFamilyAssembly` treats the two runs at one point. `MovedFamilyPoint` combines the base
on `X'⁺` (`MovedFamilyBase`), the forms of the moved pairs (`MovedFamilyForms`,
`CurvatureIncrement`), the pull-back (`PullFormsBounds`, `MovedFieldBounds`) and holomorphy
(`MovedFamilyHolo`) to treat the whole family.

## References

Supplement `lem:moved-families`, `lem:regular-averages`, `lem:product-field`,
`def:regular-families`, `eq:moved-forms`, `prop:two-run-potentials`.
Core `prop:space-stability`, `prop:relative-average`.
-/

@[expose] public section

noncomputable section

open Set Metric
open scoped Matrix.Norms.L2Operator

namespace CoreLean

open Lattices SeqDom SequenceAverages SequenceOperators MultiscaleAverages RetainedSmallField
  RetainedVariational PairConcrete LatticePaths WilsonLoop

variable {N : ℕ} {G : GaugeGroup N}

namespace WilsonLoop

/-- **Supplement `lem:regular-averages`(i)–(iii)**: numbers `C_ra ≥ 1`, `c_ra ∈ (0, 1]`, which
depend on `L` and `G` only, with all the bounds of the lemma. -/
theorem exists_regularAverageConstants [NeZero N] [CompactSpace G.carrier]
    [ConnectedSpace G.carrier] (L : ℕ) :
    ∃ C c : ℝ, RegularAverageConstants G L C c := by
  obtain ⟨C₁, c₁, hC₁, hc₁, h₁⟩ := exists_regularAverageSourceBounds (G := G) L
  obtain ⟨C₂, c₂, hC₂, hc₂, h₂⟩ := exists_regularAverageLiftBounds (G := G) L
  obtain ⟨C₃, c₃, hC₃, hc₃, h₃⟩ := exists_regularAverageFieldBounds (G := G) L
  obtain ⟨C₄, c₄, hC₄, hc₄, h₄⟩ := exists_regularAverageRemainderBounds (G := G) L
  refine ⟨max (max C₁ C₂) (max C₃ C₄), min (min c₁ c₂) (min c₃ c₄),
    { one_le := hC₁.trans (le_max_left _ _ |>.trans (le_max_left _ _))
      pos := lt_min (lt_min hc₁.1 hc₂.1) (lt_min hc₃.1 hc₄.1)
      le_one := (min_le_left _ _).trans ((min_le_left _ _).trans hc₁.2)
      source := h₁.mono ?_ ?_
      lift := h₂.mono ?_ ?_
      field := h₃.mono ?_ ?_
      remainder := h₄.mono ?_ ?_ }⟩
  all_goals first
    | simp only [le_max_iff, le_refl, true_or, or_true]
    | simp only [min_le_iff, le_refl, true_or, or_true]

open scoped Lattices.SeqDom.IsLocalShift in
/-- **The moved pairs of a regular family** (Supplement `lem:moved-families`) for certified
constants `a₆, c₁₅` of Core `prop:space-stability`(ii) and `C, c` of Supplement
`lem:regular-averages`(i)–(iii). Besides the bounds `hR`, we assume here the values in `𝔤^c`
of `Y_U(A'')` and the second entry of `eq:pull-back` at the same radius (`hV`). These are
expected from `lem:regular-averages`, where all forms take values in `𝔤^c` and `c_ra ≤ c₄` allows
the use of Core `prop:relative-average`(vi) for `Y_U(A'')`.

The constants are uniform in the two runs with the same derived numbers. The change-of-base
numbers in `eq:regular-conditions` can be any positive numbers satisfying the displayed
inequalities. Both settings use the same exponent. The last assertion applies to a single form
without reality or an extension to a family. -/
theorem moved_families [NeZero N] [CompactSpace G.carrier] [ConnectedSpace G.carrier]
    (hG : G.LieInput) (R : SeqDom) (hL : 28 ≤ R.L) (P : DerivedConstants hG R.L)
    {a₆ c₁₅ C c : ℝ} (hS : SpaceStabilityConstants hG R P a₆ c₁₅)
    (ha₆ : a₆ ≤ spaceStabilityC13 N / 2) (hR : RegularAverageConstants G R.L C c)
    (hV : RegularAverageValues G R.L c) :
    ∀ {A : SeqDom} (s : A.IsLocalShift) (QA : PairSetting hG A) (QB : PairSetting hG s.fine),
      A.L = R.L → QA.P.SameNumbers P → QB.P.SameNumbers P → QA.βd = QB.βd →
      QA.P.ϱ ≤ QA.layer.ϱb → QB.P.ϱ ≤ QB.layer.ϱb →
      2 * (27 + A.L) * A.L ^ QA.mc ≤ A.L ^ A.mM →
      2 * (27 + A.L) * A.L ^ QB.mc ≤ A.L ^ A.mM →
    ∀ {α₀ α₁ αr α₀' α₁' ccb Ccb rG : ℝ},
      α₀ ∈ Ioc (0 : ℝ) a₆ → α₁ ∈ Ioc (0 : ℝ) a₆ → 0 < αr → 0 < α₀' → 0 < α₁' →
      0 < ccb → 0 < Ccb → G.IsLogRadius rG →
      12 * Real.pi * Real.sqrt N * αr ≤ ccb → 24 * Real.sqrt N * A.L * αr ≤ rG →
      α₁ ≤ 2 * ccb → Ccb * α₁ ≤ αr → αr ≤ 1 / 2 →
      αr + 11 * α₁ ≤ min (spaceStabilityC13 N) c → 2 ^ 9 * C * α₁ ≤ 1 →
    ∀ {j n : ℕ}, 1 ≤ j → j ≤ n → n + 1 ≤ A.k →
      6 * (sp A.L A.k j / sp A.L A.k (n + 1)) * α₀' ≤ α₀ →
      14 * (sp A.L A.k j / sp A.L A.k (n + 1)) * α₁' ≤ α₁ →
    ∀ {X X' : Set (Tor (ellT A.L A.mT))}, IsLocDomain A (n + 1) X → IsLocDomain A j X' →
      X' ⊆ X → ∀ {U : Config N (SequenceAverages.N0 s.fine)} {F : ℂ → BaseForms N s.fine},
      s.IsRegularFamily QA QB (s.torusLiftT U) (n + 1) X α₀' α₁' αr U F →
    ∀ {ρ : ℝ}, 0 ≤ ρ → ρ ≤ movedFamilyRadius N C c₁₅ * min α₀ α₁ →
    (∀ B : ℂ → Form1 N (SequenceAverages.N0 s.fine),
      (∀ z ∈ ball (0 : ℂ) 4, ∀ μ, ∀ x ∈ bondsOf (fineSet s.fine (plusDomain A X')) μ,
        AnalyticAt ℂ (fun w ↦ B w μ x) z ∧ B z μ x ∈ G.lieC) →
      (∀ z ∈ ball (0 : ℂ) 4, FieldBounds s.fine (plusDomain A X') (j + 1) U QB.βd ρ (B z)) →
      (∀ t ∈ Icc (-2 : ℝ) 2, (∀ μ, ∀ x ∈ bondsOf (fineSet s.fine (plusDomain A X')) μ,
        B t μ x ∈ G.lie) ∧ sp A.L A.k j ^ 2 *
          holderGradOn s.fine (plusDomain A X') (j + 1) U ((1 + QB.βd) / 2) (B t) ≤ ρ) →
      s.IsRegularFamily QA QB (s.torusLiftT U) j X' α₀ α₁ αr U
        (fun z ↦ (F z).curvatureMove hG U (B z)) ∧
      ∀ t ∈ Icc (-2 : ℝ) 2, (F t).HasCurvatureMoveBound (S := s.fine) hG
        (plusDomain A X') (j + 1) U ((1 + QB.βd) / 2) ρ (B t)) ∧
    ∀ z ∈ ball (0 : ℂ) 4, ∀ B : Form1 N (SequenceAverages.N0 s.fine),
      (∀ μ, ∀ x ∈ bondsOf (fineSet s.fine (plusDomain A X')) μ, B μ x ∈ G.lieC) →
      FieldBounds s.fine (plusDomain A X') (j + 1) U QB.βd ρ B →
      s.IsRegularPoint QA QB (s.torusLiftT U) j X' α₀ α₁ U ((F z).curvatureMove hG U B) ∧
      ((F z).curvatureMove hG U B).pairOn X' U =
        restrictPair s.fine X' (expMul (aC s.fine) B ((F z).cfg U))
          (movedSecond s.fine hG ((F z).cfg U) ((F z).second U) B 0) ∧
      FieldBounds s.fine (plusDomain A X') (j + 1) U QB.βd (2 * ρ)
        (((F z).curvatureMove hG U B).A - (F z).A) ∧
      FieldBounds A X' j (s.twoRunAverage U) QA.βd (7 * C * ρ)
        ((s.pullForms U (s.torusLiftT U) ((F z).curvatureMove hG U B)).A -
          (s.pullForms U (s.torusLiftT U) (F z)).A) ∧
      (F z).HasCurvatureMoveBound (S := s.fine) hG
        (plusDomain A X') (j + 1) U QB.βd ρ B ∧
      AnalyticAt ℂ (fun H ↦ restrictForm s.fine (plusDomain A X')
        ((F z).curvatureMove hG U H).A) B ∧
      AnalyticAt ℂ (fun H ↦ ((F z).curvatureMove hG U H).K) B ∧
      AnalyticAt ℂ (fun H ↦ ((F z).curvatureMove hG U H).ψ) B ∧
      AnalyticAt ℂ (fun H ↦ ((F z).curvatureMove hG U H).p) B := by
  intro A s QA QB hAL hPA hPB hβAB hϱA hϱB hmA hmB α₀ α₁ αr α₀' α₁' _ _ _ hα₀ hα₁ hαr hα₀' hα₁'
    _ _ _ _ _ _ _ _ hmc _ j n hj hjn hnk h₀ h₁ X X' hX hX' hXX U F hF ρ hρ hρr
  have hRA : RegularAverageConstants G A.L C c := hAL ▸ hR
  have hVA : RegularAverageValues G A.L c := hAL ▸ hV
  have hLA : 28 ≤ A.L := hAL ▸ hL
  obtain ⟨hρC, hρD⟩ := (movedFamilyRadius_bounds hR.one_le hS.2.1 N).2
    (le_min hα₀.1.le hα₁.1.le) hρr
  have hα₀I : α₀ ∈ Icc 0 a₆ := ⟨hα₀.1.le, hα₀.2⟩
  have hα₁I : α₁ ∈ Icc 0 a₆ := ⟨hα₁.1.le, hα₁.2⟩
  refine ⟨fun B hBa hBb hBr ↦ hF.isRegularFamily_curvatureMove hS ha₆ hRA hVA hAL hLA hPA hPB hβAB
    hϱA hϱB hmA hmB hα₀I hα₁I hα₀'.le hα₁'.le hαr.le hmc hj hjn hnk h₀ h₁ hX hX' hXX hρ hρC hρD
    hBa hBb hBr, fun z hz B hBm hB ↦ ?_⟩
  obtain ⟨hpt, hpair, hMb, hY, hM⟩ := hF.isRegularPoint_curvatureMove hS ha₆ hRA hVA hAL hLA hPA hPB
    hβAB hϱA hϱB hmA hmB hα₀I hα₁I hα₀'.le hα₁'.le hαr.le hmc hj hjn hnk h₀ h₁ hX hX' hXX hρ hρC
    hρD hz hBm hB
  -- The holomorphy in `B` (Core `lem:logarithm`(i)).
  have hsmall : sp s.fine.L s.fine.k (j + 1) * sup1On s.fine (plusDomain A X') B ≤ 1 / 32 :=
    hB.sup.trans (by
      linarith only [hρC.trans (min_le_right _ _), hα₁.2, ha₆, spaceStabilityC13_le (N := N),
        mul_nonneg (zero_le_one.trans hR.one_le) hρ, mul_le_mul_of_nonneg_right hR.one_le hρ])
  have hsmallF : sp s.fine.L s.fine.k (j + 1) * sup1On s.fine (plusDomain A X') (F z).A ≤
      1 / 32 :=
    ((hF.point hz).restrict_bounds hXX j).1.trans (by
      linarith only [h₁, hα₁.2, ha₆, spaceStabilityC13_le (N := N)])
  exact ⟨hpt, hpair, hMb, hY, hM, BaseForms.analyticAt_curvatureMove hG (F z) hsmall hsmallF⟩

open scoped Lattices.SeqDom.IsLocalShift in
/-- **Supplement `lem:moved-families` with a prescribed norm constant.** There is a
threshold `d` independent of the constants `C, c` for the bounds in
`lem:regular-averages`(i)–(iii). For every such choice we can use `min c d` in
`eq:moved-conditions`, with the original `C` and hence the same `movedFamilyRadius`.

In particular, if `c ≤ d` the result holds at the given radius without assuming
`RegularAverageValues`. For larger `c`, the proof needs the extra smallness
`αr + 11 * α₁ ≤ d` to apply the membership results from `exists_regularAverageValues`
(Core `prop:relative-average`(vi) and Supplement `eq:pull-back`). -/
theorem exists_moved_families_threshold [NeZero N] [CompactSpace G.carrier]
    [ConnectedSpace G.carrier] (hG : G.LieInput) (R : SeqDom) (hL : 28 ≤ R.L)
    (P : DerivedConstants hG R.L) {a₆ c₁₅ : ℝ} (hS : SpaceStabilityConstants hG R P a₆ c₁₅)
    (ha₆ : a₆ ≤ spaceStabilityC13 N / 2) :
    ∃ d ∈ Ioc (0 : ℝ) 1, ∀ {C c : ℝ}, RegularAverageConstants G R.L C c →
    ∀ {A : SeqDom} (s : A.IsLocalShift) (QA : PairSetting hG A) (QB : PairSetting hG s.fine),
      A.L = R.L → QA.P.SameNumbers P → QB.P.SameNumbers P → QA.βd = QB.βd →
      QA.P.ϱ ≤ QA.layer.ϱb → QB.P.ϱ ≤ QB.layer.ϱb →
      2 * (27 + A.L) * A.L ^ QA.mc ≤ A.L ^ A.mM →
      2 * (27 + A.L) * A.L ^ QB.mc ≤ A.L ^ A.mM →
    ∀ {α₀ α₁ αr α₀' α₁' ccb Ccb rG : ℝ},
      α₀ ∈ Ioc (0 : ℝ) a₆ → α₁ ∈ Ioc (0 : ℝ) a₆ → 0 < αr → 0 < α₀' → 0 < α₁' →
      0 < ccb → 0 < Ccb → G.IsLogRadius rG →
      12 * Real.pi * Real.sqrt N * αr ≤ ccb → 24 * Real.sqrt N * A.L * αr ≤ rG →
      α₁ ≤ 2 * ccb → Ccb * α₁ ≤ αr → αr ≤ 1 / 2 →
      αr + 11 * α₁ ≤ min (spaceStabilityC13 N) (min c d) → 2 ^ 9 * C * α₁ ≤ 1 →
    ∀ {j n : ℕ}, 1 ≤ j → j ≤ n → n + 1 ≤ A.k →
      6 * (sp A.L A.k j / sp A.L A.k (n + 1)) * α₀' ≤ α₀ →
      14 * (sp A.L A.k j / sp A.L A.k (n + 1)) * α₁' ≤ α₁ →
    ∀ {X X' : Set (Tor (ellT A.L A.mT))}, IsLocDomain A (n + 1) X → IsLocDomain A j X' →
      X' ⊆ X → ∀ {U : Config N (SequenceAverages.N0 s.fine)} {F : ℂ → BaseForms N s.fine},
      s.IsRegularFamily QA QB (s.torusLiftT U) (n + 1) X α₀' α₁' αr U F →
    ∀ {ρ : ℝ}, 0 ≤ ρ → ρ ≤ movedFamilyRadius N C c₁₅ * min α₀ α₁ →
    (∀ B : ℂ → Form1 N (SequenceAverages.N0 s.fine),
      (∀ z ∈ ball (0 : ℂ) 4, ∀ μ, ∀ x ∈ bondsOf (fineSet s.fine (plusDomain A X')) μ,
        AnalyticAt ℂ (fun w ↦ B w μ x) z ∧ B z μ x ∈ G.lieC) →
      (∀ z ∈ ball (0 : ℂ) 4, FieldBounds s.fine (plusDomain A X') (j + 1) U QB.βd ρ (B z)) →
      (∀ t ∈ Icc (-2 : ℝ) 2, (∀ μ, ∀ x ∈ bondsOf (fineSet s.fine (plusDomain A X')) μ,
        B t μ x ∈ G.lie) ∧ sp A.L A.k j ^ 2 *
          holderGradOn s.fine (plusDomain A X') (j + 1) U ((1 + QB.βd) / 2) (B t) ≤ ρ) →
      s.IsRegularFamily QA QB (s.torusLiftT U) j X' α₀ α₁ αr U
        (fun z ↦ (F z).curvatureMove hG U (B z)) ∧
      ∀ t ∈ Icc (-2 : ℝ) 2, (F t).HasCurvatureMoveBound (S := s.fine) hG
        (plusDomain A X') (j + 1) U ((1 + QB.βd) / 2) ρ (B t)) ∧
    ∀ z ∈ ball (0 : ℂ) 4, ∀ B : Form1 N (SequenceAverages.N0 s.fine),
      (∀ μ, ∀ x ∈ bondsOf (fineSet s.fine (plusDomain A X')) μ, B μ x ∈ G.lieC) →
      FieldBounds s.fine (plusDomain A X') (j + 1) U QB.βd ρ B →
      s.IsRegularPoint QA QB (s.torusLiftT U) j X' α₀ α₁ U ((F z).curvatureMove hG U B) ∧
      ((F z).curvatureMove hG U B).pairOn X' U =
        restrictPair s.fine X' (expMul (aC s.fine) B ((F z).cfg U))
          (movedSecond s.fine hG ((F z).cfg U) ((F z).second U) B 0) ∧
      FieldBounds s.fine (plusDomain A X') (j + 1) U QB.βd (2 * ρ)
        (((F z).curvatureMove hG U B).A - (F z).A) ∧
      FieldBounds A X' j (s.twoRunAverage U) QA.βd (7 * C * ρ)
        ((s.pullForms U (s.torusLiftT U) ((F z).curvatureMove hG U B)).A -
          (s.pullForms U (s.torusLiftT U) (F z)).A) ∧
      (F z).HasCurvatureMoveBound (S := s.fine) hG
        (plusDomain A X') (j + 1) U QB.βd ρ B ∧
      AnalyticAt ℂ (fun H ↦ restrictForm s.fine (plusDomain A X')
        ((F z).curvatureMove hG U H).A) B ∧
      AnalyticAt ℂ (fun H ↦ ((F z).curvatureMove hG U H).K) B ∧
      AnalyticAt ℂ (fun H ↦ ((F z).curvatureMove hG U H).ψ) B ∧
      AnalyticAt ℂ (fun H ↦ ((F z).curvatureMove hG U H).p) B := by
  obtain ⟨d, hd, hV⟩ := exists_regularAverageValues (G := G) R.L
  refine ⟨d, hd, ?_⟩
  intro C c hR
  exact moved_families hG R hL P hS ha₆
    (hR.mono le_rfl (lt_min hR.pos hd.1) (min_le_left c d)) (hV.mono (min_le_right c d))

open scoped Lattices.SeqDom.IsLocalShift in
/-- **The moved pairs of a regular family** (Supplement `lem:moved-families`).
We choose `a₆, c₁₅` using Core `prop:space-stability`(ii) and `C, c` using a common radius for
the bounds and the values in `𝔤^c` of Supplement `lem:regular-averages`. The constants are uniform
in the two runs with the same derived numbers. The change-of-base numbers in
`eq:regular-conditions` can be any positive numbers satisfying the displayed inequalities. Both
settings use the same exponent. The last assertion applies to a single form without reality or
an extension to a family. Its holomorphy is also given by `BaseForms.analyticAt_curvatureMove`. -/
theorem exists_moved_families [NeZero N] [CompactSpace G.carrier] [ConnectedSpace G.carrier]
    (hG : G.LieInput) (R : SeqDom) (hL : 28 ≤ R.L) (P : DerivedConstants hG R.L) (hP : P.Good) :
    ∃ a₆ c₁₅ : ℝ, a₆ ∈ Ioc (0 : ℝ) (spaceStabilityC13 N / 2) ∧ 0 < c₁₅ ∧
    ∃ C c : ℝ, 1 ≤ C ∧ c ∈ Ioc (0 : ℝ) 1 ∧
    movedFamilyRadius N C c₁₅ ∈ Ioc (0 : ℝ) (1 / 14) ∧
    ∀ {A : SeqDom} (s : A.IsLocalShift) (QA : PairSetting hG A) (QB : PairSetting hG s.fine),
      A.L = R.L → QA.P.SameNumbers P → QB.P.SameNumbers P → QA.βd = QB.βd →
      QA.P.ϱ ≤ QA.layer.ϱb → QB.P.ϱ ≤ QB.layer.ϱb →
      2 * (27 + A.L) * A.L ^ QA.mc ≤ A.L ^ A.mM →
      2 * (27 + A.L) * A.L ^ QB.mc ≤ A.L ^ A.mM →
    ∀ {α₀ α₁ αr α₀' α₁' ccb Ccb rG : ℝ},
      α₀ ∈ Ioc (0 : ℝ) a₆ → α₁ ∈ Ioc (0 : ℝ) a₆ → 0 < αr → 0 < α₀' → 0 < α₁' →
      0 < ccb → 0 < Ccb → G.IsLogRadius rG →
      12 * Real.pi * Real.sqrt N * αr ≤ ccb → 24 * Real.sqrt N * A.L * αr ≤ rG →
      α₁ ≤ 2 * ccb → Ccb * α₁ ≤ αr → αr ≤ 1 / 2 →
      αr + 11 * α₁ ≤ min (spaceStabilityC13 N) c → 2 ^ 9 * C * α₁ ≤ 1 →
    ∀ {j n : ℕ}, 1 ≤ j → j ≤ n → n + 1 ≤ A.k →
      6 * (sp A.L A.k j / sp A.L A.k (n + 1)) * α₀' ≤ α₀ →
      14 * (sp A.L A.k j / sp A.L A.k (n + 1)) * α₁' ≤ α₁ →
    ∀ {X X' : Set (Tor (ellT A.L A.mT))}, IsLocDomain A (n + 1) X → IsLocDomain A j X' →
      X' ⊆ X → ∀ {U : Config N (SequenceAverages.N0 s.fine)} {F : ℂ → BaseForms N s.fine},
      s.IsRegularFamily QA QB (s.torusLiftT U) (n + 1) X α₀' α₁' αr U F →
    ∀ {ρ : ℝ}, 0 ≤ ρ → ρ ≤ movedFamilyRadius N C c₁₅ * min α₀ α₁ →
    (∀ B : ℂ → Form1 N (SequenceAverages.N0 s.fine),
      (∀ z ∈ ball (0 : ℂ) 4, ∀ μ, ∀ x ∈ bondsOf (fineSet s.fine (plusDomain A X')) μ,
        AnalyticAt ℂ (fun w ↦ B w μ x) z ∧ B z μ x ∈ G.lieC) →
      (∀ z ∈ ball (0 : ℂ) 4, FieldBounds s.fine (plusDomain A X') (j + 1) U QB.βd ρ (B z)) →
      (∀ t ∈ Icc (-2 : ℝ) 2, (∀ μ, ∀ x ∈ bondsOf (fineSet s.fine (plusDomain A X')) μ,
        B t μ x ∈ G.lie) ∧ sp A.L A.k j ^ 2 *
          holderGradOn s.fine (plusDomain A X') (j + 1) U ((1 + QB.βd) / 2) (B t) ≤ ρ) →
      s.IsRegularFamily QA QB (s.torusLiftT U) j X' α₀ α₁ αr U
        (fun z ↦ (F z).curvatureMove hG U (B z)) ∧
      ∀ t ∈ Icc (-2 : ℝ) 2, (F t).HasCurvatureMoveBound (S := s.fine) hG
        (plusDomain A X') (j + 1) U ((1 + QB.βd) / 2) ρ (B t)) ∧
    ∀ z ∈ ball (0 : ℂ) 4, ∀ B : Form1 N (SequenceAverages.N0 s.fine),
      (∀ μ, ∀ x ∈ bondsOf (fineSet s.fine (plusDomain A X')) μ, B μ x ∈ G.lieC) →
      FieldBounds s.fine (plusDomain A X') (j + 1) U QB.βd ρ B →
      s.IsRegularPoint QA QB (s.torusLiftT U) j X' α₀ α₁ U ((F z).curvatureMove hG U B) ∧
      ((F z).curvatureMove hG U B).pairOn X' U =
        restrictPair s.fine X' (expMul (aC s.fine) B ((F z).cfg U))
          (movedSecond s.fine hG ((F z).cfg U) ((F z).second U) B 0) ∧
      FieldBounds s.fine (plusDomain A X') (j + 1) U QB.βd (2 * ρ)
        (((F z).curvatureMove hG U B).A - (F z).A) ∧
      FieldBounds A X' j (s.twoRunAverage U) QA.βd (7 * C * ρ)
        ((s.pullForms U (s.torusLiftT U) ((F z).curvatureMove hG U B)).A -
          (s.pullForms U (s.torusLiftT U) (F z)).A) ∧
      (F z).HasCurvatureMoveBound (S := s.fine) hG
        (plusDomain A X') (j + 1) U QB.βd ρ B ∧
      AnalyticAt ℂ (fun H ↦ restrictForm s.fine (plusDomain A X')
        ((F z).curvatureMove hG U H).A) B ∧
      AnalyticAt ℂ (fun H ↦ ((F z).curvatureMove hG U H).K) B ∧
      AnalyticAt ℂ (fun H ↦ ((F z).curvatureMove hG U H).ψ) B ∧
      AnalyticAt ℂ (fun H ↦ ((F z).curvatureMove hG U H).p) B := by
  obtain ⟨a, c₁₅, hS⟩ := exists_spaceStabilityConstants hG R P hP
  obtain ⟨C, c, hR⟩ := exists_regularAverageConstants (G := G) R.L
  have ha : 0 < min a (spaceStabilityC13 N / 2) := lt_min hS.1 (half_pos spaceStabilityC13_pos)
  obtain ⟨d, hd, move⟩ := exists_moved_families_threshold hG R hL P
    (hS.mono ha (min_le_left _ _) hS.2.1 le_rfl) (min_le_right _ _)
  exact ⟨min a (spaceStabilityC13 N / 2), c₁₅, ⟨ha, min_le_right _ _⟩, hS.2.1, C, min c d,
    hR.one_le, ⟨lt_min hR.pos hd.1, (min_le_left _ _).trans hR.le_one⟩,
    (movedFamilyRadius_bounds hR.one_le hS.2.1 N).1, move hR⟩

end WilsonLoop

end CoreLean
