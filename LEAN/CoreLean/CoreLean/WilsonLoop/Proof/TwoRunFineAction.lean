module

public import CoreLean.WilsonLoop.Core.ParameterFieldLipschitz
public import CoreLean.WilsonLoop.Core.TwoRunParameterFieldReal
public import CoreLean.WilsonLoop.Core.TwoRunCubeComplex
public import CoreLean.WilsonLoop.Core.TwoRunCubeLipschitz
public import CoreLean.WilsonLoop.Core.TwoRunFieldA
public import CoreLean.WilsonLoop.Core.TwoRunFields
public import CoreLean.WilsonLoop.Core.TwoRunLinearisingNumbers
public import CoreLean.KindsTriple
public import CoreLean.WilsonLoop.Core.TwoRunOperatorDefects
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Complex.TwoConstants
import CoreLean.WilsonLoop.Core.TensorDivergenceNear
import CoreLean.WilsonLoop.Core.TwoRunCubeWeight
import CoreLean.WilsonLoop.Core.TwoRunCurlDefect
import CoreLean.WilsonLoop.Core.TwoRunFirstAverageRegion
import CoreLean.WilsonLoop.Core.TwoRunGradientBounds
import CoreLean.WilsonLoop.Core.TwoRunGradientDefectSum
import CoreLean.WilsonLoop.Core.TwoRunProductDefect
import CoreLean.WilsonLoop.Core.TwoRunWeightCutoff
import CoreLean.WilsonLoop.Core.TwoRunResidualTerms
import CoreLean.WilsonLoop.Core.TwoRunShiftedArgument
import CoreLean.WilsonLoop.Core.TwoRunShiftedConditions
import CoreLean.WilsonLoop.Core.TwoRunValueDefect
import CoreLean.WilsonLoop.Proof.TwoRunArtefactBound
import CoreLean.WilsonLoop.Proof.TwoRunAverageReal

/-!
# The fine action of two runs

For a step of two runs (`TwoRunStep`) the operators with parameters, the gradients of the
potentials, the parameter fields and the functions `f_□` of the cubes of the two runs differ by
`ε_n = (a₀/a_n)^{γ_u}`.

## Main statements

* `TwoRunStep.exists_hasCloseOperators`: Supplement `lem:two-run-parameter-operators`, from the
  bounds for `H`, `H₀` (`TwoRunStep.exists_normA_lift_sub_le`) and for `G̃`
  (`TwoRunStep.exists_normA_green_sub_le`).
* `TwoRunStep.exists_hasCloseGradients`: Supplement `prop:two-run-gradients`.
* `TwoRunStep.exists_hasCloseFields`: Supplement `prop:two-run-parameter-fields`.
* `TwoRunStep.exists_norm_cubeAction_sub_phiBox_averagedField_le`: the function `f^B_□` against
  `Φ^A_□(Y(𝓗^B))`, by Supplement `lem:artefact-increment`.
* `TwoRunStep.exists_norm_cubeAction_sub_le`, `TwoRunStep.exists_norm_cubeAction_sub_le_complex`:
  the estimates of Supplement `prop:two-run-remainder`(ii), (iii), for the functions of the data
  `𝔟`.

## Implementation notes

* The constants are chosen after the numbers `ν` and before the step, so they do not depend on the
  spacings, the torus, the block size `M`, or the quadruple.  The source lets the constant of
  `lem:two-run-parameter-operators` depend on `L`, `G`, `M_w`, `γ`, `β` and `κ₁`, and the others on
  `L`, `G`, `β` and `κ₁` only.  `exists_twoRunNumbers` (`Proof/TwoRunSelection.lean`) chooses `ν`
  from `L`, `G`, `β`, `M_w` and `κ₁`, with `M_w` at a lower bound which depends on `L`, `G` and `β`;
  with this choice the constants depend on `L`, `G`, `β` and `κ₁` only.  The number `ν.γ` is the
  threshold of the local domains, and the size of the second entry is the field `TwoRunData.γ`.
* **The numbers of the linearising map.**  The theorems which involve the linearising maps `𝖣` of
  the two runs assume `ν.IsLinearising hG`: `c_□` is below the threshold of the remainder rows, and
  `a₃` below the radius of Core `prop:linearising-pair` at the bound `B_s`.  The source chooses its
  numbers so (`def:two-run-step`(i), the proof of `lem:two-run-linearising`), and
  `exists_twoRunNumbers_isLinearising` states that there are such numbers.  For other `ν` the
  function `ParameterFamilies.linearise` is some solution in the ball of radius `a₃`, which need not
  be the analytic one.
* **The domains of `prop:two-run-gradients`.**  The representation and the bounds of the sources are
  stated in `Y(σ)` (`HasGradientSources`, `HasGradientBounds`), and their versions near `Z(σ)`,
  which the comparison of the two runs reads, are derived (`HasGradientSources.runA_of_dist`,
  `HasGradientBounds.sourceB`).
* In `prop:two-run-remainder` the field `A` of the unit lattice enters the functions `f_□` through
  the data `𝔟` only.  The statements here are in `𝔟`; `Proof/TwoRunRemainder.lean` has part (i) of
  the proposition and the parts (ii), (iii) in the field `A`.

## References

* Supplement `def:two-run-step`, `lem:two-run-parameter-operators`, `lem:two-run-linearising`,
  `prop:two-run-gradients`, `prop:two-run-parameter-fields`, `lem:artefact-increment`,
  `prop:two-run-remainder`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop.TwoRunStep

open Lattices SequenceAverages SequenceIndex MultiscaleAverages WalkLocal WalkFamilies PairConcrete
  LatticePaths RegularAverages

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {hG : G.LieInput} {ν : TwoRunNumbers}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "lg" => fun W : (Matrix (Fin N) (Fin N) ℂ)ˣ ↦ LogM (W : Matrix (Fin N) (Fin N) ℂ)

/-! ### The operators with parameters -/

variable (hG ν) in
/-- **Supplement `lem:two-run-parameter-operators`, the operators with parameters of two runs**:
`Q₁H^B(s) - H^A(s)`, `Q₁H₀^B(s) - H₀^A(s)` and the defect of `G̃` are at most `C_po ε_n`.  The
statement on `Π(0, 0, p')` is `SeqDom.IsLocalShift.sourceMap_one_form`, and (T1)-(T3) are fields of
the step (`TwoRunFamilies.IsStepAt.tripleA`, `TwoRunFamilies.IsStepAt.tripleB`).

The differences are the sums of the defects of the terms, whose block norms are bounded as those of
the sum of the terms of one run (`exists_normA_lift_sub_le`, `exists_normA_green_sub_le`). -/
theorem exists_hasCloseOperators :
    ∃ C, 0 ≤ C ∧ ∀ (T : TwoRunStep hG ν) (Yc : Set (Tor (ellT T.A.L T.A.mT)))
      (σ : Finset (Tor (ellT T.A.L T.A.mT))) (s : Tor (ellT T.A.L T.A.mT) → ℂ),
      T.IsParameter Yc σ s → T.HasCloseOperators Yc σ s (C * T.ε) := by
  obtain ⟨C₁, hC₁, H₁⟩ := exists_normA_lift_sub_le hG ν
  obtain ⟨C₂, hC₂, H₂⟩ := exists_normA_green_sub_le hG ν
  refine ⟨max C₁ C₂, le_max_of_le_left hC₁, fun T Yc σ s hs ↦ ?_⟩
  have hε := T.ε_pos.le
  have hl (η : retainedTripleSetRows (S := T.shift.fine) (T.zB Yc σ) → Mat) :
      0 ≤ retainedTripleSetLayerNorm (S := T.shift.fine) (T.zB Yc σ) (fun _ ↦ 1) η :=
    retainedTripleSetLayerNorm_nonneg _ _ (fun _ ↦ zero_le_one) η
  refine ⟨fun η ↦ (H₁ T Yc σ s hs η).1.trans ?_, fun η ↦ (H₁ T Yc σ s hs η).2.trans ?_,
    fun 𝔰 h𝔰 ↦ (H₂ T Yc σ s hs 𝔰 h𝔰).trans ?_⟩
  · have := hl η
    gcongr
    exact le_max_left _ _
  · have := hl η
    gcongr
    exact le_max_left _ _
  · have := sourceNorm_nonneg (S := T.shift.fine)
      (retainedTripleSetEnlargement (S := T.shift.fine) (T.zB Yc σ)) T.quadB.U
      (fun _ ↦ one_pos) ν.β₀ 𝔰
    gcongr
    exact le_max_right _ _

/-! ### The gradients -/

variable (hG ν) in
/-- **The gradients of the two runs in divergence form**, Supplement `prop:two-run-gradients`, the
representation `eq:gradient-representation`. This is the real-parameter specialization of
`exists_hasGradientSources_of_isClosed`. The general proof needs neither `∀ c ∈ σ, (s c).im = 0`
nor `∀ μ x, A' μ x ∈ 𝔤`. Here we use only the latter, to deduce `∀ μ x, A' μ x ∈ 𝔤ᶜ`. -/
theorem exists_hasGradientSources (hGc : IsClosed G.mats) (hν : ν.IsLinearising hG) :
    ∃ r > 0, ∀ (T : TwoRunStep hG ν), T.α + T.γ ≤ r → ∀ (Yc : Set (Tor (ellT T.A.L T.A.mT)))
      (σ : Finset (Tor (ellT T.A.L T.A.mT))) (s : Tor (ellT T.A.L T.A.mT) → ℂ),
      T.IsParameter Yc σ s → (∀ c ∈ σ, (s c).im = 0) →
      ∀ A' : Form1 N (SequenceAverages.N0 T.shift.fine),
        (∀ μ x, A' μ x ∈ G.lie) → T.normB A' ≤ r → T.HasGradientSources Yc σ s A' := by
  obtain ⟨c, hc, H⟩ := exists_hasGradientSources_of_isClosed hG hGc hν
  refine ⟨c, hc, fun T hT Yc σ s hs _ A' hA' ↦ ?_⟩
  exact H T ((le_add_of_nonneg_right T.γ_nonneg).trans hT) Yc σ s hs A'
    (fun μ x ↦ G.lie_subset_lieC (hA' μ x))

variable (hG ν) in
/-- **The bounds of the gradients of the two runs**, Supplement `prop:two-run-gradients`,
`eq:two-run-gradients`. -/
theorem exists_hasGradientBounds (hGc : IsClosed G.mats) (hν : ν.IsLinearising hG) :
    ∃ r > 0, ∃ C, 0 ≤ C ∧ ∀ (T : TwoRunStep hG ν), T.α + T.γ ≤ r →
      ∀ (Yc : Set (Tor (ellT T.A.L T.A.mT))) (σ : Finset (Tor (ellT T.A.L T.A.mT)))
        (s : Tor (ellT T.A.L T.A.mT) → ℂ), T.IsParameter Yc σ s → (∀ c ∈ σ, (s c).im = 0) →
      ∀ A' : Form1 N (SequenceAverages.N0 T.shift.fine),
        (∀ μ x, A' μ x ∈ G.lie) → T.normB A' ≤ r →
          T.HasGradientBounds Yc σ s A' (C * (T.α + T.γ + T.normB A')) := by
  obtain ⟨r₁, hr₁, C₁, hC₁, H₁⟩ := exists_curlB_le hG ν hν
  obtain ⟨r₂, hr₂, C₂, hC₂, H₂⟩ := exists_valueB_le hG ν hν
  obtain ⟨r₃, hr₃, C₃, hC₃, H₃⟩ := exists_curlA_le hG ν hGc hν
  obtain ⟨r₄, hr₄, C₄, hC₄, H₄⟩ := exists_valueA_le hG ν hGc hν
  refine ⟨min (min r₁ r₂) (min r₃ r₄), by positivity, C₁ + C₂ + C₃ + C₄, by positivity,
    fun T hT Yc σ s hs him A' hA' hle ↦ ?_⟩
  obtain ⟨⟨hT₁, hT₂⟩, hT₃, hT₄⟩ : (_ ∧ _) ∧ _ ∧ _ := by simpa only [le_min_iff] using hT
  obtain ⟨⟨h₁, h₂⟩, h₃, h₄⟩ : (_ ∧ _) ∧ _ ∧ _ := by simpa only [le_min_iff] using hle
  have hδ : 0 ≤ T.α + T.γ + T.normB A' :=
    add_nonneg (add_nonneg T.α_nonneg T.γ_nonneg) (T.normB_nonneg A')
  have hC {C : ℝ} (h : C ≤ C₁ + C₂ + C₃ + C₄) := mul_le_mul_of_nonneg_right h hδ
  exact
    { curlB := fun μ μ' ↦ (H₁ T hT₁ Yc σ s hs him A' hA' h₁ μ μ').trans (hC (by linarith))
      valueB := fun μ ↦ (H₂ T hT₂ Yc σ s hs him A' hA' h₂ μ).trans (hC (by linarith))
      curlA := fun μ μ' x hx ↦ (H₃ T hT₃ Yc σ s hs him A' hA' h₃ μ μ' x hx).trans
        (hC (by linarith))
      valueA := fun μ x hx ↦ (H₄ T hT₄ Yc σ s hs him A' hA' h₄ μ x hx).trans (hC (by linarith)) }

theorem HasGradientDefect.mono {T : TwoRunStep hG ν} {Yc : Set (Tor (ellT T.A.L T.A.mT))}
    {σ : Finset (Tor (ellT T.A.L T.A.mT))} {s : Tor (ellT T.A.L T.A.mT) → ℂ}
    {A' : Form1 N (SequenceAverages.N0 T.shift.fine)} {δ δ' : ℝ}
    (h : T.HasGradientDefect Yc σ s A' δ) (hδ : δ ≤ δ') : T.HasGradientDefect Yc σ s A' δ' := by
  obtain ⟨𝔱, h𝔱, h_eq, h_le⟩ := h
  exact ⟨𝔱, h𝔱, h_eq, h_le.trans hδ⟩

variable (hG ν) in
/-- **The difference of the gradients of the two runs is a small source**, Supplement
`prop:two-run-gradients`, `eq:two-run-gradient-triple`. -/
theorem exists_hasGradientDefect (hGc : IsClosed G.mats) (hν : ν.IsLinearising hG) :
    ∃ r > 0, ∃ C, 0 ≤ C ∧ ∀ (T : TwoRunStep hG ν), T.α + T.γ ≤ r →
      ∀ (Yc : Set (Tor (ellT T.A.L T.A.mT))) (σ : Finset (Tor (ellT T.A.L T.A.mT)))
        (s : Tor (ellT T.A.L T.A.mT) → ℂ), T.IsParameter Yc σ s → (∀ c ∈ σ, (s c).im = 0) →
      ∀ A' : Form1 N (SequenceAverages.N0 T.shift.fine),
        (∀ μ x, A' μ x ∈ G.lie) → T.normB A' ≤ r →
          T.HasGradientDefect Yc σ s A' (C * T.ε * (T.α + T.γ + T.normB A')) := by
  obtain ⟨D, hD, hclose⟩ := exists_hasCloseOperators hG ν
  obtain ⟨c₁, hc₁, C₁, hC₁, H₁⟩ := exists_curl_defect hG hGc hν hD
  obtain ⟨c₂, hc₂, C₂, hC₂, H₂⟩ := exists_value_defect hG hGc hν hD
  obtain ⟨c₃, hc₃, C₃, hC₃, H₃⟩ := exists_isTensorFormNear_productDefect hG hGc hν hD
  obtain ⟨c₄, hc₄, C₄, hC₄, H₄⟩ := exists_source_of_isTensorFormNear hG ν hGc
  refine ⟨min (min c₁ c₂) (min (min c₃ c₄) 1), by positivity, C₁ + C₂ + 3 * (C₄ * C₃),
    by positivity, fun T hT Yc σ s hs him A' hA' hr ↦ ?_⟩
  simp only [le_min_iff] at hT hr
  have hα := T.α_nonneg
  have hγ := T.γ_nonneg
  have hε := T.ε_pos
  have hr₀ := T.normB_nonneg A'
  have hx₀ : 0 < a0 T.A / T.spacing := div_pos (a0_pos T.A) T.spacing_pos
  have hcl := hclose T Yc σ s hs
  -- The supported sources for the first entry and for the small part of the value entry.
  obtain ⟨K, hK, hKn, hKe⟩ := H₁ T (by linarith) Yc σ s hs him hcl A' hA' (by linarith)
  obtain ⟨p, hp, hpn, hpe⟩ := H₂ T (by linarith) Yc σ s hs him hcl A' hA' (by linarith)
  have hsum : ((K, 0, p) : Form2 N (SequenceAverages.N0 T.A) × Form0 N (SequenceAverages.N0 T.A) ×
      Form1 N (SequenceAverages.N0 T.A)) = (K, 0, 0) + (0, 0, p) := by simp
  have hKp : RetainedTripleSetLieSource (S := T.A) (G := G)
      (ParameterFamilies.region T.A T.m T.n Yc σ) (K, 0, p) := hsum ▸ hK.add hG hp
  have hKpn := (retainedTripleSetSourceNorm_add_le (K, 0, 0) (0, 0, p) T.quadA.U
    (fun _ ↦ zero_le_one) ν.β).trans (add_le_add hKn hpn)
  rw [← hsum] at hKpn
  -- The local products have the form `eq:tensor-form`, hence a supported source.
  obtain ⟨t, ht, htn, hte⟩ := H₄ T (by linarith) Yc σ s hs (T.productDefect Yc σ s A')
    (B := C₃ * T.normB A' * (T.α + T.normB A'))
    (η := a0 T.A / T.spacing + T.ε * T.normB A') (by positivity) (by positivity)
    fun x₀ ⟨q, hq, hd⟩ ↦ by
      obtain ⟨v, -, h⟩ := H₃ T (by linarith) Yc σ s hs him hcl A' hA' (by linarith) x₀
        ⟨q, zA_subset_zB hs hq, hd⟩
      exact ⟨v, h⟩
  refine (T.hasGradientDefect_of_split K p (T.productDefect Yc σ s A') hKp hKpn
    (fun μ x hx ↦ ⟨hKe μ x hx, hpe μ x hx⟩) ⟨t, ht, htn, hte⟩).mono ?_
  -- The sizes: `(a₀/a_n)^{1-β}`, `a₀/a_n` and `ε_n r` are at most `ε_n`.
  have e₁ : (a0 T.A / T.spacing) ^ (1 - ν.β) ≤ T.ε :=
    Real.rpow_le_rpow_of_exponent_ge hx₀ ((div_le_one T.spacing_pos).2 T.a0_le_spacing)
      ν.γu_le_one_sub_β
  have e₂ : a0 T.A / T.spacing ≤ T.ε := T.a0_div_spacing_le_ε
  have e₃ : T.ε * T.normB A' ≤ T.ε := mul_le_of_le_one_right hε.le (by linarith)
  have hB : C₃ * T.normB A' * (T.α + T.normB A') ≤ C₃ * (T.α + T.γ + T.normB A') := by
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hC₃
    nlinarith
  calc _ ≤ C₁ * T.ε * (T.α + T.γ + T.normB A') + C₂ * T.ε * (T.α + T.γ + T.normB A') +
        C₄ * (C₃ * (T.α + T.γ + T.normB A')) * (3 * T.ε) := by
        gcongr
        · linarith
        · linarith
    _ = _ := by ring

theorem HasGradientBounds.mono {T : TwoRunStep hG ν} {Yc : Set (Tor (ellT T.A.L T.A.mT))}
    {σ : Finset (Tor (ellT T.A.L T.A.mT))} {s : Tor (ellT T.A.L T.A.mT) → ℂ}
    {A' : Form1 N (SequenceAverages.N0 T.shift.fine)} {C C' : ℝ}
    (h : T.HasGradientBounds Yc σ s A' C) (hC : C ≤ C') : T.HasGradientBounds Yc σ s A' C' where
  curlB μ μ' := (h.curlB μ μ').trans hC
  valueB μ := (h.valueB μ).trans hC
  curlA μ μ' x hx := (h.curlA μ μ' x hx).trans hC
  valueA μ x hx := (h.valueA μ x hx).trans hC

variable (hG ν) in
/-- **Supplement `prop:two-run-gradients`, the gradients of two runs.**  For `α + γ ≤ r_g` and a
`1`-form `A'` of run B with values in `𝔤` and `r = ‖A'‖^B_{1,β₀} ≤ r_g`, the gradients
`𝖭^B(A')` and `𝖭^A(A'')` are in divergence form with sources of the size `α + γ + r`, and the
sources differ by a source of the size `ε_n (α + γ + r)`. -/
theorem exists_hasCloseGradients (hGc : IsClosed G.mats) (hν : ν.IsLinearising hG) :
    ∃ r > 0, ∃ C, 0 ≤ C ∧ ∀ (T : TwoRunStep hG ν), T.α + T.γ ≤ r →
      ∀ (Yc : Set (Tor (ellT T.A.L T.A.mT))) (σ : Finset (Tor (ellT T.A.L T.A.mT)))
        (s : Tor (ellT T.A.L T.A.mT) → ℂ), T.IsParameter Yc σ s → (∀ c ∈ σ, (s c).im = 0) →
      ∀ A' : Form1 N (SequenceAverages.N0 T.shift.fine),
        (∀ μ x, A' μ x ∈ G.lie) → T.normB A' ≤ r → T.HasCloseGradients Yc σ s A' C := by
  obtain ⟨r₁, hr₁, H₁⟩ := exists_hasGradientSources hG ν hGc hν
  obtain ⟨r₂, hr₂, C₂, hC₂, H₂⟩ := exists_hasGradientBounds hG ν hGc hν
  obtain ⟨r₃, hr₃, C₃, hC₃, H₃⟩ := exists_hasGradientDefect hG ν hGc hν
  refine ⟨min r₁ (min r₂ r₃), lt_min hr₁ (lt_min hr₂ hr₃), max C₂ C₃, le_max_of_le_left hC₂, ?_⟩
  intro T hT Yc σ s hs hre A' hA' hr
  obtain ⟨hT₁, hT₂, hT₃⟩ : _ ∧ _ ∧ _ := by simpa only [le_min_iff] using hT
  obtain ⟨h₁, h₂, h₃⟩ : _ ∧ _ ∧ _ := by simpa only [le_min_iff] using hr
  have h₀ : 0 ≤ T.α + T.γ + T.normB A' :=
    add_nonneg (add_nonneg T.α_nonneg T.γ_nonneg) (T.normB_nonneg _)
  have hε := T.ε_pos.le
  refine ⟨H₁ T hT₁ Yc σ s hs hre A' hA' h₁, (H₂ T hT₂ Yc σ s hs hre A' hA' h₂).mono ?_,
    (H₃ T hT₃ Yc σ s hs hre A' hA' h₃).mono ?_⟩
  · gcongr
    exact le_max_left _ _
  · gcongr
    exact le_max_right _ _

/-! ### The parameter fields -/

variable (hG ν) in
/-- **The bound of the field of run B**, Supplement `prop:two-run-parameter-fields`, the first
step of the proof (Core `eq:triple-fixed-bounds` at the exponent `β₀`). -/
theorem exists_normB_fieldB_le :
    ∃ c > 0, ∃ C, 0 ≤ C ∧ ∀ (T : TwoRunStep hG ν), T.α + T.γ ≤ c →
      ∀ (Yc : Set (Tor (ellT T.A.L T.A.mT))) (σ : Finset (Tor (ellT T.A.L T.A.mT)))
        (s : Tor (ellT T.A.L T.A.mT) → ℂ) (𝔟 : LBond T.shift.fine → Mat),
      T.IsRealData Yc σ s 𝔟 → T.normData Yc σ 𝔟 ≤ c →
        T.normB (T.fieldB Yc σ s 𝔟) ≤ C * (T.normData Yc σ 𝔟 + T.γ) := by
  obtain ⟨c, hc, C, hC, H⟩ := exists_normB_fieldB_le_of_mem_lieC hG ν
  exact ⟨c, hc, C, hC, fun T hT Yc σ s 𝔟 h𝔟 ↦
    H T hT Yc σ s 𝔟 h𝔟.isParameter fun c hc ↦ G.lie_subset_lieC (h𝔟.mem c hc)⟩

variable (hG ν) in
/-- **The field of run B is real** (Supplement `prop:two-run-parameter-fields`): at real parameters
and data in `𝔤` the function `𝓗^B` has values in `𝔤`, because the operators of the triple are real
and the solution of the equation in the ball is unique. -/
theorem exists_fieldB_mem_lie :
    ∃ c > 0, ∀ (T : TwoRunStep hG ν), T.α + T.γ ≤ c →
      ∀ (Yc : Set (Tor (ellT T.A.L T.A.mT))) (σ : Finset (Tor (ellT T.A.L T.A.mT)))
        (s : Tor (ellT T.A.L T.A.mT) → ℂ) (𝔟 : LBond T.shift.fine → Mat),
      T.IsRealData Yc σ s 𝔟 → T.normData Yc σ 𝔟 ≤ c → ∀ μ x, T.fieldB Yc σ s 𝔟 μ x ∈ G.lie := by
  obtain ⟨c, hc, H⟩ := exists_isRealRemainderAt_quadB hG ν
  have hE := Real.exp_pos (112 * ν.κfam)
  refine ⟨min c (ν.c₁₂ / Real.exp (112 * ν.κfam)), lt_min hc (div_pos ν.c₁₂_pos hE), ?_⟩
  intro T hT Yc σ s 𝔟 h𝔟 hle
  have hα : T.α ≤ c := by linarith [T.γ_nonneg, hT.trans (min_le_left _ _)]
  have hs := h𝔟.isParameter
  refine ParameterFamilies.solution_mem_lie_of_isRealRemainderAt hs.isDefinedAtB
    (T.opsRealB Yc σ s hs h𝔟.im_eq_zero) T.gauge T.realB (H T hα Yc σ s hs)
    ⟨fun b hb ↦ G.lie_subset_lieC (h𝔟.mem b hb), ?_⟩ h𝔟.mem
  rw [one_mul, T.numB.c₁₂_eq, ← le_div_iff₀' hE]
  exact hle.trans (min_le_right _ _)

variable (hG ν) in
/-- **The function of run A depends on its source term with a bounded rate**, Core
`prop:triple-fixed-points`(iv), `eq:triple-solution-decay`, with the weight `1`, integrated along a
segment of source terms. -/
theorem exists_normA_solutionAt_sub_le :
    ∃ c > 0, ∃ C, 0 ≤ C ∧ ∀ (T : TwoRunStep hG ν), T.α + T.γ ≤ c →
      ∀ (Yc : Set (Tor (ellT T.A.L T.A.mT))) (σ : Finset (Tor (ellT T.A.L T.A.mT)))
        (s : Tor (ellT T.A.L T.A.mT) → ℂ) (𝔟 : LBond T.shift.fine → Mat),
      T.IsRealData Yc σ s 𝔟 → T.normData Yc σ 𝔟 ≤ c →
      ∀ R : retainedTripleFineSpace (S := T.A) hG (T.zA Yc σ), T.normA R.val ≤ c →
        T.normA ((T.famA.solutionAt Yc σ s T.quadA (T.shift.rowMap T.E_eq 𝔟)
          (T.famA.force Yc σ s T.quadA T.quadA.J - R)).val - T.fieldA Yc σ s 𝔟) ≤
            C * T.normA R.val := by
  obtain ⟨c₁, hc₁, C₁, hC₁, H₁⟩ := exists_normA_force_le hG ν
  obtain ⟨c₂, hc₂, C₂, hC₂, H₂⟩ := exists_normA_solutionAt_sub_solutionAt_le hG ν
  refine ⟨min c₁ (c₂ / (C₁ + 1)), by positivity, C₂, hC₂, ?_⟩
  intro T hT Yc σ s 𝔟 h𝔟 hle R hR
  have hs := h𝔟.isParameter
  have hmem (c : LBond T.shift.fine) (hc : c.1.2.1 ∈ T.zB Yc σ) := G.lie_subset_lieC (h𝔟.mem c hc)
  have hc : c₂ / (C₁ + 1) ≤ c₂ := div_le_self hc₂.le (by linarith)
  have hforce := H₁ T (hT.trans (min_le_left _ _)) Yc σ s hs
  -- the source term and the residual together are in the ball of the source terms
  have hsum : C₁ * T.γ + T.normA R.val ≤ c₂ := by
    have hγ : T.γ ≤ c₂ / (C₁ + 1) := by linarith [T.α_nonneg, min_le_right c₁ (c₂ / (C₁ + 1))]
    calc C₁ * T.γ + T.normA R.val ≤ C₁ * (c₂ / (C₁ + 1)) + c₂ / (C₁ + 1) :=
          add_le_add (mul_le_mul_of_nonneg_left hγ hC₁) (hR.trans (min_le_right _ _))
      _ = c₂ := by field_simp
  set 𝔣 := T.famA.force Yc σ s T.quadA T.quadA.J
  have hneg : T.normA (-R.val) = T.normA R.val := retainedTripleResponseNorm_neg (S := T.A) _ _ _ _
  have h𝔣 : T.normA (𝔣 - R).val ≤ c₂ := by
    rw [AddSubgroupClass.coe_sub, sub_eq_add_neg]
    refine (retainedTripleResponseNorm_add_le (S := T.A) _ _ (fun _ ↦ one_pos) _ _ _).trans ?_
    exact (add_le_add hforce hneg.le).trans hsum
  have hR₀ : 0 ≤ T.normA R.val := (landauFieldNorm_nonneg _ _ (fun _ ↦ zero_le_one) _).trans
    (retainedTripleResponseNorm_field_le (S := T.A) _ _ (fun _ ↦ one_pos) _ _)
  have key := H₂ T Yc σ s hs 𝔟 𝔟 hmem hmem (hle.trans ((min_le_right _ _).trans hc))
    (hle.trans ((min_le_right _ _).trans hc)) (𝔣 - R) 𝔣 h𝔣 (hforce.trans (by linarith))
  have h₀ : T.normData Yc σ (𝔟 - 𝔟) = 0 := by
    rw [sub_self]
    exact retainedTripleSetLayerNorm_zero (S := T.shift.fine) _ _
  rwa [h₀, zero_add, sub_sub_cancel_left, NegMemClass.coe_neg, hneg] at key

variable (hG ν) in
/-- **The average of the moved configuration of run B**, Supplement
`prop:two-run-parameter-fields`: `lem:moved-average` at the field `𝓗^B`. -/
theorem exists_movedAverageAt_fieldB (hGc : IsClosed G.mats) :
    ∃ c > 0, ∃ C, 0 ≤ C ∧ ∀ (T : TwoRunStep hG ν), T.α + T.γ ≤ c →
      ∀ (Yc : Set (Tor (ellT T.A.L T.A.mT))) (σ : Finset (Tor (ellT T.A.L T.A.mT)))
        (s : Tor (ellT T.A.L T.A.mT) → ℂ) (𝔟 : LBond T.shift.fine → Mat),
      T.IsRealData Yc σ s 𝔟 → T.normData Yc σ 𝔟 ≤ c →
      ∀ (μ : Fin 4) (y : Site (nn (hS T.A) T.A.mT (T.A.k + 1) 1)),
        boxR (up (hS T.A) T.A.mT (T.A.k + 1) 0 y) (loD (hS T.A)) (hiD (hS T.A) μ μ) ⊆
            T.shift.fine.ef ⁻¹' T.Y →
          MovedAverageAt (h := hS T.A) (m := T.A.mT) (k := T.A.k) G T.quadB.U (a0 T.shift.fine)
            T.spacing (T.fieldB Yc σ s 𝔟) μ y C C := by
  obtain ⟨c₁, hc₁, C₁, hC₁, H₁⟩ := exists_normB_fieldB_le hG ν
  obtain ⟨c₂, hc₂, C₂, hC₂, H₂⟩ := exists_movedAverageAt_of_landauValueNorm_le hG ν hGc
  have hc₃ := averageThreshold_pos G hGc ν.L
  refine ⟨min c₁ (min (averageThreshold G hGc ν.L) (c₂ / (2 * (C₁ + 1)))), by positivity, C₂, hC₂,
    ?_⟩
  intro T hT Yc σ s 𝔟 h𝔟 hle μ y hy
  obtain ⟨hT₁, hT₂, hT₃⟩ : _ ∧ _ ∧ _ := by simpa only [le_min_iff] using hT
  obtain ⟨hle₁, -, hle₃⟩ : _ ∧ _ ∧ _ := by simpa only [le_min_iff] using hle
  have hα := T.α_nonneg
  refine H₂ T (T.hasSmallPlaquettes_of_α_le (by linarith [T.γ_nonneg])) _
    ((T.landauValueNorm_le_normB _).trans ((H₁ T hT₁ Yc σ s 𝔟 h𝔟 hle₁).trans ?_)) μ y hy
  rw [le_div_iff₀ (by positivity)] at hT₃ hle₃
  nlinarith [T.γ_nonneg, T.normData_nonneg Yc σ 𝔟]

variable (hG ν) in
/-- **The average at the field of run B** (Supplement `prop:two-run-parameter-fields`).
For small real data, `𝓗^B` is real and the one-bond conclusions `MovedAverageAt` of
`lem:moved-average` hold at every bond starting in `Z^A(σ)`. The constants are
uniform in the step and the bond. -/
theorem exists_fieldB_mem_lie_and_movedAverageAt (hGc : IsClosed G.mats) :
    ∃ c > 0, ∃ C, 0 ≤ C ∧ ∀ (T : TwoRunStep hG ν), T.α + T.γ ≤ c →
      ∀ (Yc : Set (Tor (ellT T.A.L T.A.mT))) (σ : Finset (Tor (ellT T.A.L T.A.mT)))
        (s : Tor (ellT T.A.L T.A.mT) → ℂ)
        (𝔟 : LBond T.shift.fine → Matrix (Fin N) (Fin N) ℂ),
      T.IsRealData Yc σ s 𝔟 → T.normData Yc σ 𝔟 ≤ c →
        (∀ μ x, T.fieldB Yc σ s 𝔟 μ x ∈ G.lie) ∧
        ∀ (μ : Fin 4) (y : Site (nn (hS T.A) T.A.mT (T.A.k + 1) 1)),
          T.A.ef (y.cast (nn_succ_succ (hS T.A) T.A.mT T.A.k 0)) ∈ T.zA Yc σ →
          MovedAverageAt (h := hS T.A) (m := T.A.mT) (k := T.A.k) G T.quadB.U
            (a0 T.shift.fine) T.spacing (T.fieldB Yc σ s 𝔟) μ y C C := by
  obtain ⟨c₁, hc₁, hreal⟩ := exists_fieldB_mem_lie hG ν
  obtain ⟨c₂, hc₂, C, hC, hmove⟩ := exists_movedAverageAt_fieldB hG ν hGc
  refine ⟨min c₁ c₂, lt_min hc₁ hc₂, C, hC, ?_⟩
  intro T hT Yc σ s 𝔟 h𝔟 hb
  obtain ⟨hT₁, hT₂⟩ := le_min_iff.mp hT
  obtain ⟨hb₁, hb₂⟩ := le_min_iff.mp hb
  refine ⟨hreal T hT₁ Yc σ s 𝔟 h𝔟 hb₁, fun μ y hy ↦ ?_⟩
  exact hmove T hT₂ Yc σ s 𝔟 h𝔟 hb₂ μ y (h𝔟.isParameter.boxR_subset_preimage_Y μ y hy)

variable (hG ν) in
/-- **The averaged solution is a real retained field of run A** (Supplement
`prop:two-run-parameter-fields`). For small real data, the form `Y(𝓗^B)` of
`eq:moved-average-field` has values in `𝔤` everywhere and belongs to the retained space
on `Z^A(σ)`. This supplies the membership needed at the shifted argument of
`lem:two-run-linearising` before forming `eq:parameter-residual`. -/
theorem exists_averagedField_mem_lie (hGc : IsClosed G.mats) :
    ∃ c > 0, ∀ (T : TwoRunStep hG ν), T.α + T.γ ≤ c →
      ∀ (Yc : Set (Tor (ellT T.A.L T.A.mT))) (σ : Finset (Tor (ellT T.A.L T.A.mT)))
        (s : Tor (ellT T.A.L T.A.mT) → ℂ)
        (𝔟 : LBond T.shift.fine → Matrix (Fin N) (Fin N) ℂ),
      T.IsRealData Yc σ s 𝔟 → T.normData Yc σ 𝔟 ≤ c →
        (∀ μ x, T.averagedField Yc σ s 𝔟 μ x ∈ G.lie) ∧
        ∃ Y : retainedTripleFineSpace (S := T.A) hG (T.zA Yc σ),
          Y.val = T.averagedField Yc σ s 𝔟 := by
  obtain ⟨c, hc, C, -, H⟩ := exists_fieldB_mem_lie_and_movedAverageAt hG ν hGc
  refine ⟨c, hc, ?_⟩
  intro T hT Yc σ s 𝔟 h𝔟 hb
  obtain ⟨hreal, hmove⟩ := H T hT Yc σ s 𝔟 h𝔟 hb
  have hY : ∀ μ x, T.averagedField Yc σ s 𝔟 μ x ∈ G.lie := by
    intro μ x
    -- On retained bonds the first endpoint gives access to the whole averaging box.
    by_cases hx : x ∈ SequenceOperators.bondsOf (T.A.ef ⁻¹' T.zA Yc σ) μ
    · obtain ⟨y, rfl⟩ : ∃ y : Site (nn (hS T.A) T.A.mT (T.A.k + 1) 1),
          y.cast (nn_succ_succ (hS T.A) T.A.mT T.A.k 0) = x :=
        (Site.castEquiv (nn_succ_succ (hS T.A) T.A.mT T.A.k 0)).surjective x
      exact ((hmove μ y hx.1).real hreal).1
    -- On the other bonds the average vanishes by its support property.
    · rw [T.averagedField_apply_eq_zero 𝔟 hx]
      exact G.zero_mem_lie
  exact ⟨hY, T.exists_val_eq_averagedField Yc σ s 𝔟 fun μ x ↦ G.lie_subset_lieC (hY μ x)⟩

variable (hG ν) in
/-- **The residual**, Supplement `eq:parameter-residual`: the averaged field of run B is the
function of run A with the source term `𝔣^A - R`, and `‖R‖_{1,β} ≤ C ε_n (α + γ + ‖𝔟‖)`. -/
theorem exists_averagedField_eq_solutionAt (hGc : IsClosed G.mats) (hν : ν.IsLinearising hG) :
    ∃ c > 0, ∃ C, 0 ≤ C ∧ ∀ (T : TwoRunStep hG ν), T.α + T.γ ≤ c →
      ∀ (Yc : Set (Tor (ellT T.A.L T.A.mT))) (σ : Finset (Tor (ellT T.A.L T.A.mT)))
        (s : Tor (ellT T.A.L T.A.mT) → ℂ) (𝔟 : LBond T.shift.fine → Mat),
      T.IsRealData Yc σ s 𝔟 → T.normData Yc σ 𝔟 ≤ c →
      ∃ R : retainedTripleFineSpace (S := T.A) hG (T.zA Yc σ),
        T.normA R.val ≤ C * T.ε * (T.α + T.γ + T.normData Yc σ 𝔟) ∧
        T.averagedField Yc σ s 𝔟 = (T.famA.solutionAt Yc σ s T.quadA (T.shift.rowMap T.E_eq 𝔟)
          (T.famA.force Yc σ s T.quadA T.quadA.J - R)).val := by
  obtain ⟨D, hD, hop⟩ := exists_hasCloseOperators hG ν
  obtain ⟨r, hr, K, hK, hg⟩ := exists_hasCloseGradients hG ν hGc hν
  exact exists_averagedField_eq_solutionAt_of_quadratic hGc hν hD hr hK hop hg
    (exists_quadraticResponseCost_le hG hGc hν hD)

variable (hG ν) in
/-- **Supplement `prop:two-run-parameter-fields`, the parameter fields of two runs.**  For
`α + γ ≤ c_pf` and `𝔟` with values in `𝔤` and `‖𝔟‖_{∞,(-1)} ≤ c_pf`, the averaged field
`Y(𝓗^B)` of run B and the field `𝓗^A` of run A differ by at most `C_pf ε_n (α + γ + ‖𝔟‖)` in the
norm `‖·‖_{1,β}`. -/
theorem exists_hasCloseFields (hGc : IsClosed G.mats) (hν : ν.IsLinearising hG) :
    ∃ c > 0, ∃ C, 0 ≤ C ∧ ∀ (T : TwoRunStep hG ν), T.α + T.γ ≤ c →
      ∀ (Yc : Set (Tor (ellT T.A.L T.A.mT))) (σ : Finset (Tor (ellT T.A.L T.A.mT)))
        (s : Tor (ellT T.A.L T.A.mT) → ℂ) (𝔟 : LBond T.shift.fine → Mat),
      T.IsRealData Yc σ s 𝔟 → T.normData Yc σ 𝔟 ≤ c → T.HasCloseFields Yc σ s 𝔟 C := by
  obtain ⟨c₁, hc₁, C₁, hC₁, H₁⟩ := exists_normB_fieldB_le hG ν
  obtain ⟨c₂, hc₂, C₂, hC₂, H₂⟩ := exists_movedAverageAt_fieldB hG ν hGc
  obtain ⟨c₃, hc₃, C₃, hC₃, H₃⟩ := exists_averagedField_eq_solutionAt hG ν hGc hν
  obtain ⟨c₄, hc₄, C₄, hC₄, H₄⟩ := exists_normA_solutionAt_sub_le hG ν
  obtain ⟨c₅, hc₅, H₅⟩ := exists_fieldB_mem_lie hG ν
  refine ⟨min c₅ (min c₁ (min c₂ (min c₃ (min c₄ (c₄ / (2 * (C₃ + 1))))))), by positivity,
    max C₁ (max C₂ (C₄ * C₃)), le_max_of_le_left hC₁, ?_⟩
  intro T hT Yc σ s 𝔟 h𝔟 hle
  obtain ⟨hT, hle⟩ := And.intro (le_min_iff.1 hT) (le_min_iff.1 hle)
  have hmem := H₅ T hT.1 Yc σ s 𝔟 h𝔟 hle.1
  obtain ⟨hT₁, hT₂, hT₃, hT₄, hT₅⟩ : _ ∧ _ ∧ _ ∧ _ ∧ _ := by
    simpa only [le_min_iff] using hT.2
  obtain ⟨hle₁, hle₂, hle₃, hle₄, hle₅⟩ : _ ∧ _ ∧ _ ∧ _ ∧ _ := by
    simpa only [le_min_iff] using hle.2
  have hd := T.normData_nonneg Yc σ 𝔟
  have hγ := T.γ_nonneg
  have hα := T.α_nonneg
  have hε := T.ε_pos.le
  obtain ⟨R, hR, hY⟩ := H₃ T hT₃ Yc σ s 𝔟 h𝔟 hle₃
  -- The residual is in the ball of the source terms.
  have hRc : T.normA R.val ≤ c₄ := by
    have h₁ : T.α + T.γ + T.normData Yc σ 𝔟 ≤ c₄ / (C₃ + 1) := by
      have : c₄ / (C₃ + 1) = c₄ / (2 * (C₃ + 1)) + c₄ / (2 * (C₃ + 1)) := by field_simp; ring
      linarith
    calc T.normA R.val ≤ C₃ * 1 * (c₄ / (C₃ + 1)) :=
          hR.trans (by gcongr; exact T.ε_le_one)
      _ ≤ c₄ := by
          rw [mul_one, mul_div_assoc', div_le_iff₀ (by positivity)]
          nlinarith
  refine ⟨hmem, (H₁ T hT₁ Yc σ s 𝔟 h𝔟 hle₁).trans ?_, fun μ y hy ↦ ?_, ?_⟩
  · gcongr
    exact le_max_left _ _
  · exact (H₂ T hT₂ Yc σ s 𝔟 h𝔟 hle₂ μ y hy).mono (a0_pos _) T.spacing_pos
      (le_max_of_le_right (le_max_left _ _)) (le_max_of_le_right (le_max_left _ _))
  · rw [hY]
    calc _ ≤ C₄ * T.normA R.val := H₄ T hT₄ Yc σ s 𝔟 h𝔟 hle₄ R hRc
      _ ≤ C₄ * (C₃ * T.ε * (T.α + T.γ + T.normData Yc σ 𝔟)) := by gcongr
      _ = C₄ * C₃ * T.ε * (T.α + T.γ + T.normData Yc σ 𝔟) := by ring
      _ ≤ _ := by
          gcongr
          exact le_max_of_le_right (le_max_right _ _)

/-! ### The functions of the cubes -/

variable (hG ν) in
/-- **The increment of the blocking artefact at the parameter fields**, Supplement
`prop:two-run-remainder`(ii), from `lem:artefact-increment`: the function `f^B_□` is
`Φ^A_□(Y(𝓗^B))` up to `C M⁴ ε_n`, because
`f^B_□ - Φ^A_□(Y(𝓗^B)) = 𝔞_□(U^B) - 𝔞_□(e^{ia₋₁𝓗^B}U^B)`. -/
theorem exists_norm_cubeAction_sub_phiBox_averagedField_le (hGc : IsClosed G.mats) :
    ∃ c > 0, ∃ C, 0 ≤ C ∧ ∀ (T : TwoRunStep hG ν), T.α + T.γ ≤ c →
      ∀ (Yc : Set (Tor (ellT T.A.L T.A.mT))) (σ : Finset (Tor (ellT T.A.L T.A.mT)))
        (s : Tor (ellT T.A.L T.A.mT) → ℂ) (𝔟 : LBond T.shift.fine → Mat),
      T.IsRealData Yc σ s 𝔟 → T.normData Yc σ 𝔟 ≤ c → ∀ {q : ℕ} (k : Fin 4 → Fin q),
        ‖T.famB.cubeAction Yc σ s T.quadB k 𝔟 - DirectAction.phiBox
          (fun x ↦ StepCubes.cubeZeta (ellT T.A.L T.A.mT) (piSide (S := T.A) T.m T.n) k (T.A.ef x))
          T.quadA.U (a0 T.A) (T.averagedField Yc σ s 𝔟)‖ ≤ C * ((T.A.L : ℝ) ^ T.m) ^ 4 * T.ε := by
  obtain ⟨c₁, hc₁, C₁, hC₁, H₁⟩ := exists_normB_fieldB_le hG ν
  obtain ⟨c₂, hc₂, C₂, -, H₂⟩ := exists_movedAverageAt_fieldB hG ν hGc
  obtain ⟨c₃, hc₃, H₃⟩ := exists_fieldB_mem_lie hG ν
  obtain ⟨c₄, hc₄, C₄, hC₄, H₄⟩ := exists_norm_phiBox_averagedField_sub_le hG ν hGc
  obtain ⟨K, hK, hweight⟩ := StepCubes.exists_isLocalisedWeight_cubeZeta
  refine ⟨min (min c₁ c₂) (min c₃ (c₄ / (2 * (C₁ + 1)))), by positivity, C₄ * (K + 20),
    by positivity, ?_⟩
  intro T hT Yc σ s 𝔟 h𝔟 hle q k
  obtain ⟨⟨hT₁, hT₂⟩, hT₃, hT₄⟩ : (_ ∧ _) ∧ _ ∧ _ := by simpa only [le_min_iff] using hT
  obtain ⟨⟨hle₁, hle₂⟩, hle₃, hle₄⟩ : (_ ∧ _) ∧ _ ∧ _ := by simpa only [le_min_iff] using hle
  have ht := T.spacing_pos
  have hL : (1 : ℝ) ≤ T.A.L := by exact_mod_cast T.A.Lpos
  have hM : (1 : ℝ) ≤ (T.A.L : ℝ) ^ T.m := one_le_pow₀ hL
  -- the curvature and the field of run B are small
  have hsmall : T.α + T.normB (T.fieldB Yc σ s 𝔟) ≤ c₄ := by
    have hα := T.α_nonneg
    have hγ := T.γ_nonneg
    have hd := T.normData_nonneg Yc σ 𝔟
    calc _ ≤ T.α + C₁ * (T.normData Yc σ 𝔟 + T.γ) := by gcongr; exact H₁ T hT₁ Yc σ s 𝔟 h𝔟 hle₁
      _ ≤ (C₁ + 1) * (T.normData Yc σ 𝔟 + (T.α + T.γ)) := by nlinarith [mul_nonneg hC₁ hα]
      _ ≤ (C₁ + 1) * (c₄ / (2 * (C₁ + 1)) + c₄ / (2 * (C₁ + 1))) := by gcongr
      _ = c₄ := by field_simp; ring
  -- the weight of the cube of run B, which is that of run A at the centres of the blocks
  have hside : piSide (S := T.shift.fine) T.m (T.n + 1) = (T.A.L : ℝ) ^ T.m * T.spacing := by
    rw [piSide_fine_succ]
    simp only [piSide, RetainedSmallField.gridSide, Nat.cast_pow, spacing]
  have hw := (hweight T.shift.fine ((T.A.L : ℝ) ^ T.m * T.spacing) (by positivity) k).mono
    (Λ' := K / T.spacing) (a0_pos _).le (by gcongr; exact le_mul_of_one_le_left ht.le hM)
  have key := H₄ T h𝔟.isParameter (H₃ T hT₃ Yc σ s 𝔟 h𝔟 hle₃) (H₂ T hT₂ Yc σ s 𝔟 h𝔟 hle₂)
    hsmall (by positivity) hM hw
  have hcentre := funext (T.cubeZeta_fine_centre k)
  rw [hside] at hcentre
  rw [ParameterFamilies.cubeAction, hside, norm_sub_rev, ← hcentre]
  exact key

variable (hG ν) in
/-- **The cube function `Φ^A_□` is Lipschitz at the parameter fields**, Supplement
`prop:two-run-remainder`(ii) (the proof of Core `lem:remainder-local`), for the difference of
`Y(𝓗^B)` and `𝓗^A`. -/
theorem exists_norm_phiBox_averagedField_sub_cubeAction_le (hGc : IsClosed G.mats)
    (hν : ν.IsLinearising hG) :
    ∃ c > 0, ∃ C, 0 ≤ C ∧ ∀ (T : TwoRunStep hG ν), T.α + T.γ ≤ c →
      ∀ (Yc : Set (Tor (ellT T.A.L T.A.mT))) (σ : Finset (Tor (ellT T.A.L T.A.mT)))
        (s : Tor (ellT T.A.L T.A.mT) → ℂ) (𝔟 : LBond T.shift.fine → Mat),
      T.IsRealData Yc σ s 𝔟 → T.normData Yc σ 𝔟 ≤ c → ∀ {q : ℕ} (k : Fin 4 → Fin q),
        ‖DirectAction.phiBox
          (fun x ↦ StepCubes.cubeZeta (ellT T.A.L T.A.mT) (piSide (S := T.A) T.m T.n) k (T.A.ef x))
          T.quadA.U (a0 T.A) (T.averagedField Yc σ s 𝔟) -
            T.famA.cubeAction Yc σ s T.quadA k (T.shift.rowMap T.E_eq 𝔟)‖ ≤
          C * ((T.A.L : ℝ) ^ T.m) ^ 4 * T.ε := by
  obtain ⟨c₁, hc₁, C₁, hC₁, H₁⟩ := exists_hasCloseFields hG ν hGc hν
  obtain ⟨c₂, hc₂, C₂, hC₂, H₂⟩ := exists_normA_fieldA_le hG ν
  obtain ⟨c₃, hc₃, C₃, hC₃, H₃⟩ := exists_norm_phiBox_sub_le hG ν hGc
  refine ⟨min c₁ (min c₂ (min c₃ (c₃ / (2 * (C₁ + C₂ + 1))))), by positivity, C₃ * c₃,
    by positivity, ?_⟩
  intro T hT Yc σ s 𝔟 h𝔟 hle q k
  obtain ⟨hT₁, hT₂, hT₃, hT₄⟩ : _ ∧ _ ∧ _ ∧ _ := by simpa only [le_min_iff] using hT
  obtain ⟨hle₁, hle₂, -, hle₄⟩ : _ ∧ _ ∧ _ ∧ _ := by simpa only [le_min_iff] using hle
  have hα := T.α_nonneg
  have hγ := T.γ_nonneg
  have hd := T.normData_nonneg Yc σ 𝔟
  have hε := T.ε_pos.le
  have hsum : (C₁ + C₂ + 1) * (T.α + T.γ + T.normData Yc σ 𝔟) ≤ c₃ := by
    have h : c₃ / (2 * (C₁ + C₂ + 1)) + c₃ / (2 * (C₁ + C₂ + 1)) = c₃ / (C₁ + C₂ + 1) := by
      field_simp
      ring
    rw [← le_div_iff₀' (by positivity), ← h]
    linarith
  -- the field of run A is in the ball, and the difference of the fields is at most `c₃ ε_n`
  have hA : T.normA (T.fieldA Yc σ s 𝔟) ≤ c₃ := by
    refine (H₂ T hT₂ Yc σ s 𝔟 h𝔟.isParameter (fun c hc ↦ G.lie_subset_lieC (h𝔟.mem c hc))
      hle₂).2.trans (le_trans ?_ hsum)
    exact mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
  have hΔ : T.normA (T.averagedField Yc σ s 𝔟 - T.fieldA Yc σ s 𝔟) ≤ c₃ * T.ε :=
    calc _ ≤ C₁ * T.ε * (T.α + T.γ + T.normData Yc σ 𝔟) := (H₁ T hT₁ Yc σ s 𝔟 h𝔟 hle₁).dist_le
      _ = C₁ * (T.α + T.γ + T.normData Yc σ 𝔟) * T.ε := by ring
      _ ≤ _ := by
        gcongr
        exact le_trans (by gcongr; linarith) hsum
  have key := H₃ T hT₃ Yc σ s h𝔟.isParameter (T.fieldA Yc σ s 𝔟)
    (T.averagedField Yc σ s 𝔟 - T.fieldA Yc σ s 𝔟) (fun μ x hx ↦ by
      rw [Pi.sub_apply, Pi.sub_apply, T.averagedField_apply_eq_zero 𝔟 hx,
        T.fieldA_apply_eq_zero Yc σ s 𝔟 hx, sub_zero]) hA
    (hΔ.trans (mul_le_of_le_one_right hc₃.le T.ε_le_one)) k
  rw [add_sub_cancel] at key
  calc _ ≤ C₃ * ((T.A.L : ℝ) ^ T.m) ^ 4 *
        T.normA (T.averagedField Yc σ s 𝔟 - T.fieldA Yc σ s 𝔟) := key
    _ ≤ C₃ * ((T.A.L : ℝ) ^ T.m) ^ 4 * (c₃ * T.ε) := by gcongr
    _ = _ := by ring

variable (hG ν) in
/-- **Supplement `prop:two-run-remainder`(ii), the functions of the cubes of two runs at real
arguments**: `|f^B_□(s; 𝔟) - f^A_□(s; 𝔟)| ≤ C_rr M⁴ ε_n`. -/
theorem exists_norm_cubeAction_sub_le (hGc : IsClosed G.mats) (hν : ν.IsLinearising hG) :
    ∃ c > 0, ∃ C, 0 ≤ C ∧ ∀ (T : TwoRunStep hG ν), T.α + T.γ ≤ c →
      ∀ (Yc : Set (Tor (ellT T.A.L T.A.mT))) (σ : Finset (Tor (ellT T.A.L T.A.mT)))
        (s : Tor (ellT T.A.L T.A.mT) → ℂ) (𝔟 : LBond T.shift.fine → Mat),
      T.IsRealData Yc σ s 𝔟 → T.normData Yc σ 𝔟 ≤ c → ∀ {q : ℕ} (k : Fin 4 → Fin q),
        ‖T.famB.cubeAction Yc σ s T.quadB k 𝔟 -
          T.famA.cubeAction Yc σ s T.quadA k (T.shift.rowMap T.E_eq 𝔟)‖ ≤
            C * ((T.A.L : ℝ) ^ T.m) ^ 4 * T.ε := by
  obtain ⟨c₁, hc₁, C₁, hC₁, H₁⟩ :=
    exists_norm_cubeAction_sub_phiBox_averagedField_le hG ν hGc
  obtain ⟨c₂, hc₂, C₂, hC₂, H₂⟩ :=
    exists_norm_phiBox_averagedField_sub_cubeAction_le hG ν hGc hν
  refine ⟨min c₁ c₂, lt_min hc₁ hc₂, C₁ + C₂, add_nonneg hC₁ hC₂, ?_⟩
  intro T hT Yc σ s 𝔟 h𝔟 hle q k
  obtain ⟨hT₁, hT₂⟩ := le_min_iff.1 hT
  obtain ⟨hle₁, hle₂⟩ := le_min_iff.1 hle
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    ((add_le_add (H₁ T hT₁ Yc σ s 𝔟 h𝔟 hle₁ k) (H₂ T hT₂ Yc σ s 𝔟 h𝔟 hle₂ k)).trans_eq ?_)
  ring

variable (hG ν) in
/-- **Supplement `prop:two-run-remainder`(iii), the functions of the cubes of two runs at complex
arguments**: for `|s(Δ)| ≤ ¼ e^{κ₁}` and `𝔟` with values in `𝔤ᶜ`, `‖𝔟‖ ≤ ¼ c_rr`, the difference is
at most `C_rr M⁴ ε_n^{θ_c}`, by (ii) and `lem:two-constants-real`. -/
theorem exists_norm_cubeAction_sub_le_complex (hGc : IsClosed G.mats) (hν : ν.IsLinearising hG) :
    ∃ c > 0, ∃ C, 0 ≤ C ∧ ∀ (T : TwoRunStep hG ν), T.α + T.γ ≤ c →
      ∀ (Yc : Set (Tor (ellT T.A.L T.A.mT))) (σ : Finset (Tor (ellT T.A.L T.A.mT)))
        (s : Tor (ellT T.A.L T.A.mT) → ℂ) (𝔟 : LBond T.shift.fine → Mat),
      T.IsParameter Yc σ s → (∀ i ∈ σ, ‖s i‖ ≤ Real.exp ν.κ / 4) →
      (∀ i, i.1.2.1 ∈ T.zB Yc σ → 𝔟 i ∈ G.lieC) → T.normData Yc σ 𝔟 ≤ c / 4 →
      ∀ {q : ℕ} (k : Fin 4 → Fin q),
        ‖T.famB.cubeAction Yc σ s T.quadB k 𝔟 -
          T.famA.cubeAction Yc σ s T.quadA k (T.shift.rowMap T.E_eq 𝔟)‖ ≤
            C * ((T.A.L : ℝ) ^ T.m) ^ 4 * T.ε ^ Complex.twoConstantsExponent := by
  obtain ⟨c₁, hc₁, C₁, hC₁, H₁⟩ := exists_norm_cubeAction_sub_le hG ν hGc hν
  obtain ⟨c₂, hc₂, C₂, hC₂, H₂⟩ := exists_norm_cubeAction_le hG ν hGc
  have hN : 1 ≤ Real.sqrt N := Real.one_le_sqrt.2 (Nat.one_le_cast.2 (NeZero.pos N))
  have hE := Real.exp_pos (112 * ν.κfam)
  have hc₁₂ := ν.c₁₂_pos
  set r := min (min c₁ c₂) (ν.c₁₂ / Real.exp (112 * ν.κfam)) with hr
  have hr₀ : 0 < r := by positivity
  have hrN : r / Real.sqrt N ≤ r := div_le_self hr₀.le hN
  have hr₁ : r ≤ c₁ := (min_le_left _ _).trans (min_le_left _ _)
  have hr₂ : r ≤ c₂ := (min_le_left _ _).trans (min_le_right _ _)
  refine ⟨r / Real.sqrt N, by positivity, C₁ + 2 * C₂, by positivity, ?_⟩
  intro T hT Yc σ s 𝔟 hs hs₄ h𝔟 hle q k
  have hT' := hT.trans hrN
  refine (norm_cubeAction_sub_le_of_real k hr₀ ((le_div_iff₀' hE).1 (min_le_right _ _))
    (fun s 𝔟 hs h𝔟 h ↦ H₂ T (hT'.trans hr₂) Yc σ s 𝔟 hs h𝔟 (h.trans hr₂) k)
    (fun s 𝔟 h𝔟 h ↦ H₁ T (hT'.trans hr₁) Yc σ s 𝔟 h𝔟 (h.trans hr₁) k) hs hs₄ h𝔟 hle).trans ?_
  -- `(C₁ M⁴ ε)^θ (2 C₂ M⁴)^{1-θ} ≤ (C₁ + 2 C₂) M⁴ ε^θ`
  have hθ := Complex.twoConstantsExponent_pos
  have hθ' := Complex.twoConstantsExponent_lt_one
  have hε := T.ε_pos.le
  set V := ((T.A.L : ℝ) ^ T.m) ^ 4
  have hV : 0 ≤ V := by positivity
  rw [Real.mul_rpow (by positivity) hε, mul_right_comm]
  refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hε _)
  calc (C₁ * V) ^ Complex.twoConstantsExponent *
        (2 * (C₂ * V)) ^ (1 - Complex.twoConstantsExponent)
      ≤ ((C₁ + 2 * C₂) * V) ^ Complex.twoConstantsExponent *
        ((C₁ + 2 * C₂) * V) ^ (1 - Complex.twoConstantsExponent) := by
        have h₁ : C₁ * V ≤ (C₁ + 2 * C₂) * V := by gcongr; linarith
        have h₂ : 2 * (C₂ * V) ≤ (C₁ + 2 * C₂) * V := by rw [← mul_assoc]; gcongr; linarith
        have := sub_pos.2 hθ'
        gcongr
    _ = (C₁ + 2 * C₂) * V := by
        rw [← Real.rpow_add' (by positivity) (by simp), add_sub_cancel, Real.rpow_one]

end CoreLean.WilsonLoop.TwoRunStep
