module

public import CoreLean.WilsonLoop.Core.TwoRunFields
public import CoreLean.WilsonLoop.Core.TwoRunLinearisingNumbers
import CoreLean.RetainedLandauDivergenceInverse
import CoreLean.WilsonLoop.Core.ParameterGradientFormula
import CoreLean.WilsonLoop.Core.ParameterGradientLocal
import CoreLean.WilsonLoop.Core.ParameterLineariseAnalytic
import CoreLean.WilsonLoop.Core.ParameterLineariseLocal
import CoreLean.WilsonLoop.Core.TwoRunOperatorDefects

/-!
# The linearising maps and the gradients of the two runs at a step

At a step of the two runs, for numbers `ν` with `ν.IsLinearising`, the linearising map `𝖣` of each
run is analytic at every one-form whose projection to `𝔤ᶜ` is smaller than the radius `a₃`, with one
quadratic bound for all steps.  So the formula for the gradient of a triple applies at the arguments
of the two runs, and the gradients are in divergence form there.

## Main statements

* `TwoRunStep.IsLinearising.exists_analyticAt_lineariseB`, `…lineariseA`: the analyticity of `𝖣` in
  run B and in run A, with the bound `‖𝖣(X)‖ ≤ K ‖X‖²`.
* `TwoRunStep.exists_mem_lieC_eqOn_bondsOf`: a form of run A cut off outside `Y(σ)`.
* `TwoRunStep.IsParameter.analyticAt_lineariseA_of_bondsOf`: the analyticity in run A from the
  values of the form on the bonds of `Y(σ)`.
* `TwoRunStep.IsParameter.isGradientSourceAt_runB_of_isLinearising` gives the representation
  at every bond of run B.
* `TwoRunStep.IsParameter.isGradientSourceAt_runA_of_isLinearising` gives it at interior bonds of
  `Y(σ)`, and `…runA_extend_of_isLinearising` at every bond for every extension from `Y(σ)`.
* `TwoRunStep.IsParameter.hasGradientSources_of_isLinearising` combines the three identities.

## Implementation notes

Every link in `G` stabilizes `𝔤ᶜ` under conjugation. This suffices for the gradient formula
even when `G` is disconnected. The local hypotheses on `Ũ` and `A''` in run A are confined to
the bonds of `Y(σ)`, since the curvature of `U^B` is controlled only in that region.

## References

* Supplement `lem:two-run-linearising`, `prop:two-run-gradients`, `eq:gradient-representation`.
* Core `prop:linearising-pair`, `def:operator-triple`, `eq:potential-gradients`.
-/

public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceIndex WalkLocal WalkFamilies SequenceOperators

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {hG : G.LieInput} {ν : TwoRunNumbers}

/-- The two conclusions below for one run, from the constants of the rows of `𝖢` and the numbers of
the families. -/
private theorem ParameterFamilies.analyticAt_linearise_of_isNumbersOf {c ε C₂ C₃ C_Q C_K : ℝ}
    (hε : 0 < ε) (hC₂ : 0 ≤ C₂) (hC₃ : 0 ≤ C₃)
    (hrow : HasRemainderRows hG ν.L c ε C₂ C₃ C_Q C_K) (hν : ν.IsLinearisingFor N c ε C₂ C₃)
    {T : SeqDom} {m n : ℕ} {E : ParameterFamilies T hG m n ν.κfam} {b b' : ℝ}
    (num : ν.IsNumbersOf E b) (h₃ : 3 ≤ T.mM) {Yc : Set (Tor (ellT T.L T.mT))}
    {σ : Finset (Tor (ellT T.L T.mT))} {s : Tor (ellT T.L T.mT) → ℂ} {Φ : Quad T N}
    (hdef : E.IsDefinedAt Yc σ s Φ) (htriple : E.IsTripleAt Yc σ s Φ b' ν.Bs ν.θ)
    {X : Form1 N (SequenceAverages.N0 T)}
    (hX : landauValueNorm (S := T) (fun _ ↦ 1) (-1) (retainedLieProjection hG X).val < ν.a₃) :
    AnalyticAt ℂ (E.linearise Yc σ s Φ) X ∧
      retainedTripleSetLayerNorm (ZSigma E.hD m n Yc σ) (fun _ ↦ 1) (E.linearise Yc σ s Φ X) ≤
        2 * ((C₂ + 1) * (ν.L : ℝ) ^ 2) *
          landauValueNorm (S := T) (fun _ ↦ 1) (-1) (retainedLieProjection hG X).val ^ 2 := by
  obtain ⟨hb, hlie⟩ := hν.rowBounds hrow num h₃ hdef
  have hrad := hν.a₃_lt
  have hsmall := hν.two_mul_a₃_le
  rw [← num.a₃_eq] at hX hrad hsmall
  rw [← num.L_eq] at hrad hsmall ⊢
  exact analyticAt_linearise_of_row_bounds hε hC₂ hC₃ hν.one_le_Bs ν.θ_pos.le hb htriple.bounds
    (fun A hA hsize ↦ (hlie A hA hsize).1) hrad hsmall hX

namespace TwoRunStep

/-- **The linearising map of run B is analytic below the radius `a₃`**, with a quadratic bound whose
constant depends on `ν` only (Supplement `lem:two-run-linearising`; Core `prop:linearising-pair`).
The form is read through its projection to `𝔤ᶜ`. -/
theorem IsLinearising.exists_analyticAt_lineariseB (hν : ν.IsLinearising hG) :
    ∃ K, 0 ≤ K ∧ ∀ (T : TwoRunStep hG ν) (Yc : Set (Tor (ellT T.A.L T.A.mT)))
      (σ : Finset (Tor (ellT T.A.L T.A.mT))) (s : Tor (ellT T.A.L T.A.mT) → ℂ),
      T.IsParameter Yc σ s → ∀ X : Form1 N (SequenceAverages.N0 T.shift.fine),
      landauValueNorm (S := T.shift.fine) (fun _ ↦ 1) (-1)
          (retainedLieProjection (S := T.shift.fine) hG X).val < ν.a₃ →
        AnalyticAt ℂ (T.famB.linearise Yc σ s T.quadB) X ∧
        retainedTripleSetLayerNorm (S := T.shift.fine) (T.zB Yc σ) (fun _ ↦ 1)
            (T.famB.linearise Yc σ s T.quadB X) ≤
          K * landauValueNorm (S := T.shift.fine) (fun _ ↦ 1) (-1)
            (retainedLieProjection (S := T.shift.fine) hG X).val ^ 2 := by
  obtain ⟨B⟩ := hν.exists_rowBounds
  have := B.C₂_nonneg
  exact ⟨2 * ((B.C₂ + 1) * (ν.L : ℝ) ^ 2), by positivity, fun T Yc σ s hs X hX ↦
    ParameterFamilies.analyticAt_linearise_of_isNumbersOf B.ε_pos B.C₂_nonneg B.C₃_nonneg
      B.rows B.linearising T.numB T.termsB.three_le hs.isDefinedAtB
      (T.tripleB Yc σ s hs ν.β₀ (Or.inr rfl)) hX⟩

/-- **The linearising map of run A is analytic below the radius `a₃`**, with a quadratic bound whose
constant depends on `ν` only (Supplement `lem:two-run-linearising`; Core `prop:linearising-pair`).
The form is read through its projection to `𝔤ᶜ`. -/
theorem IsLinearising.exists_analyticAt_lineariseA (hν : ν.IsLinearising hG) :
    ∃ K, 0 ≤ K ∧ ∀ (T : TwoRunStep hG ν) (Yc : Set (Tor (ellT T.A.L T.A.mT)))
      (σ : Finset (Tor (ellT T.A.L T.A.mT))) (s : Tor (ellT T.A.L T.A.mT) → ℂ),
      T.IsParameter Yc σ s → ∀ X : Form1 N (SequenceAverages.N0 T.A),
      landauValueNorm (S := T.A) (fun _ ↦ 1) (-1)
          (retainedLieProjection (S := T.A) hG X).val < ν.a₃ →
        AnalyticAt ℂ (T.famA.linearise Yc σ s T.quadA) X ∧
        retainedTripleSetLayerNorm (S := T.A) (T.zA Yc σ) (fun _ ↦ 1)
            (T.famA.linearise Yc σ s T.quadA X) ≤
          K * landauValueNorm (S := T.A) (fun _ ↦ 1) (-1)
            (retainedLieProjection (S := T.A) hG X).val ^ 2 := by
  obtain ⟨B⟩ := hν.exists_rowBounds
  have := B.C₂_nonneg
  exact ⟨2 * ((B.C₂ + 1) * (ν.L : ℝ) ^ 2), by positivity, fun T Yc σ s hs X hX ↦
    ParameterFamilies.analyticAt_linearise_of_isNumbersOf B.ε_pos B.C₂_nonneg B.C₃_nonneg
      B.rows B.linearising T.numA T.termsA.three_le hs.isDefinedAtA
      (T.tripleA Yc σ s hs ν.β (Or.inl rfl)) hX⟩

/-- **Cutting a form of run A off outside `Y(σ)`** (Supplement `lem:two-run-linearising`): a form
which has values in `𝔤ᶜ` and `a_n ‖X‖ ≤ r` on the bonds of `Y(σ)` agrees there with a form with
values in `𝔤ᶜ` and norm `‖·‖_{∞,(-1)}` at most `r`. -/
theorem exists_mem_lieC_eqOn_bondsOf (T : TwoRunStep hG ν) (Yc : Set (Tor (ellT T.A.L T.A.mT)))
    (σ : Finset (Tor (ellT T.A.L T.A.mT))) {X : Form1 N (SequenceAverages.N0 T.A)}
    (hX : ∀ μ, ∀ x ∈ bondsOf (T.sitesA Yc σ) μ, X μ x ∈ G.lieC) {r : ℝ} (hr₀ : 0 ≤ r)
    (hle : ∀ μ, ∀ x ∈ bondsOf (T.sitesA Yc σ) μ, T.spacing * ‖X μ x‖ ≤ r) :
    ∃ X₀ : Form1 N (SequenceAverages.N0 T.A), (∀ μ x, X₀ μ x ∈ G.lieC) ∧
      (∀ μ, ∀ x ∈ bondsOf (T.sitesA Yc σ) μ, X μ x = X₀ μ x) ∧
      landauValueNorm (S := T.A) (fun _ ↦ 1) (-1) X₀ ≤ r := by
  classical
  refine ⟨fun μ x ↦ if x ∈ bondsOf (T.sitesA Yc σ) μ then X μ x else 0, fun μ x ↦ ?_,
    fun μ x hx ↦ (ite_eq_left hx).symm, landauValueNorm_le _ _ _ fun μ x ↦ ?_⟩
  · dsimp only
    split_ifs with h
    exacts [hX μ x h, (G.lieCSubmodule hG).zero_mem]
  · simp only [landauSiteWeight, T.vectorBlockSpacing_A, neg_neg, Real.rpow_one, one_mul]
    split_ifs with hx
    · exact hle μ x hx
    · rwa [norm_zero, mul_zero]

section Analytic

variable {T : TwoRunStep hG ν} {Yc : Set (Tor (ellT T.A.L T.A.mT))}
  {σ : Finset (Tor (ellT T.A.L T.A.mT))} {s : Tor (ellT T.A.L T.A.mT) → ℂ}

/-- The linearising map of run B is analytic at a form with values in `𝔤ᶜ` whose field norm is below
`a₃` (Supplement `lem:two-run-linearising`). -/
theorem IsParameter.analyticAt_lineariseB_of_landauFieldNorm_lt (hs : T.IsParameter Yc σ s)
    (hν : ν.IsLinearising hG) {X : Form1 N (SequenceAverages.N0 T.shift.fine)}
    (hX : ∀ μ x, X μ x ∈ G.lieC)
    (hle : landauFieldNorm (S := T.shift.fine) T.quadB.U (fun _ ↦ 1) X < ν.a₃) :
    AnalyticAt ℂ (T.famB.linearise Yc σ s T.quadB) X := by
  obtain ⟨_, -, h⟩ := IsLinearising.exists_analyticAt_lineariseB hν
  refine (h T Yc σ s hs X ?_).1
  rw [retainedLieProjection_self (S := T.shift.fine) hG ⟨X, hX⟩]
  exact (le_max_left _ _).trans_lt hle

/-- The linearising map of run A is analytic at a form with values in `𝔤ᶜ` whose field norm is below
`a₃` (Supplement `lem:two-run-linearising`). -/
theorem IsParameter.analyticAt_lineariseA_of_landauFieldNorm_lt (hs : T.IsParameter Yc σ s)
    (hν : ν.IsLinearising hG) {X : Form1 N (SequenceAverages.N0 T.A)}
    (hX : ∀ μ x, X μ x ∈ G.lieC)
    (hle : landauFieldNorm (S := T.A) T.quadA.U (fun _ ↦ 1) X < ν.a₃) :
    AnalyticAt ℂ (T.famA.linearise Yc σ s T.quadA) X := by
  obtain ⟨_, -, h⟩ := IsLinearising.exists_analyticAt_lineariseA hν
  refine (h T Yc σ s hs X ?_).1
  rw [retainedLieProjection_self (S := T.A) hG ⟨X, hX⟩]
  exact (le_max_left _ _).trans_lt hle

/-- **The linearising map of run A is analytic at a form which is controlled in `Y(σ)` only**
(Supplement `lem:two-run-linearising`): on the bonds of `Y(σ)` the form has values in `𝔤ᶜ`, and
`a_n` times its norm is at most `r < a₃`. -/
theorem IsParameter.analyticAt_lineariseA_of_bondsOf (hs : T.IsParameter Yc σ s)
    (hν : ν.IsLinearising hG) {X : Form1 N (SequenceAverages.N0 T.A)}
    (hX : ∀ μ, ∀ x ∈ bondsOf (T.sitesA Yc σ) μ, X μ x ∈ G.lieC) {r : ℝ} (hr₀ : 0 ≤ r)
    (hr : r < ν.a₃) (hle : ∀ μ, ∀ x ∈ bondsOf (T.sitesA Yc σ) μ, T.spacing * ‖X μ x‖ ≤ r) :
    AnalyticAt ℂ (T.famA.linearise Yc σ s T.quadA) X := by
  obtain ⟨X₀, h₀, heq, hle₀⟩ := T.exists_mem_lieC_eqOn_bondsOf Yc σ hX hr₀ hle
  obtain ⟨_, -, h⟩ := IsLinearising.exists_analyticAt_lineariseA hν
  refine ParameterFamilies.analyticAt_linearise_congr T.termsA T.twelve_le_L
    ⟨fun _ _ ↦ rfl, fun _ _ _ _ ↦ ⟨rfl, rfl⟩, fun _ _ _ _ _ _ _ ↦ rfl⟩
    (X' := X₀) heq (h T Yc σ s hs X₀ ?_).1
  rw [retainedLieProjection_self (S := T.A) hG ⟨X₀, h₀⟩]
  exact hle₀.trans_lt hr

variable {A' : Form1 N (SequenceAverages.N0 T.shift.fine)}

/-- **The gradient of run B is in divergence form at every bond** (Supplement
`prop:two-run-gradients`, `eq:gradient-representation`), at a `𝔤ᶜ`-valued argument with
`‖A'‖^B_{∞,(-1)} < a₃`. -/
theorem IsParameter.isGradientSourceAt_runB_of_isLinearising
    (hs : T.IsParameter Yc σ s) (hν : ν.IsLinearising hG)
    (hA' : ∀ μ x, A' μ x ∈ G.lieC)
    (hle : landauValueNorm (S := T.shift.fine) (fun _ ↦ 1) (-1) A' < ν.a₃) (μ : Fin 4)
    (x : Site (SequenceAverages.N0 T.shift.fine)) :
    T.famB.IsGradientSourceAt Yc σ s T.quadB A' μ x := by
  obtain ⟨_, -, h⟩ := IsLinearising.exists_analyticAt_lineariseB hν
  refine T.famB.isGradientSourceAt_of_mem_lieCStabilizer Yc σ s T.quadB A'
    (fun i y ↦ GaugeGroup.carrier_le_lieCStabilizer (T.gauge i y)) hA'
    (h T Yc σ s hs A' ?_).1 μ x
  rwa [retainedLieProjection_self (S := T.shift.fine) hG ⟨A', hA'⟩]

/-- **The gradient of run A is in divergence form at every bond, for every extension from `Y(σ)`**
(Supplement `prop:two-run-gradients`, `eq:gradient-representation`) of `𝔮^A` to a quadruple whose
configuration is a gauge field, and of `A''` to a form with values in `𝔤ᶜ`.  The bound
`a_n ‖A''‖ ≤ r < a₃` on the bonds of `Y(σ)` is assumed here (expected from the proof of
`prop:two-run-gradients`). -/
theorem IsParameter.isGradientSourceAt_runA_extend_of_isLinearising
    (hs : T.IsParameter Yc σ s) (hν : ν.IsLinearising hG)
    {r : ℝ} (hr₀ : 0 ≤ r) (hr : r < ν.a₃)
    (hleA : ∀ μ, ∀ x ∈ bondsOf (T.sitesA Yc σ) μ,
      T.spacing * ‖T.shiftedArgument Yc σ s A' μ x‖ ≤ r)
    {Φ : Quad T.A N} {X : Form1 N (SequenceAverages.N0 T.A)}
    (hΦ : Φ.EqOn T.quadA (T.sitesA Yc σ)) (hU : LatticeKappa.IsGField G Φ.U)
    (hX : ∀ μ x, X μ x ∈ G.lieC)
    (hXA : ∀ μ, ∀ x ∈ bondsOf (T.sitesA Yc σ) μ, X μ x = T.shiftedArgument Yc σ s A' μ x)
    (μ : Fin 4) (x : Site (SequenceAverages.N0 T.A)) :
    T.famA.IsGradientSourceAt Yc σ s Φ X μ x :=
  T.famA.isGradientSourceAt_of_mem_lieCStabilizer Yc σ s Φ X
    (fun i y ↦ GaugeGroup.carrier_le_lieCStabilizer (hU i y)) hX
    (ParameterFamilies.analyticAt_linearise_congr T.termsA T.twelve_le_L hΦ hXA
      (hs.analyticAt_lineariseA_of_bondsOf hν (fun κ y hy ↦ hXA κ y hy ▸ hX κ y) hr₀ hr hleA)) μ x

/-- **The gradient of run A is in divergence form at the interior bonds of `Y(σ)`**, at the shifted
argument `A''` (Supplement `prop:two-run-gradients`, `eq:gradient-representation`). On the bonds
of `Y(σ)` the carrier condition on `Ũ`, Lie values of `A''` and the bound `a_n ‖A''‖ ≤ r < a₃`
are assumed here (expected from the proof of `prop:two-run-gradients`). -/
theorem IsParameter.isGradientSourceAt_runA_of_isLinearising
    (hs : T.IsParameter Yc σ s) (hν : ν.IsLinearising hG)
    (hU : ∀ μ, ∀ x ∈ bondsOf (T.sitesA Yc σ) μ, T.quadA.U μ x ∈ G.carrier)
    (hX : ∀ μ, ∀ x ∈ bondsOf (T.sitesA Yc σ) μ, T.shiftedArgument Yc σ s A' μ x ∈ G.lieC)
    {r : ℝ} (hr₀ : 0 ≤ r) (hr : r < ν.a₃)
    (hleA : ∀ μ, ∀ x ∈ bondsOf (T.sitesA Yc σ) μ,
      T.spacing * ‖T.shiftedArgument Yc σ s A' μ x‖ ≤ r)
    {μ : Fin 4} {x : Site (SequenceAverages.N0 T.A)}
    (hI : RetainedSmallField.IsInteriorBond T.A (T.sitesA Yc σ) μ x) :
    T.famA.IsGradientSourceAt Yc σ s T.quadA (T.shiftedArgument Yc σ s A') μ x := by
  have hP : ∀ μ, ∀ x ∈ bondsOf (T.sitesA Yc σ) μ,
      (retainedLieProjection (S := T.A) hG (T.shiftedArgument Yc σ s A')).val μ x =
        T.shiftedArgument Yc σ s A' μ x := fun ν y hy ↦ by
    rw [retainedLieProjection_apply]
    exact RelativeAverage.piProj_self hG (hX ν y hy)
  obtain ⟨B⟩ := hν.exists_rowBounds
  obtain ⟨hb, -⟩ := B.linearising.rowBounds B.rows T.numA T.termsA.three_le hs.isDefinedAtA
  refine ParameterFamilies.isGradientSourceAt_of_mem_lieCStabilizer_of_interior
    T.termsA T.twelve_le_L (fun b ↦ (hb b).analytic_zero.contDiffAt)
    (fun ν y hy ↦ GaugeGroup.carrier_le_lieCStabilizer (hU ν y hy)) hX
    (hs.analyticAt_lineariseA_of_bondsOf hν (fun μ x hx ↦ ?_) hr₀ hr fun μ x hx ↦ ?_) hI
  · rw [hP μ x hx]
    exact hX μ x hx
  · rw [hP μ x hx]
    exact hleA μ x hx

/-- **The gradients of both runs are in divergence form** (Supplement `prop:two-run-gradients`,
`eq:gradient-representation`), for a `𝔤ᶜ`-valued argument of run B with
`‖A'‖^B_{∞,(-1)} < a₃`. On the bonds of `Y(σ)` the carrier condition on `Ũ`, Lie values of `A''`
and the bound `a_n ‖A''‖ ≤ r < a₃` are assumed here (expected from the proof of
`prop:two-run-gradients`). -/
theorem IsParameter.hasGradientSources_of_isLinearising
    (hs : T.IsParameter Yc σ s) (hν : ν.IsLinearising hG)
    (hA' : ∀ μ x, A' μ x ∈ G.lieC)
    (hleB : landauValueNorm (S := T.shift.fine) (fun _ ↦ 1) (-1) A' < ν.a₃)
    (hU : ∀ μ, ∀ x ∈ bondsOf (T.sitesA Yc σ) μ, T.quadA.U μ x ∈ G.carrier)
    (hX : ∀ μ, ∀ x ∈ bondsOf (T.sitesA Yc σ) μ, T.shiftedArgument Yc σ s A' μ x ∈ G.lieC)
    {r : ℝ} (hr₀ : 0 ≤ r) (hr : r < ν.a₃)
    (hleA : ∀ μ, ∀ x ∈ bondsOf (T.sitesA Yc σ) μ,
      T.spacing * ‖T.shiftedArgument Yc σ s A' μ x‖ ≤ r) :
    T.HasGradientSources Yc σ s A' where
  runA _ _ hI := hs.isGradientSourceAt_runA_of_isLinearising hν hU hX hr₀ hr hleA hI
  runA_extend _ _ hΦ hV hX' hXA μ x :=
    hs.isGradientSourceAt_runA_extend_of_isLinearising hν hr₀ hr hleA hΦ hV hX' hXA μ x
  runB μ x := hs.isGradientSourceAt_runB_of_isLinearising hν hA' hleB μ x

/-! ### Specializations to the connected groups of Core `def:group`

Keep the closedness and connectedness arguments for callers using the earlier signatures. -/

/-- Supplement `eq:gradient-representation` in run B for closed connected groups,
under the hypotheses of `isGradientSourceAt_runB_of_isLinearising`. -/
@[deprecated IsParameter.isGradientSourceAt_runB_of_isLinearising +typeChanged
    (since := "2027-01-01"),
  deprecated_arg hGc _hGc (since := "2027-01-01"),
  deprecated_arg hconn _hconn (since := "2027-01-01")]
theorem IsParameter.isGradientSourceAt_runB (hs : T.IsParameter Yc σ s) (hν : ν.IsLinearising hG)
    (_hGc : IsClosed G.mats) (_hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ))
    (hA' : ∀ μ x, A' μ x ∈ G.lieC)
    (hle : landauValueNorm (S := T.shift.fine) (fun _ ↦ 1) (-1) A' < ν.a₃) (μ : Fin 4)
    (x : Site (SequenceAverages.N0 T.shift.fine)) :
    T.famB.IsGradientSourceAt Yc σ s T.quadB A' μ x :=
  hs.isGradientSourceAt_runB_of_isLinearising hν hA' hle μ x

/-- Supplement `eq:gradient-representation` for all run A extensions in closed connected groups,
under the hypotheses of `isGradientSourceAt_runA_extend_of_isLinearising`. -/
@[deprecated IsParameter.isGradientSourceAt_runA_extend_of_isLinearising +typeChanged
    (since := "2027-01-01"),
  deprecated_arg hGc _hGc (since := "2027-01-01"),
  deprecated_arg hconn _hconn (since := "2027-01-01")]
theorem IsParameter.isGradientSourceAt_runA_extend (hs : T.IsParameter Yc σ s)
    (hν : ν.IsLinearising hG) (_hGc : IsClosed G.mats)
    (_hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ))
    {r : ℝ} (hr₀ : 0 ≤ r) (hr : r < ν.a₃)
    (hleA : ∀ μ, ∀ x ∈ bondsOf (T.sitesA Yc σ) μ,
      T.spacing * ‖T.shiftedArgument Yc σ s A' μ x‖ ≤ r)
    {Φ : Quad T.A N} {X : Form1 N (SequenceAverages.N0 T.A)}
    (hΦ : Φ.EqOn T.quadA (T.sitesA Yc σ)) (hU : LatticeKappa.IsGField G Φ.U)
    (hX : ∀ μ x, X μ x ∈ G.lieC)
    (hXA : ∀ μ, ∀ x ∈ bondsOf (T.sitesA Yc σ) μ, X μ x = T.shiftedArgument Yc σ s A' μ x)
    (μ : Fin 4) (x : Site (SequenceAverages.N0 T.A)) :
    T.famA.IsGradientSourceAt Yc σ s Φ X μ x :=
  hs.isGradientSourceAt_runA_extend_of_isLinearising hν hr₀ hr hleA hΦ hU hX hXA μ x

/-- Supplement `eq:gradient-representation` at interior bonds in run A for closed connected groups,
under the hypotheses of `isGradientSourceAt_runA_of_isLinearising`. -/
@[deprecated IsParameter.isGradientSourceAt_runA_of_isLinearising +typeChanged
    (since := "2027-01-01"),
  deprecated_arg hGc _hGc (since := "2027-01-01"),
  deprecated_arg hconn _hconn (since := "2027-01-01")]
theorem IsParameter.isGradientSourceAt_runA (hs : T.IsParameter Yc σ s) (hν : ν.IsLinearising hG)
    (_hGc : IsClosed G.mats) (_hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ))
    (hU : ∀ μ, ∀ x ∈ bondsOf (T.sitesA Yc σ) μ, T.quadA.U μ x ∈ G.carrier)
    (hX : ∀ μ, ∀ x ∈ bondsOf (T.sitesA Yc σ) μ, T.shiftedArgument Yc σ s A' μ x ∈ G.lieC)
    {r : ℝ} (hr₀ : 0 ≤ r) (hr : r < ν.a₃)
    (hleA : ∀ μ, ∀ x ∈ bondsOf (T.sitesA Yc σ) μ,
      T.spacing * ‖T.shiftedArgument Yc σ s A' μ x‖ ≤ r)
    {μ : Fin 4} {x : Site (SequenceAverages.N0 T.A)}
    (hI : RetainedSmallField.IsInteriorBond T.A (T.sitesA Yc σ) μ x) :
    T.famA.IsGradientSourceAt Yc σ s T.quadA (T.shiftedArgument Yc σ s A') μ x :=
  hs.isGradientSourceAt_runA_of_isLinearising hν hU hX hr₀ hr hleA hI

/-- Supplement `eq:gradient-representation` in both runs for closed connected groups,
under the hypotheses of `hasGradientSources_of_isLinearising`. -/
@[deprecated IsParameter.hasGradientSources_of_isLinearising +typeChanged
    (since := "2027-01-01"),
  deprecated_arg hGc _hGc (since := "2027-01-01"),
  deprecated_arg hconn _hconn (since := "2027-01-01")]
theorem IsParameter.hasGradientSources (hs : T.IsParameter Yc σ s) (hν : ν.IsLinearising hG)
    (_hGc : IsClosed G.mats) (_hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ))
    (hA' : ∀ μ x, A' μ x ∈ G.lieC)
    (hleB : landauValueNorm (S := T.shift.fine) (fun _ ↦ 1) (-1) A' < ν.a₃)
    (hU : ∀ μ, ∀ x ∈ bondsOf (T.sitesA Yc σ) μ, T.quadA.U μ x ∈ G.carrier)
    (hX : ∀ μ, ∀ x ∈ bondsOf (T.sitesA Yc σ) μ, T.shiftedArgument Yc σ s A' μ x ∈ G.lieC)
    {r : ℝ} (hr₀ : 0 ≤ r) (hr : r < ν.a₃)
    (hleA : ∀ μ, ∀ x ∈ bondsOf (T.sitesA Yc σ) μ,
      T.spacing * ‖T.shiftedArgument Yc σ s A' μ x‖ ≤ r) :
    T.HasGradientSources Yc σ s A' :=
  hs.hasGradientSources_of_isLinearising hν hA' hleB hU hX hr₀ hr hleA

end Analytic

end TwoRunStep

end CoreLean.WilsonLoop
