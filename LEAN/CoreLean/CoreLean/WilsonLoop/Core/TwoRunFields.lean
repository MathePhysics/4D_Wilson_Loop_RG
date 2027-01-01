module

public import CoreLean.WilsonLoop.Core.BackgroundFieldNorm
public import CoreLean.WilsonLoop.Core.ConeAveragesCongr
public import CoreLean.WilsonLoop.Core.LandauLinePairDomain
public import CoreLean.WilsonLoop.Core.TripleSetNorm
public import CoreLean.WilsonLoop.Core.TwoRunStep

/-!
# The functions with parameters of two runs

The operators, the gradients and the parameter fields of the two runs of a step (`TwoRunStep`), and
the predicates which say that they are close.

## Main definitions

* `TwoRunStep.shiftError`, `TwoRunStep.shiftedArgument`: `e_T(A')` and `A'' = Q₁A' + e_T(A')`.
* `TwoRunStep.averagedField`: the averaged field `Y(𝓗^B)`.
* `TwoRunStep.HasCloseOperators`, `TwoRunStep.HasCloseGradients`, `TwoRunStep.HasCloseFields`: the
  conclusions of Supplement `lem:two-run-parameter-operators`, `prop:two-run-gradients` and
  `prop:two-run-parameter-fields`, at one centre and parameters.

## Main statements

* `TwoRunStep.exists_hasSum_lift`, `TwoRunStep.exists_hasSum_lift₀`,
  `TwoRunStep.exists_hasSum_green`: the differences of the operators of the two runs are the sums of
  the defects of the terms, for every source in divergence form.
* `TwoRunStep.HasGradientSources.runA_of_dist`, `TwoRunStep.HasGradientBounds.sourceB`,
  `TwoRunStep.HasGradientBounds.runA_of_mem_enlargement`: the representation and the bounds of the
  gradients near `Z(σ)`, from those in `Y(σ)`.
* `TwoRunStep.averagedField_apply_eq_zero`: the averaged field `Y(𝓗^B)` is supported on the bonds
  of `Z(σ)`, by the margin between the first cubes of the walks and the boundary of `Z(σ)`.

## References

* Supplement `def:two-run-step`, `lem:two-run-parameter-operators`, `lem:two-run-linearising`,
  `prop:two-run-gradients`, `prop:two-run-parameter-fields`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop.TwoRunStep

open Lattices SequenceAverages SequenceIndex MultiscaleAverages WalkBridge WalkLocal WalkFamilies
  PairConcrete LatticePaths RegularAverages RelativeAverage

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {hG : G.LieInput} {ν : TwoRunNumbers}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "lg" => fun W : (Matrix (Fin N) (Fin N) ℂ)ˣ ↦ LogM (W : Matrix (Fin N) (Fin N) ℂ)

/-! ### The norms and the sets of the two runs -/

section Defs

variable (T : TwoRunStep hG ν)

/-- The norm `‖·‖_{1,β}` of the `1`-forms of run A. -/
def normA (A : Form1 N (SequenceAverages.N0 T.A)) : ℝ :=
  retainedTripleResponseNorm (S := T.A) T.quadA.U (fun _ ↦ 1) ν.β A

/-- The norm `‖·‖^B_{1,β₀}` of the `1`-forms of run B. -/
def normB (A : Form1 N (SequenceAverages.N0 T.shift.fine)) : ℝ :=
  retainedTripleResponseNorm (S := T.shift.fine) T.quadB.U (fun _ ↦ 1) ν.β₀ A

variable (Yc : Set (Tor (ellT T.A.L T.A.mT))) (σ : Finset (Tor (ellT T.A.L T.A.mT)))
  (s : Tor (ellT T.A.L T.A.mT) → ℂ)

/-- The set `Z(σ)`, formed with the cubes of the walks of run A. -/
abbrev zA : Set (Tor (ellT T.A.L T.A.mT)) := ZSigma T.famA.hD T.m T.n Yc σ

/-- The set `Z(σ)`, formed with the cubes of the walks of run B. -/
abbrev zB : Set (Tor (ellT T.shift.fine.L T.shift.fine.mT)) := ZSigma T.famB.hD T.m (T.n + 1) Yc σ

/-- The triple `(H^A(s), H^A₀(s), G̃^A(s))`. -/
abbrev opsA : RetainedTripleSetOperators (S := T.A) hG (T.zA Yc σ) :=
  T.famA.operators Yc σ s T.quadA

/-- The triple `(H^B(s), H^B₀(s), G̃^B(s))`. -/
abbrev opsB : RetainedTripleSetOperators (S := T.shift.fine) hG (T.zB Yc σ) :=
  T.famB.operators Yc σ s T.quadB

/-- The norm `‖𝔟‖_{∞,(-1)}` of the data at the bonds which begin in `Z(σ)`. -/
def normData (𝔟 : LBond T.shift.fine → Mat) : ℝ :=
  retainedTripleSetLayerNorm (S := T.shift.fine) (T.zB Yc σ) (fun _ ↦ 1) (rowsOf _ 𝔟)

/-- A function on the bonds of `Γ_n` in `Z(σ)`, read in run A. -/
def rowsA (η : retainedTripleSetRows (S := T.shift.fine) (T.zB Yc σ) → Mat) :
    retainedTripleSetRows (S := T.A) (T.zA Yc σ) → Mat :=
  rowsOf _ (T.shift.rowMap T.E_eq (extRows (S := T.shift.fine) _ η))

/-! ### The conclusions -/

/-- **The operators with parameters of the two runs are close** (Supplement
`eq:two-run-parameter-operators`), with the number `δ` for `C_po ε_n`. -/
structure HasCloseOperators (δ : ℝ) : Prop where
  /-- `‖(Q₁H^B(s) - H^A(s))η‖_{1,β} ≤ δ ‖η‖_{∞,(-1)}`. -/
  lift : ∀ η, T.normA (T.shift.fieldMap T.quadB.U ((T.opsB Yc σ s).H η).val -
    ((T.opsA Yc σ s).H (T.rowsA Yc σ η)).val) ≤
      δ * retainedTripleSetLayerNorm (S := T.shift.fine) (T.zB Yc σ) (fun _ ↦ 1) η
  /-- `‖(Q₁H₀^B(s) - H₀^A(s))η‖_{1,β} ≤ δ ‖η‖_{∞,(-1)}`. -/
  lift₀ : ∀ η, T.normA (T.shift.fieldMap T.quadB.U ((T.opsB Yc σ s).H₀ η).val -
    ((T.opsA Yc σ s).H₀ (T.rowsA Yc σ η)).val) ≤
      δ * retainedTripleSetLayerNorm (S := T.shift.fine) (T.zB Yc σ) (fun _ ↦ 1) η
  /-- `‖Q₁G̃^B(s)f^B_𝔰 - G̃^A(s)f^A_{Π𝔰}‖_{1,β} ≤ δ ‖𝔰‖^B_{β₀,1}`, for every source `𝔰` on the
  lattice of run B with values in `𝔤ᶜ`.  The norm is that of `𝔰` on the enlargement of `Z(σ)`, on
  which the two currents read `𝔰`. -/
  green : ∀ 𝔰, RetainedTripleLieSource (S := T.shift.fine) G 𝔰 →
    T.normA (T.shift.fieldMap T.quadB.U ((T.opsB Yc σ s).green (retainedTripleCompress
        (S := T.shift.fine) hG _ (retainedTripleSource (S := T.shift.fine) T.quadB.U 𝔰))).val -
      ((T.opsA Yc σ s).green (retainedTripleCompress (S := T.A) hG _
        (retainedTripleSource (S := T.A) T.quadA.U (T.shift.sourceMap T.quadB.U 𝔰)))).val) ≤
      δ * retainedTripleSetSourceNorm (S := T.shift.fine)
        (retainedTripleSetEnlargement (S := T.shift.fine) (T.zB Yc σ)) T.quadB.U (fun _ ↦ 1) ν.β₀ 𝔰

variable (A' : Form1 N (SequenceAverages.N0 T.shift.fine))

/-- The remainder `r₁(A^B)` at `A^B = T^B(A')` (Supplement `eq:moved-average-field`). -/
def firstRemainderB : Form1 N (SequenceAverages.N0 T.A) :=
  firstRemainder (h := hS T.A) (m := T.A.mT) (k := T.A.k) T.quadB.U (a0 T.shift.fine)
    (T.famB.unshift Yc σ s T.quadB A')

/-- **`e_T(A') = -(Q₁H^B(s) - H^A(s))ν^B + (1 - H^A(s)Q^A) r₁(A^B)`**, with `ν^B = 𝖣^B(A')` and
`A^B = T^B(A')` (Supplement `eq:shifted-argument`). -/
def shiftError : Form1 N (SequenceAverages.N0 T.A) :=
  -(T.shift.fieldMap T.quadB.U
        ((T.opsB Yc σ s).H (T.famB.linearise Yc σ s T.quadB A')).val -
      ((T.opsA Yc σ s).H (T.rowsA Yc σ (T.famB.linearise Yc σ s T.quadB A'))).val) +
    (T.firstRemainderB Yc σ s A' - ((T.opsA Yc σ s).H (rowsOf _ (Qseq T.A (fun _ ↦ True) lg
      T.quadA.U (T.firstRemainderB Yc σ s A')))).val)

/-- **The shifted argument** `A'' = Q₁A' + e_T(A')` (Supplement `eq:shifted-argument`). -/
def shiftedArgument : Form1 N (SequenceAverages.N0 T.A) :=
  T.shift.fieldMap T.quadB.U A' + T.shiftError Yc σ s A'

/-- The source `(K^A, 0, p^A)` of the gradient of run A at `A''` (Supplement
`eq:gradient-representation`). -/
def gradientSourceA : Form2 N (SequenceAverages.N0 T.A) × Form0 N (SequenceAverages.N0 T.A) ×
    Form1 N (SequenceAverages.N0 T.A) :=
  T.famA.gradientSource Yc σ s T.quadA (T.shiftedArgument Yc σ s A')

/-- The source `(K^B, 0, p^B)` of the gradient of run B at `A'` (Supplement
`eq:gradient-representation`). -/
def gradientSourceB : Form2 N (SequenceAverages.N0 T.shift.fine) ×
    Form0 N (SequenceAverages.N0 T.shift.fine) × Form1 N (SequenceAverages.N0 T.shift.fine) :=
  T.famB.gradientSource Yc σ s T.quadB A'

/-- The sites of run A in `Y(σ)`. -/
abbrev sitesA : Set (Site (SequenceAverages.N0 T.A)) :=
  T.A.ef ⁻¹' ParameterFamilies.region T.A T.m T.n Yc σ

/-- The sites of run B in `Y(σ)`. -/
abbrev sitesB : Set (Site (SequenceAverages.N0 T.shift.fine)) :=
  T.shift.fine.ef ⁻¹' ParameterFamilies.region T.A T.m T.n Yc σ

/-- **The gradients are in divergence form** (Supplement `eq:gradient-representation`):
`𝖭^X(A'_X) = D^* K^X + p^X` in `Y(σ)`.

In run B the configuration `U^B` is a gauge field and `A'` has values in `𝔤` at all bonds, so the
identity is stated at all bonds.  In run A the configuration `Ũ` and the form `A''` are controlled
in `Y(σ)` only.  The identity is stated for them at the interior bonds of `Y(σ)`, where `D^*K` is
formed in `Y(σ)` (Core `def:local-divergence-form`).  At the other bonds of `Y(σ)` the two sides
are formed with values outside `Y(σ)`, and the identity is stated for every quadruple `Φ` and every
form `X` which extend `𝔮^A` and `A''` from `Y(σ)`, where the configuration of `Φ` is a gauge field
and `X` has values in `𝔤ᶜ` at all bonds.  The entries `(K, ψ, p)` of `Φ` are free outside `Y(σ)`. -/
structure HasGradientSources : Prop where
  /-- The representation in run A, at `A''`, on the interior bonds of `Y(σ)`. -/
  runA : ∀ μ x, RetainedSmallField.IsInteriorBond T.A (T.sitesA Yc σ) μ x →
    T.famA.IsGradientSourceAt Yc σ s T.quadA (T.shiftedArgument Yc σ s A') μ x
  /-- The representation in run A for the extensions of `𝔮^A` and `A''`, at all bonds. -/
  runA_extend : ∀ (Φ : Quad T.A N) (X : Form1 N (SequenceAverages.N0 T.A)),
    Φ.EqOn T.quadA (T.sitesA Yc σ) → LatticeKappa.IsGField G Φ.U → (∀ μ x, X μ x ∈ G.lieC) →
    (∀ μ, ∀ x ∈ SequenceOperators.bondsOf (T.sitesA Yc σ) μ,
      X μ x = T.shiftedArgument Yc σ s A' μ x) →
    ∀ μ x, T.famA.IsGradientSourceAt Yc σ s Φ X μ x
  /-- The representation in run B, at `A'`, at all bonds. -/
  runB : ∀ μ x, T.famB.IsGradientSourceAt Yc σ s T.quadB A' μ x

/-- The set of the first ends of the plaquettes `p_{μμ'}` of run B in `Y(σ)`. -/
def plaquettesB (μ μ' : Fin 4) : Set (Tor (ellT T.A.L T.A.mT)) :=
  T.shift.fine.ef '' {x | PlaqIn (T.sitesB Yc σ) μ μ' x}

/-- The set of the first ends of the interior bonds of run B in `Y(σ)` in the direction `μ`. -/
def interiorBondsB (μ : Fin 4) : Set (Tor (ellT T.A.L T.A.mT)) :=
  T.shift.fine.ef '' {x | RetainedSmallField.IsInteriorBond T.shift.fine (T.sitesB Yc σ) μ x}

/-- **The bounds of the sources of the gradients** (Supplement `eq:two-run-gradients`), with the
number `C` for `C_g (α + γ + r)`, in `Y(σ)`: the bounds of `K^X` at the plaquettes of `Y(σ)`, for
each component, and those of `p^X` at the interior bonds of `Y(σ)`.

The curvature of `U^B` is bounded at the plaquettes of `Y(σ)` only.  The values of `K^X` at a
plaquette which leaves `Y(σ)`, and those of `p^X` at a bond on such a plaquette, are formed with the
curvature there, and no bound is stated for them. -/
structure HasGradientBounds (C : ℝ) : Prop where
  /-- The norm of the component `K^B_{μμ'}` at the plaquettes of `Y(σ)` is at most `C`. -/
  curlB : ∀ μ μ', retainedTripleSetHolder (S := T.shift.fine) (T.plaquettesB Yc σ μ μ') T.quadB.U
    (fun _ ↦ 1) ν.β₀ (-2) (fun _ : Unit ↦ (T.gradientSourceB Yc σ s A').1 μ μ') ≤ C
  /-- The norm of the component `p^B_μ` at the interior bonds of `Y(σ)` is at most `C`. -/
  valueB : ∀ μ, retainedTripleSetValue (S := T.shift.fine) (T.interiorBondsB Yc σ μ)
    (fun _ ↦ 1) (-3) (fun _ : Unit ↦ (T.gradientSourceB Yc σ s A').2.2 μ) ≤ C
  /-- `a_n² ‖K^A‖_∞ ≤ C`. -/
  curlA : ∀ μ μ' x, PlaqIn (T.sitesA Yc σ) μ μ' x →
    T.spacing ^ 2 * ‖(T.gradientSourceA Yc σ s A').1 μ μ' x‖ ≤ C
  /-- `a_n³ ‖p^A‖_∞ ≤ C`. -/
  valueA : ∀ μ x, RetainedSmallField.IsInteriorBond T.A (T.sitesA Yc σ) μ x →
    T.spacing ^ 3 * ‖(T.gradientSourceA Yc σ s A').2.2 μ x‖ ≤ C

/-- **The gradients of the two runs differ by a small source** (Supplement
`eq:two-run-gradient-triple`), with the number `δ` for `C_g ε_n (α + γ + r)`: a triple `𝔱` in `Y(σ)`
with values in `𝔤ᶜ` whose `1`-form is `f^A_{Π(K^B, 0, p^B)} - f^A_{(K^A, 0, p^A)}` within the
distance `4a₀` of `Z(σ)`. -/
def HasGradientDefect (δ : ℝ) : Prop :=
  ∃ 𝔱, RetainedTripleSetLieSource (S := T.A) (G := G)
      (ParameterFamilies.region T.A T.m T.n Yc σ) 𝔱 ∧
    (∀ μ x, (∃ z ∈ T.zA Yc σ, dist (T.A.ef x) z ≤ 4 * a0 T.A) →
      retainedTripleSource (S := T.A) T.quadA.U 𝔱 μ x =
        retainedTripleSource (S := T.A) T.quadA.U
            (T.shift.sourceMap T.quadB.U (T.gradientSourceB Yc σ s A')) μ x -
          retainedTripleSource (S := T.A) T.quadA.U (T.gradientSourceA Yc σ s A') μ x) ∧
    retainedTripleSetSourceNorm (S := T.A) (ParameterFamilies.region T.A T.m T.n Yc σ) T.quadA.U
      (fun _ ↦ 1) ν.β 𝔱 ≤ δ

/-- **The conclusions of Supplement `prop:two-run-gradients`** at `A'`, with the constant `C`. -/
structure HasCloseGradients (C : ℝ) : Prop where
  /-- `eq:gradient-representation`. -/
  sources : T.HasGradientSources Yc σ s A'
  /-- `eq:two-run-gradients`. -/
  bounds : T.HasGradientBounds Yc σ s A' (C * (T.α + T.γ + T.normB A'))
  /-- `eq:two-run-gradient-triple`. -/
  defect : T.HasGradientDefect Yc σ s A' (C * T.ε * (T.α + T.γ + T.normB A'))

variable (𝔟 : LBond T.shift.fine → Matrix (Fin N) (Fin N) ℂ)

/-- The function `𝓗^A = 𝓗^A_n(s; 𝔟)` of run A. -/
def fieldA : Form1 N (SequenceAverages.N0 T.A) :=
  (T.famA.solution Yc σ s T.quadA (T.shift.rowMap T.E_eq 𝔟)).val

/-- The function `𝓗^B = 𝓗^B_n(s; 𝔟)` of run B. -/
def fieldB : Form1 N (SequenceAverages.N0 T.shift.fine) := (T.famB.solution Yc σ s T.quadB 𝔟).val

/-- **The averaged field** `Y(𝓗^B)` (Supplement `eq:moved-average-field`). -/
def averagedField : Form1 N (SequenceAverages.N0 T.A) :=
  firstMovedField (h := hS T.A) (m := T.A.mT) (k := T.A.k) T.quadB.U (a0 T.shift.fine)
    (T.fieldB Yc σ s 𝔟)

/-- **The conclusions of Supplement `prop:two-run-parameter-fields`** at `𝔟`, with the constant
`C`. -/
structure HasCloseFields (C : ℝ) : Prop where
  /-- `𝓗^B` has values in `𝔤`. -/
  fieldB_mem : ∀ μ x, T.fieldB Yc σ s 𝔟 μ x ∈ G.lie
  /-- `‖𝓗^B‖^B_{1,β₀} ≤ C (‖𝔟‖ + γ)`. -/
  norm_fieldB : T.normB (T.fieldB Yc σ s 𝔟) ≤ C * (T.normData Yc σ 𝔟 + T.γ)
  /-- `M(e^{ia₋₁𝓗^B} U^B) = (e^{ia₀Y(𝓗^B)} Ũ)^{v(𝓗^B)}` at the bonds whose box lies in `Y`, with the
  site factors of `lem:moved-average` (`MovedAverageAt.move`). -/
  average : ∀ (μ : Fin 4) (y : Site (nn (hS T.A) T.A.mT (T.A.k + 1) 1)),
    boxR (up (hS T.A) T.A.mT (T.A.k + 1) 0 y) (loD (hS T.A)) (hiD (hS T.A) μ μ) ⊆
        T.shift.fine.ef ⁻¹' T.Y →
      MovedAverageAt (h := hS T.A) (m := T.A.mT) (k := T.A.k) G T.quadB.U (a0 T.shift.fine)
        T.spacing (T.fieldB Yc σ s 𝔟) μ y C C
  /-- `‖Y(𝓗^B) - 𝓗^A‖_{1,β} ≤ C ε_n (α + γ + ‖𝔟‖)`. -/
  dist_le : T.normA (T.averagedField Yc σ s 𝔟 - T.fieldA Yc σ s 𝔟) ≤
    C * T.ε * (T.α + T.γ + T.normData Yc σ 𝔟)

/-- **Real data** (Supplement `prop:two-run-parameter-fields`): real parameters, and `𝔟` with values
in `𝔤` at the bonds which begin in `Z(σ)`. -/
structure IsRealData : Prop where
  /-- The parameters are those of the step. -/
  isParameter : T.IsParameter Yc σ s
  /-- The parameters are real. -/
  im_eq_zero : ∀ c ∈ σ, (s c).im = 0
  /-- The data have values in `𝔤`. -/
  mem : ∀ c, c.1.2.1 ∈ T.zB Yc σ → 𝔟 c ∈ G.lie

end Defs

/-! ### Elementary bounds -/

theorem _root_.CoreLean.Lattices.SeqDom.sp_zero (S : SeqDom) : sp S.L S.k 0 = a0 S := by
  simp [sp]

omit [NeZero N] in
theorem _root_.CoreLean.MultiscaleAverages.MovedAverageAt.mono {h m k : ℕ}
    {U : Config N (nn h m (k + 1) 0)} {a t C₂ C₃ C₂' C₃' : ℝ} {X : Form1 N (nn h m (k + 1) 0)}
    {μ : Fin 4} {y : Site (nn h m (k + 1) 1)} (H : MovedAverageAt G U a t X μ y C₂ C₃)
    (ha : 0 < a) (ht : 0 < t) (h₂ : C₂ ≤ C₂') (h₃ : C₃ ≤ C₃') :
    MovedAverageAt G U a t X μ y C₂' C₃' where
  move := H.move
  complex := H.complex
  real := H.real
  norm_le := H.norm_le.trans (by gcongr)
  diff := H.diff
  deriv_le Z := (H.deriv_le Z).trans (by gcongr)

section Bounds

variable (T : TwoRunStep hG ν)

theorem ε_le_one : T.ε ≤ 1 := by
  refine Real.rpow_le_one (div_pos (a0_pos T.A) T.spacing_pos).le
    ((div_le_one T.spacing_pos).2 ?_) ν.γu_pos.le
  exact (T.A.sp_zero ▸ T.A.sp_mono (Nat.zero_le T.n) :)

/-- `(a₀/a_n)^{β₀} ≤ ε_n`, because `γ_u ≤ β₀` (Supplement `prop:two-run-remainder`(ii)). -/
theorem rpow_β₀_le_ε : (a0 T.A / T.spacing) ^ ν.β₀ ≤ T.ε :=
  Real.rpow_le_rpow_of_exponent_ge (div_pos (a0_pos T.A) T.spacing_pos)
    ((div_le_one T.spacing_pos).2 (T.A.sp_zero ▸ T.A.sp_mono (Nat.zero_le T.n))) ν.γu_le_β₀

/-- `a₋₁ ≤ a_n`. -/
theorem a0_fine_le_spacing : a0 T.shift.fine ≤ T.spacing := by
  rw [← SeqDom.sp_zero, spacing, ← SeqDom.sp_shift T.A T.n]
  exact T.shift.fine.sp_mono (Nat.zero_le _)

variable (Yc : Set (Tor (ellT T.A.L T.A.mT))) (σ : Finset (Tor (ellT T.A.L T.A.mT)))

theorem normData_nonneg (𝔟 : LBond T.shift.fine → Mat) : 0 ≤ T.normData Yc σ 𝔟 :=
  retainedTripleSetLayerNorm_nonneg _ _ (fun _ ↦ zero_le_one) _

/-- `a₋₁ ‖A‖_∞ ≤ ‖A‖^B_{1,β₀}`. -/
theorem norm_smul_le_normB (A : Form1 N (SequenceAverages.N0 T.shift.fine)) :
    ‖((a0 T.shift.fine : ℝ) : ℂ) • A‖ ≤ T.normB A := by
  have h (μ : Fin 4) (x : Site (SequenceAverages.N0 T.shift.fine)) :
      a0 T.shift.fine * ‖A μ x‖ ≤ T.normB A :=
    calc a0 T.shift.fine * ‖A μ x‖ ≤ vectorBlockSpacing T.shift.fine x * ‖A μ x‖ :=
          mul_le_mul_of_nonneg_right (a0_le_vectorBlockSpacing _ x) (norm_nonneg _)
      _ ≤ landauFieldNorm (S := T.shift.fine) T.quadB.U (fun _ ↦ 1) A :=
          vectorBlockSpacing_mul_norm_le_landauFieldNorm _ _ _ _
      _ ≤ T.normB A := retainedTripleResponseNorm_field_le _ _ (fun _ ↦ one_pos) _ _
  have h₀ : 0 ≤ T.normB A := (mul_nonneg (a0_pos _).le (norm_nonneg _)).trans (h 0 0)
  refine (pi_norm_le_iff_of_nonneg h₀).2 fun μ ↦ (pi_norm_le_iff_of_nonneg h₀).2 fun x ↦ ?_
  rw [Pi.smul_apply, Pi.smul_apply, norm_smul, Complex.norm_real,
    Real.norm_of_nonneg (a0_pos _).le]
  exact h μ x

/-- The norm of run B is nonnegative. -/
theorem normB_nonneg (X : Form1 N (SequenceAverages.N0 T.shift.fine)) : 0 ≤ T.normB X :=
  (norm_nonneg _).trans (T.norm_smul_le_normB X)

/-- `‖X‖_{∞,(-1)} ≤ ‖X‖^B_{1,β₀}`. -/
theorem landauValueNorm_le_normB (X : Form1 N (SequenceAverages.N0 T.shift.fine)) :
    landauValueNorm (S := T.shift.fine) (fun _ ↦ 1) (-1) X ≤ T.normB X :=
  (le_max_left _ _).trans (retainedTripleResponseNorm_field_le _ _ (fun _ ↦ one_pos) _ _)

end Bounds

/-! ### The gradients near `Z(σ)` -/

section Near

variable {T : TwoRunStep hG ν} {Yc : Set (Tor (ellT T.A.L T.A.mT))}
  {σ : Finset (Tor (ellT T.A.L T.A.mT))} {s : Tor (ellT T.A.L T.A.mT) → ℂ}
  {A' : Form1 N (SequenceAverages.N0 T.shift.fine)}

theorem twelve_le_L (T : TwoRunStep hG ν) : 12 ≤ T.A.L := by have := T.setting.L_ge; omega

/-- The sites of run A within `4a₀` of `Z(σ)` lie in its enlargement. -/
theorem mem_enlargement_of_dist {x : Site (SequenceAverages.N0 T.A)}
    (hx : ∃ z ∈ T.zA Yc σ, dist (T.A.ef x) z ≤ 4 * a0 T.A) :
    T.A.ef x ∈ retainedTripleSetEnlargement (S := T.A) (T.zA Yc σ) := by
  obtain ⟨z, hz, h⟩ := hx
  refine ⟨z, hz, h.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))⟩
  rw [← SeqDom.sp_zero]
  exact T.A.sp_mono (Nat.zero_le _)

/-- **The representation in run A at the bonds within the distance `4a₀` of `Z(σ)`**, where the
comparison `eq:two-run-gradient-triple` of Supplement `prop:two-run-gradients` reads it. -/
theorem HasGradientSources.runA_of_dist (h : T.HasGradientSources Yc σ s A') {μ : Fin 4}
    {x : Site (SequenceAverages.N0 T.A)}
    (hx : ∃ z ∈ T.zA Yc σ, dist (T.A.ef x) z ≤ 4 * a0 T.A) :
    T.famA.gradientForm Yc σ s T.quadA (T.shiftedArgument Yc σ s A') μ x =
      retainedTripleSource (S := T.A) T.quadA.U (T.gradientSourceA Yc σ s A') μ x :=
  h.runA μ x (ParameterFamilies.isInteriorBond_of_mem_enlargement T.termsA.three_le T.twelve_le_L
    (mem_enlargement_of_dist hx) μ)

/-- The plaquettes and the bonds of run B which begin in the enlargement of `Z(σ)` lie in `Y(σ)`. -/
theorem mem_sitesB_of_mem_enlargement {x : Site (SequenceAverages.N0 T.shift.fine)}
    (hx : T.shift.fine.ef x ∈ retainedTripleSetEnlargement (S := T.shift.fine) (T.zB Yc σ)) :
    (∀ μ μ', PlaqIn (T.sitesB Yc σ) μ μ' x) ∧
      ∀ μ, RetainedSmallField.IsInteriorBond T.shift.fine (T.sitesB Yc σ) μ x := by
  have h₁ := ParameterFamilies.plaqIn_of_mem_enlargement (E := T.famB) T.termsB.three_le
    T.twelve_le_L hx
  have h₂ := ParameterFamilies.isInteriorBond_of_mem_enlargement (E := T.famB) T.termsB.three_le
    T.twelve_le_L hx
  rw [region_fine_succ] at h₁ h₂
  exact ⟨h₁, h₂⟩

variable {C : ℝ}

/-- **The norm of the source of run B on the enlargement of `Z(σ)`**, from the norms of its
components in `Y(σ)`. -/
theorem HasGradientBounds.sourceB (h : T.HasGradientBounds Yc σ s A' C) (hC : 0 ≤ C) :
    retainedTripleSetSourceNorm (S := T.shift.fine)
      (retainedTripleSetEnlargement (S := T.shift.fine) (T.zB Yc σ)) T.quadB.U (fun _ ↦ 1) ν.β₀
        (T.gradientSourceB Yc σ s A') ≤ 3 * C := by
  have hK (i : Fin 4 × Fin 4) (z : Site (SequenceAverages.N0 T.shift.fine))
      (hz : T.shift.fine.ef z ∈ retainedTripleSetEnlargement (S := T.shift.fine) (T.zB Yc σ)) :
      T.shift.fine.ef z ∈ T.plaquettesB Yc σ i.1 i.2 :=
    Set.mem_image_of_mem _ ((mem_sitesB_of_mem_enlargement hz).1 i.1 i.2)
  have hp (μ : Fin 4) (z : Site (SequenceAverages.N0 T.shift.fine))
      (hz : T.shift.fine.ef z ∈ retainedTripleSetEnlargement (S := T.shift.fine) (T.zB Yc σ)) :
      T.shift.fine.ef z ∈ T.interiorBondsB Yc σ μ :=
    Set.mem_image_of_mem _ ((mem_sitesB_of_mem_enlargement hz).2 μ)
  have h₁ := retainedTripleSetHolder_le_of_components (S := T.shift.fine) (V := T.quadB.U)
    (w := fun _ ↦ 1) (β := ν.β₀) (σ := -2)
    (f := fun i : Fin 4 × Fin 4 ↦ (T.gradientSourceB Yc σ s A').1 i.1 i.2) (fun _ ↦ zero_le_one) hC
    hK fun i ↦ h.curlB i.1 i.2
  have h₂ := retainedTripleSetValue_le_of_components (S := T.shift.fine) (w := fun _ ↦ 1) (σ := -3)
    (f := (T.gradientSourceB Yc σ s A').2.2) hC hp h.valueB
  have h₀ : retainedTripleSetHolder (S := T.shift.fine)
      (retainedTripleSetEnlargement (S := T.shift.fine) (T.zB Yc σ)) T.quadB.U (fun _ ↦ 1) ν.β₀ (-2)
      (fun _ : Unit ↦ (T.gradientSourceB Yc σ s A').2.1) = 0 :=
    retainedTripleSetHolder_zero _ _ _ _ _
  unfold retainedTripleSetSourceNorm
  linarith

/-- **The bounds of the source of run A on the enlargement of `Z(σ)`.** -/
theorem HasGradientBounds.runA_of_mem_enlargement (h : T.HasGradientBounds Yc σ s A' C)
    {x : Site (SequenceAverages.N0 T.A)}
    (hx : T.A.ef x ∈ retainedTripleSetEnlargement (S := T.A) (T.zA Yc σ)) :
    (∀ μ μ', T.spacing ^ 2 * ‖(T.gradientSourceA Yc σ s A').1 μ μ' x‖ ≤ C) ∧
      ∀ μ, T.spacing ^ 3 * ‖(T.gradientSourceA Yc σ s A').2.2 μ x‖ ≤ C :=
  ⟨fun μ μ' ↦ h.curlA μ μ' x (ParameterFamilies.plaqIn_of_mem_enlargement T.termsA.three_le
      T.twelve_le_L hx μ μ'),
    fun μ ↦ h.valueA μ x (ParameterFamilies.isInteriorBond_of_mem_enlargement T.termsA.three_le
      T.twelve_le_L hx μ)⟩

end Near

/-! ### The differences of the operators as sums of defects -/

section Series

variable (T : TwoRunStep hG ν)

omit [NeZero N] in
theorem extRows_rowsOf_apply {S : SeqDom} {Z : Set (Tor (ellT S.L S.mT))} (g : LBond S → Mat)
    {c : LBond S} (hc : c.1.2.1 ∈ Z) : extRows Z (rowsOf Z g) c = g c :=
  dite_eq_left hc

/-- **The difference of the operators `H(s)` of the two runs is the sum of the defects of the
terms** (Supplement, the proof of `lem:two-run-parameter-operators`), with the same parameters
`s_ω` in the two runs. -/
theorem exists_hasSum_lift :
    ∃ e b, HasDefectBounds T.shift (dataKind T.shift.fine) (fieldKind1 ν.β)
      (T.shift.rowMap T.E_eq) (T.shift.fieldMap T.quadB.U) T.Y T.famA.ωH T.famA.KH T.famB.ωH
      T.famB.KH T.quadA T.quadB (-1) ν.B (ν.Cfam * T.ε) ν.δfam e b ∧
    ∀ Yc σ s, T.IsParameter Yc σ s → ∀ η, HasSum
      (fun ι ↦ walkParam (S := T.A) T.m T.n Yc (extendParam σ fun c ↦ s c) (T.famA.ωH ι) •
        (T.shift.fieldMap T.quadB.U
            (T.famB.KH (e ι) T.quadB (extRows (S := T.shift.fine) (T.zB Yc σ) η)) -
          T.famA.KH ι T.quadA (T.shift.rowMap T.E_eq
            (extRows (S := T.shift.fine) (T.zB Yc σ) η))))
      (T.shift.fieldMap T.quadB.U ((T.opsB Yc σ s).H η).val -
        ((T.opsA Yc σ s).H (T.rowsA Yc σ η)).val) := by
  obtain ⟨e, b, h⟩ := T.closeH
  refine ⟨e, b, h, fun Yc σ s hs η ↦ ?_⟩
  have hA := hs.isDefinedAtA
  have hB := hs.isDefinedAtB
  have h' := h.hasSum_defect (m := T.m) (n := T.n) (Yc := Yc)
    (s := extendParam σ fun c ↦ s c) (f := extRows (S := T.shift.fine) (T.zB Yc σ) η)
    (T.termsB.summable_lift hB.adm _) (T.termsA.summable_lift hA.adm _)
  have e₀ := ParameterFamilies.opParam_congr_rows (Yc := Yc) (σ := σ) (s := s) (Φ := T.quadA)
    T.termsA.reads_lift (f := extRows (S := T.A) (T.zA Yc σ) (T.rowsA Yc σ η))
    (f' := T.shift.rowMap T.E_eq (extRows (S := T.shift.fine) (T.zB Yc σ) η))
    fun c hc ↦ extRows_rowsOf_apply _ hc
  rw [opsB, opsA, hB.lift_apply, hA.lift_apply]
  exact e₀ ▸ h'

/-- **The difference of the operators `H₀(s)` of the two runs is the sum of the defects of the
terms** (Supplement, the proof of `lem:two-run-parameter-operators`). -/
theorem exists_hasSum_lift₀ :
    ∃ e b, HasDefectBounds T.shift (dataKind T.shift.fine) (fieldKind1 ν.β)
      (T.shift.rowMap T.E_eq) (T.shift.fieldMap T.quadB.U) T.Y T.famA.ω₀ T.famA.K₀ T.famB.ω₀
      T.famB.K₀ T.quadA T.quadB (-1) ν.B (ν.Cfam * T.ε) ν.δfam e b ∧
    ∀ Yc σ s, T.IsParameter Yc σ s → ∀ η, HasSum
      (fun ι ↦ walkParam (S := T.A) T.m T.n Yc (extendParam σ fun c ↦ s c) (T.famA.ω₀ ι) •
        (T.shift.fieldMap T.quadB.U
            (T.famB.K₀ (e ι) T.quadB (extRows (S := T.shift.fine) (T.zB Yc σ) η)) -
          T.famA.K₀ ι T.quadA (T.shift.rowMap T.E_eq
            (extRows (S := T.shift.fine) (T.zB Yc σ) η))))
      (T.shift.fieldMap T.quadB.U ((T.opsB Yc σ s).H₀ η).val -
        ((T.opsA Yc σ s).H₀ (T.rowsA Yc σ η)).val) := by
  obtain ⟨e, b, h⟩ := T.closeH₀
  refine ⟨e, b, h, fun Yc σ s hs η ↦ ?_⟩
  have hA := hs.isDefinedAtA
  have hB := hs.isDefinedAtB
  have h' := h.hasSum_defect (m := T.m) (n := T.n) (Yc := Yc)
    (s := extendParam σ fun c ↦ s c) (f := extRows (S := T.shift.fine) (T.zB Yc σ) η)
    (T.termsB.summable_lift₀ hB.adm _) (T.termsA.summable_lift₀ hA.adm _)
  have e₀ := ParameterFamilies.opParam_congr_rows (Yc := Yc) (σ := σ) (s := s) (Φ := T.quadA)
    T.termsA.reads_lift₀ (f := extRows (S := T.A) (T.zA Yc σ) (T.rowsA Yc σ η))
    (f' := T.shift.rowMap T.E_eq (extRows (S := T.shift.fine) (T.zB Yc σ) η))
    fun c hc ↦ extRows_rowsOf_apply _ hc
  rw [opsB, opsA, hB.lift₀_apply, hA.lift₀_apply]
  exact e₀ ▸ h'

/-- **The difference of the operators `G̃(s)` of the two runs is the sum of the defects of the
terms**, for every source `𝔰` in divergence form on the lattice of run B (Supplement, the proof of
`lem:two-run-parameter-operators`).  The compressions of the currents `f^B_𝔰` and `f^A_{Π𝔰}` to
`Z(σ)` lose nothing, because the terms read the currents on the bonds of `Z(σ)`
(`ParameterFamilies.ReadsCurrent.force_eq`). -/
theorem exists_hasSum_green :
    ∃ e b, HasDefectBounds T.shift (divKind ν.β₀) (fieldKind1 ν.β)
      (T.shift.sourceMap T.quadB.U) (T.shift.fieldMap T.quadB.U) T.Y T.famA.ωT T.famA.KT T.famB.ωT
      T.famB.KT T.quadA T.quadB 1 ν.B (ν.Cfam * T.ε) ν.δfam e b ∧
    ∀ Yc σ s, T.IsParameter Yc σ s → ∀ 𝔰, HasSum
      (fun ι ↦ walkParam (S := T.A) T.m T.n Yc (extendParam σ fun c ↦ s c) (T.famA.ωT ι) •
        (T.shift.fieldMap T.quadB.U (T.famB.KT (e ι) T.quadB 𝔰) -
          T.famA.KT ι T.quadA (T.shift.sourceMap T.quadB.U 𝔰)))
      (T.shift.fieldMap T.quadB.U ((T.opsB Yc σ s).green (retainedTripleCompress
          (S := T.shift.fine) hG _ (retainedTripleSource (S := T.shift.fine) T.quadB.U 𝔰))).val -
        ((T.opsA Yc σ s).green (retainedTripleCompress (S := T.A) hG _
          (retainedTripleSource (S := T.A) T.quadA.U (T.shift.sourceMap T.quadB.U 𝔰)))).val) := by
  obtain ⟨e, b, h⟩ := T.closeG
  refine ⟨e, b, h, fun Yc σ s hs 𝔰 ↦ ?_⟩
  have hA := hs.isDefinedAtA
  have hB := hs.isDefinedAtB
  have h' := h.hasSum_defect (m := T.m) (n := T.n) (Yc := Yc)
    (s := extendParam σ fun c ↦ s c) (f := 𝔰)
    (T.termsB.summable_green hB.adm _) (T.termsA.summable_green hA.adm _)
  have eB := (T.termsB.readsCurrent T.actsB).force_eq hB (𝔰 := 𝔰)
    (𝔧 := retainedTripleSource (S := T.shift.fine) T.quadB.U 𝔰)
    fun μ x _ ↦ (congrFun₂ (fSource_eq T.quadB.U 𝔰.1 𝔰.2.1 𝔰.2.2) μ x).symm
  have eA := (T.termsA.readsCurrent T.actsA).force_eq hA (𝔰 := T.shift.sourceMap T.quadB.U 𝔰)
    (𝔧 := retainedTripleSource (S := T.A) T.quadA.U (T.shift.sourceMap T.quadB.U 𝔰))
    fun μ x _ ↦ (congrFun₂ (fSource_eq T.quadA.U _ _ _) μ x).symm
  rw [ParameterFamilies.force] at eA eB
  rw [opsB, opsA, eA, eB]
  exact h'

end Series

/-! ### The support of the averaged field -/

omit [NeZero N] in
/-- **The averaged field reads the field on the boxes of its bonds** (Core
`prop:relative-average`(i)). -/
theorem firstMovedField_apply_eq_zero {h m k : ℕ} (U : Config N (nn h m (k + 1) 0)) (a : ℂ)
    {X : Form1 N (nn h m (k + 1) 0)} {μ : Fin 4} {y : Site (nn h m (k + 1) 1)}
    (hX : ∀ ρ z, BoxBond (up h m (k + 1) 0 y) h μ ρ z → X ρ z = 0) :
    firstMovedField U a X μ (y.cast (nn_succ_succ h m k 0)) = 0 := by
  rw [firstMovedField_apply, relLog_congr (four_mul_add_two_le_nn h m (k + 1) 0 k.succ_pos)
    (B' := 0) (fun _ _ _ ↦ rfl) fun ρ z hz ↦ ?_, relLog_zero, smul_zero]
  rw [Pi.smul_apply, Pi.smul_apply, hX ρ z hz, smul_zero]
  rfl

/-- The centre of a block of run B is the site of run A. -/
theorem _root_.CoreLean.Lattices.SeqDom.IsLocalShift.ef_up {A : SeqDom} (sh : A.IsLocalShift)
    (y : Site (nn (hS A) A.mT (A.k + 1) 1)) :
    sh.fine.ef (up (hS A) A.mT (A.k + 1) 0 y) =
      A.ef (y.cast (nn_succ_succ (hS A) A.mT A.k 0)) := by
  refine (RetainedGauge.levelPoint_up sh.fine A.k.succ_pos y).trans (funext fun ν ↦ ?_)
  exact congrArg (fun i : ℕ ↦ ((i * eta A.L A.k : ℝ) : AddCircle (ellT A.L A.mT)))
    (Site.val_cast_apply _ y ν).symm

/-- A bond of the box of a bond of run A is within `2a₀` of it. -/
theorem _root_.CoreLean.Lattices.SeqDom.IsLocalShift.dist_le_of_boxBond {A : SeqDom}
    (sh : A.IsLocalShift) {y : Site (nn (hS A) A.mT (A.k + 1) 1)} {μ ρ : Fin 4}
    {z : Site (SequenceAverages.N0 sh.fine)}
    (h : BoxBond (up (hS A) A.mT (A.k + 1) 0 y) (hS A) μ ρ z) :
    dist (A.ef (y.cast (nn_succ_succ (hS A) A.mT A.k 0))) (sh.fine.ef z) ≤ 2 * a0 A := by
  have hbox := inBox_of_bmp h.1
  have hd : Blocks.dinf z (up (hS A) A.mT (A.k + 1) 0 y) ≤ 3 * hS A + 1 := by
    rw [← StraightExtension.ofs_rep (up (hS A) A.mT (A.k + 1) 0 y) (hS A) z]
    refine GridMaps.dinf_ofs_le (S := sh.fine) _ fun i ↦ ?_
    have := hbox i
    simp only [loD, hiD] at this
    rw [abs_le]
    push_cast
    split_ifs at this <;> omega
  have ha := a0_pos sh.fine
  have h0 : a0 A = A.L * a0 sh.fine := SeqDom.IsLocalShift.L_mul_a0_fine.symm
  have hL : A.L = 2 * hS A + 1 := L_eq A
  have hd' : (Blocks.dinf z (up (hS A) A.mT (A.k + 1) 0 y) : ℝ) ≤ 2 * A.L := by
    exact_mod_cast hd.trans (by omega)
  rw [← sh.ef_up, dist_comm]
  refine ((dist_eq_norm _ _).trans (GridMaps.norm_ef_sub (S := sh.fine) z _)).trans_le ?_
  rw [h0, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right hd' ha.le

section Support

variable {T : TwoRunStep hG ν} {Yc : Set (Tor (ellT T.A.L T.A.mT))}
  {σ : Finset (Tor (ellT T.A.L T.A.mT))} {s : Tor (ellT T.A.L T.A.mT) → ℂ}

/-- The walks of run B are walks of run A. -/
theorem exists_isSameWalk {ω' : RWalk T.famB.hD T.famB.RW} (h : ω' ∈ T.famB.walks) :
    ∃ ω ∈ T.famA.walks, IsSameWalk T.shift ω ω' := by
  obtain ⟨e₁, _, h₁⟩ := T.closeH
  obtain ⟨e₂, _, h₂⟩ := T.closeH₀
  obtain ⟨e₃, _, h₃⟩ := T.closeG
  obtain (⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩ := h
  · exact ⟨_, Or.inl (Or.inl ⟨e₁.symm i, rfl⟩), by simpa using h₁.walk (e₁.symm i)⟩
  · exact ⟨_, Or.inl (Or.inr ⟨e₂.symm i, rfl⟩), by simpa using h₂.walk (e₂.symm i)⟩
  · exact ⟨_, Or.inr ⟨e₃.symm i, rfl⟩, by simpa using h₃.walk (e₃.symm i)⟩

/-- **The margin of `Z(σ)`**: the sites of run A within `3a₀` of the core of run B lie in `Z(σ)`. -/
theorem mem_zA_of_dist_core {z : Site (SequenceAverages.N0 T.shift.fine)}
    (hz : z ∈ T.famB.core Yc σ) {x : Site (SequenceAverages.N0 T.A)}
    (hx : dist (T.A.ef x) (T.shift.fine.ef z) ≤ 3 * a0 T.A) : T.A.ef x ∈ T.zA Yc σ := by
  obtain ⟨ω', hω', hX, hz⟩ := hz
  obtain ⟨ω, hω, hsame⟩ := T.exists_isSameWalk hω'
  have hq := hsame.first
  have hXA : enl ω.first.1 9 ⊆ YSigma (S := T.A) T.m T.n Yc σ := by
    intro v hv
    obtain ⟨w, hw⟩ := T.shift.exists_fine_ef_eq v
    have hw' : w ∈ enl ω'.first.1 9 := (hq.mem_enl_iff 9 w).2 (hw ▸ hv)
    have := hX (enl_first_sub_X ω' (T.termsB.first_eq_zero hω') hw')
    rw [ParameterFamilies.ySigma_eq, Set.mem_preimage, hw, region_fine_succ] at this
    exact this
  refine enl4_sub_Z (ω.mem _ (List.head_mem ω.ne)).1 hXA ?_
  have h₀ := (hq.mem_enl_iff 0 z).1 hz
  have hs : 12 * a0 T.A ≤ sM T.A ω.first.1.1 := by
    have h₁ : (12 : ℝ) ≤ ((T.A.L ^ T.A.mM : ℕ) : ℝ) := by exact_mod_cast T.hM
    have h₂ : a0 T.A ≤ sp T.A.L T.A.k ω.first.1.1 := by
      simpa [sp] using T.A.sp_mono (Nat.zero_le ω.first.1.1)
    exact mul_le_mul h₁ h₂ (a0_pos T.A).le (by positivity)
  have ha := a0_pos T.A
  change dist (T.A.ef x) _ ≤ (((4 : ℕ) : ℝ) + 1) * sM T.A ω.first.1.1
  refine (dist_triangle _ (T.shift.fine.ef z) _).trans ((add_le_add hx h₀).trans ?_)
  push_cast
  linarith

/-- **The averaged field `Y(𝓗^B)` is supported on the bonds of `Z(σ)`** (Supplement
`prop:two-run-parameter-fields`): the field `𝓗^B` is supported on the first cubes `□̃⁰` of the walks
in `Y(σ)`, and `Z(σ)` contains the cubes `□̃⁴`. -/
theorem averagedField_apply_eq_zero (𝔟 : LBond T.shift.fine → Mat) {μ : Fin 4}
    {x : Site (SequenceAverages.N0 T.A)}
    (hx : x ∉ SequenceOperators.bondsOf (T.A.ef ⁻¹' T.zA Yc σ) μ) :
    T.averagedField Yc σ s 𝔟 μ x = 0 := by
  obtain ⟨y, rfl⟩ : ∃ y : Site (nn (hS T.A) T.A.mT (T.A.k + 1) 1),
      y.cast (nn_succ_succ (hS T.A) T.A.mT T.A.k 0) = x :=
    (Site.castEquiv (nn_succ_succ (hS T.A) T.A.mT T.A.k 0)).surjective x
  refine firstMovedField_apply_eq_zero _ _ fun ρ z hz ↦ by_contra fun hne ↦ hx ?_
  have hsupp : ∀ z ∉ T.famB.core Yc σ, ∀ ρ, T.fieldB Yc σ s 𝔟 ρ z = 0 :=
    T.termsB.solution_mem_coreForms (T := T.shift.fine) (Yc := Yc) (σ := σ) (s := s)
      (Φ := T.quadB) 𝔟
  have hcore : z ∈ T.famB.core Yc σ := by_contra fun hc ↦
    hne (hsupp z hc ρ)
  have hd := T.shift.dist_le_of_boxBond hz
  have ha := a0_pos T.A
  refine ⟨mem_zA_of_dist_core hcore (hd.trans (by linarith)), mem_zA_of_dist_core hcore ?_⟩
  refine (dist_triangle _ (T.A.ef (y.cast (nn_succ_succ (hS T.A) T.A.mT T.A.k 0))) _).trans ?_
  have h₁ : dist (T.A.ef (y.cast (nn_succ_succ (hS T.A) T.A.mT T.A.k 0) + unit _ μ))
      (T.A.ef (y.cast (nn_succ_succ (hS T.A) T.A.mT T.A.k 0))) ≤ a0 T.A := by
    rw [dist_eq_norm, GridMaps.norm_ef_sub]
    exact mul_le_of_le_one_left ha.le (by exact_mod_cast dinf_add_unit _ μ)
  linarith

end Support

end CoreLean.WilsonLoop.TwoRunStep
