module

public import CoreLean.LP5d
public import CoreLean.LP5h
public import CoreLean.LP5m

@[expose] public section

/-! # `lem:layer-pair`(v), LP5n: the clauses of (v) for two charts

* `chart_U0_regular`: the configuration `U₀` of a chart is regular with the constant `α` of any supported orbit of its
  data (it is a minimal configuration, hence a transform of the orbit's base, `gauge_supported_regular`).
* `derivedBeta_lie_of`: `derivedBeta_lie` with the constant of `GroupMean.psi_mem_lie` given.
* `chart_v_clauses`: the seven clauses of `lem:layer-pair`(v), in the form of `LayerPairItoVStatementT`, from the
  identity `U'(B') = U(B)` on the support (`v_compare`), the bounds `‖w_B − id‖, ‖w' − id‖ ≤ t ≤ 1/128`, the values of
  `−i log w_B`, `−i log w'` in `𝔤^c`, and the values of `w_B`, `w'` in `G^c` (LP5e, LP5h). -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete
  RetainedVariational RetainedGauge MultiscaleAverages Logarithm BlockFormDirichlet BlockPaths WalkLocal
  RetainedAxialRepresentative

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

theorem derivedBeta_lie_of {ι : Type*} [Fintype ι] (hG : G.LieInput) {cψ : ℝ}
    (hψ : ∀ Y Z : Mat, Y ∈ G.lie → Z ∈ G.lie → ‖Y‖ ≤ cψ → ‖Z‖ ≤ cψ → psi Y (-Z) ∈ G.lie)
    (L : Set ι) {R B'' : ι → Mat} {ρ : ℝ} (hρ : ρ ≤ cψ / 3) (hR : ∀ c, ‖R c‖ ≤ 3 * ρ)
    (hRl : ∀ c, R c ∈ G.lie) (hB'' : ‖B''‖ ≤ 2 * ρ) (hB''l : ∀ c, B'' c ∈ G.lie) (c : ι) :
    derivedBeta L R B'' c ∈ G.lie := by
  classical
  unfold derivedBeta
  split_ifs
  · have h1 : ‖B'' c‖ ≤ cψ := by
      have := (norm_le_pi_norm B'' c).trans hB''
      have : 0 ≤ ρ := by linarith only [norm_nonneg (R c), hR c]
      linarith
    have h2 : ‖-R c‖ ≤ cψ := by
      rw [norm_neg]
      linarith only [hR c, hρ]
    have := hψ (B'' c) (-R c) (hB''l c) ((G.lieSubmodule hG).neg_mem (hRl c)) h1 h2
    rwa [neg_neg] at this
  · exact (G.lieSubmodule hG).zero_mem

variable {hG : G.LieInput} {Q : SeqDom} {P : DerivedConstants hG Q.L} {hm : P.m₁ ≤ Q.mM}
  {Y : Set (Tor (ellT Q.L Q.mT))}

local notation "T" => retainedBaseReblock Q P.m₁ hm (retained_base_cells hm)
local notation "Yf" => SeqDom.ef T ⁻¹' Y

/-- `U₀` is regular with the constant of an orbit of its data. -/
theorem chart_U0_regular (hComplex : G.carrier ≤ G.complexified) {U V : SupportedConfig T Yf N}
    (d : SupportChart hG Q P hm Y U V) {α : ℝ}
    (hO : RetainedSupportedMinimalOrbitAt hG T Yf (supportData hG Q P hm Y U) P.aV0 α) :
    SupportedRegularField T hG Yf d.U₀ α := by
  obtain ⟨X, hXreg, -, hRep, hCrit⟩ := hO
  obtain ⟨u, hu, -, hX⟩ := (hRep d.U₀).mp ⟨d.minimal.1, d.minimal.2.1, hCrit _ d.minimal⟩
  rw [hX]
  exact RetainedVariational.gauge_supported_regular (S := (T)) hG Yf hComplex u hu X hXreg

/-- **The clauses of (v)** (see the module documentation). -/
theorem chart_v_clauses {U U' V : SupportedConfig T Yf N} (d : SupportChart hG Q P hm Y U V)
    (d' : SupportChart hG Q P hm Y U' V)
    (hEq : restrictSupport T Yf (d'.moved (supportDeviation hG Q P hm Y U' V)) =
      restrictSupport T Yf (d.moved (supportDeviation hG Q P hm Y U V)))
    {t : ℝ} (ht : t ≤ 1 / 128) (hw : ∀ x, ‖((d.wB x : Matˣ) : Mat) - 1‖ ≤ t)
    (hw' : ∀ x, ‖((d'.wB x : Matˣ) : Mat) - 1‖ ≤ t)
    (hl : ∀ x, (-Complex.I) • LogM ((d.wB x : Matˣ) : Mat) ∈ G.lieC)
    (hl' : ∀ x, (-Complex.I) • LogM ((d'.wB x : Matˣ) : Mat) ∈ G.lieC)
    (hwc : ∀ x, d.wB x ∈ G.complexified) (hwc' : ∀ x, d'.wB x ∈ G.complexified)
    (hreal : (∀ b, V b ∈ G.carrier) → (∀ x, d.wB x ∈ G.carrier) ∧ ∀ x, d'.wB x ∈ G.carrier) :
    let v : Site (SequenceAverages.N0 T) → Matˣ := fun x => (d'.wB x)⁻¹ * d.wB x
    (∀ b : supportBondSet T Yf, d'.critical b.val.1 b.val.2 = (d.critical.gauge v) b.val.1 b.val.2) ∧
    (∀ μ x, IsInteriorBond T Yf μ x →
      current (aC T) hG d'.critical μ x = Ad (v x) (current (aC T) hG d.critical μ x)) ∧
    (∀ x, d'.transport x = v x * d.transport x) ∧
    (∀ A : Form1 N (SequenceAverages.N0 T),
      transportForm d'.transport A = fun μ x => Ad (v x) (transportForm d.transport A μ x)) ∧
    (∀ x, ‖((v x : Matˣ) : Mat) - 1‖ ≤ 3 * t) ∧
    (∃ μv : Site (SequenceAverages.N0 T) → Mat,
      ∀ x, μv x ∈ G.lieC ∧ ‖μv x‖ ≤ 6 * t ∧ v x = expU (Complex.I • μv x)) ∧
    ((∀ b, V b ∈ G.carrier) → ∀ x, v x ∈ G.carrier) := by
  intro v
  obtain ⟨hT1, hT2⟩ := chart_v_transport d d'
  have hexp : ∀ x, ∃ μ : Mat, μ ∈ G.lieC ∧ ‖μ‖ ≤ 6 * t ∧ (d'.wB x)⁻¹ * d.wB x = expU (Complex.I • μ) :=
    fun x => chart_v_exp hG ht (hw x) (hw' x) (hl x) (hl' x)
  choose μv hμv using hexp
  refine ⟨chart_v_config d d' hEq, chart_v_current d d' hEq hwc hwc', hT1, hT2,
    fun x => chart_v_bound (by linarith) (hw x) (hw' x), ⟨μv, fun x => hμv x⟩, fun hV x => ?_⟩
  obtain ⟨h1, h2⟩ := hreal hV
  exact chart_v_real (h1 x) (h2 x)

end RetainedSmallField
end CoreLean

end
