module

public import CoreLean.RetainedRegularTerms
public import CoreLean.LayerPairMainStatement
public import CoreLean.StepCubes
public import CoreLean.CubeGeometry

@[expose] public section

/-! # `def:cube-gauge`: the cube `□₀` and its space of pairs

`def:cube-gauge`: "Let `□` be a cube of the step, with the base site `x_□` [...] `𝔘^c_{n+1}(□₀; α'₀, α'₁)` denotes the
set of the pairs on the bonds of `□₀` which are transforms of representatives satisfying the conditions (i)–(iii) of
Definition `def:pair-space` with `j = n + 1` and `X = □₀`, where (i) is the bound of the plaquettes of the real part
alone, and the condition (iv) for the order `m = n + 1` and the set `Z = □₀` [...] the one instance which is used: the
derived minimiser `U_{n+1,□₀}(𝐔; U)` is defined and satisfies `|U_{n+1,□₀}(𝐔; U)(∂p) − id| ≤ α'₀(a₀/a_{n+1})²` and
`a_{n+1}³‖J(U_{n+1,□₀}(𝐔; U))(b)‖ ≤ α'₀` for the plaquettes `p` and the bonds `b` of `□^{∼3}`. There is no box in the
condition (i) for `□₀`."

The corner `y_□ = s(k + ½)` of the grid `π_n` (`cornerPt`, `s = Ma_n`), the cube of the step `□` of side `2s` about it
(`stepCube`) and `□₀ = □^{∼5}` with the operation of `π_n` (`cube0`, as in `lem:layer-pair`(iv)). The representatives of the space are
`CubePairRep Q (n + 1) hn □₀` (`LayerPairMainStatement`, written for `lem:layer-pair`); the space is `cubePairSpace`.
The derived minimiser `𝐔₀` of a representative (`cubeDerived`) and the gauge of the cube (`CubeGauge`).
* `cornerPt`, `stepCube`, `cube0`, `gridSide_eq_stepSide`, `isScaleCube_stepCube`, `cornerPt_isCorner`,
  `tildeIter_stepCube`, `cube0_eq_cell`, `cubePairSpace`, `cubeDerived`, `cubeMkPair`, `CubeGauge`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceOperators LatticePaths PairConcrete RetainedVariational StepCubes
  SequenceIndex

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

variable (S : SeqDom)

/-- The corner `y_□ = s(k + ½)` of the grid `π_n`, the centre of the cube of the step with the index `k`. -/
def cornerPt (n : ℕ) (k : Fin 4 → Fin (stepQ S n)) : Tor (ellT S.L S.mT) :=
  fun ν => ((stepSide S n * (((k ν : ℕ) : ℝ) + 1 / 2) : ℝ) : AddCircle (ellT S.L S.mT))

/-- The cube of the step `□`: side `2Ma_n` about the corner, the union of the `2⁴` cubes of `π_n` at the corner. -/
def stepCube (n : ℕ) (k : Fin 4 → Fin (stepQ S n)) : Set (Tor (ellT S.L S.mT)) :=
  cell (2 * stepSide S n) (cornerPt S n k)

/-- `□₀ = □^{∼5}` (the operation `∼` of `π_n`), as in `lem:layer-pair`(iv). -/
def cube0 (n : ℕ) (k : Fin 4 → Fin (stepQ S n)) : Set (Tor (ellT S.L S.mT)) :=
  tildeIter S (gridSide S (S.L ^ S.mM) n) 5 (stepCube S n k)

theorem gridSide_eq_stepSide (n : ℕ) : gridSide S (S.L ^ S.mM) n = stepSide S n := by
  unfold gridSide stepSide
  push_cast
  ring

/-- **The cubes of the step are the cubes of `IsScaleCube`**: `y_□ + s/2 = s(k + 1)` lies on `sℤ⁴`. -/
theorem isScaleCube_stepCube (n : ℕ) (k : Fin 4 → Fin (stepQ S n)) : IsScaleCube S n (stepCube S n k) := by
  refine ⟨cornerPt S n k, fun ν => ⟨((k ν : ℕ) : ℤ) + 1, ?_⟩, by rw [gridSide_eq_stepSide]; rfl⟩
  rw [gridSide_eq_stepSide]
  show ((stepSide S n * (((k ν : ℕ) : ℝ) + 1 / 2) : ℝ) : AddCircle (ellT S.L S.mT)) +
      ((stepSide S n / 2 : ℝ) : AddCircle (ellT S.L S.mT)) = ((((((k ν : ℕ) : ℤ) + 1 : ℤ) : ℝ) * stepSide S n : ℝ) :
        AddCircle (ellT S.L S.mT))
  rw [← AddCircle.coe_add]
  congr 1
  push_cast
  ring

/-- The corner of the grid `π_n` is a corner in every coordinate: `y_□ + s/2 = s(k + 1)`. -/
theorem cornerPt_isCorner (n : ℕ) (k : Fin 4 → Fin (stepQ S n)) (ν : Fin 4) :
    CubeGeometry.IsCornerC (ellT S.L S.mT) (stepSide S n) (cornerPt S n k ν) := by
  refine ⟨((k ν : ℕ) : ℤ) + 1, ?_⟩
  show ((stepSide S n * (((k ν : ℕ) : ℝ) + 1 / 2) : ℝ) : AddCircle (ellT S.L S.mT)) +
      ((stepSide S n / 2 : ℝ) : AddCircle (ellT S.L S.mT)) = ((((((k ν : ℕ) : ℤ) + 1 : ℤ) : ℝ) * stepSide S n : ℝ) :
        AddCircle (ellT S.L S.mT))
  rw [← AddCircle.coe_add]
  congr 1
  push_cast
  ring

/-- **`□^{∼m}` is the cube of side `2(m + 1)Ma_n` about the corner**, for `n ≤ k`. -/
theorem tildeIter_stepCube {n : ℕ} (hn : n ≤ S.k) (k : Fin 4 → Fin (stepQ S n)) (m : ℕ) :
    tildeIter S (gridSide S (S.L ^ S.mM) n) m (stepCube S n k) =
      cell (2 * (((1 + m : ℕ) : ℝ) * stepSide S n)) (cornerPt S n k) := by
  have hM : Even (stepQ S n) := ⟨S.L ^ (S.mT + S.k - S.mM - n), by unfold stepQ; ring⟩
  rw [gridSide_eq_stepSide]
  have e : stepCube S n k = cell (2 * (((1 : ℕ) : ℝ) * stepSide S n)) (cornerPt S n k) := by
    unfold stepCube; congr 1; push_cast; ring
  rw [e]
  exact CubeGeometry.tildeIter_cell S (stepSide_pos S n) (ellT_eq_stepQ S hn) hM (cornerPt_isCorner S n k) le_rfl m

/-- `□₀ = □^{∼5}` is the cube of side `12Ma_n` about the corner. -/
theorem cube0_eq_cell {n : ℕ} (hn : n ≤ S.k) (k : Fin 4 → Fin (stepQ S n)) :
    cube0 S n k = cell (2 * (6 * stepSide S n)) (cornerPt S n k) := by
  unfold cube0
  rw [tildeIter_stepCube S hn k 5]
  norm_num

variable {S} {hG : G.LieInput}

/-- **`𝔘^c_{n+1}(□₀; α'₀, α'₁)`**: the pairs on the bonds of `□₀` with a representative (`CubePairRep`). The core's set
also contains their complex gauge transforms; the gauge of the cube is defined at the representatives. -/
def cubePairSpace (Q : PairSetting hG S) (n : ℕ) (hn : n + 1 ≤ S.k) (k : Fin 4 → Fin (stepQ S n)) (α₀ α₁ : ℝ) :
    Set (PairOn (N := N) S (cube0 S n k)) :=
  {q | ∃ U A', CubePairRep Q (n + 1) hn (cube0 S n k) α₀ α₁ q U A'}

/-- The derived minimiser `𝐔₀ = U_{n+1,□₀}(𝐔; U)` of a representative. -/
def cubeDerived (Q : PairSetting hG S) (n : ℕ) (hn : n + 1 ≤ S.k) (k : Fin 4 → Fin (stepQ S n))
    (q : PairOn (N := N) S (cube0 S n k)) (U : SupportedConfig S (fineSet S (cube0 S n k)) N) :
    Config N (SequenceAverages.N0 S) :=
  derivedMinimiser S hG Q.P Q.mc (n + 1) hn Q.mc_le Q.m₁_le (cube0 S n k)
    (supportedConfigValue S (fineSet S (cube0 S n k)) U) (pairConfig S q)

/-- The pair `(e^{ia₀A'}U, 𝐉)` on the bonds of `□₀`. -/
def cubeMkPair (n : ℕ) (k : Fin 4 → Fin (stepQ S n)) (A' : XBonds S (cube0 S n k) → Mat)
    (U : SupportedConfig S (fineSet S (cube0 S n k)) N) (J : XBonds S (cube0 S n k) → Mat) :
    PairOn (N := N) S (cube0 S n k) :=
  (fun b => expU ((Complex.I * aC S) • A' b) * U b, J)

/-- **A gauge of the cube** (`def:cube-gauge`), with the base site `x_□`: to every representative `(q, U, A')` of
`𝔘^c_{n+1}(□₀; α'₀, α'₁)` a gauge transformation `w` and a `1`-form `𝔥` with (i) `𝐔₀^w = e^{ia₀𝔥}` on the bonds of
`□₀`; (ii) holomorphy in `A'` on an open set containing the admissible `A'`, and values in `G` and `𝔤` at gauge fields;
(iii) the covariance under the complex gauge transformations of the sites of `□₀`. -/
structure CubeGauge (Q : PairSetting hG S) (n : ℕ) (hn : n + 1 ≤ S.k) (k : Fin 4 → Fin (stepQ S n))
    (α₀ α₁ : ℝ) (xb : Site (SequenceAverages.N0 S)) where
  w : PairOn (N := N) S (cube0 S n k) → SupportedConfig S (fineSet S (cube0 S n k)) N →
    (XBonds S (cube0 S n k) → Mat) → Site (SequenceAverages.N0 S) → Matˣ
  h : PairOn (N := N) S (cube0 S n k) → SupportedConfig S (fineSet S (cube0 S n k)) N →
    (XBonds S (cube0 S n k) → Mat) → Form1 N (SequenceAverages.N0 S)
  /-- (i) `𝐔₀^w = e^{ia₀𝔥}` on the bonds of `□₀`. -/
  gauge_eq : ∀ q U A', CubePairRep Q (n + 1) hn (cube0 S n k) α₀ α₁ q U A' →
    ∀ μ x, x ∈ bondsOf (fineSet S (cube0 S n k)) μ →
    (cubeDerived Q n hn k q U).gauge (w q U A') μ x = expU ((Complex.I * aC S) • h q U A' μ x)
  /-- (ii) `w` and `𝔥` are holomorphic functions of `A'`. -/
  holo : ∀ (U : SupportedConfig S (fineSet S (cube0 S n k)) N) (J : XBonds S (cube0 S n k) → Mat),
    ∃ O : Set (XBonds S (cube0 S n k) → Mat), IsOpen O ∧
      (∀ A', CubePairRep Q (n + 1) hn (cube0 S n k) α₀ α₁ (cubeMkPair n k A' U J) U A' → A' ∈ O) ∧
      (∀ x, DifferentiableOn ℂ (fun A' => ((w (cubeMkPair n k A' U J) U A' x : Matˣ) : Mat)) O) ∧
      ∀ μ y, DifferentiableOn ℂ (fun A' => h (cubeMkPair n k A' U J) U A' μ y) O
  /-- (ii) values in `G` and `𝔤` when `𝐔` is a gauge field. -/
  real : ∀ q U A', CubePairRep Q (n + 1) hn (cube0 S n k) α₀ α₁ q U A' → (∀ b, A' b ∈ G.lie) →
    (∀ x, w q U A' x ∈ G.carrier) ∧ ∀ μ y, h q U A' μ y ∈ G.lie
  /-- `𝔥` has its values in `𝔤^c`. -/
  lie : ∀ q U A', CubePairRep Q (n + 1) hn (cube0 S n k) α₀ α₁ q U A' → ∀ μ y, h q U A' μ y ∈ G.lieC
  /-- (iii) the covariance: for representatives `q` and `q^u`, the transformation `ū` which equals `u` at the points of
  the determining set of the minimal sequence of `□₀` of the order `n + 1` and maps `𝐔₀(q)` to `𝐔₀(q^u)` on the bonds of
  `□₀` exists, is unique on the sites of `□₀`, and the assignment at `q^u` is `u(x_□)wū^{−1}` and `Ad_{u(x_□)}𝔥`. -/
  cov : ∀ q U A' (u : Site (SequenceAverages.N0 S) → Matˣ) U' A'', (∀ x, u x ∈ G.complexified) →
    CubePairRep Q (n + 1) hn (cube0 S n k) α₀ α₁ q U A' →
    CubePairRep Q (n + 1) hn (cube0 S n k) α₀ α₁ (gaugePair S u q) U' A'' →
    ∃ ub : Site (SequenceAverages.N0 S) → Matˣ,
      (∀ y : BPt (derivedSeq S hG Q.P Q.mc (n + 1) hn Q.mc_le (cube0 S n k)),
        ub (crd S 0 y.val.2) = u (crd S 0 y.val.2)) ∧
      (∀ μ x, x ∈ bondsOf (fineSet S (cube0 S n k)) μ →
        cubeDerived Q n hn k (gaugePair S u q) U' μ x = (cubeDerived Q n hn k q U).gauge ub μ x) ∧
      (∀ ub' : Site (SequenceAverages.N0 S) → Matˣ,
        (∀ y : BPt (derivedSeq S hG Q.P Q.mc (n + 1) hn Q.mc_le (cube0 S n k)),
          ub' (crd S 0 y.val.2) = u (crd S 0 y.val.2)) →
        (∀ μ x, x ∈ bondsOf (fineSet S (cube0 S n k)) μ →
          cubeDerived Q n hn k (gaugePair S u q) U' μ x = (cubeDerived Q n hn k q U).gauge ub' μ x) →
        ∀ x ∈ fineSet S (cube0 S n k), ub' x = ub x) ∧
      (∀ x ∈ fineSet S (cube0 S n k), w (gaugePair S u q) U' A'' x = u xb * w q U A' x * (ub x)⁻¹) ∧
      ∀ μ y, h (gaugePair S u q) U' A'' μ y = Ad (u xb) (h q U A' μ y)

end RetainedSmallField
end CoreLean

end
