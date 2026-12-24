module

public import CoreLean.RetainedVariationalSupportedCritical
public import CoreLean.RetainedLandauBoxStatement

@[expose] public section

/-! The minimal orbit and the regularity of its representatives on covering cubes. -/

namespace CoreLean.RetainedVariational

open Lattices SeqDom SequenceAverages SequenceIndex RelativeAverage RetainedGauge LatticePaths
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => Matˣ
local notation "Fine[" S "]" => Site (SequenceAverages.N0 S)
local notation "Cfg[" S "]" => Config N (SequenceAverages.N0 S)

/-- The continuous box in the covering space corresponding to consecutive
grid cells, enlarged by a margin measured in fine spacings. -/
def minimalOrbitCoverBox (a₀ : ℝ) (B : CoverGridBox) (width margin : ℕ) : Set (Fin 4 → ℝ) :=
  {x | ∀ μ,
    a₀ * ((width : ℝ) * (B.firstCell μ : ℝ) - (width : ℝ) / 2 - margin) ≤ x μ ∧
    x μ ≤ a₀ * ((width : ℝ) * ((B.firstCell μ : ℝ) + B.cells μ - 1) + (width : ℝ) / 2 + margin)}

/-- The quotient map on the physical covering space. -/
def minimalOrbitCoverProjection (S : SeqDom) (x : Fin 4 → ℝ) : Tor (ellT S.L S.mT) :=
  fun μ => (x μ : AddCircle (ellT S.L S.mT))

/-- Gauge and Lie form on the covering cube, with the four scaled bounds
in the real normalisation of the box-gauge statement. -/
def MinimalOrbitCubeGauge {G : GaugeGroup N} (S : SeqDom) (U : Cfg[S])
    (B : CoverGridBox) (width j : ℕ) (K : ℝ)
    (A : Fin 4 → CoverSite → Mat) (u : CoverSite → GLN) : Prop :=
  let P := B.fineSites width 0
  (∀ x ∈ P, u x ∈ G.carrier) ∧ (∀ i x, A i x ∈ G.lie) ∧
  (∀ i x, x ∈ P → x + coverUnit i ∈ P →
    u x * U i (reduceCover (SequenceAverages.N0 S) x) * (u (x + coverUnit i))⁻¹ =
      expU (Complex.I • ((a0 S : ℂ) • A i x))) ∧
  CoverGaugeBounds P (a0 S) (sp S.L S.k j) K A

/-- The stated Hölder estimate on the forward differences on a covering
cube, using its intrinsic lattice distance. -/
def MinimalOrbitCubeHolder (S : SeqDom) (B : CoverGridBox) (width j : ℕ)
    (CInterior : ℝ → ℝ) (K : ℝ) (A : Fin 4 → CoverSite → Mat) : Prop :=
  ∀ β : ℝ, 0 < β → β < 1 → ∀ i ν x x', x ∈ B.fineSites width 0 → x' ∈ B.fineSites width 0 →
    let dist₁ := a0 S * ∑ μ : Fin 4, (((x μ - x' μ).natAbs : ℕ) : ℝ)
    let a := sp S.L S.k j
    let one : Config N 8 := oneC
    dist₁ ≤ a →
    ‖Dfw (a0 S : ℂ) one ν (coverStencil A x' i) 0 -
      Dfw (a0 S : ℂ) one ν (coverStencil A x i) 0‖ ≤
      CInterior β * K / a^2 * (dist₁ / a)^β

/-- The two covering-cube conclusions at a chosen physical configuration. -/
def RetainedMinimalOrbitCoverAt {G : GaugeGroup N} (S : SeqDom) (U : Cfg[S])
    (L m₁ R₂ : ℕ) (aV1 B₃ ε₁ : ℝ) (CInterior : ℝ → ℝ) : Prop :=
  let M₁ := L ^ m₁
      ∀ j ≤ S.k, ∀ B : CoverGridBox, (∀ i, B.cells i = B.cells 0) →
        let width := M₁ * L ^ j
        let a := sp S.L S.k j
        let side : ℝ := (B.cells 0 : ℝ) * M₁ * a
        let margin := 2 * R₂ * width
        let layerRegion := S.Ω (j - 1) \ S.Ω (j + 1)
        2 * (R₂ : ℝ) * M₁ * a ≤ side → side * ε₁ ≤ 2 * aV1 * R₂ * M₁ * a →
        (∃ x ∈ minimalOrbitCoverBox (a0 S) B width 0, minimalOrbitCoverProjection S x ∈ S.Ω j) →
        (∀ x ∈ minimalOrbitCoverBox (a0 S) B width margin,
          minimalOrbitCoverProjection S x ∈ layerRegion) →
        (∃ (u : CoverSite → GLN) (A : Fin 4 → CoverSite → Mat),
          MinimalOrbitCubeGauge (G := G) S U B width j ((side / a) * (B₃ * ε₁ / 2)) A u) ∧
        (5 ≤ M₁ → (side + 2 * M₁ * a) * ε₁ ≤ 2 * aV1 * R₂ * M₁ * a →
          (∀ x ∈ minimalOrbitCoverBox (a0 S) B width (margin + width),
            minimalOrbitCoverProjection S x ∈ layerRegion) →
          ∃ (u : CoverSite → GLN) (A : Fin 4 → CoverSite → Mat),
            MinimalOrbitCubeGauge (G := G) S U B width j ((side / a) * B₃ * ε₁) A u ∧
              MinimalOrbitCubeHolder S B width j CInterior ((side / a) * B₃ * ε₁) A)

/-- The four conclusions at the actual data of one physical sequence. -/
def RetainedMinimalOrbitAt {G : GaugeGroup N} (hG : G.LieInput) (S : SeqDom)
    (L m₁ R₂ : ℕ) (aV0 aV1 B₃ ε₁ : ℝ) (V : LBond S → GLN) (CInterior : ℝ → ℝ) : Prop :=
  let M₁ := L ^ m₁
    ∃ U : Cfg[S],
      RegularField S hG U (B₃ * ε₁) ∧ MinimalField S hG aV0 V U ∧
      (∀ W : Cfg[S], (W ∈ DataFibre S G V ∧ RegularField S hG W aV0 ∧ CriticalField S hG W) ↔
        ∃ u : Fine[S] → GLN, (∀ x, u x ∈ G.carrier) ∧ RetainedAxialRepresentative.FixesDetermining S u ∧
          W = U.gauge u) ∧
      RetainedMinimalOrbitCoverAt (G := G) S U L m₁ R₂ aV1 B₃ ε₁ CInterior

/-- The existence, orbit and two covering-cube conclusions of
Theorem `thm:minimiser`. The constants before the conclusion are those
of the earlier results named by the manuscript. -/
def RetainedMinimalOrbitTheorem {G : GaugeGroup N} (hG : G.LieInput) (L m₁ R₁ : ℕ)
    (ρb c4 c5Box Cpf c5 a5 cb CJ B5 C3 : ℝ) (CInterior : ℝ → ℝ) : Prop :=
  let M₁ := L ^ m₁
  ∃ (R₂ : ℕ) (aV0 aV1 B₃ : ℝ), R₁ ≤ R₂ ∧ ρb ≤ ((R₂ * M₁ : ℕ) : ℝ) ∧
    0 < aV0 ∧ 0 < aV1 ∧ 1 ≤ B₃ ∧ 2 * B₃ * aV1 ≤ aV0 ∧ aV0 ≤ c4 / (L : ℝ)^2 ∧
    B₃ * aV1 ≤ cb ∧ (20 * (L : ℝ) + 3 * R₁) * M₁ * (L : ℝ)^3 * aV0 ≤ c5Box ∧
    2 * ((M₁ : ℝ) + 1) * Cpf * aV0 ≤ min c5 a5 ∧
    2 * (L : ℝ)^3 * (1 + CJ) * (1 + 10 * B5) * Cpf * aV1 ≤ aV0 ∧
    2 * (1 + 10 * B5) * Cpf * aV1 ≤ cb ∧
    1024 * (B5 + Real.sqrt N * Cpf) * Cpf * aV1 ≤ 1 ∧
    4 * (L : ℝ) * B5 * Cpf * aV1 ≤ min (c4 / 2) (2 * C3)⁻¹ ∧
    ∀ (S : SeqDom), S.L = L → S.mM = m₁ → R₂ ≤ S.R →
      10 * S.L ^ S.mM < S.L ^ S.mT →
    ∀ (V : LBond S → GLN), (∀ c, V c ∈ G.carrier) →
    ∀ ε₁ : ℝ, 0 ≤ ε₁ → ε₁ ≤ aV1 → RegularData S V ε₁ →
    RetainedMinimalOrbitAt hG S L m₁ R₂ aV0 aV1 B₃ ε₁ V CInterior

end

end CoreLean.RetainedVariational
