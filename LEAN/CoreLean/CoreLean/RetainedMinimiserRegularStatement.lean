module

public import CoreLean.RetainedMinimalOrbitStatement
public import CoreLean.WideClassCover

@[expose] public section

/-! The second-order class regularity of the physical minimiser. -/

namespace CoreLean.RetainedVariational

open Lattices SeqDom SequenceAverages RetainedGauge
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => Matˣ
local notation "Cfg[" S "]" => Config N (SequenceAverages.N0 S)

/-- The covering-gauge clause of the minimal-orbit theorem, expressed
on the given domains with the smaller block size (L^{m₁}). -/
def RetainedMinimiserCoverData (G : GaugeGroup N) (S : SeqDom) (U : Cfg[S])
    (m₁ R₂ : ℕ) (aV₁ B₃ ε₁ : ℝ) : Prop :=
  ∀ j ≤ S.k, ∀ B : CoverGridBox, (∀ i, B.cells i = B.cells 0) →
    let M₁ := S.L ^ m₁
    let width := M₁ * S.L ^ j
    let a := sp S.L S.k j
    let side : ℝ := (B.cells 0 : ℝ) * M₁ * a
    let margin := 2 * R₂ * width
    2 * (R₂ : ℝ) * M₁ * a ≤ side → side * ε₁ ≤ 2 * aV₁ * R₂ * M₁ * a →
    (∃ x ∈ minimalOrbitCoverBox (a0 S) B width 0, minimalOrbitCoverProjection S x ∈ S.Ω j) →
    (∀ x ∈ minimalOrbitCoverBox (a0 S) B width margin,
      minimalOrbitCoverProjection S x ∈ S.Ω (j - 1) \ S.Ω (j + 1)) →
    ∃ (u : CoverSite → GLN) (A : Fin 4 → CoverSite → Mat),
      MinimalOrbitCubeGauge (G := G) S U B width j ((side / a) * (B₃ * ε₁ / 2)) A u

/-- The bond and interior stencil conclusions of the covering
regularity predicate, in units of the fine lattice spacing. -/
def RetainedMinimiserRegularOnCube (G : GaugeGroup N) (S : SeqDom) (U : Cfg[S])
    (j : ℕ) (c : CoverSite) (s : ℕ) (α : ℝ) : Prop :=
  ∃ (u : CoverSite → GLN) (A : Fin 4 → CoverSite → Mat),
    (∀ z ∈ Blocks.Box c s, u z ∈ G.carrier) ∧
    (∀ μ z, z ∈ Blocks.Box c s → z + Blocks.DomSeq.ez μ ∈ Blocks.Box c s →
      A μ z ∈ G.lie ∧ u z * U μ (Blocks.proj z) * (u (z + Blocks.DomSeq.ez μ))⁻¹ =
        expU (Complex.I • A μ z) ∧ ‖A μ z‖ ≤ ((s : ℝ) / (S.L : ℝ)^j) * α / (S.L : ℝ)^j) ∧
    (∀ μ ν z, z ∈ Blocks.Box c s → z + Blocks.DomSeq.ez μ ∈ Blocks.Box c s →
      z + Blocks.DomSeq.ez ν ∈ Blocks.Box c s → z + Blocks.DomSeq.ez μ + Blocks.DomSeq.ez ν ∈ Blocks.Box c s →
      ‖A ν (z + Blocks.DomSeq.ez μ) - A ν z‖ ≤ ((s : ℝ) / (S.L : ℝ)^j) * α / (S.L : ℝ)^(2*j)) ∧
    (∀ μ z, (∀ w, Blocks.supZ w z ≤ 1 → w ∈ Blocks.Box c s) →
      ‖Blocks.DomSeq.DsDA A μ z‖ ≤ ((s : ℝ) / (S.L : ℝ)^j) * α / (S.L : ℝ)^(3*j))

/-- Definition `regular-pairs`(ii) to second order, for the class. -/
def RetainedMinimiserRegularOnClass (G : GaugeGroup N) (S : SeqDom) (U : Cfg[S]) (α : ℝ) : Prop :=
  ∀ j ≤ S.k, ∀ c : CoverSite, ∀ s : ℕ,
    S.toDomSeq.LiftCube S.mM j (20 * S.L ^ S.mM * S.L ^ j) c s →
    RetainedMinimiserRegularOnCube G S U j c s α

/-- `cor:minimiser-regular`, with the same physical field and covering
gauges as the preceding minimal-orbit theorem. -/
def RetainedMinimiserRegularCorollary (G : GaugeGroup N) (S : SeqDom) (U : Cfg[S])
    (m₁ R₂ : ℕ) (aV₁ B₃ ε₁ : ℝ) : Prop :=
  S.L * R₂ * S.L^m₁ ≤ S.L^S.mM → 27 ≤ S.R → 1 ≤ R₂ →
  0 ≤ ε₁ → ε₁ ≤ aV₁ → 1 ≤ B₃ →
  40 * (S.L : ℝ)^S.mM * ε₁ ≤ aV₁ * R₂ * (S.L : ℝ)^m₁ →
  RetainedMinimiserCoverData G S U m₁ R₂ aV₁ B₃ ε₁ →
  RetainedMinimiserRegularOnClass G S U (B₃ * ε₁)

end

end CoreLean.RetainedVariational
