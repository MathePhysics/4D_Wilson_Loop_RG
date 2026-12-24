module

public import CoreLean.RetainedLandauGaugeStatement

@[expose] public section

/-! The gauge of a rectangular box on the covering lattice. -/

namespace CoreLean.RetainedGauge

open Lattices SequenceAverages RelativeAverage
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => Matˣ

/-- Covering lattice coordinates in units of the fine spacing. -/
abbrev CoverSite := Fin 4 → ℤ

/-- A rectangle consisting of consecutive grid cells in each direction. -/
structure CoverGridBox where
  firstCell : CoverSite
  cells : Fin 4 → ℕ
  cells_pos : ∀ μ, 0 < cells μ

/-- The fine sites of the rectangle, enlarged by `margin` fine spacings. The grid cell
side `width` is odd for the physical grids. -/
def CoverGridBox.fineSites (B : CoverGridBox) (width margin : ℕ) : Set CoverSite :=
  {x | ∀ μ,
    (width : ℤ) * B.firstCell μ - (width / 2 : ℕ) - margin ≤ x μ ∧
    x μ ≤ (width : ℤ) * (B.firstCell μ + B.cells μ - 1) + (width / 2 : ℕ) + margin}

/-- The fine step in a coordinate direction of the covering lattice. -/
def coverUnit (μ : Fin 4) : CoverSite := Pi.single μ 1

/-- Reduction of covering lattice coordinates modulo a fine lattice period. -/
def reduceCover (n : ℕ) (x : CoverSite) : Site n := fun μ => x μ

/-- The four corners of a covering plaquette belong to the region. -/
def CoverPlaqIn (P : Set CoverSite) (μ ν : Fin 4) (x : CoverSite) : Prop :=
  x ∈ P ∧ x + coverUnit μ ∈ P ∧ x + coverUnit ν ∈ P ∧
    x + coverUnit μ + coverUnit ν ∈ P

/-- The existing fine-lattice stencils can be evaluated at a point of the cover by
sampling its integer neighbours. Their shifts lie among the represented offsets. -/
def coverStencil {E : Type*} (F : Fin 4 → CoverSite → E) (x : CoverSite) : Fin 4 → Site 8 → E :=
  fun μ z => F μ (x + fun ν => if (z ν).val < 4 then ((z ν).val : ℤ) else ((z ν).val : ℤ) - 8)

/-- The ordinary plaquette evaluated on the covering lattice. -/
def coverPlaquette (U : Fin 4 → CoverSite → GLN) (μ ν : Fin 4) (x : CoverSite) : GLN :=
  plaq (coverStencil U x) μ ν 0

/-- The ordinary current evaluated at a covering bond from its six neighbouring plaquettes. -/
def coverCurrent {G : GaugeGroup N} (hG : G.LieInput) (a : ℝ)
    (U : Fin 4 → CoverSite → GLN) (μ : Fin 4) (x : CoverSite) : Mat :=
  current (a : ℂ) hG (coverStencil U x) μ 0

/-- The four quantities in `eq:cube-landau`, in the units of the box scale. -/
def CoverGaugeBounds (P : Set CoverSite) (a₀ a K : ℝ) (A : Fin 4 → CoverSite → Mat) : Prop :=
  ∀ μ x, x ∈ P →
    let Ax := coverStencil A x
    let one : Config N 8 := oneC
    a * ‖A μ x‖ ≤ K ∧
    (∀ ν : Fin 4, a ^ 2 * ‖Dfw (a₀ : ℂ) one ν (Ax μ) 0‖ ≤ K) ∧
    a ^ 3 * ‖Ds2 (a₀ : ℂ) one (D1 (a₀ : ℂ) one Ax) μ 0‖ ≤ K ∧
    a ^ 3 * ‖Lap (a₀ : ℂ) one (Ax μ) 0‖ ≤ K

/-- `prop:landau-variants` for the power-of-L propagator block size `L ^ m₁`. -/
def RetainedBoxGaugeTheorem {G : GaugeGroup N} (hG : G.LieInput) (L m₁ R₁ : ℕ) : Prop :=
  3 ≤ L → Odd L → 2 ≤ R₁ * L ^ m₁ →
  ∃ c₅' B₂' : ℝ, 0 < c₅' ∧ 0 ≤ B₂' ∧
    ∀ k j : ℕ, j ≤ k → ∀ (B : CoverGridBox) (M' : ℕ),
    (∀ μ, B.cells μ * L ^ m₁ ≤ M') → (∃ μ, B.cells μ * L ^ m₁ = M') →
    let width := L ^ (m₁ + j)
    let P := B.fineSites width 0
    let Pe := B.fineSites width (R₁ * width)
    let a₀ := eta L k
    let a := sp L k j
    ∀ (U₀ : Fin 4 → CoverSite → GLN) (α₀ : ℝ), 0 ≤ α₀ → (M' : ℝ) * α₀ ≤ c₅' →
    (∀ μ x, x ∈ Pe → x + coverUnit μ ∈ Pe → U₀ μ x ∈ G.carrier) →
    (∀ μ ν x, μ ≠ ν → CoverPlaqIn Pe μ ν x →
      hs ((coverPlaquette U₀ μ ν x : Mat) - 1) ≤ α₀ * (a₀ / a) ^ 2) →
    (∀ μ x, x ∈ Pe → x + coverUnit μ ∈ Pe →
      (∀ ν, ν ≠ μ → CoverPlaqIn Pe μ ν x ∧ CoverPlaqIn Pe μ ν (x - coverUnit ν)) →
      ‖coverCurrent hG a₀ U₀ μ x‖ ≤ α₀ / a ^ 3) →
    ∃ (u : CoverSite → GLN) (A : Fin 4 → CoverSite → Mat),
      (∀ x ∈ Pe, u x ∈ G.carrier) ∧ (∀ μ x, A μ x ∈ G.lie) ∧
      (∀ μ x, x ∈ Pe → x + coverUnit μ ∈ Pe →
        (u x)⁻¹ * U₀ μ x * u (x + coverUnit μ) = expU (Complex.I • ((a₀ : ℂ) • A μ x))) ∧
      CoverGaugeBounds P a₀ a (B₂' * M' * α₀) A

end

end CoreLean.RetainedGauge
