module

public import CoreLean.SFScalarTransportAnalytic

@[expose] public section

/-! Small reference and relative fields on a multiscale averaging region. -/

namespace CoreLean.RelativeAverage

open Lattices MultiscaleAverages BoxGeometry AxialStraightLattice RegularAverages
open scoped Matrix.Norms.L2Operator

variable {N h m k : ℕ}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- Reference configurations and relative fields with geometric
smallness bounds on a regional chain of averages. -/
structure RegionalLevelData (base : ∀ l, Site (nn h m k l)) (j : ℕ) (μ : Fin 4)
    (V : ∀ l, Config N (nn h m k l)) (e : ℝ) where
  reference : ∀ l, Config N (nn h m k l)
  relative : ∀ l, Form1 N (nn h m k l)
  curvature : ℕ → ℝ
  size : ℕ → ℝ
  isGaugeField : ∀ l, (reference l).IsGaugeField
  agrees : ∀ l < j, ∀ ν x, RB h j μ l x ν →
    V l ν (img h (base l) l x) =
      AverageHolo.moveC (reference l) (relative l) ν (img h (base l) l x)
  boxBounds : ∀ l < j, ∀ ρ x, RB h j μ (l + 1) x ρ →
    let y := img h (base l) l x
    (∀ ν κ z, LatticePaths.PlaqIn (LatticePaths.boxR y (loD h) (hiD h ρ ρ)) ν κ z →
      hs ((plaq (reference l) ν κ z : Mat) - 1) ≤ curvature l) ∧
    (∀ ν z, BoxBond y h ρ ν z → ‖relative l ν z‖ ≤ size l)
  small : ∀ l < j, 0 ≤ curvature l ∧ 0 ≤ size l ∧
    curvature l + size l ≤ e * ((((2 * h + 1 : ℕ) : ℝ)) ^ (j - l))⁻¹

/-- No averaging step is needed on a scale-zero bond. -/
def RegionalLevelData.zero (base : ∀ l, Site (nn h m k l)) (μ : Fin 4)
    (V : ∀ l, Config N (nn h m k l)) (e : ℝ) : RegionalLevelData base 0 μ V e where
  reference _ := oneC
  relative _ := 0
  curvature _ := 0
  size _ := 0
  isGaugeField _ := LevelsBridge.oneC_gauge
  agrees _ hl := (Nat.not_lt_zero _ hl).elim
  boxBounds _ hl := (Nat.not_lt_zero _ hl).elim
  small _ hl := (Nat.not_lt_zero _ hl).elim

end CoreLean.RelativeAverage
