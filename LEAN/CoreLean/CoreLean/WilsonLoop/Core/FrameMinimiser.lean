module

public import CoreLean.WilsonLoop.Core.DensityConstants
public import CoreLean.WilsonLoop.Core.MinimiserTests

/-!
# The numbers of the minimiser of a density, chosen before the block size

Core (`BALABAN_CORE.tex`), `def:admissible` and the order of the choices in Section `sec:labels`: the
radius `r_G`, the numbers of `thm:minimiser` and the block size `M_c` depend on `L` and `G` only, and are
fixed before `κ` and `M`.  The numbers of a density are formed later, for a cube system `C` whose scale
factor is `L`; `DensityConstants.HasMinimiser` says that its numbers of the minimiser are the given ones.

## Main definitions and results

* `MinimiserConstants.IsSame`: two systems of numbers, for radii and scale factors which are equal but
  not by definition, are the same.
* `DensityConstants.HasMinimiser`: the numbers of the minimiser and the block size `M_c` of a density are
  given ones.
* `DensityConstants.HasMinimiser.isMinimalOrbit`: `thm:minimiser` holds at the numbers of the density.
* `DensityConstants.HasMinimiser.usesMinimiserConstants`: its tests are formed with these numbers.

## References

* Core `thm:minimiser`, `def:admissible`, `def:cube-minimiser`.
-/

@[expose] public section

noncomputable section

namespace CoreLean.WilsonLoop

variable {N : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N]

/-- **Two systems of numbers of `thm:minimiser` are the same**, for radii and scale factors which are
equal but not by definition. -/
def MinimiserConstants.IsSame {r r' : ℝ} {L L' : ℕ} (K' : MinimiserConstants G r' L')
    (K : MinimiserConstants G r L) : Prop :=
  (⟨(r', L'), K'⟩ : Σ p : ℝ × ℕ, MinimiserConstants G p.1 p.2) = ⟨(r, L), K⟩

namespace MinimiserConstants.IsSame

variable {r r' : ℝ} {L L' : ℕ} {K' : MinimiserConstants G r' L'} {K : MinimiserConstants G r L}

theorem r_eq (h : K'.IsSame K) : r' = r :=
  congrArg (fun p : Σ p : ℝ × ℕ, MinimiserConstants G p.1 p.2 ↦ p.1.1) h

theorem L_eq (h : K'.IsSame K) : L' = L :=
  congrArg (fun p : Σ p : ℝ × ℕ, MinimiserConstants G p.1 p.2 ↦ p.1.2) h

theorem trans {r'' : ℝ} {L'' : ℕ} {K'' : MinimiserConstants G r'' L''} (h : K''.IsSame K')
    (h' : K'.IsSame K) : K''.IsSame K := Eq.trans h h'

/-- `thm:minimiser` holds at the same numbers. -/
theorem isMinimalOrbit (h : K'.IsSame K) {hr : G.IsLogRadius r}
    {hr' : G.IsLogRadius r'} {hG : G.LieInput} (hK : K.IsMinimalOrbit hr hG) :
    K'.IsMinimalOrbit hr' hG := by
  cases h
  exact hK

/-- The plaquette tests formed with the same numbers are the same. -/
theorem cubeTestParams_eq (h : K'.IsSame K) (hr : G.IsLogRadius r) (hr' : G.IsLogRadius r')
    (hG : G.LieInput) (C : CubeSystem) (eMc : ℕ) (heMc : eMc ≤ C.mT) :
    K'.cubeTestParams hr' hG C eMc heMc = K.cubeTestParams hr hG C eMc heMc := by
  cases h
  rfl

end MinimiserConstants.IsSame

/-- **The numbers of the minimiser of a density are given ones**, which are fixed with `L` and `G`, before
`κ` and the block size `M` (Core, `def:admissible`): the numbers of `thm:minimiser` with the radius
`r_G`, and the block size `M_c = L^{eMc}`. -/
structure DensityConstants.HasMinimiser {C : CubeSystem} (c : DensityConstants C G) {r : ℝ} {L : ℕ}
    (K : MinimiserConstants G r L) (eMc : ℕ) : Prop where
  isSame : c.minimiser.IsSame K
  eMc_eq : c.eMc = eMc

namespace DensityConstants.HasMinimiser

variable {C : CubeSystem} {c : DensityConstants C G} {r : ℝ} {L : ℕ} {K : MinimiserConstants G r L}
  {eMc : ℕ}

/-- `thm:minimiser` holds at the numbers of the density. -/
theorem isMinimalOrbit (h : c.HasMinimiser K eMc)
    {hr : G.IsLogRadius r} {hG : G.LieInput} (hK : K.IsMinimalOrbit hr hG) :
    c.minimiser.IsMinimalOrbit c.hr c.hG :=
  h.isSame.isMinimalOrbit hK

/-- The tests of the density are formed with the given numbers. -/
theorem usesMinimiserConstants (h : c.HasMinimiser K eMc) (hr : G.IsLogRadius r) (hG : G.LieInput) :
    c.historyTests.UsesMinimiserConstants K hr hG eMc := by
  obtain ⟨hK, rfl⟩ := h
  exact ⟨hK.L_eq, c.heMc, hK.cubeTestParams_eq hr c.hr c.hG C c.eMc c.heMc⟩

end DensityConstants.HasMinimiser

end CoreLean.WilsonLoop

end
