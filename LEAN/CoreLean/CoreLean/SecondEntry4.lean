module

public import CoreLean.BlockInverseIV
public import CoreLean.SecondEntry1
public import CoreLean.WilsonLoop.Lattice.PlaqIn

@[expose] public section

/-! # `lem:second-entry`, SE4: the units read the source through its `1`-form on the cube

The units `𝒰_□𝔰 = h_□G_□h_□f_𝔰` and `𝒱_□𝔰` of `lem:local-units`(iii) end with the multiplication by `h_□` of the
`1`-form `f_𝔰 = D^*_𝐔K + D_𝐔ψ + p` of the source (`fSource`), and `h_□` vanishes off `□̃⁰`
(`hWDir_zero_of_not_mem0`); so they read the source only through its `1`-form at the sites of `□̃⁰` (`unitU_read`,
`unitV_read`). The bonds at the sites of `□̃⁰` have their six plaquettes in `□̃¹`, hence in `X(ω)` for every walk with
the cube `□` (`six_of_enl0`): at them the second entries of quadruples agreeing at the interior bonds of `X(ω)` agree.
-/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace GridMaps

open Lattices WalkFamilies WalkBridge PartitionUnity WalkLocal LatticePaths SequenceAverages

variable {N : ℕ} {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R} {ΩD : Set (Tor (ellT S.L S.mT))}
  {hD : GridDirichlet S hM hR ΩD}

/-- **`h_□f` depends on `f` at the sites of `□̃⁰` only.** -/
lemma HL_hWDir_congr {q : Cube S hM hR} {f f' : Form1 N (SequenceAverages.N0 S)}
    (h : ∀ ν x, x ∈ enl q 0 → f ν x = f' ν x) :
    HL (hWDir S hM hR hD q) f = HL (hWDir S hM hR hD q) f' := by
  funext ν x
  simp only [HL_apply, hmul]
  by_cases hx : x ∈ enl q 0
  · rw [h ν x hx]
  · rw [hWDir_zero_of_not_mem0 hD hx]
    simp

variable [NeZero N] {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM) {G : GaugeGroup N} (hG : G.LieInput)

/-- **The unit `𝒰_□` reads the source through its `1`-form on `□̃⁰`.** -/
lemma unitU_read (q : Cube S hM hR) (U : Config N (SequenceAverages.N0 S))
    {s s' : Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S)}
    (h : ∀ ν x, x ∈ enl q 0 → fSource U s ν x = fSource U s' ν x) :
    unitU (hD := hD) hme heM hG q U s = unitU (hD := hD) hme heM hG q U s' := by
  unfold unitU
  simp only [LinearMap.comp_apply]
  rw [HL_hWDir_congr h]

/-- **The unit `𝒱_□` reads the source through its `1`-form on `□̃⁰`.** -/
lemma unitV_read (q : Cube S hM hR) (U : Config N (SequenceAverages.N0 S))
    {s s' : Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S)}
    (h : ∀ ν x, x ∈ enl q 0 → fSource U s ν x = fSource U s' ν x) :
    unitV (hD := hD) hme heM hG q U s = unitV (hD := hD) hme heM hG q U s' := by
  unfold unitV
  simp only [LinearMap.comp_apply]
  rw [HL_hWDir_congr h]

end GridMaps
end CoreLean
