module

public import CoreLean.LAKBounds
public import CoreLean.LAA2Holo
public import CoreLean.LACentres
public import CoreLean.LAConsTermLocal
public import CoreLean.LACubeChartConfig
public import CoreLean.LACubeScaleSites
public import CoreLean.LACubeTQTransport
public import CoreLean.LAPairQY
public import CoreLean.LAStepTerms
public import CoreLean.LAVpairSplit
public import CoreLean.SecondEntry1
public import CoreLean.LAOldConstituents
public import CoreLean.LASrcTransport
public import CoreLean.LAV1

@[expose] public section

/-! # `prop:localised-action`(v): the functions of the constituents vanish at the zero field, and no bond of `𝖻(𝒪)`
has its point in a union which does not meet `𝒪`

BALABAN_CORE.tex, the argument after `eq:constituent-expansion`: "the field vanishes on the centre by the locality, and
`𝖪_𝔠 = 0`". The functions `𝖪_𝔠` of the three kinds vanish at the field `0` (`consKf_zero`): the terms treated directly
by `KDirect_zero` and `KAction_zero`, and the cube function `𝖪_□` because its integrand is the derivative of the box
function in the direction `ζ_□𝓗 = 0` (`boxInt_zero_dir`). For the first two terms of `eq:potential-background` the proof
of (v) uses `lem:remainder-local`(ii) and (v): they vanish when no bond of the frame has its point in a cube of `Y`,
which holds for the frames of bonds with an end in `Λ` when `Y` does not meet `Λ`, for instance for the frames in
`𝖻(𝒪)` when `Y` does not meet `𝒪` (`bset_far`, by `meet_of_bL`).
* `boxInt_zero_dir`, `KCube_zero_field`, `consKf_zero`, `bset_far`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete MultiscaleAverages
  StepCubes RetainedGauge

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

/-- **The cube integral in the direction `0` vanishes.** -/
theorem boxInt_zero_dir {hG : G.LieInput} {S : SeqDom} (Q : PairSetting hG S) (Z : Set (Tor (ellT S.L S.mT))) {j : ℕ}
    (hj : j ≤ S.k) (F : (LBond (zoneT S Q Z j hj) → G.lieCSubmodule hG) → ℂ) (h Ap : Form1 N (SequenceAverages.N0 S)) :
    boxInt Q Z hj F h Ap 0 = 0 := by
  unfold boxInt
  simp only [map_zero, intervalIntegral.integral_zero]

/-- **`𝖪_□` vanishes at the field `0`.** -/
theorem KCube_zero_field {S : SeqDom} {n : ℕ} {hG : G.LieInput} (Q : PairSetting hG S) (D : OldTermData S n)
    (E : ℕ → TermFamily (N := N) S) (β : ℕ → ℝ) (m : Fin (n + 1)) (k : {k : Fin 4 → Fin (stepQ S m) // IsGood S m k})
    (cZ : ∀ (τ : OldTerm S) (hj : τ.scale ≤ S.k), ZoneChart S Q (box S n τ) τ.scale hj)
    (h : Form1 N (SequenceAverages.N0 S)) (Θ : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ) :
    KCube Q D E β m k cZ h Θ 0 = 0 := by
  have hA : cubeFieldA S Θ (zetaSite (some ⟨m, k⟩)) (0 : Form1 N (SequenceAverages.N0 S)) = 0 := by
    funext ν y
    simp [cubeFieldA, zetaField, Ad]
  unfold KCube
  refine (finsum_congr fun τ => ?_).trans finsum_zero
  split_ifs with hτ
  · rw [hA, boxInt_zero_dir, mul_zero]
  · rfl

/-- **The functions of the constituents vanish at the field `0`** (see the module documentation). -/
theorem consKf_zero {S : SeqDom} {n : ℕ} (hG : G.LieInput) (Q : PairSetting hG S) (OD : OldTermData S n)
    (E : ℕ → TermFamily (N := N) S) (β : ℕ → ℝ)
    (cZ : ∀ (τ : OldTerm S) (hj : τ.scale ≤ S.k), ZoneChart S Q (box S n τ) τ.scale hj)
    (U₀ : Config N (SequenceAverages.N0 S))
    (hc : ∀ (m : Fin (n + 1)) (_ : {k : Fin 4 → Fin (stepQ S m) // IsGood S m k}), Form1 N (SequenceAverages.N0 S))
    (Θc : ∀ (m : Fin (n + 1)) (_ : {k : Fin 4 → Fin (stepQ S m) // IsGood S m k}),
      Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ)
    (k : ConsIdx S n) : consKf hG Q OD E β cZ U₀ hc Θc k 0 = 0 := by
  rcases k with ⟨⟨j, X, z⟩ | ⟨j, z⟩, i⟩ | ⟨m, k⟩
  · show KDirect (n := n) hG (E j) z i (currentPair S hG X U₀) (formProj hG 0) = 0
    rw [map_zero]
    exact KDirect_zero (E j) z i _
  · exact KAction_zero (β j) (OD.φ j) j z i U₀
  · show KCube Q OD E β m k cZ (hc m k) (Θc m k) (formProj hG 0) = 0
    rw [map_zero]
    exact KCube_zero_field Q OD E β m k cZ _ _

/-- **No bond of a frame of bonds with an end in `Λ` has its point in a union of cubes of `π_n` which does not meet
`Λ`**, `Λ` a union of cubes of `π_n`; for `Λ = 𝒪` the frames in `𝖻(𝒪)`. -/
theorem bset_far (S : SeqDom) {n : ℕ} (hn : n ≤ S.k) (hM2 : 2 ≤ S.L ^ S.mM) {Λs : Set (Tor (ellT S.L S.mT))}
    (hΛ : IsCubeUnion S (gridSide S (S.L ^ S.mM) n) Λs)
    (bset : Finset (Fin 4 × Site (nn (hS S) S.mT S.k n)))
    (hbΛ : ∀ b ∈ bset, levelPoint S n b.2 ∈ Λs ∨ levelPoint S n (b.2 + unit _ b.1) ∈ Λs)
    {Y : Set (Tor (ellT S.L S.mT))} (hY : IsCubeUnion S (gridSide S (S.L ^ S.mM) n) Y)
    (hYΛ : ¬ (Y ∩ Λs).Nonempty) (μ : Fin 4) (z : Site (nn (hS S) S.mT S.k n))
    (hz : levelPoint S n z ∈ Y) : (μ, z) ∉ bset := fun hb =>
  hYΛ (meet_of_bL S hn hM2 hΛ hY (b := (μ, z)) (hbΛ _ hb) hz)

end RetainedSmallField
end CoreLean
