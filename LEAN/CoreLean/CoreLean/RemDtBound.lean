module

public import CoreLean.RemFrame
public import CoreLean.UnitFormBound
public import CoreLean.UnitMapsProof

@[expose] public section

/-! # The bound of `D̃` at a configuration small on a set containing the box

The proof of `lem:remainder-local`: "`B' = B − hD̃(B)` is defined … with `‖B'‖_∞ ≤ 2‖B‖_∞` (`lem:unit-maps`(iii))",
at the bonds of `𝖼(𝒪)` whose boxes lie where the quadruple is admissible (`lem:unit-objects`). `D̃` at a bond reads the
configuration on `B¹(c)` only (`Dt_local`, from `unitLog_local`); at `Mⁿ(U)` with `U = e^{iB}U₀` small on a set `Q`
containing the box, `Mⁿ(U)` is `e^{iX}W` on `B¹(c)` with a gauge field `W` of small plaquettes and a small `X`
(`moved_frame_small` for the constant family), and `lem:unit-maps`(iii) at `e^{iX}W` gives
`‖D̃(B)(c)‖ ≤ C_ul‖B‖_c²` for `‖B‖_c ≤ a₇` (`unit_Dt_small`).
* `Dt_local`, `unit_Dt_small`. -/

open scoped Matrix.Norms.L2Operator
open Filter Topology

noncomputable section

namespace CoreLean
namespace RetainedUnit

open Lattices SeqDom SequenceAverages MultiscaleAverages LatticePaths RelativeAverage RegularAverages
  AxialStraightLattice RetainedGauge AxialReference

variable {N : ℕ}

/-- **`D̃` at a bond reads the configuration on `B¹(c)` only.** -/
theorem Dt_local {n : ℕ} [NeZero n] {h : ℕ} (hn : 4 * h + 2 ≤ n) {y : Site n} {μ : Fin 4} {V V' : Config N n}
    (hVV : ∀ ν z, BondBc y h μ ν z → V ν z = V' ν z) (a : ℝ) (B : Form1 N n) :
    Dt V y μ h a B = Dt V' y μ h a B :=
  Dt_congr (fun B => unitLog_local hn hVV B) a B

/-- **`‖D̃(B)(c)‖ ≤ C_ul‖B‖_c²` at `Mⁿ(U)`** for `U = e^{iB}U₀` small on a set containing the box of `c`, and
`‖B‖_c ≤ a₇`. -/
theorem unit_Dt_small [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hN : 1 ≤ N) (h : ℕ)
    (h28 : 28 ≤ 2 * h + 1) (rM : ℝ) (hrM : 0 < rM) :
    ∃ c : ℝ, 0 < c ∧ ∀ (S : SeqDom), hS S = h → (∀ l, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l) →
      ∀ {n : ℕ}, n < S.k → ∀ {Q : Set (Site (SequenceAverages.N0 S))} {U0 : Config N (SequenceAverages.N0 S)}
        {B : Form1 N (SequenceAverages.N0 S)} {α α₁ : ℝ}, 0 ≤ α → 0 ≤ α₁ → α + α₁ < c →
      SmallWith G S n Q U0 B α α₁ → ∀ U : Config N (SequenceAverages.N0 S),
      (∀ μ x, x ∈ Q → x + unit _ μ ∈ Q → U μ x = AverageHolo.moveC U0 B μ x) →
      ∀ (y : Site (nn (hS S) S.mT S.k n)) (μ : Fin 4), (⋃ z ∈ DeltaP y (hS S), blockN S n z) ⊆ Q →
      ∀ B' : Form1 N (nn (hS S) S.mT S.k n), normC y (hS S) μ B' ≤ a7 (hS S) rM →
        ‖Dt (Vq (hS S) S.mT S.k U n) y μ (hS S) (a7 (hS S) rM) B'‖ ≤ Cul (hS S) rM * normC y (hS S) μ B' ^ 2 := by
  have hh : 1 ≤ h := by omega
  obtain ⟨cum, Cum, hcum, -, hUM⟩ := unitMaps G hGc h rM h28 hrM
  obtain ⟨c, hc, hF⟩ := moved_frame_small G hGc hN h hh (ε := cum) hcum
  refine ⟨c, hc, ?_⟩
  intro S hSh hlev n hn Q U0 B α α₁ hα hα₁ hsm hSW U hU y μ hbox B' hB'
  obtain ⟨W, X, α', ξ, hWG, hα', hξ, hs, hpl, hX, -, hev⟩ := hF S hSh hlev hn.le hα hα₁ hsm hSW (E := ℂ)
    (fun _ => U) 0 (fun _ _ => analyticAt_const) hU y μ hbox
  subst hSh
  have hroom : 4 * hS S + 2 ≤ nn (hS S) S.mT S.k n := by have := hlev n; omega
  have hagr : ∀ ν z, BondBc y (hS S) μ ν z → Vq (hS S) S.mT S.k U n ν z = AverageHolo.moveC W (X 0) ν z :=
    hev.self_of_nhds
  obtain ⟨-, -, -, -, -, -, hDt, -⟩ := hUM (nn (hS S) S.mT S.k n) (WalkFamilies.eight_h_le_nn hh S.one_le_mT hn)
    y μ W (X 0) α' ξ hWG hpl hX hα' hξ hs
  rw [Dt_local hroom hagr]
  exact (hDt B' hB').2.2.2.1

end RetainedUnit
end CoreLean
