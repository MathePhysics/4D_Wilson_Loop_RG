module

public import CoreLean.DD1b
public import CoreLean.DD2

@[expose] public section

/-! # `lem:direct-division` (part 4): the division over the cubes

`lem:direct-division`: for a function `F` of the pairs on `X`, invariant under the gauge transformations with values in
`G` and holomorphic on a neighbourhood of the pairs `(e^{ia₀tH}U_{n+1}|_X, J(e^{ia₀tH}U_{n+1})|_X)`, `t ∈ [0, 1]`, a
configuration `U_n = (e^{ia₀H}U_{n+1})^u` with `u` `G`-valued (`thm:background-field`(iii) and `thm:minimiser`(ii) for the
old sequence at the base `U_{n+1}`, discharged in `DD6`), and real functions `ζ_□` on the sites with `Σ_□ζ_□ = 1`:
`F(U_n, J(U_n)) − F(U_{n+1}, J(U_{n+1})) = Σ_□∫_0^1 ∂/∂t_□F(e^{ia₀𝐀}U_{n+1}, J(e^{ia₀𝐀}U_{n+1}))|_{t_□=0}dt`,
`𝐀 = (t + t_□ζ_□)H`, `ζ_□` at the first end of each bond, the pairs restricted to `X`; the second entry is
`J(U_{n+1}) + D^*D𝐀 + 𝐅(U_{n+1}, 𝐀)` by `eq:current-expansion` (`Fcur` is defined by it); and the term of `□` vanishes
if `ζ_□H` vanishes on the bonds of the plaquettes which contain a bond of `X` (`direct_division`).
* `direct_division`. -/

open Set Filter Topology
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete
  RetainedVariational RetainedGauge

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => Matˣ

variable (S : SeqDom)

/-- **`lem:direct-division`.** -/
theorem direct_division (hG : G.LieInput) (hGc : IsClosed G.mats) (hconn : IsConnected (G.carrier : Set GLN))
    (X : Set (Tor (ellT S.L S.mT))) {F : PairOn (N := N) S X → ℂ}
    (hinv : ∀ w : Site (SequenceAverages.N0 S) → GLN, (∀ x, w x ∈ G.carrier) → ∀ q, F (gaugePair S w q) = F q)
    {𝔇 : Set (PairOn (N := N) S X)} (hF : HolomorphicOnPairs S G F 𝔇)
    {U₁ Un : Config N (SequenceAverages.N0 S)} (hU₁ : ∀ μ x, U₁ μ x ∈ G.carrier)
    {H : Form1 N (SequenceAverages.N0 S)} (hH : ∀ μ x, H μ x ∈ G.lie)
    (hpath : ∀ t ∈ Icc (0 : ℝ) 1, currentPair S hG X (expMul (aC S) ((t : ℂ) • H) U₁) ∈ 𝔇)
    (hUn : ∃ u : Site (SequenceAverages.N0 S) → GLN, (∀ x, u x ∈ G.carrier) ∧
      Un = (expMul (aC S) H U₁).gauge u)
    {ι : Type*} [Fintype ι] (ζ : ι → Site (SequenceAverages.N0 S) → ℝ) (hζ : ∀ y, ∑ i, ζ i y = 1) :
    F (currentPair S hG X Un) - F (currentPair S hG X U₁) =
        ∑ i, ∫ t in (0 : ℝ)..1, deriv (fun r : ℝ => F (currentPair S hG X
          (expMul (aC S) (fun μ y => ((t + r * ζ i y : ℝ) : ℂ) • H μ y) U₁))) 0 ∧
      ∀ i, (∀ c ∈ PB S X, ((ζ i c.2 : ℝ) : ℂ) • H c.1 c.2 = 0) →
        ∀ t : ℝ, deriv (fun r : ℝ => F (currentPair S hG X
          (expMul (aC S) (fun μ y => ((t + r * ζ i y : ℝ) : ℂ) • H μ y) U₁))) 0 = 0 := by
  obtain ⟨u, hu, rfl⟩ := hUn
  refine ⟨?_, fun i hi t => term_vanish S hG X U₁ F H (ζ i) hi t⟩
  rw [currentPair_gauge_inv S hG hGc hconn X hinv _ hu]
  exact path_division S hG X (fun μ x => AverageHolo.carrier_le_complexified G hGc hconn (hU₁ μ x))
    (fun μ x => GaugeGroup.lie_subset_lieC (hH μ x)) hF hpath ζ hζ

end RetainedSmallField
end CoreLean

end
