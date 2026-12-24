module

public import CoreLean.FT4
public import CoreLean.SequenceOperators
public import CoreLean.CurrentExpansion

@[expose] public section

/-! # `def:formal-current`, FC1: the formal current, and the first special case of `prop:far-terms`

`def:formal-current`: "The formal current of `e^{ia₀𝐀}𝐔` is
`𝐉_𝐀 ≔ 𝐉 + Δ_𝐔𝐀 − DPD^*𝐀 + 𝖪(𝐔)𝐀 + 𝐅(𝐔, 𝐀)`" (`formalCurrent`), with `P` of `def:operators` at the configuration `𝐔`
(`SequenceOperators.Ps`, the inverses on the forms which vanish outside the Dirichlet domain), `𝖪(𝐔) = D^*D + DD^* − Δ_𝐔`
(`Kop`, `lem:current-expansion`) and `𝐅(𝐔, 𝐀) = J(e^{ia₀𝐀}𝐔) − J(𝐔) − D^*D𝐀` (`Fcur`, `eq:current-expansion`).
"Since `D^*D + DRD^* = Δ_𝐔 − DPD^* + 𝖪(𝐔)`, the formal current at `𝐉 = J(𝐔)` is `J(e^{ia₀𝐀}𝐔) + DRD^*𝐀` [...] By the
same identity the formal current is `𝐉 + D^*_𝐔(D_𝐔𝐀) + D_𝐔(RD^*_𝐔𝐀) + 𝐅(𝐔, 𝐀)`" (`formalCurrent_divergence`, with
`R = I − P` of `def:operators`(iii); `SequenceOperators.Rs` is its compression `π − P`, which agrees with it on the
forms which vanish outside the Dirichlet domain), and `formalCurrent_current`.

`prop:far-terms`, first special case: "For `ψ'₀ = RD^*_𝐔𝐀₀` and `δψ' = RD^*_𝐔δ𝐀` the second entry `𝐉'` is the formal
current `𝐉_𝐀`": `ψ'₀ + tδψ' = RD^*(𝐀₀ + tδ𝐀)` (`R`, `D^*` linear), and the second entry of the moved pair with
`ψ' = RD^*𝐀` is the formal current of the pair's configuration, its second entry and `𝐀`, read on the bonds of `X`
(`moved_second_formal`).
* `formalCurrent`, `formalCurrent_divergence`, `formalCurrent_current`, `line_RDs`, `moved_second_formal`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete
  RetainedVariational RetainedGauge MovedPlaquette

variable {N : ℕ} {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => Matˣ

variable (S : SeqDom)

/-- **`def:formal-current`**: `𝐉_𝐀 = 𝐉 + Δ_𝐔𝐀 − DPD^*𝐀 + 𝖪(𝐔)𝐀 + 𝐅(𝐔, 𝐀)`, with `P` of `def:operators` at `𝐔`. -/
def formalCurrent (hG : G.LieInput) (inN : GLN → Prop) (log : GLN → Mat) (aa : ℝ)
    (ΩD : Set (Site (SequenceAverages.N0 S))) (U : Config N (SequenceAverages.N0 S))
    (J A : Form1 N (SequenceAverages.N0 S)) : Form1 N (SequenceAverages.N0 S) :=
  fun μ x => J μ x + Lap (aC S) U (A μ) x - Dfw (aC S) U μ (Ps S hG inN log U aa ΩD (Ds1 (aC S) U A)) x +
    Kop (aC S) U A μ x + Fcur S hG U A μ x

theorem Dfw_sub_fun (a : ℂ) {n : ℕ} [NeZero n] (U : Config N n) (μ : Fin 4) (f g : Form0 N n) (x : Site n) :
    Dfw a U μ (f - g) x = Dfw a U μ f x - Dfw a U μ g x := by
  show a⁻¹ • (Ad (U μ x) ((f - g) (x + unit n μ)) - (f - g) x) =
    a⁻¹ • (Ad (U μ x) (f (x + unit n μ)) - f x) - a⁻¹ • (Ad (U μ x) (g (x + unit n μ)) - g x)
  simp only [Pi.sub_apply, Ad_sub, ← smul_sub]
  congr 1
  abel

/-- **`eq:formal-current-divergence`**: `𝐉_𝐀 = 𝐉 + D^*(D𝐀) + D(RD^*𝐀) + 𝐅(𝐔, 𝐀)` with `R = I − P`. -/
theorem formalCurrent_divergence (hG : G.LieInput) (inN : GLN → Prop) (log : GLN → Mat) (aa : ℝ)
    (ΩD : Set (Site (SequenceAverages.N0 S))) (U : Config N (SequenceAverages.N0 S))
    (J A : Form1 N (SequenceAverages.N0 S)) :
    formalCurrent S hG inN log aa ΩD U J A =
      movedSecond S hG U J A ((1 - Ps S hG inN log U aa ΩD) (Ds1 (aC S) U A)) := by
  funext μ x
  show J μ x + Lap (aC S) U (A μ) x - Dfw (aC S) U μ (Ps S hG inN log U aa ΩD (Ds1 (aC S) U A)) x +
      (Ds2 (aC S) U (D1 (aC S) U A) μ x + Dfw (aC S) U μ (Ds1 (aC S) U A) x - Lap (aC S) U (A μ) x) +
      Fcur S hG U A μ x =
    J μ x + Ds2 (aC S) U (D1 (aC S) U A) μ x +
      Dfw (aC S) U μ ((1 - Ps S hG inN log U aa ΩD) (Ds1 (aC S) U A)) x + Fcur S hG U A μ x
  rw [LinearMap.sub_apply, one_apply_eq_self, Dfw_sub_fun]
  abel

/-- At `𝐉 = J(𝐔)` the formal current is `J(e^{ia₀𝐀}𝐔) + DRD^*𝐀`. -/
theorem formalCurrent_current (hG : G.LieInput) (inN : GLN → Prop) (log : GLN → Mat) (aa : ℝ)
    (ΩD : Set (Site (SequenceAverages.N0 S))) (U : Config N (SequenceAverages.N0 S))
    (A : Form1 N (SequenceAverages.N0 S)) (μ : Fin 4) (x : Site (SequenceAverages.N0 S)) :
    formalCurrent S hG inN log aa ΩD U (current (aC S) hG U) A μ x =
      current (aC S) hG (expMul (aC S) A U) μ x +
        Dfw (aC S) U μ ((1 - Ps S hG inN log U aa ΩD) (Ds1 (aC S) U A)) x := by
  rw [formalCurrent_divergence]
  show current (aC S) hG U μ x + Ds2 (aC S) U (D1 (aC S) U A) μ x +
      Dfw (aC S) U μ ((1 - Ps S hG inN log U aa ΩD) (Ds1 (aC S) U A)) x +
      (current (aC S) hG (expMul (aC S) A U) μ x - current (aC S) hG U μ x - Ds2 (aC S) U (D1 (aC S) U A) μ x) = _
  abel

/-- `D^*` is linear in the field. -/
theorem Ds1_add_smul {n : ℕ} [NeZero n] (a : ℂ) (U : Config N n) (A B : Form1 N n) (t : ℂ) :
    Ds1 a U (A + t • B) = Ds1 a U A + t • Ds1 a U B := by
  funext x
  show ∑ μ, a⁻¹ • (Ad (U.val ⟨x, μ, false⟩) ((A + t • B) μ (x - unit n μ)) - (A + t • B) μ x) =
    ∑ μ, a⁻¹ • (Ad (U.val ⟨x, μ, false⟩) (A μ (x - unit n μ)) - A μ x) +
      t • ∑ μ, a⁻¹ • (Ad (U.val ⟨x, μ, false⟩) (B μ (x - unit n μ)) - B μ x)
  rw [Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun μ _ => ?_
  simp only [Pi.add_apply, Pi.smul_apply, Ad_add, Ad_smul]
  rw [smul_comm t a⁻¹, ← smul_add]
  congr 1
  rw [smul_sub]
  abel

/-- **`ψ'₀ + tδψ' = RD^*(𝐀₀ + tδ𝐀)`** for `ψ'₀ = RD^*𝐀₀`, `δψ' = RD^*δ𝐀`. -/
theorem line_RDs (hG : G.LieInput) (inN : GLN → Prop) (log : GLN → Mat) (aa : ℝ)
    (ΩD : Set (Site (SequenceAverages.N0 S))) (U : Config N (SequenceAverages.N0 S))
    (A₀ δA : Form1 N (SequenceAverages.N0 S)) (t : ℂ) :
    (1 - Ps S hG inN log U aa ΩD) (Ds1 (aC S) U A₀) + t • (1 - Ps S hG inN log U aa ΩD) (Ds1 (aC S) U δA) =
      (1 - Ps S hG inN log U aa ΩD) (Ds1 (aC S) U (A₀ + t • δA)) := by
  rw [Ds1_add_smul, map_add, map_smul]

/-- **The first special case of `prop:far-terms`**: with `ψ' = RD^*𝐀` the second entry of the moved pair is the formal
current of the pair's configuration, its second entry and `𝐀`, read on the bonds of `X`. -/
theorem moved_second_formal (hG : G.LieInput) (inN : GLN → Prop) (log : GLN → Mat) (aa : ℝ)
    (ΩD : Set (Site (SequenceAverages.N0 S))) {X : Set (Tor (ellT S.L S.mT))} (q : PairOn (N := N) S X)
    (A : Form1 N (SequenceAverages.N0 S)) :
    (movedPair S hG q A ((1 - Ps S hG inN log (pairConfig S q) aa ΩD) (Ds1 (aC S) (pairConfig S q) A))).2 =
      restrictForm S X (formalCurrent S hG inN log aa ΩD (pairConfig S q) (formValue S X q.2) A) := by
  rw [formalCurrent_divergence]
  rfl

end RetainedSmallField
end CoreLean

end
