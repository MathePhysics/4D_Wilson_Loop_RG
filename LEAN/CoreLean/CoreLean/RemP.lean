module

public import CoreLean.RAF34
public import CoreLean.RemJac2
public import CoreLean.RemGauge

@[expose] public section

/-! # `def:fluctuation-remainder`: the remainder `𝐏^{(n)}(g; A)` of the fluctuation

BALABAN_CORE.tex, `def:fluctuation-remainder`, `eq:fluctuation-remainder`: with `B = gCA`, `B' = B − hD̃(B)`,
`D̃₃ = D̃ − C̃^{(2)}`, `Δ₁ = Δ(𝐔) − Δ'_π − Δ^{(2)}_π`, `𝐆₃ = 𝐆 − ½𝐆^{(2)}`,
`𝐏^{(n)}(g; A) = log det(I − h ∂D̃/∂B(B)) + Σ_b log(σ(B'(b))/σ₀)
  + g⁻²[⟨H₁hD̃₃(B), 𝐉⟩ + ⟨H₁B, Δ₁H₁hD̃(B)⟩ − ½⟨H₁hD̃(B), Δ₁H₁hD̃(B)⟩] − g⁻²[𝖶(B') + 𝐆₃(B)]`,
the functions on `𝖻(𝒪)` regarded as functions on the bonds of the layers of the old sequence (`Λ`, `constraintRowL`).

The objects at complex `A`:
* `log det(I − h ∂D̃/∂B(B)) = Σ_c log det(I − (Lq_c)⁻¹K_c)` (`thm:fluctuation-coordinates`(iii): the product formula of
  the determinant, `Jcore`), each factor the determinant on `𝔤^c` (`Jc`);
* `σ(X)/σ₀ = detC(X)`, the holomorphic form of `lem:haar-density` (`haarDensity_holomorphic`);
* `𝐆(Γ_{n+1}, e^{iB'}V^{(n)}) = Σ_yG_y` in the relative variables, `a(W) = 1 − tr re W` with `re W = ½(W + W⁻¹)`
  (`gaugeTerm`); it does not depend on the central bonds, on which `B` and `B'` differ;
* `𝖶 = Wfun` of the chart of `thm:critical` (`prop:action-fluctuation`, RAF34), at the old sequence with the block size
  `M₁`, whose operators are those of the old sequence (`ReblockOps`).
* `fluctRemainder`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedUnit

open Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge RetainedVariational MultiscaleAverages
  LatticePaths RelativeAverage AxialReference WalkLocal BlockFormDirichlet PairConcrete

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

open Classical in
/-- **The gauge-fixing function in the relative variables**, `𝐆(Γ_{n+1}, e^{iB}V) = Σ_{y ∈ Γ_{n+1}}G_y`, holomorphic in
`B`. -/
def gaugeFix (S : SeqDom) (n : ℕ) (V : Config N (nn (hS S) S.mT S.k n)) (B : Form1 N (nn (hS S) S.mT S.k n)) : ℂ :=
  ∑ y ∈ Finset.univ.filter (fun y : Site (nn (hS S) S.mT S.k (n + 1)) => levelPoint S (n + 1) y ∈ S.Γ (n + 1)),
    gaugeTerm V B (up (hS S) S.mT S.k n y) (hS S)

/-- **`𝐏^{(n)}(g; A)`** (`eq:fluctuation-remainder`) in the setting `σ` of the coordinates at the scale `n`, at the
pair `(U, current U)` of the old sequence, with the chart `d` of `thm:critical` for the old sequence regarded with the
block size `M₁ = L^{m₁}`. -/
def fluctRemainder (hG : G.LieInput) (S : SeqDom) (n m₁ : ℕ) (hm : m₁ ≤ S.mM)
    {Ω : Set (Tor (ellT (oldSeq (reblockOf S m₁ hm) n).L (oldSeq (reblockOf S m₁ hm) n).mT))} {rM : ℝ}
    (σ : CoordSetting G (r0 (hS S) rM) (hS S) S.mT S.k n)
    (U : Config N (SequenceAverages.N0 (oldSeq S n))) {α₀ a₄ B_H C₆ : ℝ}
    (d : RetainedCriticalSolutionData (S := oldSeq (reblockOf S m₁ hm) n) hG U α₀ a₄ B_H C₆ Ω)
    (g : ℝ) (A : Form1 N (nn (hS S) S.mT S.k n)) : ℂ :=
  let B := σ.Cmap ((g : ℂ) • A)
  let hD := σ.hmap (Dset σ (a7 (hS S) rM) B)
  let hD3 := σ.hmap (fun c => Dset σ (a7 (hS S) rM) B c - σ.Ct2 B c)
  let B' := B - hD
  let Λ := constraintRowL S n
  let H₁ := retainedCriticalLiftOne (S := oldSeq S n) (ΩD := Ω) hG U
  let J := current (aC (oldSeq S n)) hG U
  let pr := ConcretePairing.pairForm1 (aC (oldSeq S n))
  let Γ := GammaOp (S := oldSeq S n) hG Ω U
  (∑ c ∈ σ.cset, Jc σ hG B c) + (∑ b ∈ σ.bset, Complex.log (detC hG (B' b.1 b.2))) +
    ((g : ℂ) ^ 2)⁻¹ * (pr (H₁ (Λ hD3)) J + pr (H₁ (Λ B)) (Γ (H₁ (Λ hD))) -
      1 / 2 * pr (H₁ (Λ hD)) (Γ (H₁ (Λ hD)))) -
    ((g : ℂ) ^ 2)⁻¹ * (Wfun hG d (constraintRowL S n B') +
      (gaugeFix S n σ.Vref B' - 1 / 2 * G2 S n σ.Vref B))

end RetainedUnit
end CoreLean
