module

public import CoreLean.ReblockOps
public import CoreLean.RemP
public import CoreLean.RemGammaSymm

@[expose] public section

/-! # `eq:fluctuation-weight`

`def:fluctuation-remainder`, the paragraph after it: at the background and for real `A`,
`−g⁻²[A(U_n(e^{iB'}V^{(n)})) − A(U_{n+1}) + 𝐆(Γ_{n+1}, e^{iB'}V^{(n)})] + log(𝒥/𝒥|_{A=0})
  = −½⟨A, C^*Δ^{(n)}CA⟩ + 𝐏^{(n)}(g; A)`.

Here the part without the Jacobian: with `𝔟 = ΛB'`, `B' = B − hD̃(B)`, `B = gCA`, `prop:action-fluctuation` gives
`A(U_n) − A(U_{n+1}) = ⟨H₁𝔟, 𝐉⟩ + ½⟨H₁𝔟, Δ₁H₁𝔟⟩ + 𝖶(𝔟)` (`ActionFluctuationConclusion`, for the old sequence with the
block size `M₁`, whose operators are those of the old sequence, `ReblockOps`), the unit form at the background is
`unitForm_eq_gamma`, `⟨H₁ΛB, 𝐉⟩ = 0`, `Δ₁` is symmetric (`gammaOp_symm`), and `hD̃ = hC̃^{(2)} + hD̃₃` (`hmap_add`);
the identity is then `fluct_weight_algebra`. The Jacobian terms `Σ_cJ_c + Σ_b log(σ(B'(b))/σ₀)` are the same on both
sides.
* `fluctuation_weight_core`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedUnit

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators PairConcrete ConcretePairing WalkLocal
  RetainedGauge RetainedVariational MultiscaleAverages

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} (hG : G.LieInput)

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- `⟨H₁b, 𝐉⟩` of the old sequence with the block size `M₁` is that of the old sequence. -/
theorem linPart_reblock (S : SeqDom) {Ω : Set (Tor (ellT S.L S.mT))} (n m₁ : ℕ) (hm : m₁ ≤ S.mM) (U : Config N (SequenceAverages.N0 (oldSeq S n)))
    (b : BlockFormDirichlet.retainedLayerBonds (oldSeq S n) Ω → Mat) :
    linPart (S := oldSeq (reblockOf S m₁ hm) n) (Ω := Ω) hG U b =
      pairForm1 (aC (oldSeq S n)) (retainedCriticalLiftOne (S := oldSeq S n) (ΩD := Ω) hG U b) (current (aC (oldSeq S n)) hG U) :=
  congrArg (fun H : (BlockFormDirichlet.retainedLayerBonds (oldSeq S n) Ω → Mat) →ₗ[ℂ]
      Form1 N (SequenceAverages.N0 (oldSeq S n)) =>
    pairForm1 (aC (oldSeq S n)) (H b) (current (aC (oldSeq S n)) hG U)) (liftOne_reblock (Ω := Ω) hG S n m₁ hm U)

/-- `½⟨H₁b, Δ₁H₁b⟩` of the old sequence with the block size `M₁` is that of the old sequence. -/
theorem quadPart_reblock (S : SeqDom) {Ω : Set (Tor (ellT S.L S.mT))} (n m₁ : ℕ) (hm : m₁ ≤ S.mM) (U : Config N (SequenceAverages.N0 (oldSeq S n)))
    (b : BlockFormDirichlet.retainedLayerBonds (oldSeq S n) Ω → Mat) :
    quadPart (S := oldSeq (reblockOf S m₁ hm) n) (Ω := Ω) hG U b =
      1 / 2 * pairForm1 (aC (oldSeq S n)) (retainedCriticalLiftOne (S := oldSeq S n) (ΩD := Ω) hG U b)
        (GammaOp (S := oldSeq S n) hG Ω U (retainedCriticalLiftOne (S := oldSeq S n) (ΩD := Ω) hG U b)) := by
  have h1 : retainedCriticalLiftOne (S := oldSeq (reblockOf S m₁ hm) n) (ΩD := Ω) hG U b =
      retainedCriticalLiftOne (S := oldSeq S n) (ΩD := Ω) hG U b :=
    congrArg (fun H : (BlockFormDirichlet.retainedLayerBonds (oldSeq S n) Ω → Mat) →ₗ[ℂ]
      Form1 N (SequenceAverages.N0 (oldSeq S n)) => H b) (liftOne_reblock (Ω := Ω) hG S n m₁ hm U)
  have h2 := LinearMap.congr_fun (gammaOp_reblock (Ω := Ω) hG S n m₁ hm U)
  change 1 / 2 * pairForm1 (aC (oldSeq S n)) (retainedCriticalLiftOne (S := oldSeq (reblockOf S m₁ hm) n) (ΩD := Ω) hG U b)
    (GammaOp (S := oldSeq (reblockOf S m₁ hm) n) hG Ω U
      (retainedCriticalLiftOne (S := oldSeq (reblockOf S m₁ hm) n) (ΩD := Ω) hG U b)) = _
  rw [h1]
  exact congrArg (fun X : Form1 N (SequenceAverages.N0 (oldSeq S n)) => 1 / 2 * pairForm1 (aC (oldSeq S n))
    (retainedCriticalLiftOne (S := oldSeq S n) (ΩD := Ω) hG U b) X) (h2 _)

/-- **`eq:fluctuation-weight` without the Jacobian**: in the setting of `fluctRemainder`, for the values
`aₙ`, `a₀` of an action with the expansion of `prop:action-fluctuation` at `𝔟 = ΛB'`, with the unit form at the background as in
`unitForm_eq_gamma`, `⟨H₁ΛB, 𝐉⟩ = 0`, and `Δ₁` symmetric on the lifts,
`−g⁻²(aₙ − a₀ + 𝐆(e^{iB'}V)) + 𝒥 = −½g⁻²⟨B, Δ^{(n)}B⟩ + 𝐏^{(n)}(g; A)`, `𝒥 = Σ_cJ_c + Σ_b log detC(B'(b))`. -/
theorem fluctuation_weight_core (S : SeqDom) {Ω : Set (Tor (ellT S.L S.mT))} (n m₁ : ℕ) (hm : m₁ ≤ S.mM) {rM : ℝ}
    (σ : CoordSetting G (r0 (hS S) rM) (hS S) S.mT S.k n)
    (U : Config N (SequenceAverages.N0 (oldSeq S n))) {α₀ a₄ B_H C₆ : ℝ}
    (d : RetainedCriticalSolutionData (S := oldSeq (reblockOf S m₁ hm) n) hG U α₀ a₄ B_H C₆ Ω)
    (g : ℝ) (A : Form1 N (nn (hS S) S.mT S.k n)) (aₙ a₀ : ℂ) :
    let B := σ.Cmap ((g : ℂ) • A)
    let hD := σ.hmap (Dset σ (a7 (hS S) rM) B)
    let B' := B - hD
    let Λ := constraintRowL S n (ΩD := Ω)
    let J := current (aC (oldSeq S n)) hG U
    let L1 := retainedCriticalLiftOne (S := oldSeq S n) (ΩD := Ω) hG U
    let pr := pairForm1 (aC (oldSeq S n))
    aₙ = a₀ + (linPart (S := oldSeq (reblockOf S m₁ hm) n) (Ω := Ω) hG U (Λ B') +
        quadPart (S := oldSeq (reblockOf S m₁ hm) n) (Ω := Ω) hG U (Λ B') + Wfun hG d (Λ B')) →
    unitForm hG S n Ω U J σ B = pr (L1 (Λ B)) (GammaOp (S := oldSeq S n) hG Ω U (L1 (Λ B))) -
        2 * pr (L1 (Λ (σ.hmap fun c => σ.Ct2 B c))) J + G2 S n σ.Vref B →
    pr (L1 (Λ B)) J = 0 →
    (∀ x y, pr (L1 x) (GammaOp (S := oldSeq S n) hG Ω U (L1 y)) = pr (L1 y) (GammaOp (S := oldSeq S n) hG Ω U (L1 x))) →
    -((g : ℂ) ^ 2)⁻¹ * (aₙ - a₀ + gaugeFix S n σ.Vref B') +
        ((∑ c ∈ σ.cset, Jc σ hG B c) + ∑ b ∈ σ.bset, Complex.log (detC hG (B' b.1 b.2))) =
      -(1 / 2) * ((g : ℂ) ^ 2)⁻¹ * unitForm hG S n Ω U J σ B + fluctRemainder hG S n m₁ hm σ U d g A := by
  intro B hD B' Λ J L1 pr hact hunit hzero hsym
  have hP : fluctRemainder hG S n m₁ hm σ U d g A =
      (∑ c ∈ σ.cset, Jc σ hG B c) + (∑ b ∈ σ.bset, Complex.log (detC hG (B' b.1 b.2))) +
      ((g : ℂ) ^ 2)⁻¹ * (pr (L1 (Λ (σ.hmap fun c => Dset σ (a7 (hS S) rM) B c - σ.Ct2 B c))) J +
        pr (L1 (Λ B)) (GammaOp (S := oldSeq S n) hG Ω U (L1 (Λ hD))) -
        1 / 2 * pr (L1 (Λ hD)) (GammaOp (S := oldSeq S n) hG Ω U (L1 (Λ hD)))) -
      ((g : ℂ) ^ 2)⁻¹ * (Wfun hG d (Λ B') + (gaugeFix S n σ.Vref B' - 1 / 2 * G2 S n σ.Vref B)) := by
    unfold fluctRemainder
    dsimp only
  set hC2 := σ.hmap fun c => σ.Ct2 B c
  set hD3 := σ.hmap fun c => Dset σ (a7 (hS S) rM) B c - σ.Ct2 B c
  have hsplit : hD = hC2 + hD3 := by
    rw [← hmap_add]
    apply congrArg σ.hmap
    funext c
    show _ = σ.Ct2 B c + (Dset σ (a7 (hS S) rM) B c - σ.Ct2 B c)
    abel
  have hΛ' : Λ B' = Λ B - (Λ hC2 + Λ hD3) := by
    show Λ (B - hD) = _
    rw [hsplit, map_sub, map_add]
  have hΛD : Λ hD = Λ hC2 + Λ hD3 := by rw [hsplit, map_add]
  -- the action in the terms of the lift on the old sequence
  have hact' : aₙ - a₀ = pr (L1 (Λ B')) J + 1 / 2 * pr (L1 (Λ B')) (GammaOp (S := oldSeq S n) hG Ω U (L1 (Λ B'))) +
      Wfun hG d (Λ B') := by
    rw [hact, linPart_reblock hG S n m₁ hm U (Λ B'), quadPart_reblock hG S n m₁ hm U (Λ B')]
    simp only [L1, pr, J]
    ring
  set wW := Wfun hG d (Λ B') with hwW
  set 𝒢 := gaugeFix S n σ.Vref B' with h𝒢
  set G₂ := G2 S n σ.Vref B with hG₂
  have hs1 := hsym (Λ hC2) (Λ B)
  have hs2 := hsym (Λ hD3) (Λ B)
  rw [hact', hunit]
  rw [hP, hΛD, hΛ']
  simp only [map_sub, map_add, LinearMap.sub_apply, LinearMap.add_apply]
  rw [hzero]
  linear_combination (1 / 2 * ((g : ℂ) ^ 2)⁻¹) * (hs1 + hs2)

end RetainedUnit
end CoreLean
