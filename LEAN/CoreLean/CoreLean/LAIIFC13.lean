module

public import CoreLean.LAIIFC12
public import CoreLean.ParamFinalG
public import CoreLean.LAA2Ops

@[expose] public section

/-! # `LiftInputs` at a lift from the inputs of each setting

BALABAN_CORE.tex, `prop:parameter-field` and the proof of `prop:localised-action`(ii): the inputs of the lifts
(`LiftInputs`) at a lift `(Y_c, σ, t)` of the first setting and `(Y'_c, σ', t')` of the second, at the quadruples
`Φ = (e^{ia₀v₁}U, …)`, `Φ'` and the function `B`:
* the conclusions of `prop:triple-set` at the two triples with one set of constants, and the summability of the walk
  sums in the first setting (`pf_lift_half` in each setting);
* the balls of the canonical functions, `‖H₀𝔟(Φ; B)‖ ≤ a₅`, `‖H₀0‖ ≤ a₅`, `‖G̃(source)‖ ≤ a₅/4`
  (`prop:parameter-field`(x), `PFConclusions`), at the rows `𝔟(Φ; B)` with `e^{112κ₁}‖𝔟‖ ≤ c₁₂` (`rowsBounds_grid`) and at
  the rows `0` (`liftInputs_at`).
* `liftInputs_at`. -/

open Set Filter Topology
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace GridMaps
namespace WGrid

open Lattices WalkFamilies WalkBridge SequenceAverages SequenceIndex RetainedUnit RemainderLocal RetainedSmallField
  PartitionUnity WalkLocal SequenceOperators LatticePaths StepCubes ParamExp

variable {G : WGrid} {N : ℕ} [NeZero N] {GG : GaugeGroup N}

/-- **`LiftInputs` at a lift from the inputs of each setting** (see the module documentation). -/
theorem liftInputs_at (hG : GG.LieInput) {RW : ℕ} {IH I0 IT IH' I0' IT' : Type} (ωH : IH → RWalk G.hD RW)
    (KH : IH → Quad G.T N → (LBond G.T → Matrix (Fin N) (Fin N) ℂ) →L[ℂ] Form1 N (SequenceAverages.N0 G.T))
    (ω0 : I0 → RWalk G.hD RW)
    (K0 : I0 → Quad G.T N → (LBond G.T → Matrix (Fin N) (Fin N) ℂ) →L[ℂ] Form1 N (SequenceAverages.N0 G.T))
    (ωT : IT → RWalk G.hD RW)
    (KT : IT → Quad G.T N → (Form2 N (SequenceAverages.N0 G.T) × Form0 N (SequenceAverages.N0 G.T) ×
      Form1 N (SequenceAverages.N0 G.T)) →L[ℂ] Form1 N (SequenceAverages.N0 G.T))
    (ωH' : IH' → RWalk G.hD' RW)
    (KH' : IH' → Quad G.T' N → (LBond G.T' → Matrix (Fin N) (Fin N) ℂ) →L[ℂ] Form1 N (SequenceAverages.N0 G.T'))
    (ω0' : I0' → RWalk G.hD' RW)
    (K0' : I0' → Quad G.T' N → (LBond G.T' → Matrix (Fin N) (Fin N) ℂ) →L[ℂ] Form1 N (SequenceAverages.N0 G.T'))
    (ωT' : IT' → RWalk G.hD' RW)
    (KT' : IT' → Quad G.T' N → (Form2 N (SequenceAverages.N0 G.T') × Form0 N (SequenceAverages.N0 G.T') ×
      Form1 N (SequenceAverages.N0 G.T')) →L[ℂ] Form1 N (SequenceAverages.N0 G.T'))
    (c₄ κ κ' Bc a₅ : ℝ) (cset : Finset (Fin 4 × CoarseL (hS G.S) G.S.mT G.S.k G.n))
    (bset : Finset (Fin 4 × FineL (hS G.S) G.S.mT G.S.k G.n)) (rM g : ℝ) (U : Config N (SequenceAverages.N0 G.T))
    (v : Form1 N (SequenceAverages.N0 G.T) × Form2 N (SequenceAverages.N0 G.T) ×
      Form0 N (SequenceAverages.N0 G.T) × Form1 N (SequenceAverages.N0 G.T)) (Φ' : Quad G.T' N)
    (B : Form1 N (MultiscaleAverages.nn (hS G.S) G.S.mT G.S.k G.n))
    (Yc : Set (Tor (ellT G.T.L G.T.mT))) (σ : Finset (Tor (ellT G.T.L G.T.mT))) (t : σ → ℂ)
    (Yc' : Set (Tor (ellT G.T'.L G.T'.mT))) (σ' : Finset (Tor (ellT G.T'.L G.T'.mT)))
    (p' : Tor (ellT G.T'.L G.T'.mT) → ℂ)
    {κp βq Bq δ θq ccube cE γq a₃ c₁₂ C₁₉ : ℝ} {RX : ℕ}
    (hPF : PFConclusions hG G.S.mM G.n Yc κp βq Bq δ θq ccube cE γq RX ωH KH ω0 K0 ωT KT c₁₂ C₁₉ a₃ a₅)
    (hc₁₂ : 0 ≤ c₁₂) (hσ : (σ : Set (Tor (ellT G.T.L G.T.mT))) ⊆ paramCubes (S := G.T) G.S.mM G.n Yc)
    (hv : LieCQuad GG v) (hs : ∀ μ ν x, v.2.1 μ ν x = -v.2.1 ν μ x)
    (hadm : WalkFamilies.Admissible G.hD RW (QXT (hM := G.hM) (hR := G.hR) (N := N) GG ccube cE RX γq βq)
      (YSigma (S := G.T) G.S.mM G.n Yc (σ : Set (Tor (ellT G.T.L G.T.mT)))) (Quad.move U v))
    (ht : ∀ c, ‖t c‖ < Real.exp κp)
    (h𝔟 : Real.exp (112 * κp) * retainedTripleSetLayerNorm (S := G.T)
      (ZSigma G.hD G.S.mM G.n Yc (σ : Set (Tor (ellT G.T.L G.T.mT)))) (fun _ => 1)
      (rowsOf (ZSigma G.hD G.S.mM G.n Yc (σ : Set (Tor (ellT G.T.L G.T.mT))))
        (rowsQ G.S G.n G.mw G.hmw G.hC hG cset bset rM g (Quad.move U v) B)) ≤ c₁₂)
    {β θ γ C₇ : ℝ}
    -- the fixed points and the summability in the first setting (`pf_lift_half`)
    (h1 : (∃ D, RetainedTripleSetFixedPointsAtD (S := G.T) hG
        (ZSigma G.hD G.S.mM G.n Yc (σ : Set (Tor (ellT G.T.L G.T.mT)))) (0 : ℂ) (fun _ => (Quad.move U v).U)
        (fun _ => ((Quad.move U v).K, (Quad.move U v).ψ, (Quad.move U v).p))
        (fun _ => paramTripleOps hG (ZSigma G.hD G.S.mM G.n Yc (σ : Set (Tor (ellT G.T.L G.T.mT)))) G.S.mM G.n Yc
          ωH KH ω0 K0 ωT KT (extendParam σ t) (Quad.move U v)) β Bc θ γ c₄ κ κ' a₅ C₇ D) ∧
      (∀ ν : retainedTripleSetRows (S := G.T) (ZSigma G.hD G.S.mM G.n Yc (σ : Set (Tor (ellT G.T.L G.T.mT)))) →
          Matrix (Fin N) (Fin N) ℂ, Summable fun ι => walkParam G.S.mM G.n Yc (extendParam σ t) (ωH ι) •
        KH ι (Quad.move U v) (extRows (ZSigma G.hD G.S.mM G.n Yc (σ : Set (Tor (ellT G.T.L G.T.mT)))) ν)) ∧
      (∀ ν : retainedTripleSetRows (S := G.T) (ZSigma G.hD G.S.mM G.n Yc (σ : Set (Tor (ellT G.T.L G.T.mT)))) →
          Matrix (Fin N) (Fin N) ℂ, Summable fun ι => walkParam G.S.mM G.n Yc (extendParam σ t) (ω0 ι) •
        K0 ι (Quad.move U v) (extRows (ZSigma G.hD G.S.mM G.n Yc (σ : Set (Tor (ellT G.T.L G.T.mT)))) ν)) ∧
      (∀ g : retainedTripleFineSpace (S := G.T) hG (ZSigma G.hD G.S.mM G.n Yc (σ : Set (Tor (ellT G.T.L G.T.mT)))),
        Summable fun ι => walkParam G.S.mM G.n Yc (extendParam σ t) (ωT ι) • KT ι (Quad.move U v) (0, 0, g.val)))
    -- the fixed points in the second setting (`pf_lift_half`)
    (h2 : ∃ D', RetainedTripleSetFixedPointsAtD (S := G.T') hG
      (ZSigma G.hD' G.S'.mM G.n Yc' (σ' : Set (Tor (ellT G.T'.L G.T'.mT)))) (0 : ℂ) (fun _ => Φ'.U)
      (fun _ => (Φ'.K, Φ'.ψ, Φ'.p))
      (fun _ => paramTripleOps hG (ZSigma G.hD' G.S'.mM G.n Yc' (σ' : Set (Tor (ellT G.T'.L G.T'.mT)))) G.S'.mM G.n
        Yc' ωH' KH' ω0' K0' ωT' KT' p' Φ') β Bc θ γ c₄ κ κ' a₅ C₇ D') :
    G.LiftInputs hG ωH KH ω0 K0 ωT KT ωH' KH' ω0' K0' ωT' KT' c₄ κ κ' Bc a₅ cset bset rM g (Quad.move U v) Φ' B Yc σ
      (extendParam σ t) Yc' σ' p' := by
  obtain ⟨⟨D, hD⟩, hsH, hs0, hsT⟩ := h1
  obtain ⟨D', hD'⟩ := h2
  obtain ⟨-, -, -, -, -, -, -, -, -, hx, -⟩ := hPF σ hσ U t v hv hs hadm ht
  -- the balls at the rows `𝔟(Φ; B)` and at the rows `0`
  have hb := hx _ (fun c => rowsProj_mem hG _ _) h𝔟
  have hn0 : retainedTripleSetLayerNorm (S := G.T) (ZSigma G.hD G.S.mM G.n Yc (σ : Set (Tor (ellT G.T.L G.T.mT))))
      (fun _ => 1) (rowsOf (ZSigma G.hD G.S.mM G.n Yc (σ : Set (Tor (ellT G.T.L G.T.mT))))
        (0 : LBond G.T → Matrix (Fin N) (Fin N) ℂ)) ≤ 0 :=
    (retainedTripleSetLayerNorm_le _ _ _ le_rfl).2 fun c => by
      show _ * ‖(0 : Matrix (Fin N) (Fin N) ℂ)‖ ≤ 0
      rw [norm_zero, mul_zero]
  have hE0 : Real.exp (112 * κp) * retainedTripleSetLayerNorm (S := G.T)
      (ZSigma G.hD G.S.mM G.n Yc (σ : Set (Tor (ellT G.T.L G.T.mT)))) (fun _ => 1)
      (rowsOf (ZSigma G.hD G.S.mM G.n Yc (σ : Set (Tor (ellT G.T.L G.T.mT))))
        (0 : LBond G.T → Matrix (Fin N) (Fin N) ℂ)) ≤ c₁₂ := by
    have h := mul_le_mul_of_nonneg_left hn0 (Real.exp_pos (112 * κp)).le
    rw [mul_zero] at h
    exact h.trans hc₁₂
  have hb0 := hx _ (fun c => CoreLean.RetainedSmallField.SignedPerm.lieC_zero hG) hE0
  exact ⟨⟨β, θ, γ, C₇, D, D', hD, hD'⟩, hsH, hs0, hsT, hb.1, hb0.1, hb.2⟩

end WGrid
end GridMaps
end CoreLean
