module

public import CoreLean.RemCubeFQLocal
public import CoreLean.LAField

@[expose] public section

/-! # The function of a constituent is local on `Y(σ')`

BALABAN_CORE.tex, proof of `prop:localised-action`, "(ii): the function of the pair": the terms of the constituents are
formed from the pair and from `A` on `Y`. As for the cube functions (`cubeFQ_local`): the function with parameters of
`σ'` at two quadruples admissible on `Y(σ') = Y_𝔠 ∪ σ'` which agree there, with data which agree at the rows of `Z(σ')`
in `Y(σ')`, has the same part on `Y(σ')` (`PFConclusions`(iv) with `C = Y(σ')`), hence the field `𝓗°` has the same
part on the centre `Y_𝔠`, and a function `𝖪` which reads the field on the centre (`hK`) takes the same value
(`consFQ_local`).
* `consFQ_local`. -/

open scoped Matrix.Norms.L2Operator
open Filter Topology Metric

noncomputable section

namespace CoreLean
namespace RetainedUnit

open Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge RetainedVariational MultiscaleAverages
  LatticePaths RelativeAverage AxialReference WalkLocal BlockFormDirichlet PairConcrete RemainderLocal BlockPaths
  AverageHolo ParamExp WalkFamilies WalkBridge

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

variable (S : SeqDom) (n mw : ℕ) (hmw' : mw ≤ (oldSeq S n).mM) (hC : RetainedBaseCells (oldSeq S n) mw)

local notation "TT" => WalkFamilies.walkSeq S n mw hmw' hC

/-- **The function of a constituent is local on `Y(σ')`** (see the module documentation). -/
theorem consFQ_local {hM : 12 ≤ (TT).L ^ (TT).mM} {hR : 12 * (TT).L ≤ (TT).R}
    (hD : GridDirichlet (TT) hM hR (Set.univ : Set (Tor (ellT (TT).L (TT).mT)))) {RW : ℕ}
    {IH I0 IT : Type} {ωH : IH → RWalk hD RW}
    {KH : IH → Quad (TT) N → (LBond (TT) → Mat) →L[ℂ] Form1 N (SequenceAverages.N0 (TT))}
    {ω0 : I0 → RWalk hD RW}
    {K0 : I0 → Quad (TT) N → (LBond (TT) → Mat) →L[ℂ] Form1 N (SequenceAverages.N0 (TT))}
    {ωT : IT → RWalk hD RW}
    {KT : IT → Quad (TT) N → (Form2 N (SequenceAverages.N0 (TT)) × Form0 N (SequenceAverages.N0 (TT)) ×
      Form1 N (SequenceAverages.N0 (TT))) →L[ℂ] Form1 N (SequenceAverages.N0 (TT))}
    {κp β B δ θ ccube cE γ : ℝ} {RX : ℕ} {c₁₂ C₁₉ a₃ a₅ : ℝ} (hG : G.LieInput)
    (hPF : ∀ Yc, PFConclusions hG S.mM n Yc κp β B δ θ ccube cE γ RX ωH KH ω0 K0 ωT KT c₁₂ C₁₉ a₃ a₅)
    (hmn : S.mM + n ≤ (TT).mT + (TT).k)
    (C : Finset (Tor (ellT (TT).L (TT).mT))) (σ' : Finset (centreSigma0 S n mw hmw' hC hmn C))
    (hσ' : ((finT σ' : Finset (Tor (ellT (TT).L (TT).mT))) : Set (Tor (ellT (TT).L (TT).mT))) ⊆
      paramCubes (S := TT) S.mM n (centreYc S n mw hmw' hC C))
    (cset : Finset (Fin 4 × CoarseL (hS S) S.mT S.k n)) (bset : Finset (Fin 4 × FineL (hS S) S.mT S.k n))
    (rM g : ℝ) (U₁ U₂ : Config N (SequenceAverages.N0 (TT)))
    (v₁ v₂ : Form1 N (SequenceAverages.N0 (TT)) × Form2 N (SequenceAverages.N0 (TT)) ×
      Form0 N (SequenceAverages.N0 (TT)) × Form1 N (SequenceAverages.N0 (TT)))
    (hv₁ : LieCQuad G v₁) (hv₂ : LieCQuad G v₂) (hs₁ : ∀ μ ν x, v₁.2.1 μ ν x = -v₁.2.1 ν μ x)
    (hs₂ : ∀ μ ν x, v₂.2.1 μ ν x = -v₂.2.1 ν μ x)
    (hadm₁ : WalkFamilies.Admissible hD RW (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β)
      (YSigma (S := TT) S.mM n (centreYc S n mw hmw' hC C) (finT σ' : Set (Tor (ellT (TT).L (TT).mT))))
      (Quad.move U₁ v₁))
    (hadm₂ : WalkFamilies.Admissible hD RW (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β)
      (YSigma (S := TT) S.mM n (centreYc S n mw hmw' hC C) (finT σ' : Set (Tor (ellT (TT).L (TT).mT))))
      (Quad.move U₂ v₂))
    (hEq : (Quad.move U₁ v₁).EqOn (Quad.move U₂ v₂)
      (YSigma (S := TT) S.mM n (centreYc S n mw hmw' hC C) (finT σ' : Set (Tor (ellT (TT).L (TT).mT)))))
    (A₁ A₂ : Form1 N (nn (hS S) S.mT S.k n))
    (h𝔟₁ : Real.exp (112 * κp) * retainedTripleSetLayerNorm (ZSigma hD S.mM n (centreYc S n mw hmw' hC C) (finT σ'))
      (fun _ => 1) (rowsOf (ZSigma hD S.mM n (centreYc S n mw hmw' hC C) (finT σ'))
        (rowsQ S n mw hmw' hC hG cset bset rM g (Quad.move U₁ v₁) A₁)) ≤ c₁₂)
    (h𝔟₂ : Real.exp (112 * κp) * retainedTripleSetLayerNorm (ZSigma hD S.mM n (centreYc S n mw hmw' hC C) (finT σ'))
      (fun _ => 1) (rowsOf (ZSigma hD S.mM n (centreYc S n mw hmw' hC C) (finT σ'))
        (rowsQ S n mw hmw' hC hG cset bset rM g (Quad.move U₂ v₂) A₂)) ≤ c₁₂)
    (hrow : rowP (ZSigma hD S.mM n (centreYc S n mw hmw' hC C) (finT σ'))
        (centreYc S n mw hmw' hC C ∪ ⋃ c ∈ (finT σ' : Set (Tor (ellT (TT).L (TT).mT))),
          cell (piSide (S := TT) S.mM n) c)
        (rowsOf (ZSigma hD S.mM n (centreYc S n mw hmw' hC C) (finT σ'))
          (rowsQ S n mw hmw' hC hG cset bset rM g (Quad.move U₁ v₁) A₁)) =
      rowP (ZSigma hD S.mM n (centreYc S n mw hmw' hC C) (finT σ'))
        (centreYc S n mw hmw' hC C ∪ ⋃ c ∈ (finT σ' : Set (Tor (ellT (TT).L (TT).mT))),
          cell (piSide (S := TT) S.mM n) c)
        (rowsOf (ZSigma hD S.mM n (centreYc S n mw hmw' hC C) (finT σ'))
          (rowsQ S n mw hmw' hC hG cset bset rM g (Quad.move U₂ v₂) A₂)))
    (s : centreSigma0 S n mw hmw' hC hmn C → ℂ) (hs : ∀ i, ‖s i‖ < Real.exp κp)
    (K : Form1 N (SequenceAverages.N0 (TT)) → ℂ)
    (hK : ∀ H H' : Form1 N (SequenceAverages.N0 (TT)), formP (centreYc S n mw hmw' hC C) H =
      formP (centreYc S n mw hmw' hC C) H' → K H = K H') :
    consFQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn C cset bset rM g (Quad.move U₁ v₁) K σ' A₁ s =
      consFQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn C cset bset rM g (Quad.move U₂ v₂) K σ' A₂ s := by
  classical
  set C' : Set (Tor (ellT (TT).L (TT).mT)) := centreYc S n mw hmw' hC C ∪
    ⋃ c ∈ (finT σ' : Set (Tor (ellT (TT).L (TT).mT))), cell (piSide (S := TT) S.mM n) c with hCd
  have hYC : YSigma (S := TT) S.mM n (centreYc S n mw hmw' hC C) (finT σ' : Set (Tor (ellT (TT).L (TT).mT))) =
      (TT).ef ⁻¹' C' := rfl
  have ht : ∀ c, ‖restrLift σ' s c‖ < Real.exp κp := fun c => hs _
  obtain ⟨-, -, -, hiv, -⟩ := hPF (centreYc S n mw hmw' hC C) (finT σ') hσ' U₁ (restrLift σ' s) v₁ hv₁ hs₁ hadm₁ ht
  have hsplit : SplitBy (hD := hD) (RW := RW)
      (YSigma (S := TT) S.mM n (centreYc S n mw hmw' hC C) (finT σ' : Set (Tor (ellT (TT).L (TT).mT))))
      ((TT).ef ⁻¹' C') := fun q _ r _ hq => Or.inl (hYC ▸ hq)
  have h0L : ∀ c, rowsOf (ZSigma hD S.mM n (centreYc S n mw hmw' hC C) (finT σ')) (0 : LBond (TT) → Mat) c ∈
      G.lieC := fun _ => (G.lieCSubmodule hG).zero_mem
  have hc₁₂ : 0 ≤ c₁₂ := by
    have h2 := retainedTripleSetLayerNorm_nonneg (S := TT) (ZSigma hD S.mM n (centreYc S n mw hmw' hC C) (finT σ'))
      (fun _ => 1) (fun _ => zero_le_one)
      (rowsOf (ZSigma hD S.mM n (centreYc S n mw hmw' hC C) (finT σ'))
        (rowsQ S n mw hmw' hC hG cset bset rM g (Quad.move U₁ v₁) A₁))
    exact (mul_nonneg (Real.exp_pos _).le h2).trans h𝔟₁
  have h0s : Real.exp (112 * κp) * retainedTripleSetLayerNorm (ZSigma hD S.mM n (centreYc S n mw hmw' hC C) (finT σ'))
      (fun _ => 1) (rowsOf (ZSigma hD S.mM n (centreYc S n mw hmw' hC C) (finT σ')) (0 : LBond (TT) → Mat)) ≤
      c₁₂ := by
    have h : retainedTripleSetLayerNorm (ZSigma hD S.mM n (centreYc S n mw hmw' hC C) (finT σ')) (fun _ => 1)
        (rowsOf (ZSigma hD S.mM n (centreYc S n mw hmw' hC C) (finT σ')) (0 : LBond (TT) → Mat)) ≤ 0 :=
      (retainedTripleSetLayerNorm_le (S := TT) _ _ _ le_rfl).2 fun c => by simp [rowsOf]
    have h' := mul_le_mul_of_nonneg_left h (Real.exp_pos (112 * κp)).le
    linarith only [h', hc₁₂]
  -- the parts of the two fields on `Y(σ')` agree, for the data and for `0`
  have e𝔟 := hiv C' U₂ (restrLift σ' s) v₂ hv₂ hs₂ hadm₂ ht hsplit hEq (fun _ _ _ => rfl)
    (rowsOf (ZSigma hD S.mM n (centreYc S n mw hmw' hC C) (finT σ'))
      (rowsQ S n mw hmw' hC hG cset bset rM g (Quad.move U₁ v₁) A₁))
    (rowsOf (ZSigma hD S.mM n (centreYc S n mw hmw' hC C) (finT σ'))
      (rowsQ S n mw hmw' hC hG cset bset rM g (Quad.move U₂ v₂) A₂))
    (fun c => rowsProj_mem hG _ _) (fun c => rowsProj_mem hG _ _) h𝔟₁ h𝔟₂ hrow
  have e0 := hiv C' U₂ (restrLift σ' s) v₂ hv₂ hs₂ hadm₂ ht hsplit hEq (fun _ _ _ => rfl)
    (rowsOf (ZSigma hD S.mM n (centreYc S n mw hmw' hC C) (finT σ')) (0 : LBond (TT) → Mat))
    (rowsOf (ZSigma hD S.mM n (centreYc S n mw hmw' hC C) (finT σ')) (0 : LBond (TT) → Mat)) h0L h0L h0s h0s rfl
  -- the fields of the constituent agree on the centre, which lies in `Y(σ')`
  unfold consFQ fieldQ
  refine hK _ _ (funext fun μ => funext fun x => ?_)
  have h1 := congrFun (congrFun e𝔟 μ) x
  have h0 := congrFun (congrFun e0 μ) x
  by_cases hx : (TT).ef x ∈ centreYc S n mw hmw' hC C
  · have hxC : (TT).ef x ∈ C' := Or.inl hx
    simp only [formP, hxC, ↓reduceIte] at h1 h0
    simp only [formP, hx, ↓reduceIte, Pi.sub_apply]
    rw [h1, h0]
  · simp only [formP, hx, ↓reduceIte]

end RetainedUnit
end CoreLean
