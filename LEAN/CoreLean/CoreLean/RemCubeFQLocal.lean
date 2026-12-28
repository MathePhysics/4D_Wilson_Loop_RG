module

public import CoreLean.RemVQuadDef
public import CoreLean.WalkZone
public import CoreLean.ParamLocalisationC

@[expose] public section

/-! # The cube function of a lift is local on `Y(σ')`

`lem:remainder-local`(ii), "they depend on these on `Y` only", for the cube terms: the function with parameters of `σ'`
at two quadruples admissible on `Y(σ') = Y_c(□) ∪ σ'` which agree there, with data which agree at the rows of `Z(σ')`
in `Y(σ')`, has the same part on `Y(σ')` (`PFConclusions`(iv) with `C = Y(σ')`, for which the splitting is trivial),
hence on `Y_c(□)` (`formP_formP_sub`), and `Φ_□` reads the configuration and the form on `Y_c(□)`
(`phiBox_step_local`): the cube functions agree (`cubeFQ_local`).
* `cubeFQ_local`. -/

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

section Quad

variable (S : SeqDom) (n mw : ℕ) (hmw' : mw ≤ (oldSeq S n).mM) (hC : RetainedBaseCells (oldSeq S n) mw)

local notation "TT" => WalkFamilies.walkSeq S n mw hmw' hC

/-- **The cube function of a lift is local on `Y(σ')`.** -/
theorem cubeFQ_local {hM : 12 ≤ (TT).L ^ (TT).mM} {hR : 12 * (TT).L ≤ (TT).R}
    {ΩD : Set (Tor (ellT (TT).L (TT).mT))} (hD : GridDirichlet (TT) hM hR ΩD) [Fact (S.IsWide ΩD)] {RW : ℕ}
    {IH I0 IT : Type} {ωH : IH → RWalk hD RW}
    {KH : IH → Quad (TT) N → (LBond (TT) → Mat) →L[ℂ] Form1 N (SequenceAverages.N0 (TT))}
    {ω0 : I0 → RWalk hD RW}
    {K0 : I0 → Quad (TT) N → (LBond (TT) → Mat) →L[ℂ] Form1 N (SequenceAverages.N0 (TT))}
    {ωT : IT → RWalk hD RW}
    {KT : IT → Quad (TT) N → (Form2 N (SequenceAverages.N0 (TT)) × Form0 N (SequenceAverages.N0 (TT)) ×
      Form1 N (SequenceAverages.N0 (TT))) →L[ℂ] Form1 N (SequenceAverages.N0 (TT))}
    {κp β B δ θ ccube cE γ : ℝ} {RX : ℕ} {c₁₂ C₁₉ a₃ a₅ : ℝ} (hG : G.LieInput)
    (hPF : ∀ Yc, PFConclusions hG S.mM n Yc κp β B δ θ ccube cE γ RX ωH KH ω0 K0 ωT KT c₁₂ C₁₉ a₃ a₅)
    (hM6 : 6 ≤ (oldSeq S n).L ^ (oldSeq S n).mM) (hmn : S.mM + n ≤ (TT).mT + (TT).k)
    (k : Fin 4 → Fin (StepCubes.stepQ (oldSeq S n) n)) (σ' : Finset (stepSigma0 S n mw hmw' hC hmn k))
    (hσ' : ((finT σ' : Finset (Tor (ellT (TT).L (TT).mT))) : Set (Tor (ellT (TT).L (TT).mT))) ⊆
      paramCubes (S := TT) S.mM n (stepYc S n mw hmw' hC k))
    (cset : Finset (Fin 4 × CoarseL (hS S) S.mT S.k n)) (bset : Finset (Fin 4 × FineL (hS S) S.mT S.k n))
    (rM g : ℝ) (U₁ U₂ : Config N (SequenceAverages.N0 (TT)))
    (v₁ v₂ : Form1 N (SequenceAverages.N0 (TT)) × Form2 N (SequenceAverages.N0 (TT)) ×
      Form0 N (SequenceAverages.N0 (TT)) × Form1 N (SequenceAverages.N0 (TT)))
    (hv₁ : LieCQuad G v₁) (hv₂ : LieCQuad G v₂) (hs₁ : ∀ μ ν x, v₁.2.1 μ ν x = -v₁.2.1 ν μ x)
    (hs₂ : ∀ μ ν x, v₂.2.1 μ ν x = -v₂.2.1 ν μ x)
    (hadm₁ : WalkFamilies.Admissible hD RW (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β)
      (YSigma (S := TT) S.mM n (stepYc S n mw hmw' hC k) (finT σ' : Set (Tor (ellT (TT).L (TT).mT))))
      (Quad.move U₁ v₁))
    (hadm₂ : WalkFamilies.Admissible hD RW (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β)
      (YSigma (S := TT) S.mM n (stepYc S n mw hmw' hC k) (finT σ' : Set (Tor (ellT (TT).L (TT).mT))))
      (Quad.move U₂ v₂))
    (hEq : (Quad.move U₁ v₁).EqOn (Quad.move U₂ v₂)
      (YSigma (S := TT) S.mM n (stepYc S n mw hmw' hC k) (finT σ' : Set (Tor (ellT (TT).L (TT).mT))) ∩ walkZone hD RW))
    (A₁ A₂ : Form1 N (nn (hS S) S.mT S.k n))
    (h𝔟₁ : Real.exp (112 * κp) * retainedTripleSetLayerNorm (ZSigma hD S.mM n (stepYc S n mw hmw' hC k) (finT σ'))
      (fun _ => 1) (rowsOf (ZSigma hD S.mM n (stepYc S n mw hmw' hC k) (finT σ'))
        (rowsQ S n mw hmw' hC hG cset bset rM g (Quad.move U₁ v₁) A₁)) ≤ c₁₂)
    (h𝔟₂ : Real.exp (112 * κp) * retainedTripleSetLayerNorm (ZSigma hD S.mM n (stepYc S n mw hmw' hC k) (finT σ'))
      (fun _ => 1) (rowsOf (ZSigma hD S.mM n (stepYc S n mw hmw' hC k) (finT σ'))
        (rowsQ S n mw hmw' hC hG cset bset rM g (Quad.move U₂ v₂) A₂)) ≤ c₁₂)
    (hrow : rowP (ZSigma hD S.mM n (stepYc S n mw hmw' hC k) (finT σ'))
        (stepYc S n mw hmw' hC k ∪ ⋃ c ∈ (finT σ' : Set (Tor (ellT (TT).L (TT).mT))),
          cell (piSide (S := TT) S.mM n) c)
        (rowsOf (ZSigma hD S.mM n (stepYc S n mw hmw' hC k) (finT σ'))
          (rowsQ S n mw hmw' hC hG cset bset rM g (Quad.move U₁ v₁) A₁)) =
      rowP (ZSigma hD S.mM n (stepYc S n mw hmw' hC k) (finT σ'))
        (stepYc S n mw hmw' hC k ∪ ⋃ c ∈ (finT σ' : Set (Tor (ellT (TT).L (TT).mT))),
          cell (piSide (S := TT) S.mM n) c)
        (rowsOf (ZSigma hD S.mM n (stepYc S n mw hmw' hC k) (finT σ'))
          (rowsQ S n mw hmw' hC hG cset bset rM g (Quad.move U₂ v₂) A₂)))
    (s : stepSigma0 S n mw hmw' hC hmn k → ℂ) (hs : ∀ i, ‖s i‖ < Real.exp κp) :
    cubeFQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn k σ' cset bset rM g (Quad.move U₁ v₁) A₁ s =
      cubeFQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn k σ' cset bset rM g (Quad.move U₂ v₂) A₂ s := by
  classical
  set C : Set (Tor (ellT (TT).L (TT).mT)) := stepYc S n mw hmw' hC k ∪
    ⋃ c ∈ (finT σ' : Set (Tor (ellT (TT).L (TT).mT))), cell (piSide (S := TT) S.mM n) c with hCd
  have hYC : YSigma (S := TT) S.mM n (stepYc S n mw hmw' hC k) (finT σ' : Set (Tor (ellT (TT).L (TT).mT))) =
      (TT).ef ⁻¹' C := rfl
  have ht : ∀ c, ‖restrLift σ' s c‖ < Real.exp κp := fun c => hs _
  have hzone := fun 𝔟 hL hsm => PFConclusions.near_zone (𝔟 := 𝔟) (hPF (stepYc S n mw hmw' hC k)) hσ' hv₁ hs₁ hadm₁ ht hL hsm
  have hsplit : SplitBy (hD := hD) (RW := RW)
      (YSigma (S := TT) S.mM n (stepYc S n mw hmw' hC k) (finT σ' : Set (Tor (ellT (TT).L (TT).mT))))
      ((TT).ef ⁻¹' C) := fun q _ r _ hq => Or.inl (hYC ▸ hq)
  have h0L : ∀ c, rowsOf (ZSigma hD S.mM n (stepYc S n mw hmw' hC k) (finT σ')) (0 : LBond (TT) → Mat) c ∈
      G.lieC := fun _ => (G.lieCSubmodule hG).zero_mem
  have hc₁₂ : 0 ≤ c₁₂ := by
    have h2 := retainedTripleSetLayerNorm_nonneg (S := TT) (ZSigma hD S.mM n (stepYc S n mw hmw' hC k) (finT σ'))
      (fun _ => 1) (fun _ => zero_le_one)
      (rowsOf (ZSigma hD S.mM n (stepYc S n mw hmw' hC k) (finT σ'))
        (rowsQ S n mw hmw' hC hG cset bset rM g (Quad.move U₁ v₁) A₁))
    exact (mul_nonneg (Real.exp_pos _).le h2).trans h𝔟₁
  have h0s : Real.exp (112 * κp) * retainedTripleSetLayerNorm (ZSigma hD S.mM n (stepYc S n mw hmw' hC k) (finT σ'))
      (fun _ => 1) (rowsOf (ZSigma hD S.mM n (stepYc S n mw hmw' hC k) (finT σ')) (0 : LBond (TT) → Mat)) ≤
      c₁₂ := by
    have h : retainedTripleSetLayerNorm (ZSigma hD S.mM n (stepYc S n mw hmw' hC k) (finT σ')) (fun _ => 1)
        (rowsOf (ZSigma hD S.mM n (stepYc S n mw hmw' hC k) (finT σ')) (0 : LBond (TT) → Mat)) ≤ 0 :=
      (retainedTripleSetLayerNorm_le (S := TT) _ _ _ le_rfl).2 fun c => by simp [rowsOf]
    have h' := mul_le_mul_of_nonneg_left h (Real.exp_pos (112 * κp)).le
    linarith only [h', hc₁₂]
  -- the parts of the two fields on `Y(σ')` agree, for the data and for `0`
  have hloc := fun {𝔟 𝔟'} => PFConclusions.local_zone (𝔟 := 𝔟) (𝔟' := 𝔟') (hPF (stepYc S n mw hmw' hC k)) hσ' hv₁ hs₁ hv₂ hs₂ hadm₁ hadm₂
    ht ht hsplit hEq fun _ _ _ => rfl
  have e𝔟 := hloc
    (𝔟 := rowsOf (ZSigma hD S.mM n (stepYc S n mw hmw' hC k) (finT σ'))
      (rowsQ S n mw hmw' hC hG cset bset rM g (Quad.move U₁ v₁) A₁))
    (𝔟' := rowsOf (ZSigma hD S.mM n (stepYc S n mw hmw' hC k) (finT σ'))
      (rowsQ S n mw hmw' hC hG cset bset rM g (Quad.move U₂ v₂) A₂))
    (fun c => rowsProj_mem hG _ _) (fun c => rowsProj_mem hG _ _) h𝔟₁ h𝔟₂ hrow
  have e0 := hloc
    (𝔟 := rowsOf (ZSigma hD S.mM n (stepYc S n mw hmw' hC k) (finT σ')) (0 : LBond (TT) → Mat))
    (𝔟' := rowsOf (ZSigma hD S.mM n (stepYc S n mw hmw' hC k) (finT σ')) (0 : LBond (TT) → Mat)) h0L h0L h0s h0s rfl
  -- `Y_c(□) ⊂ Y(σ')`
  have hCk : (⋃ c ∈ StepCubes.stepCells (oldSeq S n) n k, cell (StepCubes.stepSide (oldSeq S n) n) c) ⊆ C := by
    intro x hx
    left
    show x ∈ ⋃ c ∈ (stepCellsW S n mw hmw' hC k : Set (Tor (ellT (TT).L (TT).mT))),
      cell (piSide (S := TT) S.mM n) c
    rw [piSide_walk S n mw hmw' hC]
    exact hx
  have hU : ∀ κ z, (oldSeq S n).ef z ∈ ⋃ c ∈ StepCubes.stepCells (oldSeq S n) n k,
        cell (StepCubes.stepSide (oldSeq S n) n) c →
      (oldSeq S n).ef (z + unit _ κ) ∈ ⋃ c ∈ StepCubes.stepCells (oldSeq S n) n k,
        cell (StepCubes.stepSide (oldSeq S n) n) c → z ∈ walkZone hD RW → z + unit _ κ ∈ walkZone hD RW →
          (Quad.move U₁ v₁).U κ z = (Quad.move U₂ v₂).U κ z :=
    fun κ z h1 h2 h3 h4 => (hEq.2.1 κ z ⟨hCk h1, h3⟩ ⟨hCk h2, h4⟩).1
  unfold cubeFQ
  have eA : ∀ 𝔞₁ 𝔞₂ : retainedTripleSetRows (ZSigma hD S.mM n (stepYc S n mw hmw' hC k) (finT σ')) → Mat,
      (∀ c, 𝔞₁ c ∈ G.lieC) → Real.exp (112 * κp) *
        retainedTripleSetLayerNorm (ZSigma hD S.mM n (stepYc S n mw hmw' hC k) (finT σ')) (fun _ => 1) 𝔞₁ ≤ c₁₂ →
      formP C (paramField hG S.mM n (stepYc S n mw hmw' hC k) (finT σ') ωH KH ω0 K0 ωT KT a₃ a₅
        (extendParam (finT σ') (restrLift σ' s)) (Quad.move U₂ v₂) 𝔞₂).val =
      formP C (paramField hG S.mM n (stepYc S n mw hmw' hC k) (finT σ') ωH KH ω0 K0 ωT KT a₃ a₅
        (extendParam (finT σ') (restrLift σ' s)) (Quad.move U₁ v₁) 𝔞₁).val →
      DirectAction.phiBox (StepCubes.stepZeta (oldSeq S n) n k) (Quad.move U₁ v₁).U (a0 (oldSeq S n))
        (formP (⋃ c ∈ StepCubes.stepCells (oldSeq S n) n k, cell (StepCubes.stepSide (oldSeq S n) n) c)
          (paramField hG S.mM n (stepYc S n mw hmw' hC k) (finT σ') ωH KH ω0 K0 ωT KT a₃ a₅
            (extendParam (finT σ') (restrLift σ' s)) (Quad.move U₁ v₁) 𝔞₁).val) =
      DirectAction.phiBox (StepCubes.stepZeta (oldSeq S n) n k) (Quad.move U₂ v₂).U (a0 (oldSeq S n))
        (formP (⋃ c ∈ StepCubes.stepCells (oldSeq S n) n k, cell (StepCubes.stepSide (oldSeq S n) n) c)
          (paramField hG S.mM n (stepYc S n mw hmw' hC k) (finT σ') ωH KH ω0 K0 ωT KT a₃ a₅
            (extendParam (finT σ') (restrLift σ' s)) (Quad.move U₂ v₂) 𝔞₂).val) := by
    intro 𝔞₁ 𝔞₂ hL hsm he
    have hF : formP (⋃ c ∈ StepCubes.stepCells (oldSeq S n) n k, cell (StepCubes.stepSide (oldSeq S n) n) c)
          (paramField hG S.mM n (stepYc S n mw hmw' hC k) (finT σ') ωH KH ω0 K0 ωT KT a₃ a₅
            (extendParam (finT σ') (restrLift σ' s)) (Quad.move U₁ v₁) 𝔞₁).val =
        formP (⋃ c ∈ StepCubes.stepCells (oldSeq S n) n k, cell (StepCubes.stepSide (oldSeq S n) n) c)
          (paramField hG S.mM n (stepYc S n mw hmw' hC k) (finT σ') ωH KH ω0 K0 ωT KT a₃ a₅
            (extendParam (finT σ') (restrLift σ' s)) (Quad.move U₂ v₂) 𝔞₂).val := by
      funext μ x
      by_cases hx : (oldSeq S n).ef x ∈
          ⋃ c ∈ StepCubes.stepCells (oldSeq S n) n k, cell (StepCubes.stepSide (oldSeq S n) n) c
      · have h1 := congrFun (congrFun he μ) x
        have hxC : (TT).ef x ∈ C := hCk hx
        simp only [formP, hxC, ↓reduceIte] at h1
        simp only [formP, hx, ↓reduceIte]
        exact h1.symm
      · simp only [formP, hx, ↓reduceIte]
    rw [hF]
    -- the form vanishes at the bonds which do not start in `Z(σ')`, so `Φ_□` reads `𝐔` in the zone only
    refine StepCubes.phiBox_step_zone (oldSeq S n) hM6 k (walkZone (S := TT) hD RW) _ _ _ _ _ (fun _ _ _ _ => rfl) hU
      fun κ z hz z' hz' => ?_
    rw [← hF] at hz
    refine hzone 𝔞₁ hL hsm κ z (fun h0 => hz ?_) z' hz'
    unfold formP
    split_ifs
    · exact h0
    · rfl
  exact congrArg₂ (· - ·)
    (eA (rowsOf (ZSigma hD S.mM n (stepYc S n mw hmw' hC k) (finT σ'))
      (rowsQ S n mw hmw' hC hG cset bset rM g (Quad.move U₁ v₁) A₁)) _ (fun c => rowsProj_mem hG _ _) h𝔟₁ e𝔟)
    (eA _ _ h0L h0s e0)

end Quad

end RetainedUnit
end CoreLean
