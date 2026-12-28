module

public import CoreLean.RemCubeFQLocal
public import CoreLean.RemRowsLocal
public import CoreLean.RemProjY
public import CoreLean.RemCubeTermQuad
public import CoreLean.ParamTermCongr

@[expose] public section

/-! # The cube terms of `𝐕_g(Y)` are local

`lem:remainder-local`(ii): the term `term l σ' (F^{σ'}(Φ; A)) 0` of a lift, at two quadruples admissible on
`Y(σ')` which agree there, and at `A`, `A'` which agree at the bonds with both ends in `Y(σ')`, are equal: the
functions of the parameters are holomorphic on the polydisc of the radius `e^κ` (`cubeFQ_analyticAt_s`, from
`cubeFun_quad_analyticAt` at the constant family), and they agree there (`cubeFQ_local`, with the rows by
`rowsQ_local`), so their terms agree (`term_congr_on`; `cube_term_local`).
* `cubeFQ_analyticAt_s`, `cube_term_local`. -/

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


/-- **The cube function of a lift is holomorphic in the parameters** on the polydisc of the radius `e^κ`. -/
theorem cubeFQ_analyticAt_s {hM : 12 ≤ (TT).L ^ (TT).mM} {hR : 12 * (TT).L ≤ (TT).R}
    {ΩD : Set (Tor (ellT (TT).L (TT).mT))} (hD : GridDirichlet (TT) hM hR ΩD) [Fact (S.IsWide ΩD)] {RW : ℕ}
    {IH I0 IT : Type} {ωH : IH → RWalk hD RW}
    {KH : IH → Quad (TT) N → (LBond (TT) → Mat) →L[ℂ] Form1 N (SequenceAverages.N0 (TT))}
    {ω0 : I0 → RWalk hD RW}
    {K0 : I0 → Quad (TT) N → (LBond (TT) → Mat) →L[ℂ] Form1 N (SequenceAverages.N0 (TT))}
    {ωT : IT → RWalk hD RW}
    {KT : IT → Quad (TT) N → (Form2 N (SequenceAverages.N0 (TT)) × Form0 N (SequenceAverages.N0 (TT)) ×
      Form1 N (SequenceAverages.N0 (TT))) →L[ℂ] Form1 N (SequenceAverages.N0 (TT))}
    {κp β B δ θ ccube cE γ : ℝ} {RX : ℕ} {c₁₂ C₁₉ a₃ a₅ : ℝ}
    (hG : G.LieInput)
    (hPF : ∀ Yc, PFConclusions hG S.mM n Yc κp β B δ θ ccube cE γ RX ωH KH ω0 K0 ωT KT c₁₂ C₁₉ a₃ a₅)
    (hmn : S.mM + n ≤ (TT).mT + (TT).k)
    (k : Fin 4 → Fin (StepCubes.stepQ (oldSeq S n) n)) (σ' : Finset (stepSigma0 S n mw hmw' hC hmn k))
    (hσ' : ((finT σ' : Finset (Tor (ellT (TT).L (TT).mT))) : Set (Tor (ellT (TT).L (TT).mT))) ⊆
      paramCubes (S := TT) S.mM n (stepYc S n mw hmw' hC k))
    (cset : Finset (Fin 4 × CoarseL (hS S) S.mT S.k n)) (bset : Finset (Fin 4 × FineL (hS S) S.mT S.k n))
    (rM g : ℝ) (U : Config N (SequenceAverages.N0 (TT)))
    (v : Form1 N (SequenceAverages.N0 (TT)) × Form2 N (SequenceAverages.N0 (TT)) ×
      Form0 N (SequenceAverages.N0 (TT)) × Form1 N (SequenceAverages.N0 (TT)))
    (hv : LieCQuad G v) (hs : ∀ μ ν x, v.2.1 μ ν x = -v.2.1 ν μ x)
    (hadm : WalkFamilies.Admissible hD RW (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β)
      (YSigma (S := TT) S.mM n (stepYc S n mw hmw' hC k) (finT σ' : Set (Tor (ellT (TT).L (TT).mT))))
      (Quad.move U v))
    (A : Form1 N (nn (hS S) S.mT S.k n))
    (h𝔟 : Real.exp (112 * κp) * retainedTripleSetLayerNorm (ZSigma hD S.mM n (stepYc S n mw hmw' hC k) (finT σ'))
      (fun _ => 1) (rowsOf (ZSigma hD S.mM n (stepYc S n mw hmw' hC k) (finT σ'))
        (rowsQ S n mw hmw' hC hG cset bset rM g (Quad.move U v) A)) ≤ c₁₂)
    (p : stepSigma0 S n mw hmw' hC hmn k → ℂ) (hp : ∀ i, ‖p i‖ < Real.exp κp) :
    AnalyticAt ℂ (fun s => cubeFQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn k σ' cset bset rM g
      (Quad.move U v) A s) p := by
  set Z := ZSigma hD S.mM n (stepYc S n mw hmw' hC k) (finT σ')
  have hc₁₂ : 0 ≤ c₁₂ := by
    have h2 := retainedTripleSetLayerNorm_nonneg (S := TT) Z (fun _ => 1) (fun _ => zero_le_one)
      (rowsOf Z (rowsQ S n mw hmw' hC hG cset bset rM g (Quad.move U v) A))
    exact (mul_nonneg (Real.exp_pos _).le h2).trans h𝔟
  have h0s : Real.exp (112 * κp) * retainedTripleSetLayerNorm Z (fun _ => 1) (rowsOf Z (0 : LBond (TT) → Mat)) ≤
      c₁₂ := by
    have h : retainedTripleSetLayerNorm Z (fun _ => 1) (rowsOf Z (0 : LBond (TT) → Mat)) ≤ 0 :=
      (retainedTripleSetLayerNorm_le (S := TT) _ _ _ le_rfl).2 fun c => by simp [rowsOf]
    have h' := mul_le_mul_of_nonneg_left h (Real.exp_pos (112 * κp)).le
    linarith only [h', hc₁₂]
  have hv0 : ∀ w : ℂ, LieCQuad G (v + (0 : ℂ →L[ℂ] _) w) := fun w => by simpa using hv
  have hs0 : ∀ (w : ℂ) μ ν x, (v + (0 : ℂ →L[ℂ] _) w).2.1 μ ν x = -(v + (0 : ℂ →L[ℂ] _) w).2.1 ν μ x :=
    fun w => by simpa using hs
  have hρp : ∀ c, ‖restrLift σ' p c‖ < Real.exp κp := fun c => hp _
  have hfam : ∀ 𝔞 : LBond (TT) → Mat, (∀ c, rowsOf Z 𝔞 c ∈ G.lieC) →
      Real.exp (112 * κp) * retainedTripleSetLayerNorm Z (fun _ => 1) (rowsOf Z 𝔞) ≤ c₁₂ →
      AnalyticAt ℂ (fun s : stepSigma0 S n mw hmw' hC hmn k → ℂ =>
        DirectAction.phiBox (StepCubes.stepZeta (oldSeq S n) n k) (Quad.move U v).U (a0 (oldSeq S n))
          (formP (⋃ c ∈ StepCubes.stepCells (oldSeq S n) n k, cell (StepCubes.stepSide (oldSeq S n) n) c)
            (paramField hG S.mM n (stepYc S n mw hmw' hC k) (finT σ') ωH KH ω0 K0 ωT KT a₃ a₅
              (extendParam (finT σ') (restrLift σ' s)) (Quad.move U v) (rowsOf Z 𝔞)).val)) p := by
    intro 𝔞 h𝔞 h𝔞s
    have H := cubeFun_quad_analyticAt hG (hPF (stepYc S n mw hmw' hC k)) (finT σ') hσ' U v hv hs
      (by simpa using hadm) (0 : ℂ →L[ℂ] _) hv0 hs0
      (⋃ c ∈ StepCubes.stepCells (oldSeq S n) n k, cell (StepCubes.stepSide (oldSeq S n) n) c)
      (StepCubes.stepZeta (oldSeq S n) n k) (a0 (oldSeq S n)) (restrLift σ' p) hρp (rowsOf Z 𝔞) h𝔞 h𝔞s
    have hin : AnalyticAt ℂ (fun s : stepSigma0 S n mw hmw' hC hmn k → ℂ =>
        (restrLift σ' s, (0 : ℂ), rowsOf Z 𝔞)) p :=
      ((restrLift σ').analyticAt p).prod (analyticAt_const.prod analyticAt_const)
    refine (AnalyticAt.comp_of_eq H hin rfl).congr (Filter.Eventually.of_forall fun s => ?_)
    simp only [Function.comp_apply, map_zero, add_zero]
    rfl
  have h1 := hfam (rowsQ S n mw hmw' hC hG cset bset rM g (Quad.move U v) A) (fun c => rowsProj_mem hG _ _) h𝔟
  have h0 := hfam 0 (fun _ => (G.lieCSubmodule hG).zero_mem) h0s
  exact h1.sub h0


/-- **The term of a lift is local**: at two quadruples admissible on `Y(σ')` which agree there, and at `A`, `A'`
which agree at the bonds with both ends in `Y(σ')`, with small data. -/
theorem cube_term_local {hM : 12 ≤ (TT).L ^ (TT).mM} {hR : 12 * (TT).L ≤ (TT).R}
    {ΩD : Set (Tor (ellT (TT).L (TT).mT))} (hD : GridDirichlet (TT) hM hR ΩD) [Fact (S.IsWide ΩD)] {RW : ℕ}
    {IH I0 IT : Type} {ωH : IH → RWalk hD RW}
    {KH : IH → Quad (TT) N → (LBond (TT) → Mat) →L[ℂ] Form1 N (SequenceAverages.N0 (TT))}
    {ω0 : I0 → RWalk hD RW}
    {K0 : I0 → Quad (TT) N → (LBond (TT) → Mat) →L[ℂ] Form1 N (SequenceAverages.N0 (TT))}
    {ωT : IT → RWalk hD RW}
    {KT : IT → Quad (TT) N → (Form2 N (SequenceAverages.N0 (TT)) × Form0 N (SequenceAverages.N0 (TT)) ×
      Form1 N (SequenceAverages.N0 (TT))) →L[ℂ] Form1 N (SequenceAverages.N0 (TT))}
    {κp β B δ θ ccube cE γ : ℝ} {RX : ℕ} {c₁₂ C₁₉ a₃ a₅ : ℝ}
    (hn : n < S.k) (hlev : ∀ l, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l)
    (h3L : 3 * S.L ≤ S.L ^ mw) (hR8 : 8 ≤ S.R) (hG : G.LieInput)
    (hPF : ∀ Yc, PFConclusions hG S.mM n Yc κp β B δ θ ccube cE γ RX ωH KH ω0 K0 ωT KT c₁₂ C₁₉ a₃ a₅)
    (hκ : 0 < κp) (hM6 : 6 ≤ (oldSeq S n).L ^ (oldSeq S n).mM) (hmn : S.mM + n ≤ (TT).mT + (TT).k)
    (k : Fin 4 → Fin (StepCubes.stepQ (oldSeq S n) n)) (σ' : Finset (stepSigma0 S n mw hmw' hC hmn k))
    (hσ' : ((finT σ' : Finset (Tor (ellT (TT).L (TT).mT))) : Set (Tor (ellT (TT).L (TT).mT))) ⊆
      paramCubes (S := TT) S.mM n (stepYc S n mw hmw' hC k))
    (cset : Finset (Fin 4 × CoarseL (hS S) S.mT S.k n)) (bset : Finset (Fin 4 × FineL (hS S) S.mT S.k n))
    (hcO : ∀ c ∈ cset, c ∈ cO S n) (rM g : ℝ) (U₁ U₂ : Config N (SequenceAverages.N0 (TT)))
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
      (YSigma (S := TT) S.mM n (stepYc S n mw hmw' hC k) (finT σ' : Set (Tor (ellT (TT).L (TT).mT))) ∩
        walkZone hD RW))
    (A₁ A₂ : Form1 N (nn (hS S) S.mT S.k n))
    (hA : ∀ μ z, levelPoint S n z ∈ stepYc S n mw hmw' hC k ∪
        ⋃ c ∈ (finT σ' : Set (Tor (ellT (TT).L (TT).mT))), cell (piSide (S := TT) S.mM n) c →
      levelPoint S n (z + unit _ μ) ∈ stepYc S n mw hmw' hC k ∪
        ⋃ c ∈ (finT σ' : Set (Tor (ellT (TT).L (TT).mT))), cell (piSide (S := TT) S.mM n) c → A₁ μ z = A₂ μ z)
    (h𝔟₁ : Real.exp (112 * κp) * retainedTripleSetLayerNorm (ZSigma hD S.mM n (stepYc S n mw hmw' hC k) (finT σ'))
      (fun _ => 1) (rowsOf (ZSigma hD S.mM n (stepYc S n mw hmw' hC k) (finT σ'))
        (rowsQ S n mw hmw' hC hG cset bset rM g (Quad.move U₁ v₁) A₁)) ≤ c₁₂)
    (h𝔟₂ : Real.exp (112 * κp) * retainedTripleSetLayerNorm (ZSigma hD S.mM n (stepYc S n mw hmw' hC k) (finT σ'))
      (fun _ => 1) (rowsOf (ZSigma hD S.mM n (stepYc S n mw hmw' hC k) (finT σ'))
        (rowsQ S n mw hmw' hC hG cset bset rM g (Quad.move U₂ v₂) A₂)) ≤ c₁₂)
    (l : List (stepSigma0 S n mw hmw' hC hmn k)) (τ : Finset (stepSigma0 S n mw hmw' hC hmn k)) :
    term l τ (cubeFQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn k σ' cset bset rM g (Quad.move U₁ v₁) A₁) 0 =
      term l τ (cubeFQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn k σ' cset bset rM g (Quad.move U₂ v₂) A₂)
        0 := by
  have hR1 : 1 < Real.exp κp := Real.one_lt_exp_iff.2 hκ
  have hrows := rowsQ_local_cubes S n mw hmw' hC hn hlev hD h3L hR8 hG cset bset hcO rM g (Quad.move U₁ v₁).U
    (Quad.move U₂ v₂).U
    (fun q hq h9 κ x h1 h2 => (hEq.2.1 κ x ⟨h9 h1, enl_subset_walkZone hq (Nat.zero_le RW) h1⟩
      ⟨h9 h2, enl_subset_walkZone hq (Nat.zero_le RW) h2⟩).1) A₁ A₂
    (fun _ _ h9 μ z ⟨_, hx, hxe⟩ ⟨_, hx', hxe'⟩ => hA μ z (hxe ▸ h9 hx) (hxe' ▸ h9 hx'))
    (Quad.move U₁ v₁) (Quad.move U₂ v₂) rfl rfl
  refine term_congr_on l τ hR1
    (fun p hp => cubeFQ_analyticAt_s S n mw hmw' hC hD hG hPF hmn k σ' hσ' cset bset rM g U₁ v₁ hv₁ hs₁ hadm₁ A₁ h𝔟₁ p hp)
    (fun p hp => cubeFQ_analyticAt_s S n mw hmw' hC hD hG hPF hmn k σ' hσ' cset bset rM g U₂ v₂ hv₂ hs₂ hadm₂ A₂ h𝔟₂ p hp)
    (fun p hp _ => ?_)
  exact cubeFQ_local S n mw hmw' hC hD hG hPF hM6 hmn k σ' hσ' cset bset rM g U₁ U₂ v₁ v₂ hv₁ hv₂ hs₁ hs₂ hadm₁ hadm₂
    hEq A₁ A₂ h𝔟₁ h𝔟₂ (by rw [hrows]) p hp

end Quad

end RetainedUnit
end CoreLean
