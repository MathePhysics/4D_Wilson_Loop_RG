module

public import CoreLean.LATermTransport
public import CoreLean.RemVQuadDef

@[expose] public section

/-! # The terms of functions of the parameters which depend on those of `σ` only

BALABAN_CORE.tex, proof of `prop:localised-action`(ii): a function `F` of the parameters `ι` which depends on those of
`σ ⊆ ι` only is `(F ∘ ε_σ) ∘ ρ_σ`, `ε_σ` the extension by `0` (`extendSig`, `restrSig_extendSig`, `comp_extendSig`).
So the terms of two such functions at `σ` and at `σ''` agree when `F'(ε_{σ''}(v ∘ e⁻¹)) = F(ε_σ v)` on an open polydisc
of a radius `R > 1` on which both are analytic (`step_term_transport`, from `term_transport`). The cube functions
`cubeFQ` of a lift `σ'` depend on the parameters of `σ'` only (`cubeFQ_dep`).
* `extendSig`, `extendSig_apply`, `restrSig_extendSig`, `comp_extendSig`, `step_term_transport`, `restrLift_extendSig`,
  `cubeFQ_dep`. -/

open Set Filter Topology

noncomputable section

namespace CoreLean
namespace ParamExp

variable {ι ι' : Type*} [Fintype ι] [Fintype ι'] [DecidableEq ι] [DecidableEq ι']

/-- **The extension by `0`** of the parameters of `σ`. -/
def extendSig (σ : Finset ι) (v : σ → ℂ) : ι → ℂ := fun i => if h : i ∈ σ then v ⟨i, h⟩ else 0

lemma extendSig_apply (σ : Finset ι) (v : σ → ℂ) (i : σ) : extendSig σ v i.1 = v i := by
  unfold extendSig; rw [dif_pos i.2]

lemma restrSig_extendSig (σ : Finset ι) (v : σ → ℂ) : restrSig σ (extendSig σ v) = v := by
  funext i; rw [restrSig_apply, extendSig_apply]

/-- **A function of the parameters of `σ` only** factors through the restriction. -/
lemma comp_extendSig {E : Type*} (σ : Finset ι) (F : (ι → ℂ) → E) (hF : ∀ s, F s = F (extendSig σ (restrSig σ s))) :
    F = (F ∘ extendSig σ) ∘ restrSig σ := by
  funext s; exact hF s

/-- **The terms of two functions of the parameters of `σ` and `σ''` only, related by `e : σ ≃ σ''`.** -/
theorem step_term_transport {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] {R : ℝ} (hR : 1 < R)
    (σ : Finset ι) (σ'' : Finset ι') (e : σ ≃ σ'')
    {l : List ι} (hl : l.Nodup) (hall : ∀ i, i ∈ l) {l' : List ι'} (hl' : l'.Nodup) (hall' : ∀ i, i ∈ l')
    (F : (ι → ℂ) → E) (F' : (ι' → ℂ) → E)
    (hF : ∀ s, F s = F (extendSig σ (restrSig σ s))) (hF' : ∀ s, F' s = F' (extendSig σ'' (restrSig σ'' s)))
    (han : ∀ v ∈ openPoly R, AnalyticAt ℂ (F ∘ extendSig σ) v)
    (han' : ∀ v ∈ openPoly R, AnalyticAt ℂ (F' ∘ extendSig σ'') v)
    (hrel : ∀ v ∈ openPoly R, F' (extendSig σ'' (v ∘ e.symm)) = F (extendSig σ v)) :
    term l' σ'' F' 0 = term l σ F 0 := by
  rw [comp_extendSig σ F hF, comp_extendSig σ'' F' hF']
  exact term_transport hR σ σ'' e hl hall hl' hall' han han' hrel

end ParamExp

namespace WalkFamilies

open ParamExp Lattices SequenceAverages

/-- The restriction to a lift of the extension of its parameters. -/
lemma restrLift_extendSig {S : SeqDom} {σ₀ : Finset (Tor (ellT S.L S.mT))} (σ : Finset σ₀) (s : σ₀ → ℂ) :
    restrLift σ (extendSig σ (restrSig σ s)) = restrLift σ s := by
  funext c
  rw [restrLift_apply, restrLift_apply]
  have hc : (⟨c.val, finT_sub σ c.prop⟩ : σ₀) ∈ σ := by
    obtain ⟨a, ha, hac⟩ := Finset.mem_map.1 c.prop
    have : a = ⟨c.val, finT_sub σ c.prop⟩ := Subtype.ext hac
    rw [← this]; exact ha
  exact (extendSig_apply σ _ ⟨_, hc⟩).trans (restrSig_apply σ s _)

end WalkFamilies
namespace RetainedUnit

open Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge RetainedVariational MultiscaleAverages
  LatticePaths RelativeAverage AxialReference WalkLocal BlockFormDirichlet PairConcrete RemainderLocal BlockPaths
  AverageHolo ParamExp WalkFamilies WalkBridge

open scoped Matrix.Norms.L2Operator

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

/-- **The cube function of a lift depends on the parameters of the lift only.** -/
lemma cubeFQ_dep (S : SeqDom) (n mw : ℕ) (hmw' : mw ≤ (oldSeq S n).mM) (hC : RetainedBaseCells (oldSeq S n) mw)
    {hM : 12 ≤ (WalkFamilies.walkSeq S n mw hmw' hC).L ^ (WalkFamilies.walkSeq S n mw hmw' hC).mM}
    {hR : 12 * (WalkFamilies.walkSeq S n mw hmw' hC).L ≤ (WalkFamilies.walkSeq S n mw hmw' hC).R}
    {ΩD : Set (Tor (ellT (WalkFamilies.walkSeq S n mw hmw' hC).L (WalkFamilies.walkSeq S n mw hmw' hC).mT))} (hD : GridDirichlet (WalkFamilies.walkSeq S n mw hmw' hC) hM hR ΩD) [Fact (S.IsWide ΩD)]
    {RW : ℕ} {IH I0 IT : Type} (ωH : IH → RWalk hD RW)
    (KH : IH → Quad (WalkFamilies.walkSeq S n mw hmw' hC) N →
      (LBond (WalkFamilies.walkSeq S n mw hmw' hC) → Matrix (Fin N) (Fin N) ℂ) →L[ℂ]
        Form1 N (SequenceAverages.N0 (WalkFamilies.walkSeq S n mw hmw' hC)))
    (ω0 : I0 → RWalk hD RW)
    (K0 : I0 → Quad (WalkFamilies.walkSeq S n mw hmw' hC) N →
      (LBond (WalkFamilies.walkSeq S n mw hmw' hC) → Matrix (Fin N) (Fin N) ℂ) →L[ℂ]
        Form1 N (SequenceAverages.N0 (WalkFamilies.walkSeq S n mw hmw' hC)))
    (ωT : IT → RWalk hD RW)
    (KT : IT → Quad (WalkFamilies.walkSeq S n mw hmw' hC) N →
      (Form2 N (SequenceAverages.N0 (WalkFamilies.walkSeq S n mw hmw' hC)) ×
        Form0 N (SequenceAverages.N0 (WalkFamilies.walkSeq S n mw hmw' hC)) ×
        Form1 N (SequenceAverages.N0 (WalkFamilies.walkSeq S n mw hmw' hC))) →L[ℂ]
          Form1 N (SequenceAverages.N0 (WalkFamilies.walkSeq S n mw hmw' hC)))
    (a₃ a₅ : ℝ) (hG : G.LieInput)
    (hmn : S.mM + n ≤ (WalkFamilies.walkSeq S n mw hmw' hC).mT + (WalkFamilies.walkSeq S n mw hmw' hC).k)
    (k : Fin 4 → Fin (StepCubes.stepQ (oldSeq S n) n)) (σ' : Finset (stepSigma0 S n mw hmw' hC hmn k))
    (cset : Finset (Fin 4 × CoarseL (hS S) S.mT S.k n)) (bset : Finset (Fin 4 × FineL (hS S) S.mT S.k n))
    (rM g : ℝ) (Φ : Quad (WalkFamilies.walkSeq S n mw hmw' hC) N) (A : Form1 N (nn (hS S) S.mT S.k n))
    (s : stepSigma0 S n mw hmw' hC hmn k → ℂ) :
    cubeFQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn k σ' cset bset rM g Φ A s =
      cubeFQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn k σ' cset bset rM g Φ A
        (extendSig σ' (restrSig σ' s)) := by
  unfold cubeFQ
  rw [restrLift_extendSig]

end RetainedUnit
end CoreLean
