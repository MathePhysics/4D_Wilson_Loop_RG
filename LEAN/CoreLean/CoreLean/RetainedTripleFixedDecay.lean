module

public import CoreLean.RetainedTripleFixedAnalytic

@[expose] public section

/-! Differentiation of the analytic forced solution in the physical norms. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceIndex SequenceAverages SequenceOperators PairConcrete SmallFieldBlocks SFBounds
  BlockFormDirichlet Filter Topology
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "Torus" => Tor (ellT S.L S.mT)
local notation "Rows[" ΩD "]" => (retainedLayerBonds S ΩD → Mat)
local notation "Space[" hG "," ΩD "]" => retainedTripleFineSpace hG ΩD

/-- The weighted derivative of a solution of the forced fixed equation. -/
theorem retained_triple_fixed_decay_for (hG : G.LieInput) (Z : Set Torus) (V : Cfg)
    (g : Space[hG,Z] → Space[hG,Z]) (Q : Space[hG,Z] →L[ℂ] Space[hG,Z])
    (F : Space[hG,Z] × Space[hG,Z] → Space[hG,Z]) (Abar f δAbar δf : Space[hG,Z])
    (w : Bp S → ℝ) (hw : ∀ y, 0 < w y) {β C : ℝ}
    (hF : AnalyticAt ℂ F (Abar,f))
    (hEq : ∀ᶠ z in 𝓝 (Abar,f), -z.2+Q z.1-g (F z+z.1) = F z) :
    let U := F (Abar,f) + Abar
    let n := landauFieldNorm V w
    let nr := retainedTripleResponseNorm V w β
    AnalyticAt ℂ g U →
    (∀ A, nr (Q A).val ≤ C*n A.val) →
    (∀ A : Space[hG,Z], nr (fderiv ℂ g U A).val ≤ 1/2*n A.val) →
    nr (fderiv ℂ F (Abar,f) (δAbar,δf)).val ≤ (2*C+1)*n δAbar.val+2*nr δf.val := by
  intro U n nr hg hQ hL
  let X := Space[hG,Z]
  let p := (Abar,f)
  let dF := fderiv ℂ F p
  let L := fderiv ℂ g U
  let A := dF (δAbar,δf)
  have hF' : HasFDerivAt F dF p := hF.differentiableAt.hasFDerivAt
  have hfst : HasFDerivAt (Prod.fst : X × X → X) (ContinuousLinearMap.fst ℂ X X) p :=
    (ContinuousLinearMap.fst ℂ X X).hasFDerivAt
  have hsnd : HasFDerivAt (Prod.snd : X × X → X) (ContinuousLinearMap.snd ℂ X X) p :=
    (ContinuousLinearMap.snd ℂ X X).hasFDerivAt
  have hG := hg.differentiableAt.hasFDerivAt.comp p (hF'.add hfst)
  have hΦ := (hsnd.neg.add (Q.comp_hasFDerivAt hfst)).sub hG
  have hEq' : (fun z => -z.2 + Q z.1 - g (F z + z.1)) =ᶠ[𝓝 p] F := hEq
  have hd := (hΦ.congr_of_eventuallyEq hEq'.symm).fderiv
  have hA : A = (Q δAbar - δf) - L (A + δAbar) := by
    have he := congrArg (fun T : X × X →L[ℂ] X => T (δAbar,δf)) hd
    change A = (-δf + Q δAbar) - L (A + δAbar) at he
    rwa [neg_add_eq_sub] at he
  have hnr (Y Z : X) : nr (Y-Z).val ≤ nr Y.val + nr Z.val :=
    retained_divergence_response_norm_sub_le V w hw β Y.val Z.val
  have hn (Y : X) : n Y.val ≤ nr Y.val := retainedTripleResponseNorm_field_le V w hw β Y.val
  have hPlus : n (A+δAbar).val ≤ n A.val + n δAbar.val := by
    have h := landauFieldNorm_sub_le V w (fun y => (hw y).le) A.val (-δAbar.val)
    simpa only [n,Submodule.coe_add,sub_neg_eq_add,landauFieldNorm_neg] using h
  have hBound : nr A.val ≤ (C * n δAbar.val + nr δf.val) + 1/2 * (nr A.val + n δAbar.val) := by
    exact (congrArg (fun Y : X => nr Y.val) hA).trans_le
      ((hnr _ _).trans (add_le_add ((hnr _ _).trans (add_le_add (hQ δAbar) le_rfl))
        ((hL (A+δAbar)).trans (mul_le_mul_of_nonneg_left (hPlus.trans (add_le_add (hn A) le_rfl)) (by norm_num)))))
  change nr A.val ≤ _
  nlinarith only [hBound]

/-- The derivative of the actual forced fixed point is bounded by
absorbing the Green correction in the response norm. -/
theorem retained_triple_fixed_decay (hG : G.LieInput) (ΩD : Set Torus) (V : Cfg) (J : Forms)
    (op : RetainedTripleOperators hG ΩD) (D : Forms → Rows[ΩD])
    (F : Space[hG,ΩD] × Space[hG,ΩD] → Space[hG,ΩD]) (Abar f δAbar δf : Space[hG,ΩD])
    (w : Bp S → ℝ) (hw : ∀ y, 0 < w y) {β C : ℝ}
    (hF : AnalyticAt ℂ F (Abar,f))
    (hEq : ∀ᶠ z in 𝓝 (Abar,f), retainedTripleFixedMap hG ΩD V J op D z.1 z.2 (F z) = F z) :
    let U := F (Abar,f) + Abar
    let g := fun A => op.green (retainedTripleGradient hG ΩD V J op D A)
    let Q := fun A : Space[hG,ΩD] => op.green
      (retainedTripleCompress hG ΩD (retainedTripleQuadraticOperator hG ΩD V J op A.val))
    let n := landauFieldNorm V w
    let nr := retainedTripleResponseNorm V w β
    AnalyticAt ℂ g U →
    (∀ A, nr (Q A).val ≤ C * n A.val) →
    (∀ A : Space[hG,ΩD], nr (fderiv ℂ g U A).val ≤ 1/2 * n A.val) →
    nr (fderiv ℂ F (Abar,f) (δAbar,δf)).val ≤ (2*C+1) * n δAbar.val + 2 * nr δf.val :=
  retained_triple_fixed_decay_for hG ΩD V (fun A => op.green (retainedTripleGradient hG ΩD V J op D A))
    (LinearMap.toContinuousLinearMap (op.green ∘ₗ retainedTripleCompress hG ΩD ∘ₗ
      retainedTripleQuadraticOperator hG ΩD V J op ∘ₗ (Space[hG,ΩD]).subtype))
    F Abar f δAbar δf w hw hF hEq
end

end CoreLean.WalkLocal
