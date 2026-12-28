module

public import CoreLean.MW2f2
public import CoreLean.US8e

@[expose] public section

/-! # `lem:unit-second-entry`, US8f: the locality and the holomorphy of the operator of the current term

BALABAN_CORE.tex, proof of `lem:unit-second-entry`, "The term of the current": "They are defined, holomorphic, and
covariant as the terms `Δ^{(2)}_κ` there, the maps `q_c` and `C̃^{(2)}` being so by Lemmata `unit-maps` and
`unit-objects`". `𝒥_w` depends on the configuration `V` only through `(Lq_c)⁻¹` and `C̃^{(2)}(·,·)(c)` at the bonds
`c ∈ 𝖼(𝒪)` with `w(b₀(c)) ≠ 0` (`jop_congr_V`, from `curW_eq_sum` and the pairing), and `p ↦ 𝒥_{w(p)}` at `V(p)` is
analytic where `w` is and where, at each `c`, either `w(p)(b₀(c)) = 0` for all `p` or `(Lq_c)⁻¹` and `C̃^{(2)}` at
`V(p)` are analytic (`jop_analyticAt`: the pairings `⟨B, curOpW X⟩ = curW(B, X)` are finite sums of analytic terms,
`analyticAt_of_pairing`, `clm_analyticAt_of_apply`).
* `jop_congr_V`, `jop_analyticAt`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkLocal SFBounds BlockFormDirichlet WalkBridge PartitionUnity
  SequenceOperators CompressedInverse RetainedUnit ConcretePairing MultiscaleAverages RetainedGauge

open scoped Classical

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

variable {S : SeqDom} {n : ℕ}

local notation "Fm" => Form1 N (nn (hS S) S.mT S.k n)
local notation "Dat" => (LBond (oldSeq S n) → Mat)
local notation "Cc" => {c : Fin 4 × Site (nn (hS S) S.mT S.k (n + 1)) // c ∈ cO S n}

/-- **`𝒥_w` reads the configuration through `(Lq_c)⁻¹` and `C̃^{(2)}` at the bonds with `w(b₀(c)) ≠ 0`.** -/
lemma jop_congr_V (hn : n < S.k) (V V' : Config N (nn (hS S) S.mT S.k n)) (w : Dat)
    (hc : ∀ c : Cc, w (lbc hn c) ≠ 0 → qinvV S n V c.1 = qinvV S n V' c.1 ∧ ∀ B X : Fm,
      Ct2bil V B X (RetainedUnit.cm (hS S) S.mT S.k n c.1) c.1.1 (hS S) =
        Ct2bil V' B X (RetainedUnit.cm (hS S) S.mT S.k n c.1) c.1.1 (hS S)) :
    jop S n V w = jop S n V' w := by
  have hop : ∀ X : Fm, curOpW S n V w X = curOpW S n V' w X := fun X => by
    refine pF_ext S n fun B => ?_
    rw [curOpW_spec, curOpW_spec, curW_eq_sum hn, curW_eq_sum hn]
    refine congrArg (fun s => -(2 * s)) (Finset.sum_congr rfl fun c _ => ?_)
    by_cases hw : w (lbc hn c) = 0
    · rw [hw]; simp [ntr]
    · rw [(hc c hw).1, (hc c hw).2]
  refine ContinuousLinearMap.ext fun ν => ?_
  change liftFL S n (curOpW S n V w (formOfDataL S n (bO S n) ν)) =
    liftFL S n (curOpW S n V' w (formOfDataL S n (bO S n) ν))
  rw [hop]

/-- **`p ↦ 𝒥_{w(p)}` at `V(p)` is analytic** where `w` is and where at each `c ∈ 𝖼(𝒪)` either `w(·)(b₀(c))` vanishes or
`(Lq_c)⁻¹` and `C̃^{(2)}(·,·)(c)` are analytic. -/
lemma jop_analyticAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (hn : n < S.k)
    (Vf : E → Config N (nn (hS S) S.mT S.k n)) (wf : E → Dat) {p₀ : E} (hw : AnalyticAt ℂ wf p₀)
    (hc : ∀ c : Cc, (∀ p, wf p (lbc hn c) = 0) ∨
      (AnalyticAt ℂ (fun p => qinvV S n (Vf p) c.1) p₀ ∧ ∀ B X : Fm,
        AnalyticAt ℂ (fun p => Ct2bil (Vf p) B X (RetainedUnit.cm (hS S) S.mT S.k n c.1) c.1.1 (hS S)) p₀)) :
    AnalyticAt ℂ (fun p => jop S n (Vf p) (wf p)) p₀ := by
  refine RetainedUnit.clm_analyticAt_of_apply fun ν => ?_
  set X := formOfDataL S n (bO S n) ν
  have hop : AnalyticAt ℂ (fun p => curOpW S n (Vf p) (wf p) X) p₀ := by
    refine analyticAt_of_pairing (pF S n) (pF_nondegenerate S n) fun B => ?_
    have he : ∀ p, pF S n (curOpW S n (Vf p) (wf p) X) B = -(2 * ∑ c : Cc, (((sp S.L S.k n ^ 3 : ℝ) : ℂ)) *
        ntr (qinvV S n (Vf p) c.1 (Ct2bil (Vf p) B X (RetainedUnit.cm (hS S) S.mT S.k n c.1) c.1.1 (hS S)) *
          wf p (lbc hn c))) := fun p => by
      rw [show pF S n (curOpW S n (Vf p) (wf p) X) B = pF S n B (curOpW S n (Vf p) (wf p) X) from
        pairForm1_symm _ _ _, curOpW_spec, curW_eq_sum hn]
    have hterm : ∀ c : Cc, AnalyticAt ℂ (fun p => (((sp S.L S.k n ^ 3 : ℝ) : ℂ)) *
        ntr (qinvV S n (Vf p) c.1 (Ct2bil (Vf p) B X (RetainedUnit.cm (hS S) S.mT S.k n c.1) c.1.1 (hS S)) *
          wf p (lbc hn c))) p₀ := fun c => by
      rcases hc c with h0 | ⟨hq, hC⟩
      · refine (analyticAt_const : AnalyticAt ℂ (fun _ : E => (0 : ℂ)) p₀).congr
          (Filter.Eventually.of_forall fun p => ?_)
        simp [h0 p, ntr]
      · have hwc : AnalyticAt ℂ (fun p => wf p (lbc hn c)) p₀ := analyticAt_pi_iff.1 hw (lbc hn c)
        exact analyticAt_const.mul (CoreLean.SFAnalytic.ntr_analyticAt ((SFAnalytic.clm_apply_analyticAt hq (hC B X)).mul hwc))
    have hsum : AnalyticAt ℂ (fun p => ∑ c : Cc, (((sp S.L S.k n ^ 3 : ℝ) : ℂ)) *
        ntr (qinvV S n (Vf p) c.1 (Ct2bil (Vf p) B X (RetainedUnit.cm (hS S) S.mT S.k n c.1) c.1.1 (hS S)) *
          wf p (lbc hn c))) p₀ := Finset.analyticAt_fun_sum _ fun c _ => hterm c
    have h2 := (analyticAt_const (v := (2 : ℂ))).mul hsum
    have h3 := h2.fun_neg
    have hfun : (fun p => pF S n (curOpW S n (Vf p) (wf p) X) B) = fun p => -(2 * ∑ c : Cc,
        (((sp S.L S.k n ^ 3 : ℝ) : ℂ)) *
        ntr (qinvV S n (Vf p) c.1 (Ct2bil (Vf p) B X (RetainedUnit.cm (hS S) S.mT S.k n c.1) c.1.1 (hS S)) *
          wf p (lbc hn c))) := funext he
    rw [hfun]
    exact h3
  exact ((LinearMap.toContinuousLinearMap (liftFL S n)).analyticAt _).comp hop

end WalkFamilies
end CoreLean

end
