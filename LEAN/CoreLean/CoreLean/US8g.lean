module

public import CoreLean.UnitFormCov
public import CoreLean.US8c

@[expose] public section

/-! # `lem:unit-second-entry`, US8g: the covariance of the operator of the current term

BALABAN_CORE.tex, proof of `lem:unit-second-entry`, "The term of the current": the terms are "covariant as the terms
`Δ^{(2)}_κ` there, the maps `q_c` and `C̃^{(2)}` being so by Lemmata `unit-maps` and `unit-objects`". Under a gauge
transformation `u` of the old sequence, with `ū` its restriction to the layer `n` (`levelGauge`):
`C̃^{(2)}(V^ū)(Ad_ūB, Ad_ūX)(c) = Ad_{ū(c₋)}C̃^{(2)}(V)(B, X)(c)` (`Ct2bil_gauge`),
`(Lq_c(V^ū))⁻¹Ad_{ū(c₋)} = Ad_{ū(b₀(c)₋)}(Lq_c(V))⁻¹` (`qinv_gauge`), and the datum transforms by `Ad_{u}` at the first end
of `b₀(c)`, which is `Ad_{ū(b₀(c)₋)}` (`u_lbOf`); the trace is invariant, so the current term is invariant
(`curW_gauge`), its operator is covariant (`curOpW_gauge`, the pairing being invariant), and
`𝒥_{Ad_uw}(V^ū)(Ad_uν) = Ad_u𝒥_w(V)ν` (`jop_gauge`; `formOfDataL_act`, `liftFL_AdF`).
* `curW_gauge`, `curOpW_gauge`, `jop_gauge`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkLocal SFBounds BlockFormDirichlet WalkBridge PartitionUnity
  SequenceOperators CompressedInverse RetainedUnit ConcretePairing MultiscaleAverages RetainedGauge RelativeAverage

open scoped Classical

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

variable {S : SeqDom} {n : ℕ}

local notation "Fm" => Form1 N (nn (hS S) S.mT S.k n)
local notation "Dat" => (LBond (oldSeq S n) → Mat)

/-- **The current term is invariant under gauge transformations.** -/
lemma curW_gauge (hn : n < S.k) (hroom : 4 * hS S + 2 ≤ nn (hS S) S.mT S.k n) (V : Config N (nn (hS S) S.mT S.k n))
    (u : Site (SequenceAverages.N0 (oldSeq S n)) → GLN) (w : Dat) (B X : Fm) :
    curW S n (V.gauge (levelGauge S n u)) ((dataKind (oldSeq S n)).act u w)
      (AdF (levelGauge S n u) B) (AdF (levelGauge S n u) X) = curW S n V w B X := by
  rw [curW_eq_sum hn, curW_eq_sum hn]
  refine congrArg (fun s => -(2 * s)) (Finset.sum_congr rfl fun c _ => ?_)
  refine congrArg (fun z => (((sp S.L S.k n ^ 3 : ℝ) : ℂ)) * z) ?_
  have hu : u (LayerBump.initialFine (oldSeq S n) (lbc hn c)) = levelGauge S n u (cb (hS S) S.mT S.k n c.1).2 :=
    u_lbOf hn u (central_mem_bO S hn c.1 c.2)
  have hact : (dataKind (oldSeq S n)).act u w (lbc hn c) =
      Ad (levelGauge S n u (cb (hS S) S.mT S.k n c.1).2) (w (lbc hn c)) := by
    show Ad (u (LayerBump.initialFine (oldSeq S n) (lbc hn c))) (w (lbc hn c)) = _
    rw [hu]
  have hC := Ct2bil_gauge hroom V (levelGauge S n u) (RetainedUnit.cm (hS S) S.mT S.k n c.1) c.1.1 B X
  have hq := qinv_gauge hroom V (levelGauge S n u) (RetainedUnit.cm (hS S) S.mT S.k n c.1) c.1.1
    (Ct2bil V B X (RetainedUnit.cm (hS S) S.mT S.k n c.1) c.1.1 (hS S))
  have e : qinvV S n (V.gauge (levelGauge S n u)) c.1 (Ct2bil (V.gauge (levelGauge S n u))
      (AdF (levelGauge S n u) B) (AdF (levelGauge S n u) X) (RetainedUnit.cm (hS S) S.mT S.k n c.1) c.1.1 (hS S)) =
      Ad (levelGauge S n u (cb (hS S) S.mT S.k n c.1).2) (qinvV S n V c.1
        (Ct2bil V B X (RetainedUnit.cm (hS S) S.mT S.k n c.1) c.1.1 (hS S))) := by
    rw [hC]; exact hq
  rw [e, hact]
  exact SFCov.ntr_Ad_Ad _ _ _

omit [NeZero N] in
lemma pF_AdF (g : Site (nn (hS S) S.mT S.k n) → GLN) (B Y : Fm) :
    pF S n (AdF g B) (AdF g Y) = pF S n B Y :=
  SFBounds.pairForm1_AdF1 (1 : ℂ) g B Y

/-- **The operator of the current term is covariant.** -/
lemma curOpW_gauge (hn : n < S.k) (hroom : 4 * hS S + 2 ≤ nn (hS S) S.mT S.k n)
    (V : Config N (nn (hS S) S.mT S.k n)) (u : Site (SequenceAverages.N0 (oldSeq S n)) → GLN) (w : Dat) (X : Fm) :
    curOpW S n (V.gauge (levelGauge S n u)) ((dataKind (oldSeq S n)).act u w) (AdF (levelGauge S n u) X) =
      AdF (levelGauge S n u) (curOpW S n V w X) := by
  refine pF_ext S n fun B => ?_
  set g := levelGauge S n u
  have hB : B = AdF g (AdF (fun z => (g z)⁻¹) B) := (AdF_AdF_inv g B).symm
  rw [curOpW_spec, hB, curW_gauge hn hroom, pF_AdF, curOpW_spec]

/-- **The operator `𝒥_w` is covariant**: `𝒥_{Ad_uw}(V^ū)(Ad_uν) = Ad_u𝒥_w(V)ν`. -/
lemma jop_gauge (hn : n < S.k) (hroom : 4 * hS S + 2 ≤ nn (hS S) S.mT S.k n)
    (V : Config N (nn (hS S) S.mT S.k n)) (u : Site (SequenceAverages.N0 (oldSeq S n)) → GLN) (w ν : Dat) :
    jop S n (V.gauge (levelGauge S n u)) ((dataKind (oldSeq S n)).act u w) ((dataKind (oldSeq S n)).act u ν) =
      (dataKind (oldSeq S n)).act u (jop S n V w ν) := by
  change liftFL S n (curOpW S n (V.gauge (levelGauge S n u)) ((dataKind (oldSeq S n)).act u w)
      (formOfDataL S n (bO S n) ((dataKind (oldSeq S n)).act u ν))) =
    (dataKind (oldSeq S n)).act u (liftFL S n (curOpW S n V w (formOfDataL S n (bO S n) ν)))
  rw [formOfDataL_act hn u ν, curOpW_gauge hn hroom, liftFL_AdF hn u]

end WalkFamilies
end CoreLean

end
