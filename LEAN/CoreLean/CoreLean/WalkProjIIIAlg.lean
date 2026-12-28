/-
The identity of the difference of the projections of the given and of a local sequence (BALABAN_CORE.tex, the proof of
`lem:projection-difference`(iii), both points in `□`: "Inserting `1 = χ + (1 - χ)` on both sides of `C` and of `C_□`,
and using that the averages of the two sequences coincide at the points of `□` and their transposes on the functions
supported there, we obtain `𝒟(P - P_□)u = 𝒟(G' - G'_□)Q'^*χCχQ'G'u + 𝒟G'_□Q'^*χ(C - C_□)χQ'G'u +
𝒟G'_□Q'^*χC_□χQ'(G' - G'_□)u + 𝒟G'Q'^*((1 - χ)C + χC(1 - χ))Q'G'u - 𝒟G'_□Q'^*_□((1 - χ)C_□ + χC_□(1 - χ))Q'_□G'_□u`"),
on the fine model, with `χ = inC` the indicator of the points of `□`.

* `five_terms`: the identity in a ring, from `χQ'_□ = χQ'` and `Q'^*_□χ = Q'^*χ`;
* `CBL`: `C` as a linear map; `chi_Qd`, `Qsd_chi`: the coincidences of the averages;
* `PsD_eq_site`: `P_□ = G'_□Q'^*_□C_□Q'_□G'_□` on the site functions; `P_diff_identity`.
-/
module

public import CoreLean.WalkProjI
public import CoreLean.WalkProjDiffBB

@[expose] public section

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkLocal

open Lattices SeqDom SmallFieldBlocks SmallFieldDecay SFBounds SequenceOperators SFBox WalkBridge PartitionUnity
  CompressedInverse BlockCalc WalkIdentities WalksG

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **The five terms** of `GQ^*CQG - G_□Q^*_□C_□Q_□G_□` in a ring, given `χQ_□ = χQ` and `Q^*_□χ = Q^*χ`. -/
theorem five_terms {R : Type*} [Ring R] (G GT Qs QsT C CT Q QT χ : R) (hQ : χ * QT = χ * Q)
    (hQs : QsT * χ = Qs * χ) :
    G * Qs * C * Q * G - GT * QsT * CT * QT * GT =
      (G - GT) * Qs * (χ * C * χ) * Q * G + GT * Qs * (χ * (C - CT) * χ) * Q * G +
        GT * Qs * (χ * CT * χ) * Q * (G - GT) + G * Qs * ((1 - χ) * C + χ * C * (1 - χ)) * Q * G -
        GT * QsT * ((1 - χ) * CT + χ * CT * (1 - χ)) * QT * GT := by
  have key : GT * QsT * (χ * CT * χ) * QT * GT = GT * Qs * (χ * CT * χ) * Q * GT := by
    calc GT * QsT * (χ * CT * χ) * QT * GT = GT * (QsT * χ) * CT * (χ * QT) * GT := by noncomm_ring
      _ = GT * (Qs * χ) * CT * (χ * Q) * GT := by rw [hQ, hQs]
      _ = GT * Qs * (χ * CT * χ) * Q * GT := by noncomm_ring
  have e1 : G * Qs * C * Q * G = G * Qs * (χ * C * χ) * Q * G +
      G * Qs * ((1 - χ) * C + χ * C * (1 - χ)) * Q * G := by noncomm_ring
  have e2 : GT * QsT * CT * QT * GT = GT * QsT * (χ * CT * χ) * QT * GT +
      GT * QsT * ((1 - χ) * CT + χ * CT * (1 - χ)) * QT * GT := by noncomm_ring
  rw [e1, e2, key]
  noncomm_ring

variable {S : SeqDom}

/-- **`C = EA'^{-1}E` as a linear map** of the site functions. -/
def CBL [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (U : Config N (SequenceAverages.N0 S)) :
    Module.End ℂ (Site (SequenceAverages.N0 S) → Mat) :=
  EB hG ∘ₗ (Ring.inverse (Acorner (S := S) hG U)).toLinearMap ∘ₗ EB hG

lemma CBL_apply [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (U : Config N (SequenceAverages.N0 S))
    (μ : Site (SequenceAverages.N0 S) → Mat) : CBL hG U μ = CB hG U μ := rfl

variable (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R) {q : (WalkBridge.toScales S hM hR).Idx}
  (hq : (WalkBridge.toDomains S hM hR).InD q) {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)

/-- The local sequence of the cube (a notation, so that its terms stay syntactic). -/
local notation "TT" => cubeT hM hR hq hme heM

/-- `G'_□` as an endomorphism of the site functions of the given sequence. -/
def GpX (Ωq : Set (Site (SequenceAverages.N0 S))) [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (U : Config N (SequenceAverages.N0 S)) :
    Module.End ℂ (Site (SequenceAverages.N0 S) → Mat) :=
  Gp TT hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 Ωq

/-- `GpX` for the cube of `□` as the Dirichlet set. -/
abbrev GpT [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (U : Config N (SequenceAverages.N0 S)) :
    Module.End ℂ (Site (SequenceAverages.N0 S) → Mat) :=
  GpX hM hR hq hme heM (cubeD (S := S) hM hR hq hme heM) hG U

/-- `Q'_□` carried to the site functions of the given sequence. -/
def QdT [NeZero N] (U : Config N (SequenceAverages.N0 S)) : Module.End ℂ (Site (SequenceAverages.N0 S) → Mat) :=
  Qd TT U

/-- `Q'^*_□` carried to the site functions of the given sequence. -/
def QsdT [NeZero N] (U : Config N (SequenceAverages.N0 S)) : Module.End ℂ (Site (SequenceAverages.N0 S) → Mat) :=
  Qsd TT U

/-- `G'` as an endomorphism of the site functions. -/
abbrev GpS [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (U : Config N (SequenceAverages.N0 S)) :
    Module.End ℂ (Site (SequenceAverages.N0 S) → Mat) :=
  Gp S hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 Set.univ

include hq in
/-- **`χQ'_□ = χQ'`**: the averages of the two sequences coincide at the points of `□`. -/
lemma chi_Qd [NeZero N] (U : Config N (SequenceAverages.N0 S)) :
    hmulL (inC hM hR (q := q)) * QdT hM hR hq hme heM U = hmulL (inC hM hR (q := q)) * Qd S U := by
  classical
  have hs := sM_pos (S := S) q.1
  refine LinearMap.ext fun f => funext fun z => ?_
  show ((inC hM hR (q := q) z : ℝ) : ℂ) • extB TT (Qpseq TT (fun _ => True) (fun W => LogM (W : Mat)) U f) z =
    ((inC hM hR (q := q) z : ℝ) : ℂ) • extB S (Qpseq S (fun _ => True) (fun W => LogM (W : Mat)) U f) z
  by_cases h0 : inC hM hR (q := q) z = 0
  · rw [h0]; simp
  have hz := inC_ne hM hR h0
  congr 1
  have hiff := detB_near_iff hM hR hq hme heM (y := z) (by linarith)
  by_cases hzS : z ∈ detB S.toDomSeq
  · have hzT := hiff.2 hzS
    rw [show extB TT (Qpseq TT (fun _ => True) (fun W => LogM (W : Mat)) U f) z =
        Qpseq TT (fun _ => True) (fun W => LogM (W : Mat)) U f (toBP TT z hzT) from dif_pos hzT,
      show extB S (Qpseq S (fun _ => True) (fun W => LogM (W : Mat)) U f) z =
        Qpseq S (fun _ => True) (fun W => LogM (W : Mat)) U f (toBP S z hzS) from dif_pos hzS,
      Qpseq_eq TT U f, Qpseq_eq S U f, ptOfBP_toBP TT z hzT, ptOfBP_toBP S z hzS]
    exact (avgW_local_eq hM hR hq hme heM U (by linarith) f).symm
  · have hzT : z ∉ detB (TT).toDomSeq := fun h => hzS (hiff.1 h)
    rw [show extB TT (Qpseq TT (fun _ => True) (fun W => LogM (W : Mat)) U f) z = 0 from dif_neg hzT,
      show extB S (Qpseq S (fun _ => True) (fun W => LogM (W : Mat)) U f) z = 0 from dif_neg hzS]

include hq in
/-- **`Q'^*_□χ = Q'^*χ`**: the transposed averages coincide on the functions supported in the points of `□`. -/
lemma Qsd_chi [NeZero N] (U : Config N (SequenceAverages.N0 S)) :
    QsdT hM hR hq hme heM U * hmulL (inC hM hR (q := q)) = Qsd S U * hmulL (inC hM hR (q := q)) := by
  classical
  have hs := sM_pos (S := S) q.1
  refine LinearMap.ext fun F => ?_
  set w : Site (SequenceAverages.N0 S) → Mat := hmulL (inC hM hR (q := q)) F with hwd
  show QpseqStar TT (fun _ => True) (fun W => LogM (W : Mat)) U (RpL TT w) =
    QpseqStar S (fun _ => True) (fun W => LogM (W : Mat)) U (RpL S w)
  rw [QpseqStar_eq TT U (RpL TT w), QpseqStar_eq S U (RpL S w)]
  have hS1 : extB S (RpL S w) = hmul (inC hM hR (q := q)) (extB S (RpL S F)) := funext fun z => by
    rw [extB_RpL S w z, show hmul (inC hM hR (q := q)) (extB S (RpL S F)) z =
      ((inC hM hR (q := q) z : ℝ) : ℂ) • extB S (RpL S F) z from rfl, extB_RpL S F z]
    split_ifs <;> simp [hwd, hmulL, hmul]
  have hT1 : extB TT (RpL TT w) = hmul (inC hM hR (q := q)) (extB S (RpL S F)) :=
    funext fun (z : Site (SequenceAverages.N0 S)) => by
      rw [show hmul (inC hM hR (q := q)) (extB S (RpL S F)) z =
        ((inC hM hR (q := q) z : ℝ) : ℂ) • extB S (RpL S F) z from rfl, extB_RpL S F z]
      refine (extB_RpL TT w z).trans ?_
      by_cases h0 : inC hM hR (q := q) z = 0
      · have hw0 : w z = 0 := by
          show ((inC hM hR (q := q) z : ℝ) : ℂ) • F z = 0
          rw [h0]; simp
        rw [h0]; simp [hw0]
      · have hd := inC_ne hM hR h0
        have hiz := detB_near_iff hM hR hq hme heM (y := z) (by linarith)
        by_cases hz : z ∈ detB S.toDomSeq
        · refine (if_pos (hiz.2 hz)).trans ?_
          rw [if_pos hz]; rfl
        · refine (if_neg (fun h => hz (hiz.1 h))).trans ?_
          rw [if_neg hz, smul_zero]
  rw [hT1, hS1]
  exact (QpStar_psi_local hM hR hq hme heM U (inC_near hM hR) _).symm

/-- **`P_□ = G'_□Q'^*_□C_□Q'_□G'_□`** on the site functions. -/
theorem PsD_eq_site [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (U : Config N (SequenceAverages.N0 S))
    (v : Site (SequenceAverages.N0 S) → Mat) :
    PsD TT hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 (cubeD (S := S) hM hR hq hme heM) v =
      GpT hM hR hq hme heM hG U (QsdT hM hR hq hme heM U (CqD hM hR hq hme heM hG U (QdT hM hR hq hme heM U
        (GpT hM hR hq hme heM hG U v)))) := by
  change Gp TT hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 (cubeD (S := S) hM hR hq hme heM)
      (QpseqStar TT (fun _ => True) (fun W => LogM (W : Mat)) U (blockInvD TT hG (fun _ => True)
        (fun W => LogM (W : Mat)) U 1 (cubeD (S := S) hM hR hq hme heM) (Qpseq TT (fun _ => True)
          (fun W => LogM (W : Mat)) U (Gp TT hG (fun _ => True) (fun W => LogM (W : Mat)) U 1
            (cubeD (S := S) hM hR hq hme heM) v)))) =
    Gp TT hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 (cubeD (S := S) hM hR hq hme heM)
      (QpseqStar TT (fun _ => True) (fun W => LogM (W : Mat)) U (RpL TT (extBL TT (blockInvD TT hG (fun _ => True)
        (fun W => LogM (W : Mat)) U 1 (cubeD (S := S) hM hR hq hme heM) (RpL TT (extBL TT (Qpseq TT (fun _ => True)
          (fun W => LogM (W : Mat)) U (Gp TT hG (fun _ => True) (fun W => LogM (W : Mat)) U 1
            (cubeD (S := S) hM hR hq hme heM) v))))))))
  rw [RpL_extBL, RpL_extBL]

include hq in
/-- **`lem:projection-difference`(iii), the identity**: for a linear map `𝒟` (a difference, or the identity),
`𝒟Pv - 𝒟P_□v` is the sum of the five terms, when `A'` is invertible. -/
theorem P_diff_identity [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (U : Config N (SequenceAverages.N0 S))
    (hA : IsUnit (Acorner (S := S) hG U))
    (Dl : Module.End ℂ (Site (SequenceAverages.N0 S) → Mat)) (v : Site (SequenceAverages.N0 S) → Mat) :
    Dl (Ps S hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 Set.univ v) -
        Dl (PsD TT hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 (cubeD (S := S) hM hR hq hme heM) v) =
      ((Dl * ((GpS hG U -
          GpT hM hR hq hme heM hG U) * Qsd S U *
          (hmulL (inC hM hR (q := q)) * CBL hG U * hmulL (inC hM hR (q := q))) * Qd S U *
          GpS hG U) +
        Dl * (GpT hM hR hq hme heM hG U * Qsd S U *
          (hmulL (inC hM hR (q := q)) * (CBL hG U - CqD hM hR hq hme heM hG U) * hmulL (inC hM hR (q := q))) *
          Qd S U * GpS hG U) +
        Dl * (GpT hM hR hq hme heM hG U * Qsd S U *
          (hmulL (inC hM hR (q := q)) * CqD hM hR hq hme heM hG U * hmulL (inC hM hR (q := q))) * Qd S U *
          (GpS hG U -
            GpT hM hR hq hme heM hG U)) +
        Dl * (GpS hG U * Qsd S U *
          ((1 - hmulL (inC hM hR (q := q))) * CBL hG U +
            hmulL (inC hM hR (q := q)) * CBL hG U * (1 - hmulL (inC hM hR (q := q)))) * Qd S U *
          GpS hG U) -
        Dl * (GpT hM hR hq hme heM hG U * QsdT hM hR hq hme heM U *
          ((1 - hmulL (inC hM hR (q := q))) * CqD hM hR hq hme heM hG U +
            hmulL (inC hM hR (q := q)) * CqD hM hR hq hme heM hG U * (1 - hmulL (inC hM hR (q := q)))) * QdT hM hR hq hme heM U *
          GpT hM hR hq hme heM hG U)) : Module.End ℂ (Site (SequenceAverages.N0 S) → Mat)) v := by
  have h := five_terms (GpS hG U)
    (GpT hM hR hq hme heM hG U)
    (Qsd S U) (QsdT hM hR hq hme heM U) (CBL hG U) (CqD hM hR hq hme heM hG U) (Qd S U) (QdT hM hR hq hme heM U) (hmulL (inC hM hR (q := q)))
    (chi_Qd hM hR hq hme heM U) (Qsd_chi hM hR hq hme heM U)
  rw [Ps_eq_site hG U hA v, PsD_eq_site hM hR hq hme heM hG U v]
  have e : Dl (GpS hG U (Qsd S U (CB hG U (Qd S U (GpS hG U v))))) -
      Dl (GpT hM hR hq hme heM hG U (QsdT hM hR hq hme heM U (CqD hM hR hq hme heM hG U
        (QdT hM hR hq hme heM U (GpT hM hR hq hme heM hG U v))))) =
      (Dl * (GpS hG U * Qsd S U * CBL hG U * Qd S U * GpS hG U -
        GpT hM hR hq hme heM hG U * QsdT hM hR hq hme heM U * CqD hM hR hq hme heM hG U *
          QdT hM hR hq hme heM U * GpT hM hR hq hme heM hG U)) v := by
    rw [mul_sub, LinearMap.sub_apply]; rfl
  rw [e, h]
  simp only [mul_add, mul_sub]

end WalkLocal
end CoreLean

end
