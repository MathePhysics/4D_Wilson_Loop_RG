module

public import CoreLean.LocalUnitsCov

@[expose] public section

/-! # `lem:local-units`(iii): the covariance of `Asop` at a bond

`(Q^*𝖺QA)(x, μ)` reads `Q` at the layer bonds whose box contains `(x, μ)` (`constraintOp_eq_cut`); where the cone
conditions hold at `U` and at `U^u` at these bonds, `Q` is covariant there (`Qseq_gauge_chart`), and `Q^*` on the data
supported there (`QseqStar_gauge_of`). With the covariance of `Δ(U)` (`hessOp_gauge`) and of `D_UD^*_U`
(`Ds1_gauge`, `D0_gauge`), `Asop(U^u)Ad_uA(x, μ) = Ad_{u(x)}Asop(U)A(x, μ)` (`Asop_gauge_at`). -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SFBounds WalkBridge SequenceOperators WalkLocal PartitionUnity SmallFieldBlocks
  Transports LatticePaths BlockFormDirichlet.LayerBump

variable {S : SeqDom} {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ
local notation "QQ" => SequenceAverages.Qseq S (fun _ => True) (fun W => LogM (W : Mat))
local notation "QS" => SequenceAverages.QseqStar S (fun _ => True) (fun W => LogM (W : Mat))

/-- **`(Q^*𝖺QA)(x, μ)` is covariant** where the cone conditions hold at `U` and `U^u` at the layer bonds whose box
contains `(x, μ)`. -/
theorem constraintOp_gauge_at (hnn : ∀ l, 4 * hS S + 4 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l)
    (U : Config N (SequenceAverages.N0 S)) (u : Site (SequenceAverages.N0 S) → GLN) (aa : ℂ)
    (A : Form1 N (SequenceAverages.N0 S)) (μ : Fin 4) (x : Site (SequenceAverages.N0 S))
    (hg : ∀ c ∈ boxesThrough (S := S) μ x,
      SFCov.QGood1 (hS S) S.mT S.k U c.1.1 c.1.2.2 (crd S c.1.1 c.1.2.1) ∧
        SFCov.QGood1 (hS S) S.mT S.k (U.gauge u) c.1.1 c.1.2.2 (crd S c.1.1 c.1.2.1)) :
    SequenceAverages.constraintOp S (fun _ => True) (fun W => LogM (W : Mat)) (U.gauge u) aa (AdF1 u A) μ x =
      Ad (u x) (SequenceAverages.constraintOp S (fun _ => True) (fun W => LogM (W : Mat)) U aa A μ x) := by
  have hAd0 : ∀ g : GLN, Ad g (0 : Mat) = 0 := fun g => by simpa using Ad_smul g (0 : ℂ) (0 : Mat)
  let ρ : SequenceIndex.LBond S → Mat :=
    restrictLB (boxesThrough μ x) (fun c => (aa * (((c.ac : ℝ) : ℂ) ^ 2)⁻¹) • QQ U A c)
  have hρ : restrictLB (boxesThrough μ x) (fun c => (aa * (((c.ac : ℝ) : ℂ) ^ 2)⁻¹) • QQ (U.gauge u) (AdF1 u A) c) =
      fun c => Ad (SFCov.uC S u c) (ρ c) := by
    funext c
    by_cases hc : c ∈ boxesThrough μ x
    · rw [restrictLB_mem _ hc]
      show _ = Ad (SFCov.uC S u c) (restrictLB (boxesThrough μ x) _ c)
      rw [restrictLB_mem _ hc, Ad_smul, SFCov.Qseq_gauge_chart S U u (fun l _ => hnn l) A c (hg c hc).1 (hg c hc).2]
    · rw [restrictLB_not_mem _ hc]
      show (0 : Mat) = Ad (SFCov.uC S u c) (restrictLB (boxesThrough μ x) _ c)
      rw [restrictLB_not_mem _ hc, hAd0]
  have hstar := QseqStar_gauge_of U u hnn ρ fun c hc => by
    have hb : c ∈ boxesThrough μ x := by
      by_contra hb
      exact hc (restrictLB_not_mem _ hb)
    exact hg c hb
  rw [constraintOp_eq_cut hnn (U.gauge u) aa (AdF1 u A) μ x, hρ, hstar, constraintOp_eq_cut hnn U aa A μ x]
  rfl

/-- **`Asop(U^u)Ad_uA(x, μ) = Ad_{u(x)}Asop(U)A(x, μ)`** for `u` with values in `G^c`, where the cone conditions hold at
`U` and `U^u` at the layer bonds whose box contains `(x, μ)`. -/
theorem Asop_gauge_at {G : GaugeGroup N} (hG : G.LieInput)
    (hnn : ∀ l, 4 * hS S + 4 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l)
    (U : Config N (SequenceAverages.N0 S)) (u : Site (SequenceAverages.N0 S) → GLN)
    (huG : ∀ x, u x ∈ G.complexified) (A : Form1 N (SequenceAverages.N0 S)) (μ : Fin 4)
    (x : Site (SequenceAverages.N0 S))
    (hg : ∀ c ∈ boxesThrough (S := S) μ x,
      SFCov.QGood1 (hS S) S.mT S.k U c.1.1 c.1.2.2 (crd S c.1.1 c.1.2.1) ∧
        SFCov.QGood1 (hS S) S.mT S.k (U.gauge u) c.1.1 c.1.2.2 (crd S c.1.1 c.1.2.1)) :
    WalkLocal.Asop S hG (U.gauge u) (AdF1 u A) μ x = Ad (u x) (WalkLocal.Asop S hG U A μ x) := by
  have h1 : hessOp (PairConcrete.aC S) hG (U.gauge u) (AdF1 u A) = AdF1 u (hessOp (PairConcrete.aC S) hG U A) :=
    SFCov.hessOp_gauge _ hG (PairConcrete.aC_ne S) A U u huG
  have h2 : D0 (PairConcrete.aC S) (U.gauge u) (Ds1 (PairConcrete.aC S) (U.gauge u) (AdF1 u A)) =
      AdF1 u (D0 (PairConcrete.aC S) U (Ds1 (PairConcrete.aC S) U A)) := by
    rw [Ds1_gauge, D0_gauge]
  have h3 := constraintOp_gauge_at hnn U u ((1 : ℝ) : ℂ) A μ x hg
  show hessOp (PairConcrete.aC S) hG (U.gauge u) (AdF1 u A) μ x +
      D0 (PairConcrete.aC S) (U.gauge u) (Ds1 (PairConcrete.aC S) (U.gauge u) (AdF1 u A)) μ x +
      SequenceAverages.constraintOp S (fun _ => True) (fun W => LogM (W : Mat)) (U.gauge u) ((1 : ℝ) : ℂ)
        (AdF1 u A) μ x =
    Ad (u x) (hessOp (PairConcrete.aC S) hG U A μ x +
      D0 (PairConcrete.aC S) U (Ds1 (PairConcrete.aC S) U A) μ x +
      SequenceAverages.constraintOp S (fun _ => True) (fun W => LogM (W : Mat)) U ((1 : ℝ) : ℂ) A μ x)
  rw [h1, h2, h3, Ad_add, Ad_add]
  rfl

end WalkFamilies
end CoreLean

end
