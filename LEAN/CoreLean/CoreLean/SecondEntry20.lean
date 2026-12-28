module

public import CoreLean.SecondEntry19

@[expose] public section

/-! # `lem:second-entry`, SE20: the data family of `lem:unit-second-entry`

The terms of the data family of `lem:unit-second-entry` (`useFams`, the field `K`) are `1_S π 𝒞^T_□ 𝒦_ι 𝒞^U_□' 1_S`,
with `𝒦_ι` a term of `(QG_π^{(1)}Q^* + 𝒵)^{-1}` (the products with the chains) or a current `𝒥_κ` of `𝒯^{(1)}_κ`, and
`𝒞^T_□`, `𝒞^U_□'` depending on the quadruple through `V_q(𝐔)` only. The middle family has the property (i)
(`seProper_uK₁`, `seProper_jTerm`), and so does the data family (`seProper_useK`).
-/

open Set
open scoped Matrix.Norms.L2Operator Classical

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkLocal SFBounds BlockFormDirichlet WalkBridge PartitionUnity
  SequenceOperators CompressedInverse RetainedUnit ConcretePairing MultiscaleAverages RetainedGauge GridMaps PairConcrete

variable {N : ℕ} [NeZero N]

variable {S : SeqDom} {n : ℕ} {mw : ℕ} {hmw : mw ≤ (oldSeq S n).mM} {hC : RetainedBaseCells (oldSeq S n) mw}

variable {G : GaugeGroup N} (hG : G.LieInput) {hM : 12 ≤ (walkSeq S n mw hmw hC).L ^ (walkSeq S n mw hmw hC).mM}
  {hR : 12 * (walkSeq S n mw hmw hC).L ≤ (walkSeq S n mw hmw hC).R}
  {ΩD : Set (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT))} {hD : GridDirichlet (walkSeq S n mw hmw hC) hM hR ΩD} [Fact (S.IsWide ΩD)] {RW RX : ℕ}
  {𝔔 : DomFamily (S := walkSeq S n mw hmw hC) (hM := hM) (hR := hR) (N := N)}
  {Ok : Quad (walkSeq S n mw hmw hC) N → Prop}
  {P : USEIn (N := N) mw hmw hC hD RW RX}
  (hQ : SEProper 𝔔 Ok (walkZ hD RW) P.KQ) (hQs : SEProper 𝔔 Ok (walkZ hD RW) P.KQs)
  (hPd : SEProper 𝔔 Ok P.ωPd P.KPd) (hW : SEProper 𝔔 Ok P.ωW P.KW) (hRr : SEProper 𝔔 Ok P.ωR P.KR)
  (hDf : SEProper 𝔔 Ok P.ωDf P.KDf) (hL : SEProper 𝔔 Ok P.ωL P.KL) (hPP : SEProper 𝔔 Ok P.ωPP P.KPP)
  (hGW : SEProper 𝔔 Ok P.ωGW P.KGW) (rW : SEReads P.ωW P.KW) (rGW : SEReads P.ωGW P.KGW)
  (hRX : 32 * (walkSeq S n mw hmw hC).L ≤ RX + 9)

include hQ hQs hPd hW hRr hDf hL hPP hGW rW rGW hRX

/-- **The middle factors of the data family** have the property (i). -/
theorem seProper_useMid :
    SEProper 𝔔 Ok (Sum.elim (pbJPW (uωY mw hmw hC P) (uωZ mw hmw hC P)) (fun t => ((uωTT mw hmw hC P) t).double))
      (Sum.elim (fun (j : pbJP (uωY mw hmw hC P) (uωZ mw hmw hC P)) (Φ'' : Quad (walkSeq S n mw hmw hC) N) =>
          ((((sp S.L S.k n) ^ 2 : ℝ) : ℂ) • restrS S n (bO S n)).comp
            (((uK₁ mw hmw hC hG P) (Sum.inr j) Φ'').comp ((projD hG (walkSeq S n mw hmw hC)).comp
              (restrS S n (bO S n)))))
        (fun t Φ => jTerm mw hmw hC ((uωTT mw hmw hC P) t) ((uKTT mw hmw hC hG P) t) Φ)) := by
  refine SEProper.sumElim ?_ (seProper_jTerm mw hmw hC
    (seProper_uKTT hG hQ hQs hPd hW hRr hDf hL hPP hGW rW rGW hRX)
    (seReads_uKTT hG hQ hQs hPd hW hRr hDf hL hPP hGW rW rGW hRX))
  have h₁ := seProper_uK₁ hG hQ hQs hPd hW hRr hDf hL hPP hGW rW rGW hRX
  exact SEProper.comp_left (SEProper.comp_right (SEProper.equiv h₁ Sum.inr) _) _

/-- **The data family of `lem:unit-second-entry`** has the property (i). -/
theorem seProper_useK (Sb : Set (Fin 4 × Site (nn (hS S) S.mT S.k n))) :
    SEProper 𝔔 Ok (useFams mw hmw hC hG Sb P).ω (useFams mw hmw hC hG Sb P).K := by
  intro ι Φ Φ' hO hO' hΦ hΦ' hU hJ
  have hX : (Sum.elim (pbJPW (uωY mw hmw hC P) (uωZ mw hmw hC P)) (fun t => ((uωTT mw hmw hC P) t).double)
      ι.1.2.1.1).X ⊆ ((useFams mw hmw hC hG Sb P).ω ι).X :=
    RWalk.X_mono_cubes fun c hc => List.mem_append_right _ (List.mem_append_left _ hc)
  have hMid := seProper_useMid hG hQ hQs hPd hW hRr hDf hL hPP hGW rW rGW hRX ι.1.2.1.1 Φ Φ' hO hO'
    (seAdm_mono hX hΦ) (seAdm_mono hX hΦ') hU (hJ.mono hX)
  have hV : RetainedUnit.Vq (hS S) S.mT S.k Φ'.U n = RetainedUnit.Vq (hS S) S.mT S.k Φ.U n := by rw [hU]
  dsimp only [useFams]
  rw [hV, hMid]

end WalkFamilies
end CoreLean
