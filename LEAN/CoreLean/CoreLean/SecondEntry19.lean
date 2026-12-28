module

public import CoreLean.US15e2
public import CoreLean.SecondEntry16
public import CoreLean.SecondEntry18

@[expose] public section

/-! # `lem:second-entry`, SE19: the families of `lem:unit-second-entry`

The families of `lem:unit-second-entry` are formed from its input families (`USEIn`) by the constructions of
`US15e2`. If the input families have the property (i) (and those acting on sources in divergence form read them
through their `1`-forms), so do the families formed from them: `(Y + 𝒵)^{-1}` (`seProper_uKY`), the perturbed inverse
(`seProper_uKM`), the terms `𝒯_κ` and `Δ^{(2)}_κ` (`seProper_uKTm`, `seProper_uKD2`), `G𝒫^T` (`seProper_uKGP`), the
terms of `ℛ^{(1)}` (`seProper_uKR1`), the products of its chains with `G` and with `𝔰 ↦ Gf_𝔰` (`seProper_uKO`,
`seProper_uKO'`), `(QG_π^{(1)}Q^* + 𝒵)^{-1}` (`seProper_uK₁`), and the terms `𝒯^{(1)}_κ` (`seProper_uKTT`,
`seReads_uKTT`). The family `G` enters only at the reset quadruples and reads the configuration only.
-/

open Set
open scoped Matrix.Norms.L2Operator Classical

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkLocal SFBounds BlockFormDirichlet WalkBridge PartitionUnity
  SequenceOperators CompressedInverse RetainedUnit ConcretePairing MultiscaleAverages RetainedGauge GridMaps PairConcrete

variable {N : ℕ} [NeZero N]

section Triple

variable {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}
  {ΩD : Set (Tor (ellT S.L S.mT))} {hD : GridDirichlet S hM hR ΩD} [Fact (S.IsWide ΩD)] {RW : ℕ}
  {𝔔 : DomFamily (S := S) (hM := hM) (hR := hR) (N := N)} {Ok : Quad S N → Prop}
  {E₁ E₂ E₃ E₄ : Type*} [TopologicalSpace E₁] [AddCommMonoid E₁] [Module ℂ E₁] [TopologicalSpace E₂]
  [AddCommMonoid E₂] [Module ℂ E₂] [TopologicalSpace E₃] [AddCommMonoid E₃] [Module ℂ E₃] [TopologicalSpace E₄]
  [AddCommMonoid E₄] [Module ℂ E₄]

omit [NeZero N] in
/-- **The products along the linked triples of `lem:block-walks`** (`tripleWalk`). -/
theorem SEProper.triple {I₁ I₂ I₃ : Type} {ω₁ : I₁ → RWalk hD RW} {ω₂ : I₂ → RWalk hD RW} {ω₃ : I₃ → RWalk hD RW}
    {K₁ : I₁ → Quad S N → E₃ →L[ℂ] E₄} {K₂ : I₂ → Quad S N → E₂ →L[ℂ] E₃} {K₃ : I₃ → Quad S N → E₁ →L[ℂ] E₂}
    (h₁ : SEProper 𝔔 Ok ω₁ K₁) (h₂ : SEProper 𝔔 Ok ω₂ K₂) (h₃ : SEProper 𝔔 Ok ω₃ K₃) :
    SEProper 𝔔 Ok (tripleWalk ω₁ ω₂ ω₃) (fun t Φ => (K₁ t.1.1 Φ).comp ((K₂ t.1.2.1 Φ).comp (K₃ t.1.2.2 Φ))) := by
  intro t Φ Φ' hO hO' hΦ hΦ' hU hJ
  have hc := tripleWalk_cubes ω₁ ω₂ ω₃ t
  have s₁ : (ω₁ t.1.1).X ⊆ (tripleWalk ω₁ ω₂ ω₃ t).X := RWalk.X_mono_cubes fun c h => by
    rw [hc]; exact List.mem_append_left _ (List.mem_append_left _ h)
  have s₂ : (ω₂ t.1.2.1).X ⊆ (tripleWalk ω₁ ω₂ ω₃ t).X := RWalk.X_mono_cubes fun c h => by
    rw [hc]; exact List.mem_append_left _ (List.mem_append_right _ h)
  have s₃ : (ω₃ t.1.2.2).X ⊆ (tripleWalk ω₁ ω₂ ω₃ t).X := RWalk.X_mono_cubes fun c h => by
    rw [hc]; exact List.mem_append_right _ h
  dsimp only
  rw [h₁ _ Φ Φ' hO hO' (seAdm_mono s₁ hΦ) (seAdm_mono s₁ hΦ') hU (hJ.mono s₁),
    h₂ _ Φ Φ' hO hO' (seAdm_mono s₂ hΦ) (seAdm_mono s₂ hΦ') hU (hJ.mono s₂),
    h₃ _ Φ Φ' hO hO' (seAdm_mono s₃ hΦ) (seAdm_mono s₃ hΦ') hU (hJ.mono s₃)]

end Triple

variable {S : SeqDom} {n : ℕ} {mw : ℕ} {hmw : mw ≤ (oldSeq S n).mM} {hC : RetainedBaseCells (oldSeq S n) mw}

local notation "T" => walkSeq S n mw hmw hC
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

variable {G : GaugeGroup N} (hG : G.LieInput) {hM : 12 ≤ (walkSeq S n mw hmw hC).L ^ (walkSeq S n mw hmw hC).mM} {hR : 12 * (walkSeq S n mw hmw hC).L ≤ (walkSeq S n mw hmw hC).R}
  {ΩD : Set (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT))} {hD : GridDirichlet (walkSeq S n mw hmw hC) hM hR ΩD} [Fact (S.IsWide ΩD)] {RW RX : ℕ}
  {𝔔 : DomFamily (S := walkSeq S n mw hmw hC) (hM := hM) (hR := hR) (N := N)} {Ok : Quad (walkSeq S n mw hmw hC) N → Prop}
  {P : USEIn (N := N) mw hmw hC hD RW RX}
  (hQ : SEProper 𝔔 Ok (walkZ hD RW) P.KQ) (hQs : SEProper 𝔔 Ok (walkZ hD RW) P.KQs)
  (hPd : SEProper 𝔔 Ok P.ωPd P.KPd) (hW : SEProper 𝔔 Ok P.ωW P.KW) (hRr : SEProper 𝔔 Ok P.ωR P.KR)
  (hDf : SEProper 𝔔 Ok P.ωDf P.KDf) (hL : SEProper 𝔔 Ok P.ωL P.KL) (hPP : SEProper 𝔔 Ok P.ωPP P.KPP)
  (hGW : SEProper 𝔔 Ok P.ωGW P.KGW) (rW : SEReads P.ωW P.KW) (rGW : SEReads P.ωGW P.KGW)
  (hRX : 32 * (walkSeq S n mw hmw hC).L ≤ RX + 9)

omit [NeZero N] in
lemma uonly_uKGr : UOnly' (uKGr mw hmw hC P) := UOnly'.of_reset fun _ _ => rfl

include hQ hQs hPd hW hRr hDf hL hPP hGW rW rGW hRX

theorem seProper_uKY  :
    SEProper 𝔔 Ok (uωY mw hmw hC P) (uKY mw hmw hC hG P) :=
  seProper_biPK hG P.hRXW P.γb hRX (SEProper.triple hQ (SEProper.of_U _ _ uonly_uKGr) hQs)

theorem seProper_uKM  :
    SEProper 𝔔 Ok (uωM mw hmw hC P) (uKM mw hmw hC hG P) :=
  SEProper.pbK (seProper_uKY hG hQ hQs hPd hW hRr hDf hL hPP hGW rW rGW hRX) (SEProper.trip3 hQ hPd hQs)

theorem seProper_uKTm  :
    SEProper 𝔔 Ok (uωTm mw hmw hC P) (uKTm mw hmw hC hG P) :=
  SEProper.trip3 (seProper_uKM hG hQ hQs hPd hW hRr hDf hL hPP hGW rW rGW hRX) hQ hW

theorem seReads_uKTm  :
    SEReads (uωTm mw hmw hC P) (uKTm mw hmw hC hG P) :=
  SEReads.trip3 _ _ rW

theorem seProper_uKD2  :
    SEProper 𝔔 Ok (uωD2 mw hmw hC P) (uKD2 mw hmw hC hG P) :=
  seProper_deltaTerm (seProper_uKTm hG hQ hQs hPd hW hRr hDf hL hPP hGW rW rGW hRX) (seReads_uKTm hG hQ hQs hPd hW hRr hDf hL hPP hGW rW rGW hRX)

theorem seProper_uKGP  :
    SEProper 𝔔 Ok (uωGP mw hmw hC P) (uKGP mw hmw hC hG P) := by
  refine (SEProper.of_U _ _ uonly_uKGr).sumElim (SEProper.neg (SEProper.prodK hGW ?_))
  refine (SEProper.of_U _ _ (by uonly2)).sumElim (SEProper.neg ?_)
  exact SEProper.prodK (SEProper.of_U _ _ (UOnly'.of_reset fun _ _ => rfl))
    (SEProper.prodK hPP (SEProper.prodK (SEProper.of_U _ _ (UOnly'.of_reset fun _ _ => rfl))
      (SEProper.of_U _ _ (by uonly2))))

omit hG in
theorem seProper_uKPc  :
    SEProper 𝔔 Ok (uωPc mw hmw hC P) (uKPc mw hmw hC P) :=
  (SEProper.of_U _ _ (UOnly'.of_reset fun _ _ => rfl)).sumElim (SEProper.neg (SEProper.prodK hDf hL))

theorem seProper_uKR1  :
    SEProper 𝔔 Ok (uωR1 mw hmw hC P) (uKR1 mw hmw hC hG P) :=
  hRr.sumElim (SEProper.prodK (SEProper.prodK (seProper_uKGP hG hQ hQs hPd hW hRr hDf hL hPP hGW rW rGW hRX) (seProper_uKD2 hG hQ hQs hPd hW hRr hDf hL hPP hGW rW rGW hRX))
    (seProper_uKPc hQ hQs hPd hW hRr hDf hL hPP hGW rW rGW hRX))

theorem seProper_uKO  :
    SEProper 𝔔 Ok (uωO mw hmw hC P) (uKO mw hmw hC hG P) :=
  SEProper.prodK (SEProper.serK (seProper_uKR1 hG hQ hQs hPd hW hRr hDf hL hPP hGW rW rGW hRX)) (SEProper.of_U _ _ uonly_uKGr)

theorem seProper_uKO'  :
    SEProper 𝔔 Ok (uωO' mw hmw hC P) (uKO' mw hmw hC hG P) :=
  SEProper.prodK (SEProper.serK (seProper_uKR1 hG hQ hQs hPd hW hRr hDf hL hPP hGW rW rGW hRX)) hGW

theorem seReads_uKO'  :
    SEReads (uωO' mw hmw hC P) (uKO' mw hmw hC hG P) :=
  SEReads.prodK _ rGW

theorem seProper_uKZ  :
    SEProper 𝔔 Ok (uωZ mw hmw hC P) (uKZ mw hmw hC hG P) :=
  SEProper.prodK hQ (SEProper.prodK (seProper_uKO hG hQ hQs hPd hW hRr hDf hL hPP hGW rW rGW hRX) hQs)

theorem seProper_uK₁  :
    SEProper 𝔔 Ok (uω₁ mw hmw hC P) (uK₁ mw hmw hC hG P) :=
  SEProper.pbK (seProper_uKY hG hQ hQs hPd hW hRr hDf hL hPP hGW rW rGW hRX) (seProper_uKZ hG hQ hQs hPd hW hRr hDf hL hPP hGW rW rGW hRX)

theorem seProper_uKTT  :
    SEProper 𝔔 Ok (uωTT mw hmw hC P) (uKTT mw hmw hC hG P) :=
  SEProper.trip3 (seProper_uK₁ hG hQ hQs hPd hW hRr hDf hL hPP hGW rW rGW hRX) hQ (hGW.sumElim (seProper_uKO' hG hQ hQs hPd hW hRr hDf hL hPP hGW rW rGW hRX))

theorem seReads_uKTT  :
    SEReads (uωTT mw hmw hC P) (uKTT mw hmw hC hG P) :=
  SEReads.trip3 _ _ (rGW.sumElim (seReads_uKO' hG hQ hQs hPd hW hRr hDf hL hPP hGW rW rGW hRX))

end WalkFamilies
end CoreLean
