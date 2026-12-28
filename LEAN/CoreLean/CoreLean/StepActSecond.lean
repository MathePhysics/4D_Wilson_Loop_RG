/-
`thm:fluctuation-integral`(ii) of BALABAN_CORE.tex, "The function of the pair", first part: the families of the operators of
the activities have the property (i) of `lem:second-entry`.

* `seProper_stKF`, `seProper_stFU`, `seProper_stK₁`, `seProper_stKT`, `seProper_stKL`: the families of the unit lattice on the walk sequence
  of a step are proper;
* `ActStep.seΓ`, `ActStep.seT`: so are the real versions of the families of `Γ_S` and `Γ_S^{-1/2}`.
-/
module

public import CoreLean.SecondEntry21
public import CoreLean.SecondEntry22
public import CoreLean.SecondEntry20
public import CoreLean.SecondEntry23
public import CoreLean.StepActOps

@[expose] public section

open Set MeasureTheory
open scoped Matrix.Norms.L2Operator Classical

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal PartitionUnity MultiscaleAverages
  RetainedGauge RetainedUnit SequenceOperators CompressedInverse ConcretePairing RetainedSmallField
  GridMaps SFBounds BlockFormDirichlet

variable {N : ℕ} [NeZero N]

section UIP

variable {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R} {G : GaugeGroup N} (hG : G.LieInput)
  {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD) [Fact (S.IsWide ΩD)] {RW : ℕ}

/-- **The family of the parametrix of a family which reads the configuration only** reads the configuration only, on local
domains which do so. -/
theorem uonly_uipK {𝔔' : DomFamily (S := S) (hM := hM) (hR := hR) (N := N)}
    (h𝔔 : ∀ q r (Φ Φ' : Quad S N), Φ.U = Φ'.U → (Φ ∈ 𝔔' q r ↔ Φ' ∈ 𝔔' q r)) {I : Type}
    {K : I → Quad S N → (LBond S → Matrix (Fin N) (Fin N) ℂ) →L[ℂ] (LBond S → Matrix (Fin N) (Fin N) ℂ)}
    (hK : UOnly' K) (ω : I → RWalk hD RW) (KΓ : ℕ) (Sbs : Set (LBond S)) (x : ℝ) :
    UOnly' (uipK hG hD 𝔔' K ω KΓ Sbs x) := by
  intro w Φ Φ' hU
  have eK : ∀ ι, K ι Φ' = K ι Φ := fun ι => hK ι Φ Φ' hU
  have hF : ∀ sq, FAU hG hD K ω KΓ Sbs (SsqU hD) x sq Φ' = FAU hG hD K ω KΓ Sbs (SsqU hD) x sq Φ := fun sq => by
    unfold FAU
    rw [tsum_congr fun ι : {ι | (ω ι).X ⊆ enl sq KΓ} => eK ι.1]
  have eG : ∀ sq, gamU (hD := hD) (RW := RW) 𝔔' RW (SsqU hD) (FAU hG hD K ω KΓ Sbs (SsqU hD) x) sq Φ' =
      gamU (hD := hD) (RW := RW) 𝔔' RW (SsqU hD) (FAU hG hD K ω KΓ Sbs (SsqU hD) x) sq Φ := fun sq => by
    unfold gamU
    rw [hF sq]
    exact ite_congr (propext (forall_congr' fun q => forall_congr' fun r => forall_congr' fun _ => forall_congr' fun _ =>
      forall_congr' fun _ => h𝔔 q r Φ' Φ hU)) (fun _ => rfl) fun _ => rfl
  have eA : ∀ ι, termA hG hD K Sbs ι Φ' = termA hG hD K Sbs ι Φ := by
    rintro (ι | q)
    · simp only [termA, Sum.elim_inl, eK]
    · rfl
  have key := foldr_comp_congr (f := fun k : ErrIdx (Sum.elim ω (walkZ hD RW))
      (fun sq => {ι | (Sum.elim ω (walkZ hD RW) ι).X ⊆ enl sq KΓ}) RW =>
        (errOp (termA hG hD K Sbs k.1.1 Φ') (fun c => hWDir S hM hR hD k.1.2.1.1 (cm c)) (SsqU hD k.1.2.1.1) k.1.2.2).comp
          ((gamU (hD := hD) (RW := RW) 𝔔' RW (SsqU hD) (FAU hG hD K ω KΓ Sbs (SsqU hD) x) k.1.2.1.1 Φ').comp
            (hMul (fun c => hWDir S hM hR hD k.1.2.1.1 (cm c)))))
      (g := fun k => (errOp (termA hG hD K Sbs k.1.1 Φ) (fun c => hWDir S hM hR hD k.1.2.1.1 (cm c)) (SsqU hD k.1.2.1.1)
          k.1.2.2).comp
          ((gamU (hD := hD) (RW := RW) 𝔔' RW (SsqU hD) (FAU hG hD K ω KΓ Sbs (SsqU hD) x) k.1.2.1.1 Φ).comp
            (hMul (fun c => hWDir S hM hR hD k.1.2.1.1 (cm c))))) w.1.2 fun k _ => by rw [eA, eG]
  dsimp only [uipK]
  rw [eG, key]

end UIP

section Fam

variable {S : SeqDom} {n mw : ℕ} {hmw : mw ≤ (oldSeq S n).mM} {hC : RetainedBaseCells (oldSeq S n) mw}

set_option hygiene false in
local notation "WT" => walkSeq S n mw hmw hC

variable {hM : 12 ≤ (WT).L ^ (WT).mM} {hR : 12 * (WT).L ≤ (WT).R}
  {ΩD : Set (Tor (ellT (WT).L (WT).mT))} (hD : GridDirichlet (WT) hM hR ΩD) [Fact (S.IsWide ΩD)] {e m' : ℕ} (hme : m' + 1 ≤ e)
  (heM : e + 1 ≤ (WT).mM) (RW RX : ℕ) (hRW2 : 2 ≤ RW) (hRXW : RX ≤ RW) (hRX : 32 * (WT).L ≤ RX + 9)
  {G : GaugeGroup N} (hG : G.LieInput) (𝔔 : DomFamily (S := WT) (hM := hM) (hR := hR) (N := N))
  (Sb : Set (Fin 4 × Site (nn (hS S) S.mT S.k n)))

/-- The family of `Y` reads the configuration only. -/
theorem uonly_ulvKY : UOnly' (ulvKY hG hD hme heM RW hRW2) := by
  intro t Φ Φ' hU
  have h1 : uaKQ (N := N) hD t.1.1 Φ' = uaKQ hD t.1.1 Φ := by dsimp only [uaKQ]; rw [hU]
  have h2 := uonly_gwsK hme heM hD G hG 2 two_le_two_nat t.1.2.1 Φ.reset Φ'.reset hU
  have h3 : uaKQs (N := N) hD t.1.2.2 Φ' = uaKQs hD t.1.2.2 Φ := by dsimp only [uaKQs]; rw [hU]
  dsimp only [ulvKY]
  rw [h1, h2, h3]

/-- The family of `Γ_S(𝐔, 0)` reads the configuration only. -/
theorem uonly_stKF (γbF : ℝ) : UOnly' (stKF hG hD hme heM RW RX hRW2 hRXW γbF Sb) := by
  intro ι Φ Φ' hU
  have hV : RetainedUnit.Vq (hS S) S.mT S.k Φ'.U n = RetainedUnit.Vq (hS S) S.mT S.k Φ.U n := by rw [hU]
  have hM' : ufwKM hG hD hRXW γbF (ulvωY hD RW hRW2) (ulvKY hG hD hme heM RW hRW2) ι.1.2.1.1 Φ' =
      ufwKM hG hD hRXW γbF (ulvωY hD RW hRW2) (ulvKY hG hD hme heM RW hRW2) ι.1.2.1.1 Φ := by
    rcases ι.1.2.1.1 with w | q
    · have h := uonly_biPK hG hRXW γbF (ωY := ulvωY hD RW hRW2) (uonly_ulvKY hD hme heM RW hRW2 hG) w Φ Φ' hU
      exact congrArg (fun T : (LBond (WT) → Matrix (Fin N) (Fin N) ℂ) →L[ℂ] (LBond (WT) → Matrix (Fin N) (Fin N) ℂ) =>
        (((((sp S.L S.k n) ^ 2 : ℝ) : ℂ) • restrS S n (bO S n) :
          (LBond (WT) → Matrix (Fin N) (Fin N) ℂ) →L[ℂ] (LBond (WT) → Matrix (Fin N) (Fin N) ℂ))).comp
            (T.comp ((projD hG (WT)).comp (restrS S n (bO S n))))) h
    · exact congrArg (fun V => (hMul (hsq hD q.1)).comp (ghat S n V - restrS S n (bO S n))) hV
  dsimp only [stKF, ufwK]
  rw [hV, hM']

include hRX

/-- The family of `Γ_S(𝐔, 0)` is proper. -/
theorem seProper_stKF (γbF : ℝ) :
    SEProper 𝔔 (VOk G) (stωF hD RW RX hRW2 hRXW) (stKF hG hD hme heM RW RX hRW2 hRXW γbF Sb) := by
  exact seProper_ufwK hG hRXW γbF hRX (SEProper.of_U _ _ (uonly_ulvKY hD hme heM RW hRW2 hG)) Sb

/-- The family of `Γ_S(𝐔, 𝐉) - Γ_S(𝐔, 0)` is proper. -/
theorem seProper_stFU (γbU : ℝ) :
    SEProper 𝔔 (VOk G) (stFU hG hD hme heM RW RX hRW2 hRXW γbU Sb).ω (stFU hG hD hme heM RW RX hRW2 hRXW γbU Sb).K := by
  refine seProper_useK hG (P := useAtIn mw hmw hC hG hD hme heM RW RX hRW2 hRXW γbU)
    (SEProper.of_U _ _ fun _ _ _ hU => ?_) (SEProper.of_U _ _ fun _ _ _ hU => ?_)
    (seProper_mwKPd hD hme heM G hG hRW2 𝔔) (seProper_mwKW hD hme heM G hG hRW2 𝔔)
    (seProper_lwR hme heM hG 𝔔 hRW2) (SEProper.of_U _ _ fun _ _ _ hU => ?_) (SEProper.of_U _ _ (uonly_vwTLK hD hme heM hG RW hRW2))
    (SEProper.of_U _ _ ?_) (SEProper.of_U _ _ (uonly_dwTK hme heM hD G hG RW hRW2))
    (seReads_mwKW hD hme heM G hG hRW2) (seReads_dwTK hme heM hG hRW2) hRX Sb
  · dsimp only [useAtIn, uaKQ]; rw [hU]
  · dsimp only [useAtIn, uaKQs]; rw [hU]
  · dsimp only [useAtIn, uaKD]; rw [hU]
  · have h1 := uonly_supKG (N := N) hD hme heM
    show UOnly' (uaKPP hG hD hme heM RW hRW2)
    uonly2

/-- The family of `(x + Γ_S(𝐔, 0))^{-1}` reads the configuration only. -/
theorem uonly_stK₀ (ccube cE cGam cGam'U γbF x : ℝ) :
    UOnly' (stK₀ hG hD hme heM RW RX hRW2 hRXW ccube cE cGam cGam'U γbF Sb x) := by
  intro w Φ Φ' hU
  have h := uonly_uipK hG hD (𝔔' := QGam' (hM := hM) (hR := hR) (N := N) G ccube cE RX cGam RW n cGam'U)
    (fun q r Φ₁ Φ₂ h => ?_) (uonly_stKF hD hme heM RW RX hRW2 hRXW hG Sb γbF) (stωF hD RW RX hRW2 hRXW) (RW - 20 * (WT).L)
    {c : LBond (WT) | c ∈ sBondSet S n Sb} x w Φ Φ' hU
  · dsimp only [stK₀, uipKR]
    rw [h]
  · unfold QGam'
    split_ifs
    · unfold QSmall; simp only [Set.mem_ofPred_eq, h]
    · exact qGam_U ccube cE RX cGam q r Φ₁ Φ₂ h

/-- The family of `(x + Γ_S(𝐔, 𝐉))^{-1}` is proper. -/
theorem seProper_stK₁ (ccube cE cGam cGam'U γbF γbU x : ℝ) :
    SEProper 𝔔 (VOk G) (stω₁ hG hD hme heM RW RX hRW2 hRXW γbU Sb)
      (stK₁ hG hD hme heM RW RX hRW2 hRXW ccube cE cGam cGam'U γbF γbU Sb x) := by
  have h₀ : SEProper 𝔔 (VOk G) (stω₀ hD RW RX hRW2 hRXW)
      (stK₀ hG hD hme heM RW RX hRW2 hRXW ccube cE cGam cGam'U γbF Sb x) :=
    SEProper.of_U _ _ (uonly_stK₀ hD hme heM RW RX hRW2 hRXW hRX hG Sb ccube cE cGam cGam'U γbF x)
  exact h₀.sumElim (SEProper.prodK h₀ (SEProper.serK (SEProper.prodK
    (SEProper.neg (seProper_stFU hD hme heM RW RX hRW2 hRXW hRX hG 𝔔 Sb γbU)) h₀)))

/-- The family of `Γ_S(𝐔, 𝐉)^{-1/2}` is proper. -/
theorem seProper_stKT (ccube cE cGam cGam'U γbF γbU γr : ℝ) :
    SEProper 𝔔 (VOk G) (stωT hG hD hme heM RW RX hRW2 hRXW γbU Sb)
      (stKT hG hD hme heM RW RX hRW2 hRXW ccube cE cGam cGam'U γbF γbU γr Sb) :=
  seProper_sqrtFam (S := WT) (sBondSet S n Sb) γr (ω := stωF hD RW RX hRW2 hRXW)
    (Γf := stKF hG hD hme heM RW RX hRW2 hRXW γbF Sb) (ν := (stFU hG hD hme heM RW RX hRW2 hRXW γbU Sb).ω)
    (Γ'f := (stFU hG hD hme heM RW RX hRW2 hRXW γbU Sb).K) (ω₁ := stω₁ hG hD hme heM RW RX hRW2 hRXW γbU Sb)
    (K₁ := fun x => stK₁ hG hD hme heM RW RX hRW2 hRXW ccube cE cGam cGam'U γbF γbU Sb x) (seProper_stKF hD hme heM RW RX hRW2 hRXW hRX hG 𝔔 Sb γbF)
    (seProper_stFU hD hme heM RW RX hRW2 hRXW hRX hG 𝔔 Sb γbU)
    (seProper_stK₁ hD hme heM RW RX hRW2 hRXW hRX hG 𝔔 Sb ccube cE cGam cGam'U γbF γbU)

/-- The family of `log(Γ_S(𝐔, 𝐉)/γ_r)` is proper. -/
theorem seProper_stKL (ccube cE cGam cGam'U γbF γbU γr : ℝ) :
    SEProper 𝔔 (VOk G) (stωL hG hD hme heM RW RX hRW2 hRXW γbU Sb)
      (stKL hG hD hme heM RW RX hRW2 hRXW ccube cE cGam cGam'U γbF γbU γr Sb) :=
  seProper_logFam (S := WT) (sBondSet S n Sb) γr (ω := stωF hD RW RX hRW2 hRXW)
    (Γf := stKF hG hD hme heM RW RX hRW2 hRXW γbF Sb) (ν := (stFU hG hD hme heM RW RX hRW2 hRXW γbU Sb).ω)
    (Γ'f := (stFU hG hD hme heM RW RX hRW2 hRXW γbU Sb).K) (ω₁ := stω₁ hG hD hme heM RW RX hRW2 hRXW γbU Sb)
    (K₁ := fun x => stK₁ hG hD hme heM RW RX hRW2 hRXW ccube cE cGam cGam'U γbF γbU Sb x) (seProper_stKF hD hme heM RW RX hRW2 hRXW hRX hG 𝔔 Sb γbF)
    (seProper_stFU hD hme heM RW RX hRW2 hRXW hRX hG 𝔔 Sb γbU)
    (seProper_stK₁ hD hme heM RW RX hRW2 hRXW hRX hG 𝔔 Sb ccube cE cGam cGam'U γbF γbU)

end Fam

namespace ActStep

set_option hygiene false in
local notation "TT" => walkSeq S n mw hmw hC

variable {G : GaugeGroup N} {hG : G.LieInput} {rM : ℝ} {F : ActNums} {S : SeqDom} {n : ℕ} {hj : n + 1 ≤ S.k}
  {mw : ℕ} {hmw : mw ≤ (oldSeq S n).mM} {hC : RetainedBaseCells (oldSeq S n) mw} {γ CD : ℝ}
  {ΩD : Set (Tor (ellT S.L S.mT))} [Fact (S.IsWide ΩD)] (A : ActStep hG rM F hj hmw hC ΩD γ CD) (Sb : Set (Fin 4 × Site (nn (hS S) S.mT S.k n)))
  (hRX : 32 * S.L ≤ F.RX + 9)

include hRX

/-- **The real version of the family of `Γ_S` is proper.** -/
theorem seΓ : SEProper (F.dom G γ (T := TT) n (hM := A.hM) (hR := A.hR)) (VOk G) (A.ωΓ Sb) (A.KΓ Sb) :=
  SEProper.real (Ok := VOk G) (dataConj hG _) (dataConj hG _) (QGamXT_conj G) (fun _ h => vOk_conj h)
    ((seProper_stKF A.hD F.hme A.heM F.RW F.RX F.hRW F.hRXW hRX hG _ Sb F.γbF).sumElim
      (seProper_stFU A.hD F.hme A.heM F.RW F.RX F.hRW F.hRXW hRX hG _ Sb F.γbU))

/-- **The real version of the family of `Γ_S^{-1/2}` is proper.** -/
theorem seT : SEProper (F.dom G γ (T := TT) n (hM := A.hM) (hR := A.hR)) (VOk G) (A.ωT Sb) (A.KT Sb) :=
  SEProper.real (Ok := VOk G) (dataConj hG _) (dataConj hG _) (QGamXT_conj G) (fun _ h => vOk_conj h)
    (seProper_stKT A.hD F.hme A.heM F.RW F.RX F.hRW F.hRXW hRX hG _ Sb F.ccube F.cE F.cGam F.cGam'U F.γbF F.γbU F.γr)

end ActStep

end WalkFamilies
end CoreLean
