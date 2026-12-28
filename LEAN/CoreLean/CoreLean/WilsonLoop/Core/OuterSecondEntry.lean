module

public import CoreLean.WilsonLoop.Core.UncutWalks
public import CoreLean.StepActSecond
public import CoreLean.SecondEntry3

/-!
# The potentials of the outer weight depend on the second entry only

Core, `lem:component-weight`(iv): "the function depends on `(K, ψ, p)` through `𝐉` only", from `lem:second-entry`(i). The families of `Γ` and of its inverse have this property
(`seProper_stK₁`, `ActStep.seΓ`), so that the family of the form `S` of the outer field has it (`ActStep.seOuter`), and with it the potentials of the cut walks and of the uncut
walks (`ActStep.cutPot_eq_of_jAgree`, `ActStep.uncutPot_eq_of_jAgree`).
-/

@[expose] public section

open Finset
open scoped Classical Matrix Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean.WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal PartitionUnity MultiscaleAverages
  RetainedGauge RetainedUnit SequenceOperators CompressedInverse ConcretePairing RetainedSmallField GridMaps
open CoreLean.WilsonLoop CoreLean.WilsonLoop.Cubes CoreLean.WilsonLoop.CubeGrid

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

set_option hygiene false in
local notation "TT" => walkSeq S n mw hmw hC

namespace ActStep

variable {G : GaugeGroup N} {hG : G.LieInput} {rM : ℝ} {F : ActNums} {S : SeqDom} {n : ℕ} {hj : n + 1 ≤ S.k}
  {mw : ℕ} {hmw : mw ≤ (oldSeq S n).mM} {hC : RetainedBaseCells (oldSeq S n) mw} {γ CD : ℝ}
  {ΩD : Set (Tor (ellT S.L S.mT))} [Fact (S.IsWide ΩD)] (A : ActStep hG rM F hj hmw hC ΩD γ CD) (Sb : Set (Bd S n)) (hRX : 32 * S.L ≤ F.RX + 9)

include hRX

/-- **The real version of the family of `Γ_S⁻¹` is proper.** -/
theorem seI : SEProper (F.dom G γ (T := TT) n (hM := A.hM) (hR := A.hR)) (VOk G) (A.ωI Sb) (A.KI Sb) :=
  SEProper.real (Ok := VOk G) (dataConj hG _) (dataConj hG _) (QGamXT_conj G) (fun _ h => vOk_conj h)
    (seProper_stK₁ A.hD F.hme A.heM F.RW F.RX F.hRW F.hRXW hRX hG _ Sb F.ccube F.cE F.cGam F.cGam'U F.γbF F.γbU 0)

/-- **The family of the form `S` of the outer field is proper.** -/
theorem seOuter : SEProper (F.dom G γ (T := TT) n (hM := A.hM) (hR := A.hR)) (VOk G) (A.outerω Sb) (A.outerK Sb) := by
  have hΓ := A.seΓ (bStarO S n) hRX
  have hI := A.seI Sb hRX
  rintro (ι | ⟨⟨ι, ⟨ι₁, ι₂⟩, h12⟩, h1⟩) Φ Φ' hO hO' hΦ hΦ' hU hJ
  · exact congrArg (fun K => (restrBonds (A.outerSet Sb)).comp (K.comp (restrBonds (A.outerSet Sb)))) (hΓ ι Φ Φ' hO hO' hΦ hΦ' hU hJ)
  · -- the set of a composed walk contains the sets of its three parts
    have hc : ((A.outerω Sb) (Sum.inr ⟨⟨ι, ⟨ι₁, ι₂⟩, h12⟩, h1⟩)).cubes =
        (A.ωΓ (bStarO S n) ι).cubes ++ ((A.ωI Sb ι₁).cubes ++ (A.ωΓ (bStarO S n) ι₂).cubes) :=
      (prodW_cubes _ _ _).trans (congrArg (_ ++ ·) (prodW_cubes _ _ _))
    have hsub : ∀ ω' : RWalk A.hD F.RW, (∀ q ∈ ω'.cubes, q ∈ ((A.outerω Sb) (Sum.inr ⟨⟨ι, ⟨ι₁, ι₂⟩, h12⟩, h1⟩)).cubes) →
        ω'.X ⊆ ((A.outerω Sb) (Sum.inr ⟨⟨ι, ⟨ι₁, ι₂⟩, h12⟩, h1⟩)).X := fun ω' h x hx => by
      obtain ⟨q, hq, hx⟩ := Set.mem_iUnion₂.1 hx
      exact Set.mem_iUnion₂.2 ⟨q, h q hq, hx⟩
    have s1 := hsub (A.ωΓ (bStarO S n) ι) fun q hq => by rw [hc]; exact List.mem_append_left _ hq
    have s2 := hsub (A.ωI Sb ι₁) fun q hq => by rw [hc]; exact List.mem_append_right _ (List.mem_append_left _ hq)
    have s3 := hsub (A.ωΓ (bStarO S n) ι₂) fun q hq => by rw [hc]; exact List.mem_append_right _ (List.mem_append_right _ hq)
    have e1 := hΓ ι Φ Φ' hO hO' (hΦ.mono s1) (hΦ'.mono s1) hU (hJ.mono s1)
    have e2 := hI ι₁ Φ Φ' hO hO' (hΦ.mono s2) (hΦ'.mono s2) hU (hJ.mono s2)
    have e3 := hΓ ι₂ Φ Φ' hO hO' (hΦ.mono s3) (hΦ'.mono s3) hU (hJ.mono s3)
    change (-1 : ℂ) • ((restrBonds (A.outerSet Sb)).comp (A.KΓ (bStarO S n) ι Φ')).comp
        (((restrBonds (ulpS S mw hmw hC Sb)).comp ((A.KI Sb ι₁ Φ').comp (restrBonds (ulpS S mw hmw hC Sb)))).comp
          ((A.KΓ (bStarO S n) ι₂ Φ').comp (restrBonds (ulpS S mw hmw hC (bStarO S n \ Sb))))) = _
    rw [e1, e2, e3]
    rfl

variable {Sb} {κc : Type*} {comp : LBond (TT) → κc} {Yc : κc → Set (Site (SequenceAverages.N0 (TT)))} {Y : Finset A.cubes.Idx} {Φ Φ' : Quad (TT) N}

/-- The terms with the domain `Y` take the same value at two pairs which have the same configuration and the same second entry on the part of `Y` in the
zone of the walks. -/
theorem outerK_eq_of_jAgree (hO : VOk G Φ) (hO' : VOk G Φ') (hΦ : A.AdmOn Y Φ) (hΦ' : A.AdmOn Y Φ') (hU : Φ'.U = Φ.U) (hJ : JAgree (cubeSet A.cubes Y ∩ walkZone A.hD F.RW) Φ Φ')
    {ι : A.outerI Sb} (hι : (A.outerω Sb ι).dom A.cubes (S.L ^ n) = Y) : A.outerK Sb ι Φ' = A.outerK Sb ι Φ := by
  have hXY : (A.outerω Sb ι).X ⊆ cubeSet A.cubes Y := dom_X_subset (⟨ι, hι⟩ : {ι // (A.outerω Sb ι).dom A.cubes (S.L ^ n) = Y})
  exact A.seOuter Sb hRX ι Φ Φ' hO hO' (hΦ.mono hXY) (hΦ'.mono hXY) hU (hJ.mono (Set.subset_inter hXY (A.outerω Sb ι).X_sub_walkZone))

/-- **The potentials of the cut walks depend on the second entry only.** -/
theorem cutPot_eq_of_jAgree (hO : VOk G Φ) (hO' : VOk G Φ') (hΦ : A.AdmOn Y Φ) (hΦ' : A.AdmOn Y Φ') (hU : Φ'.U = Φ.U) (hJ : JAgree (cubeSet A.cubes Y ∩ walkZone A.hD F.RW) Φ Φ')
    (f : LBond (TT) → Mat) : A.cutPot Sb comp Yc Y Φ' f = A.cutPot Sb comp Yc Y Φ f := by
  refine congrArg (fun q : ℂ => -q) (sum_congr rfl fun c _ => congrArg (fun P : Mat => ntr (f c * (1 / 2 : ℂ) • P)) ?_)
  refine congrFun (tsum_congr fun ι => ?_) c
  unfold cutK
  rw [A.outerK_eq_of_jAgree hRX hO hO' hΦ hΦ' hU hJ ι.2]

/-- **The potentials of the uncut walks depend on the second entry of the pair only.** -/
theorem uncutPot_eq_of_jAgree (hO : VOk G Φ) (hO' : VOk G Φ') (hΦ : Admissible A.hD F.RW (F.dom G γ (T := TT) n (hM := A.hM) (hR := A.hR)) (A.uncutSet Sb Yc Y) Φ)
    (hΦ' : Admissible A.hD F.RW (F.dom G γ (T := TT) n (hM := A.hM) (hR := A.hR)) (A.uncutSet Sb Yc Y) Φ') (hU : Φ'.U = Φ.U) (hJ : JAgree (A.uncutSet Sb Yc Y) Φ Φ')
    (Ψ : A.outerI Sb → Quad (TT) N) (u : A.outerI Sb → Site (SequenceAverages.N0 (TT)) → (Matrix (Fin N) (Fin N) ℂ)ˣ) (f : LBond (TT) → Mat) :
    A.uncutPot Sb comp Yc Y Φ' Ψ u f = A.uncutPot Sb comp Yc Y Φ Ψ u f := by
  refine congrArg (fun q : ℂ => -q) (sum_congr rfl fun c _ => congrArg (fun P : Mat => ntr (f c * (-(1 / 2) : ℂ) • P)) ?_)
  refine tsum_congr fun ι => ?_
  by_cases hX : (A.outerω Sb ι.1).X ⊆ Yc (comp c)
  swap
  · rw [A.uncutTerm_of_not hX, A.uncutTerm_of_not hX]
  have hs := A.subset_uncutSet ι.2 hX
  unfold uncutTerm stayK
  rw [A.seOuter Sb hRX ι.1 Φ Φ' hO hO' (hΦ.mono hs) (hΦ'.mono hs) hU (hJ.mono hs)]

end ActStep

end CoreLean.WalkFamilies

end
