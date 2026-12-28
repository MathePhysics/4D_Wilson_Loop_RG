module

public import CoreLean.WilsonLoop.Core.WeightChangePotentials

@[expose] public section

/-!
# The potentials of the weights and of the tails as forms in the outer field

Core, `lem:component-weight`, `lem:change-terms`(iv), and `thm:step-density`(iii): at a given pair the potentials `𝐍^c(Y; A)`, `𝐍^u(Y; q, A)`, `𝐖(Y; q, A', δ)`, and `𝐍^t(Y; A)` are forms of the degree
two in the outer field, whose kernels do not contain it. They are therefore holomorphic along every holomorphic family of outer fields, without a bound on the fields.

* `analyticAt_of_isLinearMap`: a linear function of the fields is holomorphic along holomorphic families.
* `ActStep.cutPot_field_analyticAt`, `ActStep.uncutPot_field_analyticAt`, `ActStep.changePot_field_analyticAt`, `ActStep.tailOuterPot_field_analyticAt`: the four potentials.
-/

open Finset
open scoped Classical Matrix Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean.WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal PartitionUnity MultiscaleAverages
  RetainedGauge RetainedUnit SequenceOperators CompressedInverse ConcretePairing RetainedSmallField
open CoreLean.WilsonLoop CoreLean.WilsonLoop.Cubes CoreLean.WilsonLoop.CubeGrid

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

set_option hygiene false in
local notation "TT" => walkSeq S n mw hmw hC

/-- **A linear function of the fields is holomorphic along holomorphic families** of fields. -/
theorem analyticAt_of_isLinearMap {S : SeqDom} {Pr : Type*} [NormedAddCommGroup Pr] [NormedSpace ℂ Pr] {T : (LBond S → Mat) → Mat}
    (hT : ∀ (a : ℂ) (f f' : LBond S → Mat), T (a • f + f') = a • T f + T f') {f : Pr → LBond S → Mat} {l₀ : Pr} (hf : AnalyticAt ℂ f l₀) :
    AnalyticAt ℂ (fun l => T (f l)) l₀ := by
  have h0 : T 0 = 0 := by
    have h := hT (-1) 0 0
    rwa [smul_zero, zero_add, neg_one_smul, neg_add_cancel] at h
  have hadd : ∀ f f', T (f + f') = T f + T f' := fun f f' => by
    have h := hT 1 f f'
    rwa [one_smul, one_smul] at h
  have hsmul : ∀ (a : ℂ) f, T (a • f) = a • T f := fun a f => by
    have h := hT a f 0
    rwa [add_zero, h0, add_zero] at h
  exact ((LinearMap.toContinuousLinearMap (⟨⟨T, hadd⟩, hsmul⟩ : (LBond S → Mat) →ₗ[ℂ] Mat)).analyticAt (f l₀)).comp hf

namespace ActStep

variable {G : GaugeGroup N} {hG : G.LieInput} {rM : ℝ} {F : ActNums} {S : SeqDom} {n : ℕ} {hj : n + 1 ≤ S.k}
  {mw : ℕ} {hmw : mw ≤ (oldSeq S n).mM} {hC : RetainedBaseCells (oldSeq S n) mw} {γ CD : ℝ}
  {ΩD : Set (Tor (ellT S.L S.mT))} [Fact (S.IsWide ΩD)] (A : ActStep hG rM F hj hmw hC ΩD γ CD) {Sb : Set (Bd S n)} {κc : Type*} {comp : LBond (TT) → κc}
  {Yc : κc → Set (Site (SequenceAverages.N0 (TT)))} {Y : Finset A.cubes.Idx} {Φ : Quad (TT) N} {Ψ : A.outerI Sb → Quad (TT) N}
  {u : A.outerI Sb → Site (SequenceAverages.N0 (TT)) → (Matrix (Fin N) (Fin N) ℂ)ˣ} {ε η : ℝ}
  {Pr : Type*} [NormedAddCommGroup Pr] [NormedSpace ℂ Pr] {f δ : Pr → LBond (TT) → Matrix (Fin N) (Fin N) ℂ} {l₀ : Pr}
  (hγr : 0 ≤ F.γr) (hSb : Sb ⊆ bStarO S n)

include hγr hSb

/-- The potentials of the cut walks are holomorphic in the outer field. -/
theorem cutPot_field_analyticAt (hΦ : A.AdmOn Y Φ) (hf : AnalyticAt ℂ f l₀) : AnalyticAt ℂ (fun l => A.cutPot Sb comp Yc Y Φ (f l)) l₀ := by
  have hδ : 0 < F.δI / 2 / 2 := by linarith only [F.δI_pos]
  refine linPair_analyticAt (P := fun l => A.cutData Sb comp Yc Φ (f l)) (fun c => (analyticAt_pi_iff.1 hf) c) fun c => ?_
  obtain ⟨b, hb⟩ := A.cut_family comp Yc hγr hSb (comp c)
  exact AnalyticAt.fun_const_smul (analyticAt_of_isLinearMap (T := fun f => walkPot A.cubes (S.L ^ n) (A.outerω Sb) (A.cutK Sb comp Yc (comp c)) Y Φ f c)
    (fun a f f' => congrFun (walkPot_add_smul hb A.hRM A.hsep hδ hΦ a f f') c) hf)

/-- The potentials of the outer field alone, with the tails, are holomorphic in the outer field. -/
theorem tailOuterPot_field_analyticAt {r : ℝ} (hΦ : A.AdmOn Y Φ) (hf : AnalyticAt ℂ f l₀) : AnalyticAt ℂ (fun l => A.tailOuterPot Sb r Y Φ (f l)) l₀ := by
  obtain ⟨b, hb⟩ := A.gammaTail_family (r := r) hγr hSb
  obtain ⟨b', hb'⟩ := A.head_family (r := r) hγr hSb
  exact quadPair_analyticAt
    (fun Y' hY' c => analyticAt_of_isLinearMap (T := fun f => walkPot A.cubes (S.L ^ n) (A.meanω Sb) (A.headK Sb r) Y' Φ f c)
      (fun a f f' => congrFun (walkPot_add_smul hb' A.hRM A.hsep (by linarith only [F.δI_pos]) (hΦ.mono (A.cubeSet_mono hY')) a f f') c) hf)
    fun Y' hY' c => analyticAt_of_isLinearMap (T := fun f => walkPot A.cubes (S.L ^ n) (A.gammaTailω Sb) (A.gammaTailK Sb r) Y' Φ f c)
      (fun a f f' => congrFun (walkPot_add_smul hb A.hRM A.hsep (by linarith only [F.δI_pos]) (hΦ.mono (A.cubeSet_mono hY')) a f f') c) hf

omit hγr hSb in
/-- The term of an uncut walk is linear in the outer field. -/
theorem uncutTerm_add_smul (X : κc) (ι : A.outerI Sb) (Φ Ψ : Quad (TT) N) (u : Site (SequenceAverages.N0 (TT)) → (Matrix (Fin N) (Fin N) ℂ)ˣ) (a : ℂ) (f f' : LBond (TT) → Mat)
    (c : LBond (TT)) : A.uncutTerm Sb comp Yc X ι Φ Ψ u (a • f + f') c = a • A.uncutTerm Sb comp Yc X ι Φ Ψ u f c + A.uncutTerm Sb comp Yc X ι Φ Ψ u f' c := by
  have hAd : ∀ (W : (Matrix (Fin N) (Fin N) ℂ)ˣ) (X X' : Mat), Ad W (a • X + X') = a • Ad W X + Ad W X' := fun W X X' => by
    unfold Ad
    rw [mul_add, add_mul, mul_smul_comm, smul_mul_assoc]
  have h1 : (fun c' => Ad (u (cm c'))⁻¹ ((a • f + f') c')) = a • (fun c' => Ad (u (cm c'))⁻¹ (f c')) + fun c' => Ad (u (cm c'))⁻¹ (f' c') := funext fun c' => hAd _ (f c') (f' c')
  unfold uncutTerm
  rw [h1, map_add, map_smul, map_add, map_smul]
  refine (congrArg (· - (a • A.stayK Sb comp Yc X ι Φ f + A.stayK Sb comp Yc X ι Φ f') c) (hAd (u (cm c)) _ _)).trans ?_
  change _ - (a • A.stayK Sb comp Yc X ι Φ f c + A.stayK Sb comp Yc X ι Φ f' c) = _
  rw [smul_sub]
  abel

/-- The data of the uncut walks are linear in the outer field. -/
theorem uncutData_add_smul (hcx : G.carrier ≤ G.complexified) (hε : 0 ≤ ε) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (h : A.IsUncut Sb Yc Y Φ Ψ u ε η) (a : ℂ) (f f' : LBond (TT) → Mat)
    (c : LBond (TT)) : A.uncutData Sb comp Yc Φ Ψ u (a • f + f') Y c = a • A.uncutData Sb comp Yc Φ Ψ u f Y c + A.uncutData Sb comp Yc Φ Ψ u f' Y c := by
  obtain ⟨b, hb⟩ := A.outer_family hγr hSb
  have k := ((A.uncut_hasSum (comp := comp) hb hcx hε hη0 hη1 h (comp c) f c).hasSum.const_smul a).add (A.uncut_hasSum (comp := comp) hb hcx hε hη0 hη1 h (comp c) f' c).hasSum
  unfold uncutData
  rw [(k.congr_fun fun ι => A.uncutTerm_add_smul (comp c) ι.1 Φ (Ψ ι.1) (u ι.1) a f f' c).tsum_eq, smul_add, smul_comm]

/-- The potentials of the uncut walks are holomorphic in the outer field. -/
theorem uncutPot_field_analyticAt (hcx : G.carrier ≤ G.complexified) (hε : 0 ≤ ε) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (h : A.IsUncut Sb Yc Y Φ Ψ u ε η) (hf : AnalyticAt ℂ f l₀) :
    AnalyticAt ℂ (fun l => A.uncutPot Sb comp Yc Y Φ Ψ u (f l)) l₀ :=
  linPair_analyticAt (P := fun l => A.uncutData Sb comp Yc Φ Ψ u (f l)) (fun c => (analyticAt_pi_iff.1 hf) c) fun c =>
    analyticAt_of_isLinearMap (T := fun f => A.uncutData Sb comp Yc Φ Ψ u f Y c) (fun a f f' => A.uncutData_add_smul hγr hSb hcx hε hη0 hη1 h a f f' c) hf

/-- The potentials of the change of the weights are holomorphic in the outer variable and in the change of the field. -/
theorem changePot_field_analyticAt (hcx : G.carrier ≤ G.complexified) (hε : 0 ≤ ε) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (hΦ : A.AdmOn Y Φ) (h : A.IsUncut Sb Yc Y Φ Ψ u ε η)
    (hf : AnalyticAt ℂ f l₀) (hδ : AnalyticAt ℂ δ l₀) : AnalyticAt ℂ (fun l => A.changePot Sb comp Yc Y Ψ u (f l) (δ l)) l₀ := by
  obtain ⟨b, hb⟩ := A.outer_family hγr hSb
  have key : ∀ {g : Pr → LBond (TT) → Matrix (Fin N) (Fin N) ℂ}, AnalyticAt ℂ g l₀ → ∀ c, AnalyticAt ℂ (fun l => A.weightData Sb comp Yc Ψ u (g l) Y c) l₀ := fun {g} hg c => by
    refine analyticAt_of_isLinearMap (T := fun f => A.weightData Sb comp Yc Ψ u f Y c) (fun a f f' => ?_) hg
    have k1 := congrFun (walkPot_add_smul (g := A.cubes) (ρ := S.L ^ n) (A.stay_isWalkFamily (comp := comp) (Yc := Yc) hb (comp c)) A.hRM A.hsep (by linarith only [F.δI_pos]) hΦ a f f') c
    have k2 := A.uncutData_add_smul (comp := comp) hγr hSb hcx hε hη0 hη1 h a f f' c
    beta_reduce
    rw [A.weightData_eq hb hcx hε hη0 hη1 hΦ h, A.weightData_eq hb hcx hε hη0 hη1 hΦ h, A.weightData_eq hb hcx hε hη0 hη1 hΦ h, k1, k2]
    change a • walkPot A.cubes (S.L ^ n) (A.outerω Sb) (A.stayK Sb comp Yc (comp c)) Y Φ f c + walkPot A.cubes (S.L ^ n) (A.outerω Sb) (A.stayK Sb comp Yc (comp c)) Y Φ f' c - _ = _
    module
  exact (analyticAt_const.fun_mul (linPair_analyticAt (P := fun l => A.weightData Sb comp Yc Ψ u (f l + δ l)) (fun c => (analyticAt_pi_iff.1 hδ) c) (key (hf.fun_add hδ)))).fun_add
    (analyticAt_const.fun_mul (linPair_analyticAt (P := fun l => A.weightData Sb comp Yc Ψ u (δ l)) (fun c => (analyticAt_pi_iff.1 hf) c) (key hδ)))

end ActStep

end CoreLean.WalkFamilies

end
