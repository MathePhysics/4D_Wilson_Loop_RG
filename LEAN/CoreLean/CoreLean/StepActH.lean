/-
The activities `𝖧_{𝔊'}(Z)` of `def:fluctuation-activities`(v) of BALABAN_CORE.tex at the step, and `lem:activity-sum` for
them.

* `ActCond`: `eq:activity-conditions` with `κ_1 = 4κ`, `L ≥ 49`, `κ ≥ 10κ₂`.
* `ActStep.actHc`: the activity with factors `𝔠_{𝐃,P}` in the place of the cut-offs and a source `r` in the conditioned
  measures; `ActStep.actH` has the cut-offs and `r = 0`.
* `actHc_term`: the bound and the holomorphy in `(s, λ)` of one term, `actHc_analytic`: the holomorphy in `λ`.
* `actHc_le`: `lem:activity-sum`(ii), (iii), and `actH_le`: (i), with the rate `5κ/4` (see `actSum_le`).
-/
module

public import CoreLean.StepActTerm
public import CoreLean.StepActSum

@[expose] public section

open Set MeasureTheory Filter
open scoped Classical Matrix Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal PartitionUnity MultiscaleAverages
  RetainedGauge RetainedUnit SequenceOperators CompressedInverse ConcretePairing RetainedSmallField ComplexGauss
  ConjAlgebra ActStep Contracted Contracted.Grid

/-- **`eq:activity-conditions`** with `κ_1 = 4κ`, and the conditions on `L`, `κ` of `lem:activity-sum`. -/
structure ActCond (F : ActNums) (S : SeqDom) (cA CA κ εV t : ℝ) : Prop where
  L49 : 49 ≤ S.L
  κ10 : 10 * (2 ^ 9 * (6 * Real.log 2 + 2)) ≤ κ
  κM : 2 ^ 17 * (4 * κ + 1) ≤ F.δI * (S.L : ℝ) ^ S.mM
  exp : CA * Real.exp (32 * (4 * κ + 1)) * Real.exp (-cA * (S.L : ℝ) ^ S.mM) ≤ cA * (((S.L : ℝ) ^ S.mM) ^ (4 : ℕ))⁻¹
  εV0 : 0 < εV
  t0 : 0 < t
  εA : 2 * εV * ((S.L : ℝ) ^ S.mM) ^ (8 : ℕ) ≤ cA

variable {N : ℕ} [NeZero N]

set_option hygiene false in
local notation "TT" => walkSeq S n mw hmw hC

variable {G : GaugeGroup N} {hG : G.LieInput} {rM : ℝ} {F : ActNums} {S : SeqDom} {n : ℕ} {hj : n + 1 ≤ S.k}
  {mw : ℕ} {hmw : mw ≤ (oldSeq S n).mM} {hC : RetainedBaseCells (oldSeq S n) mw} {γ CD : ℝ}
  {ΩD : Set (Tor (ellT S.L S.mT))} [Fact (S.IsWide ΩD)] (A : ActStep hG rM F hj hmw hC ΩD γ CD) {Λ : Finset (scaleGrid S (n + 1)).Idx} {Sb : Set (Bd S n)}
  {Pr : Type*} [NormedAddCommGroup Pr] [NormedSpace ℂ Pr] {𝓛 : Set Pr} {𝔸 : Type*} [NormedCommRing 𝔸] [NormedAlgebra ℂ 𝔸]
  {Gm : Type*} {κ E₀ εV t : ℝ} (d : FluctData G S n Λ Sb 𝓛 𝔸 Gm κ E₀ εV t)

/-- The functions `f_{𝐃,P,𝔠}` of the parameters of the cubes of `Z ∖ Z'_0`, with a source `r`. -/
def ActStep.fPair (𝔊' : Finset Gm) (Z : Finset (scaleGrid S (n + 1)).Idx)
    (𝔠 : Finset (Finset (scaleGrid S n).Idx) → Finset (Bd S n) → Fd N S n → ℂ)
    (r : ∀ Z₀ : Finset (scaleGrid S n).Idx, ((scaleGrid S (n + 1)).Idx → ℂ) → Pr → Cix hG (A.u₀ Sb Z₀) → ℂ)
    (q : Quad (TT) N) (l : Pr) (D : Finset (Finset (scaleGrid S n).Idx)) (P : Finset (Bd S n))
    (s : (scaleGrid S (n + 1)).Idx → ℂ) : 𝔸 :=
  A.fDP d (d.Z0 𝔊' D P) 𝔊' D (𝔠 D P) (A.ext0 (d.Z0 𝔊' D P) Z s) q (r (d.Z0 𝔊' D P) s l) l

/-- **The activity `𝖧_𝔠(Z)`** with the factors `𝔠_{𝐃,P}` and the source `r`. -/
def ActStep.actHc (𝔊' : Finset Gm) (Z : Finset (scaleGrid S (n + 1)).Idx)
    (𝔠 : Finset (Finset (scaleGrid S n).Idx) → Finset (Bd S n) → Fd N S n → ℂ)
    (r : ∀ Z₀ : Finset (scaleGrid S n).Idx, ((scaleGrid S (n + 1)).Idx → ℂ) → Pr → Cix hG (A.u₀ Sb Z₀) → ℂ)
    (q : Quad (TT) N) (l : Pr) : 𝔸 :=
  d.actSum hj 𝔊' Z (A.fPair d 𝔊' Z 𝔠 r q l)

/-- **The activity `𝖧_{𝔊'}(Z)`** of `def:fluctuation-activities`(v) at the quadruple `q`. -/
def ActStep.actH (𝔊' : Finset Gm) (Z : Finset (scaleGrid S (n + 1)).Idx) (q : Quad (TT) N) (l : Pr) : 𝔸 :=
  A.actHc d 𝔊' Z (d.cutF 𝔊') (fun _ _ _ => 0) q l

/-- The polydisc of the parameters of the cubes of `Z ∖ Z'_0`. -/
def polyO (hj : n + 1 ≤ S.k) (κ : ℝ) (𝓛 : Set Pr) (Z₀ : Finset (scaleGrid S n).Idx) (Z : Finset (scaleGrid S (n + 1)).Idx) :
    Set (((scaleGrid S (n + 1)).Idx → ℂ) × Pr) :=
  {p | (∀ C ∈ Z, C ∉ coarseSet S hj Z₀ → ‖p.1 C‖ < Real.exp (4 * κ + 1)) ∧ p.2 ∈ 𝓛}

variable [NormOneClass 𝔸] [CompleteSpace 𝔸] [FiniteDimensional ℂ Pr]

/-- **The terms of the activities**: the bound and the holomorphy in `(s, λ)`. -/
theorem actHc_term {cA CA Cr : ℝ} (hc : ActConst F N (Module.finrank ℝ (HS hG)) cA CA Cr) (hcond : ActCond F S cA CA κ εV t)
    {U : Config N (SequenceAverages.N0 (TT))} (hU : ∀ μ x, U μ x ∈ G.carrier) (hSb : Sb ⊆ bStarO S n) (h𝓛 : IsOpen 𝓛)
    {Z : Finset (scaleGrid S (n + 1)).Idx} {w : Pr → QuadCoord hG (S := TT)} (hw : AnalyticOnNhd ℂ w 𝓛)
    (hadm : ∀ l ∈ 𝓛, A.AdmT Z CA U (w l)) {𝔊' : Finset Gm}
    {𝔠 : Finset (Finset (scaleGrid S n).Idx) → Finset (Bd S n) → Fd N S n → ℂ} {Kc : ℝ}
    {r : ∀ Z₀ : Finset (scaleGrid S n).Idx, ((scaleGrid S (n + 1)).Idx → ℂ) → Pr → Cix hG (A.u₀ Sb Z₀) → ℂ}
    {D : Finset (Finset (scaleGrid S n).Idx)} {P : Finset (Bd S n)} (hD : ∀ Y ∈ D, Meets Λ Y)
    (h𝔠 : IsFactor d 𝔊' D (gam2 cA ((S.L : ℝ) ^ S.mM)) (𝔠 D P) Kc) (hsub : coarseSet S hj (d.Z0 𝔊' D P) ⊆ Z) {ϱ : ℝ}
    (hr : ∀ p ∈ polyO hj κ 𝓛 (d.Z0 𝔊' D P) Z,
      nsq (reV (r (d.Z0 𝔊' D P) p.1 p.2)) + nsq (imV (r (d.Z0 𝔊' D P) p.1 p.2)) ≤ ϱ)
    (hra : ∀ i, AnalyticOnNhd ℂ (fun p : ((scaleGrid S (n + 1)).Idx → ℂ) × Pr => r (d.Z0 𝔊' D P) p.1 p.2 i)
      (polyO hj κ 𝓛 (d.Z0 𝔊' D P) Z)) :
    (∀ p ∈ polyO hj κ 𝓛 (d.Z0 𝔊' D P) Z, ‖A.fPair d 𝔊' Z 𝔠 r (pt hG U (w p.2)) p.2 D P p.1‖ ≤
      d.termBd cA 𝔊' D Kc * Real.exp (d.Z0 𝔊' D P).card * Real.exp (Cr * ϱ)) ∧
    AnalyticOnNhd ℂ (fun p : ((scaleGrid S (n + 1)).Idx → ℂ) × Pr => A.fPair d 𝔊' Z 𝔠 r (pt hG U (w p.2)) p.2 D P p.1)
      (polyO hj κ 𝓛 (d.Z0 𝔊' D P) Z) := by
  have hκ1 := kap_ge hcond.κ10
  have hκ : 2 ^ 9 * (6 * Real.log 2 + 1) ≤ κ := by
    have : 0 < Real.log 2 := Real.log_pos (by norm_num)
    linarith only [hcond.κ10, this]
  have hκ' : 0 ≤ 4 * κ + 1 := by linarith only [hκ1]
  have h1κ : 1 ≤ κ := by linarith only [hκ1]
  constructor
  · intro p hp
    have h0 : ∀ C, C ∉ Z → A.ext0 (d.Z0 𝔊' D P) Z p.1 C = 0 := fun C hC => ite_eq_right fun h => hC h.1
    have h1 : ∀ C, C ∉ coarseSet S hj (d.Z0 𝔊' D P) → ‖A.ext0 (d.Z0 𝔊' D P) Z p.1 C‖ ≤ Real.exp (4 * κ + 1) := fun C hC => by
      unfold ActStep.ext0
      split_ifs with h
      · exact (hp.1 C h.1 h.2).le
      · rw [norm_zero]; exact (Real.exp_pos _).le
    have h2 := activity_term_general A d hc hsub hκ' hcond.κM hcond.exp hU hSb hκ h1κ hcond.εV0 hcond.t0 hcond.εA hD h0 h1
      (hadm p.2 hp.2) hp.2 h𝔠 (r (d.Z0 𝔊' D P) p.1 p.2)
    refine h2.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (hr p hp) ?_)) ?_)
    · exact hc.2.2.2.1
    · have hcA : 0 < cA := hc.1
      refine mul_nonneg (mul_nonneg (mul_nonneg ?_ h𝔠.nonneg) ?_) (Real.exp_pos _).le
      · refine Finset.prod_nonneg fun g _ => ?_
        have h3 : (0 : Fd N S n) ∈ SmallFd G (S₀ S n Sb (d.D g)) t :=
          ⟨fun _ _ => G.zero_mem_lie, fun _ _ _ => rfl, fun _ _ => by
            show ‖(0 : Matrix (Fin N) (Fin N) ℂ)‖ < t
            rw [norm_zero]; exact hcond.t0⟩
        exact (norm_nonneg _).trans (d.X_bd g p.2 hp.2 0 h3)
      · refine Finset.prod_nonneg fun Y _ => ?_
        have := hcond.εV0
        unfold RY; positivity
  · exact activity_term_analytic A d hc hsub hκ' hcond.κM hcond.exp hU hSb hκ h1κ hcond.εV0 hcond.t0 hcond.εA hD h𝓛 hw hadm h𝔠
      (O := polyO hj κ 𝓛 (d.Z0 𝔊' D P) Z) rfl (r := fun p => r (d.Z0 𝔊' D P) p.1 p.2) hr hra

/-- **The holomorphy in `λ`** of the activities. -/
theorem actHc_analytic {cA CA Cr : ℝ} (hc : ActConst F N (Module.finrank ℝ (HS hG)) cA CA Cr) (hcond : ActCond F S cA CA κ εV t)
    {U : Config N (SequenceAverages.N0 (TT))} (hU : ∀ μ x, U μ x ∈ G.carrier) (hSb : Sb ⊆ bStarO S n) (h𝓛 : IsOpen 𝓛)
    {Z : Finset (scaleGrid S (n + 1)).Idx} {w : Pr → QuadCoord hG (S := TT)} (hw : AnalyticOnNhd ℂ w 𝓛)
    (hadm : ∀ l ∈ 𝓛, A.AdmT Z CA U (w l)) {𝔊' : Finset Gm}
    {𝔠 : Finset (Finset (scaleGrid S n).Idx) → Finset (Bd S n) → Fd N S n → ℂ}
    {r : ∀ Z₀ : Finset (scaleGrid S n).Idx, ((scaleGrid S (n + 1)).Idx → ℂ) → Pr → Cix hG (A.u₀ Sb Z₀) → ℂ}
    (h𝔠 : ∀ p ∈ d.pairs hj 𝔊' Z, ∃ Kc, IsFactor d 𝔊' p.1 (gam2 cA ((S.L : ℝ) ^ S.mM)) (𝔠 p.1 p.2) Kc)
    (hr : ∀ Z₀, coarseSet S hj Z₀ ⊆ Z → ∃ ϱ, ∀ p ∈ polyO hj κ 𝓛 Z₀ Z, nsq (reV (r Z₀ p.1 p.2)) + nsq (imV (r Z₀ p.1 p.2)) ≤ ϱ)
    (hra : ∀ Z₀, coarseSet S hj Z₀ ⊆ Z → ∀ i,
      AnalyticOnNhd ℂ (fun p : ((scaleGrid S (n + 1)).Idx → ℂ) × Pr => r Z₀ p.1 p.2 i) (polyO hj κ 𝓛 Z₀ Z)) :
    AnalyticOnNhd ℂ (fun l => A.actHc d 𝔊' Z 𝔠 r (pt hG U (w l)) l) 𝓛 := fun l₀ hl₀ => by
  have hκ1 := kap_ge hcond.κ10
  unfold ActStep.actHc FluctData.actSum
  refine Finset.analyticAt_fun_sum _ fun p hp => ?_
  obtain ⟨-, hD, hP, hne, hcov⟩ := Finset.mem_filter.1 hp
  obtain ⟨Kc, hKc⟩ := h𝔠 p hp
  obtain ⟨ϱ, hϱ⟩ := hr _ hcov.1
  have h1 := (actHc_term A d hc hcond hU hSb h𝓛 hw hadm hD hKc hcov.1 hϱ (hra _ hcov.1)).2
  -- the variables in the order `(λ, s)`
  obtain ⟨O, hO⟩ : ∃ O : Set (Pr × ((scaleGrid S (n + 1)).Idx → ℂ)), O = {q | (q.2, q.1) ∈ polyO hj κ 𝓛 (d.Z0 𝔊' p.1 p.2) Z} :=
    ⟨_, rfl⟩
  have hOo : IsOpen O := by
    have h2 : IsOpen (polyO hj κ 𝓛 (d.Z0 𝔊' p.1 p.2) Z) := by
      have e : polyO hj κ 𝓛 (d.Z0 𝔊' p.1 p.2) Z = (⋂ C : (scaleGrid S (n + 1)).Idx,
          {q : ((scaleGrid S (n + 1)).Idx → ℂ) × Pr | C ∈ Z → C ∉ coarseSet S hj (d.Z0 𝔊' p.1 p.2) →
            ‖q.1 C‖ < Real.exp (4 * κ + 1)}) ∩ {q | q.2 ∈ 𝓛} := by
        ext q; simp only [polyO, mem_ofPred_eq, mem_inter_iff, mem_iInter]
      rw [e]
      refine IsOpen.inter (isOpen_iInter_of_finite fun C => ?_) (h𝓛.preimage continuous_snd)
      by_cases hC : C ∈ Z ∧ C ∉ coarseSet S hj (d.Z0 𝔊' p.1 p.2)
      · have e2 : {q : ((scaleGrid S (n + 1)).Idx → ℂ) × Pr | C ∈ Z → C ∉ coarseSet S hj (d.Z0 𝔊' p.1 p.2) →
            ‖q.1 C‖ < Real.exp (4 * κ + 1)} = {q | ‖q.1 C‖ < Real.exp (4 * κ + 1)} := by
          ext q; exact ⟨fun h => h hC.1 hC.2, fun h _ _ => h⟩
        rw [e2]
        exact isOpen_lt ((continuous_apply C).comp continuous_fst).norm continuous_const
      · have e2 : {q : ((scaleGrid S (n + 1)).Idx → ℂ) × Pr | C ∈ Z → C ∉ coarseSet S hj (d.Z0 𝔊' p.1 p.2) →
            ‖q.1 C‖ < Real.exp (4 * κ + 1)} = univ := eq_univ_of_forall fun q h1 h2 => absurd ⟨h1, h2⟩ hC
        rw [e2]; exact isOpen_univ
    rw [hO]
    exact h2.preimage (continuous_snd.prodMk continuous_fst)
  have hst : ParamExp.StableSet O := by
    rw [hO]
    intro q hq a z hz
    refine ⟨fun C hC hC' => ?_, hq.2⟩
    show ‖Function.update q.2 a z C‖ < _
    by_cases h : C = a
    · subst h
      rw [Function.update_self]
      exact hz.trans_lt ((Real.one_lt_exp_iff).2 (by linarith only [hκ1]))
    · rw [Function.update_of_ne h]; exact hq.1 C hC hC'
  have h3 : AnalyticOnNhd ℂ (fun q : Pr × ((scaleGrid S (n + 1)).Idx → ℂ) =>
      A.fPair d 𝔊' Z 𝔠 r (pt hG U (w q.1)) q.1 p.1 p.2 q.2) O := fun q hq => by
    rw [hO] at hq
    exact AnalyticAt.comp (f := fun q : Pr × ((scaleGrid S (n + 1)).Idx → ℂ) => (q.2, q.1))
      (g := fun p' : ((scaleGrid S (n + 1)).Idx → ℂ) × Pr => A.fPair d 𝔊' Z 𝔠 r (pt hG U (w p'.2)) p'.2 p.1 p.2 p'.1)
      (h1 (q.2, q.1) hq) (analyticAt_snd.prod analyticAt_fst)
  have h4 := ParamExp.term_holo hOo hst Finset.univ.toList (Z \ coarseSet S hj (d.Z0 𝔊' p.1 p.2)) h3 (w₀ := l₀) (by
    rw [hO]
    exact ⟨fun C _ _ => by show ‖(0 : ℂ)‖ < _; rw [norm_zero]; exact Real.exp_pos _, hl₀⟩)
  exact analyticAt_const.smul h4

/-- **`lem:activity-sum`(ii), (iii)** for the activities of the step with the factors `𝔠_{𝐃,P}` and a source `r`. -/
theorem actHc_le {cA CA Cr : ℝ} (hc : ActConst F N (Module.finrank ℝ (HS hG)) cA CA Cr) (hcond : ActCond F S cA CA κ εV t)
    {U : Config N (SequenceAverages.N0 (TT))} (hU : ∀ μ x, U μ x ∈ G.carrier) (hSb : Sb ⊆ bStarO S n) (h𝓛 : IsOpen 𝓛)
    {Z : Finset (scaleGrid S (n + 1)).Idx} (hZ : (scaleGrid S (n + 1)).Conn Z)
    {w : Pr → QuadCoord hG (S := TT)} (hw : AnalyticOnNhd ℂ w 𝓛)
    (hadm : ∀ l ∈ 𝓛, A.AdmT Z CA U (w l)) {𝔠 : Finset (Finset (scaleGrid S n).Idx) → Finset (Bd S n) → Fd N S n → ℂ}
    {r : ∀ Z₀ : Finset (scaleGrid S n).Idx, ((scaleGrid S (n + 1)).Idx → ℂ) → Pr → Cix hG (A.u₀ Sb Z₀) → ℂ}
    {K ω θ : ℝ} (hK : 0 ≤ K) (hω : 0 ≤ ω) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (h𝔠 : ∀ p ∈ d.pairs hj ∅ Z, IsFactor d ∅ p.1 (gam2 cA ((S.L : ℝ) ^ S.mM)) (𝔠 p.1 p.2)
      (K * ω ^ p.2.card * ∏ Y ∈ p.1, (1 + 2 ^ 12 * ((S.L : ℝ) ^ S.mM) ^ (4 : ℕ) * (1 + dn Y))))
    (hr : ∀ Z₀, coarseSet S hj Z₀ ⊆ Z → ∃ ϱ, Cr * ϱ ≤ θ * Z₀.card ∧ ∀ p ∈ polyO hj κ 𝓛 Z₀ Z,
      nsq (reV (r Z₀ p.1 p.2)) + nsq (imV (r Z₀ p.1 p.2)) ≤ ϱ)
    (hra : ∀ Z₀, coarseSet S hj Z₀ ⊆ Z → ∀ i,
      AnalyticOnNhd ℂ (fun p : ((scaleGrid S (n + 1)).Idx → ℂ) × Pr => r Z₀ p.1 p.2 i) (polyO hj κ 𝓛 Z₀ Z))
    (hsmall : 2 ^ 9 * (Real.exp (2 ^ 9 * θ) * epsH cA E₀ εV κ S.L ((S.L : ℝ) ^ S.mM) (Real.exp (32 * θ) * ω)) ≤ 1)
    {l : Pr} (hl : l ∈ 𝓛) :
    ‖A.actHc d ∅ Z 𝔠 r (pt hG U (w l)) l‖ ≤ 2 ^ 11 * K * (Real.exp (2 ^ 9 * θ) *
      epsH cA E₀ εV κ S.L ((S.L : ℝ) ^ S.mM) (Real.exp (32 * θ) * ω)) *
        Real.exp (-(5 / 4 * κ * (scaleGrid S (n + 1)).d Z ∅)) := by
  have hterm := fun (p : Finset (Finset (scaleGrid S n).Idx) × Finset (Bd S n)) (hp : p ∈ d.pairs hj ∅ Z) =>
    actHc_term A d hc hcond hU hSb h𝓛 hw hadm (Finset.mem_filter.1 hp).2.1 (h𝔠 p hp) (Finset.mem_filter.1 hp).2.2.2.2.1
      (hr _ (Finset.mem_filter.1 hp).2.2.2.2.1).choose_spec.2 (hra _ (Finset.mem_filter.1 hp).2.2.2.2.1)
  have hin : ∀ p : Finset (Finset (scaleGrid S n).Idx) × Finset (Bd S n), ∀ s : (scaleGrid S (n + 1)).Idx → ℂ,
      (∀ C, ‖s C‖ < Real.exp (4 * κ + 1)) → (s, l) ∈ polyO hj κ 𝓛 (d.Z0 ∅ p.1 p.2) Z := fun p s hs =>
    ⟨fun C _ _ => hs C, hl⟩
  refine actSum_le hj d hcond.L49 A.side_ge hc.1 hcond.εV0 hcond.κ10 hθ0 hθ1 hK hω hsmall hZ _ (fun p hp s hs => ?_)
    fun p hp s hs => ?_
  · exact AnalyticAt.comp (f := fun s : (scaleGrid S (n + 1)).Idx → ℂ => (s, l))
      (g := fun p' : ((scaleGrid S (n + 1)).Idx → ℂ) × Pr => A.fPair d ∅ Z 𝔠 r (pt hG U (w p'.2)) p'.2 p.1 p.2 p'.1)
      ((hterm p hp).2 (s, l) (hin p s hs)) (analyticAt_id.prod analyticAt_const)
  · refine ((hterm p hp).1 (s, l) (hin p s hs)).trans ?_
    have h1 := (hr _ (Finset.mem_filter.1 hp).2.2.2.2.1).choose_spec.1
    have h2 := (norm_nonneg _).trans ((h𝔠 p hp).bd 0 fun _ _ => G.zero_mem_lie)
    rw [mul_assoc, ← Real.exp_add]
    unfold pairBd FluctData.termBd
    rw [Finset.prod_empty, one_mul, add_mul, one_mul]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (add_le_add le_rfl h1)) (mul_nonneg (h𝔠 p hp).nonneg ?_)
    refine Finset.prod_nonneg fun Y _ => ?_
    have h3 : 0 < cA := hc.1
    have h4 := hcond.εV0
    unfold RY; positivity

/-- The number `ε_H = ε_H(e^{-½γ₂r²})`, `r = ½t`. -/
def epsH0 (cA E₀ εV κ L M t : ℝ) : ℝ := epsH cA E₀ εV κ L M (Real.exp (-(1 / 2) * gam2 cA M * (1 / 2 * t) ^ (2 : ℕ)))

/-- **`lem:activity-sum`(i)** (`eq:activity-sum`): the holomorphy and the bound of the activities. -/
theorem actH_le {cA CA Cr : ℝ} (hc : ActConst F N (Module.finrank ℝ (HS hG)) cA CA Cr) (hcond : ActCond F S cA CA κ εV t)
    {U : Config N (SequenceAverages.N0 (TT))} (hU : ∀ μ x, U μ x ∈ G.carrier) (hSb : Sb ⊆ bStarO S n) (h𝓛 : IsOpen 𝓛)
    {Z : Finset (scaleGrid S (n + 1)).Idx} (hZ : (scaleGrid S (n + 1)).Conn Z)
    {w : Pr → QuadCoord hG (S := TT)} (hw : AnalyticOnNhd ℂ w 𝓛) (hadm : ∀ l ∈ 𝓛, A.AdmT Z CA U (w l))
    (hsmall : 2 ^ 9 * epsH0 cA E₀ εV κ S.L ((S.L : ℝ) ^ S.mM) t ≤ 1) :
    AnalyticOnNhd ℂ (fun l => A.actH d ∅ Z (pt hG U (w l)) l) 𝓛 ∧ ∀ l ∈ 𝓛, ‖A.actH d ∅ Z (pt hG U (w l)) l‖ ≤
      2 ^ 11 * epsH0 cA E₀ εV κ S.L ((S.L : ℝ) ^ S.mM) t * Real.exp (-(5 / 4 * κ * (scaleGrid S (n + 1)).d Z ∅)) := by
  have hg₂ : 0 ≤ gam2 cA ((S.L : ℝ) ^ S.mM) := mul_nonneg hc.1.le (by positivity)
  have h0 : ∀ Z₀ : Finset (scaleGrid S n).Idx, nsq (reV (0 : Cix hG (A.u₀ Sb Z₀) → ℂ)) +
      nsq (imV (0 : Cix hG (A.u₀ Sb Z₀) → ℂ)) = 0 := fun Z₀ => by simp [nsq, reV, imV]
  refine ⟨actHc_analytic A d hc hcond hU hSb h𝓛 hw hadm (fun p _ => ⟨_, d.cutF_factor hcond.t0 hg₂ ∅ p.1 p.2⟩)
    (fun Z₀ _ => ⟨0, fun _ _ => (h0 Z₀).le⟩) fun _ _ _ => analyticOnNhd_const, fun l hl => ?_⟩
  have h := actHc_le A d hc hcond hU hSb h𝓛 hZ hw hadm (𝔠 := d.cutF ∅) (r := fun _ _ _ => 0) (K := 1)
    (ω := Real.exp (-(1 / 2) * gam2 cA ((S.L : ℝ) ^ S.mM) * (1 / 2 * t) ^ (2 : ℕ))) (θ := 0) zero_le_one (Real.exp_pos _).le
    le_rfl zero_le_one (fun p _ => ?_) (fun Z₀ _ => ⟨0, by rw [mul_zero, zero_mul], fun _ _ => (h0 Z₀).le⟩) (fun _ _ _ => analyticOnNhd_const)
    (by rw [mul_zero, mul_zero, Real.exp_zero, one_mul, one_mul]; exact hsmall) hl
  · rw [mul_zero, mul_zero, Real.exp_zero, one_mul, one_mul, mul_one] at h
    exact h
  · have h1 := d.cutF_factor hcond.t0 hg₂ ∅ p.1 p.2
    have h2 : Real.exp (-(1 / 2) * gam2 cA ((S.L : ℝ) ^ S.mM) * (1 / 2 * t) ^ (2 : ℕ) * p.2.card) =
        Real.exp (-(1 / 2) * gam2 cA ((S.L : ℝ) ^ S.mM) * (1 / 2 * t) ^ (2 : ℕ)) ^ p.2.card := by
      rw [mul_comm _ (p.2.card : ℝ), Real.exp_nat_mul]
    have h3 : (1 : ℝ) ≤ ∏ Y ∈ p.1, (1 + 2 ^ 12 * ((S.L : ℝ) ^ S.mM) ^ (4 : ℕ) * (1 + dn Y)) :=
      Finset.one_le_prod₀ fun Y _ => by
        have := dn_nonneg Y
        exact le_add_of_nonneg_right (by positivity)
    have h4 : Real.exp (-(1 / 2) * gam2 cA ((S.L : ℝ) ^ S.mM) * (1 / 2 * t) ^ (2 : ℕ) * p.2.card) ≤
        1 * Real.exp (-(1 / 2) * gam2 cA ((S.L : ℝ) ^ S.mM) * (1 / 2 * t) ^ (2 : ℕ)) ^ p.2.card *
          ∏ Y ∈ p.1, (1 + 2 ^ 12 * ((S.L : ℝ) ^ S.mM) ^ (4 : ℕ) * (1 + dn Y)) := by
      rw [h2, one_mul]
      exact le_mul_of_one_le_right (pow_nonneg (Real.exp_pos _).le _) h3
    exact ⟨h1.meas, h1.nonneg.trans h4, h1.zero, fun B hB => (h1.bd B hB).trans
      (mul_le_mul_of_nonneg_right h4 (Real.exp_pos _).le)⟩

end WalkFamilies
end CoreLean

end
