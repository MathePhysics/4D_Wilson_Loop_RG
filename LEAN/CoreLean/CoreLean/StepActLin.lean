/-
Linearity and symmetry of the activities of the step.

* `ParamExp.term_lin`, `ParamExp.term_smul`: the terms of the expansion in the parameters are linear in the function;
* `condI_lin`, `condI_neg`, `ActStep.fI_lin`, `ActStep.fI_neg`: the integrals `f(s)` are linear in the integrand and invariant under
  the reflection of the field and the source;
* `ActStep.actHc_lin`: the activities are linear in the factors `𝔠_{𝐃,P}` and in the marked factors;
* `ActStep.actH_sign`, `bgInt_sign` (`lem:activity-parameters`(i)): the sign of the activities and of the integral under `A ↦ -A`.
-/
module

public import CoreLean.ParamTermLin
public import CoreLean.StepActIdent

@[expose] public section

open Set MeasureTheory Filter
open scoped Classical Matrix Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean

namespace ParamExp

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The terms are linear in the function. -/
theorem term_lin [CompleteSpace E] (l : List ι) (σ : Finset ι) {R : ℝ} (hR : 1 < R) (c : ℂ) {g₁ g₂ : (ι → ℂ) → E}
    (h₁ : ∀ p : ι → ℂ, (∀ i, ‖p i‖ < R) → AnalyticAt ℂ g₁ p) (h₂ : ∀ p : ι → ℂ, (∀ i, ‖p i‖ < R) → AnalyticAt ℂ g₂ p) :
    term l σ (fun p => g₁ p + c • g₂ p) 0 = term l σ g₁ 0 + c • term l σ g₂ 0 := by
  have h : ∀ p : ι → ℂ, (∀ i, ‖p i‖ < R) → AnalyticAt ℂ (fun p => (g₁ p, g₂ p)) p := fun p hp => (h₁ p hp).prod (h₂ p hp)
  have e1 := term_clm (ContinuousLinearMap.fst ℂ E E) l σ hR h
  have e2 := term_clm (ContinuousLinearMap.snd ℂ E E) l σ hR h
  have e3 := term_clm (ContinuousLinearMap.fst ℂ E E + c • ContinuousLinearMap.snd ℂ E E) l σ hR h
  refine e3.trans ?_
  show (term l σ (fun p => (g₁ p, g₂ p)) 0).1 + c • (term l σ (fun p => (g₁ p, g₂ p)) 0).2 = _
  exact congrArg₂ (fun a b => a + c • b) e1.symm e2.symm

lemma Dσ_smul (l : List ι) (σ : Finset ι) (c : ℂ) (g : (ι → ℂ) → E) : Dσ l σ (fun p => c • g p) = fun p => c • Dσ l σ g p := by
  induction l generalizing g with
  | nil => rfl
  | cons a l ih =>
    have h : pd a (fun p => c • g p) = fun p => c • pd a g p := funext fun p => by
      show fderiv ℂ (c • g) p (Pi.single a 1) = c • fderiv ℂ g p (Pi.single a 1)
      rw [fderiv_const_smul_field]; rfl
    show (if a ∈ σ then Dσ l σ (pd a fun p => c • g p) else Dσ l σ fun p => c • g p) =
      fun p => c • (if a ∈ σ then Dσ l σ (pd a g) else Dσ l σ g) p
    split_ifs
    · rw [h, ih]
    · exact ih g

lemma iterInt_smul (l : List ι) (σ : Finset ι) (c : ℂ) (g : (ι → ℂ) → E) (s : ι → ℂ) :
    iterInt l σ (fun p => c • g p) s = c • iterInt l σ g s := by
  induction l generalizing s with
  | nil => rfl
  | cons a l ih =>
    unfold iterInt
    split_ifs
    · simp only [ih]; exact intervalIntegral.integral_smul _ _
    · exact ih _

/-- Multiples of the function. -/
theorem term_smul (l : List ι) (σ : Finset ι) (c : ℂ) (g : (ι → ℂ) → E) (s : ι → ℂ) :
    term l σ (fun p => c • g p) s = c • term l σ g s := by
  unfold term
  rw [Dσ_smul]; exact iterInt_smul l σ c _ s

end ParamExp

namespace ComplexGauss

open Matrix Complex ProbabilityTheory

variable {ι ι' : Type*} [Fintype ι] [DecidableEq ι] [Fintype ι'] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

instance : (gam ι').IsNegInvariant := by
  haveI : (gaussianReal 0 1).IsNegInvariant := ⟨by
    show (gaussianReal 0 1).map (fun x => -x) = _
    rw [gaussianReal_map_neg, neg_zero]⟩
  unfold gam; infer_instance

/-- The conditioned term is linear in the integrand. -/
theorem condI_lin [CompleteSpace E] {Q : Matrix ι ι ℂ} {q α η W₁ W₂ : ℝ} (hQ : FormAt Q q η) (hq : 0 < q) (hα : 0 ≤ α) (hαq : α ≤ q / 2)
    (hη : 0 ≤ η) {Φ₁ Φ₂ : (ι → ℝ) → E} (h₁m : AEStronglyMeasurable Φ₁ volume) (h₂m : AEStronglyMeasurable Φ₂ volume)
    (h₁ : ∀ x, ‖Φ₁ x‖ ≤ W₁ * Real.exp (1 / 2 * α * nsq x)) (h₂ : ∀ x, ‖Φ₂ x‖ ≤ W₂ * Real.exp (1 / 2 * α * nsq x)) (c : ℂ)
    (v : ι → ℂ) : condI Q v (fun x => Φ₁ x + c • Φ₂ x) = condI Q v Φ₁ + c • condI Q v Φ₂ := by
  obtain ⟨hR, -⟩ := det_ratio_le hQ.mem hq hα hαq hη hQ.low hQ.im
  have i1 := (complex_gaussian_bound hQ.mem hR Φ₁ h₁m h₁ v).1
  have i2 := (complex_gaussian_bound hQ.mem hR Φ₂ h₂m h₂ v).1
  unfold condI
  have e : (fun x => (root Q * cexp (-(1 / 2) * qf Q x - cV x ⬝ᵥ v)) • (Φ₁ x + c • Φ₂ x)) = fun x =>
      (root Q * cexp (-(1 / 2) * qf Q x - cV x ⬝ᵥ v)) • Φ₁ x + c • ((root Q * cexp (-(1 / 2) * qf Q x - cV x ⬝ᵥ v)) • Φ₂ x) :=
    funext fun x => by rw [smul_add, smul_comm c]
  have e' := (integral_add i1 (i2.smul c)).trans (congrArg _ (integral_smul c _))
  rw [e]
  refine (congrArg _ e').trans ?_
  rw [smul_add, smul_comm c]

/-- The reflection of the field and the source. -/
theorem condI_neg (Q : Matrix ι ι ℂ) (v : ι → ℂ) (Φ : (ι → ℝ) → E) : condI Q (-v) (fun x => Φ (-x)) = condI Q v Φ := by
  unfold condI
  rw [mulVec_neg, neg_dotProduct, dotProduct_neg, neg_neg,
    ← integral_neg_eq_self (fun x => (root Q * cexp (-(1 / 2) * qf Q x - cV x ⬝ᵥ v)) • Φ x) volume]
  refine congrArg _ (integral_congr_ae (Eventually.of_forall fun x => ?_))
  have h1 : cV (-x) = -cV x := funext fun i => Complex.ofReal_neg _
  have h2 : qf Q (-x) = qf Q x := by
    unfold qf; rw [h1, mulVec_neg, neg_dotProduct, dotProduct_neg, neg_neg]
  show (root Q * cexp (-(1 / 2) * qf Q x - cV x ⬝ᵥ -v)) • Φ (-x) =
    (root Q * cexp (-(1 / 2) * qf Q (-x) - cV (-x) ⬝ᵥ v)) • Φ (-x)
  rw [h1, h2, dotProduct_neg, neg_dotProduct]

theorem condI_smul (Q : Matrix ι ι ℂ) (v : ι → ℂ) (c : ℂ) (Φ : (ι → ℝ) → E) :
    condI Q v (fun x => c • Φ x) = c • condI Q v Φ := by
  unfold condI
  have e : (fun x => (root Q * cexp (-(1 / 2) * qf Q x - cV x ⬝ᵥ v)) • (c • Φ x)) = fun x =>
      c • ((root Q * cexp (-(1 / 2) * qf Q x - cV x ⬝ᵥ v)) • Φ x) := funext fun x => smul_comm _ _ _
  rw [e, integral_smul, smul_comm]

end ComplexGauss

namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal PartitionUnity MultiscaleAverages
  RetainedGauge RetainedUnit SequenceOperators CompressedInverse ConcretePairing RetainedSmallField ComplexGauss
  ConjAlgebra ActStep Contracted Contracted.Grid

variable {N : ℕ} [NeZero N]

set_option hygiene false in
local notation "TT" => walkSeq S n mw hmw hC

variable {G : GaugeGroup N} {hG : G.LieInput} {rM : ℝ} {F : ActNums} {S : SeqDom} {n : ℕ} {hj : n + 1 ≤ S.k}
  {mw : ℕ} {hmw : mw ≤ (oldSeq S n).mM} {hC : RetainedBaseCells (oldSeq S n) mw} {γ CD : ℝ}
  {ΩD : Set (Tor (ellT S.L S.mT))} [Fact (S.IsWide ΩD)] (A : ActStep hG rM F hj hmw hC ΩD γ CD) {Sb : Set (Bd S n)}

namespace ActStep

section Int

variable {𝔸 : Type*} [NormedAddCommGroup 𝔸] [NormedSpace ℂ 𝔸] {Z : Finset (scaleGrid S n).Idx}

lemma fld_neg (x : Cix hG (A.u₀ Sb Z) → ℝ) : A.fld Sb Z (-x) = -A.fld Sb Z x := by
  funext μ y
  show ∑ c : LBond (TT), (if key S n (μ, y) = c.1 then cvec hG (A.u₀ Sb Z) (cV (-x)) c else 0) =
    -∑ c : LBond (TT), if key S n (μ, y) = c.1 then cvec hG (A.u₀ Sb Z) (cV x) c else 0
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  split_ifs with h
  · unfold cvec
    split_ifs with h2
    · rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      show ((-x (⟨c, h2⟩, a) : ℝ) : ℂ) • _ = -(((x (⟨c, h2⟩, a) : ℝ) : ℂ) • _)
      rw [Complex.ofReal_neg, neg_smul]
    · exact neg_zero.symm
  · exact neg_zero.symm

/-- **The reflection `A ↦ -A`** of the integrand. -/
theorem fI_neg (s : (scaleGrid S (n + 1)).Idx → ℂ) (q : Quad (TT) N) (Φ : Fd N S n → 𝔸) :
    A.fI Sb Z s q 0 (fun B => Φ (-B)) = A.fI Sb Z s q 0 Φ := by
  unfold fI
  rw [← integral_neg_eq_self (fun X => condI (A.Qs Sb Z s q) (A.Bs Sb Z s q *ᵥ cV X + 0) fun x => Φ (A.fld Sb Z x))
    (gam (Cix hG (A.uS Sb)))]
  refine integral_congr_ae (Eventually.of_forall fun X => ?_)
  have h1 : cV (-X) = -cV X := funext fun i => Complex.ofReal_neg _
  have h2 := condI_neg (A.Qs Sb Z s q) (A.Bs Sb Z s q *ᵥ cV (-X) + 0) fun x => Φ (A.fld Sb Z x)
  simp only [fld_neg] at h2
  refine Eq.trans ?_ h2
  show condI (A.Qs Sb Z s q) (A.Bs Sb Z s q *ᵥ cV X + 0) _ = _
  rw [h1, Matrix.mulVec_neg, add_zero, add_zero, neg_neg]

theorem fI_smul (s : (scaleGrid S (n + 1)).Idx → ℂ) (q : Quad (TT) N) (r : Cix hG (A.u₀ Sb Z) → ℂ) (c : ℂ)
    (Φ : Fd N S n → 𝔸) : A.fI Sb Z s q r (fun B => c • Φ B) = c • A.fI Sb Z s q r Φ := by
  unfold fI
  simp only [condI_smul]
  exact integral_smul _ _

/-- The integral depends on the integrand at the functions with values in `𝔤` only. -/
theorem fI_congr (s : (scaleGrid S (n + 1)).Idx → ℂ) (q : Quad (TT) N) (r : Cix hG (A.u₀ Sb Z) → ℂ) {Φ Φ' : Fd N S n → 𝔸}
    (h : ∀ B : Fd N S n, (∀ μ y, B μ y ∈ G.lie) → Φ B = Φ' B) : A.fI Sb Z s q r Φ = A.fI Sb Z s q r Φ' := by
  unfold fI
  simp only [fun x => h _ (A.fld_lie (Sb := Sb) (Z := Z) x)]

variable [CompleteSpace 𝔸] {cA CA Cr : ℝ} (hc : ActConst F N (Module.finrank ℝ (HS hG)) cA CA Cr)
  {W : Finset (scaleGrid S (n + 1)).Idx} (hW : coarseSet S hj Z ⊆ W) {κ : ℝ} (hκ : 0 ≤ κ)
  (hκM : 2 ^ 17 * κ ≤ F.δI * (S.L : ℝ) ^ S.mM)
  (hexp : CA * Real.exp (32 * κ) * Real.exp (-cA * (S.L : ℝ) ^ S.mM) ≤ cA * (((S.L : ℝ) ^ S.mM) ^ (4 : ℕ))⁻¹)
  {U : Config N (SequenceAverages.N0 (TT))} (hU : ∀ μ x, U μ x ∈ G.carrier) (hSb : Sb ⊆ bStarO S n)

include hc hW hκ hκM hexp hU hSb in
/-- **Linearity in the integrand.** -/
theorem fI_lin {s : (scaleGrid S (n + 1)).Idx → ℂ} (hs0 : ∀ C, C ∉ W → s C = 0)
    (hs : ∀ C, C ∉ coarseSet S hj Z → ‖s C‖ ≤ Real.exp κ) {w : QuadCoord hG (S := TT)} (hw : A.AdmT W CA U w)
    {Φ Φ₁ Φ₂ : Fd N S n → 𝔸} (h₁m : LieMeas (G := G) Φ₁) (h₂m : LieMeas (G := G) Φ₂) {K₁ K₂ : ℝ}
    (h₁ : Grow (G := G) Φ₁ K₁ (alpG N cA ((S.L : ℝ) ^ S.mM))) (h₂ : Grow (G := G) Φ₂ K₂ (alpG N cA ((S.L : ℝ) ^ S.mM)))
    {c : ℂ} (hΦ : ∀ B : Fd N S n, (∀ μ y, B μ y ∈ G.lie) → Φ B = Φ₁ B + c • Φ₂ B) (r : Cix hG (A.u₀ Sb Z) → ℂ) :
    A.fI Sb Z s (pt hG U w) r Φ = A.fI Sb Z s (pt hG U w) r Φ₁ + c • A.fI Sb Z s (pt hG U w) r Φ₂ := by
  obtain ⟨η, b, b₂, τ, hη0, hα, hτ, hτ4, hcard, hCr, hall⟩ := A.forms hc hW hκ hκM hexp hU hSb
  obtain ⟨hQ, hB, hB₂⟩ := hall s hs0 hs w hw
  have hα0 := alpG_nonneg (N := N) hc.1.le ((S.L : ℝ) ^ S.mM)
  have hq : 0 < 1 / 4 * F.γf := by linarith only [F.γf_pos]
  have m1 := A.fld_meas (Sb := Sb) (Z := Z) h₁m
  have m2 := A.fld_meas (Sb := Sb) (Z := Z) h₂m
  have g1 := A.fld_grow (Sb := Sb) (Z := Z) hα0 h₁
  have g2 := A.fld_grow (Sb := Sb) (Z := Z) hα0 h₂
  have i1 := (condI_integral_le hQ hq hα0 hα hη0 _ m1 g1 (A.Bs Sb Z s (pt hG U w)) r hB hB₂ hτ hτ4).1
  have i2 := (condI_integral_le hQ hq hα0 hα hη0 _ m2 g2 (A.Bs Sb Z s (pt hG U w)) r hB hB₂ hτ hτ4).1
  rw [A.fI_congr s _ r hΦ]
  unfold fI
  simp only [condI_lin hQ hq hα0 hα hη0 m1 m2 g1 g2]
  exact (integral_add i1 (i2.smul c)).trans (congrArg _ (integral_smul _ _))

end Int

end ActStep

variable {Λ : Finset (scaleGrid S (n + 1)).Idx} {Pr : Type*} [NormedAddCommGroup Pr] [NormedSpace ℂ Pr] {𝓛 : Set Pr}
  {𝔸 : Type*} [NormedCommRing 𝔸] [NormedAlgebra ℂ 𝔸] {Gm : Type*} {κ E₀ εV t : ℝ}

/-- The function `f_{𝐃,P}` as a function of the set `Z_0`. -/
lemma fPair_eq (d : FluctData G S n Λ Sb 𝓛 𝔸 Gm κ E₀ εV t) (𝔊' : Finset Gm) (Z : Finset (scaleGrid S (n + 1)).Idx)
    (𝔠 : Finset (Finset (scaleGrid S n).Idx) → Finset (Bd S n) → Fd N S n → ℂ)
    (r : ∀ Z₀ : Finset (scaleGrid S n).Idx, ((scaleGrid S (n + 1)).Idx → ℂ) → Pr → Cix hG (A.u₀ Sb Z₀) → ℂ)
    (q : Quad (TT) N) (l : Pr) (D : Finset (Finset (scaleGrid S n).Idx)) (P : Finset (Bd S n))
    (s : (scaleGrid S (n + 1)).Idx → ℂ) : A.fPair d 𝔊' Z 𝔠 r q l D P s =
      (fun Z₀ => A.fI Sb Z₀ (A.ext0 Z₀ Z s) q (r Z₀ s l) (d.actTerm 𝔊' l D (𝔠 D P))) (d.Z0 𝔊' D P) := rfl

/-- **The reflection of the field** changes an activity by the factor of the integrands. -/
theorem actHc_sign (d : FluctData G S n Λ Sb 𝓛 𝔸 Gm κ E₀ εV t) (𝔊' : Finset Gm) (Z : Finset (scaleGrid S (n + 1)).Idx)
    (𝔠 : Finset (Finset (scaleGrid S n).Idx) → Finset (Bd S n) → Fd N S n → ℂ) (q : Quad (TT) N) {l l' : Pr} (ε : ℂ)
    (h : ∀ p ∈ d.pairs hj 𝔊' Z, ∀ B : Fd N S n, (∀ μ y, B μ y ∈ G.lie) →
      d.actTerm 𝔊' l' p.1 (𝔠 p.1 p.2) (-B) = ε • d.actTerm 𝔊' l p.1 (𝔠 p.1 p.2) B) :
    A.actHc d 𝔊' Z 𝔠 (fun _ _ _ => 0) q l' = ε • A.actHc d 𝔊' Z 𝔠 (fun _ _ _ => 0) q l := by
  unfold ActStep.actHc FluctData.actSum
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun p hp => ?_
  have e : A.fPair d 𝔊' Z 𝔠 (fun _ _ _ => 0) q l' p.1 p.2 = fun s => ε • A.fPair d 𝔊' Z 𝔠 (fun _ _ _ => 0) q l p.1 p.2 s :=
    funext fun s => by
      rw [fPair_eq, fPair_eq]
      show A.fI Sb _ _ q 0 _ = ε • A.fI Sb _ _ q 0 _
      rw [← A.fI_neg, ← A.fI_smul]
      exact A.fI_congr _ _ _ (h p hp)
  rw [e, ParamExp.term_smul, smul_comm]

variable [NormOneClass 𝔸] [CompleteSpace 𝔸] [FiniteDimensional ℂ Pr] {cA CA Cr : ℝ}
  (hc : ActConst F N (Module.finrank ℝ (HS hG)) cA CA Cr) (hcond : ActCond F S cA CA κ εV t)
  {U : Config N (SequenceAverages.N0 (TT))} (hU : ∀ μ x, U μ x ∈ G.carrier) (hSb : Sb ⊆ bStarO S n) (h𝓛 : IsOpen 𝓛)
  {Z : Finset (scaleGrid S (n + 1)).Idx} {w : Pr → QuadCoord hG (S := TT)} (hw : AnalyticOnNhd ℂ w 𝓛)
  (hadm : ∀ l ∈ 𝓛, A.AdmT Z CA U (w l)) {𝔊' : Finset Gm}

include hc hcond hU hSb h𝓛 hw hadm in
/-- The functions `f_{𝐃,P}` are holomorphic in the parameters on a polydisc of a radius larger than one. -/
lemma fPair_param (d : FluctData G S n Λ Sb 𝓛 𝔸 Gm κ E₀ εV t) {𝔠 : Finset (Finset (scaleGrid S n).Idx) → Finset (Bd S n) → Fd N S n → ℂ}
    {r : ∀ Z₀ : Finset (scaleGrid S n).Idx, ((scaleGrid S (n + 1)).Idx → ℂ) → Pr → Cix hG (A.u₀ Sb Z₀) → ℂ}
    (hr : ∀ Z₀, coarseSet S hj Z₀ ⊆ Z → ∃ ϱ, ∀ p ∈ polyO hj κ 𝓛 Z₀ Z, nsq (reV (r Z₀ p.1 p.2)) + nsq (imV (r Z₀ p.1 p.2)) ≤ ϱ)
    (hra : ∀ Z₀, coarseSet S hj Z₀ ⊆ Z → ∀ i,
      AnalyticOnNhd ℂ (fun p : ((scaleGrid S (n + 1)).Idx → ℂ) × Pr => r Z₀ p.1 p.2 i) (polyO hj κ 𝓛 Z₀ Z))
    {D : Finset (Finset (scaleGrid S n).Idx)} {P : Finset (Bd S n)} (hD : ∀ Y ∈ D, Meets Λ Y)
    (hsub : coarseSet S hj (d.Z0 𝔊' D P) ⊆ Z) {Kc : ℝ} (h𝔠 : IsFactor d 𝔊' D (gam2 cA ((S.L : ℝ) ^ S.mM)) (𝔠 D P) Kc)
    {l : Pr} (hl : l ∈ 𝓛) (s : (scaleGrid S (n + 1)).Idx → ℂ) (hs : ∀ C, ‖s C‖ < Real.exp (4 * κ + 1)) :
    AnalyticAt ℂ (A.fPair d 𝔊' Z 𝔠 r (pt hG U (w l)) l D P) s := by
  obtain ⟨ϱ, hϱ⟩ := hr _ hsub
  have h1 := (actHc_term A d hc hcond hU hSb h𝓛 hw hadm hD h𝔠 hsub hϱ (hra _ hsub)).2 (s, l) ⟨fun C _ _ => hs C, hl⟩
  exact AnalyticAt.comp (g := fun p : ((scaleGrid S (n + 1)).Idx → ℂ) × Pr => A.fPair d 𝔊' Z 𝔠 r (pt hG U (w p.2)) p.2 D P p.1)
    (f := fun s : (scaleGrid S (n + 1)).Idx → ℂ => (s, l)) h1 (analyticAt_id.prod analyticAt_const)

include hc hcond hU hSb h𝓛 hw hadm in
/-- **The activities are linear** in the factors `𝔠_{𝐃,P}` and in the marked factors. -/
theorem actHc_lin (d d₁ d₂ : FluctData G S n Λ Sb 𝓛 𝔸 Gm κ E₀ εV t) (hD₁ : d₁.D = d.D) (hD₂ : d₂.D = d.D)
    {𝔠 𝔠₁ 𝔠₂ : Finset (Finset (scaleGrid S n).Idx) → Finset (Bd S n) → Fd N S n → ℂ}
    {r : ∀ Z₀ : Finset (scaleGrid S n).Idx, ((scaleGrid S (n + 1)).Idx → ℂ) → Pr → Cix hG (A.u₀ Sb Z₀) → ℂ}
    (hr : ∀ Z₀, coarseSet S hj Z₀ ⊆ Z → ∃ ϱ, ∀ p ∈ polyO hj κ 𝓛 Z₀ Z, nsq (reV (r Z₀ p.1 p.2)) + nsq (imV (r Z₀ p.1 p.2)) ≤ ϱ)
    (hra : ∀ Z₀, coarseSet S hj Z₀ ⊆ Z → ∀ i,
      AnalyticOnNhd ℂ (fun p : ((scaleGrid S (n + 1)).Idx → ℂ) × Pr => r Z₀ p.1 p.2 i) (polyO hj κ 𝓛 Z₀ Z))
    (h𝔠 : ∀ p ∈ d.pairs hj 𝔊' Z, ∃ Kc, IsFactor d 𝔊' p.1 (gam2 cA ((S.L : ℝ) ^ S.mM)) (𝔠 p.1 p.2) Kc)
    (h𝔠₁ : ∀ p ∈ d.pairs hj 𝔊' Z, ∃ Kc, IsFactor d₁ 𝔊' p.1 (gam2 cA ((S.L : ℝ) ^ S.mM)) (𝔠₁ p.1 p.2) Kc)
    (h𝔠₂ : ∀ p ∈ d.pairs hj 𝔊' Z, ∃ Kc, IsFactor d₂ 𝔊' p.1 (gam2 cA ((S.L : ℝ) ^ S.mM)) (𝔠₂ p.1 p.2) Kc) {l : Pr} (hl : l ∈ 𝓛)
    {c : ℂ} (h : ∀ p ∈ d.pairs hj 𝔊' Z, ∀ B : Fd N S n, (∀ μ y, B μ y ∈ G.lie) →
      d.actTerm 𝔊' l p.1 (𝔠 p.1 p.2) B = d₁.actTerm 𝔊' l p.1 (𝔠₁ p.1 p.2) B + c • d₂.actTerm 𝔊' l p.1 (𝔠₂ p.1 p.2) B) :
    A.actHc d 𝔊' Z 𝔠 r (pt hG U (w l)) l =
      A.actHc d₁ 𝔊' Z 𝔠₁ r (pt hG U (w l)) l + c • A.actHc d₂ 𝔊' Z 𝔠₂ r (pt hG U (w l)) l := by
  have hκ1 := kap_ge hcond.κ10
  have hY₁ : d₁.Y0 𝔊' = d.Y0 𝔊' := by unfold FluctData.Y0; rw [hD₁]
  have hY₂ : d₂.Y0 𝔊' = d.Y0 𝔊' := by unfold FluctData.Y0; rw [hD₂]
  have hZ₁ : d₁.Z0 𝔊' = d.Z0 𝔊' := by unfold FluctData.Z0; rw [hY₁]
  have hZ₂ : d₂.Z0 𝔊' = d.Z0 𝔊' := by unfold FluctData.Z0; rw [hY₂]
  have hp₁ : d₁.pairs hj 𝔊' Z = d.pairs hj 𝔊' Z := by unfold FluctData.pairs; rw [hY₁, hZ₁]
  have hp₂ : d₂.pairs hj 𝔊' Z = d.pairs hj 𝔊' Z := by unfold FluctData.pairs; rw [hY₂, hZ₂]
  unfold ActStep.actHc FluctData.actSum
  rw [hp₁, hp₂, hZ₁, hZ₂, Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p hp => ?_
  obtain ⟨-, hD, -, -, hcov⟩ := Finset.mem_filter.1 hp
  obtain ⟨K, hK⟩ := h𝔠 p hp
  obtain ⟨K₁, hK₁⟩ := h𝔠₁ p hp
  obtain ⟨K₂, hK₂⟩ := h𝔠₂ p hp
  have hR : 1 < Real.exp (4 * κ + 1) := Real.one_lt_exp_iff.2 (by linarith only [hκ1])
  have a0 := fPair_param A hc hcond hU hSb h𝓛 hw hadm d hr hra hD hcov.1 hK hl
  have a1 := fPair_param A hc hcond hU hSb h𝓛 hw hadm d₁ hr hra hD (by rw [hZ₁]; exact hcov.1) hK₁ hl
  have a2 := fPair_param A hc hcond hU hSb h𝓛 hw hadm d₂ hr hra hD (by rw [hZ₂]; exact hcov.1) hK₂ hl
  have e : ∀ s : (scaleGrid S (n + 1)).Idx → ℂ, (∀ C, ‖s C‖ < Real.exp (4 * κ + 1)) →
      A.fPair d 𝔊' Z 𝔠 r (pt hG U (w l)) l p.1 p.2 s = A.fPair d₁ 𝔊' Z 𝔠₁ r (pt hG U (w l)) l p.1 p.2 s +
        c • A.fPair d₂ 𝔊' Z 𝔠₂ r (pt hG U (w l)) l p.1 p.2 s := fun s hs => by
    have hκ : 2 ^ 9 * (6 * Real.log 2 + 1) ≤ κ := by
      have : 0 < Real.log 2 := Real.log_pos (by norm_num)
      linarith only [hcond.κ10, this]
    have h1κ : 1 ≤ κ := by linarith only [hκ1]
    rw [fPair_eq, fPair_eq, fPair_eq, hZ₁, hZ₂]
    have h3 : (s, l) ∈ polyO hj κ 𝓛 (d.Z0 𝔊' p.1 p.2) Z := ⟨fun C _ _ => hs C, hl⟩
    obtain ⟨h4, h5⟩ := polyO_ext0 A h3
    exact A.fI_lin hc hcov.1 (by linarith only [hκ1]) hcond.κM hcond.exp hU hSb h4 h5 (hadm l hl)
      (d₁.actTerm_meas hcond.t0 𝔊' hl hD hK₁) (d₂.actTerm_meas hcond.t0 𝔊' hl hD hK₂)
      (actTerm_grow A d₁ hc hκ h1κ hcond.εV0 hcond.t0 hcond.εA hD hl hK₁)
      (actTerm_grow A d₂ hc hκ h1κ hcond.εV0 hcond.t0 hcond.εA hD hl hK₂) (h p hp) _
  have a12 : ∀ s : (scaleGrid S (n + 1)).Idx → ℂ, (∀ C, ‖s C‖ < Real.exp (4 * κ + 1)) →
      AnalyticAt ℂ (fun s => A.fPair d₁ 𝔊' Z 𝔠₁ r (pt hG U (w l)) l p.1 p.2 s +
        c • A.fPair d₂ 𝔊' Z 𝔠₂ r (pt hG U (w l)) l p.1 p.2 s) s := fun s hs => by
    have h2 : AnalyticAt ℂ (fun s => c • A.fPair d₂ 𝔊' Z 𝔠₂ r (pt hG U (w l)) l p.1 p.2 s) s := analyticAt_const.smul (f := fun _ => c) (a2 s hs)
    exact (a1 s hs).add h2
  rw [ParamExp.term_congr_on _ _ hR a0 a12 fun s hs _ => e s hs]
  rw [ParamExp.term_lin _ _ hR c a1 a2, smul_add, smul_comm c]

/-! ### `lem:activity-parameters`(i) -/

omit [NeZero N] [NormOneClass 𝔸] [CompleteSpace 𝔸] [FiniteDimensional ℂ Pr] in
lemma cut_neg (R : Set (Bd S n)) (B : Fd N S n) : cut R (-B) = -cut R B := by
  funext μ y
  show (if (μ, y) ∈ R then -B μ y else 0) = -(if (μ, y) ∈ R then B μ y else 0)
  split_ifs
  · rfl
  · exact neg_zero.symm

omit [NormOneClass 𝔸] [CompleteSpace 𝔸] [FiniteDimensional ℂ Pr] in
/-- **`lem:activity-parameters`(i) for the activities**, at a fixed quadruple. -/
theorem actH_sign (d : FluctData G S n Λ Sb 𝓛 𝔸 Gm κ E₀ εV t) (ht : 0 < t) {l l' : Pr} (εg : Gm → ℂ)
    (hχ : ∀ b X, X ∈ G.lie → d.χ b (-X) = d.χ b X)
    (hV : ∀ Y, Meets Λ Y → ∀ B ∈ SmallFd G (S₀ S n Sb Y) t, d.V Y l' (-B) = d.V Y l B)
    (hX : ∀ g, ∀ B ∈ SmallFd G (S₀ S n Sb (d.D g)) t, d.X g l' (-B) = εg g • d.X g l B) (𝔊' : Finset Gm)
    (Z : Finset (scaleGrid S (n + 1)).Idx) (q : Quad (TT) N) :
    A.actH d 𝔊' Z q l' = (∏ g ∈ 𝔊', εg g) • A.actH d 𝔊' Z q l := by
  refine actHc_sign A d 𝔊' Z (d.cutF 𝔊') q _ fun p hp B hB => ?_
  have hD := (Finset.mem_filter.1 hp).2.1
  have hc : d.cutF 𝔊' p.1 p.2 (-B) = d.cutF 𝔊' p.1 p.2 B := by
    have h1 : ∀ b : Bd S n, d.χ b ((-B) b.1 b.2) = d.χ b (B b.1 b.2) := fun b => hχ b _ (hB _ _)
    unfold FluctData.cutF
    simp only [h1]
  unfold FluctData.actTerm
  rw [hc]
  by_cases hs : ∃ b ∈ S₀ S n Sb (d.Y0 𝔊' p.1), t ≤ ‖B b.1 b.2‖
  · have h0 : d.cutF 𝔊' p.1 p.2 B = 0 := (d.cutF_factor ht le_rfl 𝔊' p.1 p.2).zero B hB hs
    rw [h0, zero_smul, zero_smul, smul_zero]
  · push Not at hs
    obtain ⟨h1, h2⟩ := d.small_parts ht 𝔊' p.1 hB hs
    have e1 : d.mayer l' p.1 (-B) = d.mayer l p.1 B := Finset.prod_congr rfl fun Y hY => by
      rw [cut_neg, hV Y (hD Y hY) _ (h1 Y hY)]
    have e2 : ∏ g ∈ 𝔊', d.X g l' (cut (S₀ S n Sb (d.D g)) (-B)) =
        (∏ g ∈ 𝔊', εg g) • ∏ g ∈ 𝔊', d.X g l (cut (S₀ S n Sb (d.D g)) B) := by
      rw [← Finset.prod_smul]
      exact Finset.prod_congr rfl fun g hg => by rw [cut_neg, hX g _ (h2 g hg)]
    rw [e1, e2, smul_comm _ (∏ g ∈ 𝔊', εg g), smul_comm _ (∏ g ∈ 𝔊', εg g)]

include hc hcond hU hSb h𝓛 hw in
/-- **`lem:activity-parameters`(i) for the fluctuation integral** at the background. -/
theorem bgInt_sign (d : FluctData G S n Λ Sb 𝓛 𝔸 Gm κ E₀ εV t) (hadm : ∀ l ∈ 𝓛, A.AdmT Finset.univ CA U (w l)) {l l' : Pr}
    (hl : l ∈ 𝓛) (hl' : l' ∈ 𝓛) (hwl : w l' = w l) {σ : CoordSetting G (r0 (hS S) rM) (hS S) S.mT S.k n}
    (h : A.Bg Sb (pt hG U (w l)) σ) (εg : Gm → ℂ) (hχ : ∀ b X, X ∈ G.lie → d.χ b (-X) = d.χ b X)
    (hV : ∀ Y, Meets Λ Y → ∀ B ∈ SmallFd G (S₀ S n Sb Y) t, d.V Y l' (-B) = d.V Y l B)
    (hX : ∀ g, ∀ B ∈ SmallFd G (S₀ S n Sb (d.D g)) t, d.X g l' (-B) = εg g • d.X g l B) (𝔊' : Finset Gm) :
    A.bgInt d 𝔊' (pt hG U (w l')) σ l' = (∏ g ∈ 𝔊', εg g) • A.bgInt d 𝔊' (pt hG U (w l)) σ l := by
  rw [bgInt_eq A d hc hcond hU hSb h𝓛 hw hadm hl h 𝔊', bgInt_eq A d hc hcond hU hSb h𝓛 hw hadm hl' (by rw [hwl]; exact h) 𝔊',
    smul_add, Finset.smul_sum, hwl]
  refine congrArg₂ _ ?_ (Finset.sum_congr rfl fun Z _ => actH_sign A d hcond.t0 εg hχ hV hX 𝔊' Z _)
  split_ifs with h0
  · rw [h0, Finset.prod_empty, one_smul]
  · exact (smul_zero _).symm

end WalkFamilies

end CoreLean

end
