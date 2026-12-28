module

public import CoreLean.WilsonLoop.Core.InnerLink

@[expose] public section

/-!
# The inner integral at the background, for the functions on the bonds of the unit lattice

Core `prop:inner-background`: `ActStep.inner_background` with the form, the mean, the cut-offs, and the Lebesgue integral of a step, that is, for the
functions on `𝖻^*(Λ)` with values in `𝔤`, the form `unitRealForm`, and the mean `unitInnerMean` of `lem:gaussian-splitting`.
-/

open Set MeasureTheory
open scoped Classical Matrix Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal PartitionUnity MultiscaleAverages
  RetainedGauge RetainedUnit SequenceOperators CompressedInverse ConcretePairing RetainedSmallField GaugeGroup ComplexGauss Contracted Contracted.Grid
open CoreLean.WilsonLoop (StepForms unitRealForm unitInnerMean lieForm)

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

set_option hygiene false in
local notation "TT" => walkSeq S n mw hmw hC

variable {G : GaugeGroup N} {hG : G.LieInput} {rM : ℝ} {F : ActNums} {S : SeqDom} {n : ℕ} {hj : n + 1 ≤ S.k}
  {mw : ℕ} {hmw : mw ≤ (oldSeq S n).mM} {hC : RetainedBaseCells (oldSeq S n) mw} {γ CD : ℝ}
  {L m : ℕ} [NeZero (L * m)] (e : nn (hS S) S.mT S.k n = L * m)

namespace ActStep

variable {ΩD : Set (Tor (ellT S.L S.mT))} [Fact (S.IsWide ΩD)] (A : ActStep hG rM F hj hmw hC ΩD γ CD) {T T' : Finset (Fin 4 × Site (L * m))} {Sb : Set (Bd S n)} {d : StepForms hG (L * m)}
  {Φ : Quad (TT) N} {σ : CoordSetting G (r0 (hS S) rM) (hS S) S.mT S.k n} {Λ : Finset (scaleGrid S (n + 1)).Idx} {r : ℝ}

theorem dataOf_add (B B' : T → LieSpace hG) : A.dataOf e T (B + B') = A.dataOf e T B + A.dataOf e T B' := funext fun c => by
  by_cases h : ∃ b : Bd S n, key S n b = c.1
  · obtain ⟨b, hb⟩ := h
    have h1 : ∀ B : T → LieSpace hG, A.dataOf e T B c = lieForm hG T B b.1 (b.2.cast e) := fun B => (A.lif_of_key _ hb).trans (formOf_apply e B b)
    rw [Pi.add_apply, h1, h1, h1, map_add]; rfl
  · have h1 : ∀ B : T → LieSpace hG, A.dataOf e T B c = 0 := fun B => Finset.sum_eq_zero fun b _ => ite_eq_right fun hb => h ⟨b, hb⟩
    rw [Pi.add_apply, h1, h1, h1, add_zero]

/-- The Gaussian exponent is the form of the unit lattice. -/
theorem gaussExp_dataOf (hL : IsFormLink hG e ΩD d Φ.U Φ.J σ) (hSb : bondsOf (S := S) e T ⊆ bStarO S n) (h : A.Bg (bondsOf e T) Φ σ) (B : T → LieSpace hG) :
    gaussExp hG (bondsOf e T) ΩD Φ σ (A.dataOf e T B) = -(unitRealForm hG d T B : ℂ) / 2 := by
  have h1 : unitRealForm hG d T B = QuadraticMap.associated (unitRealForm hG d T) B B := (QuadraticMap.associated_eq_self_apply ℝ _ B).symm
  unfold gaussExp
  rw [sum_ntr_eq_formB ((mem_realOn hG).1 (A.dataOf_mem e B)).2 (h.real _ (A.dataOf_mem e B)), ← A.associated_unitRealForm e hL hSb h, ← h1]
  ring

/-- The field of the coordinates is the form of the data. -/
theorem formOfDataL_cvec (hSb : Sb ⊆ bStarO S n) (x : Cix hG (A.uS Sb) → ℝ) :
    formOfDataL S n Sb (cvec hG (A.uS Sb) (cV x)) = (fldR hG (A.uS Sb) x : Fd N S n) := by
  funext μ z
  by_cases hb : ((μ, z) : Bd S n) ∈ Sb
  · refine (formOfDataL_of_mem (Nat.lt_of_succ_le hj) (fun b hb => (hSb hb).1) _ (b := (μ, z)) hb).trans ?_
    exact (congrFun (A.lif_fldR x) _).symm.trans (A.lif_of_key _ (b := (μ, z)) rfl)
  · exact (formOfDataL_of_not _ (b := (μ, z)) hb).trans (A.fldR_off hSb x (b := (μ, z)) hb).symm

variable {Pr : Type*} [NormedAddCommGroup Pr] [NormedSpace ℂ Pr] {𝓛 : Set Pr} {κ E₀ ε t : ℝ}

/-- **`prop:inner-background`** (Core, `eq:inner-background`) for the functions on `𝖻^*(Λ)`: the inner integral at an outer field `B`, with the cut-offs
`‖X(b)‖ < t` and an exponent which is a constant and a sum of potentials below the cut-offs, is the Gaussian integral times the exponential of the constant,
the quadratic terms of the tail, and the local terms of the fluctuation integral. -/
theorem integral_inner [FiniteDimensional ℂ Pr] {CA T₂ η : ℝ} {U : Config N (SequenceAverages.N0 (TT))} {w : Pr → QuadCoord hG (S := TT)}
    {f : Pr → LBond (TT) → Matrix (Fin N) (Fin N) ℂ} (hTT : T' ⊆ T) (hT : bondsOf (S := S) e T = bStarO S n)
    (h : A.IsInnerSystem (bondsOf e T') r Finset.univ 𝓛 CA t T₂ η U w f) (hγr : 0 ≤ F.γr)
    (hSΛ : ∀ b ∈ bondsOf (S := S) e T', levelPoint S n b.2 ∈ gset S (n + 1) Λ) {cA Cr εV' : ℝ}
    (hc : ActConst F N (Module.finrank ℝ (HS hG)) cA CA Cr) {V₀ : Finset (scaleGrid S n).Idx → Pr → Fd N S n → ℂ} (ht : 0 < t) (hη : 0 ≤ η)
    (hP : IsPot G Λ (bondsOf e T') 𝓛 κ E₀ ε (5 / 3 * t) (A.innerV (bondsOf e T') r Finset.univ U w f V₀)) (hcond : ActCond F S cA CA κ εV' (4 / 3 * t))
    (hsh : ∀ μ : Fd N S n, (∀ κ y, μ κ y ∈ G.lie) → (∀ κ y, ‖μ κ y‖ ≤ 1 / 3 * t) → (potData ht hP).ShiftBd μ εV')
    (hθ : thM F N Cr ((S.L : ℝ) ^ S.mM) η ≤ 1) (hκ₂ : 10 * PolymerGrid.kappa2 ≤ κ)
    (hε : 2 ^ 11 * epsHm cA E₀ εV' κ S.L ((S.L : ℝ) ^ S.mM) t (thM F N Cr ((S.L : ℝ) ^ S.mM) η) ≤
      PolymerGrid.c7 * Real.exp (-(33 / 10 * κ))) {l : Pr} (hl : l ∈ 𝓛) (hB : A.Bg (bondsOf e T') (pt hG U (w l)) σ)
    (hB' : A.Bg (bStarO S n) (pt hG U (w l)) σ) (hL : IsFormLink hG e ΩD d (pt hG U (w l)).U (pt hG U (w l)).J σ)
    {B : T → LieSpace hG} (hB0 : ∀ b : T, b.1 ∈ T' → B b = 0) (hf : f l = A.dataOf e T B)
    {Θ : (T' → LieSpace hG) → ℂ} {Θo : ℂ} (hΘ : ∀ X, (∀ b, ‖(LieSpace.val (X b) : Matrix (Fin N) (Fin N) ℂ)‖ < t) →
      Θ X = Θo + ∑ Y ∈ Finset.univ.filter (Meets Λ), V₀ Y l (cut (S₀ S n (bondsOf e T') Y) (formOf e T' X))) :
    ∫ X : T' → LieSpace hG, (∏ b, if ‖(LieSpace.val (X b) : Matrix (Fin N) (Fin N) ℂ)‖ < t then (1 : ℝ) else 0) •
        Complex.exp (-(unitRealForm hG d T' (X + unitInnerMean hG d hTT B) : ℂ) / 2 + Θ X) =
      ((∫ X : T' → LieSpace hG, Real.exp (-unitRealForm hG d T' X / 2) : ℝ) : ℂ) *
        Complex.exp (Θo + (∑ Y, A.tailOuterPot (bondsOf e T') r Y (pt hG U (w l)) (f l) +
          ∑ X ∈ Finset.univ.filter fun X => (scaleGrid S (n + 1)).Conn X, A.innerE (bondsOf e T') r Finset.univ U w f ht hP l X)) := by
  have hSb : bondsOf (S := S) e T' ⊆ bStarO S n := fun b hb => hT ▸ (hTT hb : b ∈ bondsOf (S := S) e T)
  have hO : bondsOf (S := S) e T' ⊆ bO S n := fun b hb => (hSb hb).1
  have ha := A.isInnerMean_dataOf e hL hTT hT hB hB' hB0
  rw [← hf] at ha
  have key := A.inner_background h hγr hSb hSΛ hc ht hη hP hcond hsh hθ hκ₂ hε hl hB hB'
    (fun c => hf ▸ ((mem_realOn hG).1 (A.dataOf_mem e B)).2 c) ha
  -- the integrand as a function of the data
  obtain ⟨Fu, hFu⟩ : ∃ Fu : (LBond (TT) → Matrix (Fin N) (Fin N) ℂ) → ℂ, Fu = fun μ =>
      Complex.exp (gaussExp hG (bondsOf e T') ΩD (pt hG U (w l)) σ (μ + A.dataOf e T' (unitInnerMean hG d hTT B))) *
        (((∏ b ∈ Finset.univ.filter (· ∈ bondsOf (S := S) e T'), if ‖formOfDataL S n (bondsOf e T') μ b.1 b.2‖ < t then (1 : ℝ) else 0 : ℝ) : ℂ) *
          Complex.exp (∑ Y ∈ Finset.univ.filter (Meets Λ), V₀ Y l (cut (S₀ S n (bondsOf e T') Y) (formOfDataL S n (bondsOf e T') μ)))) := ⟨_, rfl⟩
  have hprod : ∀ X : T' → LieSpace hG, (∏ b ∈ Finset.univ.filter (· ∈ bondsOf (S := S) e T'), if ‖formOf (S := S) e T' X b.1 b.2‖ < t then (1 : ℝ) else 0) =
      ∏ b, if ‖(LieSpace.val (X b) : Matrix (Fin N) (Fin N) ℂ)‖ < t then (1 : ℝ) else 0 := fun X => by
    refine Finset.prod_bij (fun b hb => ⟨(b.1, b.2.cast e), (Finset.mem_filter.1 hb).2⟩) (fun _ _ => Finset.mem_univ _) (fun b _ b' _ h => ?_)
      (fun b _ => ⟨(b.1.1, b.1.2.cast e.symm), Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, ?_⟩) fun b hb => ?_
    · have h1 : (b.1, b.2.cast e) = (b'.1, b'.2.cast e) := congrArg Subtype.val h
      exact Prod.ext (Prod.ext_iff.1 h1).1 (Site.cast_injective e (Prod.ext_iff.1 h1).2)
    · show (b.1.1, (b.1.2.cast e.symm).cast e) ∈ T'
      rw [Site.cast_cast]; exact b.2
    · refine Subtype.ext ?_
      show (b.1.1, (b.1.2.cast e.symm).cast e) = b.1
      rw [Site.cast_cast]; rfl
    · rw [formOf_of_mem e X (Finset.mem_filter.1 hb).2]
  have h1 : ∀ X : T' → LieSpace hG, (∏ b, if ‖(LieSpace.val (X b) : Matrix (Fin N) (Fin N) ℂ)‖ < t then (1 : ℝ) else 0) •
      Complex.exp (-(unitRealForm hG d T' (X + unitInnerMean hG d hTT B) : ℂ) / 2 + Θ X) = Fu (A.dataOf e T' X) * Complex.exp Θo := fun X => by
    rw [hFu]
    beta_reduce
    rw [← A.dataOf_add, A.gaussExp_dataOf e hL hSb hB, A.formOfDataL_dataOf e hO, hprod, Complex.real_smul]
    by_cases hX : ∀ b, ‖(LieSpace.val (X b) : Matrix (Fin N) (Fin N) ℂ)‖ < t
    · rw [hΘ X hX, Complex.exp_add, Complex.exp_add]; ring
    · push Not at hX
      obtain ⟨b, hb⟩ := hX
      rw [Finset.prod_eq_zero (Finset.mem_univ b) (ite_eq_right (not_lt.2 hb)), Complex.ofReal_zero]; ring
  have h2 : ∀ x : EuclideanSpace ℝ (Cix hG (A.uS (bondsOf e T'))), Fu (cvec hG (A.uS (bondsOf e T')) (cV (WithLp.ofLp x))) =
      Complex.exp (gaussExp hG (bondsOf e T') ΩD (pt hG U (w l)) σ (cvec hG (A.uS (bondsOf e T')) (cV (WithLp.ofLp x)) +
        A.dataOf e T' (unitInnerMean hG d hTT B))) *
        (((∏ b ∈ Finset.univ.filter (· ∈ bondsOf e T'), if ‖(fldR hG (A.uS (bondsOf e T')) (WithLp.ofLp x) : Fd N S n) b.1 b.2‖ < t then (1 : ℝ) else 0 : ℝ) : ℂ) *
          Complex.exp (∑ Y ∈ Finset.univ.filter (Meets Λ), V₀ Y l (cut (S₀ S n (bondsOf e T') Y) (fldR hG (A.uS (bondsOf e T')) (WithLp.ofLp x))))) := fun x => by
    rw [hFu]
    exact congrArg (fun fd : Fd N S n => Complex.exp (gaussExp hG (bondsOf e T') ΩD (pt hG U (w l)) σ
      (cvec hG (A.uS (bondsOf e T')) (cV (WithLp.ofLp x)) + A.dataOf e T' (unitInnerMean hG d hTT B))) *
        (((∏ b ∈ Finset.univ.filter (· ∈ bondsOf e T'), if ‖fd b.1 b.2‖ < t then (1 : ℝ) else 0 : ℝ) : ℂ) *
          Complex.exp (∑ Y ∈ Finset.univ.filter (Meets Λ), V₀ Y l (cut (S₀ S n (bondsOf e T') Y) fd)))) (A.formOfDataL_cvec hSb (WithLp.ofLp x))
  -- the Gaussian integral
  have h3 : ∫ X : T' → LieSpace hG, Real.exp (-unitRealForm hG d T' X / 2) = ∫ x : EuclideanSpace ℝ (Cix hG (A.uS (bondsOf e T'))),
      Real.exp (-(1 / 2) * (WithLp.ofLp x ⬝ᵥ (mreal hG (ulpS S mw hmw hC (bondsOf e T')) (GB hG ΩD (pt hG U (w l)) σ (bondsOf e T')) *ᵥ WithLp.ofLp x))) := by
    refine Eq.trans (integral_congr_ae (Filter.Eventually.of_forall fun X => ?_)) ((A.integral_dataOf e hO fun μ =>
      (Complex.exp (gaussExp hG (bondsOf e T') ΩD (pt hG U (w l)) σ μ)).re).trans (integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)))
    · beta_reduce
      rw [A.gaussExp_dataOf e hL hSb hB, ← Complex.ofReal_re (Real.exp _), Complex.ofReal_exp]
      push_cast; rfl
    · beta_reduce
      rw [← A.gaussExp_cvec hB hSb, Complex.ofReal_re]
  rw [integral_congr_ae (Filter.Eventually.of_forall h1), integral_mul_const, A.integral_dataOf e hO Fu, integral_congr_ae (Filter.Eventually.of_forall h2),
    key, h3, Complex.exp_add Θo]
  ring

end ActStep

end WalkFamilies
end CoreLean

end
