module

public import CoreLean.WilsonLoop.Core.StepInnerIntegral
public import CoreLean.WilsonLoop.Core.InnerIntegral
public import CoreLean.WilsonLoop.Core.InnerCutoff
public import CoreLean.WilsonLoop.Core.StepLink

@[expose] public section

/-!
# The inner integral of a step at the background

Core `prop:inner-background`, `eq:inner-background`, for the inner integral `𝖨` of `def:inner-integral` (`BoundaryChangeStep.innerIntegral`).
-/

open Set MeasureTheory
open scoped Classical ENNReal Matrix Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

namespace WilsonLoop

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal PartitionUnity MultiscaleAverages RetainedGauge RetainedUnit
  SequenceOperators CompressedInverse ConcretePairing RetainedSmallField GaugeGroup WalkFamilies Cubes ComplexGauss Contracted Contracted.Grid

namespace HistoryTests.BoundaryChangeStep

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem} {H : HistoryTests C G}
  {eM₁ R₂ : ℕ} {n : ℕ} {ℓ : Label C n} {hk : n < C.k} {σ : ℓ.StepChoice hk} (S : H.BoundaryChangeStep eM₁ R₂ σ)
  (Λ : Finset (C.r (n + 1) hk).Idx)

/-- The sequence of domains of the new label, as a sequence of the walk setting. -/
abbrev seqDom : SeqDom := (ℓ.step σ S.hLR).toDomainSeq.toSeqDom

omit [NeZero N] in
/-- The two sizes of the lattice of the scale `n`. -/
theorem size_eq : nn (hS S.seqDom) S.seqDom.mT S.seqDom.k n = C.L * C.cellNum (n + 1) :=
  (ℓ.step σ S.hLR).toDomainSeq.nn_toSeqDom_eq_L_mul_cellNum hk

omit [NeZero N] in
/-- The bonds `𝖻^*(Ω_{n+1})` of a step in the two settings. -/
theorem bondsOf_unitBonds : bondsOf (S := S.seqDom) S.size_eq S.unitBonds = bStarO S.seqDom n := by
  have h := (ℓ.step σ S.hLR).toDomainSeq.bondsOf_unitStarBonds hk
  rw [show (ℓ.step σ S.hLR).toDomainSeq.Ω (n + 1) = (C.r (n + 1) hk).unionSites σ.region from ℓ.step_Ω_succ σ S.hLR] at h
  exact h

/-- The inner bonds of a step in the walk setting. -/
abbrev innerSet : Set (Bd S.seqDom n) :=
  bondsOf S.size_eq (σ.innerBonds Λ)

variable {rM : ℝ} {F : ActNums} {hj : n + 1 ≤ S.seqDom.k} {mw : ℕ} {hmw : mw ≤ (oldSeq S.seqDom n).mM}
  {hC : RetainedBaseCells (oldSeq S.seqDom n) mw} {γ CD : ℝ} {ΩD : Set (Tor (ellT S.seqDom.L S.seqDom.mT))}
  [Fact (S.seqDom.IsWide ΩD)] (A : ActStep S.P.hG rM F hj hmw hC ΩD γ CD)
  {s : CoordSetting G (r0 (hS S.seqDom) rM) (hS S.seqDom) S.seqDom.mT S.seqDom.k n}
  {Pr : Type*} [NormedAddCommGroup Pr] [NormedSpace ℂ Pr] {𝓛 : Set Pr} {κ E₀ ε t r : ℝ}

/-- **`prop:inner-background`** (Core, `eq:inner-background`): the inner integral of a step at an outer field below the threshold on `𝖻^∂(Λ)`. -/
theorem innerIntegral_eq [FiniteDimensional ℂ Pr] {CA T₂ η : ℝ} {U : Config N (SequenceAverages.N0 (walkSeq S.seqDom n mw hmw hC))}
    {w : Pr → QuadCoord S.P.hG (S := walkSeq S.seqDom n mw hmw hC)} {f : Pr → LBond (walkSeq S.seqDom n mw hmw hC) → Matrix (Fin N) (Fin N) ℂ}
    (h : A.IsInnerSystem (S.innerSet Λ) r Finset.univ 𝓛 CA t T₂ η U w f) (hγr : 0 ≤ F.γr) {Λ' : Finset (scaleGrid S.seqDom (n + 1)).Idx}
    (hSΛ : ∀ b ∈ S.innerSet Λ, levelPoint S.seqDom n b.2 ∈ gset S.seqDom (n + 1) Λ') {cA Cr εV' : ℝ}
    (hc : ActConst F N (Module.finrank ℝ (HS S.P.hG)) cA CA Cr) {V₀ : Finset (scaleGrid S.seqDom n).Idx → Pr → Fd N S.seqDom n → ℂ}
    (hη : 0 ≤ η) (ht : 0 < t)
    (hP : IsPot G Λ' (S.innerSet Λ) 𝓛 κ E₀ ε (5 / 3 * t) (A.innerV (S.innerSet Λ) r Finset.univ U w f V₀))
    (hcond : ActCond F S.seqDom cA CA κ εV' (4 / 3 * t))
    (hsh : ∀ μ : Fd N S.seqDom n, (∀ κ y, μ κ y ∈ G.lie) → (∀ κ y, ‖μ κ y‖ ≤ 1 / 3 * t) → (potData ht hP).ShiftBd μ εV')
    (hθ : thM F N Cr ((S.seqDom.L : ℝ) ^ S.seqDom.mM) η ≤ 1) (hκ₂ : 10 * PolymerGrid.kappa2 ≤ κ)
    (hε : 2 ^ 11 * epsHm cA E₀ εV' κ S.seqDom.L ((S.seqDom.L : ℝ) ^ S.seqDom.mM) t (thM F N Cr ((S.seqDom.L : ℝ) ^ S.seqDom.mM) η) ≤
      PolymerGrid.c7 * Real.exp (-(33 / 10 * κ))) {l : Pr} (hl : l ∈ 𝓛) (hB : A.Bg (S.innerSet Λ) (WalkFamilies.pt S.P.hG U (w l)) s)
    (hB' : A.Bg (bStarO S.seqDom n) (WalkFamilies.pt S.P.hG U (w l)) s)
    (hL : IsFormLink S.P.hG S.size_eq ΩD S.unitForms (WalkFamilies.pt S.P.hG U (w l)).U (WalkFamilies.pt S.P.hG U (w l)).J s)
    (hg : 0 < S.g) {ϑ : ℝ≥0∞} (hϑ : ϑ = ENNReal.ofReal (S.g * t)) {Aout : σ.outerBonds Λ → LieSpace S.P.hG}
    (hout : ∀ b ∈ C.bondsAtBoundary hk σ.region Λ, fluctMagnitude S.g (C.fluctOnBonds n hk _ Aout) b < ϑ)
    (hf : f l = A.dataOf S.size_eq S.unitBonds (extendFluct S.P.hG (σ.outerBonds_subset_stepUnitBonds Λ) Aout))
    {Θ : (S.unitBonds → LieSpace S.P.hG) → ℂ} {Θo : ℂ} (hΘ : ∀ X : σ.innerBonds Λ → LieSpace S.P.hG, (∀ b, ‖LieSpace.val (X b)‖ < t) →
      Θ (σ.innerOuterFluct S.P.hG Λ X Aout) = Θo + ∑ Y ∈ Finset.univ.filter (Meets Λ'), V₀ Y l (cut (S₀ S.seqDom n (S.innerSet Λ) Y)
        (ActStep.formOf S.size_eq (σ.innerBonds Λ) X))) :
    S.innerIntegral Λ ϑ Θ Aout = S.centralFactorIn Λ • (((∫ X, Real.exp (-S.innerGaussForm Λ X / 2) : ℝ) : ℂ) *
        Complex.exp (Θo + (∑ Y, A.tailOuterPot (S.innerSet Λ) r Y (WalkFamilies.pt S.P.hG U (w l)) (f l) +
          ∑ X ∈ Finset.univ.filter fun X => (scaleGrid S.seqDom (n + 1)).Conn X, A.innerE (S.innerSet Λ) r Finset.univ U w f ht hP l X))) := by
  have hdisj := C.disjoint_unitStarBondsIn_unitStarBondsOut n hk ((C.r (n + 1) hk).unionSites σ.region) ((C.r (n + 1) hk).unionSites Λ)
  have hB0 : ∀ b : S.unitBonds, b.1 ∈ σ.innerBonds Λ → extendFluct S.P.hG (σ.outerBonds_subset_stepUnitBonds Λ) Aout b = 0 := fun b hb =>
    extendFluct_apply_of_notMem _ _ (Finset.disjoint_left.1 hdisj hb)
  have key := A.integral_inner (T := S.unitBonds) (T' := σ.innerBonds Λ) (d := S.unitForms) S.size_eq (σ.innerBonds_subset_stepUnitBonds Λ) S.bondsOf_unitBonds h hγr hSΛ hc ht hη hP
    hcond hsh hθ hκ₂ hε hl hB hB' hL hB0 hf
    (Θ := fun X => Θ (σ.innerOuterFluct S.P.hG Λ X Aout)) hΘ
  unfold innerIntegral
  refine congrArg (fun z : ℂ => S.centralFactorIn Λ • z) ?_
  convert key using 2
  refine funext fun X => ?_
  have hgt : 0 < S.g * t := mul_pos hg ht
  have h1 := CubeSystem.fluctPassProduct_inner_eq X Aout (hϑ ▸ ENNReal.ofReal_pos.2 hgt) hout
  have ha : S.innerMean Λ Aout = unitInnerMean S.P.hG S.unitForms (σ.innerBonds_subset_stepUnitBonds Λ)
      (extendFluct S.P.hG (σ.outerBonds_subset_stepUnitBonds Λ) Aout) := by
    unfold innerMean; rfl
  rw [ha]
  have h2 : ∀ b, (if fluctMagnitude S.g X b < ϑ then (1 : ℝ) else 0) = if ‖LieSpace.val (X b)‖ < t then (1 : ℝ) else 0 := fun b => by
    have h2 : fluctMagnitude S.g X b < ϑ ↔ ‖LieSpace.val (X b)‖ < t := by
      rw [hϑ]
      exact (ENNReal.ofReal_lt_ofReal_iff hgt).trans (mul_lt_mul_iff_right₀ hg)
    by_cases h3 : ‖LieSpace.val (X b)‖ < t
    · rw [ite_eq_left (h2.2 h3), ite_eq_left h3]
    · rw [ite_eq_right fun h' => h3 (h2.1 h'), ite_eq_right h3]
  have h3 : fluctPassProduct hk ϑ (fluctMagnitude S.g (S.fluct (σ.innerOuterFluct S.P.hG Λ X Aout)))
      (CubeGrid.refine (C.s (n + 1) hk) (C.r (n + 1) hk) Λ) = ∏ b, if ‖LieSpace.val (X b)‖ < t then (1 : ℝ) else 0 :=
    h1.trans (Finset.prod_congr rfl fun b _ => h2 b)
  rw [h3]

end HistoryTests.BoundaryChangeStep

end WilsonLoop

end CoreLean

end
