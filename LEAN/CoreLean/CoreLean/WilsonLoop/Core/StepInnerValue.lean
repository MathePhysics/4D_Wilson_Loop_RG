module

public import CoreLean.WilsonLoop.Core.StepExponentSum
public import CoreLean.WilsonLoop.Core.StepTermExponent

@[expose] public section

/-! # The inner integral of a step as an exponential

Core, the proof of `lem:step-term`, "The inner integral": by `prop:inner-exponent` the exponent at `A^in + A^out` is a function of `A^out` and a sum of
potentials of `A^in`; with the potentials of the tail (`prop:inner-pairs`(i)) they satisfy the hypotheses of `prop:inner-background`, and the inner integral is
`exp(log z_in + log ∫ e^{-½⟨A, ΓA⟩} dA + Θ^out + ∑_Y 𝐍^t(Y; A^out) + ∑_X 𝖤^ã(X))`.

* `exp_of_pos_mul`: the normalisations in the exponent.
* `HistoryTests.BoundaryChangeStep.innerIntegral_eq_exp`: the inner integral. -/

open Matrix Finset MeasureTheory
open scoped Classical Matrix.Norms.L2Operator ENNReal

noncomputable section

namespace CoreLean

namespace WilsonLoop

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal PartitionUnity MultiscaleAverages RetainedGauge RetainedUnit
  RetainedVariational RetainedSmallField GaugeGroup GaugeGroup.LieSpace WalkFamilies Cubes CubeGrid DomainSeq
open WalkFamilies.ActStep

/-- Positive factors in the exponent. -/
theorem exp_of_pos_mul {z q : ℝ} (hz : 0 < z) (hq : 0 < q) (w : ℂ) :
    z • ((q : ℂ) * Complex.exp w) = Complex.exp (Real.log z + Real.log q + w) := by
  rw [Complex.exp_add, Complex.exp_add, ← Complex.ofReal_exp, ← Complex.ofReal_exp, Real.exp_log hz, Real.exp_log hq, Complex.real_smul, mul_assoc]

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem} {H : HistoryTests C G} {n : ℕ} {hk : n < C.k} {eM₁ R₂ : ℕ}
  {ℓ : Label C n} {σ : ℓ.StepChoice hk} (S : H.BoundaryChangeStep eM₁ R₂ σ) {Λ : Finset (C.r (n + 1) hk).Idx}

namespace HistoryTests.BoundaryChangeStep

omit [NeZero N] in
/-- The variable `A^in + A^out` is that of the sum of the two forms. -/
theorem ofForm_add_formOf (X : σ.innerBonds Λ → LieSpace S.P.hG) (Aout : σ.outerBonds Λ → LieSpace S.P.hG) :
    S.ofForm (formOf (S := S.seqDom) S.size_eq (σ.innerBonds Λ) X + formOf (S := S.seqDom) S.size_eq (σ.outerBonds Λ) Aout) =
      σ.innerOuterFluct S.P.hG Λ X Aout := by
  have h : S.fieldForm (σ.innerOuterFluct S.P.hG Λ X Aout) =
      formOf (S := S.seqDom) S.size_eq (σ.innerBonds Λ) X + formOf (S := S.seqDom) S.size_eq (σ.outerBonds Λ) Aout := by
    have h1 : lieForm S.P.hG S.unitBonds (σ.innerOuterFluct S.P.hG Λ X Aout) = lieForm S.P.hG (σ.innerBonds Λ) X + lieForm S.P.hG (σ.outerBonds Λ) Aout := by
      unfold Label.StepChoice.innerOuterFluct
      rw [map_add, lieForm_extendFluct, lieForm_extendFluct]
    funext μ y
    obtain ⟨z, rfl⟩ := Site.cast_surjective S.size_eq.symm y
    refine (Form1.cast_apply_cast S.size_eq.symm _ μ z).trans ?_
    rw [h1]
    exact congrArg₂ (fun a b => a + b) (Form1.cast_apply_cast S.size_eq.symm _ μ z).symm (Form1.cast_apply_cast S.size_eq.symm _ μ z).symm
  rw [← h, S.ofForm_fieldForm]

end HistoryTests.BoundaryChangeStep

section Value

variable {S}
  -- the setting of the localised action
  {R₀ : SeqDom} {P₀ : DerivedConstants S.P.hG R₀.L} {ν : SettingNumbers} {κ mm B₃ εBF cloc ε₁ : ℝ} {ΩDs : Set (Tor (ellT S.seqDom.L S.seqDom.mT))}
  (hst : S.W.IsStepSupport H.cubeTest.hr S.P.hG H.cubeTest.a₀v H.cubeTest.a₁v B₃ εBF cloc (Data.afterStep H.cubeTest.hr n hk S.V S.Vn) ε₁ n ν.mc ν.mw ν.RW
    ΩDs) (hL : C.L = R₀.L) (Q : PairSetting S.P.hG S.seqDom) (hQ : Q.HasNumbers P₀ ν κ) (OD : OldTermData S.seqDom n)
  (hNt : IsLeast {m : ℕ | ((C.L : ℝ) ^ m)⁻¹ ≤ mm} OD.Nt) {ρ : RefNumbers} {α₀ α₁ E₀ : ℝ} {𝔫 : FluctNums}
  (𝒱 : LAPots 𝔫 S.P.hG R₀ P₀ ν κ mm H.cubeTest.a₀v H.cubeTest.a₁v B₃ εBF cloc C.k n C.eM ρ α₀ α₁ E₀)
  (𝒞 : StepCouplings ρ (hst.toStepGeometry hL Q hQ OD hNt) α₀ α₁ E₀)
  -- the inner system
  {rM : ℝ} {F : ActNums} {hj : n + 1 ≤ S.seqDom.k} {mw : ℕ} {hmw : mw ≤ (oldSeq S.seqDom n).mM} {hC : RetainedBaseCells (oldSeq S.seqDom n) mw} {γ CD : ℝ}
  {ΩD : Set (Tor (ellT S.seqDom.L S.seqDom.mT))} [Fact (S.seqDom.IsWide ΩD)] (A : ActStep S.P.hG rM F hj hmw hC ΩD γ CD)
  {s : CoordSetting G (r0 (hS S.seqDom) rM) (hS S.seqDom) S.seqDom.mT S.seqDom.k n} {Pr : Type*} [NormedAddCommGroup Pr] [NormedSpace ℂ Pr]
  [FiniteDimensional ℂ Pr] {𝓛 : Set Pr}

/-- **The inner integral of a step is an exponential** (Core, the proof of `lem:step-term`, "The inner integral"; `eq:inner-background` and
`eq:inner-exponent`): for an exponent `Θ` which is the sum of the potentials of the localised action and of a further part with potentials, at an outer field
below the thresholds. -/
theorem HistoryTests.BoundaryChangeStep.innerIntegral_eq_exp
    -- the exponent
    (hargs : BgArgs (hst.toStepGeometry hL Q hQ OD hNt).OD 𝒞.T (hst.toStepGeometry hL Q hQ OD hNt).D.U)
    (hbs : (hst.toStepGeometry hL Q hQ OD hNt).bs = bStarO S.seqDom n) {Λ₀ Λ' : Finset (scaleGrid S.seqDom (n + 1)).Idx}
    (hΛ₀ : gset S.seqDom (n + 1) Λ₀ = (hst.toStepGeometry hL Q hQ OD hNt).Λ) (hΛ' : Λ' ⊆ Λ₀)
    (hset : ∀ z : Site C.size, C.toScales.emb z ∈ gset S.seqDom (n + 1) Λ' ↔ z ∈ (C.r (n + 1) hk).unionSites Λ)
    (hM : 6 ≤ (S.seqDom.L : ℝ) ^ S.seqDom.mM) (hκ1 : 1 ≤ κ) (hE : 1 ≤ E₀) (hC₁₀ : 0 < 𝔫.C₁₀) (hεf : 0 < 𝔫.εf) {t tout ε : ℝ} (ht : 0 < t) (htout : 0 < tout)
    (hin : 𝒞.g * (5 / 3 * t) ≤ 𝔫.εf) (hgout : 𝒞.g * tout ≤ 𝔫.εf) (hε0 : 0 ≤ ε) {Θ : (S.unitBonds → LieSpace S.P.hG) → ℂ}
    {V : Finset (scaleGrid S.seqDom n).Idx → Form1 N (nn (hS S.seqDom) S.seqDom.mT S.seqDom.k n) → ℂ}
    (hp : IsExponentPart {B | (hst.toStepGeometry hL Q hQ OD hNt).IsRealField 𝒞.g 𝔫.εf B} κ ε
      (fun B => Θ (S.ofForm B) - ∑ᶠ (Y : Set (hst.toStepGeometry hL Q hQ OD hNt).Tr) (_ : (hst.toStepGeometry hL Q hQ OD hNt).YMeets Y),
        (𝒱.Vb (hst.toStepGeometry hL Q hQ OD hNt) 𝒞 Y).V B) V)
    -- the inner system
    {CA T₂ η r : ℝ} {U : Config N (SequenceAverages.N0 (walkSeq S.seqDom n mw hmw hC))} {w : Pr → QuadCoord S.P.hG (S := walkSeq S.seqDom n mw hmw hC)}
    {f : Pr → LBond (walkSeq S.seqDom n mw hmw hC) → Matrix (Fin N) (Fin N) ℂ} (h : A.IsInnerSystem (S.innerSet Λ) r Finset.univ 𝓛 CA t T₂ η U w f)
    (hγr : 0 ≤ F.γr) (hCA : 1 ≤ CA * ((S.seqDom.L : ℝ) ^ S.seqDom.mM) ^ (4 : ℕ)) (hκM : 2 ^ 17 * (3 * (4 / 5 * κ + 1)) ≤ F.δI * (S.seqDom.L : ℝ) ^ S.seqDom.mM)
    (hT₂ : 0 ≤ T₂) {cA Cr εV' : ℝ} (hc : ActConst F N (Module.finrank ℝ (HS S.P.hG)) cA CA Cr) (hη : 0 ≤ η)
    (hcond : ActCond F S.seqDom cA CA κ εV' (4 / 3 * t))
    (hθ : thM F N Cr ((S.seqDom.L : ℝ) ^ S.seqDom.mM) η ≤ 1) (hκ₂ : 10 * PolymerGrid.kappa2 ≤ κ)
    (hε : 2 ^ 11 * epsHm cA E₀ εV' κ S.seqDom.L ((S.seqDom.L : ℝ) ^ S.seqDom.mM) t (thM F N Cr ((S.seqDom.L : ℝ) ^ S.seqDom.mM) η) ≤
      PolymerGrid.c7 * Real.exp (-(33 / 10 * κ))) {l : Pr} (hl : l ∈ 𝓛) (hB : A.Bg (S.innerSet Λ) (WalkFamilies.pt S.P.hG U (w l)) s)
    (hB' : A.Bg (bStarO S.seqDom n) (WalkFamilies.pt S.P.hG U (w l)) s)
    (hLk : IsFormLink S.P.hG S.size_eq ΩD S.unitForms (WalkFamilies.pt S.P.hG U (w l)).U (WalkFamilies.pt S.P.hG U (w l)).J s)
    (hg : 0 < S.g) {ϑ : ℝ≥0∞} (hϑ : ϑ = ENNReal.ofReal (S.g * t)) {Aout : σ.outerBonds Λ → LieSpace S.P.hG} (hAout : ∀ b, ‖LieSpace.val (Aout b)‖ < tout)
    (hout : ∀ b ∈ C.bondsAtBoundary hk σ.region Λ, fluctMagnitude S.g (C.fluctOnBonds n hk _ Aout) b < ϑ)
    (hf : f l = A.dataOf S.size_eq S.unitBonds (extendFluct S.P.hG (σ.outerBonds_subset_stepUnitBonds Λ) Aout))
    (hz : 0 < S.centralFactorIn Λ) (hΓ : (S.innerGaussForm Λ).PosDef) :
    ∃ hP : IsPot G Λ' (S.innerSet Λ) 𝓛 κ E₀ (outerPotentialConst 𝔫 ((S.seqDom.L : ℝ) ^ S.seqDom.mM) (5 / 3 * t) tout + ε / E₀ +
          F.tailEps (walkSeq S.seqDom n mw hmw hC) CD ((S.seqDom.L : ℝ) ^ S.seqDom.mM) κ r t T₂) (5 / 3 * t)
        (A.innerV (S.innerSet Λ) r Finset.univ U w f fun Y _ B =>
          bgPotential 𝒱 (hst.toStepGeometry hL Q hQ OD hNt) 𝒞 Y (B + formOf (S := S.seqDom) S.size_eq (σ.outerBonds Λ) Aout) +
            V Y (B + formOf (S := S.seqDom) S.size_eq (σ.outerBonds Λ) Aout)),
      (∀ μ : Fd N S.seqDom n, (∀ κ y, μ κ y ∈ G.lie) → (∀ κ y, ‖μ κ y‖ ≤ 1 / 3 * t) → (potData ht hP).ShiftBd μ εV') →
        S.innerIntegral Λ ϑ Θ Aout = Complex.exp (Real.log (S.centralFactorIn Λ) + Real.log (∫ X, Real.exp (-S.innerGaussForm Λ X / 2)) +
          ((∑ Y ∈ Finset.univ.filter (fun Y ↦ Meets Λ₀ Y ∧ Disjoint (gset S.seqDom n Y) (gset S.seqDom (n + 1) Λ')),
              bgPotential 𝒱 (hst.toStepGeometry hL Q hQ OD hNt) 𝒞 Y (formOf (S := S.seqDom) S.size_eq (σ.outerBonds Λ) Aout) +
            ∑ Y ∈ (Cubes.domains (scaleCells S.seqDom n)).filter (fun Y ↦ Disjoint (gset S.seqDom n Y) (gset S.seqDom (n + 1) Λ')),
              V Y (formOf (S := S.seqDom) S.size_eq (σ.outerBonds Λ) Aout)) +
          (∑ Y, A.tailOuterPot (S.innerSet Λ) r Y (WalkFamilies.pt S.P.hG U (w l)) (f l) +
            ∑ X ∈ Finset.univ.filter fun X => (scaleGrid S.seqDom (n + 1)).Conn X, A.innerE (S.innerSet Λ) r Finset.univ U w f ht hP l X))) := by
  have hin' : S.innerSet Λ = innerBonds (hst.toStepGeometry hL Q hQ OD hNt) Λ' := S.innerSet_eq hset
  have hdisj := C.disjoint_unitStarBondsIn_unitStarBondsOut n hk ((C.r (n + 1) hk).unionSites σ.region) ((C.r (n + 1) hk).unionSites Λ)
  have hout' : bondsOf (S := S.seqDom) S.size_eq (σ.outerBonds Λ) = bStarO S.seqDom n \ innerBonds (hst.toStepGeometry hL Q hQ OD hNt) Λ' := by
    rw [← hin', ← S.bondsOf_unitBonds]
    ext b
    have h1 : (b.1, b.2.cast S.size_eq) ∈ σ.outerBonds Λ ∪ σ.innerBonds Λ ↔ (b.1, b.2.cast S.size_eq) ∈ S.unitBonds := by rw [σ.outerBonds_union_innerBonds]
    constructor
    · exact fun hb => ⟨h1.1 (Finset.mem_union_left _ hb), fun hb' => Finset.disjoint_left.1 hdisj hb' hb⟩
    · exact fun hb => (Finset.mem_union.1 (h1.2 hb.1)).resolve_right hb.2
  have ht5 : 0 < 5 / 3 * t := by linarith only [ht]
  have hAo : formOf (S := S.seqDom) S.size_eq (σ.outerBonds Λ) Aout ∈
      SmallFd G (bStarO S.seqDom n \ innerBonds (hst.toStepGeometry hL Q hQ OD hNt) Λ') tout := hout' ▸ formOf_mem_smallFd S.size_eq _ htout hAout
  have hV := inner_exponent_isPot (𝒱 := 𝒱) hargs hbs hΛ₀ hΛ' hM hκ1 hE hC₁₀ hεf ht5 htout hin hgout hAo hε0 hp 𝓛
  rw [← hin'] at hV
  have hSb : S.innerSet Λ ⊆ bStarO S.seqDom n := by rw [hin']; exact fun b hb => hb.1
  refine ⟨h.isPot hγr hSb hCA hV (zero_le_one.trans hκ1) hκM hE ht.le hT₂, fun hsh => ?_⟩
  have hSΛ : ∀ b ∈ S.innerSet Λ, levelPoint S.seqDom n b.2 ∈ gset S.seqDom (n + 1) Λ' := fun b hb => by
    rw [hin'] at hb
    exact hb.2.1
  rw [S.innerIntegral_eq Λ A h hγr hSΛ hc hη ht _ hcond hsh hθ hκ₂ hε hl hB hB' hLk hg hϑ hout hf (fun X hX => ?_)]
  · exact (exp_of_pos_mul hz (hΓ.integral_exp_neg_half_pos volume) _).trans (by rw [add_assoc])
  · have h1 := HistoryTests.BoundaryChangeStep.exponent_innerOuter_eq (S := S) 𝒱 (hst.toStepGeometry hL Q hQ OD hNt) 𝒞 hargs hbs hΛ₀ hΛ' (ein := S.size_eq) hin'
      hout' hεf ht5 htout hin hgout (Θ := fun B => Θ (S.ofForm B)) hp hAout (X := X) (fun b => (hX b).trans (by linarith only [ht]))
    rw [← S.ofForm_add_formOf X Aout, hin']
    exact h1

end Value

end WilsonLoop

end CoreLean

end
