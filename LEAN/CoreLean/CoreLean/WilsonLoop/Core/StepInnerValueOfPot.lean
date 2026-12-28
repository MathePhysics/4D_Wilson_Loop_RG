module

public import CoreLean.WilsonLoop.Core.StepInnerValue

@[expose] public section

/-!
# The inner integral of a step with given potentials

* `HistoryTests.BoundaryChangeStep.innerIntegral_eq_exp_of_isPot`: the formula of `innerIntegral_eq_exp`, where the form and the bounds of the potentials are a hypothesis, and the part of the
  exponent which does not come from the localised action gives the sum only.
* `WalkFamilies.IsPot.of_point`: potentials which do not depend on the parameter, from the potentials at one point.
-/

open Matrix Finset MeasureTheory
open scoped Classical Matrix.Norms.L2Operator ENNReal

noncomputable section

namespace CoreLean

namespace WilsonLoop

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal PartitionUnity MultiscaleAverages RetainedGauge RetainedUnit
  RetainedVariational RetainedSmallField GaugeGroup GaugeGroup.LieSpace WalkFamilies Cubes CubeGrid DomainSeq
open WalkFamilies.ActStep

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem} {H : HistoryTests C G} {n : ℕ} {hk : n < C.k} {eM₁ R₂ : ℕ}
  {ℓ : Label C n} {σ : ℓ.StepChoice hk} (S : H.BoundaryChangeStep eM₁ R₂ σ) {Λ : Finset (C.r (n + 1) hk).Idx}

/-- **Potentials at one point of the parameters** are potentials which do not depend on the parameters, with the same constants. -/
theorem _root_.CoreLean.WalkFamilies.IsPot.of_point {S : SeqDom} {Λ : Finset (scaleGrid S (n + 1)).Idx} {Sb : Set (Bd S n)} {Pr Pr' : Type*} [NormedAddCommGroup Pr] [NormedSpace ℂ Pr]
    [NormedAddCommGroup Pr'] [NormedSpace ℂ Pr'] {𝓛 : Set Pr} {κ E₀ εV t : ℝ} {V : Finset (scaleGrid S n).Idx → Pr → Fd N S n → ℂ} (h : IsPot G Λ Sb 𝓛 κ E₀ εV t V) {l₀ : Pr} (hl : l₀ ∈ 𝓛)
    (𝓛' : Set Pr') {W : Finset (scaleGrid S n).Idx → Fd N S n → ℂ} (hW : ∀ Y, Meets Λ Y → ∀ A ∈ SmallFd G (S₀ S n Sb Y) t, V Y l₀ A = W Y A) :
    IsPot G Λ Sb 𝓛' κ E₀ εV t fun Y _ A => W Y A where
  meas Y hY _ _ := by
    have e : (SmallFd G (S₀ S n Sb Y) t).indicator (W Y) = (SmallFd G (S₀ S n Sb Y) t).indicator (V Y l₀) := Set.indicator_congr fun A hA => (hW Y hY A hA).symm
    exact e ▸ h.meas Y hY l₀ hl
  holo _ _ _ _ := analyticOnNhd_const
  bd Y hY _ _ A hA := by
    obtain ⟨Qf, V'', e, h1, h2⟩ := h.bd Y hY l₀ hl A hA
    exact ⟨Qf, V'', (hW Y hY A hA).symm.trans e, h1, h2⟩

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

/-- **The inner integral of a step is an exponential** (Core, the proof of `lem:step-term`, "The inner integral"), for given potentials of the inner system: the exponent `Θ` is the sum of the
potentials of the localised action and of a further part with potentials, whose bound does not enter; the form and the bounds are those of `hP`. -/
theorem HistoryTests.BoundaryChangeStep.innerIntegral_eq_exp_of_isPot
    -- the exponent
    (hargs : BgArgs (hst.toStepGeometry hL Q hQ OD hNt).OD 𝒞.T (hst.toStepGeometry hL Q hQ OD hNt).D.U)
    (hbs : (hst.toStepGeometry hL Q hQ OD hNt).bs = bStarO S.seqDom n) {Λ₀ Λ' : Finset (scaleGrid S.seqDom (n + 1)).Idx}
    (hΛ₀ : gset S.seqDom (n + 1) Λ₀ = (hst.toStepGeometry hL Q hQ OD hNt).Λ) (hΛ' : Λ' ⊆ Λ₀)
    (hset : ∀ z : Site C.size, C.toScales.emb z ∈ gset S.seqDom (n + 1) Λ' ↔ z ∈ (C.r (n + 1) hk).unionSites Λ)
    (hεf : 0 < 𝔫.εf) {t tout ε : ℝ} (ht : 0 < t) (htout : 0 < tout)
    (hin : 𝒞.g * (5 / 3 * t) ≤ 𝔫.εf) (hgout : 𝒞.g * tout ≤ 𝔫.εf) {Θ : (S.unitBonds → LieSpace S.P.hG) → ℂ}
    {V : Finset (scaleGrid S.seqDom n).Idx → Form1 N (nn (hS S.seqDom) S.seqDom.mT S.seqDom.k n) → ℂ}
    (hp : IsExponentPart {B | (hst.toStepGeometry hL Q hQ OD hNt).IsRealField 𝒞.g 𝔫.εf B} κ ε
      (fun B => Θ (S.ofForm B) - ∑ᶠ (Y : Set (hst.toStepGeometry hL Q hQ OD hNt).Tr) (_ : (hst.toStepGeometry hL Q hQ OD hNt).YMeets Y),
        (𝒱.Vb (hst.toStepGeometry hL Q hQ OD hNt) 𝒞 Y).V B) V)
    -- the inner system
    {CA T₂ η r : ℝ} {U : Config N (SequenceAverages.N0 (walkSeq S.seqDom n mw hmw hC))} {w : Pr → QuadCoord S.P.hG (S := walkSeq S.seqDom n mw hmw hC)}
    {f : Pr → LBond (walkSeq S.seqDom n mw hmw hC) → Matrix (Fin N) (Fin N) ℂ} (h : A.IsInnerSystem (S.innerSet Λ) r Finset.univ 𝓛 CA t T₂ η U w f)
    (hγr : 0 ≤ F.γr) {cA Cr εV' : ℝ} (hc : ActConst F N (Module.finrank ℝ (HS S.P.hG)) cA CA Cr) (hη : 0 ≤ η)
    (hcond : ActCond F S.seqDom cA CA κ εV' (4 / 3 * t))
    (hθ : thM F N Cr ((S.seqDom.L : ℝ) ^ S.seqDom.mM) η ≤ 1) (hκ₂ : 10 * PolymerGrid.kappa2 ≤ κ)
    (hε : 2 ^ 11 * epsHm cA E₀ εV' κ S.seqDom.L ((S.seqDom.L : ℝ) ^ S.seqDom.mM) t (thM F N Cr ((S.seqDom.L : ℝ) ^ S.seqDom.mM) η) ≤
      PolymerGrid.c7 * Real.exp (-(33 / 10 * κ))) {l : Pr} (hl : l ∈ 𝓛) (hB : A.Bg (S.innerSet Λ) (WalkFamilies.pt S.P.hG U (w l)) s)
    (hB' : A.Bg (bStarO S.seqDom n) (WalkFamilies.pt S.P.hG U (w l)) s)
    (hLk : IsFormLink S.P.hG S.size_eq ΩD S.unitForms (WalkFamilies.pt S.P.hG U (w l)).U (WalkFamilies.pt S.P.hG U (w l)).J s)
    (hg : 0 < S.g) {ϑ : ℝ≥0∞} (hϑ : ϑ = ENNReal.ofReal (S.g * t)) {Aout : σ.outerBonds Λ → LieSpace S.P.hG} (hAout : ∀ b, ‖LieSpace.val (Aout b)‖ < tout)
    (hout : ∀ b ∈ C.bondsAtBoundary hk σ.region Λ, fluctMagnitude S.g (C.fluctOnBonds n hk _ Aout) b < ϑ)
    (hf : f l = A.dataOf S.size_eq S.unitBonds (extendFluct S.P.hG (σ.outerBonds_subset_stepUnitBonds Λ) Aout))
    (hz : 0 < S.centralFactorIn Λ) (hΓ : (S.innerGaussForm Λ).PosDef)
    {V₀ : Finset (scaleGrid S.seqDom n).Idx → Form1 N (nn (hS S.seqDom) S.seqDom.mT S.seqDom.k n) → ℂ} (hV₀ : V₀ = bgPotential 𝒱 (hst.toStepGeometry hL Q hQ OD hNt) 𝒞)
    {εV : ℝ} (hP : IsPot G Λ' (S.innerSet Λ) 𝓛 κ E₀ εV (5 / 3 * t)
        (A.innerV (S.innerSet Λ) r Finset.univ U w f fun Y _ B =>
          V₀ Y (B + formOf (S := S.seqDom) S.size_eq (σ.outerBonds Λ) Aout) +
            V Y (B + formOf (S := S.seqDom) S.size_eq (σ.outerBonds Λ) Aout)))
    (hsh : ∀ μ : Fd N S.seqDom n, (∀ κ y, μ κ y ∈ G.lie) → (∀ κ y, ‖μ κ y‖ ≤ 1 / 3 * t) → (potData ht hP).ShiftBd μ εV') :
    S.innerIntegral Λ ϑ Θ Aout = Complex.exp (Real.log (S.centralFactorIn Λ) + Real.log (∫ X, Real.exp (-S.innerGaussForm Λ X / 2)) +
          ((∑ Y ∈ Finset.univ.filter (fun Y ↦ Meets Λ₀ Y ∧ Disjoint (gset S.seqDom n Y) (gset S.seqDom (n + 1) Λ')),
              V₀ Y (formOf (S := S.seqDom) S.size_eq (σ.outerBonds Λ) Aout) +
            ∑ Y ∈ (Cubes.domains (scaleCells S.seqDom n)).filter (fun Y ↦ Disjoint (gset S.seqDom n Y) (gset S.seqDom (n + 1) Λ')),
              V Y (formOf (S := S.seqDom) S.size_eq (σ.outerBonds Λ) Aout)) +
          (∑ Y, A.tailOuterPot (S.innerSet Λ) r Y (WalkFamilies.pt S.P.hG U (w l)) (f l) +
            ∑ X ∈ Finset.univ.filter fun X => (scaleGrid S.seqDom (n + 1)).Conn X, A.innerE (S.innerSet Λ) r Finset.univ U w f ht hP l X))) := by
  subst hV₀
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
