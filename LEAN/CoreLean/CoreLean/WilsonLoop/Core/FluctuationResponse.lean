module

public import CoreLean.RAF21
public import CoreLean.WilsonLoop.Core.HessianStencil
public import CoreLean.WilsonLoop.Core.LandauLiftMinimiser
public import CoreLean.WilsonLoop.Core.LandauResponse
public import CoreLean.WilsonLoop.Core.ResponseOperator
public import CoreLean.WilsonLoop.Lattice.TrivialGradient

/-!
# The fluctuation covariance and the response operator

The response remainder `𝒞 = G₁ - 𝓡G₁` of Core `eq:response-remainder` and the fluctuation covariance
`𝔊` of Core `def:fluctuation-propagator` differ by a gradient, `𝒞 = 𝔊 + DG'RD^*G₁`. So `Q𝔊 = 0`. At
the trivial configuration the two operators agree on the forms `D^*DA`, and `𝔊D^*DA` solves the
variational equation: `A - 𝔊D^*DA` is critical for `⟨DA, DA⟩` under its average.

## Main statements

* `CoreLean.WilsonLoop.responseRemainder_eq_fluctuationCovariance_add`: `𝒞 = 𝔊 + DG'RD^*G₁`.
* `CoreLean.WilsonLoop.Qseq_retainedFluctuationCovariance`: `Q𝔊 = 0`.
* `CoreLean.WilsonLoop.LandauOperatorsConstants.HoldsAt.fluctuationCovariance_dStarD_mem_lie`,
  `CoreLean.WilsonLoop.LandauOperatorsConstants.HoldsAt.pairForm1_dStarD_fluctuation`: at `U = 1`
  the field `𝔊D^*DA` has values in `𝔤`, and `A - 𝔊D^*DA` is critical.

## References

* Core `eq:response-operator`, `eq:response-remainder`, `eq:response-identity`,
  `def:fluctuation-propagator`, `eq:gauge-fixing-identities`, `thm:landau-operators`.
-/

@[expose] public section

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators PairConcrete WalkLocal
  SFBounds CompressedInverse BlockFormDirichlet SmallFieldBlocks ConcretePairing RetainedVariational
  RelativeAverage
open scoped Matrix.Norms.L2Operator

variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N} {hG : G.LieInput}
  {ΩD : Set (Tor (ellT S.L S.mT))}
  {V : Config N (SequenceAverages.N0 S)} {J : Form1 N (SequenceAverages.N0 S)}
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "logM" => (fun W : (Matrix (Fin N) (Fin N) ℂ)ˣ ↦ LogM (W : Matrix (Fin N) (Fin N) ℂ))
local notation "Dset" => (S.ef ⁻¹' ΩD)
local notation "Qv" => Qseq S (fun _ ↦ True) logM V
local notation "Rr" => RsD S hG (fun _ ↦ True) logM V 1 (S.ef ⁻¹' ΩD)
local notation "G'" => Gp S hG (fun _ ↦ True) logM V 1 (S.ef ⁻¹' ΩD)
local notation "F₁" => dirichletG1 hG ΩD V J

/-- The minimiser `H₁` reads the averages of a supported field through the retained rows. -/
theorem dirichletH1_retainedFluctuationQ (h : HasResponseOperators hG ΩD V J) {f : Forms}
    (hf : piF1 hG Dset f = f) :
    dirichletH1 hG ΩD V J (retainedFluctuationQ hG ΩD V f) = dirichletH1 hG ΩD V J (Qv f) := by
  have e : retainedFluctuationQ hG ΩD V f =
      retainedLayerExtendL ΩD (retainedLayerRestrictL ΩD (Qv f)) := by
    simp only [retainedFluctuationQ, LinearMap.comp_apply, hf]
    exact congrArg _ (funext fun c ↦ RelativeAverage.piProj_self hG (h.average f hf c))
  rw [e, dirichletH1_extend_restrict]

/-- The gradient identity of Core `eq:gauge-fixing-identities` in the range of `G₁`:
`G₁DR = DG'R`. -/
theorem dirichletG1_retainedFluctuationD (h : HasResponseOperators hG ΩD V J)
    (hW : WideDom S Dset)
    (hg : RetainedLandauGaugeIdentities hG ΩD V F₁ (dirichletH1 hG ΩD V J))
    (φ : Form0 N (SequenceAverages.N0 S)) :
    F₁ (retainedFluctuationD hG ΩD V (Rr φ)) = D0 (aC S) V (G' (Rr φ)) := by
  have hi : F₁ (retainedFluctuationD hG ΩD V (Rr φ)) = F₁ (D0 (aC S) V (Rr φ)) := by
    change F₁ (piF1 hG Dset (D0L (aC S) V (piF0 hG Dset (Rr φ)))) = _
    rw [retainedFluctuation_RsD_supported]
    exact cinv_P (piF1_idem hG _) _
  have hQ : dirichletH1 hG ΩD V J (Qv (F₁ (D0 (aC S) V (Rr φ)))) = 0 := by
    rw [← dirichletH1_retainedFluctuationQ h (piF1_dirichletG1 _), ← hi]
    exact (congrArg _ (LinearMap.congr_fun hg.2.2.1 φ)).trans (map_zero _)
  have h₁ := responseRemainder_gradient_of_gaugeIdentities h hW hg φ
  simp only [responseRemainder, responseOperator, LinearMap.sub_apply, LinearMap.comp_apply, hQ,
    sub_zero] at h₁
  rw [← h₁, ← hi]

/-- **`𝒞` and the fluctuation covariance `𝔊` differ by a gradient** (Core `eq:response-remainder`,
`def:fluctuation-propagator`): `𝒞f = 𝔊f + DG'RD^*G₁f`. -/
theorem responseRemainder_eq_fluctuationCovariance_add (h : HasResponseOperators hG ΩD V J)
    (hW : WideDom S Dset)
    (hg : RetainedLandauGaugeIdentities hG ΩD V F₁ (dirichletH1 hG ΩD V J)) (f : Forms) :
    responseRemainder hG ΩD V J f = retainedFluctuationCovariance hG ΩD V J f +
      D0 (aC S) V (G' (Rr (retainedFluctuationDs hG ΩD V (F₁ f)))) := by
  rw [← dirichletG1_retainedFluctuationD h hW hg]
  simp only [responseRemainder, responseOperator, retainedFluctuationCovariance,
    LinearMap.sub_apply, LinearMap.comp_apply,
    dirichletH1_retainedFluctuationQ h (piF1_dirichletG1 _)]
  abel

/-- The values of `𝒞` are supported on the domain. -/
theorem piF1_responseRemainder (f : Forms) :
    piF1 hG Dset (responseRemainder hG ΩD V J f) = responseRemainder hG ΩD V J f := by
  have h (b : LBond S → Matrix (Fin N) (Fin N) ℂ) :
      piF1 hG Dset (dirichletH1 hG ΩD V J b) = dirichletH1 hG ΩD V J b := piF1_dirichletG1 _
  have e : responseRemainder hG ΩD V J f = F₁ f - dirichletH1 hG ΩD V J (Qv (F₁ f)) := rfl
  rw [e, map_sub, piF1_dirichletG1, h]

/-- The minimiser `H₁` is in the Landau gauge, `RD^*H₁ = 0`, so `RD^*𝒞 = RD^*G₁`. -/
theorem RsD_Ds1L_responseRemainder
    (hg : RetainedLandauGaugeIdentities hG ΩD V F₁ (dirichletH1 hG ΩD V J)) (f : Forms) :
    Rr (Ds1L (aC S) V (responseRemainder hG ΩD V J f)) =
      Rr (retainedFluctuationDs hG ΩD V (F₁ f)) := by
  have h₂ (b : LBond S → Matrix (Fin N) (Fin N) ℂ) :
      Rr (retainedFluctuationDs hG ΩD V (dirichletH1 hG ΩD V J b)) = 0 :=
    LinearMap.congr_fun hg.2.2.2 b
  have h₃ : retainedFluctuationDs hG ΩD V (responseRemainder hG ΩD V J f) =
      piF0 hG Dset (Ds1L (aC S) V (responseRemainder hG ΩD V J f)) :=
    congrArg (fun g ↦ piF0 hG Dset (Ds1L (aC S) V g)) (piF1_responseRemainder f)
  have h₄ : responseRemainder hG ΩD V J f = F₁ f - dirichletH1 hG ΩD V J (Qv (F₁ f)) := rfl
  rw [← retainedFluctuation_RsD_piF0 hG ΩD V, ← h₃, h₄, map_sub, map_sub, h₂, sub_zero]

/-- **`Q𝔊 = 0`** (Core `def:fluctuation-propagator`), for the averages on all rows. -/
theorem Qseq_retainedFluctuationCovariance (h : HasResponseOperators hG ΩD V J)
    (hRM : 2 * S.L ≤ S.R * S.L ^ S.mM) (hW : S.IsWide ΩD)
    (hg : RetainedLandauGaugeIdentities hG ΩD V F₁ (dirichletH1 hG ΩD V J)) (f : Forms) :
    Qv (retainedFluctuationCovariance hG ΩD V J f) = 0 := by
  obtain ⟨hW₁, hM⟩ := retained_landau_wide_domain_conditions ΩD hW
  have h₁ := Qseq_responseRemainder h hRM hW₁ f
  have hP : piF1 hG Dset (F₁ (retainedFluctuationD hG ΩD V
      (Rr (retainedFluctuationDs hG ΩD V (F₁ f))))) = _ := P_cinv (piF1_idem hG _) _
  rwa [responseRemainder_eq_fluctuationCovariance_add h hW₁ hg, map_add,
    ← dirichletG1_retainedFluctuationD h hW₁ hg,
    retainedFluctuation_rawQ_zero hG ΩD V _ hRM hM hP (fun c hc ↦ h.average _ hP ⟨c, hc⟩)
      (LinearMap.congr_fun hg.2.2.1 _), add_zero] at h₁

omit [NeZero N] in
/-- `D^*D^*D = 0` at the trivial configuration. -/
theorem Ds1L_dStarD_oneC {n : ℕ} [NeZero n] {a : ℝ} (ha : 0 < a) (A : Form1 N n) :
    Ds1L (a : ℂ) oneC (dStarD (a : ℂ) oneC A) = 0 := by
  refine (pairForm0_nondegenerate ha).2 _ fun l ↦ ?_
  rw [oneC_eq_one]
  exact (pair1_D0 _ _ l _).symm.trans (pair1_D0_one_Ds2_D1_one _ _ l A)

omit [NeZero N] in
/-- At the trivial configuration `D^*D` maps the forms with values in `𝔤^c` to such forms. -/
theorem dStarD_oneC_mem_lieC (hG : G.LieInput) {n : ℕ} [NeZero n] (a : ℂ) {A : Form1 N n}
    (hA : ∀ μ x, A μ x ∈ G.lieC) (μ : Fin 4) (x : Site n) :
    dStarD a oneC A μ x ∈ G.lieC :=
  Ds2_mem a hG (fun _ _ ↦ one_mem _) (D1_mem a hG (fun _ _ ↦ one_mem _) hA) μ x

namespace LandauOperatorsConstants.HoldsAt

variable {K : LandauOperatorsConstants} {γ : ℝ}

/-- The parts of `thm:landau-operators` at `U = 1` which the response identities use. -/
theorem hasResponseOperators_oneC (hK : K.HoldsAt hG S oneC γ) :
    HasResponseOperators hG Set.univ (oneC : Config N (SequenceAverages.N0 S)) 0 ∧
      RetainedLandauGaugeIdentities hG Set.univ (oneC : Config N (SequenceAverages.N0 S))
        (dirichletG1 hG Set.univ oneC 0) (dirichletH1 hG Set.univ oneC 0) := by
  have hJ : current (aC S) hG (oneC : Config N (SequenceAverages.N0 S)) = 0 := by
    rw [oneC_eq_one]
    exact current_one _ _
  rw [LandauOperatorsConstants.HoldsAt, hJ] at hK
  obtain ⟨hInv, hF, hL, -, -, -, -, hC⟩ := RetainedUnit.landau_at_zero hG S _ _ _ hK
  refine ⟨⟨fun _ _ ↦ one_mem _, hInv, hF,
    (isUnit_kerLin_retainedLayerGreenKernel_iff hG _ _ _).mp hL, fun A hA c ↦
      Qseq_oneC_mem_lieC hG S (fun μ x ↦ ?_) _⟩, (hC hJ.symm).2.2.2.1⟩
  rw [← hA]
  exact QLieC.piF1_mem hG _ _ _ _

/-- **The field `𝒞D^*DA` is in the Landau gauge** at `U = 1`: `RD^*G₁D^*D = RG'D^*D^*D = 0` by
Core `eq:gauge-fixing-identities`. -/
theorem RsD_Ds_dirichletG1_dStarD (hK : K.HoldsAt hG S oneC γ) {A : Forms}
    (hA : ∀ μ x, A μ x ∈ G.lieC) :
    RsD S hG (fun _ ↦ True) logM oneC 1 (S.ef ⁻¹' Set.univ)
      (retainedFluctuationDs hG Set.univ oneC
        (dirichletG1 hG Set.univ oneC 0 (dStarD (aC S) oneC A))) = 0 := by
  obtain ⟨h, hg⟩ := hK.hasResponseOperators_oneC
  have ht := LinearMap.congr_fun (retainedFluctuation_gauge_transpose hG Set.univ oneC 0
    h.invertible h.green hg.1) (dStarD (aC S) oneC A)
  refine ht.trans ?_
  have h₀ : retainedFluctuationDs hG Set.univ oneC (dStarD (aC S) oneC A) = 0 := by
    change piF0 hG _ (Ds1L (aC S) oneC (piF1 hG Set.univ (dStarD (aC S) oneC A))) = 0
    rw [piF1_univ_lieC hG (dStarD_oneC_mem_lieC hG _ hA)]
    exact (congrArg _ (Ds1L_dStarD_oneC (a0_pos S) A)).trans (map_zero _)
  simp only [LinearMap.comp_apply, h₀, map_zero]

/-- At `U = 1` the operators `𝒞` and `𝔊` agree on the currents `D^*DA`. -/
theorem fluctuationCovariance_dStarD (hK : K.HoldsAt hG S oneC γ) {A : Forms}
    (hA : ∀ μ x, A μ x ∈ G.lieC) :
    retainedFluctuationCovariance hG Set.univ oneC 0 (dStarD (aC S) oneC A) =
      responseRemainder hG Set.univ oneC 0 (dStarD (aC S) oneC A) := by
  obtain ⟨h, hg⟩ := hK.hasResponseOperators_oneC
  rw [responseRemainder_eq_fluctuationCovariance_add h
    (retained_landau_wide_domain_conditions _ (Or.inl rfl)).1 hg, hK.RsD_Ds_dirichletG1_dStarD hA,
    map_zero]
  exact (add_eq_left.mpr (map_zero (D0L (aC S) (oneC : Config N (SequenceAverages.N0 S))))).symm

/-- **The field `𝔊D^*DA` at `1` has values in `𝔤`** when `A` does. -/
theorem fluctuationCovariance_dStarD_mem_lie (hK : K.HoldsAt hG S oneC γ) {A : Forms}
    (hA : ∀ μ x, A μ x ∈ G.lie) (μ : Fin 4)
    (x : Site (SequenceAverages.N0 S)) :
    retainedFluctuationCovariance hG Set.univ oneC 0 (dStarD (aC S) oneC A) μ x ∈ G.lie := by
  have h := hK.hasResponseOperators_oneC.1
  have hT (μ x) : dStarD (aC S) oneC A μ x ∈ G.lie := by
    have := (GaugeGroup.preservesLie_uncurry_of_comp_comm hG fun f A ↦
      hessLin_one_map hG (aC_ne S) f A).apply_mem (A := Function.uncurry A)
        (fun b ↦ hA b.1 b.2) (μ, x)
    rwa [← oneC_eq_one, Function.uncurry_apply_pair,
      RetainedUnit.hessLin_oneC hG (aC_ne S)] at this
  have hF := RetainedUnit.G1_oneC_mem_lie hG S Set.univ h.invertible hT
  rw [hK.fluctuationCovariance_dStarD fun μ x ↦ G.lie_subset_lieC (hA μ x)]
  exact hG.sub_mem (hF μ x) (RetainedUnit.H1_oneC_mem_lie hG S Set.univ h.invertible
    ((isUnit_kerLin_retainedLayerGreenKernel_iff hG _ _ _).mpr h.layer)
    (RetainedUnit.Qseq_oneC_mem_lie hG S hF) μ x)

/-- **`A - 𝔊D^*DA` is critical** for `½|D·|²` among the fields of average `0`, at `U = 1`: the
minimiser under the average of `A`, up to a gradient (Core `eq:response-identity`). -/
theorem pairForm1_dStarD_fluctuation (hK : K.HoldsAt hG S oneC γ) {A δ : Forms}
    (hA : ∀ μ x, A μ x ∈ G.lieC) (hδ : ∀ μ x, δ μ x ∈ G.lieC)
    (hQ : Qseq S (fun _ ↦ True) logM oneC δ = 0) :
    pairForm1 (aC S) δ (dStarD (aC S) oneC
      (retainedFluctuationCovariance hG Set.univ oneC 0 (dStarD (aC S) oneC A))) =
      pairForm1 (aC S) δ (dStarD (aC S) oneC A) := by
  obtain ⟨h, hg⟩ := hK.hasResponseOperators_oneC
  set f := dStarD (aC S) oneC A with hf
  have hC : responseRemainder hG Set.univ oneC 0 f = retainedNestedConstrainedResponse hG
      Set.univ oneC (dirichletG1Operator hG Set.univ oneC 0) 0 f := by
    simp only [retainedNestedConstrainedResponse, zero_sub, map_neg, ← sub_eq_add_neg]
    rfl
  have hp := pair_retainedNestedConstrainedResponse (μ := 0) (f := f) h.green
    ((isUnit_kerLin_retainedLayerGreenKernel_iff hG _ _ _).mpr h.layer) h.average
    (piF1_univ_lieC hG hδ) fun c ↦ congrFun hQ c.val
  rw [← hC, RetainedUnit.dirichletG1Operator_zero] at hp
  have hR : RsD S hG (fun _ ↦ True) logM oneC 1 (S.ef ⁻¹' Set.univ)
      (Ds1L (aC S) oneC (responseRemainder hG Set.univ oneC 0 f)) = 0 := by
    rw [RsD_Ds1L_responseRemainder hg, hK.RsD_Ds_dirichletG1_dStarD hA]
  have hT : pairForm1 (aC S) δ (constraintOp S (fun _ ↦ True) logM oneC ((1 : ℝ) : ℂ)
      (responseRemainder hG Set.univ oneC 0 f)) = 0 := by
    rw [pairForm1_symm, constraintOp, LinearMap.comp_apply, QseqStar_spec, hQ, map_zero]
  have hH (B : Forms) : hessLin (aC S) hG (aC_ne S) oneC B = dStarD (aC S) oneC B :=
    RetainedUnit.hessLin_oneC hG (aC_ne S) B
  rw [hK.fluctuationCovariance_dStarD hA, ← hp, DeltaAD, LinearMap.add_apply,
    LinearMap.add_apply, map_add, map_add, hT, add_zero, hH, LinearMap.comp_apply,
    LinearMap.comp_apply, hR, map_zero, map_zero, add_zero]

end LandauOperatorsConstants.HoldsAt

end CoreLean.WilsonLoop
