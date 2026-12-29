module

public import CoreLean.RetainedCriticalSupportedSliceReference
public import CoreLean.RetainedNestedDirichlet
public import CoreLean.RetainedSupportedBackgroundFixedChart
public import CoreLean.PotentialOrders

/-!
# The first fixed-point equation of a critical configuration from the second

Core `eq:fixed-point-maps` writes a critical configuration of the Landau slice in two ways,
as a fixed point of `Φ₀` with the lift `H₀` and as a fixed point of `Φ₁` with the lift `H₁`.
Upstream constructs both and identifies their *reconstructions*, but its supported background
retains the equation of the second only. Here we derive the first equation from the second.

## Main statements

* `SupportedAveragesLieC`: the averages of supported fields take values in `𝔤ᶜ`.
* `RetainedCriticalSupportedOperatorAlgebra.first_equation_of_second`: on the Landau slice a
  solution of the second equation solves `A = -C J - C ∇V_π(A) + H₁ b`.
* `isBigO_secondFixedPoint`: at a critical base the second fixed point is `O(B)` in its
  parameter `B`.
* `RetainedCriticalSupportedOperatorAlgebra.exists_first_path`: along a curve of constraint
  fields `b_t = O(t)` the critical configurations come from a path `A_t = O(t)` in the slice
  which solves the first equation.

## Implementation notes

The difference `W` of the two sides of the first equation is supported, lies in the Landau
slice and has zero averages. Testing the second equation with such fields `Y` gives
`⟪Y, 𝒯₁ W⟫ = 0`, where `𝒯₁` is the operator of `G₁`, since on the slice the two quadratic
corrections and the two potentials have the same pairings (`lem:functional`). The range of the
fluctuation covariance `C` consists of such fields, so `W = C 𝒯₁ W = 0`.

The data enter through the retained rows only, and are projected to the Lie algebra there. So
no hypothesis on the values of the curve is needed.

## References

Core, `eq:fixed-point-maps`, `prop:fixed-points`, `lem:functional`, `prop:potential`,
`thm:critical`(i).
-/

@[expose] public section

noncomputable section

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceIndex SequenceAverages SequenceOperators
  BlockFormDirichlet PairConcrete ConcretePairing CompressedInverse SFBounds Filter
  RetainedVariational
open scoped Matrix.Norms.L2Operator Topology

variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N} {hG : G.LieInput}
  {Ω : Set (Tor (ellT S.L S.mT))} {U : Config N (SequenceAverages.N0 S)}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Lie" => lieForms (n := SequenceAverages.N0 S) hG
local notation "logM" => (fun W : Matˣ ↦ LogM (W : Mat))
local notation "J₀" => current (aC S) hG U
local notation "Q[" U "]" => Qseq S (fun _ ↦ True) logM U
local notation "⟪" A ", " B "⟫" => pairForm1 (aC S) A B

variable (hG Ω U) in
/-- The averages of the fields supported on the inner domain take values in `𝔤ᶜ` on the
retained rows. Upstream's operator charts have this as their field `vectorAverage`
(`RetainedNestedDirichletPairData`, `RetainedDivergenceOperatorChartAt`). It needs more than a
field `U` with values in the group, since the logarithms in the average must stay in the Lie
algebra: `exists_supportedAveragesLieC` proves it at a regular field. -/
def SupportedAveragesLieC : Prop :=
  ∀ A : Forms, piF1 hG (S.ef ⁻¹' Ω) A = A → ∀ c : retainedLayerBonds S Ω, Q[U] A c.val ∈ G.lieC

/-- A test field with zero averages sees only the source of a constrained response. -/
theorem pair_retainedNestedConstrainedResponse {T : Module.End ℂ Forms} {μ : LBond S → Mat}
    {f Y : Forms} (hT : IsUnit (ckern (piF1 hG (S.ef ⁻¹' Ω)) T))
    (hL : IsUnit (kerLin (ι := retainedLayerBonds S Ω) (V := lieCE hG)
      (retainedLayerGreenKernel hG (ΩD := Ω) U (cinv (piF1 hG (S.ef ⁻¹' Ω)) T))))
    (hQ : SupportedAveragesLieC hG Ω U)
    (hY : piF1 hG (S.ef ⁻¹' Ω) Y = Y) (hY₀ : ∀ c : retainedLayerBonds S Ω, Q[U] Y c.val = 0) :
    ⟪Y, T (retainedNestedConstrainedResponse hG Ω U T μ f)⟫ = ⟪Y, f⟫ := by
  obtain ⟨-, -, ν, -, h⟩ := retained_nested_response_equations hG Ω U T μ f hT hL hQ
  have hp (Z : Forms) : ⟪Y, piF1 hG (S.ef ⁻¹' Ω) Z⟫ = ⟪Y, Z⟫ := by
    rw [← CriticalSequence.piF1_symm, hY]
  rw [← hp, h, map_add, hp, hp, pairForm1_symm (A' := QseqStar S _ _ U _), QseqStar_spec]
  refine add_eq_left.mpr ((wpair_apply _ _ _).trans (Finset.sum_eq_zero fun c _ ↦ ?_))
  by_cases hc : c ∈ retainedLayerBonds S Ω
  · simp [hY₀ ⟨c, hc⟩, ntr]
  · simp [extendLayerData_zero S _ hc, ntr]

/-- The first lift is supported on the inner domain and has the prescribed averages on the
retained rows (Core `thm:landau-operators`(iv)), given the two inverses. -/
theorem dirichletH1_averages {J : Forms} (hT : IsUnit (ckern (piF1 hG (S.ef ⁻¹' Ω))
      (dirichletG1Operator hG Ω U J)))
    (hL : IsUnit (kerLin (ι := retainedLayerBonds S Ω) (V := lieCE hG)
      (retainedLayerGreenKernel hG (ΩD := Ω) U (dirichletG1 hG Ω U J))))
    (hQ : SupportedAveragesLieC hG Ω U) (b : LBond S → Mat) (c : retainedLayerBonds S Ω) :
    Q[U] (dirichletH1 hG Ω U J b) c.val = piProj hG (b c.val) := by
  have h : dirichletH1 hG Ω U J b =
      retainedNestedConstrainedResponse hG Ω U (dirichletG1Operator hG Ω U J) b 0 := by
    simp only [retainedNestedConstrainedResponse, map_zero, sub_zero, zero_add]
    rfl
  rw [h]
  exact (retained_nested_response_equations hG Ω U _ b 0 hT hL hQ).2.1 c

/-- The covariance `C` maps every field into the supported fluctuations of the Landau slice. -/
theorem RetainedCriticalSupportedOperatorAlgebra.covariance_mem
    (h : RetainedCriticalSupportedOperatorAlgebra hG Ω U)
    (hQ : SupportedAveragesLieC hG Ω U) (X : Forms) :
    piF1 hG (S.ef ⁻¹' Ω) (retainedFluctuationCovariance hG Ω U J₀ X) =
        retainedFluctuationCovariance hG Ω U J₀ X ∧
      (∀ c : retainedLayerBonds S Ω, Q[U] (retainedFluctuationCovariance hG Ω U J₀ X) c.val = 0) ∧
      retainedFunctionalGauge hG Ω U (retainedFluctuationCovariance hG Ω U J₀ X) = 0 := by
  set C := retainedFluctuationCovariance hG Ω U J₀
  let P := piF1 hG (S.ef ⁻¹' Ω)
  let F := dirichletG1 hG Ω U J₀
  have hF (Z) : P (F Z) = F Z := P_cinv (piF1_idem hG _) Z
  have hC (Z) : C Z = F Z - F (retainedFluctuationD hG Ω U (RsD S hG (fun _ ↦ True) logM U 1
      (S.ef ⁻¹' Ω) (retainedFluctuationDs hG Ω U (F Z)))) -
      dirichletH1 hG Ω U J₀ (retainedFluctuationQ hG Ω U (F Z)) := rfl
  have hH (ν) : P (dirichletH1 hG Ω U J₀ ν) = dirichletH1 hG Ω U J₀ ν := hF _
  have hP (Z) : P (C Z) = C Z := by rw [hC, map_sub, map_sub, hF, hF, hH]
  refine ⟨hP X, fun c ↦ ?_, ?_⟩
  · have hq := congrFun (LinearMap.congr_fun h.covQ X) c.val
    simp only [retainedFluctuationQ, LinearMap.comp_apply, retainedLayerExtendL_eq,
      extendLayerData, dite_eq_left c.2] at hq
    change piProj hG (Q[U] (P (C X)) c.val) = 0 at hq
    rwa [hP, RelativeAverage.piProj_self hG (hQ _ (hP X) c)] at hq
  have hreal {Z : Forms} (hZ : ∀ i x, Z i x ∈ G.lie) :
      retainedFunctionalGauge hG Ω U (C (P Z)) = 0 := by
    have hr : P Z ∈ retainedRealForms hG Ω := by
      refine ⟨piF1_idem hG _ Z, fun i x ↦ ?_⟩
      change (bondsOf (S.ef ⁻¹' Ω) i).indicator (fun y ↦ piProj hG (Z i y)) x ∈ G.lie
      by_cases hx : x ∈ bondsOf (S.ef ⁻¹' Ω) i
      · rw [Set.indicator_of_mem hx,
          RelativeAverage.piProj_self hG (G.lie_subset_lieC (hZ i x))]
        exact hZ i x
      · rw [Set.indicator_of_notMem hx]
        exact G.zero_mem_lie
    have hg := (h.rangeReal _ hr).2
    change RsD S hG (fun _ ↦ True) logM U 1 (S.ef ⁻¹' Ω)
      (piF0 hG (S.ef ⁻¹' Ω) (Ds1L (aC S) U (P (C (P Z))))) = 0 at hg
    rwa [hP, retainedFluctuation_RsD_piF0] at hg
  have hCP (Z) : C (P Z) = C Z := by
    have : F (P Z) = F Z := cinv_P (piF1_idem hG _) Z
    rw [hC, hC, this]
  choose Y hY Y' hY' he using fun i x ↦
    RelativeAverage.lieC_parts (QLieC.piF1_mem hG (S.ef ⁻¹' Ω) X i x)
  have hX : P X = Y + Complex.I • Y' := funext fun i ↦ funext fun x ↦ (he i x).1
  rw [← hCP, ← piF1_idem hG _ X, hX]
  change retainedFunctionalGauge hG Ω U (C (P (Y + Complex.I • Y'))) = 0
  rw [map_add, map_smul, map_add, map_smul, map_add, map_smul, hreal hY, hreal hY', smul_zero,
    add_zero]

/-- On the Landau slice the two potentials have the same derivative along the slice. -/
theorem pair_potentialGradient_eq {a : ℝ} {D : Forms → retainedLayerBonds S Ω → Mat}
    (hf : RetainedFunctionalAtBackground hG Ω U J₀ a D)
    (hV : RetainedPotentialProperties hG a fun X : Lie ↦ retainedPotential hG Ω U J₀ D X.val)
    (hVπ : RetainedPotentialProperties hG a fun X : Lie ↦ retainedPotentialPi hG Ω U J₀ D X.val)
    {A Y : Lie} (hA : landauValueNorm (fun _ ↦ 1) (-1) A.val < a)
    (hA₀ : retainedFunctionalGauge hG Ω U A.val = 0)
    (hY₀ : retainedFunctionalGauge hG Ω U Y.val = 0) :
    ⟪Y.val, retainedPotentialGradient hG (fun X : Lie ↦ retainedPotential hG Ω U J₀ D X.val) A⟫ =
      ⟪Y.val, retainedPotentialGradient hG
        (fun X : Lie ↦ retainedPotentialPi hG Ω U J₀ D X.val) A⟫ := by
  have hAl := hV.2.2.2.2.2 A hA Y
  have hAl' := hVπ.2.2.2.2.2 A hA Y
  refine hAl.unique (hAl'.congr_of_eventuallyEq ?_)
  have hc : Continuous fun z : ℂ ↦ landauValueNorm (fun _ ↦ 1) (-1) (A + z • Y : Lie).val := by
    simp_rw [← retainedLinearisingFineScale_norm]
    fun_prop
  filter_upwards [hc.continuousAt.eventually (gt_mem_nhds (by simpa using hA))] with z hz
  have hs : retainedFunctionalGauge hG Ω U (A + z • Y : Lie).val = 0 := by
    change retainedFunctionalGauge hG Ω U (A.val + z • Y.val) = 0
    rw [map_add, map_smul, hA₀, hY₀, smul_zero, add_zero]
  obtain ⟨-, hd, hzero⟩ := hf.1 _ (A + z • Y : Lie).2 hz.le
  exact sub_eq_zero.mp (hd.trans (hzero rfl hs).2.1)

/-- The inverse of the layer operator reads its data on the retained rows only. -/
theorem retainedLayerInverseL_extend_restrict (hG : G.LieInput)
    (U : Config N (SequenceAverages.N0 S)) (F : Module.End ℂ Forms) (b : LBond S → Mat) :
    retainedLayerInverseL hG Ω U F (retainedLayerExtendL Ω (retainedLayerRestrictL Ω b)) =
      retainedLayerInverseL hG Ω U F b := by
  have he : retainedLayerRestrictL Ω (retainedLayerExtendL Ω (retainedLayerRestrictL Ω b)) =
      retainedLayerRestrictL Ω b := by
    funext c
    rw [retainedLayerExtendL_eq]
    exact dite_eq_left c.2
  simp only [retainedLayerInverseL, LinearMap.comp_apply, he]

/-- The first lift reads its data on the retained rows only. -/
theorem dirichletH1_extend_restrict (hG : G.LieInput) (U : Config N (SequenceAverages.N0 S))
    (J : Forms) (b : LBond S → Mat) :
    dirichletH1 hG Ω U J (retainedLayerExtendL Ω (retainedLayerRestrictL Ω b)) =
      dirichletH1 hG Ω U J b := by
  simp only [dirichletH1, LinearMap.comp_apply, retainedLayerInverseL_extend_restrict]

/-- The second lift reads its data on the retained rows only. -/
theorem dirichletH0_extend_restrict (hG : G.LieInput) (U : Config N (SequenceAverages.N0 S))
    (b : LBond S → Mat) :
    dirichletH0 hG Ω U (retainedLayerExtendL Ω (retainedLayerRestrictL Ω b)) =
      dirichletH0 hG Ω U b := by
  simp only [dirichletH0, LinearMap.comp_apply, retainedLayerInverseL_extend_restrict]

/-- **The first equation of Core `eq:fixed-point-maps` follows from the second** on the
Landau slice. -/
theorem RetainedCriticalSupportedOperatorAlgebra.first_equation_of_second
    (h : RetainedCriticalSupportedOperatorAlgebra hG Ω U)
    (hQ : SupportedAveragesLieC hG Ω U)
    {a : ℝ} {D : Forms → retainedLayerBonds S Ω → Mat}
    (hf : RetainedFunctionalAtBackground hG Ω U J₀ a D)
    (hV : RetainedPotentialProperties hG a fun X : Lie ↦ retainedPotential hG Ω U J₀ D X.val)
    (hVπ : RetainedPotentialProperties hG a fun X : Lie ↦ retainedPotentialPi hG Ω U J₀ D X.val)
    {A : Lie} {b : LBond S → Mat}
    (hA : landauValueNorm (fun _ ↦ 1) (-1) A.val < a)
    (hK : retainedFunctionalGauge hG Ω U A.val = 0)
    (h₂ : A.val = retainedSecondProjectedGreen hG Ω U J₀
      (dirichletDelta2 hG Ω U J₀ (dirichletH0 hG Ω U b) - J₀ -
        retainedPotentialGradient hG (fun X : Lie ↦ retainedPotential hG Ω U J₀ D X.val) A) +
      dirichletH0 hG Ω U b) :
    A.val = -retainedFluctuationCovariance hG Ω U J₀ J₀ -
      retainedFluctuationCovariance hG Ω U J₀ (retainedPotentialGradient hG
        (fun X : Lie ↦ retainedPotentialPi hG Ω U J₀ D X.val) A) + dirichletH1 hG Ω U J₀ b := by
  let P := piF1 hG (S.ef ⁻¹' Ω)
  let C := retainedFluctuationCovariance hG Ω U J₀
  let T := dirichletG1Operator hG Ω U J₀
  let F := dirichletG1 hG Ω U J₀
  let K := retainedFunctionalGauge hG Ω U
  let Δ₂ := dirichletDelta2 hG Ω U J₀
  let N := retainedPotentialGradient hG (fun X : Lie ↦ retainedPotential hG Ω U J₀ D X.val) A
  let Nπ := retainedPotentialGradient hG (fun X : Lie ↦ retainedPotentialPi hG Ω U J₀ D X.val) A
  let B₀ := dirichletH0 hG Ω U b
  let B₁ := dirichletH1 hG Ω U J₀ b
  have hB₀ : B₀ = retainedNestedConstrainedResponse hG Ω U (DeltaAD S hG (fun _ ↦ True) logM U 1
      (S.ef ⁻¹' Ω) (aC_ne S)) b 0 := by
    simp only [B₀, retainedNestedConstrainedResponse, map_zero, sub_zero, zero_add]
    rfl
  have hB₁ : B₁ = retainedNestedConstrainedResponse hG Ω U T b 0 := by
    simp only [B₁, retainedNestedConstrainedResponse, map_zero, sub_zero, zero_add]
    rfl
  have hG₂ (f) : retainedSecondProjectedGreen hG Ω U J₀ f =
      retainedNestedConstrainedResponse hG Ω U (dirichletGcOperator hG Ω U J₀) 0 f := by
    simp only [retainedNestedConstrainedResponse, zero_sub, map_neg, ← sub_eq_add_neg]
    rfl
  obtain ⟨hP₀, hQ₀, -⟩ := retained_nested_response_equations hG Ω U _ b 0 h.units.2.2 h.layerZero hQ
  have hP₁ : P B₁ = B₁ := P_cinv (piF1_idem hG _) _
  have hQ₁ := dirichletH1_averages h.fine h.layer hQ b
  rw [← hB₀] at hP₀ hQ₀
  obtain ⟨hP₂, hQ₂, -⟩ := retained_nested_response_equations hG Ω U _ 0
    (Δ₂ B₀ - J₀ - N) h.fineSecond h.layerSecond hQ
  rw [← hG₂] at hP₂ hQ₂
  have hPA : P A.val = A.val := by
    rw [h₂, map_add]
    exact congrArg₂ (· + ·) hP₂ hP₀
  have hKB : K B₁ = 0 := by
    have := ((retained_critical_supported_reference_gauge hG Ω U h).2
      (retainedLayerRestrictL Ω b)).2
    rwa [LinearMap.comp_apply (dirichletH1 hG Ω U J₀), dirichletH1_extend_restrict] at this
  -- the second equation, tested on the slice
  have htest {Y : Forms} (hY : P Y = Y) (hY₀ : ∀ c : retainedLayerBonds S Ω, Q[U] Y c.val = 0)
      (hYK : K Y = 0) : ⟪Y, T A.val⟫ = -⟪Y, J₀ + Nπ⟫ := by
    have ha := pair_retainedNestedConstrainedResponse (μ := b) (f := 0) h.units.2.2 h.layerZero
      hQ hY hY₀
    have hc := pair_retainedNestedConstrainedResponse (μ := 0) (f := Δ₂ B₀ - J₀ - N)
      h.fineSecond h.layerSecond hQ hY hY₀
    rw [← hB₀] at ha
    rw [← hG₂] at hc
    obtain ⟨hd, hd'⟩ := hf.2 Y A.val hYK hK
    have hN : ⟪Y, N⟫ = ⟪Y, Nπ⟫ := pair_potentialGradient_eq (Y := ⟨Y, by
      rw [← hY]; exact QLieC.piF1_mem hG _ Y⟩) hf hV hVπ hA hK hYK
    have hs : ⟪Y, dirichletGcOperator hG Ω U J₀ A.val⟫ = -⟪Y, J₀ + N⟫ := by
      have he : ⟪Y, dirichletGcOperator hG Ω U J₀ B₀⟫ = ⟪Y, (0 : Forms)⟫ - ⟪Y, Δ₂ B₀⟫ := by
        rw [← ha, dirichletGcOperator, LinearMap.sub_apply, map_sub]
      rw [h₂, map_add, map_add]
      refine (congrArg₂ (· + ·) hc he).trans ?_
      simp only [map_sub, map_add, map_zero]
      ring
    rw [map_add, ← hN, ← map_add, ← hs]
    change ⟪Y, _ - (dirichletDeltaPi S hG (retainedFunctionalData Ω U J₀) A.val +
      dirichletDelta2pi hG Ω U J₀ A.val)⟫ = ⟪Y, _ - dirichletDelta2 hG Ω U J₀ A.val⟫
    rw [map_sub, map_sub, map_add, hd, hd', zero_add]
  let W := A.val - B₁
  have hPW : P W = W := by rw [map_sub, hPA, hP₁]
  have hQW (c : retainedLayerBonds S Ω) : Q[U] W c.val = 0 := by
    have hA : Q[U] A.val c.val = piProj hG (b c.val) := by
      rw [h₂, map_add, Pi.add_apply, hQ₂, hQ₀, Pi.zero_apply,
        RelativeAverage.piProj_self hG (G.lieCSubmodule hG).zero_mem, zero_add]
    rw [map_sub, Pi.sub_apply, hA, hQ₁, sub_self]
  have hKW : K W = 0 := by rw [map_sub, hK, hKB, sub_zero]
  have hW : C (T W) = W := by
    have hF : F (T W) = W := by
      conv_lhs => rw [← hPW]
      exact (cinv_T_P (piF1_idem hG _) h.fine W).trans hPW
    have hR : RsD S hG (fun _ ↦ True) logM U 1 (S.ef ⁻¹' Ω)
        (retainedFluctuationDs hG Ω U W) = 0 := by
      change RsD S hG (fun _ ↦ True) logM U 1 (S.ef ⁻¹' Ω)
        (piF0 hG (S.ef ⁻¹' Ω) (Ds1L (aC S) U (P W))) = 0
      rw [hPW, retainedFluctuation_RsD_piF0]
      exact hKW
    have hq : retainedFluctuationQ hG Ω U W = 0 := by
      have : retainedLayerRestrictL Ω (Q[U] (P W)) = 0 := by
        rw [hPW]
        exact funext hQW
      change retainedLayerExtendL Ω (piFun hG (retainedLayerBonds S Ω)
        (retainedLayerRestrictL Ω (Q[U] (P W)))) = 0
      rw [this, map_zero, map_zero]
    change retainedFluctuationCovariance hG Ω U J₀ (T W) = W
    rw [h.cov, LinearMap.comp_apply]
    change retainedFluctuationProjection hG Ω U J₀ (F (T W)) = W
    rw [hF]
    simp only [retainedFluctuationProjection, LinearMap.sub_apply, LinearMap.comp_apply, hR, hq,
      map_zero, sub_zero]
    exact hPW
  have key : W = -C (J₀ + Nπ) := by
    refine sub_eq_zero.mp ((pairForm1_nondegenerate (a0_pos S)).2 _ fun Z ↦ ?_)
    have hsymm := retainedFluctuationCovariance_symm hG Ω U J₀ h.units h.fine h.layer
    obtain ⟨hZ, hZ₀, hZK⟩ := h.covariance_mem hQ Z
    have h₁ := pair_retainedNestedConstrainedResponse (μ := b) (f := 0) h.fine h.layer hQ hZ hZ₀
    rw [← hB₁, map_zero] at h₁
    have hCW : ⟪Z, W⟫ = ⟪C Z, T W⟫ := by
      conv_lhs => rw [← hW]
      exact (hsymm Z (T W)).symm
    have hTW : ⟪C Z, T W⟫ = ⟪C Z, T A.val⟫ - ⟪C Z, T B₁⟫ := by rw [map_sub, map_sub]
    rw [map_sub, hCW, hTW, htest hZ hZ₀ hZK, h₁, sub_zero, map_neg, ← hsymm, sub_self]
  rw [← sub_eq_iff_eq_add]
  exact key.trans (by rw [map_add, neg_add, ← sub_eq_add_neg])

variable (hG U) in
/-- The converse of upstream's `landauFieldNorm_controls` with the weight one, on the fields
with values in the complexified Lie algebra. -/
theorem exists_landauFieldNorm_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ A ∈ lieForms (n := SequenceAverages.N0 S) hG,
      landauFieldNorm U (fun _ ↦ 1) A ≤ C * ‖A‖ := by
  obtain ⟨C, hC, h⟩ := (retainedDivergenceFixedFieldEquiv hG U).toContinuousLinearMap.bound
  exact ⟨C, hC.le, fun A hA ↦
    (retainedDivergenceFixedFieldEquiv_norm hG U ⟨A, hA⟩).symm.trans_le (h ⟨A, hA⟩)⟩

/-- The second fixed point is of the first order in its parameter, by the contraction in
Core `prop:fixed-points` and the vanishing of the current at a critical base. -/
theorem isBigO_secondFixedPoint {a a₄ : ℝ} {D : Forms → retainedLayerBonds S Ω → Mat}
    {F₀ : Lie → Forms} (ha₄ : 0 < a₄) (ha : 0 < a)
    (hfix : ∀ A : Lie, landauFieldNorm U (fun _ ↦ 1) A.val ≤ a₄ →
      RetainedDivergenceFixedOnBall hG U a₄ (retainedDivergenceFixedMapZero hG Ω U J₀ D A) (F₀ A))
    (hV : RetainedPotentialProperties hG a fun X : Lie ↦ retainedPotential hG Ω U J₀ D X.val)
    (hJ : retainedSecondProjectedGreen hG Ω U J₀ J₀ = 0) :
    F₀ =O[𝓝 0] fun A : Lie ↦ A := by
  let n := landauFieldNorm U (fun _ ↦ 1)
  obtain ⟨C, hC, hn⟩ := landauFieldNorm_controls U (fun _ ↦ 1) fun _ ↦ zero_lt_one
  obtain ⟨C', hC', hn'⟩ := exists_landauFieldNorm_le hG U
  have hn₀ : n (0 : Lie).val = 0 := by
    refine le_antisymm (by simpa using hn' 0 (lieForms hG).zero_mem)
      (landauFieldNorm_nonneg U _ (fun _ ↦ zero_le_one) _)
  let F := LinearMap.toContinuousLinearMap
    (retainedSecondProjectedGreen hG Ω U J₀ : Forms →ₗ[ℂ] Forms)
  let N := retainedPotentialGradient hG (fun X : Lie ↦ retainedPotential hG Ω U J₀ D X.val)
  let Δ₂ := LinearMap.toContinuousLinearMap (dirichletDelta2 hG Ω U J₀ : Forms →ₗ[ℂ] Forms)
  let g (B : Lie) : Forms := F (Δ₂ B.val) - F (N B)
  have hg : g =O[𝓝 0] fun A : Lie ↦ A := by
    have h0 : g 0 = 0 := by
      have : N 0 = 0 := hV.2.2.2.1
      simp [g, this]
    have hN : DifferentiableAt ℂ N 0 := (hV.2.1 0 (by
      change landauValueNorm (S := S) (fun _ ↦ 1) (-1) (0 : Forms) < a
      rwa [← retainedLinearisingFineScale_norm, map_zero, norm_zero])).differentiableAt
    have hd : DifferentiableAt ℂ g 0 :=
      ((F.comp (Δ₂.comp (lieForms hG).subtypeL)).differentiableAt).sub
        (F.differentiableAt.comp _ hN)
    have := hd.isBigO_sub
    simp only [h0, sub_zero] at this
    exact this
  have hball : ∀ᶠ B : Lie in 𝓝 0, n B.val ≤ a₄ := by
    have hc : Continuous fun B : Lie ↦ n B.val :=
      (landauFieldNorm_one_continuous U).comp continuous_subtype_val
    exact (hc.continuousAt.eventually (gt_mem_nhds (hn₀.trans_lt ha₄))).mono fun _ h ↦ h.le
  refine Asymptotics.IsBigO.trans (Asymptotics.IsBigO.of_bound (2 * C * C') ?_) hg
  filter_upwards [hball] with B hB
  obtain ⟨hmaps, hcontr, hmem, hle, -, hfx⟩ := hfix B hB
  rw [show retainedLieProjection hG (F₀ B) = ⟨F₀ B, hmem⟩ from
    retainedLieProjection_self hG ⟨F₀ B, hmem⟩] at hfx
  have hg₀ : retainedDivergenceFixedMapZero hG Ω U J₀ D B 0 = g B := by
    simp only [retainedDivergenceFixedMapZero, hJ, neg_zero, zero_add]
    rfl
  have hgm : g B ∈ lieForms hG := hg₀ ▸ (hmaps 0 (hn₀.trans_le ha₄.le)).1
  have h₁ : n (F₀ B - g B) ≤ 1 / 2 * n (F₀ B) := by
    have := hcontr ⟨F₀ B, hmem⟩ 0 hle (hn₀.trans_le ha₄.le)
    rwa [hfx, hg₀, ZeroMemClass.coe_zero, sub_zero] at this
  have h₂ : n (F₀ B) ≤ n (F₀ B - g B) + n (g B) := by
    simpa using landauFieldNorm_add_le U (fun _ ↦ 1) (fun _ ↦ zero_le_one) (F₀ B - g B) (g B)
  calc
    ‖F₀ B‖ ≤ C * (2 * (C' * ‖g B‖)) := by
      refine (hn _).trans (mul_le_mul_of_nonneg_left ?_ hC)
      have := hn' _ hgm
      change n (F₀ B) ≤ _
      change n (g B) ≤ _ at this
      linarith
    _ = 2 * C * C' * ‖g B‖ := by ring

/-- **The linearised path of a line of data** (Core `thm:critical`(i), `eq:fixed-point-maps`).
Along a curve `b` of constraint fields of the first order at `0`, the reconstruction by the
second fixed point comes from a path `A` in the Landau slice, of the first order at `0`, which
solves the first equation. We assume in `hK` that the reconstruction satisfies the gauge
condition along the curve. For the configurations of a chart at a critical base this is part of
their construction (`dataActionSlice_of_fixedChart`). -/
theorem RetainedCriticalSupportedOperatorAlgebra.exists_first_path
    (h : RetainedCriticalSupportedOperatorAlgebra hG Ω U)
    (hQ : SupportedAveragesLieC hG Ω U)
    {a a₄ : ℝ} {D : Forms → retainedLayerBonds S Ω → Mat} {F₀ : Lie → Forms}
    (ha : 0 < a) (ha₄ : 0 < a₄)
    (hf : RetainedFunctionalAtBackground hG Ω U J₀ a D)
    (hV : RetainedPotentialProperties hG a fun X : Lie ↦ retainedPotential hG Ω U J₀ D X.val)
    (hVπ : RetainedPotentialProperties hG a fun X : Lie ↦ retainedPotentialPi hG Ω U J₀ D X.val)
    (hfix : ∀ A : Lie, landauFieldNorm U (fun _ ↦ 1) A.val ≤ a₄ →
      RetainedDivergenceFixedOnBall hG U a₄ (retainedDivergenceFixedMapZero hG Ω U J₀ D A) (F₀ A))
    (hJ : retainedSecondProjectedGreen hG Ω U J₀ J₀ = 0)
    {b : ℝ → LBond S → Mat} (hbO : b =O[𝓝 0] fun t : ℝ ↦ t)
    (hK : ∀ᶠ t in 𝓝 0, retainedFunctionalGauge hG Ω U (retainedDivergenceFixedSolution hG Ω U J₀
      D F₀ (dirichletH0 hG Ω U ∘ₗ retainedLayerExtendL Ω) (retainedLayerRestrictL Ω (b t))) = 0) :
    ∃ A : ℝ → Lie, A =O[𝓝 0] (fun t : ℝ ↦ t) ∧ ∀ᶠ t in 𝓝 0,
      piF1 hG (S.ef ⁻¹' Ω) (A t).val = (A t).val ∧
      landauValueNorm (fun _ ↦ 1) (-1) (A t).val < a ∧
      retainedFunctionalGauge hG Ω U (A t).val = 0 ∧
      (A t).val = -retainedFluctuationCovariance hG Ω U J₀ J₀ -
        retainedFluctuationCovariance hG Ω U J₀ (retainedPotentialGradient hG
          (fun X : Lie ↦ retainedPotentialPi hG Ω U J₀ D X.val) (A t)) +
        dirichletH1 hG Ω U J₀ (b t) ∧
      retainedDivergenceFixedSolution hG Ω U J₀ D F₀
        (dirichletH0 hG Ω U ∘ₗ retainedLayerExtendL Ω) (retainedLayerRestrictL Ω (b t)) =
          (A t).val - retainedLinearisingHpi hG Ω U J₀ (D (A t).val) := by
  let n := landauFieldNorm U (fun _ ↦ 1)
  let H₀ := LinearMap.toContinuousLinearMap (dirichletH0 hG Ω U)
  let B (t : ℝ) : Lie := retainedLieProjection hG (H₀ (b t))
  let A (t : ℝ) : Lie := retainedLieProjection hG (F₀ (B t)) + B t
  have hBO : B =O[𝓝 0] fun t : ℝ ↦ t :=
    (((retainedLieProjection hG).comp H₀).isBigO_comp b _).trans hbO
  have hB₀ : Tendsto B (𝓝 0) (𝓝 0) := hBO.trans_tendsto tendsto_id
  have hAO : A =O[𝓝 0] fun t : ℝ ↦ t :=
    ((((retainedLieProjection hG).isBigO_comp (F₀ ∘ B) _).trans
      ((isBigO_secondFixedPoint ha₄ ha hfix hV hJ).comp_tendsto hB₀)).trans hBO).add hBO
  have hval (t) : (B t).val = dirichletH0 hG Ω U (b t) := by
    have hm : dirichletH0 hG Ω U (b t) ∈ lieForms hG := by
      have : piF1 hG (S.ef ⁻¹' Ω) (dirichletH0 hG Ω U (b t)) = dirichletH0 hG Ω U (b t) :=
        P_cinv (piF1_idem hG _) _
      rw [← this]
      exact QLieC.piF1_mem hG _ _
    exact congrArg Subtype.val (retainedLieProjection_self hG ⟨_, hm⟩)
  have hball : ∀ᶠ t in 𝓝 0, n (B t).val ≤ a₄ := by
    have hc : Continuous fun B : Lie ↦ n B.val :=
      (landauFieldNorm_one_continuous U).comp continuous_subtype_val
    have hn₀ : n (0 : Lie).val < a₄ := by
      obtain ⟨C, -, hn⟩ := exists_landauFieldNorm_le hG U
      exact (by simpa using hn 0 (lieForms hG).zero_mem : n (0 : Forms) ≤ 0).trans_lt ha₄
    exact ((hc.tendsto 0).comp hB₀).eventually (gt_mem_nhds hn₀) |>.mono fun _ h ↦ h.le
  have hsmall : ∀ᶠ t in 𝓝 0, landauValueNorm (fun _ ↦ 1) (-1) (A t).val < a := by
    have hc : Continuous fun B : Lie ↦ landauValueNorm (fun _ ↦ 1) (-1) B.val := by
      simp_rw [← retainedLinearisingFineScale_norm]
      fun_prop
    refine ((hc.tendsto 0).comp (hAO.trans_tendsto tendsto_id)).eventually (gt_mem_nhds ?_)
    change landauValueNorm (S := S) (fun _ ↦ 1) (-1) (0 : Forms) < a
    rwa [← retainedLinearisingFineScale_norm, map_zero, norm_zero]
  refine ⟨A, hAO, ?_⟩
  filter_upwards [hball, hsmall, hK] with t hB ht hKt
  obtain ⟨-, -, hmem, -, -, hfx⟩ := hfix (B t) hB
  have hF : retainedLieProjection hG (F₀ (B t)) = ⟨F₀ (B t), hmem⟩ :=
    retainedLieProjection_self hG ⟨F₀ (B t), hmem⟩
  have hAt : (A t).val = F₀ (B t) + dirichletH0 hG Ω U (b t) := by
    rw [← hval]
    exact congrArg (fun X : Lie ↦ X.val + (B t).val) hF
  have hsol : retainedDivergenceFixedSolution hG Ω U J₀ D F₀
      (dirichletH0 hG Ω U ∘ₗ retainedLayerExtendL Ω) (retainedLayerRestrictL Ω (b t)) =
        (A t).val - retainedLinearisingHpi hG Ω U J₀ (D (A t).val) := by
    simp only [retainedDivergenceFixedSolution, LinearMap.comp_apply, dirichletH0_extend_restrict]
    rw [hAt]
    rfl
  have hKA : retainedFunctionalGauge hG Ω U (A t).val = 0 := by
    have hπ := LinearMap.congr_fun (retained_critical_supported_reference_gauge hG Ω U h).1
      (D (A t).val)
    rw [hsol, map_sub] at hKt
    rwa [show retainedFunctionalGauge hG Ω U (retainedLinearisingHpi hG Ω U J₀ (D (A t).val)) = 0
      from hπ, sub_zero] at hKt
  have h₂ : (A t).val = retainedSecondProjectedGreen hG Ω U J₀
      (dirichletDelta2 hG Ω U J₀ (dirichletH0 hG Ω U (b t)) - J₀ -
        retainedPotentialGradient hG (fun X : Lie ↦ retainedPotential hG Ω U J₀ D X.val) (A t)) +
      dirichletH0 hG Ω U (b t) := by
    have hfx' : F₀ (B t) = _ := hfx.symm
    rw [hAt, ← hval, hfx']
    simp only [retainedDivergenceFixedMapZero, map_sub]
    rw [neg_add_eq_sub]
  refine ⟨?_, ht, hKA, h.first_equation_of_second hQ hf hV hVπ ht hKA h₂, hsol⟩
  rw [h₂, map_add, retained_nested_projected_green_supported]
  exact congrArg (_ + ·) (P_cinv (piF1_idem hG _) _)

end CoreLean.WalkLocal
