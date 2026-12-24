module

public import CoreLean.RetainedCriticalSliceDerivative
public import CoreLean.RetainedCriticalSlicePositive
public import CoreLean.RetainedCriticalSupportedVariation
public import CoreLean.RetainedDivergenceFixedReal
public import CoreLean.RetainedCriticalSliceMinimum

@[expose] public section

/-! The first fixed solution on the supported affine Landau slice. -/

namespace CoreLean.RetainedVariational

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators PairConcrete ConcretePairing
  RetainedGauge BlockFormDirichlet WalkLocal SFBounds Filter Topology Set CompressedInverse
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "Torus" => Tor (ellT S.L S.mT)
local notation "Rows[" ΩD "]" => (retainedLayerBonds S ΩD → Mat)
local notation "Lie[" hG "]" => lieForms (n := SequenceAverages.N0 S) hG
local notation "logM" => (fun W : Matˣ => LogM (W : Mat))
local notation "Q[" U "]" => Qseq S (fun _ => True) logM U
local notation "Qs[" U "]" => QseqStar S (fun _ => True) logM U
local notation "⟪" A ", " B "⟫" => pairForm1 (aC S) A B

/-- The real supported affine Landau slice, centred on the physical first lift. -/
def RetainedSupportedCriticalSlice (hG : G.LieInput) (ΩD : Set Torus) (U : Cfg) (a₄ : ℝ)
    (b : Rows[ΩD]) : Set Forms :=
  let J := current (aC S) hG U
  let B := dirichletH1 hG ΩD U J (retainedLayerExtendL ΩD b)
  {A | (∀ μ x, A μ x ∈ G.lie) ∧ piF1 hG (S.ef ⁻¹' ΩD) A = A ∧
    retainedLinearisingAverage ΩD U A = b ∧ retainedFunctionalGauge hG ΩD U A = 0 ∧
    landauFieldNorm U (fun _ => 1) (A-B) ≤ a₄}

private theorem supported_slice_tangent (hG : G.LieInput) (ΩD : Set Torus) (U : Cfg) (A : Forms)
    (hP : piF1 hG (S.ef ⁻¹' ΩD) A = A) (hA : ∀ μ x, A μ x ∈ G.lie)
    (hQ : retainedLinearisingAverage ΩD U A = 0) (hK : retainedFunctionalGauge hG ΩD U A = 0) :
    A ∈ retainedRealFluctuations hG ΩD U := by
  refine ⟨⟨⟨hP,hA⟩,?_⟩,?_⟩
  · change retainedLayerExtendL ΩD (piFun hG (retainedLayerBonds S ΩD)
      (retainedLinearisingAverage ΩD U (piF1 hG (S.ef ⁻¹' ΩD) A))) = 0
    rw [hP,hQ,map_zero,map_zero]
  · change (RsD S hG (fun _ => True) logM U 1 (S.ef ⁻¹' ΩD))
      (retainedFluctuationDs hG ΩD U A) = 0
    unfold retainedFluctuationDs
    simp only [LinearMap.comp_apply,hP,retainedFluctuation_RsD_piF0]
    exact hK

/-- At the supported first fixed centre the physical precision and
nonlinear source cancel against each real tangent. -/
theorem retained_critical_supported_slice_source (hG : G.LieInput) (ΩD : Set Torus) (U : Cfg)
    (hUnits : RetainedPropagatorInvertible hG ΩD U)
    (D : Forms → Rows[ΩD]) (b : Rows[ΩD]) (W : Forms) {a₄ : ℝ} :
    let J := current (aC S) hG U
    let P₀ := piF1 hG (S.ef ⁻¹' ΩD)
    let F := dirichletG1 hG ΩD U J
    let T := retainedFluctuationFinePrecision hG ΩD U J
    let C := retainedFluctuationCovariance hG ΩD U J
    let P := retainedFluctuationProjection hG ΩD U J
    let B := dirichletH1 hG ΩD U J (retainedLayerExtendL ΩD b)
    let Bₗ := retainedLieProjection hG B
    let A := W+B
    let Nπ := retainedPotentialGradient hG (fun X : Lie[hG] => retainedPotentialPi hG ΩD U J D X.val)
    P₀ B = B →
    RetainedDivergenceFixedOnBall hG U a₄ (retainedDivergenceFixedMapOne hG ΩD U J D Bₗ) W →
    IsUnit (ckern P₀ (dirichletG1Operator hG ΩD U J)) →
    IsUnit (kerLin (ι := retainedLayerBonds S ΩD) (V := lieCE hG) (retainedLayerGreenKernel hG U F)) →
    C = P ∘ₗ F →
    ∀ Z : Forms, P₀ Z = Z → Q[U] Z = 0 → P Z = Z →
      ⟪Z,J + T A + Nπ (retainedLieProjection hG A)⟫ = 0 := by
  intro J P₀ F T C P B Bₗ A Nπ hPB hFixed hFine hLayer hCF Z hPZ hQZ hZ
  let Wₗ : Lie[hG] := ⟨W,hFixed.2.2.1⟩
  have hWl : retainedLieProjection hG W = Wₗ := retainedLieProjection_self hG Wₗ
  have hBl : Bₗ.val = B := by
    have hB : B ∈ lieForms hG := fun μ x => hPB ▸ QLieC.piF1_mem hG (S.ef ⁻¹' ΩD) B μ x
    exact congrArg Subtype.val (retainedLieProjection_self hG ⟨B,hB⟩)
  have hAL : retainedLieProjection hG A = Wₗ+Bₗ := by
    dsimp only [A,Bₗ]
    rw [map_add,hWl]
  have hF := hFixed.2.2.2.2.2
  change -C J - C (Nπ (retainedLieProjection hG W + Bₗ)) = W at hF
  rw [hWl] at hF
  have hW : W = -C (J + Nπ (Wₗ + Bₗ)) := hF.symm.trans (by rw [map_add]; abel)
  have hCT : C (T Z) = Z := by
    rw [hCF,LinearMap.comp_apply,(retainedFluctuationFinePrecision_green hG ΩD U J hFine Z).2,hPZ,hZ]
  have hSymT := retainedFluctuationFinePrecision_symm hG ΩD U J hUnits hFine
  have hSymC := retainedFluctuationCovariance_symm hG ΩD U J hUnits hFine hLayer
  let μ := retainedLayerInverseL hG ΩD U F (retainedLayerExtendL ΩD b)
  have hB : B = F (Qs[U] μ) := rfl
  have hInv := (retainedFluctuationFinePrecision_green hG ΩD U J hFine (Qs[U] μ)).1
  have hLift : ⟪Z,T B⟫ = 0 := by
    rw [hB]
    have H : T (F (Qs[U] μ)) = P₀ (Qs[U] μ) := hInv
    rw [H,←CriticalSequence.piF1_symm,hPZ,pairForm1_symm]
    rw [QseqStar_spec,hQZ,map_zero]
  have hCancel : ⟪Z,T W⟫ = -⟪Z,J + Nπ (Wₗ+Bₗ)⟫ := by
    rw [hW,map_neg,map_neg,←hSymT,←hSymC,hCT]
  dsimp only [A]
  rw [hAL,map_add]
  simp only [map_add,hLift,hCancel]
  abel

/-- The physical first fixed centre belongs to the supported real affine slice. -/
theorem retained_critical_supported_slice_center_mem (hG : G.LieInput) (hGc : IsClosed G.mats)
    (ΩD : Set Torus) (U : Cfg) (D : Forms → Rows[ΩD]) (b : Rows[ΩD]) (W : Forms)
    {a₃ a₄ : ℝ} (ha₄ : 0 ≤ a₄) (hr : 2*a₄ < a₃) :
    let J := current (aC S) hG U
    let P₀ := piF1 hG (S.ef ⁻¹' ΩD)
    let F := dirichletG1 hG ΩD U J
    let C := retainedFluctuationCovariance hG ΩD U J
    let P := retainedFluctuationProjection hG ΩD U J
    let B := dirichletH1 hG ΩD U J (retainedLayerExtendL ΩD b)
    let n := landauFieldNorm U (fun _ => 1)
    let Nπ := retainedPotentialGradient hG (fun X : Lie[hG] => retainedPotentialPi hG ΩD U J D X.val)
    P₀ B = B → (∀ μ x, B μ x ∈ G.lie) → retainedLinearisingAverage ΩD U B = b →
    retainedFunctionalGauge hG ΩD U B = 0 → n B ≤ a₄ →
    C = P ∘ₗ F →
    (∀ A ∈ retainedRealForms hG ΩD, C A ∈ retainedRealFluctuations hG ΩD U) →
    (∀ μ x, J μ x ∈ G.lie) →
    (∀ A : Lie[hG], (∀ μ x, A.val μ x ∈ G.lie) →
      landauValueNorm (fun _ => 1) (-1) A.val < a₃ → ∀ μ x, Nπ A μ x ∈ G.lie) →
    (∀ A : Forms, (∀ μ x, A μ x ∈ G.lie) →
      ∀ c : retainedLayerBonds S ΩD, retainedLinearisingAverage ΩD U A c ∈ G.lieC) →
    RetainedDivergenceFixedOnBall hG U a₄
      (retainedDivergenceFixedMapOne hG ΩD U J D (retainedLieProjection hG B)) W →
    W+B ∈ RetainedSupportedCriticalSlice hG ΩD U a₄ b := by
  intro J P₀ F C P B n Nπ hPB hBr hQB hKB hBn hCF hCr hJr hNπ hQr hFixed
  let Bₗ : Lie[hG] := ⟨B,fun μ x => G.lie_subset_lieC (hBr μ x)⟩
  let Φ := retainedDivergenceFixedMapOne hG ΩD U J D (retainedLieProjection hG B)
  have hBL : retainedLieProjection hG B = Bₗ := retainedLieProjection_self hG Bₗ
  have hΦ (A : Lie[hG]) (hAn : n A.val ≤ a₄) (hAr : ∀ μ x, A.val μ x ∈ G.lie) :
      Φ A ∈ retainedRealFluctuations hG ΩD U := by
    have hABr (μ : Fin 4) (x : Site (SequenceAverages.N0 S)) : (A+Bₗ).val μ x ∈ G.lie :=
      hG.add_mem _ (hAr μ x) _ (hBr μ x)
    have hABn : landauValueNorm (fun _ => 1) (-1) (A+Bₗ).val < a₃ := by
      have h := landauFieldNorm_add_le U (fun _ => 1) (fun _ => zero_le_one) A.val B
      exact (le_max_left _ _).trans_lt (h.trans_lt (by linarith only [hAn,hBn,hr]))
    let Z := J + Nπ (A+Bₗ)
    have hZr (μ : Fin 4) (x : Site (SequenceAverages.N0 S)) : Z μ x ∈ G.lie :=
      hG.add_mem _ (hJr μ x) _ (hNπ _ hABr hABn μ x)
    have hPZ : P₀ Z ∈ retainedRealForms hG ΩD := by
      refine ⟨piF1_idem hG _ _,fun μ x => ?_⟩
      change (bondsOf (S.ef ⁻¹' ΩD) μ).indicator (fun y => piProj hG (Z μ y)) x ∈ G.lie
      by_cases hx : x ∈ bondsOf (S.ef ⁻¹' ΩD) μ
      · rw [Set.indicator_of_mem hx,proj_of_mem hG (G.lie_subset_lieC (hZr μ x))]
        exact hZr μ x
      · rw [Set.indicator_of_notMem hx]
        exact G.zero_mem_lie
    have hCZ : C (P₀ Z) = C Z := by
      rw [hCF,LinearMap.comp_apply,LinearMap.comp_apply]
      have hF : F (P₀ Z) = F Z := cinv_P (piF1_idem hG (S.ef ⁻¹' ΩD)) Z
      rw [hF]
    have hEq : Φ A = -C (P₀ Z) := by
      change -C J - C (Nπ (A+retainedLieProjection hG B)) = _
      rw [hBL,hCZ,show Z = J+Nπ (A+Bₗ) from rfl,map_add]
      abel
    rw [hEq]
    exact (retainedRealFluctuations hG ΩD U).neg_mem (hCr _ hPZ)
  let A : Lie[hG] := ⟨W,hFixed.2.2.1⟩
  have hAn : n A.val ≤ a₄ := hFixed.2.2.2.1
  have hAr : ∀ μ x, A.val μ x ∈ G.lie :=
    retainedDivergence_fixed_real hG hGc U ha₄ Φ W hFixed (fun Z hZn hZr => (hΦ Z hZn hZr).1.1.2)
  have hA : Φ A = W := by
    have h : Φ (retainedLieProjection hG W) = W := hFixed.2.2.2.2.2
    rwa [retainedLieProjection_self hG A] at h
  have hW : W ∈ retainedRealFluctuations hG ΩD U := hA ▸ hΦ A hAn hAr
  have hPW := hW.1.1.1
  have hQW : retainedLinearisingAverage ΩD U W = 0 := by
    funext c
    have h : retainedLayerExtendL ΩD (piFun hG (retainedLayerBonds S ΩD)
        (retainedLinearisingAverage ΩD U (P₀ W))) = 0 := hW.1.2
    rw [hPW] at h
    have h' := congrFun h c.val
    simp only [retainedLayerExtendL,LinearMap.pi_apply,dite_eq_left c.property,
      piFun,LinearMap.coe_mk,Pi.zero_apply] at h'
    exact (RelativeAverage.piProj_self hG (hQr W hAr c)).symm.trans h'
  have hKW : retainedFunctionalGauge hG ΩD U W = 0 := by
    have h := hW.2
    change (RsD S hG (fun _ => True) logM U 1 (S.ef ⁻¹' ΩD))
      (piF0 hG (S.ef ⁻¹' ΩD) (Ds1L (aC S) U (P₀ W))) = 0 at h
    rwa [hPW,retainedFluctuation_RsD_piF0] at h
  change (∀ μ x, (W+B) μ x ∈ G.lie) ∧ P₀ (W+B) = W+B ∧
    retainedLinearisingAverage ΩD U (W+B) = b ∧ retainedFunctionalGauge hG ΩD U (W+B) = 0 ∧
    n (W+B-B) ≤ a₄
  exact ⟨fun μ x => hG.add_mem _ (hAr μ x) _ (hBr μ x),
    by rw [map_add,hPW,hPB],by rw [map_add,hQW,hQB,zero_add],
    by rw [map_add,hKW,hKB,zero_add],by rwa [add_sub_cancel_right]⟩

private theorem supported_slice_segment_mem (hG : G.LieInput) (ΩD : Set Torus) (U : Cfg) {a₄ : ℝ} (b : Rows[ΩD])
    {A B : Forms} (hA : A ∈ RetainedSupportedCriticalSlice hG ΩD U a₄ b) (hB : B ∈ RetainedSupportedCriticalSlice hG ΩD U a₄ b)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    A + (s : ℂ) • (B-A) ∈ RetainedSupportedCriticalSlice hG ΩD U a₄ b := by
  let Y := dirichletH1 hG ΩD U (current (aC S) hG U) (retainedLayerExtendL ΩD b)
  let n := landauFieldNorm U (fun _ => 1)
  let a := (1 - s : ℝ)
  have ha : 0 ≤ a := sub_nonneg.2 hs.2
  have he : A + (s : ℂ) • (B-A) = (a : ℂ) • A + (s : ℂ) • B := by
    rw [show (a : ℂ) = 1 - (s : ℂ) by simp [a]]
    module
  rw [he]
  refine ⟨fun i x => hG.add_mem _ (G.smul_mem_lie (hA.1 i x) a) _ (G.smul_mem_lie (hB.1 i x) s),
    ?_,?_,?_,?_⟩
  · rw [map_add,map_smul,map_smul,hA.2.1,hB.2.1]
  · rw [map_add,map_smul,map_smul,hA.2.2.1,hB.2.2.1,← add_smul,
      show (a : ℂ) + (s : ℂ) = 1 by simp [a],one_smul]
  · rw [map_add,map_smul,map_smul,hA.2.2.2.1,hB.2.2.2.1,smul_zero,smul_zero,zero_add]
  · change n ((a : ℂ) • A + (s : ℂ) • B - Y) ≤ a₄
    rw [show (a : ℂ) • A + (s : ℂ) • B - Y = (a : ℂ) • (A-Y) + (s : ℂ) • (B-Y) by
      rw [show (a : ℂ) = 1 - (s : ℂ) by simp [a]]; module]
    have hX := landauFieldNorm_smul_le U (fun _ => 1) (a : ℂ) (A-Y)
    have hY := landauFieldNorm_smul_le U (fun _ => 1) (s : ℂ) (B-Y)
    rw [Complex.norm_real,Real.norm_of_nonneg ha] at hX
    rw [Complex.norm_real,Real.norm_of_nonneg hs.1] at hY
    refine (landauFieldNorm_add_le U (fun _ => 1) (fun _ => zero_le_one) _ _).trans
      (add_le_add (hX.trans (mul_le_mul_of_nonneg_left hA.2.2.2.2 ha))
        (hY.trans (mul_le_mul_of_nonneg_left hB.2.2.2.2 hs.1)) |>.trans_eq ?_)
    dsimp only [a]
    ring

/-- The action increases strictly from a stationary centre on the real supported slice. -/
theorem retained_critical_supported_slice_strict_comparison (hG : G.LieInput)
    (ΩD : Set Torus) (U : Cfg) (D : Forms → Rows[ΩD]) (b : Rows[ΩD]) (B : Forms)
    {a₃ a₄ : ℝ} (hr : 2*a₄ < a₃) (hRM : 2*S.L ≤ S.R*S.L^S.mM)
    (hWide : WideDom S (S.ef ⁻¹' ΩD))
    (hB : B ∈ RetainedSupportedCriticalSlice hG ΩD U a₄ b)
    (hLift : landauFieldNorm U (fun _ => 1)
      (dirichletH1 hG ΩD U (current (aC S) hG U) (retainedLayerExtendL ΩD b)) ≤ a₄) :
    let J := current (aC S) hG U
    let T := retainedFluctuationFinePrecision hG ΩD U J
    let f (X : Lie[hG]) := retainedPotentialPi hG ΩD U J D X.val
    let H := retainedLinearisingHpi hG ΩD U J
    let actionOn (A : Forms) := (action (AverageHolo.moveC U (aC S • (A-H (D A))))).re
    (∀ X Y : Forms, ⟪T X,Y⟫ = ⟪X,T Y⟫) →
    RetainedFunctionalAtBackground hG ΩD U J a₃ D →
    RetainedPotentialProperties hG a₃ f →
    (∀ Z : retainedRealFluctuations hG ΩD U, Q[U] Z.val = 0 →
      ⟪Z.val,J + T B + retainedPotentialGradient hG f (retainedLieProjection hG B)⟫ = 0) →
    (∀ X : Lie[hG], X.val ∈ RetainedSupportedCriticalSlice hG ΩD U a₄ b →
      ∀ Z : retainedRealFluctuations hG ΩD U, Z ≠ 0 →
      0 < retainedCriticalSliceHessianOn hG ΩD U f X Z Z) →
    ∀ A ∈ RetainedSupportedCriticalSlice hG ΩD U a₄ b, A ≠ B → actionOn B < actionOn A := by
  intro J T f H actionOn hSym hF hPot hSource hPos A hA hne
  let Y := dirichletH1 hG ΩD U J (retainedLayerExtendL ΩD b)
  let W := A-B
  have hWr (μ : Fin 4) (x : Site (SequenceAverages.N0 S)) : W μ x ∈ G.lie := by
    rw [show W μ x = A μ x - B μ x from rfl,sub_eq_add_neg]
    exact hG.add_mem _ (hA.1 μ x) _ (G.neg_mem_lie (hB.1 μ x))
  have hPW : piF1 hG (S.ef ⁻¹' ΩD) W = W := by
    change piF1 hG (S.ef ⁻¹' ΩD) (A-B) = A-B
    rw [map_sub,hA.2.1,hB.2.1]
  have hWQ : retainedLinearisingAverage ΩD U W = 0 := by
    change retainedLinearisingAverage ΩD U (A-B) = 0
    rw [map_sub,hA.2.2.1,hB.2.2.1,sub_self]
  have hWg : retainedFunctionalGauge hG ΩD U W = 0 := by
    change retainedFunctionalGauge hG ΩD U (A-B) = 0
    rw [map_sub,hA.2.2.2.1,hB.2.2.2.1,sub_self]
  have hRaw : Q[U] W = 0 := by
    funext c
    by_cases hc : c ∈ retainedLayerBonds S ΩD
    · exact congrFun hWQ ⟨c,hc⟩
    · exact retained_landau_Qseq_zero_off_layer hG ΩD hRM hWide U W hPW c hc
  let h : retainedRealFluctuations hG ΩD U := ⟨W,supported_slice_tangent hG ΩD U W hPW hWr hWQ hWg⟩
  have hh : h ≠ 0 := fun he => hne (sub_eq_zero.1 (congrArg Subtype.val he))
  let B' : Lie[hG] := ⟨B,fun i x => GaugeGroup.lie_subset_lieC (hB.1 i x)⟩
  let h' := retainedCriticalSliceTangentLieOn hG ΩD U h
  have hh' : h'.val = W := retainedCriticalSliceTangentLieOn_value hG ΩD U h
  let ray (s : ℝ) := B' + (s : ℂ) • h'
  have hRay (s : ℝ) : (ray s).val = B + (s : ℂ) • W := by simp only [ray,Submodule.coe_add,Submodule.coe_smul,hh',B']
  have hRayMem (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : (ray s).val ∈ RetainedSupportedCriticalSlice hG ΩD U a₄ b := by
    rw [hRay]
    exact supported_slice_segment_mem hG ΩD U b hB hA hs
  have hSmall (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : landauValueNorm (fun _ => 1) (-1) (ray s).val < a₃ := by
    have h := landauFieldNorm_add_le U (fun _ => 1) (fun _ => zero_le_one) ((ray s).val-Y) Y
    rw [sub_add_cancel] at h
    have hb := (hRayMem s hs).2.2.2.2
    exact (le_max_left _ _).trans_lt (h.trans_lt (by linarith only [hr,hLift,hb]))
  let Nπ := retainedPotentialGradient hG f
  let p (s : ℝ) := actionOn (ray s).val
  let p' (s : ℝ) := (⟪h'.val,J+T (ray s).val + Nπ (ray s)⟫).re
  let p'' (s : ℝ) := retainedCriticalSliceHessianOn hG ΩD U f (ray s) h h
  have hd (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : HasDerivAt p (p' s) s := by
    have hGauge : retainedFunctionalGauge hG ΩD U (ray s).val = 0 := (hRayMem s hs).2.2.2.1
    have hTangent : retainedFunctionalGauge hG ΩD U h'.val = 0 := hh'.symm ▸ hWg
    have hQ : Q[U] h'.val = 0 := hh'.symm ▸ hRaw
    have hA : AnalyticAt ℂ f (ray s) := hPot.1 (ray s) (hSmall s hs)
    have hPray := (hRayMem s hs).2.1
    have hPh : piF1 hG (S.ef ⁻¹' ΩD) h'.val = h'.val := by rw [hh',hPW]
    have hLine₀ := retainedCritical_slice_action_derivative_on_domain hG ΩD U (a₃ := a₃) D (ray s) h'
      hPray hPh hGauge hTangent hQ
    have hLine : HasDerivAt (fun t : ℝ => actionOn ((ray s).val + (t : ℂ) • h'.val))
        (⟪h'.val,J+T (ray s).val + Nπ (ray s)⟫).re 0 := by
      with_reducible exact hLine₀ hF hSym (hSmall s hs) hA
    have hArg : HasDerivAt (fun t : ℝ => t-s) 1 s := (hasDerivAt_id s).sub_const s
    have h := HasDerivAt.comp_of_eq s hLine hArg (show (0 : ℝ) = s-s from (sub_self s).symm)
    rw [mul_one] at h
    change HasDerivAt (fun t : ℝ => actionOn ((ray s).val + ((t-s : ℝ) : ℂ) • h'.val))
      (⟪h'.val,J+T (ray s).val + Nπ (ray s)⟫).re s at h
    refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
    change actionOn (ray t).val =
      actionOn ((ray s).val + ((t-s : ℝ) : ℂ) • h'.val)
    rw [hRay,hRay,Complex.ofReal_sub,hh']
    congr 1
    module
  have hdd (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : HasDerivAt p' (p'' s) s := by
    have hN : AnalyticAt ℂ Nπ (ray s) := hPot.2.1 (ray s) (hSmall s hs)
    have hSlope₀ := criticalSlice_slope_derivative T J Nπ B' h' s hN
    have hSlope : HasDerivAt (fun t : ℝ => (⟪h'.val,J+T (ray t).val + Nπ (ray t)⟫).re)
        (⟪h'.val,T h'.val + fderiv ℂ Nπ (ray s) h'⟫).re s := by
      with_reducible exact hSlope₀
    have hEss : p'' s = (⟪W,T W + fderiv ℂ Nπ (ray s) h'⟫).re := by
      with_reducible exact retainedCriticalSliceHessianOn_apply hG ΩD U f (ray s) h h
    rw [hEss,← hh']
    exact hSlope
  have hp₀ : p' 0 = 0 := by
    have h0 : ray 0 = B' := by simp [ray]
    have hB' : retainedLieProjection hG B = B' := retainedLieProjection_self hG B'
    have he : ⟪W,J + T B + Nπ B'⟫ = 0 := by
      have hEq := hSource h hRaw
      rwa [hB'] at hEq
    change (⟪h'.val,J+T (ray 0).val + Nπ (ray 0)⟫).re = 0
    have hv : (ray 0).val = B := congrArg Subtype.val h0
    have hg : Nπ (ray 0) = Nπ B' := congrArg Nπ h0
    rw [hv,hg,hh',he,Complex.zero_re]
  have hpos (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : 0 < p'' s := hPos _ (hRayMem s hs) h hh
  have hlt := SliceConvexity.strict_min hd hdd hpos hp₀
  have hP₀ : p 0 = actionOn B := by simp [p,hRay]
  have hP₁ : p 1 = actionOn A := by
    simp only [p,hRay,Complex.ofReal_one,one_smul,W]
    congr 1
    abel
  rwa [hP₀,hP₁] at hlt


end

end CoreLean.RetainedVariational
