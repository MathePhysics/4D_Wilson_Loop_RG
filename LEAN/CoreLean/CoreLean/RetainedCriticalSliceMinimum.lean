module

public import CoreLean.RetainedCriticalSliceDerivative
public import CoreLean.RetainedCriticalSliceMembership
public import CoreLean.RetainedCriticalSliceHessian

@[expose] public section

/-! Integrating the positive Hessian gives the strict minimum on the physical slice. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceAverages SequenceOperators BlockFormDirichlet
  PairConcrete ConcretePairing CompressedInverse SFBounds Filter Topology Set
open scoped Classical Matrix.Norms.L2Operator Topology

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "Ω" => (Set.univ : Set (Tor (ellT S.L S.mT)))
local notation "Rows" => (retainedLayerBonds S Ω → Mat)
local notation "Lie[" hG "]" => lieForms (n := SequenceAverages.N0 S) hG
local notation "Z[" hG "," U "]" => (retainedRealFluctuations hG Ω U)
local notation "logM" => (fun W : Matˣ => LogM (W : Mat))
local notation "Q[" U "]" => Qseq S (fun _ => True) logM U
local notation "v[" A "]" => landauValueNorm (fun _ => 1) (-1) A
local notation "⟪" A "," B "⟫" => pairForm1 (aC S) A B

private theorem criticalSlice_segment_mem (hG : G.LieInput) (U : Cfg) {a₄ : ℝ} (b : Rows)
    {A B : Forms} (hA : A ∈ retainedCriticalSlice hG U a₄ b) (hB : B ∈ retainedCriticalSlice hG U a₄ b)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    A + (s : ℂ) • (B-A) ∈ retainedCriticalSlice hG U a₄ b := by
  let Y := retainedCriticalLiftOne hG U b
  let n := landauFieldNorm U (fun _ => 1)
  let a := (1 - s : ℝ)
  have ha : 0 ≤ a := sub_nonneg.2 hs.2
  have he : A + (s : ℂ) • (B-A) = (a : ℂ) • A + (s : ℂ) • B := by
    rw [show (a : ℂ) = 1 - (s : ℂ) by simp [a]]
    module
  rw [he]
  refine ⟨fun i x => hG.add_mem _ (G.smul_mem_lie (hA.1 i x) a) _ (G.smul_mem_lie (hB.1 i x) s),
    ?_,?_,?_⟩
  · change retainedLinearisingAverage Ω U ((a : ℂ) • A + (s : ℂ) • B) = b
    rw [map_add,map_smul,map_smul,hA.2.1,hB.2.1,← add_smul,
      show (a : ℂ) + (s : ℂ) = 1 by simp [a],one_smul]
  · change retainedFunctionalGauge hG Ω U ((a : ℂ) • A + (s : ℂ) • B) = 0
    rw [map_add,map_smul,map_smul,hA.2.2.1,hB.2.2.1,smul_zero,smul_zero,zero_add]
  · change n ((a : ℂ) • A + (s : ℂ) • B - Y) ≤ a₄
    rw [show (a : ℂ) • A + (s : ℂ) • B - Y = (a : ℂ) • (A-Y) + (s : ℂ) • (B-Y) by
      rw [show (a : ℂ) = 1 - (s : ℂ) by simp [a]]; module]
    have hX := landauFieldNorm_smul_le U (fun _ => 1) (a : ℂ) (A-Y)
    have hY := landauFieldNorm_smul_le U (fun _ => 1) (s : ℂ) (B-Y)
    rw [Complex.norm_real,Real.norm_of_nonneg ha] at hX
    rw [Complex.norm_real,Real.norm_of_nonneg hs.1] at hY
    refine (landauFieldNorm_add_le U (fun _ => 1) (fun _ => zero_le_one) _ _).trans
      (add_le_add (hX.trans (mul_le_mul_of_nonneg_left hA.2.2.2 ha))
        (hY.trans (mul_le_mul_of_nonneg_left hB.2.2.2 hs.1)) |>.trans_eq ?_)
    dsimp only [a]
    ring

/-- Derivative of the affine-slice action slope along a real ray. -/
theorem criticalSlice_slope_derivative {hG : G.LieInput}
    (T : Forms →ₗ[ℂ] Forms) (J : Forms) (Nπ : Lie[hG] → Forms) (A h : Lie[hG]) (s : ℝ)
    (hN : AnalyticAt ℂ Nπ (A + (s : ℂ) • h)) :
    HasDerivAt (fun t : ℝ => (⟪h.val,J + T (A + (t : ℂ) • h).val +
      Nπ (A + (t : ℂ) • h)⟫).re)
      (⟪h.val,T h.val + fderiv ℂ Nπ (A + (s : ℂ) • h) h⟫).re s := by
  let q (t : ℂ) := A + t • h
  let L := LinearMap.toContinuousLinearMap (pairForm1 (aC S) h.val)
  let TL := LinearMap.toContinuousLinearMap T
  have hq : HasDerivAt q h (s : ℂ) := by
    simpa only [q,id_eq,one_smul] using ((hasDerivAt_id (s : ℂ)).smul_const h).const_add A
  have hLq : HasDerivAt (fun t : ℂ => TL (q t).val) (T h.val) (s : ℂ) :=
    (TL.comp (lieForms hG).subtypeL).hasFDerivAt.comp_hasDerivAt (s : ℂ) hq
  have hn : HasDerivAt (fun t : ℂ => Nπ (q t)) (fderiv ℂ Nπ (q (s : ℂ)) h) (s : ℂ) :=
    hN.differentiableAt.hasFDerivAt.comp_hasDerivAt (s : ℂ) hq
  have hslope := L.hasFDerivAt.comp_hasDerivAt (s : ℂ) ((hLq.const_add J).add hn)
  exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt s hslope.comp_ofReal

/-- Integrate the actual second derivative along the segment from the
first fixed-point center to a different point of the same slice. -/
theorem retainedCritical_slice_strict_comparison (hG : G.LieInput) (U : Cfg)
    {α₀ a₄ B_H C₆ : ℝ} (d : RetainedCriticalSolutionData hG U α₀ a₄ B_H C₆)
    (b : Rows) (hRM : 2 * S.L ≤ S.R * S.L^S.mM)
    (hQreal : ∀ A : Forms, (∀ i x, A i x ∈ G.lie) → ∀ c, Q[U] A c ∈ G.lie)
    (hB : retainedCriticalSliceCentre d b ∈ retainedCriticalSlice hG U a₄ b)
    (hLift : landauFieldNorm U (fun _ => 1) (retainedCriticalLiftOne hG U b) ≤ a₄) :
    let a₃ := retainedLinearisingRadius S.L d.c₄ d.κ d.κ' d.B
    let J := current (aC S) hG U
    let T := retainedFluctuationFinePrecision hG Ω U J
    let f (X : Lie[hG]) := retainedPotentialPi hG Ω U J d.D X.val
    (∀ X Y : Forms, ⟪T X,Y⟫ = ⟪X,T Y⟫) →
    RetainedFunctionalAtBackground hG Ω U J a₃ d.D →
    RetainedPotentialProperties hG a₃ f →
    (∀ h : Z[hG,U], HasDerivAt
      (fun t : ℝ => retainedCriticalSliceAction d (retainedCriticalSliceCentre d b + (t : ℂ) • h.val)) 0 0) →
    (∀ X : Lie[hG], X.val ∈ retainedCriticalSlice hG U a₄ b → ∀ h : Z[hG,U], h ≠ 0 →
      0 < retainedCriticalSliceHessian hG U f X h h) →
    ∀ A ∈ retainedCriticalSlice hG U a₄ b, A ≠ retainedCriticalSliceCentre d b →
      retainedCriticalSliceAction d (retainedCriticalSliceCentre d b) < retainedCriticalSliceAction d A := by
  intro a₃ J T f hSym hF hPot hStationary hPos A hA hne
  let B := retainedCriticalSliceCentre d b
  let Y := retainedCriticalLiftOne hG U b
  let W := A-B
  have hWr (i : Fin 4) (x : Site (SequenceAverages.N0 S)) : W i x ∈ G.lie := by
    rw [show W i x = A i x - B i x from rfl,sub_eq_add_neg]
    exact hG.add_mem _ (hA.1 i x) _ (G.neg_mem_lie (hB.1 i x))
  have hWQ : Q[U] W = 0 := retainedCritical_slice_raw_average_zero U W (by
    change retainedLinearisingAverage Ω U (A-B) = 0
    rw [map_sub,hA.2.1,hB.2.1,sub_self])
  have hWg : retainedFunctionalGauge hG Ω U W = 0 := by
    change retainedFunctionalGauge hG Ω U (A-B) = 0
    rw [map_sub,hA.2.2.1,hB.2.2.1,sub_zero]
  let h : Z[hG,U] := ⟨W,(retainedCritical_fluctuation_iff hG U hRM hQreal W).2 ⟨hWr,hWQ,hWg⟩⟩
  have hh : h ≠ 0 := fun he => hne (sub_eq_zero.1 (congrArg Subtype.val he))
  let B' : Lie[hG] := ⟨B,fun i x => GaugeGroup.lie_subset_lieC (hB.1 i x)⟩
  let h' := retainedCriticalSliceTangentLie hG U h
  have hh' : h'.val = W := retainedCriticalSliceTangentLie_value hG U h
  let ray (s : ℝ) := B' + (s : ℂ) • h'
  have hRay (s : ℝ) : (ray s).val = B + (s : ℂ) • W := by simp only [ray,Submodule.coe_add,Submodule.coe_smul,hh',B']
  have hRayMem (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : (ray s).val ∈ retainedCriticalSlice hG U a₄ b := by
    rw [hRay]
    exact criticalSlice_segment_mem hG U b hB hA hs
  have hSmall (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : v[(ray s).val] < a₃ := by
    have h := landauFieldNorm_add_le U (fun _ => 1) (fun _ => zero_le_one) ((ray s).val-Y) Y
    rw [sub_add_cancel] at h
    have hb := (hRayMem s hs).2.2.2
    exact (le_max_left _ _).trans_lt (h.trans_lt (by linarith only [d.argument_small,hLift,hb]))
  let Nπ := retainedPotentialGradient hG f
  let p (s : ℝ) := retainedCriticalSliceAction d (ray s).val
  let p' (s : ℝ) := (⟪h'.val,J+T (ray s).val + Nπ (ray s)⟫).re
  let p'' (s : ℝ) := retainedCriticalSliceHessian hG U f (ray s) h h
  have hd (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : HasDerivAt p (p' s) s := by
    have hGauge : retainedFunctionalGauge hG Ω U (ray s).val = 0 := (hRayMem s hs).2.2.1
    have hTangent : retainedFunctionalGauge hG Ω U h'.val = 0 := hh'.symm ▸ hWg
    have hQ : Q[U] h'.val = 0 := hh'.symm ▸ hWQ
    have hA : AnalyticAt ℂ f (ray s) := hPot.1 (ray s) (hSmall s hs)
    have hLine₀ := retainedCritical_slice_action_derivative hG U d (ray s) h' hGauge hTangent hQ
    have hLine : HasDerivAt (fun t : ℝ => retainedCriticalSliceAction d ((ray s).val + (t : ℂ) • h'.val))
        (⟪h'.val,J+T (ray s).val + Nπ (ray s)⟫).re 0 := by
      with_reducible exact hLine₀ hF hSym (hSmall s hs) hA
    have hArg : HasDerivAt (fun t : ℝ => t-s) 1 s := (hasDerivAt_id s).sub_const s
    have h := HasDerivAt.comp_of_eq s hLine hArg (show (0 : ℝ) = s-s from (sub_self s).symm)
    rw [mul_one] at h
    change HasDerivAt (fun t : ℝ => retainedCriticalSliceAction d ((ray s).val + ((t-s : ℝ) : ℂ) • h'.val))
      (⟪h'.val,J+T (ray s).val + Nπ (ray s)⟫).re s at h
    refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
    change retainedCriticalSliceAction d (ray t).val =
      retainedCriticalSliceAction d ((ray s).val + ((t-s : ℝ) : ℂ) • h'.val)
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
      with_reducible exact retainedCriticalSliceHessian_apply hG U f (ray s) h h
    rw [hEss,← hh']
    exact hSlope
  have hp₀ : p' 0 = 0 := by
    have h0 := hStationary h
    have hd₀ := hd 0 ⟨le_rfl,zero_le_one⟩
    have he (t : ℝ) : p t = retainedCriticalSliceAction d (B + (t : ℂ) • h.val) := congrArg (retainedCriticalSliceAction d) (hRay t)
    exact (hd₀.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => (he t).symm)).unique h0
  have hpos (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : 0 < p'' s := hPos _ (hRayMem s hs) h hh
  have hlt := SliceConvexity.strict_min hd hdd hpos hp₀
  have hP₀ : p 0 = retainedCriticalSliceAction d B := by simp [p,hRay]
  have hP₁ : p 1 = retainedCriticalSliceAction d A := by
    simp only [p,hRay,Complex.ofReal_one,one_smul,W]
    congr 1
    abel
  rwa [hP₀,hP₁] at hlt

end

end CoreLean.WalkLocal
