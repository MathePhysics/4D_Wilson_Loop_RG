module

public import CoreLean.RetainedCriticalSliceNondegenerate
public import CoreLean.RetainedCriticalSliceRealDerivative
public import CoreLean.SliceConvexity

@[expose] public section

/-! Positivity of the physical Hessian along the radial deformation. -/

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
local notation "v[" A "]" => landauValueNorm (fun _ => 1) (-1) A
local notation "⟪" A "," B "⟫" => pairForm1 (aC S) A B

/-- The fine precision is positive on real nonzero fields, by the
inverse identity and positivity of the physical first Green operator. -/
theorem retainedCritical_slice_precision_pos_on_domain (hG : G.LieInput)
    (ΩD : Set (Tor (ellT S.L S.mT))) (U : Cfg) (J : Forms)
    (hFine : IsUnit (ckern (piF1 hG (S.ef ⁻¹' ΩD)) (dirichletG1Operator hG ΩD U J)))
    (hTreal : ∀ A : Forms, piF1 hG (S.ef ⁻¹' ΩD) A = A → (∀ i x, A i x ∈ G.lie) →
      ∀ i x, retainedFluctuationFinePrecision hG ΩD U J A i x ∈ G.lie)
    (hFpos : ∀ A : Forms, piF1 hG (S.ef ⁻¹' ΩD) A = A → (∀ i x, A i x ∈ G.lie) → A ≠ 0 →
      0 < (⟪dirichletG1 hG ΩD U J A,A⟫).re)
    (A : Forms) (hPA : piF1 hG (S.ef ⁻¹' ΩD) A = A) (hA : ∀ i x, A i x ∈ G.lie) (hne : A ≠ 0) :
    0 < (⟪A,retainedFluctuationFinePrecision hG ΩD U J A⟫).re := by
  let T := retainedFluctuationFinePrecision hG ΩD U J
  have h := (retainedFluctuationFinePrecision_green hG ΩD U J hFine A).2
  rw [hPA] at h
  have hTA : T A ≠ 0 := by
    intro he
    apply hne
    rw [← h]
    change dirichletG1 hG ΩD U J (T A) = 0
    rw [he,map_zero]
  have hp : piF1 hG (S.ef ⁻¹' ΩD) (T A) = T A := by
    unfold T retainedFluctuationFinePrecision
    simp only [LinearMap.comp_apply]
    exact piF1_idem hG _ _
  have hPos := hFpos (T A) hp (hTreal A hPA hA) hTA
  change 0 < (⟪dirichletG1 hG ΩD U J (T A),T A⟫).re at hPos
  rwa [h] at hPos
/-- Rescaling a field and its prescribed lift keeps the derivative
inside the physical first fixed-point ball. The Hessian starts at the
positive fine precision and remains nondegenerate along this path. -/
theorem retainedCritical_slice_hessian_pos_on_domain (hG : G.LieInput) (hGc : IsClosed G.mats)
    (ΩD : Set (Tor (ellT S.L S.mT))) (U : Cfg)
    {a₃ a₄ : ℝ} (D₀ : Forms → retainedLayerBonds S ΩD → Mat) (F₁ : Lie[hG] → Forms)
    (ha₄ : 0 < a₄) (hArgumentSmall : 2*a₄ < a₃) (hUnits : RetainedPropagatorInvertible hG ΩD U)
    (B A : Lie[hG]) (hAr : ∀ i x, A.val i x ∈ G.lie)
    (hB : landauFieldNorm U (fun _ => 1) B.val ≤ a₄)
    (hAB : landauFieldNorm U (fun _ => 1) (A.val - B.val) ≤ a₄) :
    let J := current (aC S) hG U
    let F := dirichletG1 hG ΩD U J
    let T := retainedFluctuationFinePrecision hG ΩD U J
    let C := retainedFluctuationCovariance hG ΩD U J
    let P := retainedFluctuationProjection hG ΩD U J
    let f (X : Lie[hG]) := retainedPotentialPi hG ΩD U J D₀ X.val
    let Nπ := retainedPotentialGradient hG f
    IsUnit (ckern (piF1 hG (S.ef ⁻¹' ΩD)) (dirichletG1Operator hG ΩD U J)) →
    IsUnit (kerLin (ι := retainedLayerBonds S ΩD) (V := lieCE hG) (retainedLayerGreenKernel hG U F)) →
    C = P ∘ₗ F →
    (∀ h : (retainedRealFluctuations hG ΩD U), P h.val = h.val) →
    (∀ g ∈ retainedRealForms hG ΩD, C g ∈ (retainedRealFluctuations hG ΩD U)) →
    (∀ A : Forms, piF1 hG (S.ef ⁻¹' ΩD) A = A → (∀ i x, A i x ∈ G.lie) → ∀ i x, T A i x ∈ G.lie) →
    (∀ A : Forms, piF1 hG (S.ef ⁻¹' ΩD) A = A → (∀ i x, A i x ∈ G.lie) → A ≠ 0 → 0 < (⟪F A,A⟫).re) →
    (∀ A : Lie[hG], landauFieldNorm U (fun _ => 1) A.val ≤ a₄ →
      RetainedDivergenceFixedOnBall hG U a₄ (retainedDivergenceFixedMapOne hG ΩD U J D₀ A) (F₁ A)) →
    RetainedPotentialProperties hG a₃ f →
    (∀ A : Lie[hG], (∀ i x, A.val i x ∈ G.lie) → v[A.val] < a₃ → ∀ i x, Nπ A i x ∈ G.lie) →
    ∀ h : (retainedRealFluctuations hG ΩD U), h ≠ 0 → 0 < retainedCriticalSliceHessianOn hG ΩD U f A h h := by
  intro J F T C P f Nπ hFine hLayer hCF hP hC hTreal hFpos hFixed hProp hNreal
  let n := landauFieldNorm U (fun _ => 1)
  let p (t : ℝ) : Lie[hG] := (t : ℂ) • A
  let k (t : ℝ) := retainedCriticalSliceHessianOn hG ΩD U f (p t)
  have hN₀ : fderiv ℂ Nπ 0 = 0 := hProp.2.2.2.2.1
  have hSmall (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (Q : Lie[hG]) (hQ : n Q.val ≤ a₄) :
      n ((t : ℂ) • Q).val ≤ a₄ := by
    have h := landauFieldNorm_smul_le U (fun _ => 1) (t : ℂ) Q.val
    change n ((t : ℂ) • Q).val ≤ ‖(t : ℂ)‖ * n Q.val at h
    rw [Complex.norm_real,Real.norm_of_nonneg ht.1] at h
    exact h.trans ((mul_le_mul_of_nonneg_left hQ ht.1).trans (mul_le_of_le_one_left ha₄.le ht.2))
  have hSum (B X : Lie[hG]) (hB : n B.val ≤ a₄) (hX : n X.val ≤ a₄) : v[(X+B).val] < a₃ := by
    have hn := landauFieldNorm_add_le U (fun _ => 1) (fun _ => zero_le_one) X.val B.val
    exact (le_max_left _ _).trans_lt (hn.trans_lt (by linarith only [hB,hX,hArgumentSmall]))
  have hpBound (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : v[(p t).val] < a₃ := by
    have he : (t : ℂ) • (A-B) + (t : ℂ) • B = p t := by rw [← smul_add,sub_add_cancel]
    rw [← he]
    exact hSum _ _ (hSmall t ht B hB) (hSmall t ht (A-B) hAB)
  have hAN (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : AnalyticAt ℂ f (p t) :=
    hProp.1 (p t) (hpBound t ht)
  have hp : Continuous p := Complex.continuous_ofReal.smul continuous_const
  have hk := retainedCriticalSliceHessianOn_continuousOn hG ΩD U (s := Icc (0 : ℝ) 1) p hp.continuousOn hAN
  have hSym (X Y : Forms) : ⟪X,T Y⟫ = ⟪Y,T X⟫ :=
    (pairForm1_symm (aC S) X (T Y)).trans (retainedFluctuationFinePrecision_symm hG ΩD U J hUnits hFine Y X)
  have hkSym (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (X Y : (retainedRealFluctuations hG ΩD U)) : k t X Y = k t Y X := by
    with_reducible exact retainedCriticalSliceHessianOn_symmetric hG ΩD U (f := f) (A := p t) (hAN t ht) hSym X Y
  have hkND (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (h : (retainedRealFluctuations hG ΩD U)) (hKer : ∀ X, k t X h = 0) : h = 0 := by
    let B' := (t : ℂ) • B
    let X := (t : ℂ) • (A-B)
    have he : X+B' = p t := by dsimp only [X,B']; rw [← smul_add,sub_add_cancel]
    have hB' : n B'.val ≤ a₄ := hSmall t ht B hB
    have hX : n X.val ≤ a₄ := hSmall t ht (A-B) hAB
    have hpr (i : Fin 4) (x : Site (SequenceAverages.N0 S)) : (p t).val i x ∈ G.lie :=
      G.smul_mem_lie (hAr i x) t
    have hGrad (X : Lie[hG]) (hX : n X.val ≤ a₄) : AnalyticAt ℂ Nπ (X+B') :=
      hProp.2.1 _ (hSum B' X hB' hX)
    have hQder (Z : Lie[hG]) : n (C (fderiv ℂ Nπ (p t) Z)) ≤ 1 / 2 * n Z.val := by
      rw [← he]
      exact retainedCritical_slice_fixed_map_derivative_bound_on_domain hG ΩD U D₀ B' ha₄ hGrad
        ⟨F₁ B',hFixed B' hB'⟩ X hX Z
    have hND := retainedCritical_slice_hessian_nondegenerate_on_domain hG ΩD U f (p t) hUnits
    have hTN (z : (retainedRealFluctuations hG ΩD U)) : ∀ i x, T z.val i x ∈ G.lie :=
      hTreal z.val z.property.1.1.1 z.property.1.1.2
    have hRN (z : (retainedRealFluctuations hG ΩD U)) : ∀ i x, fderiv ℂ Nπ (p t) (retainedCriticalSliceTangentLieOn hG ΩD U z) i x ∈ G.lie := by
      have hz : ∀ i x, (retainedCriticalSliceTangentLieOn hG ΩD U z).val i x ∈ G.lie := by
        rw [retainedCriticalSliceTangentLieOn_value hG ΩD U]
        exact z.property.1.1.2
      exact retainedCritical_slice_gradient_fderiv_real hG hGc (hProp.2.1 (p t) (hpBound t ht)) _
        hpr hz (hpBound t ht) hNreal
    have hNN (z : (retainedRealFluctuations hG ΩD U)) :
        n (C (fderiv ℂ Nπ (p t) (retainedCriticalSliceTangentLieOn hG ΩD U z))) ≤ 1 / 2 * n z.val := by
      rw [← retainedCriticalSliceTangentLieOn_value hG ΩD U z]
      exact hQder _
    with_reducible exact hND hFine hLayer hCF hP hC hTN hRN hNN h hKer
  have hp₀ : p 0 = 0 := by simp only [p,Complex.ofReal_zero,zero_smul]
  have hk₀ (h : (retainedRealFluctuations hG ΩD U)) (hne : h ≠ 0) : 0 < k 0 h h := by
    have hne' : h.val ≠ 0 := fun hz => hne (Subtype.ext hz)
    have hPos₀ := retainedCritical_slice_precision_pos_on_domain hG ΩD U J hFine hTreal hFpos h.val
      h.property.1.1.1 h.property.1.1.2 hne'
    have hBase : k 0 h h = (⟪h.val,T h.val⟫).re := by
      change retainedCriticalSliceHessianOn hG ΩD U f (p 0) h h = _
      rw [hp₀,retainedCriticalSliceHessianOn_apply]
      with_reducible change (⟪h.val,T h.val + fderiv ℂ Nπ 0 (retainedCriticalSliceTangentLieOn hG ΩD U h)⟫).re = _
      rw [hN₀,zero_apply,add_zero]
    rw [hBase]
    with_reducible exact hPos₀
  let E := ↥((retainedRealFluctuations hG ΩD U))
  letI : NormedAddCommGroup E := inferInstance
  letI : NormedSpace ℝ E := inferInstance
  have hPos := SliceConvexity.posDef_of_path (E := E) k hk hkSym hkND hk₀
  have hAt := hPos 1 ⟨zero_le_one,le_rfl⟩
  have hp₁ : p 1 = A := by simp only [p,Complex.ofReal_one,one_smul]
  change ∀ h : (retainedRealFluctuations hG ΩD U), h ≠ 0 → 0 < retainedCriticalSliceHessianOn hG ΩD U f (p 1) h h at hAt
  rwa [hp₁] at hAt

/-- The fine precision on the original torus slice. -/
theorem retainedCritical_slice_precision_pos (hG : G.LieInput) (U : Cfg) (J : Forms)
    (hFine : IsUnit (ckern (piF1 hG (S.ef ⁻¹' Ω)) (dirichletG1Operator hG Ω U J)))
    (hTreal : ∀ A : Forms, (∀ i x, A i x ∈ G.lie) →
      ∀ i x, retainedFluctuationFinePrecision hG Ω U J A i x ∈ G.lie)
    (hFpos : ∀ A : Forms, (∀ i x, A i x ∈ G.lie) → A ≠ 0 →
      0 < (⟪dirichletG1 hG Ω U J A,A⟫).re)
    (A : Forms) (hA : ∀ i x, A i x ∈ G.lie) (hne : A ≠ 0) :
    0 < (⟪A,retainedFluctuationFinePrecision hG Ω U J A⟫).re :=
  retainedCritical_slice_precision_pos_on_domain hG Ω U J hFine (fun A _ => hTreal A) (fun A _ => hFpos A) A
    (retained_critical_torus_piF1 hG A (fun i x => GaugeGroup.lie_subset_lieC (hA i x))) hA hne

/-- Hessian positivity on the torus slice. -/
theorem retainedCritical_slice_hessian_pos (hG : G.LieInput) (hGc : IsClosed G.mats) (U : Cfg)
    {α₀ a₄ B_H C₆ : ℝ} (d : RetainedCriticalSolutionData hG U α₀ a₄ B_H C₆)
    (ha₄ : 0 < a₄) (hUnits : RetainedPropagatorInvertible hG Ω U)
    (B A : Lie[hG]) (hAr : ∀ i x, A.val i x ∈ G.lie)
    (hB : landauFieldNorm U (fun _ => 1) B.val ≤ a₄)
    (hAB : landauFieldNorm U (fun _ => 1) (A.val - B.val) ≤ a₄) :
    let a₃ := retainedLinearisingRadius S.L d.c₄ d.κ d.κ' d.B
    let J := current (aC S) hG U
    let F := dirichletG1 hG Ω U J
    let T := retainedFluctuationFinePrecision hG Ω U J
    let C := retainedFluctuationCovariance hG Ω U J
    let P := retainedFluctuationProjection hG Ω U J
    let f (X : Lie[hG]) := retainedPotentialPi hG Ω U J d.D X.val
    let Nπ := retainedPotentialGradient hG f
    IsUnit (ckern (piF1 hG (S.ef ⁻¹' Ω)) (dirichletG1Operator hG Ω U J)) →
    IsUnit (kerLin (ι := retainedLayerBonds S Ω) (V := lieCE hG) (retainedLayerGreenKernel hG U F)) →
    C = P ∘ₗ F →
    (∀ h : Z[hG,U], P h.val = h.val) →
    (∀ g ∈ retainedRealForms hG Ω, C g ∈ Z[hG,U]) →
    (∀ A : Forms, (∀ i x, A i x ∈ G.lie) → ∀ i x, T A i x ∈ G.lie) →
    (∀ A : Forms, (∀ i x, A i x ∈ G.lie) → A ≠ 0 → 0 < (⟪F A,A⟫).re) →
    RetainedPotentialProperties hG a₃ f →
    (∀ A : Lie[hG], (∀ i x, A.val i x ∈ G.lie) → v[A.val] < a₃ → ∀ i x, Nπ A i x ∈ G.lie) →
    ∀ h : Z[hG,U], h ≠ 0 → 0 < retainedCriticalSliceHessian hG U f A h h := by
  intro a₃ J F T C P f Nπ hFine hLayer hCF hP hCg hTreal hFpos hProp hNreal
  exact retainedCritical_slice_hessian_pos_on_domain hG hGc Ω U d.D d.F₁ ha₄ d.argument_small hUnits
    B A hAr hB hAB hFine hLayer hCF hP hCg (fun A _ => hTreal A) (fun A _ => hFpos A) (fun X hx => (d.fixed X hx).2) hProp hNreal
end

end CoreLean.WalkLocal
