module

public import CoreLean.RetainedCriticalCurrentContinuation
public import CoreLean.RetainedFluctuationPropagatorCurrentGaussian

@[expose] public section

/-! Positivity of the actual supported inverse from its checked Neumann series. -/

namespace CoreLean.WalkLocal

open Filter Topology CompressedInverse Lattices SeqDom SequenceAverages SequenceIndex
  SequenceOperators ConcretePairing PairConcrete BlockFormDirichlet SFBounds SequenceSymmetry
  SmallFieldBlocks
open scoped Topology Matrix.Norms.L2Operator

noncomputable section

/-- The Neumann terms tending to zero rule out a kernel anywhere
on the real segment between the uncorrected and corrected operator. -/
theorem retained_compressed_neumann_path_unit {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (P T C : Module.End ℂ E) (hP : ∀ A, P (P A) = P A)
    (hT : IsUnit (ckern P T))
    (hSeries : ∀ A : E, Summable (fun n : ℕ => (cinv P T * (C * cinv P T)^n) A))
    (t : unitInterval) : IsUnit (ckern P (T - ((t : ℝ) : ℂ) • C)) := by
  let F := cinv P T
  let R := (T - ((t : ℝ) : ℂ) • C)
  let z := ((t : ℝ) : ℂ)
  have hInj : Function.Injective (ckern P R) := by
    apply LinearMap.ker_eq_bot.mp
    rw [Submodule.eq_bot_iff]
    intro A hA
    change ckern P R A = 0 at hA
    have hR : P (R (P A)) = 0 := by
      have h := congrArg P hA
      rwa [P_ckern hP,map_zero] at h
    have hPA : P A = A := by
      rw [ckern_apply,hR,zero_add] at hA
      exact (sub_eq_zero.1 hA).symm
    have hFixed : z • F (C A) = A := by
      rw [hPA] at hR
      have h := congrArg F hR
      change F (P (T A - z • C A)) = F 0 at h
      have hFA : F (T A) = A := by
        have hh := cinv_T_P (P := P) (T := T) hP hT A
        rwa [hPA] at hh
      rw [map_zero,cinv_P hP,map_sub,map_smul,hFA] at h
      exact (sub_eq_zero.1 h).symm
    let a (n : ℕ) := (F * (C * F)^n) (T A)
    have ha₀ : a 0 = A := by
      dsimp only [a]
      rw [pow_zero,mul_one]
      have h := cinv_T_P (P := P) (T := T) hP hT A
      rwa [hPA] at h
    have haStep (n : ℕ) : a (n+1) = F (C (a n)) := by
      unfold a
      rw [pow_succ']
      rfl
    have ha (n : ℕ) : z^n • a n = A := by
      induction n with
      | zero => rw [pow_zero,one_smul,ha₀]
      | succ n hn =>
        rw [haStep,pow_succ',mul_smul,← F.map_smul (z^n),← C.map_smul (z^n),hn,hFixed]
    have hz : ‖z‖ ≤ 1 := by
      dsimp only [z]
      rw [Complex.norm_real,Real.norm_of_nonneg t.property.1]
      exact t.property.2
    have hLower (n : ℕ) : ‖A‖ ≤ ‖a n‖ := by
      rw [← ha n,norm_smul,norm_pow]
      exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hz)
    have hTend : Tendsto a atTop (𝓝 0) := (hSeries (T A)).tendsto_atTop_zero
    have hNorm : Tendsto (fun n => ‖a n‖) atTop (𝓝 0) := by simpa only [norm_zero] using hTend.norm
    exact norm_le_zero_iff.mp (le_of_tendsto_of_tendsto tendsto_const_nhds hNorm
      (Eventually.of_forall hLower))
  exact (Module.End.isUnit_iff _).2 ⟨hInj,LinearMap.injective_iff_surjective.1 hInj⟩

variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "Torus" => Tor (ellT S.L S.mT)
local notation "logM" => fun U : Matˣ => LogM (U : Mat)
local notation "⟪" A "," B "⟫" => pairForm1 (aC S) A B

private theorem retained_compressed_precision_positive (hG : G.LieInput) (ΩD : Set Torus)
    (T C : Module.End ℂ Forms) :
    let W := S.ef ⁻¹' ΩD
    let P := piF1 hG W
    let X := retainedRealForms hG ΩD
    (∀ t : unitInterval, IsUnit (ckern P (T-((t : ℝ) : ℂ) • C))) →
    (∀ A ∈ X, P (T (P A)) ∈ X) → (∀ A ∈ X, P ((T-C) (P A)) ∈ X) →
    (∀ A A' : X, ⟪T A.val,A'.val⟫ = ⟪A.val,T A'.val⟫) →
    (∀ A A' : X, ⟪(T-C) A.val,A'.val⟫ = ⟪A.val,(T-C) A'.val⟫) →
    (∀ A : Forms, P A = A → (∀ i x, A i x ∈ G.lie) → A ≠ 0 → 0 < (⟪A,T A⟫).re) →
    ∀ A : X, A.val ≠ 0 → 0 < (⟪A.val,(T-C) A.val⟫).re := by
  intro W P X hCU hT₀ hCR hSym₀ hSym hBase A hA
  let B := retainedFluctuation_physical_real_pair hG ΩD
  have hP : ∀ A, P (P A) = P A := piF1_idem hG W
  have hPairSym (Y : Module.End ℂ Forms) (hY : ∀ X₁ X₂ : X, ⟪Y X₁.val,X₂.val⟫ = ⟪X₁.val,Y X₂.val⟫)
      (X₁ X₂ : X) :
      (⟪X₁.val,P (Y (P X₂.val))⟫).re = (⟪X₂.val,P (Y (P X₁.val))⟫).re := by
    rw [← CriticalSequence.piF1_symm,← CriticalSequence.piF1_symm,
      X₁.property.1,X₂.property.1,pairForm1_symm _ X₂.val (Y X₁.val),hY X₁ X₂]
  have hStart (A : X) (hne : A ≠ 0) :
      0 < (⟪A.val,P (T (P A.val))⟫).re := by
    rw [← CriticalSequence.piF1_symm,A.property.1]
    exact hBase A.val A.property.1 A.property.2 (fun h => hne (Subtype.ext h))
  have hEnd := affine_compressed_precision_positive X B P T C hP (fun A => A.property.1)
    hCU (fun A => hT₀ A.val A.property) (fun A => hCR A.val A.property)
    (hPairSym T hSym₀) (hPairSym (T-C) hSym) hStart A (fun h => hA (congrArg Subtype.val h))
  change 0 < (⟪A.val,P ((T-C) (P A.val))⟫).re at hEnd
  rwa [← CriticalSequence.piF1_symm,A.property.1] at hEnd

private theorem retained_landau_first_precision_symmetry (hG : G.LieInput) (ΩD : Set Torus)
    (U : Cfg) (J : Forms) (hUnit : RetainedPropagatorInvertible hG ΩD U)
    (h₁ : IsUnit (ckern (piF1 hG (S.ef ⁻¹' ΩD)) (dirichletG1Operator hG ΩD U J)))
    (A A' : retainedRealForms hG ΩD) :
    let W := S.ef ⁻¹' ΩD
    let T := DeltaAD S hG (fun _ => True) logM U 1 W (aC_ne S)
    let C₁ := dirichletDeltaPi S hG (retainedFunctionalData ΩD U J) + dirichletDelta2pi hG ΩD U J
    ⟪(T-C₁) A.val,A'.val⟫ = ⟪A.val,(T-C₁) A'.val⟫ := by
  intro W T C₁
  let P := piF1 hG W
  have hTC : dirichletG1Operator hG ΩD U J = T-C₁ := rfl
  have h : ⟪P ((T-C₁) (P A.val)),A'.val⟫ = ⟪A.val,P ((T-C₁) (P A'.val))⟫ := by
    have hs := retainedFluctuationFinePrecision_symm hG ΩD U J hUnit h₁ A.val A'.val
    dsimp only [retainedFluctuationFinePrecision,LinearMap.comp_apply] at hs
    rw [hTC] at hs
    with_reducible exact hs
  have hx : P A.val = A.val := A.property.1
  have hy : P A'.val = A'.val := A'.property.1
  rw [hx,hy] at h
  have hl := CriticalSequence.piF1_symm hG W (aC S) ((T-C₁) A.val) A'.val
  have hr := CriticalSequence.piF1_symm hG W (aC S) A.val ((T-C₁) A'.val)
  change ⟪P ((T-C₁) A.val),A'.val⟫ = ⟪(T-C₁) A.val,P A'.val⟫ at hl
  change ⟪P A.val,(T-C₁) A'.val⟫ = ⟪A.val,P ((T-C₁) A'.val)⟫ at hr
  rw [hy] at hl
  rw [hx] at hr
  exact hl.symm.trans (h.trans hr.symm)

private theorem retained_landau_pi_precision_positive (hG : G.LieInput) (ΩD : Set Torus)
    (U : Cfg) (J : Forms) (hU : LatticeKappa.IsGField G U)
    (hW : ∀ y ∈ detB S.toDomSeq, ∀ x ∈ Blk S.toDomSeq (S.toDomSeq.sc y) y,
      (Wf S U y x : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ)
    (hUnit : RetainedPropagatorInvertible hG ΩD U)
    (hQR : ∀ A : Forms, (∀ i x, A i x ∈ G.lie) → ∀ c, Qseq S (fun _ => True) logM U A c ∈ G.lie)
    (hJR : ∀ i x, (J i x).conjTranspose = J i x) :
    let W := S.ef ⁻¹' ΩD
    let P := piF1 hG W
    let d := retainedFunctionalData ΩD U J
    let T := DeltaAD S hG (fun _ => True) logM U 1 W (aC_ne S)
    let Cπ := dirichletDeltaPi S hG d
    let F := cinv P T
    (∀ A : Forms, Summable (fun n : ℕ => (F * (Cπ * F)^n) A)) →
    (∀ A : Forms, P A = A → (∀ i x, A i x ∈ G.lie) → A ≠ 0 → 0 < (⟪A,T A⟫).re) →
    ∀ A : Forms, P A = A → (∀ i x, A i x ∈ G.lie) → A ≠ 0 → 0 < (⟪A,(T-Cπ) A⟫).re := by
  intro W P d T Cπ F hSπ hBase
  let X := retainedRealForms hG ΩD
  have hP : ∀ A, P (P A) = P A := piF1_idem hG W
  have hUπ := retained_compressed_neumann_path_unit P T Cπ hP hUnit.2.2 hSπ
  have hT₀ := retainedFluctuation_uncorrected_precision_real hG ΩD U hU hW hUnit hQR
  have hTπ := retainedFluctuation_first_precision_real hG ΩD U J hU hW hUnit hQR hJR
  have hS₀ (A A' : X) : ⟪T A.val,A'.val⟫ = ⟪A.val,T A'.val⟫ :=
    DAD_symm S hG d hUnit.1 hUnit.2.1 _ _ A.property.1 A'.property.1
  have hSymπ (A A' : X) : ⟪(T-Cπ) A.val,A'.val⟫ = ⟪A.val,(T-Cπ) A'.val⟫ := by
    have hD : ⟪Cπ A.val,A'.val⟫ = ⟪A.val,Cπ A'.val⟫ := deltaPiFor_symm S d _ _ _
    simp only [LinearMap.sub_apply,map_sub,LinearMap.sub_apply,hS₀ A A',hD]
  have hPπ := retained_compressed_precision_positive hG ΩD T Cπ hUπ hT₀ hTπ hS₀ hSymπ hBase
  intro A hA hr hn
  let A' : X := ⟨A,hA,hr⟩
  with_reducible exact hPπ A' hn

private theorem retained_landau_full_precision_positive_of_series (hG : G.LieInput) (ΩD : Set Torus)
    (U : Cfg) (J : Forms) (hU : LatticeKappa.IsGField G U)
    (hUc : ∀ i x, U i x ∈ G.complexified)
    (hW : ∀ y ∈ detB S.toDomSeq, ∀ x ∈ Blk S.toDomSeq (S.toDomSeq.sc y) y,
      (Wf S U y x : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ)
    (hUnit : RetainedPropagatorInvertible hG ΩD U)
    (hQR : ∀ A : Forms, (∀ i x, A i x ∈ G.lie) → ∀ c, Qseq S (fun _ => True) logM U A c ∈ G.lie)
    (hJR : ∀ i x, (J i x).conjTranspose = J i x)
    (h₂ : ∀ c, ContDiffAt ℂ 2 (remMap S (fun _ => True) logM U c) 0)
    (hC₂ : ∀ A A' : Forms, (∀ i x, A i x ∈ G.lie) → (∀ i x, A' i x ∈ G.lie) →
      ∀ c, C2 S (fun _ => True) logM U A A' c ∈ G.lie) :
    let W := S.ef ⁻¹' ΩD
    let P := piF1 hG W
    let d := retainedFunctionalData ΩD U J
    let T := DeltaAD S hG (fun _ => True) logM U 1 W (aC_ne S)
    let Cπ := dirichletDeltaPi S hG d
    let C₁ := Cπ + dirichletDelta2pi hG ΩD U J
    let F := cinv P T
    let Fπ := dirichletGpi S hG d
    IsUnit (kerLin (ι := retainedLayerBonds S ΩD) (V := lieCE hG) (retainedLayerGreenKernel hG U Fπ)) →
    (∀ A : Forms, Summable (fun n : ℕ => (F * (Cπ * F)^n) A)) →
    (∀ A : Forms, Summable (fun n : ℕ => (F * (C₁ * F)^n) A)) →
    (∀ A : Forms, P A = A → (∀ i x, A i x ∈ G.lie) → A ≠ 0 → 0 < (⟪A,T A⟫).re) →
    ∀ A : Forms, P A = A → (∀ i x, A i x ∈ G.lie) → A ≠ 0 →
      0 < (⟪A,(T-C₁) A⟫).re := by
  intro W P d T Cπ C₁ F Fπ hLπ hSπ hS₁ hBase
  let X := retainedRealForms hG ΩD
  have hP : ∀ A, P (P A) = P A := piF1_idem hG W
  have hUπ := retained_compressed_neumann_path_unit P T Cπ hP hUnit.2.2 hSπ
  have hU₁ := retained_compressed_neumann_path_unit P T C₁ hP hUnit.2.2 hS₁
  have hπ : IsUnit (ckern P (T-Cπ)) := by
    simpa only [show ((1 : unitInterval) : ℝ) = 1 from rfl,Complex.ofReal_one,one_smul] using hUπ 1
  have h₁ : IsUnit (ckern P (dirichletG1Operator hG ΩD U J)) := by
    change IsUnit (ckern P (T-C₁))
    simpa only [show ((1 : unitInterval) : ℝ) = 1 from rfl,Complex.ofReal_one,one_smul] using hU₁ 1
  have hT₀ : ∀ A ∈ X, P (T (P A)) ∈ X := by
    have h := retainedFluctuation_uncorrected_precision_real hG ΩD U hU hW hUnit hQR
    simpa only [LinearMap.comp_apply] using h
  have hT₁ := retainedFluctuation_corrected_precision_real hG ΩD U J hU hUc hW hUnit hQR hJR h₂ hC₂ hπ hLπ
  have hS₀ (A A' : X) : ⟪T A.val,A'.val⟫ = ⟪A.val,T A'.val⟫ :=
    DAD_symm S hG d hUnit.1 hUnit.2.1 _ _ A.property.1 A'.property.1
  have hTC : dirichletG1Operator hG ΩD U J = T-C₁ := rfl
  have hSym₁ (A A' : X) : ⟪(T-C₁) A.val,A'.val⟫ = ⟪A.val,(T-C₁) A'.val⟫ := by
    with_reducible
      exact retained_landau_first_precision_symmetry hG ΩD U J hUnit h₁ A A'
  have hTR : ∀ A ∈ X, P ((T-C₁) (P A)) ∈ X := by
    intro A hA
    have h := hT₁ A hA
    dsimp only [retainedFluctuationFinePrecision,LinearMap.comp_apply] at h
    rw [hTC] at h
    with_reducible exact h
  have hP₁ : ∀ A : X, A.val ≠ 0 → 0 < (⟪A.val,(T-C₁) A.val⟫).re := by
    with_reducible
      exact retained_compressed_precision_positive hG ΩD T C₁ hU₁ hT₀ hTR hS₀ hSym₁ hBase
  intro A hA hAr hA0
  let A' : X := ⟨A,hA,hAr⟩
  with_reducible exact hP₁ A' hA0

/-- The real first and full corrected precisions preserve strict
positivity when their actual Neumann series converge. -/
theorem retained_landau_precisions_positive_of_series (hG : G.LieInput) (ΩD : Set Torus)
    (U : Cfg) (J : Forms) (hU : LatticeKappa.IsGField G U)
    (hUc : ∀ i x, U i x ∈ G.complexified)
    (hW : ∀ y ∈ detB S.toDomSeq, ∀ x ∈ Blk S.toDomSeq (S.toDomSeq.sc y) y,
      (Wf S U y x : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ)
    (hUnit : RetainedPropagatorInvertible hG ΩD U)
    (hQR : ∀ A : Forms, (∀ i x, A i x ∈ G.lie) → ∀ c, Qseq S (fun _ => True) logM U A c ∈ G.lie)
    (hJR : ∀ i x, (J i x).conjTranspose = J i x)
    (h₂ : ∀ c, ContDiffAt ℂ 2 (remMap S (fun _ => True) logM U c) 0)
    (hC₂ : ∀ A A' : Forms, (∀ i x, A i x ∈ G.lie) → (∀ i x, A' i x ∈ G.lie) →
      ∀ c, C2 S (fun _ => True) logM U A A' c ∈ G.lie) :
    let W := S.ef ⁻¹' ΩD
    let P := piF1 hG W
    let d := retainedFunctionalData ΩD U J
    let T := DeltaAD S hG (fun _ => True) logM U 1 W (aC_ne S)
    let Cπ := dirichletDeltaPi S hG d
    let C₁ := Cπ + dirichletDelta2pi hG ΩD U J
    let F := cinv P T
    let Fπ := dirichletGpi S hG d
    IsUnit (kerLin (ι := retainedLayerBonds S ΩD) (V := lieCE hG) (retainedLayerGreenKernel hG U Fπ)) →
    (∀ A : Forms, Summable (fun n : ℕ => (F * (Cπ * F)^n) A)) →
    (∀ A : Forms, Summable (fun n : ℕ => (F * (C₁ * F)^n) A)) →
    (∀ A : Forms, P A = A → (∀ i x, A i x ∈ G.lie) → A ≠ 0 → 0 < (⟪A,T A⟫).re) →
    ∀ A : Forms, P A = A → (∀ i x, A i x ∈ G.lie) → A ≠ 0 →
      0 < (⟪A,(T-Cπ) A⟫).re ∧ 0 < (⟪A,(T-C₁) A⟫).re := by
  intro W P d T Cπ C₁ F Fπ hLπ hSπ hS₁ hBase A hA hr hn
  exact ⟨retained_landau_pi_precision_positive hG ΩD U J hU hW hUnit hQR hJR hSπ hBase A hA hr hn,
    retained_landau_full_precision_positive_of_series hG ΩD U J hU hUc hW hUnit hQR hJR h₂ hC₂
      hLπ hSπ hS₁ hBase A hA hr hn⟩

end

end CoreLean.WalkLocal
