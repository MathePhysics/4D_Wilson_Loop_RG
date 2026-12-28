module

public import CoreLean.RetainedCriticalPairPositivity
public import CoreLean.RetainedCriticalReferenceReal
public import CoreLean.RetainedLandauOperatorsCurrent

@[expose] public section

/-! The real operator algebra at the actual current of a supported continuation. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators ConcretePairing PairConcrete
  RetainedGauge RetainedVariational BlockFormDirichlet SFBounds SmallFieldBlocks CompressedInverse
open scoped Matrix.Norms.L2Operator

noncomputable section
variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "Torus" => Tor (ellT S.L S.mT)
local notation "Rows[" ΩD "]" => (retainedLayerBonds S ΩD → Mat)
local notation "logM" => fun U : Matˣ => LogM (U : Mat)
local notation "⟪" A "," B "⟫" => pairForm1 (aC S) A B
local notation "J[" hG "," U "]" => current (aC S) hG U
local notation "P[" hG "," ΩD "]" => piF1 hG (S.ef ⁻¹' ΩD)
local notation "F[" hG "," ΩD "," U "]" => dirichletG1 hG ΩD U (J[hG,U])
local notation "C[" hG "," ΩD "," U "]" => retainedFluctuationCovariance hG ΩD U (J[hG,U])
local notation "B[" hG "," ΩD "," U "]" => retainedFluctuationProjection hG ΩD U (J[hG,U])
local notation "LUnit[" hG "," ΩD "," U "," F "]" =>
  IsUnit (kerLin (ι := retainedLayerBonds S ΩD) (V := lieCE hG) (retainedLayerGreenKernel hG U F))
local notation "Δ[" hG "," ΩD "," U "]" =>
  DeltaAD S hG (fun _ => True) logM U 1 (S.ef ⁻¹' ΩD) (aC_ne S)

/-- The operator identities and real ranges used by the supported critical slice. -/
structure RetainedCriticalSupportedOperatorAlgebra (hG : G.LieInput) (ΩD : Set Torus) (U : Cfg) : Prop where
  units : RetainedPropagatorInvertible hG ΩD U
  fine : IsUnit (ckern P[hG,ΩD] (dirichletG1Operator hG ΩD U J[hG,U]))
  layer : LUnit[hG,ΩD,U,F[hG,ΩD,U]]
  layerZero : LUnit[hG,ΩD,U,cinv P[hG,ΩD] Δ[hG,ΩD,U]]
  fineSecond : IsUnit (ckern P[hG,ΩD] (dirichletGcOperator hG ΩD U J[hG,U]))
  layerSecond : LUnit[hG,ΩD,U,dirichletGc hG ΩD U J[hG,U]]
  currentClauses : RetainedLandauCurrentClauses hG ΩD U J[hG,U]
  cov : C[hG,ΩD,U] = B[hG,ΩD,U] ∘ₗ F[hG,ΩD,U]
  covQ : retainedFluctuationQ hG ΩD U ∘ₗ C[hG,ΩD,U] = 0
  fixes : ∀ A : retainedRealFluctuations hG ΩD U, B[hG,ΩD,U] A.val = A.val
  rangeReal : ∀ A ∈ retainedRealForms hG ΩD, C[hG,ΩD,U] A ∈ retainedRealFluctuations hG ΩD U
  precisionReal : ∀ A : Forms, P[hG,ΩD] A = A → (∀ μ x, A μ x ∈ G.lie) →
    ∀ μ x, retainedFluctuationFinePrecision hG ΩD U J[hG,U] A μ x ∈ G.lie
  liftPiReal : ∀ b : Rows[ΩD], (∀ c, b c ∈ G.lie) →
    ∀ μ x, retainedLinearisingHpi hG ΩD U J[hG,U] b μ x ∈ G.lie
  liftOneReal : ∀ b : Rows[ΩD], (∀ c, b c ∈ G.lie) →
    ∀ μ x, dirichletH1 hG ΩD U J[hG,U] (retainedLayerExtendL ΩD b) μ x ∈ G.lie
  deltaPiReal : ∀ A : Forms, (∀ μ x, A μ x ∈ G.lie) →
    ∀ μ x, P[hG,ΩD] (dirichletDeltaPi S hG (retainedFunctionalData ΩD U J[hG,U]) A) μ x ∈ G.lie
  quadraticReal : ∀ A : Forms, (∀ μ x, A μ x ∈ G.lie) →
    ∀ c, retainedConstraintQuadratic ΩD U A A c ∈ G.lie
  secondSymm : ∀ A A' : Forms, ⟪dirichletDelta2 hG ΩD U J[hG,U] A, A'⟫ = ⟪A, dirichletDelta2 hG ΩD U J[hG,U] A'⟫

/-- Fine and layer inverses at the true current, with its physical Neumann series. -/
structure RetainedCriticalSupportedGreenData (hG : G.LieInput) (ΩD : Set Torus) (U : Cfg) : Prop where
  units : RetainedPropagatorInvertible hG ΩD U
  piFine : IsUnit (ckern P[hG,ΩD]
    (Δ[hG,ΩD,U] - dirichletDeltaPi S hG (retainedFunctionalData ΩD U J[hG,U])))
  oneFine : IsUnit (ckern P[hG,ΩD] (dirichletG1Operator hG ΩD U J[hG,U]))
  secondFine : IsUnit (ckern P[hG,ΩD] (dirichletGcOperator hG ΩD U J[hG,U]))
  zeroLayer : LUnit[hG,ΩD,U,cinv P[hG,ΩD] Δ[hG,ΩD,U]]
  piLayer : LUnit[hG,ΩD,U,dirichletGpi S hG (retainedFunctionalData ΩD U J[hG,U])]
  oneLayer : LUnit[hG,ΩD,U,F[hG,ΩD,U]]
  secondLayer : LUnit[hG,ΩD,U,dirichletGc hG ΩD U J[hG,U]]
  piSeries : let F₀ := cinv P[hG,ΩD] Δ[hG,ΩD,U]
    let Cπ := dirichletDeltaPi S hG (retainedFunctionalData ΩD U J[hG,U])
    ∀ A : Forms, Summable (fun n : ℕ => (F₀*(Cπ*F₀)^n) A)
  oneSeries : let F₀ := cinv P[hG,ΩD] Δ[hG,ΩD,U]
    let C₁ := dirichletDeltaPi S hG (retainedFunctionalData ΩD U J[hG,U])+dirichletDelta2pi hG ΩD U J[hG,U]
    ∀ A : Forms, Summable (fun n : ℕ => (F₀*(C₁*F₀)^n) A)

/-- The cut off current is only a globally bounded witness. The units
and Neumann series use the same actual operators as the reference current. -/
theorem retained_critical_supported_green_data (hG : G.LieInput) (ΩD : Set Torus) (U : Cfg) (p : Forms)
    (hWide : S.IsWide ΩD) (hm : 2 ≤ S.mM) (hRM : 2*S.L ≤ S.R*S.L^S.mM)
    (hp : ∀ μ x, x ∈ nearD S (S.ef ⁻¹' ΩD) → J[hG,U] μ x = p μ x)
    {δ Bg θ Bd κRef γb CT β γ CQ : ℝ}
    (hOp : RetainedDivergenceOperatorsAt hG ΩD U 0 0 0 p δ Bg θ Bd κRef γb CT 0 β γ CQ) :
    RetainedCriticalSupportedGreenData hG ΩD U := by
  let W := S.ef ⁻¹' ΩD
  let P := P[hG,ΩD]
  let J := J[hG,U]
  let d := retainedFunctionalData ΩD U J
  let d' := retainedFunctionalData ΩD U p
  let T := Δ[hG,ΩD,U]
  let F₀ := cinv P T
  let Cπ := dirichletDeltaPi S hG d
  let C₁ := Cπ + dirichletDelta2pi hG ΩD U J
  let Fπ := dirichletGpi S hG d
  let F₁ := F[hG,ΩD,U]
  let Fc := dirichletGc hG ΩD U J
  have hMove : AverageHolo.moveC U (truncD S (S.ef ⁻¹' ΩD) (0 : Forms)) = U :=
    retained_critical_supported_moved_zero ΩD U
  have hPair := hOp.1.1
  unfold RetainedPairOperatorsAt at hPair
  dsimp only at hPair
  simp only [CoreLean.WalkLocal.retained_divergence_value_only_current,hMove] at hPair
  obtain ⟨hWF,hMargin⟩ := retained_landau_wide_domain_conditions ΩD hWide
  have hEq := retained_pair_operator_locality hG ΩD U U J p hWF hm
    (by exact_mod_cast hRM) (fun _ _ _ => rfl) hp
  obtain ⟨_,_,_,hΔπ,hFπ,_,hΔ₂,hΔ₂π,hF₁,_,_,hFc,_⟩ := hEq
  have hUnits : RetainedPropagatorInvertible hG ΩD U := hPair.1.1
  have hπ : IsUnit (ckern P (T-Cπ)) := by
    rw [show Cπ = dirichletDeltaPi S hG d' from hΔπ]
    exact hPair.1.2.1
  have h₁ : IsUnit (ckern P (dirichletG1Operator hG ΩD U J)) := by
    change IsUnit (ckern P (T-(Cπ+dirichletDelta2pi hG ΩD U J)))
    rw [show Cπ = dirichletDeltaPi S hG d' from hΔπ,hΔ₂π]
    exact hPair.1.2.2.1
  have hc : IsUnit (ckern P (dirichletGcOperator hG ΩD U J)) := by
    change IsUnit (ckern P (T-dirichletDelta2 hG ΩD U J))
    rw [hΔ₂]
    exact hPair.1.2.2.2.1
  have hLayer₀ : LUnit[hG,ΩD,U,F₀] := hPair.2.1.1.unit
  have hLayerπ : LUnit[hG,ΩD,U,Fπ] := by
    rw [show Fπ = dirichletGpi S hG d' from hFπ]
    exact hPair.2.1.2.1.unit
  have hLayer₁ : LUnit[hG,ΩD,U,F₁] := by
    rw [show F₁ = dirichletG1 hG ΩD U p from hF₁]
    exact hPair.2.1.2.2.1.unit
  have hLayerc : LUnit[hG,ΩD,U,Fc] := by
    rw [show Fc = dirichletGc hG ΩD U p from hFc]
    exact hPair.2.1.2.2.2.1.unit
  have hSeriesPi (A : Forms) : Summable (fun n : ℕ => (F₀*(Cπ*F₀)^n) A) := by
    rw [show Cπ = dirichletDeltaPi S hG d' from hΔπ]
    exact ((hPair.1.2.2.2.2.2.2.1 A).1).summable
  have hSeriesOne (A : Forms) : Summable (fun n : ℕ => (F₀*(C₁*F₀)^n) A) := by
    dsimp only [C₁]
    rw [show Cπ = dirichletDeltaPi S hG d' from hΔπ,hΔ₂π]
    exact ((hPair.1.2.2.2.2.2.2.1 A).2.1).summable
  exact ⟨hUnits,hπ,h₁,hc,hLayer₀,hLayerπ,hLayer₁,hLayerc,hSeriesPi,hSeriesOne⟩

/-- The physical operators of the divergence chart give the real
Landau and fluctuation algebra for the same continuation and its true current. -/
theorem retained_critical_supported_operator_algebra (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set Matˣ)) (ΩD : Set Torus) (U : Cfg)
    (hWide : S.IsWide ΩD)
    (hRM : 2*S.L ≤ S.R*S.L^S.mM)
    (hn : ∀ l, 4*hS S+4 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l)
    (hU : LatticeKappa.IsGField G U) (hProp : RetainedPropagatorPositivity hG ΩD U)
    (hW : ∀ y ∈ detB S.toDomSeq, ∀ x, Wf S U y x ∈ G.carrier)
    (hGood : ∀ c : LBond S, SFCov.QGood1 (hS S) S.mT S.k U c.scale c.1.2.2 (crd S c.scale c.1.2.1))
    (hQR : ∀ A : Forms, (∀ i x, A i x ∈ G.lie) → ∀ c, Qseq S (fun _ => True) logM U A c ∈ G.lie)
    (h₂ : ∀ c, ContDiffAt ℂ 2 (remMap S (fun _ => True) logM U c) 0)
    (hC₂ : ∀ A A' : Forms, (∀ i x, A i x ∈ G.lie) → (∀ i x, A' i x ∈ G.lie) →
      ∀ c, C2 S (fun _ => True) logM U A A' c ∈ G.lie)
    (hGreen : RetainedCriticalSupportedGreenData hG ΩD U) :
    RetainedCriticalSupportedOperatorAlgebra hG ΩD U := by
  let W := S.ef ⁻¹' ΩD
  let P := P[hG,ΩD]
  let J := J[hG,U]
  let T := Δ[hG,ΩD,U]
  let Fπ := dirichletGpi S hG (retainedFunctionalData ΩD U J)
  let F₁ := F[hG,ΩD,U]
  let R := RsD S hG (fun _ => True) logM U 1 W
  let Q := retainedFluctuationQ hG ΩD U
  let B := B[hG,ΩD,U]
  let C := C[hG,ΩD,U]
  obtain ⟨hWF,hMargin⟩ := retained_landau_wide_domain_conditions ΩD hWide
  obtain ⟨hUnits,hπ,h₁,hc,hLayer₀,hLayerπ,hLayer₁,hLayerc,hSeriesPi,hSeriesOne⟩ := hGreen
  let hGcomplex := AverageHolo.carrier_le_complexified G hGc hconn
  have hUc (μ : Fin 4) (x : Site (SequenceAverages.N0 S)) : U μ x ∈ G.complexified := hGcomplex (hU μ x)
  have hWU y hy x (_ : x ∈ Blk S.toDomSeq (S.toDomSeq.sc y) y) := G.unitary _ (hW y hy x)
  have hWC y hy x (_ : x ∈ Blk S.toDomSeq (S.toDomSeq.sc y) y) := hGcomplex (hW y hy x)
  have hJR := retainedFluctuation_current_hermitian hG U hU.gauge
  have hPos (A : Forms) (hA : P A = A) (hAr : ∀ μ x, A μ x ∈ G.lie) (hAZ : A ≠ 0) :
      0 < (⟪A,T A⟫).re := by
    rw [pairForm1_symm]
    exact (hProp.2.2.2.2.2 A hA hAr hAZ).2
  let Dπ := dirichletDeltaPi S hG (retainedFunctionalData ΩD U J)
  let D₁ := Dπ+dirichletDelta2pi hG ΩD U J
  have hPositive (A : Forms) (hA : P A = A) (hAr : ∀ i x, A i x ∈ G.lie) (hAz : A ≠ 0) :
      0 < (⟪A,(T-Dπ) A⟫).re ∧ 0 < (⟪A,(T-D₁) A⟫).re := by
    with_reducible
      exact retained_landau_precisions_positive_of_series hG ΩD U J hU hUc hWU hUnits hQR
        hJR h₂ hC₂ hLayerπ hSeriesPi hSeriesOne hPos A hA hAr hAz
  have hQcomplex (A : Forms) (hA : P A = A) (c : retainedLayerBonds S ΩD) :
      Qseq S (fun _ => True) logM U A c.val ∈ G.lieC := by
    have hAl : ∀ i x, A i x ∈ G.lieC := hA ▸ QLieC.piF1_mem hG W A
    choose X hX Y hY hXY using fun μ x => RelativeAverage.lieC_parts (hAl μ x)
    have hA' : A = X+Complex.I • Y := funext fun μ => funext fun x => (hXY μ x).1
    rw [hA',map_add,map_smul,Pi.add_apply,Pi.smul_apply]
    exact (G.lieCSubmodule hG).add_mem (G.lie_subset_lieC (hQR X hX c.val))
      ((G.lieCSubmodule hG).smul_mem _ (G.lie_subset_lieC (hQR Y hY c.val)))
  have hPπ (A : Forms) (hA : P A = A) (hAr : ∀ i x, A i x ∈ G.lie) (hAz : A ≠ 0) :
      0 < (⟪A,(T-Dπ) A⟫).re := (hPositive A hA hAr hAz).1
  have hP₁ (A : Forms) (hA : P A = A) (hAr : ∀ i x, A i x ∈ G.lie) (hAz : A ≠ 0) :
      0 < (⟪A,(T-D₁) A⟫).re := (hPositive A hA hAr hAz).2
  have hOneUnit : IsUnit (ckern P (T-D₁)) := h₁
  have hLandau : RetainedLandauCurrentClauses hG ΩD U J := by
    with_reducible
      exact retained_landau_current_clauses hG ΩD U J hUc hWF hWC hUnits hn hRM hGood
        hQcomplex hπ hOneUnit hLayerπ hLayer₁ (fun _ => ⟨hWU,hQR,h₂,hC₂,hPπ,hP₁⟩)
  have hFor := retainedFluctuation_gauge_identities_at_current hG ΩD U J rfl hUc hWF hWC hUnits
    hn hRM hGood hπ h₁ hLayer₁
  have hCF : C = B ∘ₗ F₁ := hFor.2.2.2.2.2.2.2.1
  have hQP : Q ∘ₗ B = 0 := hFor.2.2.2.1
  have hCQ : Q ∘ₗ C = 0 := by rw [hCF,←LinearMap.comp_assoc,hQP,LinearMap.zero_comp]
  have hFix (A : retainedRealFluctuations hG ΩD U) : B A.val = A.val :=
    hFor.2.2.2.2.2.2.1 A.val A.property.1.1.1 A.property.1.2 A.property.2
  have hFirstPos {A : Forms} (hA : A ∈ retainedRealForms hG ΩD) (hne : A ≠ 0) : 0 < (⟪F₁ A,A⟫).re := by
    have hFset : F₁ ∈ ({Fπ,F₁} : Set (Module.End ℂ Forms)) := Set.mem_insert_of_mem _ (Set.mem_singleton _)
    exact ((hLandau rfl).2.2.2.2 hU).2.1 F₁ hFset A hA.1 hA.2 hne
  have hGaussian := retainedFluctuation_real_covariance_at_current hG ΩD U J rfl hU hUc hWF hWC hWU hUnits
    hn hRM hGood hMargin hQR h₂ hC₂ (fun A hA hAZ => hFirstPos hA hAZ) hπ hLayerπ h₁ hLayer₁
  have hRange (A : Forms) (hA : A ∈ retainedRealForms hG ΩD) : C A ∈ retainedRealFluctuations hG ΩD U := by
    have h : C A ∈ Set.range (fun A : retainedRealForms hG ΩD => C A.val) := ⟨⟨A,hA⟩,rfl⟩
    rwa [hGaussian.2.2.1] at h
  obtain ⟨hPrecision,hH,hH₁,hπR,hQR'⟩ :=
    retained_critical_reference_real_operators_on_domain hG ΩD U hU hUc hWU hUnits hQR h₂ hC₂
      hπ hLayerπ h₁ hLayer₁
  have hSymm (A A' : Forms) : ⟪dirichletDelta2 hG ΩD U J A, A'⟫ = ⟪A, dirichletDelta2 hG ΩD U J A'⟫ := by
    have hSwap : C2 S (fun _ => True) logM U A' A = C2 S (fun _ => True) logM U A A' :=
      funext fun c => RemainderLink.C2_symm S _ _ U c (h₂ c) A' A
    rw [pairForm1_symm,dirichletDelta2_pair hG ΩD U J h₂,dirichletDelta2_pair hG ΩD U J h₂,hSwap]
  exact ⟨hUnits,h₁,hLayer₁,hLayer₀,hc,hLayerc,hLandau,hCF,hCQ,hFix,hRange,hPrecision,hH,hH₁,hπR,hQR',hSymm⟩

end

end CoreLean.WalkLocal
