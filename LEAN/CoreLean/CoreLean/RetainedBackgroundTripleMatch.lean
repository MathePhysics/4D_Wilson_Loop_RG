module

public import CoreLean.RetainedBackgroundResponse

@[expose] public section

/-! The second fixed-point reconstruction in the physical triple. -/
namespace CoreLean.RetainedVariational

open Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge WalkLocal
  SFBounds BlockFormDirichlet PairConcrete ConcretePairing CompressedInverse
  RelativeAverage SmallFieldBlocks LatticePaths SequenceOperators
open Filter Topology
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {S : SeqDom}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Cfg" => Config N (SequenceAverages.N0 S)
variable {Ω : Set (Tor (ellT S.L S.mT))}
local notation "Space[" hG "]" => retainedTripleFineSpace hG Ω
local notation "Layer" => retainedLayerBonds S Ω
local notation "LogU" => (fun W : Matˣ => LogM (W : Mat))

/-- `H_π` reads its data at the retained layer bonds only. -/
theorem dirichletHpi_extend_restrict (hG : G.LieInput) (U : Cfg) (J : Forms) (ν : LBond S → Mat) :
    dirichletHpi hG Ω U J (retainedLayerExtendL Ω (retainedLayerRestrictL Ω ν)) = dirichletHpi hG Ω U J ν := by
  have hRead (u : Layer → Mat) : retainedLayerRestrictL Ω (retainedLayerExtendL Ω u) = u := by
    funext c
    rw [retainedLayerExtendL_eq]
    simp [extendLayerData, retainedLayerRestrictL]
  unfold dirichletHpi
  dsimp only
  simp only [LinearMap.comp_apply, retainedLayerInverseL, hRead]

/-- The triple quadratic operator agrees with the physical quadratic
Landau term when the lift is the physical first Landau lift. -/
theorem retained_background_triple_quadratic_eq (hG : G.LieInput) (U : Cfg) (J : Forms)
    (op : RetainedTripleOperators hG Ω)
    (hH : retainedTripleLift hG Ω op = retainedLinearisingHpi hG Ω U J) :
    retainedTripleQuadraticOperator hG Ω U J op = dirichletDelta2 hG Ω U J := by
  have hForm : (2 : ℂ) • ((C2 S (fun _ => True) LogU U).compr₂
      ((pairForm1 (aC S)).flip J ∘ₗ retainedTripleLift hG Ω op ∘ₗ retainedLayerRestrictL Ω)) =
      (C2 S (fun _ => True) LogU U).compr₂
        ((2 : ℂ) • pairLB S N (dirichletHpiTransposeCurrent hG Ω U J)) := by
    apply LinearMap.ext₂
    intro A B
    let ν := C2 S (fun _ => True) LogU U A B
    change 2 * pairForm1 (aC S) ((retainedTripleLift hG Ω op) (retainedLayerRestrictL Ω ν)) J =
      2 * pairLB S N (dirichletHpiTransposeCurrent hG Ω U J) ν
    rw [hH, retainedLinearisingHpi, LinearMap.comp_apply, dirichletHpi_extend_restrict]
    unfold dirichletHpiTransposeCurrent
    apply congrArg (fun z : ℂ => 2 * z)
    rw [pairForm1_symm]
    exact (transpose_spec _ _ _ _ _ _).symm
  dsimp only [retainedTripleQuadraticOperator, dirichletDelta2]
  rw [hForm]

private theorem background_compress_lie (hG : G.LieInput) (A : lieForms hG) :
    (retainedTripleCompress hG (Set.univ : Set (Tor (ellT S.L S.mT))) A.val).val = A.val := by
  funext i x
  change (bondsOf (S.ef ⁻¹' (Set.univ : Set (Tor (ellT S.L S.mT)))) i).indicator (fun y => piProj hG (A.val i y)) x = A.val i x
  rw [Set.indicator_of_mem (show x ∈ bondsOf (S.ef ⁻¹' (Set.univ : Set (Tor (ellT S.L S.mT)))) i from ⟨Set.mem_univ _, Set.mem_univ _⟩)]
  exact RelativeAverage.piProj_self hG (A.property i x)

/-- The actual triple fixed map of a Dirichlet domain is the second physical map,
with its forcing in the projected current slot. -/
theorem retained_background_triple_fixed_map_eq_of_eventuallyEq (hG : G.LieInput) (U : Cfg) (J : Forms)
    (op : RetainedTripleOperators hG Ω) (D₂ D : Forms → (Layer → Mat))
    (hH : retainedTripleLift hG Ω op = retainedLinearisingHpi hG Ω U J)
    (hGreen : ∀ E : Forms, (op.green (retainedTripleCompress hG Ω E)).val =
      retainedSecondProjectedGreen hG Ω U J E)
    (B f A : Space[hG]) (hf : f.val = retainedSecondProjectedGreen hG Ω U J J)
    (hD : (fun Z : lieForms hG => D₂ Z.val) =ᶠ[𝓝 (retainedLieProjection hG (A + B).val)]
      fun Z => D Z.val) :
    (retainedTripleFixedMap hG Ω U J op D₂ B f A).val =
      retainedDivergenceFixedMapZero hG Ω U J D
        ⟨B.val, retainedTripleFineSpace_mem_lie hG Ω B⟩
        ⟨A.val, retainedTripleFineSpace_mem_lie hG Ω A⟩ := by
  have hQ := retained_background_triple_quadratic_eq hG U J op hH
  have hGrad :
      retainedTripleGradient hG Ω U J op D₂ (A + B) =
      retainedTripleCompress hG Ω (retainedPotentialGradient hG
        (fun Z => retainedPotential hG Ω U J D Z.val)
        (⟨A.val, retainedTripleFineSpace_mem_lie hG Ω A⟩ +
          ⟨B.val, retainedTripleFineSpace_mem_lie hG Ω B⟩)) := by
    unfold retainedTripleGradient
    have hEq : (⟨A.val, retainedTripleFineSpace_mem_lie hG Ω A⟩ : lieForms hG) +
        ⟨B.val, retainedTripleFineSpace_mem_lie hG Ω B⟩ =
        retainedLieProjection hG (A + B).val := by
      have hP := retainedLieProjection_self hG
        (⟨(A + B).val, retainedTripleFineSpace_mem_lie hG Ω (A + B)⟩ : lieForms hG)
      exact hP.symm
    have he : (fun Z : lieForms hG => retainedTriplePotential hG Ω U J op D₂ Z.val) =ᶠ[
        𝓝 (retainedLieProjection hG (A + B).val)]
        fun Z => retainedPotential hG Ω U J D Z.val := hD.mono fun Z hZ => by
      change D₂ Z.val = D Z.val at hZ
      unfold retainedTriplePotential retainedPotential Vpot
      simp only [hH, hZ]
    rw [hEq]
    unfold retainedPotentialGradient
    rw [he.fderiv_eq (𝕜 := ℂ)]
  unfold retainedTripleFixedMap retainedDivergenceFixedMapZero
  change -f.val + (op.green (retainedTripleCompress hG Ω
    (retainedTripleQuadraticOperator hG Ω U J op B.val))).val -
      (op.green (retainedTripleGradient hG Ω U J op D₂ (A + B))).val = _
  rw [hf, hQ, hGrad, hGreen, hGreen]

/-- The actual triple fixed map of a Dirichlet domain is the second physical map,
with its forcing in the projected current slot. -/
theorem retained_background_triple_fixed_map_eq (hG : G.LieInput) (U : Cfg) (J : Forms)
    (op : RetainedTripleOperators hG Ω) (D : Forms → (Layer → Mat))
    (hH : retainedTripleLift hG Ω op = retainedLinearisingHpi hG Ω U J)
    (hGreen : ∀ E : Forms, (op.green (retainedTripleCompress hG Ω E)).val =
      retainedSecondProjectedGreen hG Ω U J E)
    (B f A : Space[hG]) (hf : f.val = retainedSecondProjectedGreen hG Ω U J J) :
    (retainedTripleFixedMap hG Ω U J op D B f A).val =
      retainedDivergenceFixedMapZero hG Ω U J D
        ⟨B.val, retainedTripleFineSpace_mem_lie hG Ω B⟩
        ⟨A.val, retainedTripleFineSpace_mem_lie hG Ω A⟩ := by
  exact retained_background_triple_fixed_map_eq_of_eventuallyEq hG U J op D D hH hGreen B f A hf
    (Filter.EventuallyEq.rfl)

/-- The small second fixed point is the triple fixed point as soon as
the physical operators and the linearising map agree on their common chart (on the torus). -/
theorem retained_background_triple_solution_eq (hG : G.LieInput) (U : Cfg)
    {α₀ a₄ B_H C₆ : ℝ} (d : RetainedCriticalSolutionData hG U α₀ a₄ B_H C₆ Set.univ)
    (op : RetainedTripleOperators hG (Set.univ : Set (Tor (ellT S.L S.mT))))
    (F : retainedTripleFineSpace hG (Set.univ : Set (Tor (ellT S.L S.mT))) → retainedTripleFineSpace hG (Set.univ : Set (Tor (ellT S.L S.mT))) → retainedTripleFineSpace hG (Set.univ : Set (Tor (ellT S.L S.mT)))) (f : retainedTripleFineSpace hG (Set.univ : Set (Tor (ellT S.L S.mT)))) (ν : retainedLayerBonds S (Set.univ : Set (Tor (ellT S.L S.mT))) → Mat)
    (hH : retainedTripleLift hG (Set.univ : Set (Tor (ellT S.L S.mT))) op = retainedLinearisingHpi hG (Set.univ : Set (Tor (ellT S.L S.mT))) U (current (aC S) hG U))
    (hLift : (op.H₀ ν).val = retainedCriticalLiftZero hG U ν)
    (hGreen : ∀ E : Forms, (op.green (retainedTripleCompress hG (Set.univ : Set (Tor (ellT S.L S.mT))) E)).val =
      retainedSecondProjectedGreen hG (Set.univ : Set (Tor (ellT S.L S.mT))) U (current (aC S) hG U) E)
    (hf : f.val = retainedSecondProjectedGreen hG (Set.univ : Set (Tor (ellT S.L S.mT))) U (current (aC S) hG U) (current (aC S) hG U))
    (hSmall : landauFieldNorm U (fun _ => 1) (op.H₀ ν).val ≤ a₄)
    {aBig : ℝ} (hBig : a₄ ≤ aBig)
    (hUnique : ∀ A : retainedTripleFineSpace hG (Set.univ : Set (Tor (ellT S.L S.mT))), landauFieldNorm U (fun _ => 1) A.val ≤ aBig →
      retainedTripleFixedMap hG (Set.univ : Set (Tor (ellT S.L S.mT))) U (current (aC S) hG U) op d.D (op.H₀ ν) f A = A →
      A = F (op.H₀ ν) f) :
    (retainedTripleSolution hG (Set.univ : Set (Tor (ellT S.L S.mT))) op d.D F ν f).val = retainedCriticalSolution d ν := by
  let B := op.H₀ ν
  let L : lieForms hG := ⟨B.val, retainedTripleFineSpace_mem_lie hG (Set.univ : Set (Tor (ellT S.L S.mT))) B⟩
  let Z := d.F₀ L
  have hBall := (d.fixed L hSmall).1
  have hZ : Z ∈ lieForms hG := hBall.2.2.1
  let A := retainedTripleCompress hG (Set.univ : Set (Tor (ellT S.L S.mT))) Z
  have hA : A.val = Z := background_compress_lie hG ⟨Z, hZ⟩
  have hVal : landauFieldNorm U (fun _ => 1) A.val ≤ aBig := by rw [hA]; exact hBall.2.2.2.1.trans hBig
  have hAFix :
      retainedTripleFixedMap hG (Set.univ : Set (Tor (ellT S.L S.mT))) U (current (aC S) hG U) op d.D B f A = A := by
    apply Subtype.ext
    have h := retained_background_triple_fixed_map_eq hG U (current (aC S) hG U) op d.D hH hGreen B f A hf
    have hArg : (⟨A.val, retainedTripleFineSpace_mem_lie hG (Set.univ : Set (Tor (ellT S.L S.mT))) A⟩ : lieForms hG) =
        retainedLieProjection hG Z := by
      have hz := retainedLieProjection_self hG (⟨Z, hZ⟩ : lieForms hG)
      rw [hz]
      exact Subtype.ext hA
    rw [h, hArg, hA]
    exact hBall.2.2.2.2.2
  have hF : (F B f).val = Z := (congrArg Subtype.val (hUnique A hVal hAFix)).symm.trans hA
  have hProj : retainedLieProjection hG B.val = L := retainedLieProjection_self hG L
  unfold retainedTripleSolution retainedCriticalSolution retainedDivergenceFixedSolution
  change (F B f).val + B.val - (op.H (d.D ((F B f).val + B.val))).val = _
  have hD : ∀ c, d.D (Z + B.val) c ∈ G.lieC := by
    let r₀ := retainedLinearisingRadius S.L d.c₄ d.κ d.κ' d.B
    let A₀ := Z + B.val
    have hNorm : landauFieldNorm U (fun _ => 1) A₀ ≤ 2 * a₄ := by
      refine (landauFieldNorm_add_le U _ (fun _ => zero_le_one) Z B.val).trans ?_
      exact (add_le_add hBall.2.2.2.1 hSmall).trans_eq (by ring)
    have hV : landauValueNorm (fun _ => 1) (-1) A₀ ≤ r₀ :=
      ((le_max_left _ _).trans hNorm).trans d.argument_small.le
    have hBase := d.base_linearising.1
    dsimp only at hBase
    rw [retained_critical_moved_zero U] at hBase
    exact (hBase A₀ (fun i x => (G.lieCSubmodule hG).add_mem (hZ i x) (L.property i x)) hV).2.2.2.1
  have hOp := (retainedTripleLift_eq hG (Set.univ : Set (Tor (ellT S.L S.mT))) op (d.D (Z + B.val)) hD).symm
  rw [hH] at hOp
  rw [hF, hOp]
  change Z + B.val - retainedLinearisingHpi hG (Set.univ : Set (Tor (ellT S.L S.mT))) U (current (aC S) hG U) (d.D (Z + B.val)) =
    d.F₀ (retainedLieProjection hG (retainedCriticalLiftZero hG U ν)) +
      retainedCriticalLiftZero hG U ν -
        retainedLinearisingHpi hG (Set.univ : Set (Tor (ellT S.L S.mT))) U (current (aC S) hG U)
          (d.D (d.F₀ (retainedLieProjection hG (retainedCriticalLiftZero hG U ν)) +
            retainedCriticalLiftZero hG U ν))
  rw [← hLift, hProj]

/-- The triple reconstruction equals the critical reconstruction once
the triple fixed point lies in the smaller critical ball. -/
theorem retained_background_triple_solution_eq_of_small_triple (hG : G.LieInput) (U : Cfg)
    {α₀ a₄ B_H C₆ : ℝ} (d : RetainedCriticalSolutionData hG U α₀ a₄ B_H C₆ Ω)
    (op : RetainedTripleOperators hG Ω) (D₂ : Forms → (Layer → Mat))
    (F : Space[hG] → Space[hG] → Space[hG]) (f : Space[hG]) (ν : Layer → Mat)
    (hH : retainedTripleLift hG Ω op = retainedLinearisingHpi hG Ω U (current (aC S) hG U))
    (hLift : (op.H₀ ν).val = retainedCriticalLiftZero hG U ν)
    (hGreen : ∀ E : Forms, (op.green (retainedTripleCompress hG Ω E)).val =
      retainedSecondProjectedGreen hG Ω U (current (aC S) hG U) E)
    (hf : f.val = retainedSecondProjectedGreen hG Ω U (current (aC S) hG U) (current (aC S) hG U)) :
    let B := op.H₀ ν
    let A := F B f
    landauFieldNorm U (fun _ => 1) B.val ≤ a₄ →
    landauFieldNorm U (fun _ => 1) A.val ≤ a₄ →
    retainedTripleFixedMap hG Ω U (current (aC S) hG U) op D₂ B f A = A →
    ((fun Z : lieForms hG => D₂ Z.val) =ᶠ[𝓝 (retainedLieProjection hG (A + B).val)] fun Z => d.D Z.val) →
    (∀ c, D₂ (A + B).val c ∈ G.lieC) →
    (retainedTripleSolution hG Ω op D₂ F ν f).val = retainedCriticalSolution d ν := by
  intro B A hB hA hFixed hD hDlie
  let L : lieForms hG := ⟨B.val, retainedTripleFineSpace_mem_lie hG Ω B⟩
  let Z : lieForms hG := ⟨A.val, retainedTripleFineSpace_mem_lie hG Ω A⟩
  let W : lieForms hG := ⟨(A + B).val, retainedTripleFineSpace_mem_lie hG Ω (A + B)⟩
  have hL : retainedLieProjection hG B.val = L := retainedLieProjection_self hG L
  have hW : retainedLieProjection hG (A + B).val = W := retainedLieProjection_self hG W
  have hD' : D₂ (A + B).val = d.D (A + B).val := by
    have h := hD.eq_of_nhds
    rw [hW] at h
    exact h
  have hMap := retained_background_triple_fixed_map_eq_of_eventuallyEq hG U
    (current (aC S) hG U) op D₂ d.D hH hGreen B f A hf hD
  rw [hFixed] at hMap
  have hFixed₀ : retainedDivergenceFixedMapZero hG Ω U (current (aC S) hG U) d.D L Z = Z.val := hMap.symm
  have hBall := (d.fixed L hB).1
  have hZ : A.val = d.F₀ L := hBall.2.2.2.2.1 Z hA hFixed₀
  have hOp := (retainedTripleLift_eq hG Ω op (D₂ (A + B).val) hDlie).symm
  rw [hH] at hOp
  unfold retainedTripleSolution retainedCriticalSolution retainedDivergenceFixedSolution
  change A.val + B.val - (op.H (D₂ (A + B).val)).val =
    d.F₀ (retainedLieProjection hG (retainedCriticalLiftZero hG U ν)) +
        retainedCriticalLiftZero hG U ν - retainedLinearisingHpi hG Ω U (current (aC S) hG U)
          (d.D (d.F₀ (retainedLieProjection hG (retainedCriticalLiftZero hG U ν)) +
            retainedCriticalLiftZero hG U ν))
  rw [hOp, hD', ← hLift, ← show B.val = (op.H₀ ν).val from rfl, hL, hZ]
  rw [show (A + B).val = A.val + B.val from rfl, hZ]

end

end CoreLean.RetainedVariational