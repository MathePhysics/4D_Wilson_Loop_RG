import CoreLean.RetainedLandauOperatorsReal
import CoreLean.RetainedLandauOperatorsRealQuadratic
import CoreLean.BlockFormBumpAssembly

/-! Reality of the second correction from the local quadratic
coefficient and the first-order minimiser. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceAverages SequenceOperators SequenceIndex
  ConcretePairing PairConcrete SFBounds SmallFieldBlocks SequenceSymmetry BlockFormDirichlet.LayerBump
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "logM" => fun W : Matˣ => LogM (W : Mat)
set_option quotPrecheck false in
local notation "data[" V "," J "," ΩD "]" =>
  (⟨fun _ => True, logM, V, J, 1, S.ef ⁻¹' ΩD⟩ : Data S N)

set_option maxRecDepth 4096 in
/-- The Landau projection preserves real Lie fields at a gauge field
with unitary scalar transports. -/
theorem retained_landau_Pcal_mem_lie {G : GaugeGroup N} (hG : G.LieInput)
    (ΩD : Set (Tor (ellT S.L S.mT))) (V : Config N (SequenceAverages.N0 S)) (J : Forms)
    (hV : V.IsGaugeField) (hVc : ∀ i x, V i x ∈ G.complexified)
    (hW : ∀ y ∈ detB S.toDomSeq, ∀ x ∈ Blk S.toDomSeq (S.toDomSeq.sc y) y,
      (Wf S V y x : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ)
    (hK0 : UnitG' S hG data[V,J,ΩD]) (hKD : UnitMD S hG data[V,J,ΩD])
    (A : Forms) (hA : ∀ i x, A i x ∈ G.lie) :
    ∀ i x, dirichletPcal hG data[V,J,ΩD] A i x ∈ G.lie := by
  let d := data[V,J,ΩD]
  let D := S.ef ⁻¹' ΩD
  let u := dirichletGaugeFunction S hG d A
  have hu : piF0 hG D u = u := (Gp_supp S hG V 1 D _ _ (RsD S hG d.inN d.log V 1 D (Ds1L (aC S) V A))).1
  have hU (x : Fine) : u x ∈ G.lieC := by
    have h := congrFun hu x
    change D.indicator (fun z => piProj hG (u z)) x = u x at h
    by_cases hx : x ∈ D
    · rw [Set.indicator_of_mem hx] at h
      rw [← h]
      exact proj_mem hG _
    · rw [Set.indicator_of_notMem hx] at h
      rw [← h]
      exact (GaugeGroup.lieCSubmodule hG).zero_mem
  have hHerm : ∀ x, (u x).conjTranspose = u x :=
    retained_landau_gaugeFunction_hermitian hG ΩD V J hV hW hK0 hKD A (fun i x => (hA i x).1)
  intro i x
  have hGrad : D0L (aC S) V u i x ∈ G.lieC :=
    (GaugeGroup.lieCSubmodule hG).smul_mem _
      ((GaugeGroup.lieCSubmodule hG).sub_mem (GaugeGroup.Ad_mem_lieC hG (hVc i x) (hU _)) (hU x))
  have hG' : D0L (aC S) V u i x ∈ G.lie :=
    retained_lie_of_hermitian hGrad (retained_scalar_gradient_hermitian V hV u hHerm i x)
  change A i x - D0L (aC S) V u i x ∈ G.lie
  simpa only [sub_eq_add_neg] using hG.add_mem _ (hA i x) _ (G.neg_mem_lie hG')

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1900000 in
-- Move the transposed gauge projection onto the real probe before using the quadratic form.
/-- The compressed second correction is real once the quadratic
coefficient and the first-order minimiser preserve reality. -/
theorem retained_landau_delta2pi_mem_lie {G : GaugeGroup N} (hG : G.LieInput)
    (ΩD : Set (Tor (ellT S.L S.mT))) (V : Config N (SequenceAverages.N0 S)) (J : Forms)
    (hV : V.IsGaugeField) (hVc : ∀ i x, V i x ∈ G.complexified)
    (hW : ∀ y ∈ detB S.toDomSeq, ∀ x ∈ Blk S.toDomSeq (S.toDomSeq.sc y) y,
      (Wf S V y x : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ)
    (hK0 : UnitG' S hG data[V,J,ΩD]) (hKD : UnitMD S hG data[V,J,ΩD])
    (hJ : ∀ i x, (J i x).conjTranspose = J i x)
    (h2 : ∀ c, ContDiffAt ℂ 2 (remMap S (fun _ => True) logM V c) 0)
    (hC2 : ∀ A B : Forms, (∀ i x, A i x ∈ G.lie) → (∀ i x, B i x ∈ G.lie) →
      ∀ c, C2 S (fun _ => True) logM V A B c ∈ G.lie)
    (hH : ∀ v : LBond S → Mat, (∀ c, v c ∈ G.lie) →
      ∀ i x, dirichletHpi hG ΩD V J v i x ∈ G.lie)
    (A : Forms) (hA : ∀ i x, A i x ∈ G.lie) :
    ∀ i x, piF1 hG (S.ef ⁻¹' ΩD) (dirichletDelta2pi hG ΩD V J A) i x ∈ G.lie := by
  let d := data[V,J,ΩD]
  let D := S.ef ⁻¹' ΩD
  let C := dirichletDelta2pi hG ΩD V J
  let P := dirichletPcal hG d
  let B := pairForm1 (aC S) (N := N) (n := SequenceAverages.N0 S)
  have hAreal := retained_landau_Pcal_mem_lie hG ΩD V J hV hVc hW hK0 hKD A hA
  apply lie_of_pair_real S hG (QLieC.piF1_mem hG D (C A))
  intro E hE
  let E' := piF1 hG D E
  have hE' (i : Fin 4) (x : Fine) : E' i x ∈ G.lie := by
    by_cases hx : x ∈ bondsOf D i
    · change (bondsOf D i).indicator (fun y => piProj hG (E i y)) x ∈ G.lie
      rw [Set.indicator_of_mem hx, RelativeAverage.piProj_self hG (GaugeGroup.lie_subset_lieC (hE i x))]
      exact hE i x
    · change (bondsOf D i).indicator (fun y => piProj hG (E i y)) x ∈ G.lie
      rw [Set.indicator_of_notMem hx]
      exact G.zero_mem_lie
  have hEreal := retained_landau_Pcal_mem_lie hG ΩD V J hV hVc hW hK0 hKD E' hE'
  change (B (piF1 hG D (C A)) E).im = 0
  rw [CriticalSequence.piF1_symm hG D]
  change (B (dirichletPcalT hG d (dirichletDelta2 hG ΩD V J (P A))) E').im = 0
  rw [dirichletPcalT_transpose hG d hK0 hKD,
    pairForm1_symm (aC S) (dirichletDelta2 hG ΩD V J (P A)) (P E'),
    dirichletDelta2_minimiser_pair hG ΩD V J h2]
  have hd := hH _ (hC2 (P E') (P A) hEreal hAreal)
  have hRe := retained_pair_hermitian_im (dirichletHpi hG ΩD V J (C2 S (fun _ => True) logM V (P E') (P A)))
    J (fun i x => (hd i x).1) hJ
  rw [Complex.mul_im, hRe]
  norm_num

set_option maxRecDepth 4096 in
/-- The uncorrected compressed fine precision preserves real Lie
forms, using the reality of its physical energy on supported probes. -/
theorem retained_landau_uncorrected_precision_real {G : GaugeGroup N} (hG : G.LieInput)
    (ΩD : Set (Tor (ellT S.L S.mT))) (V : Config N (SequenceAverages.N0 S))
    (hV : LatticeKappa.IsGField G V)
    (hW : ∀ y ∈ detB S.toDomSeq, ∀ x ∈ Blk S.toDomSeq (S.toDomSeq.sc y) y,
      (Wf S V y x : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ)
    (hK0 : UnitG' S hG data[V,(0 : Forms),ΩD]) (hKD : UnitMD S hG data[V,(0 : Forms),ΩD])
    (hQ : ∀ A : Forms, (∀ i x, A i x ∈ G.lie) →
      ∀ c, Qseq S (fun _ => True) logM V A c ∈ G.lie)
    (A : Forms) (hA : ∀ i x, A i x ∈ G.lie) :
    let D := S.ef ⁻¹' ΩD
    let P := piF1 hG D
    let T := DeltaAD S hG (fun _ => True) logM V 1 D (aC_ne S)
    ∀ i x, P (T (P A)) i x ∈ G.lie := by
  intro D P T
  have hP (E : Forms) (hE : ∀ i x, E i x ∈ G.lie) (i : Fin 4) (x : Fine) : P E i x ∈ G.lie := by
    change (bondsOf D i).indicator (fun z => piProj hG (E i z)) x ∈ G.lie
    by_cases hx : x ∈ bondsOf D i
    · rw [Set.indicator_of_mem hx, RelativeAverage.piProj_self hG (GaugeGroup.lie_subset_lieC (hE i x))]
      exact hE i x
    · rw [Set.indicator_of_notMem hx]
      exact G.zero_mem_lie
  apply lie_of_pair_real S hG (QLieC.piF1_mem hG D (T (P A)))
  intro E hE
  rw [CriticalSequence.piF1_symm hG D, pairForm1_symm]
  exact retained_vector_energy_real S hG data[V,(0 : Forms),ΩD] rfl rfl hV hK0 hKD hW hQ
    (P E) (P A) (piF1_idem hG D _) (piF1_idem hG D _) (hP E hE) (hP A hA)

set_option maxRecDepth 4096 in
/-- The first corrected fine precision preserves the supported
real Lie space at a gauge field. -/
theorem retained_landau_first_precision_real {G : GaugeGroup N} (hG : G.LieInput)
    (ΩD : Set (Tor (ellT S.L S.mT))) (V : Config N (SequenceAverages.N0 S)) (J : Forms)
    (hV : LatticeKappa.IsGField G V)
    (hW : ∀ y ∈ detB S.toDomSeq, ∀ x ∈ Blk S.toDomSeq (S.toDomSeq.sc y) y,
      (Wf S V y x : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ)
    (hK0 : UnitG' S hG data[V,J,ΩD]) (hKD : UnitMD S hG data[V,J,ΩD])
    (hQ : ∀ A : Forms, (∀ i x, A i x ∈ G.lie) →
      ∀ c, Qseq S (fun _ => True) logM V A c ∈ G.lie)
    (hJ : ∀ i x, (J i x).conjTranspose = J i x)
    (A : Forms) (hA : ∀ i x, A i x ∈ G.lie) :
    let D := S.ef ⁻¹' ΩD
    let P := piF1 hG D
    let T := DeltaAD S hG (fun _ => True) logM V 1 D (aC_ne S) -
      dirichletDeltaPi S hG data[V,J,ΩD]
    ∀ i x, P (T (P A)) i x ∈ G.lie := by
  intro D P T i x
  have hPA (j : Fin 4) (z : Fine) : (P A j z).conjTranspose = P A j z := by
    change ((bondsOf D j).indicator (fun y => piProj hG (A j y)) z).conjTranspose =
      (bondsOf D j).indicator (fun y => piProj hG (A j y)) z
    by_cases hz : z ∈ bondsOf D j
    · rw [Set.indicator_of_mem hz, ← proj_conjTranspose, (hA j z).1]
    · rw [Set.indicator_of_notMem hz, Matrix.conjTranspose_zero]
  have hU := retained_landau_uncorrected_precision_real hG ΩD V hV hW hK0 hKD hQ A hA
  have hC := retained_landau_deltaPi_mem_lie hG ΩD V J hV.gauge hW hK0 hKD hJ (P A) hPA
  change P (DeltaAD S hG (fun _ => True) logM V 1 D (aC_ne S) (P A) -
    dirichletDeltaPi S hG data[V,J,ΩD] (P A)) i x ∈ G.lie
  rw [map_sub, Pi.sub_apply, Pi.sub_apply]
  simpa only [sub_eq_add_neg] using hG.add_mem _ (hU i x) _ (G.neg_mem_lie (hC i x))

set_option maxRecDepth 4096 in
/-- The final supported fine precision preserves the real Lie space
when the quadratic coefficient and first-order minimiser are real. -/
theorem retained_landau_corrected_precision_real {G : GaugeGroup N} (hG : G.LieInput)
    (ΩD : Set (Tor (ellT S.L S.mT))) (V : Config N (SequenceAverages.N0 S)) (J : Forms)
    (hV : LatticeKappa.IsGField G V) (hVc : ∀ i x, V i x ∈ G.complexified)
    (hW : ∀ y ∈ detB S.toDomSeq, ∀ x ∈ Blk S.toDomSeq (S.toDomSeq.sc y) y,
      (Wf S V y x : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ)
    (hK0 : UnitG' S hG data[V,J,ΩD]) (hKD : UnitMD S hG data[V,J,ΩD])
    (hQ : ∀ A : Forms, (∀ i x, A i x ∈ G.lie) →
      ∀ c, Qseq S (fun _ => True) logM V A c ∈ G.lie)
    (hJ : ∀ i x, (J i x).conjTranspose = J i x)
    (h2 : ∀ c, ContDiffAt ℂ 2 (remMap S (fun _ => True) logM V c) 0)
    (hC2 : ∀ A B : Forms, (∀ i x, A i x ∈ G.lie) → (∀ i x, B i x ∈ G.lie) →
      ∀ c, C2 S (fun _ => True) logM V A B c ∈ G.lie)
    (hH : ∀ v : LBond S → Mat, (∀ c, v c ∈ G.lie) →
      ∀ i x, dirichletHpi hG ΩD V J v i x ∈ G.lie)
    (A : Forms) (hA : ∀ i x, A i x ∈ G.lie) :
    let P := piF1 hG (S.ef ⁻¹' ΩD)
    ∀ i x, P (dirichletG1Operator hG ΩD V J (P A)) i x ∈ G.lie := by
  intro P i x
  let D := S.ef ⁻¹' ΩD
  let d := data[V,J,ΩD]
  let Tπ := DeltaAD S hG (fun _ => True) logM V 1 D (aC_ne S) - dirichletDeltaPi S hG d
  have hPA (j : Fin 4) (z : Fine) : P A j z ∈ G.lie := by
    change (bondsOf D j).indicator (fun y => piProj hG (A j y)) z ∈ G.lie
    by_cases hz : z ∈ bondsOf D j
    · rw [Set.indicator_of_mem hz, RelativeAverage.piProj_self hG (GaugeGroup.lie_subset_lieC (hA j z))]
      exact hA j z
    · rw [Set.indicator_of_notMem hz]
      exact G.zero_mem_lie
  have h₁ (j : Fin 4) (z : Fine) : P (Tπ (P A)) j z ∈ G.lie :=
    retained_landau_first_precision_real hG ΩD V J hV hW hK0 hKD hQ hJ A hA j z
  have h₂ (j : Fin 4) (z : Fine) : P (dirichletDelta2pi hG ΩD V J (P A)) j z ∈ G.lie :=
    retained_landau_delta2pi_mem_lie hG ΩD V J hV.gauge hVc hW hK0 hKD hJ h2 hC2 hH (P A) hPA j z
  have hT : dirichletG1Operator hG ΩD V J = Tπ - dirichletDelta2pi hG ΩD V J := by
    unfold dirichletG1Operator
    change _ = Tπ - _
    dsimp only [Tπ, d, D]
    abel
  rw [hT, LinearMap.sub_apply, map_sub, Pi.sub_apply, Pi.sub_apply]
  rw [sub_eq_add_neg]
  exact hG.add_mem _ (h₁ i x) _ (G.neg_mem_lie (h₂ i x))

end

end CoreLean.WalkLocal
