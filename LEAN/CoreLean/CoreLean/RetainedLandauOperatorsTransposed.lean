import CoreLean.RetainedLandauOperatorsHessian

/-! The physical transposes of the retained gauge-direction identities. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceAverages SequenceOperators SequenceIndex
  ConcretePairing PairConcrete SFBounds CompressedInverse SequenceSymmetry SmallFieldBlocks
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Scalars" => Form0 N (SequenceAverages.N0 S)
local notation "LayerFields" => LBond S → Mat
local notation "logM" => fun W : Matˣ => LogM (W : Mat)
set_option quotPrecheck false in
local notation "data[" V "," J "," ΩD "]" =>
  (⟨fun _ => True, logM, V, J, 1, S.ef ⁻¹' ΩD⟩ : Data S N)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
-- Use the physical scalar and layer pairings on the compressed gauge direction.
private theorem retained_landau_transpose_direction {G : GaugeGroup N} (hG : G.LieInput)
    (ΩD : Set (Tor (ellT S.L S.mT))) (V : Config N (SequenceAverages.N0 S)) (J : Forms)
    (hK0 : UnitG' S hG data[V,J,ΩD]) (hKD : UnitMD S hG data[V,J,ΩD])
    (F : Module.End ℂ Forms)
    (hFsym : ∀ A B : Forms, pairForm1 (aC S) (F A) B = pairForm1 (aC S) A (F B)) :
    let R := RsD S hG (fun _ => True) logM V 1 (S.ef ⁻¹' ΩD)
    let Q := Qseq S (fun _ => True) logM V
    let Qs := QseqStar S (fun _ => True) logM V
    let Ds := retainedLandauDs hG ΩD V
    Q ∘ₗ F ∘ₗ retainedLandauD hG ΩD V ∘ₗ R = 0 →
    R ∘ₗ Ds ∘ₗ F ∘ₗ Qs = 0 ∧
      R ∘ₗ Ds ∘ₗ (F ∘ₗ Qs ∘ₗ retainedLayerInverseL hG ΩD V F) = 0 := by
  intro R Q Qs Ds hQ
  let B₀ := pairForm0 (aC S) (N := N) (n := SequenceAverages.N0 S)
  let B₁ := pairForm1 (aC S) (N := N) (n := SequenceAverages.N0 S)
  let BW := pairLB S N
  have hnd (f g : Scalars) (ht : ∀ k, B₀ k f = B₀ k g) : f = g := by
    apply sub_eq_zero.mp
    apply (pairForm0_nondegenerate (a0_pos S)).2
    intro k
    change B₀ k (f - g) = 0
    rw [LinearMap.map_sub, ht, sub_self]
  have hAdj (A : Forms) (w : LayerFields) : BW (Q A) w = B₁ A (Qs w) := by
    rw [pairLB_symm, ← QseqStar_spec S _ _ V, pairForm1_symm]
  exact LandauGauge.landau_identity_T B₀ B₁ BW hnd
    (retainedLandauD hG ΩD V) Ds (retainedLandauD_transpose hG ΩD V)
    Q Qs hAdj R (RsD_symm S hG data[V,J,ΩD] hK0 hKD) F hFsym hQ
    (retainedLayerInverseL hG ΩD V F)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2100000 in
-- The same raw constraint identity applies to either corrected inverse.
/-- Both sets of gauge identities of the Landau theorem on the
supported fine and retained layer spaces. -/
theorem retainedLandau_gauge_identities {G : GaugeGroup N} (hG : G.LieInput)
    (ΩD : Set (Tor (ellT S.L S.mT))) (V : Config N (SequenceAverages.N0 S)) (J : Forms)
    (hJ : J = current (aC S) hG V)
    (hV : ∀ i x, V i x ∈ G.complexified) (hWide : WideDom S (S.ef ⁻¹' ΩD))
    (hW : ∀ y ∈ detB S.toDomSeq, ∀ x ∈ Blk S.toDomSeq (S.toDomSeq.sc y) y,
      Wf S V y x ∈ G.complexified)
    (hUnit : RetainedPropagatorInvertible hG ΩD V)
    (hn : ∀ l, 4 * hS S + 4 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l)
    (hRM : 2 * S.L ≤ S.R * S.L ^ S.mM)
    (hGood : ∀ c : LBond S, SFCov.QGood1 (hS S) S.mT S.k V c.scale c.1.2.2
      (crd S c.scale c.1.2.1)) :
    let D := S.ef ⁻¹' ΩD
    let d := data[V,J,ΩD]
    let Fπ := dirichletGpi S hG d
    let F₁ := dirichletG1 hG ΩD V J
    IsUnit (ckern (piF1 hG D)
      (DeltaAD S hG (fun _ => True) logM V 1 D (aC_ne S) - dirichletDeltaPi S hG d)) →
    IsUnit (ckern (piF1 hG D) (dirichletG1Operator hG ΩD V J)) →
    RetainedLandauGaugeIdentities hG ΩD V Fπ (dirichletHpi hG ΩD V J) ∧
      RetainedLandauGaugeIdentities hG ΩD V F₁ (dirichletH1 hG ΩD V J) := by
  intro D d Fπ F₁ hπ h₁
  let R := RsD S hG (fun _ => True) logM V 1 D
  let G' := Gp S hG (fun _ => True) logM V 1 D
  let D₁ := retainedLandauD hG ΩD V
  let Q := retainedLandauQ hG ΩD V
  have hK0 : UnitG' S hG d := hUnit.1
  have hKD : UnitMD S hG d := hUnit.2.1
  obtain ⟨hπD, h₁D, hQD⟩ :=
    retained_landau_green_directions hG ΩD V J hJ hV hWide hW hK0 hKD hn hRM hGood hπ h₁
  have hRaw (F : Module.End ℂ Forms) (hD : F ∘ₗ D₁ ∘ₗ R = D₁ ∘ₗ G' ∘ₗ R) :
      Qseq S (fun _ => True) logM V ∘ₗ F ∘ₗ D₁ ∘ₗ R = 0 := by
    refine LinearMap.ext fun f => ?_
    let u := G' (R f)
    have hu : piF0 hG D u = u := (Gp_supp S hG V 1 D _ _ (R f)).1
    have hQu := retained_landau_Qpseq_Gp_RsD_zero hG ΩD V hWide hW hKD f
    have hg := retained_landau_gradient_supported hG ΩD V hV hWide hu hQu
    change Qseq S (fun _ => True) logM V (F (D₁ (R f))) = 0
    have hDir : F (D₁ (R f)) = D₁ u := LinearMap.congr_fun hD f
    rw [hDir, hg]
    exact retained_landau_Qseq_gradient_zero hn hRM V u hGood hQu
  have hComp (F : Module.End ℂ Forms) (hD : F ∘ₗ D₁ ∘ₗ R = D₁ ∘ₗ G' ∘ₗ R) :
      Q ∘ₗ F ∘ₗ D₁ ∘ₗ R = 0 := by
    rw [hD]
    exact hQD
  have hP := retained_landau_transpose_direction hG ΩD V J hK0 hKD Fπ
    (dirichletGpi_symm S hG d hK0 hKD hπ) (hRaw Fπ hπD)
  have hL := retained_landau_transpose_direction hG ΩD V J hK0 hKD F₁
    (fun A B => dirichletG1_symm hG hUnit J A B h₁) (hRaw F₁ h₁D)
  exact ⟨⟨hπD, hP.1, hComp Fπ hπD, hP.2⟩, ⟨h₁D, hL.1, hComp F₁ h₁D, hL.2⟩⟩

end

end CoreLean.WalkLocal
