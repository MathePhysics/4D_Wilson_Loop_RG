import CoreLean.RetainedLandauOperatorsAverage
import CoreLean.RetainedLandauOperatorsWardCoefficients
import CoreLean.VertexAlgebra

/-! The retained Hessian gauge identity at the actual current. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceAverages SequenceOperators SequenceIndex
  ConcretePairing PairConcrete SFBounds CompressedInverse SequenceSymmetry
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N n : ℕ} [NeZero N] [NeZero n] {S : SeqDom}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Scalars" => Form0 N (SequenceAverages.N0 S)
local notation "logM" => fun W : Matˣ => LogM (W : Mat)
set_option quotPrecheck false in
local notation "data[" V "," J "," ΩD "]" =>
  (⟨fun _ => True, logM, V, J, 1, S.ef ⁻¹' ΩD⟩ : Data S N)

lemma retained_gauge_defect_bracket (a : ℂ) (V : Config N n) (u l : Form0 N n) :
    defect1 V l (D0L a V u) + defect3 a V l u + defect3 a V u l =
      D0L a V (fun x => Complex.I • brk (l x) (u x)) := by
  funext i x
  let U := V i x
  let L := Ad U (l (x + unit n i))
  let M := Ad U (u (x + unit n i))
  have hAd : Ad U (Complex.I • brk (l (x + unit n i)) (u (x + unit n i))) =
      Complex.I • brk L M := by
    rw [Ad_smul, Ad_brk]
  change (Complex.I • brk (l x) (a⁻¹ • (M - u x)) -
      Complex.I • brk (a⁻¹ • (M - u x)) L) +
      -(Complex.I • brk (l x) (a⁻¹ • (M - u x))) +
      -(Complex.I • brk (u x) (a⁻¹ • (L - l x))) =
      a⁻¹ • (Ad U (Complex.I • brk (l (x + unit n i)) (u (x + unit n i))) -
        Complex.I • brk (l x) (u x))
  have h : brk (u x) L = -brk L (u x) := by unfold brk; abel
  have h' : brk (u x) (l x) = -brk (l x) (u x) := by unfold brk; abel
  have h'' : brk M L = -brk L M := by unfold brk; abel
  simp only [hAd, brk_smul_left, brk_smul_right, brk_sub_left, brk_sub_right, h, h', h'']
  module

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2300000 in
-- Use the Ward identities against compressed probes in the physical pairing.
/-- The Hessian minus the first Landau correction kills each gradient
of a supported scalar field in the coarse kernel. -/
theorem retained_landau_hessian_gauge_current {G : GaugeGroup N} (hG : G.LieInput)
    (ΩD : Set (Tor (ellT S.L S.mT))) (V : Config N (SequenceAverages.N0 S))
    (hV : ∀ i x, V i x ∈ G.complexified)
    (hK0 : UnitG' S hG data[V,current (aC S) hG V,ΩD])
    (u : Scalars) (hu : piF0 hG (S.ef ⁻¹' ΩD) u = u)
    (hQu : Qpseq S (fun _ => True) logM V u = 0) :
    piF1 hG (S.ef ⁻¹' ΩD)
      ((hessLin (aC S) hG (aC_ne S) V -
          dirichletDeltaPi S hG data[V,current (aC S) hG V,ΩD]) (D0L (aC S) V u)) = 0 := by
  let a := aC S
  let J := current a hG V
  let d := data[V,J,ΩD]
  let D := S.ef ⁻¹' ΩD
  let P := piF1 hG D
  let Δ := hessLin a hG (aC_ne S) V
  let C := dirichletDeltaPi S hG d
  let X := D0L a V u
  let B := pairForm1 a (N := N) (n := SequenceAverages.N0 S)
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
  have hΛX : dirichletGaugeFunction S hG d X = u :=
    retained_landauGaugeFunction_gradient hG ΩD V J hK0 u hu hQu
  have hH (A : Forms) (hA : ∀ i x, A i x ∈ G.lieC) :
      B A (Δ X) = (2 : ℂ)⁻¹ * B (defect1 V u A) J := by
    simpa only [B, pairForm1_apply] using (retainedLandauPhysicalWard a hG (aC_ne S) V hV u hU A hA).2
  have hC (A : Forms) (hA : ∀ i x, A i x ∈ G.lieC) :
      B (C X) A = (2 : ℂ)⁻¹ * B (defect1 V u A) J := by
    let l := dirichletGaugeFunction S hG d A
    have hl₀ : piF0 hG D l = l :=
      (Gp_supp S hG V 1 D _ _ (RsD S hG d.inN d.log V 1 D (Ds1L a V A))).1
    have hL (y : Fine) : l y ∈ G.lieC := by
      have h := congrFun hl₀ y
      change D.indicator (fun z => piProj hG (l z)) y = l y at h
      by_cases hy : y ∈ D
      · rw [Set.indicator_of_mem hy] at h
        rw [← h]
        exact proj_mem hG _
      · rw [Set.indicator_of_notMem hy] at h
        rw [← h]
        exact (GaugeGroup.lieCSubmodule hG).zero_mem
    let f : Scalars := fun x => Complex.I • brk (l x) (u x)
    have hf (y : Fine) : f y ∈ G.lieC := (GaugeGroup.lieCSubmodule hG).smul_mem _
      (GaugeGroup.commutator_mem_lieC hG (hL y) (hU y))
    have hzero : B (D0L a V f) J = 0 := by
      simpa only [B, pairForm1_apply] using (retainedLandauPhysicalWard a hG (aC_ne S) V hV f hf A hA).1
    change pairForm1 a (deltaPiFor S d (dirichletGaugeFunction S hG d) X) A = _
    rw [deltaPiFor, symOp_spec]
    change (2 : ℂ)⁻¹ * (B (defect1 V (dirichletGaugeFunction S hG d X) A +
        defect3 a V (dirichletGaugeFunction S hG d X) l) J +
      B (defect1 V l X + defect3 a V l (dirichletGaugeFunction S hG d X)) J) = _
    have hAdd (A₁ A₂ : Forms) : B (A₁ + A₂) J = B A₁ J + B A₂ J := (B.flip J).map_add A₁ A₂
    rw [hΛX, ← hAdd]
    have hs : defect1 V u A + defect3 a V u l + (defect1 V l X + defect3 a V l u) =
        defect1 V u A + D0L a V f := by
      rw [← retained_gauge_defect_bracket a V u l]
      abel
    rw [hs, hAdd, hzero, add_zero]
  change P ((Δ - C) X) = 0
  apply (pairForm1_nondegenerate (a0_pos S)).1
  intro W
  change B (P ((Δ - C) X)) W = 0
  rw [CriticalSequence.piF1_symm hG D, LinearMap.sub_apply, map_sub, LinearMap.sub_apply]
  have hW : ∀ i x, (P W) i x ∈ G.lieC := QLieC.piF1_mem hG D W
  rw [pairForm1_symm a (Δ X) (P W), hH (P W) hW, hC (P W) hW, sub_self]

set_option maxRecDepth 4096 in
/-- Both corrected Green operators reproduce the retained gauge
direction at the current of the configuration. -/
theorem retained_landau_green_directions {G : GaugeGroup N} (hG : G.LieInput)
    (ΩD : Set (Tor (ellT S.L S.mT))) (V : Config N (SequenceAverages.N0 S)) (J : Forms)
    (hJ : J = current (aC S) hG V)
    (hV : ∀ i x, V i x ∈ G.complexified) (hWide : WideDom S (S.ef ⁻¹' ΩD))
    (hW : ∀ y ∈ SmallFieldBlocks.detB S.toDomSeq,
      ∀ x ∈ SmallFieldBlocks.Blk S.toDomSeq (S.toDomSeq.sc y) y, Wf S V y x ∈ G.complexified)
    (hK0 : UnitG' S hG data[V,J,ΩD]) (hKD : UnitMD S hG data[V,J,ΩD])
    (hn : ∀ l, 4 * hS S + 4 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l)
    (hRM : 2 * S.L ≤ S.R * S.L ^ S.mM)
    (hGood : ∀ c : LBond S, SFCov.QGood1 (hS S) S.mT S.k V c.scale c.1.2.2
      (crd S c.scale c.1.2.1)) :
    let D := S.ef ⁻¹' ΩD
    let R := RsD S hG (fun _ => True) logM V 1 D
    let G' := Gp S hG (fun _ => True) logM V 1 D
    let D₁ := retainedLandauD hG ΩD V
    let Q := retainedLandauQ hG ΩD V
    let Fπ := dirichletGpi S hG data[V,J,ΩD]
    let F₁ := dirichletG1 hG ΩD V J
    let Tπ := DeltaAD S hG (fun _ => True) logM V 1 D (aC_ne S) - dirichletDeltaPi S hG data[V,J,ΩD]
    IsUnit (ckern (piF1 hG D) Tπ) →
    IsUnit (ckern (piF1 hG D) (dirichletG1Operator hG ΩD V J)) →
    Fπ ∘ₗ D₁ ∘ₗ R = D₁ ∘ₗ G' ∘ₗ R ∧
    F₁ ∘ₗ D₁ ∘ₗ R = D₁ ∘ₗ G' ∘ₗ R ∧ Q ∘ₗ D₁ ∘ₗ G' ∘ₗ R = 0 := by
  subst J
  exact retained_landau_green_directions_of_ward hG ΩD V (current (aC S) hG V)
    hV hWide hW hK0 hKD
    (fun u _ hu => retained_landau_Qseq_gradient_zero hn hRM V u hGood hu)
    (retained_landau_hessian_gauge_current hG ΩD V hV hK0)


end

end CoreLean.WalkLocal
