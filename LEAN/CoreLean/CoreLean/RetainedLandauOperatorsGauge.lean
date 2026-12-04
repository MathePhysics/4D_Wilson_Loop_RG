import CoreLean.RetainedLandauOperatorsStatement
import CoreLean.BlockFormDirichletProjection

/-! Gauge directions of the supported Landau operators. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators
  ConcretePairing PairConcrete BlockFormDirichlet SFBounds CompressedInverse SequenceSymmetry
  SmallFieldBlocks

open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Scalars" => Form0 N (SequenceAverages.N0 S)
local notation "logM" => fun W : Matˣ => LogM (W : Mat)
set_option quotPrecheck false in
local notation "data[" V "," J "," ΩD "]" =>
  (⟨fun _ => True, logM, V, J, 1, S.ef ⁻¹' ΩD⟩ : Data S N)

set_option maxRecDepth 4096 in
/-- The coarse average of a supported gauge potential vanishes on all
determining sites once the transports preserve the Lie algebra. -/
theorem retained_landau_Qpseq_Gp_RsD_zero {G : GaugeGroup N} (hG : G.LieInput)
    (ΩD : Set (Tor (ellT S.L S.mT))) (V : Config N (SequenceAverages.N0 S))
    (hWide : WideDom S (S.ef ⁻¹' ΩD))
    (hW : ∀ y ∈ detB S.toDomSeq, ∀ x ∈ Blk S.toDomSeq (S.toDomSeq.sc y) y,
      Wf S V y x ∈ G.complexified)
    (hKD : UnitMD S hG data[V,(0 : Forms),ΩD]) (f : Scalars) :
    Qpseq S (fun _ => True) logM V
      (Gp S hG (fun _ => True) logM V 1 (S.ef ⁻¹' ΩD)
        (RsD S hG (fun _ => True) logM V 1 (S.ef ⁻¹' ΩD) f)) = 0 := by
  let D := S.ef ⁻¹' ΩD
  let F := Gp S hG (fun _ => True) logM V 1 D
  let R := RsD S hG (fun _ => True) logM V 1 D
  have hFixed : piF0 hG D (F (R f)) = F (R f) := (Gp_supp S hG V 1 D _ _ (R f)).1
  have hQ := scalar_average_retained S hG V D
    (fun x hx => (hWide.hwide x hx).1) hW (F (R f)) hFixed
  have hz : piB S hG D (Qpseq S (fun _ => True) logM V (F (R f))) = 0 :=
    Q_G_Rop (cinv_P (piF0_idem hG D)) (piB_idem S hG D) hKD f
  exact hQ.symm.trans hz

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1600000 in
-- The gauge function unfolds the supported scalar and coarse compressions.
/-- A fine scalar field in the coarse kernel is the gauge potential of
its covariant gradient on the supported domain. -/
theorem retained_landauGaugeFunction_gradient {G : GaugeGroup N} (hG : G.LieInput)
    (ΩD : Set (Tor (ellT S.L S.mT))) (V : Config N (SequenceAverages.N0 S)) (J : Forms)
    (hK0 : UnitG' S hG data[V,J,ΩD]) (u : Scalars)
    (hu : piF0 hG (S.ef ⁻¹' ΩD) u = u) (hQu : Qpseq S (fun _ => True) logM V u = 0) :
    dirichletGaugeFunction S hG data[V,J,ΩD] (D0L (aC S) V u) = u := by
  let D := S.ef ⁻¹' ΩD
  let P := piF0 hG D
  let F := Gp S hG (fun _ => True) logM V 1 D
  let Q := Qpseq S (fun _ => True) logM V
  let Qs := QpseqStar S (fun _ => True) logM V
  let Dp := DeltaP S (fun _ => True) logM V 1
  let a := Ds1L (aC S) V (D0L (aC S) V u)
  have hConst : constraintOp0 S (fun _ => True) logM V 1 u = 0 := by
    simp only [constraintOp0, LinearMap.comp_apply, hQu, map_zero]
  have hΔ : Dp u = a := by
    change a + constraintOp0 S (fun _ => True) logM V 1 u = a
    rw [hConst, add_zero]
  have hFa : F a = u := by
    have hUnit : IsUnit (ckern P Dp) := hK0
    have hInv : F (Dp (P u)) = P u := cinv_T_P (piF0_idem hG D) hUnit u
    have hFixed : P u = u := hu
    rw [hFixed, hΔ] at hInv
    exact hInv
  have hX : Xop (piB S hG D) F Q Qs a = 0 := by
    rw [Xop_apply, hFa]
    simp only [Q, hQu, map_zero]
  change F (P a - Xop (piB S hG D) F Q Qs a) = u
  rw [hX, sub_zero]
  have hFP : F (P a) = F a := cinv_P (piF0_idem hG D) a
  exact hFP.trans hFa

set_option maxRecDepth 4096 in
/-- The coarse kernel vanishes at every fine determining site. -/
theorem retained_landau_coarse_kernel_zero_at_scale_zero
    (V : Config N (SequenceAverages.N0 S)) {u : Scalars}
    (hQ : Qpseq S (fun _ => True) logM V u = 0)
    (x : Fine) (hx : S.toDomSeq.sc x = 0) : u x = 0 := by
  have hdet : x ∈ detB S.toDomSeq := by
    rw [mem_detB_iff_inLat, hx]
    intro i
    exact ⟨(x i).val, by simp⟩
  have h := congrFun hQ (toBP S x hdet)
  rw [Qpseq_scale_zero S _ _ _ _ _ hx] at h
  change u (crd S 0 (S.ef x)) = 0 at h
  have he : crd S 0 (S.ef x) = x := crd_zero_emb S x
  rw [he] at h
  exact h

set_option maxRecDepth 4096 in
/-- A coarse-kernel scalar field on a wide domain has supported gradient.
This permits use of the uncompressed Hessian identities on that direction. -/
theorem retained_landau_gradient_supported {G : GaugeGroup N} (hG : G.LieInput)
    (ΩD : Set (Tor (ellT S.L S.mT))) (V : Config N (SequenceAverages.N0 S))
    (hV : ∀ i x, V i x ∈ G.complexified) (hWide : WideDom S (S.ef ⁻¹' ΩD)) {u : Scalars}
    (hu : piF0 hG (S.ef ⁻¹' ΩD) u = u) (hQ : Qpseq S (fun _ => True) logM V u = 0) :
    retainedLandauD hG ΩD V u = D0L (aC S) V u := by
  let D := S.ef ⁻¹' ΩD
  have hu₀ (x : Fine) (hx : x ∉ D) : u x = 0 := by
    have h := congrFun hu x
    change D.indicator (fun z => piProj hG (u z)) x = u x at h
    simpa only [Set.indicator_of_notMem hx] using h.symm
  have hVal (x : Fine) : u x ∈ G.lieC := by
    by_cases hx : x ∈ D
    · have h := congrFun hu x
      change D.indicator (fun z => piProj hG (u z)) x = u x at h
      rw [Set.indicator_of_mem hx] at h
      rw [← h]
      exact proj_mem hG _
    · rw [hu₀ x hx]
      exact (GaugeGroup.lieCSubmodule hG).zero_mem
  have hNear (x y : Fine) (hx : x ∉ D) (hxy : Blocks.dinf x y ≤ 1) : u y = 0 := by
    apply retained_landau_coarse_kernel_zero_at_scale_zero V hQ y
    by_contra hy
    have h₁ : 1 ≤ S.toDomSeq.sc y := by omega
    have hy₁ : S.ef y ∈ S.Ω 1 :=
      S.mem_toDomSeq_Ω.mp ((S.toDomSeq.mem_iff y 1).2 h₁)
    exact hx (hWide x y hy₁ (hxy.trans (by have := S.three_le_L; omega)))
  change piF1 hG D (D0L (aC S) V (piF0 hG D u)) = D0L (aC S) V u
  rw [hu]
  funext i x
  change (bondsOf D i).indicator (fun y => piProj hG (D0L (aC S) V u i y)) x =
    D0L (aC S) V u i x
  by_cases hx : x ∈ bondsOf D i
  · rw [Set.indicator_of_mem hx, RelativeAverage.piProj_self]
    change (aC S)⁻¹ • (Ad (V i x) (u (x + unit _ i)) - u x) ∈ G.lieC
    exact (GaugeGroup.lieCSubmodule hG).smul_mem _
      ((GaugeGroup.lieCSubmodule hG).sub_mem
        (GaugeGroup.Ad_mem_lieC hG (hV i x) (hVal _)) (hVal _))
  · rw [Set.indicator_of_notMem hx]
    have hd : Blocks.dinf (x + unit _ i) x ≤ 1 := SFBounds.dinf_add_unit' S x i
    have hz : u x = 0 ∧ u (x + unit _ i) = 0 := by
      by_cases hy : x ∈ D
      · have hy' : x + unit _ i ∉ D := fun ht => hx ⟨hy, ht⟩
        exact ⟨hNear _ _ hy' hd, hu₀ _ hy'⟩
      · exact ⟨hu₀ _ hy, hNear _ _ hy (by simpa only [Blocks.dinf_comm] using hd)⟩
    change 0 = (aC S)⁻¹ • (Ad (V i x) (u (x + unit _ i)) - u x)
    simp [hz.1, hz.2, Ad]

set_option maxRecDepth 4096 in
/-- In the physical pairing the compressed divergence is the transpose
of the compressed gradient. -/
theorem retainedLandauD_transpose {G : GaugeGroup N} (hG : G.LieInput)
    (ΩD : Set (Tor (ellT S.L S.mT))) (V : Config N (SequenceAverages.N0 S))
    (f : Scalars) (A : Forms) :
    pairForm1 (aC S) (retainedLandauD hG ΩD V f) A =
      pairForm0 (aC S) f (retainedLandauDs hG ΩD V A) := by
  let D := S.ef ⁻¹' ΩD
  change pairForm1 (aC S) (piF1 hG D (D0L (aC S) V (piF0 hG D f))) A =
    pairForm0 (aC S) f (piF0 hG D (Ds1L (aC S) V (piF1 hG D A)))
  rw [CriticalSequence.piF1_symm hG D, D0L_transpose, SequenceSymmetry.piF0_symm hG D]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2200000 in
-- Keep the raw differences on the supported gauge direction until compressing the inverse.
/-- The supported gauge kernel equation implies the two Green identities.
The remaining geometric and action inputs are respectively the vanishing
of the vector average on a coarse-kernel gradient and the Hessian Ward identity. -/
theorem retained_landau_green_directions_of_ward {G : GaugeGroup N} (hG : G.LieInput)
    (ΩD : Set (Tor (ellT S.L S.mT))) (V : Config N (SequenceAverages.N0 S)) (J : Forms)
    (hV : ∀ i x, V i x ∈ G.complexified) (hWide : WideDom S (S.ef ⁻¹' ΩD))
    (hW : ∀ y ∈ detB S.toDomSeq, ∀ x ∈ Blk S.toDomSeq (S.toDomSeq.sc y) y,
      Wf S V y x ∈ G.complexified)
    (hK0 : UnitG' S hG data[V,J,ΩD]) (hKD : UnitMD S hG data[V,J,ΩD])
    (hVectorAvg : ∀ u : Scalars, piF0 hG (S.ef ⁻¹' ΩD) u = u →
      Qpseq S (fun _ => True) logM V u = 0 →
      Qseq S (fun _ => True) logM V (D0L (aC S) V u) = 0)
    (hWard : ∀ u : Scalars, piF0 hG (S.ef ⁻¹' ΩD) u = u →
      Qpseq S (fun _ => True) logM V u = 0 →
      piF1 hG (S.ef ⁻¹' ΩD)
        ((hessLin (aC S) hG (aC_ne S) V - dirichletDeltaPi S hG data[V,J,ΩD])
          (D0L (aC S) V u)) = 0) :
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
  intro D R G' D₁ Q Fπ F₁ Tπ hKπ hK₁
  let P₀ := piF0 hG D
  let P₁ := piF1 hG D
  let d := data[V,J,ΩD]
  let Δ := hessLin (aC S) hG (aC_ne S) V
  let Dg := D0L (aC S) V
  let Ds := Ds1L (aC S) V
  let Cπ := dirichletDeltaPi S hG d
  let C₂ := dirichletDelta2pi hG ΩD V J
  let Dp := DeltaP S (fun _ => True) logM V 1
  have hF₀ (f : Scalars) := Gp_supp S hG V 1 D (fun _ => True) logM f
  have hR₀ (f : Scalars) : P₀ (R f) = R f ∧ R (P₀ f) = R f := by
    let C := Xop (piB S hG D) G' (Qpseq S (fun _ => True) logM V)
      (QpseqStar S (fun _ => True) logM V)
    have hXC (g : Scalars) : P₀ (C g) = C g := (hF₀ _).1
    have hCX (g : Scalars) : C (P₀ g) = C g := by
      have hg : G' (P₀ g) = G' g := (hF₀ g).2
      unfold C
      rw [Xop_apply, Xop_apply, hg]
    constructor
    · change P₀ (P₀ f - C f) = P₀ f - C f
      rw [map_sub, piF0_idem, hXC]
    · change P₀ (P₀ f) - C (P₀ f) = P₀ f - C f
      rw [piF0_idem, hCX]
  have hDirections (f : Scalars) :
      Fπ (D₁ (R f)) = D₁ (G' (R f)) ∧ F₁ (D₁ (R f)) = D₁ (G' (R f)) ∧
        Q (D₁ (G' (R f))) = 0 := by
    let u := G' (R f)
    let A := Dg u
    have hu : P₀ u = u := (hF₀ _).1
    have hQu : Qpseq S (fun _ => True) logM V u = 0 :=
      retained_landau_Qpseq_Gp_RsD_zero hG ΩD V hWide hW hKD f
    have hA : D₁ u = A := retained_landau_gradient_supported hG ΩD V hV hWide hu hQu
    have hAfix : piF1 hG (S.ef ⁻¹' ΩD) A = A := by
      rw [← hA]
      exact piF1_idem hG D _
    have hQA : Qseq S (fun _ => True) logM V A = 0 := hVectorAvg u hu hQu
    have hC₀ : constraintOp0 S (fun _ => True) logM V 1 u = 0 := by
      simp only [constraintOp0, LinearMap.comp_apply, hQu, map_zero]
    have hLap : Dp u = Ds A := by
      change Ds A + constraintOp0 S (fun _ => True) logM V 1 u = _
      rw [hC₀, add_zero]
    have hΔP : P₀ (Dp u) = P₀ (R f) := P_T_cinv (piF0_idem hG D) hK0 (R f)
    have hRlap : R (Ds A) = R f := by
      rw [← (hR₀ (Ds A)).2, ← hLap, hΔP, (hR₀ f).1]
      exact dirichlet_Rs_idem S hG d hKD f
    have hPcal : dirichletPcal hG d A = 0 := by
      have hl : dirichletGaugeFunction S hG d A = u :=
        retained_landauGaugeFunction_gradient hG ΩD V J hK0 u hu hQu
      change A - Dg (dirichletGaugeFunction S hG d A) = 0
      rw [hl, sub_self]
    have hC₂ : C₂ A = 0 := by
      change dirichletPcalT hG d (dirichletDelta2 hG ΩD V J (dirichletPcal hG d A)) = 0
      rw [hPcal, map_zero, map_zero]
    have hC₁ : constraintOp S (fun _ => True) logM V 1 A = 0 := by
      simp only [constraintOp, LinearMap.comp_apply, hQA, map_zero]
    have hProjWard : P₁ ((Δ - Cπ) A) = 0 := hWard u hu hQu
    have hTπ : P₁ (Tπ A) = D₁ (R f) := by
      change P₁ (Δ A + Dg (R (Ds A)) + constraintOp S (fun _ => True) logM V 1 A - Cπ A) = _
      rw [hC₁, add_zero, hRlap, show Δ A + Dg (R f) - Cπ A = (Δ - Cπ) A + Dg (R f) by
        rw [LinearMap.sub_apply]; abel, map_add, hProjWard, zero_add]
      change P₁ (Dg (R f)) = P₁ (Dg (P₀ (R f)))
      rw [(hR₀ f).1]
    have hT₁ : P₁ (dirichletG1Operator hG ΩD V J A) = D₁ (R f) := by
      change P₁ (DeltaAD S hG (fun _ => True) logM V 1 D (aC_ne S) A - (Cπ + C₂) A) = _
      rw [LinearMap.add_apply, hC₂, add_zero]
      exact hTπ
    have hLeft (T : Module.End ℂ Forms) (hK : IsUnit (ckern P₁ T))
        (hT : P₁ (T A) = D₁ (R f)) : cinv P₁ T (D₁ (R f)) = A := by
      rw [← hT, cinv_P (piF1_idem hG D), ← hAfix, cinv_T_P (piF1_idem hG D) hK, hAfix]
    refine ⟨(hLeft Tπ hKπ hTπ).trans hA.symm,
      (hLeft (dirichletG1Operator hG ΩD V J) hK₁ hT₁).trans hA.symm, ?_⟩
    rw [hA]
    simp only [Q, retainedLandauQ, LinearMap.comp_apply, hAfix, hQA, map_zero]
  exact ⟨LinearMap.ext fun f => (hDirections f).1,
    LinearMap.ext fun f => (hDirections f).2.1, LinearMap.ext fun f => (hDirections f).2.2⟩

end

end CoreLean.WalkLocal
