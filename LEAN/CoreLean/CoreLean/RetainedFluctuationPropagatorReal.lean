import CoreLean.RetainedFluctuationPropagatorGauge

/-! The real range and precision of the retained covariance. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators
  ConcretePairing BlockFormDirichlet BlockFormDirichlet.LayerBump SFBounds PairConcrete CompressedInverse
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Scalars" => Form0 N (SequenceAverages.N0 S)
local notation "logM" => fun W : Matˣ => LogM (W : Mat)
local notation "rawQ[" V "]" => Qseq S (fun _ => True) logM V

/-- The precision of the corrected supported fine Green inverse. -/
def retainedFluctuationFinePrecision {G : GaugeGroup N} (hG : G.LieInput)
    (ΩD : Set (Tor (ellT S.L S.mT))) (V : Config N (SequenceAverages.N0 S)) (J : Forms) :
    Module.End ℂ Forms :=
  let P := piF1 hG (S.ef ⁻¹' ΩD)
  P ∘ₗ dirichletG1Operator hG ΩD V J ∘ₗ P

set_option maxRecDepth 4096 in
/-- The inverse relation in both orders, with identity on supported fields. -/
theorem retainedFluctuationFinePrecision_green {G : GaugeGroup N} (hG : G.LieInput)
    (ΩD : Set (Tor (ellT S.L S.mT))) (V : Config N (SequenceAverages.N0 S)) (J : Forms)
    (hFine : IsUnit (ckern (piF1 hG (S.ef ⁻¹' ΩD)) (dirichletG1Operator hG ΩD V J)))
    (A : Forms) :
    let T := retainedFluctuationFinePrecision hG ΩD V J
    let F := dirichletG1 hG ΩD V J
    let P := piF1 hG (S.ef ⁻¹' ΩD)
    T (F A) = P A ∧ F (T A) = P A := by
  intro T F P
  let Δ := dirichletG1Operator hG ΩD V J
  have hP := piF1_idem hG (S.ef ⁻¹' ΩD)
  have hPF : P (F A) = F A := P_cinv (T := Δ) hP A
  have hFP (B : Forms) : F (P B) = F B := cinv_P (T := Δ) hP B
  refine ⟨?_, ?_⟩
  · change P (Δ (P (F A))) = P A
    rw [hPF]
    exact P_T_cinv hP hFine A
  · change F (P (Δ (P A))) = P A
    rw [hFP]
    exact cinv_T_P hP hFine A

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2200000 in
-- The imaginary part of a supported inverse solution has zero image under the real precision.
/-- A real-preserving supported precision has a real-preserving Green inverse. -/
theorem retainedFluctuation_cinv_mem_real {G : GaugeGroup N} (hG : G.LieInput)
    (ΩD : Set (Tor (ellT S.L S.mT))) (V : Config N (SequenceAverages.N0 S))
    (Δ : Module.End ℂ Forms) (hFine : IsUnit (ckern (piF1 hG (S.ef ⁻¹' ΩD)) Δ)) :
    let X := retainedRealForms hG ΩD
    let P := piF1 hG (S.ef ⁻¹' ΩD)
    let T := P ∘ₗ Δ ∘ₗ P
    let F := cinv P Δ
    (∀A ∈ X, T A ∈ X) → ∀ A ∈ X, F A ∈ X := by
  intro X P T F hTX A hA
  let d : Data S N := ⟨fun _ => True, logM, V, 0, 1, S.ef ⁻¹' ΩD⟩
  have hPA : P A = A := hA.1
  have hP := piF1_idem hG (S.ef ⁻¹' ΩD)
  have hPF : P (F A) = F A := P_cinv (T := Δ) hP A
  obtain ⟨u, v, hu, hv, huR, hvR, hF⟩ := fixed_real_decomposition S hG d (F A) hPF
  have hTu := (hTX u ⟨hu, huR⟩).2
  have hTv := (hTX v ⟨hv, hvR⟩).2
  have hEq : T u + Complex.I • T v = A := by
    have hInv : T (F A) = P A := by
      change P (Δ (P (F A))) = P A
      rw [hPF]
      exact P_T_cinv hP hFine A
    rwa [hPA, hF, map_add, map_smul] at hInv
  have hTv0 : T v = 0 := by
    funext i x
    have hR : A i x - T u i x ∈ G.lie := hG.add_mem _ (hA.2 i x) _ (G.neg_mem_lie (hTu i x))
    have heq := congrFun (congrFun hEq i) x
    have hIv : A i x - T u i x = Complex.I • T v i x := by
      change T u i x + Complex.I • T v i x = A i x at heq
      rw [← heq]; abel
    have hz := G.lie_inter_I_lie hR (hTv i x) hIv
    rw [hIv] at hz
    exact (smul_eq_zero.mp hz).resolve_left Complex.I_ne_zero
  have hv0 : v = 0 := by
    have hInv : F (T v) = P v := by
      change F (P (Δ (P v))) = P v
      have hFP : F (P (Δ (P v))) = F (Δ (P v)) := cinv_P (T := Δ) hP _
      rw [hFP]
      exact cinv_T_P hP hFine v
    rwa [hTv0, map_zero, hv, eq_comm] at hInv
  refine ⟨hPF, ?_⟩
  rw [hF, hv0, smul_zero, add_zero]
  exact huR

set_option maxRecDepth 4096 in
/-- The corrected covariance's fine Green factor preserves real
supported forms when its precision does. -/
theorem retainedFluctuation_green_mem_real {G : GaugeGroup N} (hG : G.LieInput)
    (ΩD : Set (Tor (ellT S.L S.mT))) (V : Config N (SequenceAverages.N0 S)) (J : Forms)
    (hFine : IsUnit (ckern (piF1 hG (S.ef ⁻¹' ΩD)) (dirichletG1Operator hG ΩD V J))) :
    let X := retainedRealForms hG ΩD
    let T := retainedFluctuationFinePrecision hG ΩD V J
    let F := dirichletG1 hG ΩD V J
    (∀A ∈ X, T A ∈ X) → ∀ A ∈ X, F A ∈ X :=
  retainedFluctuation_cinv_mem_real hG ΩD V (dirichletG1Operator hG ΩD V J) hFine

set_option maxRecDepth 4096 in
/-- Symmetry transfers from the Green inverse to its supported precision. -/
theorem retainedFluctuationFinePrecision_symm {G : GaugeGroup N} (hG : G.LieInput)
    (ΩD : Set (Tor (ellT S.L S.mT))) (V : Config N (SequenceAverages.N0 S)) (J : Forms)
    (hUnits : RetainedPropagatorInvertible hG ΩD V)
    (hFine : IsUnit (ckern (piF1 hG (S.ef ⁻¹' ΩD)) (dirichletG1Operator hG ΩD V J)))
    (A A' : Forms) :
    let T := retainedFluctuationFinePrecision hG ΩD V J
    pairForm1 (aC S) (T A) A' = pairForm1 (aC S) A (T A') := by
  intro T
  let P := piF1 hG (S.ef ⁻¹' ΩD)
  let F := dirichletG1 hG ΩD V J
  have hPT (X : Forms) : P (T X) = T X := piF1_idem hG (S.ef ⁻¹' ΩD) _
  have hInv (X : Forms) : F (T X) = P X := (retainedFluctuationFinePrecision_green hG ΩD V J hFine X).2
  calc
    _ = pairForm1 (aC S) (P (T A)) A' := by rw [hPT]
    _ = pairForm1 (aC S) (T A) (P A') := CriticalSequence.piF1_symm hG _ _ _ _
    _ = pairForm1 (aC S) (T A) (F (T A')) := by rw [hInv]
    _ = pairForm1 (aC S) (F (T A)) (T A') := (dirichletG1_symm hG hUnits J _ _ hFine).symm
    _ = pairForm1 (aC S) (P A) (T A') := by rw [hInv]
    _ = _ := by rw [CriticalSequence.piF1_symm, hPT]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2100000 in
-- Drop the two constraint terms before invoking the physical compression.
/-- On constrained supported fields the physical precision in the
Gaussian density is the fine inverse precision in the physical pairing. -/
theorem retainedFluctuation_precision_pair_of_constraints {G : GaugeGroup N} (hG : G.LieInput)
    (ΩD : Set (Tor (ellT S.L S.mT))) (V : Config N (SequenceAverages.N0 S)) (J A B : Forms)
    (hA : piF1 hG (S.ef ⁻¹' ΩD) A = A) (hB : piF1 hG (S.ef ⁻¹' ΩD) B = B)
    (hQ : rawQ[V] B = 0)
    (hR : RsD S hG (fun _ => True) logM V 1 (S.ef ⁻¹' ΩD) (Ds1L (aC S) V B) = 0) :
    pairForm1 (aC S) A (retainedFluctuationPrecision hG ΩD V J B) =
      pairForm1 (aC S) A (retainedFluctuationFinePrecision hG ΩD V J B) := by
  have hT : retainedFluctuationPrecision hG ΩD V J B = dirichletG1Operator hG ΩD V J B := by
    simp only [retainedFluctuationPrecision, dirichletG1Operator, DeltaAD, constraintOp, aC,
      LinearMap.sub_apply, LinearMap.add_apply, LinearMap.comp_apply, hR, hQ, map_zero, add_zero]
    abel
  simp only [retainedFluctuationFinePrecision, LinearMap.comp_apply, hB, hT]
  rw [← CriticalSequence.piF1_symm, hA]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2100000 in
-- Off the retained set only the fine-scale rows can occur.
/-- The full vector average vanishes when its retained compression does
and the field is supported and the retained rows are Lie-valued. -/
theorem retainedFluctuation_rawQ_zero {G : GaugeGroup N} (hG : G.LieInput)
    (ΩD : Set (Tor (ellT S.L S.mT))) (V : Config N (SequenceAverages.N0 S)) (A : Forms)
    (hRM : 2 * S.L ≤ S.R * S.L ^ S.mM)
    (hMargin : ∀ y ∈ S.Ω 1, ∀ x, dist x y ≤ 2 * sp S.L S.k 1 → x ∈ ΩD)
    (hA : piF1 hG (S.ef ⁻¹' ΩD) A = A)
    (hLie : ∀ c ∈ retainedLayerBonds S ΩD, rawQ[V] A c ∈ G.lieC)
    (hQ : retainedFluctuationQ hG ΩD V A = 0) : rawQ[V] A = 0 := by
  classical
  funext c
  by_cases hc : c ∈ retainedLayerBonds S ΩD
  · have h := congrFun hQ c
    simp only [retainedFluctuationQ, retainedLayerExtendL, retainedLayerRestrictL,
      LinearMap.comp_apply, LinearMap.pi_apply, dite_eq_left hc, LinearMap.proj_apply,
      piFun, LinearMap.coe_mk, AddHom.coe_mk, hA, Pi.zero_apply] at h
    rwa [RelativeAverage.piProj_self hG (hLie c hc)] at h
  · have hsc : c.scale = 0 := Nat.eq_zero_of_not_pos
      (fun hp => hc (retained_of_scale_pos S ΩD hRM hMargin c hp))
    let x := crd S 0 c.1.2.1
    let i := c.1.2.2
    have hx : S.ef x = c.1.2.1 := ef_crd0 S (T_zero_of_mem S c.property.2.1)
    have hxb : x ∉ bondsOf (S.ef ⁻¹' ΩD) i := by
      intro h
      have h0 : S.ef x ∈ ΩD := h.1
      have h1 : S.ef (x + unit _ i) ∈ ΩD := h.2
      rw [hx] at h0
      rw [ef_add_unit, hx, ← hsc] at h1
      exact hc ⟨h0, h1⟩
    rw [Qseq_scale_zero S _ _ _ _ c hsc]
    change A i x = 0
    have hv := congrFun (congrFun hA i) x
    change (bondsOf (S.ef ⁻¹' ΩD) i).indicator (fun z => piProj hG (A i z)) x = A i x at hv
    rw [Set.indicator_of_notMem hxb] at hv
    exact hv.symm

set_option maxRecDepth 4096 in
/-- The scalar remainder absorbs its input compression. -/
theorem retainedFluctuation_RsD_piF0 {G : GaugeGroup N} (hG : G.LieInput)
    (ΩD : Set (Tor (ellT S.L S.mT))) (V : Config N (SequenceAverages.N0 S)) (f : Scalars) :
    let R := RsD S hG (fun _ => True) logM V 1 (S.ef ⁻¹' ΩD)
    R (piF0 hG (S.ef ⁻¹' ΩD) f) = R f := by
  intro R
  let dom := S.ef ⁻¹' ΩD
  let P := piF0 hG dom
  let F := Gp S hG (fun _ => True) logM V 1 dom
  let Q := Qpseq S (fun _ => True) logM V
  let Qs := QpseqStar S (fun _ => True) logM V
  have hFP : F (P f) = F f := cinv_P (piF0_idem hG dom) f
  change P (P f) - Xop (piB S hG dom) F Q Qs (P f) = P f - Xop (piB S hG dom) F Q Qs f
  rw [piF0_idem, Xop_apply, Xop_apply, hFP]

set_option maxRecDepth 4096 in
/-- The constrained physical pairing, expressed using the real retained
fluctuation space instead of the two constraints on ambient forms. -/
theorem retainedFluctuation_precision_pair_real {G : GaugeGroup N} (hG : G.LieInput)
    (ΩD : Set (Tor (ellT S.L S.mT))) (V : Config N (SequenceAverages.N0 S)) (J : Forms)
    (hRM : 2 * S.L ≤ S.R * S.L ^ S.mM)
    (hMargin : ∀ y ∈ S.Ω 1, ∀ x, dist x y ≤ 2 * sp S.L S.k 1 → x ∈ ΩD)
    (hLie : ∀ A ∈ retainedRealForms hG ΩD, ∀ c ∈ retainedLayerBonds S ΩD, rawQ[V] A c ∈ G.lieC)
    (A B : retainedRealFluctuations hG ΩD V) :
    pairForm1 (aC S) A.1 (retainedFluctuationPrecision hG ΩD V J B.1) =
      pairForm1 (aC S) A.1 (retainedFluctuationFinePrecision hG ΩD V J B.1) := by
  have hPA : piF1 hG (S.ef ⁻¹' ΩD) A.1 = A.1 := A.2.1.1.1
  have hPB : piF1 hG (S.ef ⁻¹' ΩD) B.1 = B.1 := B.2.1.1.1
  have hQ : retainedFluctuationQ hG ΩD V B.1 = 0 := B.2.1.2
  let R := RsD S hG (fun _ => True) logM V 1 (S.ef ⁻¹' ΩD)
  have hR : R (retainedFluctuationDs hG ΩD V B.1) = 0 := B.2.2
  have hR' : R (Ds1L (aC S) V B.1) = 0 := by
    change R (piF0 hG (S.ef ⁻¹' ΩD) (Ds1L (aC S) V (piF1 hG (S.ef ⁻¹' ΩD) B.1))) = 0 at hR
    rwa [hPB, retainedFluctuation_RsD_piF0 hG ΩD V] at hR
  exact retainedFluctuation_precision_pair_of_constraints hG ΩD V J A.1 B.1 hPA hPB
    (retainedFluctuation_rawQ_zero hG ΩD V B.1 hRM hMargin hPB (hLie B.1 B.2.1.1) hQ) hR'

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
-- Use the retained inverse equivalence between the two real supported spaces.
/-- The real covariance has the constrained range. Its quadratic form
and source term agree with those of the precision inner product on that
range. -/
theorem retainedFluctuation_real_range_and_form {G : GaugeGroup N} (hG : G.LieInput)
    (ΩD : Set (Tor (ellT S.L S.mT))) (V : Config N (SequenceAverages.N0 S)) (J : Forms)
    (hFine : IsUnit (ckern (piF1 hG (S.ef ⁻¹' ΩD)) (dirichletG1Operator hG ΩD V J))) :
    let X := retainedRealForms hG ΩD
    let Z := retainedRealFluctuations hG ΩD V
    let P := retainedFluctuationProjection hG ΩD V J
    let C := retainedFluctuationCovariance hG ΩD V J
    let F := dirichletG1 hG ΩD V J
    let T := retainedFluctuationFinePrecision hG ΩD V J
    let B := pairForm1 (aC S) (N := N) (n := SequenceAverages.N0 S)
    let Pt := transpose B B (pairForm1_nondegenerate (a0_pos S)) P
    (∀ A ∈ X, F A ∈ X) → (∀ A ∈ X, T A ∈ X) → (∀ A ∈ X, P A ∈ Z) →
    (∀ A ∈ Z, P A = A) → C = P ∘ₗ F → C = F ∘ₗ Pt →
    (∀ A ∈ X, A ≠ 0 → 0 < (B A (T A)).re) →
    Set.range (fun A : X => C A.1) = (Z : Set Forms) ∧
    ∀ A ∈ X, C A ∈ Z ∧ 0 ≤ (B A (C A)).re ∧ B (C A) (T (C A)) = B A (C A) ∧
      ∀ x ∈ Z, B x (T (C A)) = B x A := by
  intro X Z P C F T B Pt hFX hTX hPZ hFix hCF hFCt hPos
  let P₁ := piF1 hG (S.ef ⁻¹' ΩD)
  have hZX {A : Forms} (hA : A ∈ Z) : A ∈ X := hA.1.1
  have hPX {A : Forms} (hA : A ∈ X) : P₁ A = A := hA.1
  have hCZ (A : Forms) (hA : A ∈ X) : C A ∈ Z := by
    rw [hCF, LinearMap.comp_apply]
    exact hPZ _ (hFX A hA)
  constructor
  · apply Set.Subset.antisymm
    · rintro _ ⟨A, rfl⟩
      exact hCZ _ A.2
    · intro A hA
      refine ⟨⟨T A, hTX A (hZX hA)⟩, ?_⟩
      have hInv : F (T A) = P₁ A := (retainedFluctuationFinePrecision_green hG ΩD V J hFine A).2
      change C (T A) = A
      rw [hCF, LinearMap.comp_apply, hInv, hPX (hZX hA), hFix _ hA]
  · intro A hA
    have hCA := hCZ A hA
    have hSource (x : Forms) (hx : x ∈ Z) : B x (T (C A)) = B x A := by
      have hInv : T (F (Pt A)) = P₁ (Pt A) :=
        (retainedFluctuationFinePrecision_green hG ΩD V J hFine (Pt A)).1
      calc
        _ = B x (T (F (Pt A))) := by rw [hFCt]; rfl
        _ = B x (P₁ (Pt A)) := by rw [hInv]
        _ = B (P₁ x) (Pt A) := (CriticalSequence.piF1_symm hG _ _ _ _).symm
        _ = B x (Pt A) := by rw [hPX (hZX hx)]
        _ = B (Pt A) x := pairForm1_symm _ _ _
        _ = B A (P x) := transpose_spec B B _ P A x
        _ = B x A := by rw [hFix _ hx]; exact pairForm1_symm _ _ _
    have hPair : B (C A) (T (C A)) = B A (C A) :=
      (hSource _ hCA).trans (pairForm1_symm _ _ _)
    refine ⟨hCA, ?_, hPair, hSource⟩
    rw [← hPair]
    by_cases h0 : C A = 0
    · simp [h0]
    · exact (hPos _ (hZX hCA) h0).le

end

end CoreLean.WalkLocal
