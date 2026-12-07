import CoreLean.RetainedFluctuationPropagatorReal
import CoreLean.RetainedLandauOperatorsReal

/-! Reality of the layer solve and the supported fluctuation minimiser. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators ConcretePairing
  BlockFormDirichlet SFBounds PairConcrete CompressedInverse
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "LayerFields" => LBond S → Mat
local notation "logM" => fun W : Matˣ => LogM (W : Mat)
local notation "rawQ[" V "]" => Qseq S (fun _ => True) logM V
local notation "rawQs[" V "]" => QseqStar S (fun _ => True) logM V
set_option quotPrecheck false in
local notation "layerUnit[" S "," hG "," ΩD "," V "," F "]" =>
  IsUnit (kerLin (ι := retainedLayerBonds S ΩD) (V := lieCE hG)
    (retainedLayerGreenKernel hG V F (ΩD := ΩD)))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3400000 in
-- Decompose the layer field into its real and imaginary Lie parts and
-- use injectivity of the scaled kernel on the imaginary part.
/-- A real-preserving retained layer block has a real-preserving inverse. -/
theorem retainedFluctuation_real_layer_inverse {G : GaugeGroup N} (hG : G.LieInput)
    (ΩD : Set (Tor (ellT S.L S.mT))) (V : Config N (SequenceAverages.N0 S))
    (F : Module.End ℂ Forms) (hLayer : layerUnit[S,hG,ΩD,V,F])
    (hMap : ∀ μ : retainedLayerBonds S ΩD → Mat, (∀ c, μ c ∈ G.lie) →
      ∀ c : retainedLayerBonds S ΩD, rawQ[V] (F (rawQs[V] (extendLayerData S μ))) c.1 ∈ G.lie)
    (ν : LayerFields) (hν : ∀ c, ν c ∈ G.lie) :
    ∀ c, retainedLayerInverseL hG ΩD V F ν c ∈ G.lie := by
  classical
  let R := retainedLayerBonds S ΩD
  let K := retainedLayerGreenKernel hG V F (ΩD := ΩD)
  let Kₗ : Module.End ℂ (L2 R (lieCE hG)) := kerLin (ι := R) (V := lieCE hG) K
  let L := retainedLayerGreenSolve hG (ΩD := ΩD) V F
  let r (c : R) := ν c.1
  let A := L r
  let Y : Module.End ℂ (R → Mat) := piFun hG R ∘ₗ retainedLayerRestrictL ΩD ∘ₗ
    rawQ[V] ∘ₗ F ∘ₗ rawQs[V] ∘ₗ retainedLayerExtendL ΩD
  have hExt (u : R → Mat) : retainedLayerExtendL ΩD u = extendLayerData S u := by
    funext c
    by_cases hc : c ∈ R <;>
      simp [retainedLayerExtendL, extendLayerData, R, hc]
  have hYeq (u : R → Mat) (c : R) :
      Y u c = piProj hG (rawQ[V] (F (rawQs[V] (extendLayerData S u))) c.1) := by
    simp only [Y, LinearMap.comp_apply, retainedLayerRestrictL, LinearMap.pi_apply,
      LinearMap.proj_apply, piFun, LinearMap.coe_mk, AddHom.coe_mk, hExt]
  have hAC (c : R) : A c ∈ G.lieC := by
    rw [show A c = retainedLayerUnscale hG
      (Ring.inverse Kₗ (retainedLayerScale hG r)) c from rfl]
    exact retainedLayerUnscale_mem hG _ _
  choose a ha b hb hab using hAC
  have hAeq : A = a + Complex.I • b := funext hab
  have hYA : Y A = r := by
    funext c
    have h := retainedLayerGreenSolve_projected hG V F r hLayer c
    rw [RelativeAverage.piProj_self hG (GaugeGroup.lie_subset_lieC (hν c.1))] at h
    rw [hYeq]
    exact h
  have hY (u : R → Mat) (hu : ∀ c, u c ∈ G.lie) (c : R) : Y u c ∈ G.lie := by
    rw [hYeq, RelativeAverage.piProj_self hG (GaugeGroup.lie_subset_lieC (hMap u hu c))]
    exact hMap u hu c
  have hYb : Y b = 0 := by
    rw [hAeq, map_add, map_smul] at hYA
    funext c
    have he := congrFun hYA c
    change Y a c + Complex.I • Y b c = r c at he
    have hd : r c - Y a c ∈ G.lie := hG.add_mem _ (hν c.1) _ (G.neg_mem_lie (hY a ha c))
    have hEq : r c - Y a c = Complex.I • Y b c := by rw [← he]; abel
    have hz := G.lie_inter_I_lie hd (hY b hb c) hEq
    rw [hEq] at hz
    exact (smul_eq_zero.mp hz).resolve_left Complex.I_ne_zero
  let z : L2 R (lieCE hG) := WithLp.toLp 2 fun c =>
    ⟨flat (((c.1.ac ^ 3 : ℝ) : ℂ) • b c),
      (mem_lieCE hG).mpr ((GaugeGroup.lieCSubmodule hG).smul_mem _
        (GaugeGroup.lie_subset_lieC (hb c)))⟩
  have hUnscale : retainedLayerUnscale hG z = b := by
    funext c
    change (((c.1.ac ^ 3)⁻¹ : ℝ) : ℂ) • flat.symm (flat (((c.1.ac ^ 3 : ℝ) : ℂ) • b c)) = b c
    rw [LinearEquiv.symm_apply_apply, smul_smul, ← Complex.ofReal_mul,
      inv_mul_cancel₀ (pow_pos c.1.ac_pos 3).ne', Complex.ofReal_one, one_smul]
  have hzK : Kₗ z = 0 := by
    apply PiLp.ext
    intro c
    rw [show (Kₗ z).ofLp c = (kerApply K z).ofLp c from rfl,
      retainedLayerGreenKernel_apply, hUnscale]
    apply Subtype.ext
    change flat (piProj hG ((c.1.ac : ℂ) • rawQ[V] (F (rawQs[V] (extendLayerData S b))) c.1)) = 0
    rw [proj_smul, ← hYeq b c,
      hYb, Pi.zero_apply, smul_zero, map_zero]
  have hk : LinearMap.ker Kₗ = ⊥ := by
    rw [← LinearMap.isUnit_iff_ker_eq_bot]
    exact hLayer
  have hz : z = 0 := (LinearMap.ker_eq_bot.mp hk) (hzK.trans (map_zero _).symm)
  have hb0 : b = 0 := by
    rw [← hUnscale, hz]
    funext c
    simp [retainedLayerUnscale]
  intro c
  rw [retainedLayerInverseL_apply]
  by_cases hc : c ∈ retainedLayerBonds S ΩD
  · let c' : R := ⟨c, hc⟩
    simp only [extendLayerData, dite_eq_left hc]
    change A c' ∈ G.lie
    rw [hAeq, hb0, smul_zero, add_zero]
    exact ha c'
  · rw [extendLayerData_zero S _ hc]
    exact G.zero_mem_lie

omit [NeZero N] in
/-- **The junk value of the retained layer inverse**: where the layer kernel `QFQ^*` on the retained
bonds is not invertible, the retained layer inverse is `0` (`Ring.inverse` of a non-unit). -/
theorem retainedLayerInverseL_eq_zero_of_not_isUnit {G : GaugeGroup N} (hG : G.LieInput)
    (ΩD : Set (Tor (ellT S.L S.mT))) (V : Config N (SequenceAverages.N0 S))
    (F : Module.End ℂ Forms) (hK : ¬ layerUnit[S,hG,ΩD,V,F]) :
    retainedLayerInverseL hG ΩD V F = 0 := by
  simp only [retainedLayerInverseL, retainedLayerGreenSolve, Ring.inverse_non_unit _ hK,
    LinearMap.zero_comp, LinearMap.comp_zero]

/-- The supported part of `Q^*μ` is a real supported form for layer data `μ` with values in `𝔤`,
where `Q(V)` maps the real supported forms to `𝔤` (`compressed_transpose_mem_lie`). -/
theorem piF1_QseqStar_mem_retainedRealForms {G : GaugeGroup N} (hG : G.LieInput)
    (ΩD : Set (Tor (ellT S.L S.mT))) (V : Config N (SequenceAverages.N0 S))
    (hQ : ∀ A ∈ retainedRealForms hG ΩD, ∀ c, rawQ[V] A c ∈ G.lie)
    (μ : LayerFields) (hμ : ∀ c, μ c ∈ G.lie) :
    piF1 hG (S.ef ⁻¹' ΩD) (rawQs[V] μ) ∈ retainedRealForms hG ΩD :=
  let d : Data S N := ⟨fun _ => True, logM, V, 0, 1, S.ef ⁻¹' ΩD⟩
  ⟨piF1_idem hG _ _, compressed_transpose_mem_lie S hG d (fun v hv hvr => hQ v ⟨hv, hvr⟩) μ hμ⟩

/-- **`QFQ^*` maps the layer data with values in `𝔤` to `𝔤`** on the bonds of the layers, where
`Q(V)` maps the real supported forms to `𝔤`, `F` maps the real supported forms to such forms and
reads only their supported part: the hypothesis `hMap` of
`retainedFluctuation_real_layer_inverse`. -/
theorem retainedLayer_map_mem_lie {G : GaugeGroup N} (hG : G.LieInput)
    (ΩD : Set (Tor (ellT S.L S.mT))) (V : Config N (SequenceAverages.N0 S))
    (F : Module.End ℂ Forms)
    (hQ : ∀ A ∈ retainedRealForms hG ΩD, ∀ c, rawQ[V] A c ∈ G.lie)
    (hF : ∀ A ∈ retainedRealForms hG ΩD, F A ∈ retainedRealForms hG ΩD)
    (hFP : ∀ A, F (piF1 hG (S.ef ⁻¹' ΩD) A) = F A)
    (μ : retainedLayerBonds S ΩD → Mat) (hμ : ∀ c, μ c ∈ G.lie) (c : retainedLayerBonds S ΩD) :
    rawQ[V] (F (rawQs[V] (extendLayerData S μ))) c.1 ∈ G.lie :=
  hFP _ ▸ hQ _ (hF _ (piF1_QseqStar_mem_retainedRealForms hG ΩD V hQ _
    (extendLayerData_mem_lie S μ hμ))) c.1

/-- **The retained layer inverse preserves `𝔤` where `Q(V)` and `F` are real** (Core,
`def:unit-form`, `eq:unit-form`): if `Q(V)` maps the real supported forms to `𝔤` on the bonds of
the layers, `F` maps the real supported forms to such forms and reads only their supported part,
then the retained layer inverse of `QFQ^*` maps the functions with values in `𝔤` on the bonds of
the layers to such functions, whether the layer kernel is invertible
(`retainedFluctuation_real_layer_inverse`) or not (then the inverse is `0`). -/
theorem retainedLayerInverseL_mem_lie {G : GaugeGroup N} (hG : G.LieInput)
    (ΩD : Set (Tor (ellT S.L S.mT))) (V : Config N (SequenceAverages.N0 S))
    (F : Module.End ℂ Forms)
    (hQ : ∀ A ∈ retainedRealForms hG ΩD, ∀ c, rawQ[V] A c ∈ G.lie)
    (hF : ∀ A ∈ retainedRealForms hG ΩD, F A ∈ retainedRealForms hG ΩD)
    (hFP : ∀ A, F (piF1 hG (S.ef ⁻¹' ΩD) A) = F A)
    (ν : LayerFields) (hν : ∀ c, ν c ∈ G.lie) :
    ∀ c, retainedLayerInverseL hG ΩD V F ν c ∈ G.lie := by
  by_cases hK : layerUnit[S,hG,ΩD,V,F]
  · exact retainedFluctuation_real_layer_inverse hG ΩD V F hK
      (retainedLayer_map_mem_lie hG ΩD V F hQ hF hFP) ν hν
  · rw [retainedLayerInverseL_eq_zero_of_not_isUnit hG ΩD V F hK]
    exact fun _ ↦ G.zero_mem_lie

-- Apply reality of the compressed transpose before the fine inverse.
/-- The supported layer lift sends real data to real supported fine
fields once its fine Green operator preserves them. -/
theorem retainedFluctuation_layer_lift_real {G : GaugeGroup N} (hG : G.LieInput)
    (ΩD : Set (Tor (ellT S.L S.mT))) (V : Config N (SequenceAverages.N0 S))
    (F : Module.End ℂ Forms) (hLayer : layerUnit[S,hG,ΩD,V,F])
    (hQ : ∀ A ∈ retainedRealForms hG ΩD, ∀ c, rawQ[V] A c ∈ G.lie)
    (hF : ∀ A ∈ retainedRealForms hG ΩD, F A ∈ retainedRealForms hG ΩD)
    (hFP : ∀ A, F (piF1 hG (S.ef ⁻¹' ΩD) A) = F A)
    (ν : LayerFields) (hν : ∀ c, ν c ∈ G.lie) :
    F (rawQs[V] (retainedLayerInverseL hG ΩD V F ν)) ∈ retainedRealForms hG ΩD := by
  rw [← hFP]
  exact hF _ (piF1_QseqStar_mem_retainedRealForms hG ΩD V hQ _
    (retainedFluctuation_real_layer_inverse hG ΩD V F hLayer
      (retainedLayer_map_mem_lie hG ΩD V F hQ hF hFP) ν hν))

set_option maxRecDepth 4096 in
/-- The supported first-order minimiser preserves the real layer data. -/
theorem retainedFluctuation_Hpi_real {G : GaugeGroup N} (hG : G.LieInput)
    (ΩD : Set (Tor (ellT S.L S.mT))) (V : Config N (SequenceAverages.N0 S)) (J : Forms) :
    let d : Data S N := ⟨fun _ => True, logM, V, J, 1, S.ef ⁻¹' ΩD⟩
    let F := dirichletGpi S hG d
    layerUnit[S,hG,ΩD,V,F] →
    (∀ A ∈ retainedRealForms hG ΩD, ∀ c, rawQ[V] A c ∈ G.lie) →
    (∀ A ∈ retainedRealForms hG ΩD, F A ∈ retainedRealForms hG ΩD) →
    ∀ ν : LayerFields, (∀ c, ν c ∈ G.lie) → dirichletHpi hG ΩD V J ν ∈ retainedRealForms hG ΩD := by
  intro d F hLayer hQ hF ν hν
  exact retainedFluctuation_layer_lift_real hG ΩD V F hLayer hQ hF
    (cinv_P (T := DeltaAD S hG d.inN d.log V 1 d.ΩD (aC_ne S) - dirichletDeltaPi S hG d)
      (piF1_idem hG d.ΩD)) ν hν

set_option maxRecDepth 4096 in
/-- The supported fluctuation minimiser preserves the real layer data. -/
theorem retainedFluctuation_H1_real {G : GaugeGroup N} (hG : G.LieInput)
    (ΩD : Set (Tor (ellT S.L S.mT))) (V : Config N (SequenceAverages.N0 S)) (J : Forms)
    (hLayer : layerUnit[S,hG,ΩD,V,dirichletG1 hG ΩD V J])
    (hQ : ∀ A ∈ retainedRealForms hG ΩD, ∀ c, rawQ[V] A c ∈ G.lie)
    (hF : ∀ A ∈ retainedRealForms hG ΩD, dirichletG1 hG ΩD V J A ∈ retainedRealForms hG ΩD)
    (ν : LayerFields) (hν : ∀ c, ν c ∈ G.lie) :
    dirichletH1 hG ΩD V J ν ∈ retainedRealForms hG ΩD :=
  retainedFluctuation_layer_lift_real hG ΩD V (dirichletG1 hG ΩD V J) hLayer hQ hF
    (cinv_P (T := dirichletG1Operator hG ΩD V J) (piF1_idem hG (S.ef ⁻¹' ΩD))) ν hν

/-- **`H₁` preserves `𝔤` where `Q(V)` and `G₁` are real** (Core, `def:unit-form`,
`eq:unit-form`): `H₁ = G₁ Q^* (QG₁Q^*)^{-1}` maps the functions with values in `𝔤` on the bonds of
the layers to real supported forms, whether the layer kernel is invertible
(`retainedFluctuation_H1_real`) or not (then `H₁ = 0`). -/
theorem dirichletH1_mem_retainedRealForms {G : GaugeGroup N} (hG : G.LieInput)
    (ΩD : Set (Tor (ellT S.L S.mT))) (V : Config N (SequenceAverages.N0 S)) (J : Forms)
    (hQ : ∀ A ∈ retainedRealForms hG ΩD, ∀ c, rawQ[V] A c ∈ G.lie)
    (hF : ∀ A ∈ retainedRealForms hG ΩD, dirichletG1 hG ΩD V J A ∈ retainedRealForms hG ΩD)
    (ν : LayerFields) (hν : ∀ c, ν c ∈ G.lie) :
    dirichletH1 hG ΩD V J ν ∈ retainedRealForms hG ΩD := by
  by_cases hK : layerUnit[S,hG,ΩD,V,dirichletG1 hG ΩD V J]
  · exact retainedFluctuation_H1_real hG ΩD V J hK hQ hF ν hν
  · simp only [dirichletH1, LinearMap.comp_apply,
      retainedLayerInverseL_eq_zero_of_not_isUnit hG ΩD V _ hK, LinearMap.zero_apply, map_zero]
    exact (retainedRealForms hG ΩD).zero_mem

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
-- The two subtracted responses preserve the same real supported fine space.
/-- The retained fluctuation projection preserves real supported fine
forms when the fine precision and the scalar gauge operators do. -/
theorem retainedFluctuationProjection_mem_real {G : GaugeGroup N} (hG : G.LieInput)
    (ΩD : Set (Tor (ellT S.L S.mT))) (V : Config N (SequenceAverages.N0 S)) (J : Forms)
    (hLayer : layerUnit[S,hG,ΩD,V,dirichletG1 hG ΩD V J])
    (hQ : ∀ A ∈ retainedRealForms hG ΩD, ∀ c, rawQ[V] A c ∈ G.lie)
    (hF : ∀ A ∈ retainedRealForms hG ΩD, dirichletG1 hG ΩD V J A ∈ retainedRealForms hG ΩD)
    (hGauge : ∀ A ∈ retainedRealForms hG ΩD,
      retainedFluctuationD hG ΩD V (RsD S hG (fun _ => True) logM V 1 (S.ef ⁻¹' ΩD)
        (retainedFluctuationDs hG ΩD V A)) ∈ retainedRealForms hG ΩD) :
    ∀ A ∈ retainedRealForms hG ΩD, retainedFluctuationProjection hG ΩD V J A ∈ retainedRealForms hG ΩD := by
  classical
  intro A hA
  let X := retainedRealForms hG ΩD
  let R := RsD S hG (fun _ => True) logM V 1 (S.ef ⁻¹' ΩD)
  let Q := retainedFluctuationQ hG ΩD V
  let H := dirichletH1 hG ΩD V J
  let F := dirichletG1 hG ΩD V J
  let D := retainedFluctuationD hG ΩD V
  let Ds := retainedFluctuationDs hG ΩD V
  have hP : piF1 hG (S.ef ⁻¹' ΩD) A = A := hA.1
  have hQa (c : LBond S) : Q A c ∈ G.lie := by
    by_cases hc : c ∈ retainedLayerBonds S ΩD
    · have h := hQ A hA c
      simp only [Q, retainedFluctuationQ, retainedLayerExtendL, retainedLayerRestrictL, LinearMap.comp_apply,
        LinearMap.pi_apply, dite_eq_left hc, LinearMap.proj_apply, piFun, LinearMap.coe_mk, AddHom.coe_mk]
      rwa [hP, RelativeAverage.piProj_self hG (GaugeGroup.lie_subset_lieC h)]
    · simpa only [Q, retainedFluctuationQ, retainedLayerExtendL, LinearMap.comp_apply,
        LinearMap.pi_apply, dite_eq_right hc, LinearMap.zero_apply] using G.zero_mem_lie
  have hH : H (Q A) ∈ X := retainedFluctuation_H1_real hG ΩD V J hLayer hQ hF (Q A) hQa
  have hGterm : F (D (R (Ds A))) ∈ X := hF _ (hGauge A hA)
  change piF1 hG (S.ef ⁻¹' ΩD) A - H (Q A) - F (D (R (Ds A))) ∈ X
  rw [hP]
  exact X.sub_mem (X.sub_mem hA hH) hGterm

set_option maxRecDepth 4096 in
/-- The fluctuation projection at a gauge configuration preserves real
supported fields under the same unitary transports as the scalar remainder. -/
theorem retainedFluctuationProjection_real_gauge {G : GaugeGroup N} (hG : G.LieInput)
    (ΩD : Set (Tor (ellT S.L S.mT))) (V : Config N (SequenceAverages.N0 S)) (J : Forms)
    (hV : LatticeKappa.IsGField G V)
    (hW : ∀ y ∈ SmallFieldBlocks.detB S.toDomSeq,
      ∀ x ∈ SmallFieldBlocks.Blk S.toDomSeq (S.toDomSeq.sc y) y,
        (Wf S V y x : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ)
    (hUnits : RetainedPropagatorInvertible hG ΩD V)
    (hLayer : layerUnit[S,hG,ΩD,V,dirichletG1 hG ΩD V J])
    (hQ : ∀ A ∈ retainedRealForms hG ΩD, ∀ c, rawQ[V] A c ∈ G.lie)
    (hF : ∀ A ∈ retainedRealForms hG ΩD, dirichletG1 hG ΩD V J A ∈ retainedRealForms hG ΩD) :
    ∀ A ∈ retainedRealForms hG ΩD, retainedFluctuationProjection hG ΩD V J A ∈ retainedRealForms hG ΩD := by
  have hGaugeField : V.IsGaugeField := fun i x => G.unitary _ (hV i x)
  obtain ⟨hD, hDs⟩ := retained_landau_differentials_real hG ΩD V hGaugeField
  refine retainedFluctuationProjection_mem_real hG ΩD V J hLayer hQ hF fun A hA => ?_
  let u := retainedFluctuationDs hG ΩD V A
  let R := RsD S hG (fun _ => True) logM V 1 (S.ef ⁻¹' ΩD)
  have hu : ∀ x, u x ∈ G.lie := hDs A hA.2
  have hRu := retained_landau_RsD_mem_lie hG ΩD V hGaugeField hW hUnits.1 hUnits.2.1 u hu
  refine ⟨?_, hD (R u) hRu⟩
  exact piF1_idem hG (S.ef ⁻¹' ΩD) _

end

end CoreLean.WalkLocal
