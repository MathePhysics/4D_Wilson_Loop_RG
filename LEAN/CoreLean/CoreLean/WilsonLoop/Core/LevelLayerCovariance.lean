module

public import CoreLean.WilsonLoop.Core.ExpFieldChart
public import CoreLean.WilsonLoop.Core.LevelBlockFormSymbol
public import CoreLean.WilsonLoop.Core.PairConeAverages
public import CoreLean.WilsonLoop.Core.PairDirichletAverages
public import CoreLean.WilsonLoop.Core.RealLandauPair
public import CoreLean.WilsonLoop.Core.StepHessianBridge
public import CoreLean.WilsonLoop.Core.UnitFormLieLayer
public import CoreLean.WilsonLoop.ForMathlib.Analysis.InnerProductSpace.ConjAdjoint

/-!
# The layer covariance in the block term of the unit form

Core `def:landau-operators`(iv), `def:unit-form`, `eq:unit-form`, Supplement `S-sec:symbols`.

## Main definitions

* `PairConcrete.layerCovariance` is the operator `Q G₁ Q^*` on the bonds of the layers.
* `ZeroCouplingSetting.levelLayerCovarianceAt` is its real compression in unit lattice
  coordinates, with the scale factor `a_j⁻²`.
* `ZeroCouplingSetting.levelLayerAverageAt`, `ZeroCouplingSetting.levelG1At` and
  `ZeroCouplingSetting.levelG1InverseAt` read the average, `G₁` and the operator inverted in `G₁`
  on the lattices of the chain.

## Main statements

* `PairConcrete.Data.piF1_QseqStar_valL2_mem`, `PairConcrete.Data.cinv_QseqStar_valL2_mem`,
  `PairConcrete.Data.preservesLie_Qseq_cinv_QseqStar`: at a real pair on the torus the projection
  of `Q^*`, and `F Q^*` and `Q F Q^*` for a compressed inverse `F` which preserves the real forms,
  preserve `𝔤`; `PairConcrete.Data.preservesLie_layerCovariance` for `F = G₁`.
* `PairConcrete.Data.compressForm1L2_G1`: there the real compression of `G₁` is the inverse of that
  of `Δ_𝖺 - Δ'_π - Δ^{(2)}_π`; `ZeroCouplingSetting.levelG1At_eq_ringInverse` on the chain.
* `Lattices.SeqDom.IsFull.compressL2_Qseq_cinv_QseqStar`: on a full sequence the compression of
  `Q F Q^*` is `(a_p / a_0)⁴ Q_ℝ F_ℝ Q_ℝᵀ`; `Lattices.SeqDom.IsFull.compressL2_layerCovariance`
  for `F = G₁`,
  `ZeroCouplingSetting.levelLayerCovarianceAt_eq_product` on the chain.
* `Lattices.SeqDom.IsFull.compressL2_blockOperator`,
  `ZeroCouplingSetting.levelReFormOperatorAt_unitFormBlock_eq_adjoint_inverse`: the operator of the
  block term is the transpose of the inverse of the rescaled covariance minus the identity.
* `ZeroCouplingSetting.eventually_isRealLandauPair_levelUnitData`,
  `ZeroCouplingSetting.eventually_retainedLandauRealAt_levelUnitData`: in the regime the pair of
  the block term is real near the trivial configuration on each torus.  The current varies with
  the field.  `ZeroCouplingSetting.eventually_retainedLandauRealAt_levelUnitDataAt_expField`: the
  same along the exponential chart.
* `ZeroCouplingSetting.isUnit_levelLayerCovarianceAt_one`: the covariance is invertible at the
  trivial field.

## Implementation notes

The neighbourhood of the trivial configuration may depend on the torus. Only the germ
on each torus enters the vertices of Supplement `S-eq:vertex-symbols`.
-/

@[expose] public section

open Filter Topology
open scoped RealInnerProductSpace

noncomputable section

namespace CoreLean

open GaugeGroup GaugeGroup.LieSpace Lattices SequenceIndex SequenceAverages SequenceOperators
  CompressedInverse WalkLocal WilsonLoop

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

namespace PairConcrete

/-- The covariance `Q G₁ Q^*` whose compressed inverse enters `H₁` and the block term
(Core `def:landau-operators`(iv), `eq:unit-form`). -/
def layerCovariance (S : SeqDom) (hG : G.LieInput) (d : Data S N) :
    Module.End ℂ (LBond S → Matrix (Fin N) (Fin N) ℂ) :=
  Qseq S d.inN d.log d.U ∘ₗ G1 S hG d ∘ₗ QseqStar S d.inN d.log d.U

/-- The inverse entering the block form is the compressed inverse of the layer covariance
(Core `def:landau-operators`(iv), `eq:unit-form`). -/
theorem blockFormInverse_eq (S : SeqDom) (hG : G.LieInput) (d : Data S N) :
    blockFormInverse hG S d = cinv (piFun hG (LBond S)) (layerCovariance S hG d) :=
  rfl

/-- **The real compression of `G₁` is the inverse of that of `Δ_𝖺 - Δ'_π - Δ^{(2)}_π`** on the
torus, at a real pair with `𝖺 = 1` (Core `def:landau-operators`(iv)): `G₁` preserves the real forms
by the retained reality theorem (`LieSpace.compressForm1L2_cinv_piF1`). -/
theorem Data.compressForm1L2_G1 {S : SeqDom} {d : Data S N} (hG : G.LieInput)
    (ha : d.AgreesWithHolomorphic) (haa : d.aa = 1) (hΩ : d.ΩD = Set.univ)
    (hr : RetainedLandauRealAt (S := S) hG Set.univ d.U d.J) (hK : d.LandauInvertible hG) :
    compressForm1L2 hG ((G1 S hG d).restrictScalars ℝ) =
      Ring.inverse (compressForm1L2 hG ((piF1 hG d.ΩD ∘ₗ (DA S hG d -
        DeltaPi S hG d - Delta2pi S hG d)).restrictScalars ℝ)) := by
  have hk := hK.isUnit_G1
  rw [hΩ] at hk
  rw [G1, hΩ]
  refine compressForm1L2_cinv_piF1 hG hk fun f ↦ ?_
  have hm := (hr.dirichletG1_mem _ ⟨piF1_univ_valForm1L2 hG f, valForm1L2_apply_mem f⟩).2
  rw [ha.dirichletG1_univ hG haa hΩ, G1, hΩ] at hm
  exact hm

namespace Data

variable {S : SeqDom} {hG : G.LieInput} {d : Data S N}

/-- **The projection of `Q^* f` to `𝔤^c` is real** for a `𝔤`-valued `f`, at a pair where the
averages preserve `𝔤` (Core `def:landau-operators`(ii); upstream's
`piF1_QseqStar_mem_retainedRealForms`). -/
theorem piF1_QseqStar_valL2_mem (ha : d.AgreesWithHolomorphic)
    (hr : RetainedLandauRealAt (S := S) hG Set.univ d.U d.J)
    (f : LieSpace.L2 hG (LBond S)) (μ : Fin 4) (x : Site (SequenceAverages.N0 S)) :
    piF1 hG Set.univ (QseqStar S d.inN d.log d.U (valL2 hG _ f)) μ x ∈ G.lie := by
  unfold AgreesWithHolomorphic at ha
  have hQ := piF1_QseqStar_mem_retainedRealForms (S := S) hG Set.univ d.U
    (fun A hA ↦ hr.Qseq_mem_lie A hA.2) _ (valL2_apply_mem f)
  rw [← ha.QseqStar_eq] at hQ
  exact hQ.2 μ x

/-- **`F Q^* f` is real** for a `𝔤`-valued `f`, at a pair whose averages preserve `𝔤`, for a
compressed inverse `F` which preserves the real forms (Core `def:landau-operators`(ii)–(iv)): `F`
reads only the projection of `Q^* f` (`piF1_QseqStar_valL2_mem`). -/
theorem cinv_QseqStar_valL2_mem (ha : d.AgreesWithHolomorphic)
    (hr : RetainedLandauRealAt (S := S) hG Set.univ d.U d.J)
    {T : Module.End ℂ (Form1 N (SequenceAverages.N0 S))}
    (hF : ∀ A ∈ retainedRealForms (S := S) hG Set.univ,
      cinv (piF1 hG Set.univ) T A ∈ retainedRealForms (S := S) hG Set.univ)
    (f : LieSpace.L2 hG (LBond S)) (μ : Fin 4) (x : Site (SequenceAverages.N0 S)) :
    cinv (piF1 hG Set.univ) T (QseqStar S d.inN d.log d.U (valL2 hG _ f)) μ x ∈ G.lie := by
  have hf := (hF _ ⟨funext fun μ ↦ funext fun x ↦ congr_fun₂ (piF1_idem hG _ _) μ x,
    piF1_QseqStar_valL2_mem ha hr f⟩).2 μ x
  exact (cinv_P (T := T) (piF1_idem hG Set.univ) _ ▸ hf :)

/-- **`Q F Q^*` preserves `𝔤`**, in the setting of `cinv_QseqStar_valL2_mem`.  The sequence need
not be full. -/
theorem preservesLie_Qseq_cinv_QseqStar (ha : d.AgreesWithHolomorphic)
    (hr : RetainedLandauRealAt (S := S) hG Set.univ d.U d.J)
    {T : Module.End ℂ (Form1 N (SequenceAverages.N0 S))}
    (hF : ∀ A ∈ retainedRealForms (S := S) hG Set.univ,
      cinv (piF1 hG Set.univ) T A ∈ retainedRealForms (S := S) hG Set.univ) :
    PreservesLie G (Qseq S d.inN d.log d.U ∘ₗ cinv (piF1 hG Set.univ) T ∘ₗ
      QseqStar S d.inN d.log d.U) := by
  have hm := cinv_QseqStar_valL2_mem ha hr hF
  unfold AgreesWithHolomorphic at ha
  rw [ha.Qseq_eq]
  exact (preservesLie_iff_valL2 hG).2 fun f ↦ hr.Qseq_mem_lie _ (hm f)

/-- `G₁` preserves the real forms at a real pair with `𝖺 = 1` on the torus (Core
`thm:landau-operators`(iv)), as a compressed inverse. -/
theorem cinv_G1_mem_retainedRealForms (ha : d.AgreesWithHolomorphic)
    (haa : d.aa = 1) (hΩ : d.ΩD = Set.univ)
    (hr : RetainedLandauRealAt (S := S) hG Set.univ d.U d.J) :
    ∀ A ∈ retainedRealForms (S := S) hG Set.univ,
      cinv (piF1 hG Set.univ) (DA S hG d - DeltaPi S hG d - Delta2pi S hG d) A ∈
        retainedRealForms (S := S) hG Set.univ := by
  have h := hr.dirichletG1_mem
  rwa [ha.dirichletG1_univ hG haa hΩ, G1, hΩ] at h

/-- Reality of the layer covariance at a real pair (Core `def:landau-operators`(iv)).
The sequence need not be full. -/
theorem preservesLie_layerCovariance (ha : d.AgreesWithHolomorphic)
    (haa : d.aa = 1) (hΩ : d.ΩD = Set.univ)
    (hr : RetainedLandauRealAt (S := S) hG Set.univ d.U d.J) :
    PreservesLie G (layerCovariance S hG d) := by
  rw [layerCovariance, G1, hΩ]
  exact preservesLie_Qseq_cinv_QseqStar ha hr (cinv_G1_mem_retainedRealForms ha haa hΩ hr)

end Data

end PairConcrete

namespace Lattices.SeqDom.IsFull

variable {S : SeqDom} {p : ℕ} (h : S.IsFull p) {hG : G.LieInput} {d : PairConcrete.Data S N}

include h

/-- **`F Q^* f = (a_p / a_0)⁴ F_ℝ Q_ℝᵀ f`** on a full sequence of the order `p`, for a compressed
inverse `F` which preserves the real forms, at a pair whose averages preserve `𝔤` (Core
`def:landau-operators`(ii)–(iv)), with `a_p / a_0 = L^p`.  The projection in front of `Q^*` is
harmless because `F` is a compressed inverse. -/
theorem cinv_QseqStar_valL2 (ha : d.AgreesWithHolomorphic)
    (hr : RetainedLandauRealAt (S := S) hG Set.univ d.U d.J)
    {T : Module.End ℂ (Form1 N (SequenceAverages.N0 S))}
    (hF : ∀ A ∈ retainedRealForms (S := S) hG Set.univ,
      cinv (piF1 hG Set.univ) T A ∈ retainedRealForms (S := S) hG Set.univ)
    (f : LieSpace.L2 hG (LBond S)) :
    cinv (piF1 hG Set.univ) T (QseqStar S d.inN d.log d.U (valL2 hG _ f)) =
      valForm1L2 hG _ (((S.L : ℝ) ^ p) ^ 4 •
        compressForm1L2 hG ((cinv (piF1 hG Set.univ) T).restrictScalars ℝ)
          ((layerAverageL2 S hG d.inN d.log d.U).adjoint f)) := by
  have hm := PairConcrete.Data.cinv_QseqStar_valL2_mem ha hr hF f
  have ht := h.piF1_QseqStar_valL2 hG d.U f (PairConcrete.Data.piF1_QseqStar_valL2_mem ha hr f)
  rw [← map_smul, compressForm1L2, LinearMap.comp_apply, LinearMap.comp_apply, ← ht,
    LinearMap.restrictScalars_apply, cinv_P (piF1_idem hG _)]
  exact (valForm1L2_projForm1L2_of_mem hm).symm

/-- **The real compression of `Q F Q^*` is `(a_p / a_0)⁴ Q_ℝ F_ℝ Q_ℝᵀ`**, in the setting of
`cinv_QseqStar_valL2`. -/
theorem compressL2_Qseq_cinv_QseqStar (ha : d.AgreesWithHolomorphic)
    (hr : RetainedLandauRealAt (S := S) hG Set.univ d.U d.J)
    {T : Module.End ℂ (Form1 N (SequenceAverages.N0 S))}
    (hF : ∀ A ∈ retainedRealForms (S := S) hG Set.univ,
      cinv (piF1 hG Set.univ) T A ∈ retainedRealForms (S := S) hG Set.univ) :
    compressL2 hG ((Qseq S d.inN d.log d.U ∘ₗ cinv (piF1 hG Set.univ) T ∘ₗ
        QseqStar S d.inN d.log d.U).restrictScalars ℝ) =
      ((S.L : ℝ) ^ p) ^ 4 • (layerAverageL2 S hG d.inN d.log d.U ∘ₗ
        compressForm1L2 hG ((cinv (piF1 hG Set.univ) T).restrictScalars ℝ) ∘ₗ
          (layerAverageL2 S hG d.inN d.log d.U).adjoint) := by
  refine LinearMap.ext fun f ↦ ?_
  rw [LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.comp_apply, ← map_smul,
    layerAverageL2_apply, ← h.cinv_QseqStar_valL2 ha hr hF]
  rfl

/-- **The real compression of `Q G₁ Q^*` is `(a_p / a_0)⁴ Q_ℝ (G₁)_ℝ Q_ℝᵀ`** on a full sequence of
the order `p` on the torus, at a real pair with `𝖺 = 1` whose averages are the holomorphic ones
(`Data.AgreesWithHolomorphic`; Core `def:landau-operators`(ii), (iv);
`compressL2_Qseq_cinv_QseqStar`). -/
theorem compressL2_layerCovariance (ha : d.AgreesWithHolomorphic)
    (haa : d.aa = 1) (hΩ : d.ΩD = Set.univ)
    (hr : RetainedLandauRealAt (S := S) hG Set.univ d.U d.J) :
    compressL2 hG ((PairConcrete.layerCovariance S hG d).restrictScalars ℝ) =
        ((S.L : ℝ) ^ p) ^ 4 • (layerAverageL2 S hG d.inN d.log d.U ∘ₗ
          compressForm1L2 hG ((PairConcrete.G1 S hG d).restrictScalars ℝ) ∘ₗ
          (layerAverageL2 S hG d.inN d.log d.U).adjoint) := by
  rw [PairConcrete.layerCovariance, PairConcrete.G1, hΩ]
  exact h.compressL2_Qseq_cinv_QseqStar ha hr
    (PairConcrete.Data.cinv_G1_mem_retainedRealForms ha haa hΩ hr)

end Lattices.SeqDom.IsFull

/-- The compression of the block operator in Core `eq:unit-form`, at any field where
the layer covariance preserves the real fields. Both inverses use the zero value
at non-units. -/
theorem Lattices.SeqDom.IsFull.compressL2_blockOperator
    {S : SeqDom} {p : ℕ} (h : S.IsFull p) {hG : G.LieInput} {d : PairConcrete.Data S N}
    (hT : PreservesLie G (PairConcrete.layerCovariance S hG d)) :
    compressL2 hG ((PairConcrete.blockOperator hG S d).restrictScalars ℝ) =
      Ring.inverse (compressL2 hG ((PairConcrete.layerCovariance S hG d).restrictScalars ℝ)) -
        (d.aa / sp S.L S.k p ^ 2) • LinearMap.id := by
  rw [h.compressL2_blockOperator_eq_sub hG, PairConcrete.blockFormInverse_eq,
    compressL2_cinv_piFun hG hT]

open MultiscaleAverages in
/-- On a full sequence of order `p`, the operator of the first term of Core `eq:unit-form`
in unit coordinates. The pair can have any constraint coefficient `𝖺`. -/
theorem Lattices.SeqDom.IsFull.reFormL2Operator_blockOperator
    {S : SeqDom} {p L m : ℕ} [NeZero (L * m)] [NeZero (nn (hS S) S.mT S.k p)]
    (h : S.IsFull p) (e : nn (hS S) S.mT S.k p = L * m)
    {hG : G.LieInput} {d : PairConcrete.Data S N}
    (hT : PreservesLie G (PairConcrete.layerCovariance S hG d)) :
    reFormL2Operator hG ((pairLB S N).compl₁₂ (layerEmbed S p e)
        (PairConcrete.blockOperator hG S d ∘ₗ layerEmbed S p e)) =
      LinearMap.adjoint (Ring.inverse ((sp S.L S.k p ^ 2)⁻¹ •
        ((h.lbondL2 hG).trans (castForm1L2 hG e.symm).symm).toLinearEquiv.conj
          (compressL2 hG ((PairConcrete.layerCovariance S hG d).restrictScalars ℝ)))) -
        d.aa • 1 := by
  refine LinearMap.ext fun f ↦ ext_inner_right ℝ fun g ↦ ?_
  have ha := pow_ne_zero 2 (sp_pos (k := S.k) S.Lpos p).ne'
  rw [h.inner_reFormL2Operator_compl₁₂_layerEmbed, h.compressL2_blockOperator hT,
    LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, inner_sub_right,
    real_inner_smul_right, mul_sub, ← mul_assoc _ _ ⟪_, _⟫, mul_div_cancel₀ _ ha,
    LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self, inner_sub_left,
    real_inner_smul_left, LinearMap.adjoint_inner_left, Ring.inverse_smul (inv_ne_zero ha),
    inv_inv, LinearEquiv.ringInverse_conj, LinearMap.smul_apply, real_inner_smul_right,
    LinearEquiv.conj_apply_apply]
  let u := (h.lbondL2 hG).trans (castForm1L2 hG e.symm).symm
  exact congrArg₂ (· - ·) (congrArg (_ * ·) (u.symm.inner_map_eq_flip f _))
    (congrArg (_ * ·) (u.symm.inner_map_map f g))

namespace WilsonLoop.ZeroCouplingSetting

variable [CompactSpace G.carrier] {L : ℕ}

local notation "h𝔤" => G.lieInput_of_compactSpace

/-- **In the regime the pairs of the levels are real pairs of the Landau gauge near the trivial
field**, on each torus (Core `thm:landau-operators`(iv); `PairConcrete.Data.IsRealLandauPair`).  The
bound of the block size is uniform
(`DomainSeq.exists_eventually_isRealLandauPair_stepData_nhds_one`). -/
theorem eventually_isRealLandauPair_levelUnitData [ConnectedSpace G.carrier] :
    ∀ᶠ P in regime G L, ∀ n m j : ℕ, ∀ hj : j ≤ n,
      ∀ᶠ U : GField G (P.chainScales n m).size in 𝓝 1,
        (P.levelUnitData n m j hj U.toConfig).pair.IsRealLandauPair h𝔤 := by
  obtain ⟨M, -, H⟩ := DomainSeq.exists_eventually_isRealLandauPair_stepData_nhds_one h𝔤 L
  filter_upwards [eventually_le_pow_e G L M] with P hP n m j hj
  exact H rfl (P.levelTorus n m j hj) hP (by have := P.twentySeven_le_R; omega) P.isLogRadius
    (Nat.succ_le_succ hj)

/-- The reality needed for the first term of Core `eq:unit-form`, on each torus near the trivial
field (`eventually_isRealLandauPair_levelUnitData`). -/
theorem eventually_retainedLandauRealAt_levelUnitData [ConnectedSpace G.carrier] :
    ∀ᶠ P in regime G L, ∀ n m j : ℕ, ∀ hj : j ≤ n,
      ∀ᶠ U : GField G (P.chainScales n m).size in 𝓝 1,
        (P.levelUnitData n m j hj U.toConfig).pair.AgreesWithHolomorphic ∧
          RetainedLandauRealAt (S := P.levelSeq n m j hj) h𝔤 Set.univ
            (P.levelUnitData n m j hj U.toConfig).pair.U
            (P.levelUnitData n m j hj U.toConfig).pair.J := by
  filter_upwards [eventually_isRealLandauPair_levelUnitData] with P h n m j hj
  exact (h n m j hj).mono fun _ hU ↦ ⟨hU.agreesWithHolomorphic, hU.retainedLandauRealAt⟩

/-- `eventually_retainedLandauRealAt_levelUnitData` along the exponential chart: in the regime, at
the pair `(exp(iz), J(exp(iz)))` for `z` near `0` (Core `thm:landau-operators`(iv)). -/
theorem eventually_retainedLandauRealAt_levelUnitDataAt_expField [ConnectedSpace G.carrier] :
    ∀ᶠ P in regime G L, ∀ n m j : ℕ, ∀ hj : j ≤ n, ∀ᶠ z in 𝓝 0,
      (P.levelUnitDataAt n m j hj (expField h𝔤 1 z).toConfig).pair.AgreesWithHolomorphic ∧
        RetainedLandauRealAt (S := P.levelSeq n m j hj) h𝔤 Set.univ
          (P.levelUnitDataAt n m j hj (expField h𝔤 1 z).toConfig).pair.U
          (P.levelUnitDataAt n m j hj (expField h𝔤 1 z).toConfig).pair.J := by
  filter_upwards [eventually_retainedLandauRealAt_levelUnitData] with P h n m j hj
  have ht := ((GField.continuous_cast (P.chainScales n m).size_eq_nn.symm).comp
    (continuous_expField h𝔤 1)).tendsto' 0 1 (by rw [Function.comp_apply, expField_zero,
      GField.cast_one])
  filter_upwards [ht.eventually (h n m j hj)] with z hz
  rw [Function.comp_apply, GField.toConfig_cast] at hz
  exact hz

variable (P : ZeroCouplingSetting G L) (n m j : ℕ) (hj : j ≤ n)

/-- The real compression of `Q G₁ Q^*` in the coordinates of the unit lattice
(Core `def:unit-form`, `eq:unit-form`). The two embeddings cost `a_j⁻²` and the
pairing contributes `a_j⁴`, so the operator to invert is `a_j⁻² Q G₁ Q^*`. -/
def levelLayerCovarianceAt (V : Config N (P.levelSize n m 0)) :
    Module.End ℝ (LieSpace.L2 h𝔤 (Fin 4 × Site (P.levelFineSize n m j))) :=
  ((P.chainScales n m).spacing j ^ 2)⁻¹ •
    (((P.isFull_levelSeq n m j hj).lbondL2 h𝔤).trans
      (P.levelUnitForm1L2 n m j hj).symm).toLinearEquiv.conj
        (compressL2 h𝔤 ((PairConcrete.layerCovariance (P.levelSeq n m j hj) h𝔤
          (P.levelUnitDataAt n m j hj V).pair).restrictScalars ℝ))

/-- The operator of the block term in Core `eq:unit-form` is the transpose of the
inverse of the layer covariance in unit coordinates, minus the identity. The transpose
comes from the convention that the operator of the form acts on its first argument. -/
theorem levelReFormOperatorAt_unitFormBlock_eq_adjoint_inverse
    {V : Config N (P.levelSize n m 0)}
    (h : PreservesLie G (PairConcrete.layerCovariance (P.levelSeq n m j hj) h𝔤
      (P.levelUnitDataAt n m j hj V).pair)) :
    P.levelReFormOperatorAt (unitFormBlock h𝔤) n m j hj V =
      LinearMap.adjoint (Ring.inverse (P.levelLayerCovarianceAt n m j hj V)) - 1 := by
  have hB := (P.isFull_levelSeq n m j hj).reFormL2Operator_blockOperator
    (P.levelSize_eq_L_mul_cellNum n m j hj) h
  rw [P.sp_levelSeq n m j hj, show (P.levelUnitDataAt n m j hj V).pair.aa = 1 from rfl,
    one_smul] at hB
  rw [levelReFormOperatorAt_def]
  exact hB

/-- At the trivial configuration `Q G₁ Q^*` preserves `𝔤` on every torus. Here `J = 0`,
so `G₁ = G` (Core `def:landau-operators`(iv)). -/
theorem preservesLie_layerCovariance_one :
    PreservesLie G (PairConcrete.layerCovariance (P.levelSeq n m j hj) h𝔤
      (P.levelUnitDataAt n m j hj 1).pair) := by
  unfold levelUnitDataAt
  rw [Config.cast_one, levelUnitData_one_pair, PairConcrete.layerCovariance,
    PairConcrete.Data.Qseq_comp_g1_comp_QseqStar h𝔤 rfl rfl]
  exact (preservesLie_Qseq_one h𝔤 _ Average.logU_one).comp
    (((preservesLie_DeltaA_one h𝔤 _ Average.logU_one 1 (PairConcrete.aC_ne _)).cinv_piFun
      h𝔤).comp (preservesLie_QseqStar_one h𝔤 _ Average.logU_one))

/-- At zero field the inverse has the symbol of the block term plus the identity
(Supplement `S-sec:symbols`, Core `eq:unit-form`), since the block term is symmetric. -/
theorem ringInverse_levelLayerCovarianceAt_one :
    Ring.inverse (P.levelLayerCovarianceAt n m j hj 1) =
      P.levelReFormOperatorAt (unitFormBlock h𝔤) n m j hj 1 + 1 := by
  have h := P.levelReFormOperatorAt_unitFormBlock_eq_adjoint_inverse n m j hj
    (P.preservesLie_layerCovariance_one n m j hj)
  rw [← (P.isSymmetric_levelReFormOperatorAt_unitFormBlock_one n m j hj).adjoint_eq,
    h, map_sub, LinearMap.adjoint_adjoint, LinearMap.adjoint_one, sub_add_cancel]

include hj in
private theorem isUnit_averageCovariance_levelDeltaAOne :
    IsUnit ((P.levelDeltaAOne n m j).averageCovariance (seqComp (P.chainLevelStep n m 1) j)) :=
  (P.isPositive_levelDeltaAOne (hj.trans n.le_succ)).isUnit_averageCovariance
    (P.isUnit_levelDeltaAOne (hj.trans n.le_succ))
    (P.surjective_seqComp_chainLevelStep_one m (hj.trans n.le_succ))

/-- At the trivial configuration the covariance of the unit lattice is the covariance
of the level average in level units, transported by the unit-lattice relabelling
(Core `eq:unit-form`). The inverse is the one in `levelBlockOperatorOne`.
Positivity and surjectivity make it legitimate to invert that identity. -/
theorem levelLayerCovarianceAt_one :
    P.levelLayerCovarianceAt n m j hj 1 =
      ((L : ℝ) ^ (2 * j))⁻¹ • (P.levelUnitForm1L2 n m j hj).symm.toLinearEquiv.conj
        ((P.levelDeltaAOne n m j).averageCovariance (seqComp (P.chainLevelStep n m 1) j)) := by
  have hL := (P.L_pow_pos (2 * j)).ne'
  let e := (P.levelUnitForm1L2 n m j hj).symm.toLinearEquiv
  let C := (P.levelDeltaAOne n m j).averageCovariance (seqComp (P.chainLevelStep n m 1) j)
  have hu : IsUnit C := P.isUnit_averageCovariance_levelDeltaAOne n m j hj
  have hi : Ring.inverse (P.levelLayerCovarianceAt n m j hj 1) =
      (L : ℝ) ^ (2 * j) • e.conj (Ring.inverse C) := by
    have he : e.conj LinearMap.id = 1 := by
      ext f : 1
      exact e.apply_symm_apply f
    unfold e at he ⊢
    rw [P.ringInverse_levelLayerCovarianceAt_one n m j hj,
      P.levelReFormOperatorAt_unitFormBlock_one n m j hj, levelBlockOperatorOne,
      map_sub, map_smul, smul_sub, smul_inv_smul₀ hL, he, sub_add_cancel]
    rfl
  have h : IsUnit (P.levelLayerCovarianceAt n m j hj 1) := by
    rw [← isUnit_ringInverse, hi, Algebra.smul_def]
    exact ((IsUnit.mk0 _ hL).map _).mul (e.isUnit_conj_iff.2 hu.ringInverse)
  rw [← Ring.inverse_inverse h, hi, Ring.inverse_smul hL, LinearEquiv.ringInverse_conj,
    Ring.inverse_inverse hu]

/-- Invertibility for the inverse rule at the trivial field on every torus
(Supplement `S-sec:symbols`, Core `def:landau-operators`(iv)). -/
theorem isUnit_levelLayerCovarianceAt_one :
    IsUnit (P.levelLayerCovarianceAt n m j hj 1) := by
  rw [P.levelLayerCovarianceAt_one n m j hj, Algebra.smul_def]
  refine ((IsUnit.mk0 _ (inv_ne_zero (P.L_pow_pos _).ne')).map _).mul ?_
  rw [LinearEquiv.isUnit_conj_iff]
  exact P.isUnit_averageCovariance_levelDeltaAOne n m j hj

/-- The average of the old sequence read on the bonds of the unit lattice
(Core `def:operators`(i), `def:unit-form`), the average being that of the pair of the block term.
It includes the site factors of the relative average. -/
def levelLayerAverageAt (V : Config N (P.levelSize n m 0)) :
    LieSpace.L2 h𝔤 (Fin 4 × Site (P.levelSize n m 0)) →ₗ[ℝ]
      LieSpace.L2 h𝔤 (Fin 4 × Site (P.levelFineSize n m j)) :=
  let d : PairConcrete.Data (P.levelSeq n m j hj) N := (P.levelUnitDataAt n m j hj V).pair
  (((P.isFull_levelSeq n m j hj).lbondL2 h𝔤).trans
    (P.levelUnitForm1L2 n m j hj).symm).toLinearMap ∘ₗ
      layerAverageL2 (P.levelSeq n m j hj) h𝔤 d.inN d.log d.U

/-- The real compression of `G₁` on the fine lattice at the pair `(V, J(V))` of the
old sequence (Core `def:landau-operators`(iv)). -/
def levelG1At (V : Config N (P.levelSize n m 0)) :
    Module.End ℝ (LieSpace.L2 h𝔤 (Fin 4 × Site (P.levelSize n m 0))) :=
  compressForm1L2 h𝔤 ((PairConcrete.G1 (P.levelSeq n m j hj) h𝔤
    (P.levelUnitDataAt n m j hj V).pair).restrictScalars ℝ)

/-- **The real compression of the operator inverted in `G₁`** (Core `def:landau-operators`(iv)).
Away from the trivial field both current terms enter. The projection is that of the compressed
inverse. -/
def levelG1InverseAt (V : Config N (P.levelSize n m 0)) :
    Module.End ℝ (LieSpace.L2 h𝔤 (Fin 4 × Site (P.levelSize n m 0))) :=
  let S := P.levelSeq n m j hj
  let d : PairConcrete.Data S N := (P.levelUnitDataAt n m j hj V).pair
  compressForm1L2 h𝔤 ((piF1 h𝔤 d.ΩD ∘ₗ (PairConcrete.DA S h𝔤 d -
    PairConcrete.DeltaPi S h𝔤 d - PairConcrete.Delta2pi S h𝔤 d)).restrictScalars ℝ)

/-- The real Green operator is the inverse of the compressed, current-corrected
operator (Core `def:landau-operators`(iv)). It suffices that the Green operator
preserve real forms, since these then give a right inverse on the real space. -/
theorem levelG1At_eq_ringInverse {V : Config N (P.levelSize n m 0)}
    (ha : (P.levelUnitDataAt n m j hj V).pair.AgreesWithHolomorphic)
    (hr : RetainedLandauRealAt (S := P.levelSeq n m j hj) h𝔤 Set.univ
      (P.levelUnitDataAt n m j hj V).pair.U (P.levelUnitDataAt n m j hj V).pair.J)
    (hK : (P.levelUnitDataAt n m j hj V).pair.LandauInvertible (S := P.levelSeq n m j hj) h𝔤) :
    P.levelG1At n m j hj V = Ring.inverse (P.levelG1InverseAt n m j hj V) :=
  PairConcrete.Data.compressForm1L2_G1 (S := P.levelSeq n m j hj)
    (d := (P.levelUnitDataAt n m j hj V).pair) h𝔤 ha rfl rfl hr hK

/-- The layer covariance at a real pair, as an operator on the unit lattice
(Core `eq:unit-form`, `def:landau-operators`(iv)). The ratio `(L^j)^4` of
volume elements and the factor `a_j⁻²` are independent of the side of the torus. -/
theorem levelLayerCovarianceAt_eq_product {V : Config N (P.levelSize n m 0)}
    (ha : (P.levelUnitDataAt n m j hj V).pair.AgreesWithHolomorphic)
    (hr : RetainedLandauRealAt (S := P.levelSeq n m j hj) h𝔤 Set.univ
      (P.levelUnitDataAt n m j hj V).pair.U (P.levelUnitDataAt n m j hj V).pair.J) :
    P.levelLayerCovarianceAt n m j hj V = ((P.chainScales n m).spacing j ^ 2)⁻¹ •
        ((L : ℝ) ^ j) ^ 4 • (P.levelLayerAverageAt n m j hj V ∘ₗ P.levelG1At n m j hj V ∘ₗ
          (P.levelLayerAverageAt n m j hj V).adjoint) := by
  have he := (P.isFull_levelSeq n m j hj).compressL2_layerCovariance
    (d := (P.levelUnitDataAt n m j hj V).pair) ha rfl rfl hr
  rw [levelLayerCovarianceAt, he, map_smul, LinearIsometryEquiv.conj_comp_comp_adjoint]
  rfl

end WilsonLoop.ZeroCouplingSetting

end CoreLean
