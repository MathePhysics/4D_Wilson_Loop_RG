module

public import CoreLean.WilsonLoop.Core.LandauOperatorsTendsto
public import CoreLean.WilsonLoop.Core.LevelLayerCovariance
public import CoreLean.WilsonLoop.Core.FullSeqBlockFormOne
public import CoreLean.WilsonLoop.Core.LevelLandauInvertible
public import CoreLean.WilsonLoop.Core.LevelMinimiserOne
public import CoreLean.WilsonLoop.Core.LevelOperatorsChainOne
public import CoreLean.WilsonLoop.ForMathlib.Analysis.InnerProductSpace.ConstrainedMinimiserConj

/-!
# The operator `H` of the Landau gauge on the `𝔤`-valued functions

Core `def:landau-operators`(ii) defines `H = G_π Q^* (Q G_π Q^*)⁻¹` with `G_π = (Δ_𝖺 - Δ'_π)⁻¹`.
At a real pair with `𝖺 = 1` on the torus, for a full sequence, `H` maps the `𝔤`-valued functions on
the bonds of the layer to `𝔤`-valued `1`-forms, and there it is the constrained minimiser of the
form of the real compression of `Δ_𝖺 - Δ'_π` under the real average.  The scale factors in `Q^*`
cancel.

## Main statements

* `Lattices.SeqDom.IsFull.Hop_valL2`: the statement for `F Q^* (Q F Q^*)⁻¹` with any compressed
  inverse `F` which preserves the real forms.
* `PairConcrete.Data.AgreesWithHolomorphic.dirichletGpi_univ`: upstream's `G_π` on the torus.
* `PairConcrete.Data.InnerLandauInvertible.Hpi_valL2`: that for `H`.

## References

Core `def:landau-operators`(ii), (iv), `thm:landau-operators`(iv).
-/

@[expose] public section

open scoped Ring

noncomputable section

namespace CoreLean

open CompressedInverse GaugeGroup GaugeGroup.LieSpace Lattices PairConcrete SequenceIndex
  SequenceAverages SequenceOperators WalkLocal WilsonLoop

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {hG : G.LieInput} {S : SeqDom} {p : ℕ}
  {d : PairConcrete.Data S N}

/-- **The real compression of a compressed inverse on the torus** (Core
`def:landau-operators`(ii), (iv)): where `(π T π)⁻¹`, `π` the projection onto the `𝔤^c`-valued
`1`-forms, exists and preserves the real forms, its real compression is the inverse of that of `T`
(`GaugeGroup.LieSpace.compressForm1L2_cinv_piF1`). -/
theorem GaugeGroup.LieSpace.compressForm1L2_cinv_piF1_univ
    {T : Module.End ℂ (Form1 N (SequenceAverages.N0 S))}
    (hK : IsUnit (ckern (piF1 hG Set.univ) T))
    (hF : ∀ A ∈ retainedRealForms (S := S) hG Set.univ,
      cinv (piF1 hG Set.univ) T A ∈ retainedRealForms (S := S) hG Set.univ) :
    compressForm1L2 hG ((cinv (piF1 hG Set.univ) T).restrictScalars ℝ) =
      (compressForm1L2 hG (T.restrictScalars ℝ))⁻¹ʳ :=
  (compressForm1L2_cinv_piF1 hG hK fun f ↦
    (hF _ ⟨piF1_univ_valForm1L2 hG f, valForm1L2_apply_mem f⟩).2).trans
      (congrArg Ring.inverse (compressForm1L2_piF1_univ_comp hG T))

/-- **`F Q^* (Q F Q^*)⁻¹` on the `𝔤`-valued functions** (Core `def:landau-operators`(ii), (iv)),
for a full sequence at a pair whose averages preserve `𝔤` and a compressed inverse
`F = (π T π)⁻¹` which preserves the real forms: the constrained minimiser of the real compression
of `T` under the real average. -/
theorem Lattices.SeqDom.IsFull.Hop_valL2 (h : S.IsFull p) (ha : d.AgreesWithHolomorphic)
    (hr : RetainedLandauRealAt (S := S) hG Set.univ d.U d.J)
    {T : Module.End ℂ (Form1 N (SequenceAverages.N0 S))}
    (hK : IsUnit (ckern (piF1 hG Set.univ) T))
    (hF : ∀ A ∈ retainedRealForms (S := S) hG Set.univ,
      cinv (piF1 hG Set.univ) T A ∈ retainedRealForms (S := S) hG Set.univ)
    (B : LieSpace.L2 hG (LBond S)) :
    Hop (piFun hG (LBond S)) (cinv (piF1 hG Set.univ) T) (Qseq S d.inN d.log d.U)
        (QseqStar S d.inN d.log d.U) (valL2 hG _ B) =
      valForm1L2 hG _ (LinearMap.constrainedMinimiser
        (compressForm1L2 hG (T.restrictScalars ℝ)) (layerAverageL2 S hG d.inN d.log d.U) B) := by
  have hc : ((S.L : ℝ) ^ p) ^ 4 ≠ 0 :=
    pow_ne_zero 4 (pow_ne_zero p (Nat.cast_ne_zero.2 S.Lpos.ne'))
  have hG' : compressForm1L2 hG ((cinv (piF1 hG Set.univ) T).restrictScalars ℝ) =
      (1 : ℝ) • (compressForm1L2 hG (T.restrictScalars ℝ))⁻¹ʳ := by
    rw [one_smul, compressForm1L2_cinv_piF1_univ hK hF]
  rw [Hop, LinearMap.comp_apply, LinearMap.comp_apply,
    cinv_piFun_valL2 (Data.preservesLie_Qseq_cinv_QseqStar ha hr hF),
    h.compressL2_Qseq_cinv_QseqStar ha hr hF, h.cinv_QseqStar_valL2 ha hr hF,
    ← LinearMap.comp_ringInverse_eq_constrainedMinimiser one_ne_zero hc hG' rfl]
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, map_smul, LinearMap.comp_smul]

variable (hG) in
/-- **Upstream's `G_π` on the torus is the Core's**: at a pair with `𝖺 = 1` and the Dirichlet domain
`𝕋` whose averages agree with the holomorphic ones on the cones of the layers (Core
`def:landau-operators`(ii)), as `dirichletG1_univ` of `Core/PairDirichletAverages.lean` for `G₁`. -/
theorem PairConcrete.Data.AgreesWithHolomorphic.dirichletGpi_univ (ha : d.AgreesWithHolomorphic)
    (haa : d.aa = 1) (hΩ : d.ΩD = Set.univ) :
    dirichletGpi S hG (retainedFunctionalData Set.univ d.U d.J) = Gpi S hG d := by
  rw [dirichletGpi_torus S hG _ (retainedFunctionalData_ΩD_univ d.U d.J),
    ← d.withAverages_holomorphic_eq haa hΩ, Gpi_withAverages hG ha]

/-- **The operator `H = G_π Q^* (Q G_π Q^*)⁻¹` on the `𝔤`-valued functions** (Core
`def:landau-operators`(ii)), at a real pair with `𝖺 = 1` on the torus: the constrained minimiser
of the real compression of `Δ_𝖺 - Δ'_π` under the real average. -/
theorem PairConcrete.Data.InnerLandauInvertible.Hpi_valL2 (hK : d.InnerLandauInvertible hG)
    (h : S.IsFull p) (ha : d.AgreesWithHolomorphic) (haa : d.aa = 1) (hΩ : d.ΩD = Set.univ)
    (hr : RetainedLandauRealAt (S := S) hG Set.univ d.U d.J) (B : LieSpace.L2 hG (LBond S)) :
    Hpi S hG d (valL2 hG _ B) =
      valForm1L2 hG _ (LinearMap.constrainedMinimiser
        (compressForm1L2 hG ((DA S hG d - DeltaPi S hG d).restrictScalars ℝ))
        (layerAverageL2 S hG d.inN d.log d.U) B) := by
  have hk := hK.isUnit_dA_sub_deltaPi
  have hF := hr.dirichletGpi_mem
  rw [ha.dirichletGpi_univ hG haa hΩ, Gpi, hΩ] at hF
  rw [Hpi, Gpi, hΩ]
  rw [hΩ] at hk
  exact h.Hop_valL2 ha hr hk hF B

end CoreLean
