module

public import CoreLean.WilsonLoop.Core.CompressedDrazinReal
public import CoreLean.WilsonLoop.Core.LevelLayerCovariance
public import CoreLean.WilsonLoop.Core.StepForm
public import CoreLean.WilsonLoop.ForMathlib.Analysis.InnerProductSpace.AdjointIsometry

/-!
# The block term of the unit form for an operator `G₁` with a real form

The block operator `(Q G₁ Q^*)⁻¹ - 𝖺` of Core `eq:unit-form` for any operator `G₁` of the fine
`1`-forms with a real form `(G₁)_ℝ` on the `𝔤`-valued forms, in particular `G₁(1, c)` of Supplement
`S-prop:current-terms`(b) at a free current `c`, on a full sequence of the order `p`, at any
configuration `U` whose average `Q(U)` preserves `𝔤`.  In the coordinates of the unit lattice the
operator to invert is `a_p⁻² (a_p / a_0)⁴ Q (G₁)_ℝ Qᵀ`.

## Main statements

* `PairConcrete.Data.stepG1With_piF1_univ`: `G₁` reads only the projection to `𝔤^c`.
* `Lattices.SeqDom.IsFull.qseq_comp_qseqStar_valL2`: `Q G₁ Q^*` on the `𝔤`-valued functions.
* `Lattices.SeqDom.IsFull.hdrazin_valL2`: `G₁ Q^* (Q G₁ Q^*)⁻¹` on the `𝔤`-valued functions.
* `Lattices.SeqDom.IsFull.compressL2_blockOperatorOf`: `(Q G₁ Q^*)⁻¹ - 𝖺`.
* `Lattices.SeqDom.IsFull.reFormL2Operator_blockOperatorOf`: the operator of the block term.

## References

Core `def:unit-form`, `eq:unit-form`, `def:landau-operators`(ii), (iv); Supplement
`S-prop:current-terms`(b).
-/

@[expose] public section

open scoped Ring RealInnerProductSpace

noncomputable section

namespace CoreLean

open CompressedInverse GaugeGroup GaugeGroup.LieSpace Lattices MultiscaleAverages PairConcrete
  SequenceIndex SequenceAverages SequenceOperators WilsonLoop

/-- **The real form of a compressed operator is invertible where the compressed operator is**: for
an injective real linear map `ι` into the range of the projection `Π`, if `Π T ι = ι S` and
`Π T Π + 1 - Π` is invertible, then `S` is. -/
theorem CompressedInverse.isUnit_of_isUnit_ckern {V W : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] [AddCommGroup W] [Module ℂ W] {Q T : Module.End ℂ W}
    (h : IsUnit (ckern Q T)) {ι : V → W} (hι : Function.Injective ι) {S : Module.End ℝ V}
    (hQ : ∀ v, Q (ι v) = ι v) (hS : ∀ v, Q (T (ι v)) = ι (S v)) : IsUnit S := by
  have hc (v) : ckern Q T (ι v) = ι (S v) := by
    rw [ckern, LinearMap.add_apply, LinearMap.sub_apply, mul_apply_eq_comp, mul_apply_eq_comp,
      one_apply_eq_self, hQ, hS, sub_self, add_zero]
  refine (LinearMap.isUnit_iff_ker_eq_bot S).2 (LinearMap.ker_eq_bot.2 fun v w hvw ↦ hι ?_)
  refine ((Module.End.isUnit_iff _).1 h).injective ?_
  rw [hc, hc, hvw]

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} (hG : G.LieInput)

include hG in
omit [NeZero N] in
/-- **`Q(1)` preserves the `𝔤`-valued functions** (Core `def:operators`(i)), for data at the trivial
configuration. -/
theorem PairConcrete.Data.preservesLie_qseq_of_U_eq_one {S : SeqDom} {d : PairConcrete.Data S N}
    (hU : d.U = 1) (hlog : d.log 1 = 0) :
    PreservesLie G (Qseq S d.inN d.log d.U ∘ₗ
      (LinearEquiv.curry ℂ (Matrix (Fin N) (Fin N) ℂ) (Fin 4)
        (Site (SequenceAverages.N0 S))).toLinearMap) := by
  rw [hU]
  exact preservesLie_Qseq_one hG S hlog

/-- **`G₁(U, j)` reads only the projection of a form to `𝔤^c`** on the full lattice, as a compressed
inverse (Core `def:landau-operators`(iv)). -/
theorem PairConcrete.Data.stepG1With_piF1_univ {S : SeqDom} (d : PairConcrete.Data S N)
    (hΩ : d.ΩD = Set.univ)
    (φ : Form1 N (SequenceAverages.N0 S) →ₗ[ℂ] Form0 N (SequenceAverages.N0 S))
    (j A : Form1 N (SequenceAverages.N0 S)) :
    d.stepG1With hG φ j (piF1 hG Set.univ A) = d.stepG1With hG φ j A := by
  rw [← hΩ]
  exact cdrazin_P (piF1_idem hG d.ΩD) A

/-- `PairConcrete.Data.stepG1With_piF1_univ` for the gauge parameter `(D^*D)ᴰ D^*`. -/
theorem PairConcrete.Data.stepG1_piF1_univ {S : SeqDom} (d : PairConcrete.Data S N)
    (hΩ : d.ΩD = Set.univ) {j : Form1 N (SequenceAverages.N0 S)}
    {G₁ : Module.End ℂ (Form1 N (SequenceAverages.N0 S))} (h : d.stepG1 hG j = G₁)
    (A : Form1 N (SequenceAverages.N0 S)) : G₁ (piF1 hG Set.univ A) = G₁ A := by
  rw [← h, ← hΩ]
  exact cdrazin_P (piF1_idem hG d.ΩD) A

namespace Lattices.SeqDom.IsFull

variable {S : SeqDom} {p : ℕ} (h : S.IsFull p) {d : PairConcrete.Data S N}
  {G₁ : Module.End ℂ (Form1 N (SequenceAverages.N0 S))}
  {Gr : Module.End ℝ (LieSpace.L2 hG (Fin 4 × Site (SequenceAverages.N0 S)))}
  (hQ : PreservesLie G (Qseq S d.inN d.log d.U ∘ₗ
    (LinearEquiv.curry ℂ (Matrix (Fin N) (Fin N) ℂ) (Fin 4)
      (Site (SequenceAverages.N0 S))).toLinearMap))

section Average

include hQ

omit [NeZero N] in
/-- **`Q(U)` on the `𝔤`-valued `1`-forms** (Core `def:operators`(i)) is its real compression, where
it preserves `𝔤`. -/
theorem _root_.CoreLean.PairConcrete.Data.qseq_valForm1L2
    (A : LieSpace.L2 hG (Fin 4 × Site (SequenceAverages.N0 S))) :
    Qseq S d.inN d.log d.U (valForm1L2 hG _ A) =
      valL2 hG _ (layerAverageL2 S hG d.inN d.log d.U A) :=
  (valL2_projL2_of_mem ((preservesLie_iff_valL2 hG).1 hQ A)).symm

include h in
/-- **The projection of `Q^*(U) f` to `𝔤^c`** for a `𝔤`-valued `f` on a full sequence (Core
`def:operators`(iv)) is `(a_p / a_0)⁴` times the transpose of the real `Q(U)`, where `Q(U)`
preserves `𝔤`. -/
theorem piF1_qseqStar_valL2 (f : LieSpace.L2 hG (LBond S)) :
    piF1 hG Set.univ (QseqStar S d.inN d.log d.U (valL2 hG _ f)) = valForm1L2 hG _
      (((S.L : ℝ) ^ p) ^ 4 • (layerAverageL2 S hG d.inN d.log d.U).adjoint f) :=
  h.piF1_QseqStar_valL2 hG d.U f (BlockFormDirichlet.compressed_transpose_mem_lie S hG
    { d with ΩD := Set.univ } (fun A _ hA ↦ preservesLie_iff.1 hQ (fun b ↦ A b.1 b.2)
      fun b ↦ hA b.1 b.2) _ (valL2_apply_mem f))

end Average

variable (hπ : ∀ A, G₁ (piF1 hG Set.univ A) = G₁ A)
  (hG₁ : ∀ A, G₁ (valForm1L2 hG _ A) = valForm1L2 hG _ (Gr A))

include h hQ hπ hG₁

/-- `G₁ Q^*` on the `𝔤`-valued functions, for an operator `G₁` which reads only the projection of a
form to `𝔤^c`, as the compressed inverses do. -/
theorem comp_qseqStar_valL2 (f : LieSpace.L2 hG (LBond S)) :
    G₁ (QseqStar S d.inN d.log d.U (valL2 hG _ f)) = valForm1L2 hG _
      (Gr (((S.L : ℝ) ^ p) ^ 4 • (layerAverageL2 S hG d.inN d.log d.U).adjoint f)) := by
  rw [← hπ, h.piF1_qseqStar_valL2 hG hQ, hG₁]

/-- **`Q G₁ Q^* = (a_p / a_0)⁴ Q (G₁)_ℝ Qᵀ`** on the `𝔤`-valued functions where
`Q(U)` preserves `𝔤` (Core `def:landau-operators`(ii), (iv)). -/
theorem qseq_comp_qseqStar_valL2 (f : LieSpace.L2 hG (LBond S)) :
    Qseq S d.inN d.log d.U (G₁ (QseqStar S d.inN d.log d.U (valL2 hG _ f))) =
      valL2 hG _ ((((S.L : ℝ) ^ p) ^ 4 • (layerAverageL2 S hG d.inN d.log d.U ∘ₗ Gr ∘ₗ
        (layerAverageL2 S hG d.inN d.log d.U).adjoint)) f) := by
  rw [h.comp_qseqStar_valL2 hG hQ hπ hG₁, PairConcrete.Data.qseq_valForm1L2 hG hQ]
  simp only [map_smul, LinearMap.smul_apply, LinearMap.comp_apply]

/-- **`G₁ Q^* (Q G₁ Q^*)⁻¹` on the `𝔤`-valued functions** (Core
`def:landau-operators`(iv)), where the real form of `Q G₁ Q^*` is invertible: the factor of `Q^*`
cancels. -/
theorem hdrazin_valL2
    {q : LieSpace.L2 hG (Fin 4 × Site (SequenceAverages.N0 S)) →ₗ[ℝ] LieSpace.L2 hG (LBond S)}
    (hq : q = layerAverageL2 S hG d.inN d.log d.U) (hu : IsUnit (q ∘ₗ Gr ∘ₗ q.adjoint))
    (f : LieSpace.L2 hG (LBond S)) :
    hdrazin (piFun hG (LBond S)) G₁ (Qseq S d.inN d.log d.U) (QseqStar S d.inN d.log d.U)
        (valL2 hG _ f) =
      valForm1L2 hG _ ((Gr ∘ₗ q.adjoint ∘ₗ (q ∘ₗ Gr ∘ₗ q.adjoint)⁻¹ʳ) f) := by
  have hL : ((S.L : ℝ) ^ p) ^ 4 ≠ 0 :=
    pow_ne_zero 4 (pow_ne_zero p (Nat.cast_ne_zero.2 S.Lpos.ne'))
  have hv := h.qseq_comp_qseqStar_valL2 hG hQ hπ hG₁
  have hs := h.comp_qseqStar_valL2 hG hQ hπ hG₁
  rw [← hq] at hv hs
  have hi := cdrazin_piFun_valL2 hG
    (T := Qseq S d.inN d.log d.U ∘ₗ G₁ ∘ₗ QseqStar S d.inN d.log d.U)
    (fun g ↦ (congrArg (piFun hG _) (hv g)).trans (piFun_valL2 hG _)) f
  rw [Module.End.drazinInverse_of_isUnit _ (by rw [← Units.smul_mk0 hL]; exact hu.smul _)] at hi
  refine (congrArg (fun A ↦ G₁ (QseqStar S d.inN d.log d.U A)) hi).trans ?_
  rw [hs, Ring.inverse_smul hL]
  refine congrArg _ ?_
  rw [LinearMap.smul_apply, map_smul, map_smul, map_smul, smul_smul, mul_inv_cancel₀ hL, one_smul]
  rfl

/-- **`H₁(U, J)` on the `𝔤`-valued functions** (Core `def:landau-operators`(iv)) for data whose
`G₁(U, J)` has the real form `Gr`; the value `g` of the real operator is a variable, so that it can
be given on the bonds of a torus whose size is that of the data only by definition. -/
theorem stepH1_valL2 (hJ : d.stepG1 hG d.J = G₁)
    {q : LieSpace.L2 hG (Fin 4 × Site (SequenceAverages.N0 S)) →ₗ[ℝ] LieSpace.L2 hG (LBond S)}
    (hq : q = layerAverageL2 S hG d.inN d.log d.U) (hu : IsUnit (q ∘ₗ Gr ∘ₗ q.adjoint))
    {f : LieSpace.L2 hG (LBond S)} {g : LieSpace.L2 hG (Fin 4 × Site (SequenceAverages.N0 S))}
    (hg : (Gr ∘ₗ q.adjoint ∘ₗ (q ∘ₗ Gr ∘ₗ q.adjoint)⁻¹ʳ) f = g) :
    d.stepH1 hG d.J (valL2 hG _ f) = valForm1L2 hG _ g := by
  rw [PairConcrete.Data.stepH1, hJ, ← hg]
  exact h.hdrazin_valL2 hG hQ hπ hG₁ hq hu f

/-- **`(Q G₁ Q^*)⁻¹ - 𝖺` on the `𝔤`-valued functions** (Core
`eq:unit-form`), where the real form of `Q G₁ Q^*` is invertible. -/
theorem compressL2_blockOperatorOf {C : Module.End ℝ (LieSpace.L2 hG (LBond S))}
    (hC : C = ((S.L : ℝ) ^ p) ^ 4 • (layerAverageL2 S hG d.inN d.log d.U ∘ₗ Gr ∘ₗ
      (layerAverageL2 S hG d.inN d.log d.U).adjoint)) (hu : IsUnit C) :
    compressL2 hG ((blockOperatorOf hG S d G₁).restrictScalars ℝ) =
      C⁻¹ʳ - (d.aa / sp S.L S.k p ^ 2) • LinearMap.id := by
  have hv := h.qseq_comp_qseqStar_valL2 hG hQ hπ hG₁
  rw [← hC] at hv
  rw [blockOperatorOf, show (cdrazin (piFun hG (LBond S)) (Qseq S d.inN d.log d.U ∘ₗ G₁ ∘ₗ
      QseqStar S d.inN d.log d.U) - constraintMul S d).restrictScalars ℝ =
      (cdrazin (piFun hG (LBond S)) (Qseq S d.inN d.log d.U ∘ₗ G₁ ∘ₗ
        QseqStar S d.inN d.log d.U)).restrictScalars ℝ - (constraintMul S d).restrictScalars ℝ
      from rfl, compressL2_sub, h.compressL2_constraintMul hG]
  refine congrArg (· - _) (LinearMap.ext fun f ↦ ?_)
  rw [compressL2_apply, LinearMap.restrictScalars_apply, cdrazin_piFun_valL2 hG (Tr := C)
    (fun g ↦ ?_), Module.End.drazinInverse_of_isUnit _ hu, projL2_valL2]
  rw [LinearMap.comp_apply, LinearMap.comp_apply, hv, piFun_valL2]

omit [NeZero N] hQ hπ hG₁ in
/-- **The operator of the block term of Core `eq:unit-form`** in the coordinates of the unit
lattice, for any operator `T` of the functions on the bonds of the layers whose real compression is
`C⁻¹ - 𝖺 a_p⁻²`: the embeddings cost `a_p⁻²` and the pairing contributes `a_p⁴`. -/
theorem reFormL2Operator_compl₁₂_layerEmbed_of_compressL2 {L m : ℕ} [NeZero (L * m)]
    [NeZero (nn (hS S) S.mT S.k p)] (e : nn (hS S) S.mT S.k p = L * m) {r : ℝ}
    {T : Module.End ℂ (LBond S → Matrix (Fin N) (Fin N) ℂ)}
    {C : Module.End ℝ (LieSpace.L2 hG (LBond S))}
    (hT : compressL2 hG (T.restrictScalars ℝ) =
      C⁻¹ʳ - (r / sp S.L S.k p ^ 2) • LinearMap.id) :
    reFormL2Operator hG ((pairLB S N).compl₁₂ (layerEmbed S p e) (T ∘ₗ layerEmbed S p e)) =
      LinearMap.adjoint (((sp S.L S.k p ^ 2)⁻¹ •
        ((h.lbondL2 hG).trans (castForm1L2 hG e.symm).symm).toLinearEquiv.conj C)⁻¹ʳ) -
        r • 1 := by
  refine LinearMap.ext fun f ↦ ext_inner_right ℝ fun g ↦ ?_
  have ha := pow_ne_zero 2 (sp_pos (k := S.k) S.Lpos p).ne'
  rw [h.inner_reFormL2Operator_compl₁₂_layerEmbed, hT,
    LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, inner_sub_right,
    real_inner_smul_right, mul_sub, ← mul_assoc _ _ ⟪_, _⟫, mul_div_cancel₀ _ ha,
    LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self, inner_sub_left,
    real_inner_smul_left, LinearMap.adjoint_inner_left, Ring.inverse_smul (inv_ne_zero ha),
    inv_inv, LinearEquiv.ringInverse_conj, LinearMap.smul_apply, real_inner_smul_right,
    LinearEquiv.conj_apply_apply]
  let u := (h.lbondL2 hG).trans (castForm1L2 hG e.symm).symm
  exact congrArg₂ (· - ·) (congrArg (_ * ·) (u.symm.inner_map_eq_flip f _))
    (congrArg (_ * ·) (u.symm.inner_map_map f g))

/-- **The real form of `Q G₁ Q^*`, in the coordinates of the unit lattice, is invertible** where the
compressed `Q G₁ Q^*` is (Core `def:landau-operators`(iv)). -/
theorem isUnit_smul_comp_comp_adjoint {L m : ℕ} [NeZero (L * m)]
    [NeZero (nn (hS S) S.mT S.k p)] (e : nn (hS S) S.mT S.k p = L * m)
    {Q : LieSpace.L2 hG (Fin 4 × Site (SequenceAverages.N0 S)) →ₗ[ℝ]
      LieSpace.L2 hG (Fin 4 × Site (L * m))}
    (hq : Q = ((h.lbondL2 hG).trans (castForm1L2 hG e.symm).symm).toLinearMap ∘ₗ
      layerAverageL2 S hG d.inN d.log d.U)
    (hu : IsUnit (ckern (piFun hG (LBond S))
      (Qseq S d.inN d.log d.U ∘ₗ G₁ ∘ₗ QseqStar S d.inN d.log d.U))) :
    IsUnit ((sp S.L S.k p ^ 2)⁻¹ • ((S.L : ℝ) ^ p) ^ 4 • (Q ∘ₗ Gr ∘ₗ Q.adjoint)) := by
  have ha := inv_ne_zero (pow_ne_zero 2 (sp_pos (k := S.k) S.Lpos p).ne')
  have hv := h.qseq_comp_qseqStar_valL2 hG hQ hπ hG₁
  have hc := ((h.lbondL2 hG).trans (castForm1L2 hG e.symm).symm).smul_comp_comp_adjoint_eq_conj Gr
    ((one_smul ℝ Q).trans hq)
  rw [one_pow, one_smul] at hc
  rw [hc, ← map_smul, ← Units.smul_mk0 ha]
  refine IsUnit.smul _ ((LinearEquiv.isUnit_conj_iff _).2 ?_)
  exact isUnit_of_isUnit_ckern hu (Function.LeftInverse.injective (projL2_valL2 (hG := hG)))
    (piFun_valL2 hG) fun f ↦ (congrArg (piFun hG _) (hv f)).trans (piFun_valL2 hG _)

/-- **The operator of the block term of Core `eq:unit-form`** for `G₁`, in the coordinates of the
unit lattice, where `Q(U)` preserves `𝔤`. -/
theorem reFormL2Operator_blockOperatorOf {L m : ℕ} [NeZero (L * m)]
    [NeZero (nn (hS S) S.mT S.k p)] (e : nn (hS S) S.mT S.k p = L * m)
    {Q : LieSpace.L2 hG (Fin 4 × Site (SequenceAverages.N0 S)) →ₗ[ℝ]
      LieSpace.L2 hG (Fin 4 × Site (L * m))}
    (hq : Q = ((h.lbondL2 hG).trans (castForm1L2 hG e.symm).symm).toLinearMap ∘ₗ
      layerAverageL2 S hG d.inN d.log d.U)
    (hu : IsUnit ((sp S.L S.k p ^ 2)⁻¹ • ((S.L : ℝ) ^ p) ^ 4 • (Q ∘ₗ Gr ∘ₗ Q.adjoint))) :
    reFormL2Operator hG ((pairLB S N).compl₁₂ (layerEmbed S p e)
        (blockOperatorOf hG S d G₁ ∘ₗ layerEmbed S p e)) =
      LinearMap.adjoint ((sp S.L S.k p ^ 2)⁻¹ • ((S.L : ℝ) ^ p) ^ 4 •
        (Q ∘ₗ Gr ∘ₗ Q.adjoint))⁻¹ʳ - d.aa • 1 := by
  let u := (h.lbondL2 hG).trans (castForm1L2 hG e.symm).symm
  have ha := inv_ne_zero (pow_ne_zero 2 (sp_pos (k := S.k) S.Lpos p).ne')
  have hc := u.smul_comp_comp_adjoint_eq_conj Gr ((one_smul ℝ Q).trans hq)
  rw [one_pow, one_smul] at hc
  rw [hc, ← map_smul] at hu ⊢
  refine h.reFormL2Operator_compl₁₂_layerEmbed_of_compressL2 hG e
    (h.compressL2_blockOperatorOf hG hQ hπ hG₁ rfl ?_)
  rw [Algebra.smul_def] at hu
  exact u.toLinearEquiv.isUnit_conj_iff.1
    ((((IsUnit.mk0 _ ha).map (algebraMap ℝ _)).unit.isUnit_units_mul _).1 hu)

end Lattices.SeqDom.IsFull

end CoreLean
