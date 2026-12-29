module

public import CoreLean.WilsonLoop.Core.FullSeqLayerEmbed
public import CoreLean.WilsonLoop.Core.StarGammaFactor
public import CoreLean.WilsonLoop.GaugeGroup.LieL2Pairing

/-!
# The real part of the pairing of the layers on a full sequence

The first term of the form of the unit lattice (Core `eq:unit-form`) pairs functions on the bonds of
the layers of the old sequence with the pairing `Σ_c a_c⁴ tr μ(c) ν(c)` (`def:landau-operators`(ii),
`pairLB`).  On a `𝔤`-valued function `f` its real part is the scalar product with the projection to
`𝔤`: `Re Σ_i w_i tr f(i) A(i) = Σ_i w_i ⟨f(i), proj A(i)⟩` (`GaugeGroup.LieSpace.re_wpair_valL2`,
for a constant weight `GaugeGroup.LieSpace.re_wpair_const_valL2_proj`), the elements of `𝔤` being
Hermitian.  On a full sequence of the order `p` (`Lattices.SeqDom.IsFull`) every bond lies on the
layer `p`, so the weights are the constant `a_p⁴` (`IsFull.re_pairLB_valL2`), and the embedding of
the forms of the unit lattice maps `𝔤`-valued forms to `𝔤`-valued functions, `a_p⁻¹` times their
transport to the bonds of the layer (`IsFull.layerEmbed_valForm1L2_mem`,
`IsFull.projL2_layerEmbed_valForm1L2`).

Hence the operator of the real part of a form `(B, B') ↦ ⟨B, T B'⟩` of the unit lattice
(`reFormL2Operator`), `T` an operator of the functions on the bonds of the layers, is read on the
compression `proj ∘ T ∘ val` of `T` to the `𝔤`-valued functions, with the factor `a_p⁴ a_p⁻² = a_p²`
(`IsFull.inner_reFormL2Operator_compl₁₂_layerEmbed`).

## Main statements

* `Lattices.SeqDom.IsFull.re_pairLB_valL2`: on a full sequence, `Re ⟨f, A⟩ = a_p⁴ ⟨f, proj A⟩`.
* `Lattices.SeqDom.IsFull.layerEmbed_valForm1L2_mem`: the embedding preserves the `𝔤`-valued forms.
* `Lattices.SeqDom.IsFull.inner_reFormL2Operator_compl₁₂_layerEmbed`: the operator of the real part
  of `(B, B') ↦ ⟨B, T B'⟩` is `a_p²` times the compression of `T`, read on the bonds of `T^{(p)}`.

## References

* Core `def:unit-form`, `eq:unit-form`, `def:landau-operators`(ii).
-/

@[expose] public section

noncomputable section

namespace CoreLean

open SequenceIndex SequenceAverages MultiscaleAverages GaugeGroup LieSpace WilsonLoop
open scoped RealInnerProductSpace

variable {N : ℕ} {G : GaugeGroup N} (hG : G.LieInput)

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

namespace Lattices.SeqDom.IsFull

variable {S : SeqDom} {p : ℕ} (h : S.IsFull p)

include h

/-- **The real part of the pairing of the layers of a full sequence with a `𝔤`-valued function**
is `a_p⁴` times the scalar product with the projection to `𝔤`: every bond has the spacing `a_p`
(`ac_eq`). -/
theorem re_pairLB_valL2 (f : LieSpace.L2 hG (LBond S)) (A : LBond S → Mat) :
    (pairLB S N (valL2 hG (LBond S) f) A).re =
      sp S.L S.k p ^ 4 * ⟪f, projL2 hG (LBond S) A⟫ := by
  simpa only [pairLB, CriticalConcrete.pairF, h.ac_eq] using
    re_wpair_const_valL2_proj hG (sp S.L S.k p ^ 4) f A

variable {L m : ℕ} (e : nn (hS S) S.mT S.k p = L * m)

/-- **The embedding of a `𝔤`-valued form of the unit lattice into the layers of a full sequence is
`𝔤`-valued**: its values are `a_p⁻¹` times values of the form (`layerEmbed_apply`). -/
theorem layerEmbed_valForm1L2_mem [NeZero (L * m)] (f : LieSpace.L2 hG (Fin 4 × Site (L * m)))
    (c : LBond S) : layerEmbed S p e (valForm1L2 hG (L * m) f) c ∈ G.lie := by
  rw [h.layerEmbed_apply, ← Complex.ofReal_inv, Complex.coe_smul]
  exact (G.mem_lieSubmodule hG).1 <|
    (G.lieSubmodule hG).smul_mem _ ((G.mem_lieSubmodule hG).2 (valForm1L2_apply_mem _ _ _))

variable [NeZero (L * m)] [NeZero (nn (hS S) S.mT S.k p)]

/-- **The operator of the real part of the form `(B, B') ↦ ⟨B, T B'⟩` of the unit lattice on a
full sequence of the order `p`** (the first term of Core `eq:unit-form`, with `T` an operator of
the functions on the bonds of the layers): `⟪M f, f'⟫ = a_p² ⟪ι f, T_ℝ (ι f')⟫`, with `T_ℝ` the
compression of `T` to the `𝔤`-valued functions and `ι` the transport of the forms of the unit
lattice to the bonds of the layer (`lbondL2`, `castForm1L2`).  The embedding is `a_p⁻¹ ι`
(`projL2_layerEmbed_valForm1L2`) and preserves the `𝔤`-valued forms
(`layerEmbed_valForm1L2_mem`), and the pairing is `a_p⁴` times the scalar product
(`re_pairLB_valL2`). -/
theorem inner_reFormL2Operator_compl₁₂_layerEmbed (T : Module.End ℂ (LBond S → Mat))
    (f f' : LieSpace.L2 hG (Fin 4 × Site (L * m))) :
    ⟪reFormL2Operator hG ((pairLB S N).compl₁₂ (layerEmbed S p e) (T ∘ₗ layerEmbed S p e)) f,
        f'⟫ =
      sp S.L S.k p ^ 2 * ⟪(h.lbondL2 hG).symm (castForm1L2 hG e.symm f),
        compressL2 hG (T.restrictScalars ℝ) ((h.lbondL2 hG).symm (castForm1L2 hG e.symm f'))⟫ := by
  have hW (g : LieSpace.L2 hG (Fin 4 × Site (L * m))) :
      projL2 hG (LBond S) (layerEmbed S p e (valForm1L2 hG (L * m) g)) =
        (sp S.L S.k p)⁻¹ • (h.lbondL2 hG).symm (castForm1L2 hG e.symm g) :=
    LinearMap.congr_fun (h.projL2_layerEmbed_valForm1L2 e hG) g
  have hv (g : LieSpace.L2 hG (Fin 4 × Site (L * m))) :
      layerEmbed S p e (valForm1L2 hG (L * m) g) =
        valL2 hG (LBond S) ((sp S.L S.k p)⁻¹ • (h.lbondL2 hG).symm (castForm1L2 hG e.symm g)) := by
    rw [← hW, valL2_projL2_of_mem (h.layerEmbed_valForm1L2_mem hG e g)]
  have hp : sp S.L S.k p ≠ 0 := (Lattices.sp_pos (k := S.k) S.Lpos p).ne'
  rw [inner_reFormL2Operator_apply, LinearMap.compl₁₂_apply, LinearMap.comp_apply, hv f, hv f',
    h.re_pairLB_valL2, ← LinearMap.restrictScalars_apply ℝ T, ← compressL2_apply, map_smul,
    inner_smul_left, inner_smul_right]
  simp only [conj_trivial]
  field_simp

end Lattices.SeqDom.IsFull

end CoreLean
