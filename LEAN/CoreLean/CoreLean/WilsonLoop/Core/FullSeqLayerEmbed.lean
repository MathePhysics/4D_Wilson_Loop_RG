module

public import CoreLean.WilsonLoop.Core.FullSeqAverageOne
public import CoreLean.WilsonLoop.Core.LevelOperatorsCast
public import CoreLean.WilsonLoop.Core.UnitForm

/-!
# The embedding of the forms of the unit lattice on a full sequence

The form of the unit lattice of a step (Core `def:unit-form`) regards a form `B` of the unit
lattice as the function on the bonds of the layers of the old sequence which is `a_p⁻¹ B` on the
layer `p` and zero elsewhere (`WilsonLoop.layerEmbed`).  On a full sequence of the order `p`
(`Lattices.SeqDom.IsFull`) every bond of the layers lies on the layer `p`, and the bonds of the
layers are the bonds of `T^{(p)}` (`lbondEquiv`): the embedding is `a_p⁻¹` times the reading of
the bonds of `T^{(p)}` on the unit lattice along the equality of the sizes
(`IsFull.layerEmbed_apply`).  On the `𝔤`-valued `ℓ²` forms it is `a_p⁻¹` times the transport of
the sizes (`LieSpace.castForm1L2`) followed by the isometry of the bonds (`lbondL2`)
(`IsFull.projL2_layerEmbed_valForm1L2`).

## Main statements

* `Lattices.SeqDom.IsFull.layerEmbed_apply`: `(layerEmbed B)(c) = a_p⁻¹ B(lbondEquiv c)`, the
  site read on the unit lattice.
* `Lattices.SeqDom.IsFull.projL2_layerEmbed`: the embedding commutes with the projections onto the
  `𝔤`-valued functions, up to `a_p⁻¹`.
* `Lattices.SeqDom.IsFull.projL2_layerEmbed_valForm1L2`: on the `𝔤`-valued `ℓ²` forms the
  embedding is `a_p⁻¹ lbondL2⁻¹ ∘ castForm1L2`.

## References

* Core `def:unit-form` ("a function `B` on `𝖻(𝒪)` [is] regarded as the function on the bonds of
  the layers"), `def:landau-operators`(ii).
-/

@[expose] public section

noncomputable section

namespace CoreLean

open SequenceIndex SequenceAverages MultiscaleAverages GaugeGroup LieSpace WilsonLoop

variable {N : ℕ}

namespace Lattices.SeqDom.IsFull

variable {S : SeqDom} {p : ℕ} (h : S.IsFull p) {L m : ℕ} (e : nn (hS S) S.mT S.k p = L * m)

include h

/-- **The embedding of the forms of the unit lattice on a full sequence of the order `p`**: at a
bond `c` of the layers, `(layerEmbed B)(c) = a_p⁻¹ B(μ, x)` with `(μ, x) = lbondEquiv c` the bond
of `T^{(p)}`, its site read on the unit lattice along `e` (`layerEmbed_apply_of_scale_eq`, every
bond lying on the layer `p`). -/
theorem layerEmbed_apply (B : Form1 N (L * m)) (c : LBond S) :
    layerEmbed S p e B c =
      ((sp S.L S.k p : ℝ) : ℂ)⁻¹ • B (h.lbondEquiv c).1 ((h.lbondEquiv c).2.cast e) :=
  layerEmbed_apply_of_scale_eq B (h.scale_eq c)

variable {G : GaugeGroup N} (hG : G.LieInput) [NeZero (L * m)]
  [NeZero (nn (hS S) S.mT S.k p)]

/-- **On a full sequence of the order `p` the embedding commutes with the projections onto the
`𝔤`-valued functions**, up to `a_p⁻¹` (Core `def:unit-form`): the projection of the embedding of any
`1`-form is `a_p⁻¹` times the projection of the form, transported to `T^{(p)}` along the equality of
the sizes and read on the bonds of the layers. -/
theorem projL2_layerEmbed (A : Form1 N (L * m)) :
    projL2 hG (LBond S) (layerEmbed S p e A) =
      (sp S.L S.k p)⁻¹ • (h.lbondL2 hG).symm (castForm1L2 hG e.symm (projForm1L2 hG _ A)) := by
  refine PiLp.ext fun c ↦ ?_
  rw [ofLp_projL2_apply, h.layerEmbed_apply, ← Complex.ofReal_inv, Complex.coe_smul, map_smul]
  simp only [lbondEquiv_apply, LinearIsometryEquiv.piLpCongrLeft_symm, PiLp.smul_apply,
    LinearIsometryEquiv.ofLp_piLpCongrLeft_apply, Equiv.symm_symm, castForm1L2_apply,
    Site.bondCastEquiv_symm, Site.bondCastEquiv_apply, ofLp_projForm1L2_apply]

/-- **On the `𝔤`-valued `ℓ²` forms the embedding of a full sequence of the order `p` is
`a_p⁻¹ lbondL2⁻¹ ∘ castForm1L2`** (`projL2_layerEmbed`). -/
theorem projL2_layerEmbed_valForm1L2 :
    projL2 hG (LBond S) ∘ₗ (layerEmbed S p e).restrictScalars ℝ ∘ₗ valForm1L2 hG (L * m) =
      (sp S.L S.k p)⁻¹ • ((h.lbondL2 hG).symm.toLinearEquiv.toLinearMap ∘ₗ
        (castForm1L2 hG e.symm).toLinearEquiv.toLinearMap) :=
  LinearMap.ext fun f ↦ (h.projL2_layerEmbed e hG _).trans (by rw [projForm1L2_valForm1L2]; rfl)

end Lattices.SeqDom.IsFull

end CoreLean
