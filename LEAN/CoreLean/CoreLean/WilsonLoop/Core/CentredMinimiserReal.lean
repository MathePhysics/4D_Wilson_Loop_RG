module

public import CoreLean.WilsonLoop.Core.CentredMinimiserMove
public import CoreLean.WilsonLoop.Core.ComplexAxialMinimiserReal

/-!
# The minimiser about a centre at real data

The configurations of `def:wilson-part` and of the chain are minimisers `U^{ax}_W(𝖣)` in the axial
gauge about a centre (`DomainSeq.centredMinimiser`), which are functions of complex data `𝖣`.  At
regular data with values in `G` near those of the centre, the configuration is the minimal
configuration with values in `G`, and does not depend on the centre (Core,
`Continuum Limit Drafts/BALABAN_CORE.tex`, the remark after `def:chain-pair`).

## Main statements

* `DomainSeq.IsRegularCentre.exists_complexAxialMinimiser_eq`: the minimiser at regular data with
  values in `G`, where it is defined, is a gauge field, and on the support the axial minimiser for
  these data.
* `DomainSeq.IsRegularCentre.exists_centredMinimiser_eq`: the same for the minimiser about a centre,
  which reads its data in the support only.

## Implementation notes

`DomainSeq.complexAxialMinimiser_toLayer` is the statement on the support.  That the values are in
`G` off the support too is used where a configuration is read on a set which the support does not
contain.

## References

* Core, `def:chain-pair`(ii) and the remark after it, `eq:localised-minimiser`, `cor:chain-gauged`.
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {S : Scales} {e : ℕ}
  {he : e ≤ S.mT} {R : ℕ} [NeZero R] {D : DomainSeq S e he R}

namespace DomainSeq.IsRegularCentre

variable {r : ℝ} {hr : G.IsLogRadius r} {hG : G.LieInput} {W : Finset (Site S.size)}
  {a₀v a₁v B₃ : ℝ} {Z : MinimiserCentre G S}

/-- **The minimiser at real data is the axial minimiser** (Core, the remark after `def:chain-pair`:
"for data with values in `G` the configuration of (ii) is the minimal configuration for `𝖣` which is
in the axial gauge, … and it does not depend on `𝖣^r`").  Let `Z` be a regular centre on `W` and `V`
data with values in `G`, regular on `W`, at which the minimiser formed about `Z` is defined.  Then
it is a gauge field `c` with values in `G` on the whole torus, and on `W` it is the minimal
configuration for `V` in the axial gauge. -/
theorem exists_complexAxialMinimiser_eq (hZ : D.IsRegularCentre hr hG W a₀v a₁v Z)
    (H : D.MinimiserUniquenessHyp hr W hG a₀v a₁v B₃) (hW : D.HasCollar W) {V : Data G S}
    (hV : IsRegularData hr D W V a₁v)
    (hdef : D.IsComplexAxialMinimiserDefined hG W a₀v Z.data Z.field Z.radius Z.bound
      (V.toLayer D)) :
    ∃ c : GField G S.size,
      D.complexAxialMinimiser hG W Z.data Z.field Z.radius Z.bound (V.toLayer D) = c.toConfig ∧
      SupportField.restrict W c =
        axialMinimiser hr D W hG (TransportRule.mean S hr hG) a₀v a₁v V := by
  have hu (c : SequenceIndex.LBond D.toSeqDom) := G.unitary _ (V.toLayer_mem D c)
  refine ⟨fun μ x ↦ ⟨_, hdef.complexAxialMinimiser_mem hu μ x⟩, rfl, funext fun b ↦ Subtype.ext ?_⟩
  exact complexAxialMinimiser_toLayer H hW hZ.isBase hZ.isRegularData hZ.restrict_field hV
    (hdef.layerRows_mem_rowPolydisc hu) hdef.norm_mul_inv_sub_one_lt b.2

/-- **The minimiser about a regular centre at real data is the axial minimiser** (Core, the remark
after `def:chain-pair`): the statement of `exists_complexAxialMinimiser_eq` for the minimiser about
the centre `Z` at complex data `V` which have the values of data `V'` with values in `G` on the
bonds of the layers with both ends in `W`.  Nothing is asked of `V` elsewhere. -/
theorem exists_centredMinimiser_eq (hZ : D.IsRegularCentre hr hG W a₀v a₁v Z)
    (H : D.MinimiserUniquenessHyp hr W hG a₀v a₁v B₃) (hW : D.HasCollar W) {V : ComplexData N S}
    {V' : Data G S} (hVV' : ∀ i hi, ∀ b ∈ D.layerBonds i hi, b ∈ S.bondsWithin i hi W →
      V i b.1 b.2 = V' i b.1 b.2)
    (hV' : IsRegularData hr D W V' a₁v) (hdef : D.IsCentredMinimiserDefined hG W a₀v Z V) :
    ∃ c : GField G S.size, D.centredMinimiser hG W Z V = c.toConfig ∧
      SupportField.restrict W c =
        axialMinimiser hr D W hG (TransportRule.mean S hr hG) a₀v a₁v V' := by
  have heq : (Data.piecewise (fun i hi ↦ S.bondsWithin i hi W) V' Z.data).EqOnLayers D W V' :=
    ⟨fun i hi b _ h₁ h₂ ↦ Data.piecewise_apply_of_mem hi (Scales.mem_bondsWithin.2 ⟨h₁, h₂⟩)⟩
  have hiff {ε : ℝ} := heq.isRegularData_iff_of_containsPlaquetteBlocks (hr := hr) (ε₁ := ε)
    H.two_mul_L_le (hW.containsPlaquetteBlocks H.two_mul_L_le)
  have e : (ComplexData.piecewise (fun i hi ↦ S.bondsWithin i hi W) V Z.data.toComplex).toLayer D =
      (Data.piecewise (fun i hi ↦ S.bondsWithin i hi W) V' Z.data).toLayer D := by
    rw [← ComplexData.toLayer_toComplex, Data.toComplex_piecewise]
    refine ComplexData.toLayer_eq_toLayer_iff.2 fun i hi b hb ↦ ?_
    by_cases hbW : b ∈ S.bondsWithin i hi W
    · rw [ComplexData.piecewise_apply_of_mem hi hbW, ComplexData.piecewise_apply_of_mem hi hbW]
      exact hVV' i hi b hb hbW
    · rw [ComplexData.piecewise_apply_of_notMem hi hbW,
        ComplexData.piecewise_apply_of_notMem hi hbW]
  rw [IsCentredMinimiserDefined, e] at hdef
  rw [centredMinimiser, e, ← heq.axialMinimiser_eq_of_containsLayerBlocks hiff
    (hW.containsLayerBlocks H.two_mul_L_le) hW.Ω_one_subset]
  exact hZ.exists_complexAxialMinimiser_eq H hW (hiff.2 hV') hdef

end DomainSeq.IsRegularCentre

end CoreLean.WilsonLoop
