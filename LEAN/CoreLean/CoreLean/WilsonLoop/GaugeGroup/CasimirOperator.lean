module

public import CoreLean.WilsonLoop.GaugeGroup.ExpChartGenerates
public import CoreLean.WilsonLoop.GaugeGroup.LieDifferential
public import CoreLean.WilsonLoop.GaugeGroup.Schur

/-!
# The Casimir operator of a representation, and the Casimir number

For a unitary representation `π` of `G` and an orthonormal basis `(t_α)` of `𝔤` (for the scalar
product `Y ⋅ Z = tr(YZ)`), the *Casimir operator* is `∑_α π_*(t_α)²`.  It does not depend on the
basis, and it commutes with `π(G)`: conjugating by `π(g)` replaces the basis `(t_α)` by the
orthonormal basis `(Ad_g t_α)` (`π(g) π_*(t) π(g)⁻¹ = π_*(Ad_g t)`).  For an irreducible `π` it is
therefore a scalar by Schur's lemma, and the scalar is its normalised trace, the Casimir number
`C₂(π) = ∑_α tr(π_*(t_α)²)` (`UnitaryRep.casimirNumber`).  This is the first identity of [WL]
`eq:casimir-number`.

The Casimir number is a sum of squared Hilbert–Schmidt norms of the Hermitian matrices
`π_*(t_α)`, so `C₂(π) ≥ 0`, with equality only if `π_* = 0` on `𝔤`.  In that case `π` is trivial
on the exponentials `e^{iX}`, which generate a compact connected `G`: so `C₂(π) > 0` for a
nontrivial `π`.

## Main definitions

* `CoreLean.WilsonLoop.UnitaryRep.casimirOperator π hG`: the Casimir operator `∑_α π_*(t_α)²`,
  summed over the standard orthonormal basis of `𝔤`.

## Main statements

* `CoreLean.WilsonLoop.UnitaryRep.casimirOperator_eq_sum`: the Casimir operator is `∑_α π_*(t_α)²`
  for every orthonormal basis `(t_α)` of `𝔤`.
* `CoreLean.WilsonLoop.UnitaryRep.Ad_casimirOperator`, `UnitaryRep.commute_casimirOperator`: it
  commutes with `π(G)`.
* `CoreLean.WilsonLoop.Irrep.casimirOperator_eq_smul_one`: **the first identity of [WL]
  `eq:casimir-number`**: `∑_α π_*(t_α)² = C₂(π) 1`.
* `CoreLean.WilsonLoop.UnitaryRep.casimirNumber_nonneg`, `UnitaryRep.casimirNumber_pos_iff`:
  `C₂(π) ≥ 0`, and `C₂(π) > 0` if and only if `π_* ≠ 0` on `𝔤`.
* `CoreLean.WilsonLoop.UnitaryRep.casimirNumber_pos`: **`C₂(π) > 0` for a nontrivial `π`** of a
  compact connected `G`.

## Implementation notes

* The independence of the basis is `OrthonormalBasis.sum_apply_self_eq`, for the
  real bilinear map `(Y, Z) ↦ π_*(Y) π_*(Z)` with values in the matrices: its linear forms are
  traces relative to the scalar product, which do not depend on a basis.  [WL] argues with the
  invariance of `∑_α t_α ⊗ t_α` under orthogonal changes of basis.
* Schur's lemma is `Irrep.exists_eq_smul_one_of_commute`.
* The statements are for every continuous unitary representation `π : UnitaryRep G n`, except
  `Irrep.casimirOperator_eq_smul_one`, the only one which uses irreducibility.

## References

* [WL] `eq:casimir-number` and its proof.
-/

@[expose] public section

open Complex

open scoped Matrix

noncomputable section

namespace CoreLean

namespace WilsonLoop

namespace UnitaryRep

open GaugeGroup.LieSpace

variable {N : ℕ} {G : GaugeGroup N} {n : ℕ} (π : UnitaryRep G n) (hG : G.LieInput)

/-! ### The Casimir operator -/

/-- **The Casimir operator** ([WL] `eq:casimir-number`): `∑_α π_*(t_α)²`, summed over the
standard orthonormal basis `(t_α)` of `𝔤`; it is the same sum for every orthonormal basis
(`UnitaryRep.casimirOperator_eq_sum`). -/
def casimirOperator : Matrix (Fin n) (Fin n) ℂ :=
  ∑ α, π.complexDifferential hG (val (stdOrthonormalBasis ℝ (GaugeGroup.LieSpace hG) α)) ^ 2

/-- **The Casimir operator is `∑_α π_*(t_α)²` for every orthonormal basis `(t_α)` of `𝔤`**
([WL] `eq:casimir-number` (proof): "the sum does not depend on the orthonormal basis"). -/
theorem casimirOperator_eq_sum {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ (GaugeGroup.LieSpace hG)) :
    π.casimirOperator hG = ∑ α, π.complexDifferential hG (val (b α)) ^ 2 := by
  have h := OrthonormalBasis.sum_apply_self_eq
    ((LinearMap.mul ℝ (Matrix (Fin n) (Fin n) ℂ)).compl₁₂
      ((π.complexDifferential hG).toLinearMap.restrictScalars ℝ ∘ₗ val)
      ((π.complexDifferential hG).toLinearMap.restrictScalars ℝ ∘ₗ val))
    (stdOrthonormalBasis ℝ (GaugeGroup.LieSpace hG)) b
  simpa [casimirOperator, sq] using h

/-- **The Casimir operator is invariant under `π(G)`**: `π(g) C π(g)⁻¹ = C`, since `π(g) π_*(t)
π(g)⁻¹ = π_*(Ad_g t)` and `(Ad_g t_α)` is again an orthonormal basis. -/
theorem Ad_casimirOperator (g : G.carrier) :
    Ad (π.toGL g) (π.casimirOperator hG) = π.casimirOperator hG := by
  set b := stdOrthonormalBasis ℝ (GaugeGroup.LieSpace hG)
  have hAd (X : Matrix (Fin n) (Fin n) ℂ) :
      Ad (π.toGL g) (X ^ 2) = Ad (π.toGL g) X ^ 2 := by
    simp only [Ad, sq, Matrix.mul_assoc, Units.inv_mul_cancel_left]
  conv_rhs => rw [π.casimirOperator_eq_sum hG (b.map (adHom hG g))]
  rw [casimirOperator, Ad_sum]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [hAd, ← π.complexDifferential_Ad hG g (G.lie_subset_lieC (GaugeGroup.LieSpace.val_mem _)),
    OrthonormalBasis.map_apply]
  rfl

/-- **The Casimir operator commutes with `π(G)`** ([WL] `eq:casimir-number` (proof)). -/
theorem commute_casimirOperator (g : G.carrier) :
    Commute (π.casimirOperator hG) (π g : Matrix (Fin n) (Fin n) ℂ) := by
  have h := π.Ad_casimirOperator hG g
  rw [Ad] at h
  rw [Commute, SemiconjBy, ← coe_toGL]
  conv_lhs => rw [← h]
  simp only [Matrix.mul_assoc, Units.inv_mul, Matrix.mul_one]

/-- The normalised trace of the Casimir operator is the Casimir number:
`tr(∑_α π_*(t_α)²) = C₂(π)` ([WL] `eq:casimir-number` (proof)). -/
theorem ntr_casimirOperator : ntr (π.casimirOperator hG) = π.casimirNumber hG := by
  rw [casimirOperator, ntr_sum, π.casimirNumber_eq_sum hG (stdOrthonormalBasis ℝ _)]

/-! ### Positivity of the Casimir number -/

/-- `C₂(π) = ∑_α |π_*(t_α)|²`, a sum of squared Hilbert–Schmidt norms, for every orthonormal
basis `(t_α)` of `𝔤`. -/
theorem casimirNumber_eq_sum_hs2 {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ (GaugeGroup.LieSpace hG)) :
    π.casimirNumber hG = ∑ α, hs2 (π.complexDifferential hG (val (b α))) :=
  LinearMap.BilinForm.relTrace_innerₗ_eq_sum _ b

/-- **`C₂(π) ≥ 0`.** -/
theorem casimirNumber_nonneg : 0 ≤ π.casimirNumber hG := by
  rw [π.casimirNumber_eq_sum_hs2 hG (stdOrthonormalBasis ℝ _)]
  exact Finset.sum_nonneg fun α _ ↦ hs2_nonneg _

/-- **`C₂(π) > 0` if and only if `π_* ≠ 0` on `𝔤`.** -/
theorem casimirNumber_pos_iff :
    0 < π.casimirNumber hG ↔
      ∃ X : GaugeGroup.LieSpace hG, π.complexDifferential hG (val X) ≠ 0 := by
  set b := stdOrthonormalBasis ℝ (GaugeGroup.LieSpace hG)
  set f : GaugeGroup.LieSpace hG →ₗ[ℝ] Matrix (Fin n) (Fin n) ℂ :=
    (π.complexDifferential hG).toLinearMap.restrictScalars ℝ ∘ₗ val
  rw [(π.casimirNumber_nonneg hG).lt_iff_ne', ne_eq, π.casimirNumber_eq_sum_hs2 hG b,
    Finset.sum_eq_zero_iff_of_nonneg fun α _ ↦ hs2_nonneg _]
  constructor
  · exact fun h ↦ not_forall.1 fun hX ↦ h fun α _ ↦ by simp [hX, hs2, ntr]
  · rintro ⟨X, hX⟩ h
    have hf : f = 0 := b.toBasis.ext fun α ↦ by
      simpa [f] using traceForm_self_eq_zero (N := n) (h α (Finset.mem_univ _))
    exact hX (LinearMap.congr_fun hf X)

/-- **If `π_*` vanishes on `𝔤`, then `π` is trivial** on a compact connected `G`: `π` is then
trivial on the exponentials `e^{iX}` (`UnitaryRep.apply_expChart_smul`), which generate `G`
(`GaugeGroup.LieSpace.monoidHom_ext_expChart`). -/
theorem eq_one_of_complexDifferential_eq_zero [CompactSpace G.carrier]
    [ConnectedSpace G.carrier] (h : ∀ X : GaugeGroup.LieSpace hG,
      π.complexDifferential hG (val X) = 0) : π = 1 := by
  refine ContinuousMonoidHom.toMonoidHom_injective <|
    monoidHom_ext_expChart (hG := hG) fun X ↦ Subtype.ext ?_
  have hd : π.differentialₗ hG X = 0 := by
    have := h X
    rwa [π.complexDifferential_of_mem_lie hG (GaugeGroup.LieSpace.val_mem X), smul_eq_zero,
      neg_eq_zero, or_iff_right I_ne_zero, ← differentialₗ_apply] at this
  have := π.apply_expChart_smul hG X 1
  rw [one_smul, one_smul, hd, NormedSpace.exp_zero] at this
  exact this

/-- **`C₂(π) > 0` for a nontrivial `π`** ([WL] `eq:casimir-number`): for a compact connected
`G` and `π ≠ 1`, as the source assumes (the group of [WL] is compact and connected). -/
theorem casimirNumber_pos [CompactSpace G.carrier] [ConnectedSpace G.carrier]
    (hπ : π ≠ 1) : 0 < π.casimirNumber hG := by
  exact (π.casimirNumber_pos_iff hG).2 <| not_forall.1 fun h ↦
    hπ (π.eq_one_of_complexDifferential_eq_zero hG h)

end UnitaryRep

namespace Irrep

variable {N : ℕ} {G : GaugeGroup N} (π : Irrep G) (hG : G.LieInput)

/-- **The first identity of [WL] `eq:casimir-number`**: for an irreducible `π`,
`∑_α π_*(t_α)² = C₂(π) 1` (Schur's lemma, `Irrep.eq_ntr_smul_one_of_commute`, applied to the
Casimir operator of `π.toUnitaryRep`, which commutes with `π(G)`). -/
theorem casimirOperator_eq_smul_one :
    π.toUnitaryRep.casimirOperator hG = (π.toUnitaryRep.casimirNumber hG : ℂ) • 1 := by
  rw [← UnitaryRep.ntr_casimirOperator]
  exact π.eq_ntr_smul_one_of_commute (π.toUnitaryRep.commute_casimirOperator hG)

end Irrep

end WilsonLoop

end CoreLean
