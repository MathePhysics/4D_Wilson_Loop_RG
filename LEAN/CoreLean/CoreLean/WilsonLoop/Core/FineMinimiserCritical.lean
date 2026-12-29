module

public import CoreLean.WilsonLoop.Core.CurvaturePairing
public import CoreLean.WilsonLoop.Core.FineMinimiser

/-!
# The critical points of `⟨∂A, ∂A⟩` under the constraint `Q_k A = B`

Supplement `S-lem:alias-summability`(i) gives a minimiser of `⟨∂A, ∂A⟩` among the fields `A` of
the fine lattice with `Q_k A = B` (`Scales.minimiserField`).  The energy is a positive semidefinite
quadratic form and the constraint is affine, so the minimisers are exactly the critical points,
`⟨∂A, ∂δ⟩ = 0` for every `δ` with `Q_k δ = 0` (`isMinOn_curvatureEnergy_iff`).  This file reads
that for the averages, with the constraint taken up to a gradient: the gradients of `T^{(k)}` are
the averages of gradients of the fine lattice (`Scales.exists_levelAverage_bondGradient_eq`, the
block means being onto), and the gradients are orthogonal to everything; so a critical field `A`
with `Q_k A = B + dμ` is `minimiserField B` up to a gradient
(`Scales.exists_eq_minimiserField_add_bondGradient`).  It also transfers the criticality between
the fields with values in a finite-dimensional real inner product space `E` and the real fields,
the averages acting on the components alike: from a linear map `T` of the fields with values in
`E` to its scalar part (`Scales.curvaturePairing_piScalarPart_eq_zero`), and from a linear map of
the real fields to its extension (`Scales.curvaturePairing_piExtend_eq_zero`), the complex fields
being `E = ℂ`.

## Main statements

* `Scales.levelBlockMean_comp_cubeOf`: the block mean of a function constant on the blocks is the
  function, so the block means are onto.
* `Scales.exists_levelAverage_bondGradient_eq`: every gradient of `T^{(i)}` is `Q_i dλ`.
* `Scales.curvaturePairing_minimiserField_eq_zero`: the minimiser is critical.
* `Scales.exists_eq_minimiserField_add_bondGradient`: a critical field `A` with
  `Q_k A = B + dμ` is `minimiserField B + dω`.
* `Scales.curvaturePairing_piScalarPart_eq_zero`, `Scales.curvaturePairing_piExtend_eq_zero`: the
  criticality of the scalar part of a linear map, and of the extension of a linear map.

## References

* Supplement `S-lem:alias-summability`(i), the proof of `S-lem:top-taylor` ("The gauge
  parameter").
* Core `prop:momentum-space`(iv), `prop:relative-average-order`(v).
-/

@[expose] public section

open Finset LinearMap
open scoped InnerProductSpace

noncomputable section

namespace CoreLean.WilsonLoop

namespace Scales

variable {S : Scales} {i : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- **The block mean of a function constant on the blocks is the function**: for a function `l` of
the sites of `T^{(i)}`, the block mean (`levelBlockMean`) of `x ↦ l(y(x))`, `y(x)` the block of the
fine site `x` (`CubeGrid.cubeOf`), is `l`; so the block means are onto. -/
theorem levelBlockMean_comp_cubeOf (hi : i ≤ S.mT + S.k) (l : Site (S.cellNum i) → E) :
    S.levelBlockMean E i hi (fun x ↦ l ((S.grid i hi).cubeOf x)) = l := by
  funext y
  have hc : ∀ x : BlockPaths.Pts (Blocks.half S.L i),
      (S.grid i hi).cubeOf (LatticePaths.ofs (S.levelEmbedding i hi y)
        (BlockPaths.offP (Blocks.half S.L i) x)) = y := fun x ↦ by
    refine CubeGrid.mem_sites.1 (mem_siteBox.2 (Blocks.dinf_le_iff.2 fun σ ↦ ?_))
    simp only [levelEmbedding, LatticePaths.ofs, Pi.add_apply, add_sub_cancel_left]
    refine (Blocks.cd_intCast_le _).trans ?_
    have := BlockPaths.offP_inM (Blocks.half S.L i) x σ
    rw [grid_side]
    change _ ≤ Blocks.half S.L i
    omega
  rw [levelBlockMean, blockMean_apply]
  simp only [hc, sum_const, card_univ, BlockPaths.card_pts]
  rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, Nat.cast_pow,
    inv_mul_cancel₀ (pow_ne_zero _ (Nat.cast_ne_zero.2 (by omega))), one_smul]

/-- **Every gradient of `T^{(i)}` is the average of a gradient of the fine lattice**:
`dμ = Q_i dλ` with `λ = L^i (μ ∘ y)`, `y(x)` the block of `x`
(`levelAverage_bondGradient`, `levelBlockMean_comp_cubeOf`). -/
theorem exists_levelAverage_bondGradient_eq (hi : i ≤ S.mT + S.k) (μ : Site (S.cellNum i) → E) :
    ∃ l : Site S.size → E, S.levelAverage E i hi (bondGradient E l) = bondGradient E μ := by
  refine ⟨(((S.L ^ i : ℕ) : ℝ)) • fun x ↦ μ ((S.grid i hi).cubeOf x), ?_⟩
  rw [levelAverage_bondGradient, map_smul, levelBlockMean_comp_cubeOf, map_smul, smul_smul,
    inv_mul_cancel₀ (Nat.cast_ne_zero.2 (pow_pos S.L_pos i).ne'), one_smul]

variable {k : ℕ}

/-- **The minimiser is critical** (Supplement `S-lem:alias-summability`(i)): `minimiserField B`
minimises `⟨∂A, ∂A⟩` under `Q_k A = B` (`isMinOn_curvatureEnergy_minimiserField`), so
`⟨∂ minimiserField B, ∂δ⟩ = 0` for every complex field `δ` with `Q_k δ = 0`
(`isMinOn_curvatureEnergy_iff`). -/
theorem curvaturePairing_minimiserField_eq_zero (hk : k ≤ S.mT + S.k)
    (B : Fin 4 × Site (S.cellNum k) → ℂ) {δ : Fin 4 × Site S.size → ℂ}
    (hδ : S.levelAverage ℂ k hk δ = 0) :
    curvaturePairing ℂ (S.minimiserField k B) δ = 0 := by
  have h : IsMinOn curvatureEnergy {A | S.levelAverage ℂ k hk A =
      S.levelAverage ℂ k hk (S.minimiserField k B)} (S.minimiserField k B) := by
    rw [S.levelAverage_minimiserField hk B]
    exact S.isMinOn_curvatureEnergy_minimiserField hk B
  exact (isMinOn_curvatureEnergy_iff _ _).1 h δ hδ

/-- **A critical field under `Q_k A = B` up to a gradient is the minimiser up to a gradient**: if
`⟨∂A, ∂δ⟩ = 0` for every complex field `δ` with `Q_k δ = 0`, and `Q_k A = B + dμ` for a function
`μ` of the sites of `T^{(k)}`, then `A = minimiserField B + dω` for a function `ω` of the fine
sites.  With `dμ = Q_k dλ` (`exists_levelAverage_bondGradient_eq`), `A - dλ` is critical with
`Q_k (A - dλ) = B`, so it minimises (`isMinOn_curvatureEnergy_iff`), and two minimisers differ by a
gradient (`exists_eq_add_bondGradient_of_isMinOn`). -/
theorem exists_eq_minimiserField_add_bondGradient (hk : k ≤ S.mT + S.k)
    {A : Fin 4 × Site S.size → ℂ} {B : Fin 4 × Site (S.cellNum k) → ℂ}
    (hA : ∀ δ, S.levelAverage ℂ k hk δ = 0 → curvaturePairing ℂ A δ = 0)
    {μ : Site (S.cellNum k) → ℂ} (hQ : S.levelAverage ℂ k hk A = B + bondGradient ℂ μ) :
    ∃ ω : Site S.size → ℂ, A = S.minimiserField k B + bondGradient ℂ ω := by
  obtain ⟨l, hl⟩ := S.exists_levelAverage_bondGradient_eq hk μ
  have hQ' : S.levelAverage ℂ k hk (A - bondGradient ℂ l) = B := by
    rw [map_sub, hQ, hl, add_sub_cancel_right]
  have hmin : IsMinOn curvatureEnergy {A' | S.levelAverage ℂ k hk A' = B}
      (A - bondGradient ℂ l) := by
    have h := (isMinOn_curvatureEnergy_iff (S.levelAverage ℂ k hk) (A - bondGradient ℂ l)).2
      fun δ hδ ↦ by rw [map_sub, LinearMap.sub_apply, hA δ hδ,
        curvaturePairing_bondGradient_left, sub_zero]
    rwa [hQ'] at h
  obtain ⟨l', hl'⟩ := S.exists_eq_add_bondGradient_of_isMinOn hk
    (S.levelAverage_minimiserField hk B) hQ' (S.isMinOn_curvatureEnergy_minimiserField hk B) hmin
  exact ⟨l' + l, by rw [map_add, ← add_assoc, ← hl', sub_add_cancel]⟩

/-! ### The criticality on the components -/

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- **The criticality of the scalar part of a linear map**: if a linear map `T` of the fields with
values in a finite-dimensional real inner product space `F` takes its values among the critical
fields of `Q_k`, `⟨∂T B, ∂δ⟩ = 0` whenever `Q_k δ = 0`, then so does its scalar part
(`LinearMap.piScalarPart`) on the real fields: the pairing of the scalar part is a normalised
trace of pairings of `T` (`curvaturePairing_piScalarPart`), and `Q_k` acts on the components alike
(`comp_levelAverage`). -/
theorem curvaturePairing_piScalarPart_eq_zero (hk : k ≤ S.mT + S.k) {β : Type*}
    {T : (β → F) →ₗ[ℝ] (Fin 4 × Site S.size → F)}
    (hT : ∀ B δ, S.levelAverage F k hk δ = 0 → curvaturePairing F (T B) δ = 0) (v : β → ℝ)
    {δ : Fin 4 × Site S.size → ℝ} (hδ : S.levelAverage ℝ k hk δ = 0) :
    curvaturePairing ℝ (piScalarPart T v) δ = 0 := by
  rw [curvaturePairing_piScalarPart (stdOrthonormalBasis ℝ F)]
  refine mul_eq_zero_of_right _ (sum_eq_zero fun j _ ↦ hT _ _ ?_)
  have h := S.comp_levelAverage (LinearMap.toSpanSingleton ℝ F (stdOrthonormalBasis ℝ F j)) hk δ
  rw [hδ] at h
  exact h.symm.trans (funext fun b ↦ by simp)

/-- **The criticality of the extension of a linear map**: if a linear map `A` of the real fields
takes its values among the critical fields of `Q_k`, then so does its extension `A ⊗ id_F`
(`LinearMap.piExtend`) on the fields with values in a finite-dimensional real inner product space
`F`, for instance the complexification (`F = ℂ`): the pairing of the extension is the sum over the
components (`curvaturePairing_piExtend`), and `Q_k` acts on the components alike
(`comp_levelAverage`). -/
theorem curvaturePairing_piExtend_eq_zero (hk : k ≤ S.mT + S.k) {β : Type*} [Fintype β]
    [DecidableEq β] {A : (β → ℝ) →ₗ[ℝ] (Fin 4 × Site S.size → ℝ)}
    (hA : ∀ v δ, S.levelAverage ℝ k hk δ = 0 → curvaturePairing ℝ (A v) δ = 0) (B : β → F)
    {δ : Fin 4 × Site S.size → F} (hδ : S.levelAverage F k hk δ = 0) :
    curvaturePairing F (piExtend F A B) δ = 0 := by
  rw [curvaturePairing_piExtend (stdOrthonormalBasis ℝ F)]
  refine sum_eq_zero fun j _ ↦ hA _ _ ?_
  have h := S.comp_levelAverage (innerSL ℝ (stdOrthonormalBasis ℝ F j)).toLinearMap hk δ
  rw [hδ] at h
  exact h.symm.trans (funext fun b ↦ by simp)

end Scales

end CoreLean.WilsonLoop
