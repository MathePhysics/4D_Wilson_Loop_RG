module

public import CoreLean.WilsonLoop.Core.LandauOperatorIntertwining

/-!
# The operators of the Landau gauge on the Bloch blocks

Supplement `S-sec:symbols` ("Cosets"), Core `def:operators`(ii)–(iv).  Let `h`, `D`, `Q`, `P` be
maps between orthogonal representations of a finite abelian group `H`, the translations of a torus,
which commute with the translations `T_p = ker ψ₀`.  Then so do the operators of the Landau gauge
built from them (`Core/LandauOperatorPositive.lean`), and on each real Bloch block `𝒪` they are the
same operators of the blocks `h_𝒪`, `D_𝒪`, `Q_𝒪`, `P_𝒪`, where `Δ'_𝖺` is invertible and `P` is
onto.

With `Representation.IsKerIntertwining.blochBlockMap_blockFormInverse` the coefficient
`(Q Δ_𝖺⁻¹ Qᵀ)⁻¹` of the constrained minimum of `Δ_𝖺` has the coefficient of the blocks as its
block.  This is how the representation `S-lem:top-representation`, which the source states on a
coset, is read off the operators of the whole torus.

## Main statements

* `Representation.IsKerIntertwining.constraintLaplacian`,
  `Representation.IsKerIntertwining.landauProjection`,
  `Representation.IsKerIntertwining.landauOperator`: the operators commute with `T_p`.
* `CoreLean.WilsonLoop.blochBlockMap_constraintLaplacian`,
  `CoreLean.WilsonLoop.blochBlockMap_landauProjection`,
  `CoreLean.WilsonLoop.blochBlockMap_landauOperator`: their blocks.
* `CoreLean.WilsonLoop.blochBlockMap_blockFormInverse_landauOperator`: the block of
  `(Q Δ_𝖺⁻¹ Qᵀ)⁻¹`.

## References

* Supplement (`BALABAN_SUPPLEMENT.tex`) `S-sec:symbols` ("Cosets"), `S-lem:top-representation`.
* Core (`BALABAN_CORE.tex`) `def:operators`.
-/

@[expose] public section

open Function LinearMap Representation

variable {H X Y Yb Z : Type*} [AddCommGroup H]
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
  [NormedAddCommGroup Yb] [InnerProductSpace ℝ Yb] [FiniteDimensional ℝ Yb]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]
  {ρX : Representation ℝ (Multiplicative H) X} {ρY : Representation ℝ (Multiplicative H) Y}
  {ρYb : Representation ℝ (Multiplicative H) Yb} {ρZ : Representation ℝ (Multiplicative H) Z}
  {ψ₀ : AddChar H ℂ} {h : Module.End ℝ X} {D : Y →ₗ[ℝ] X} {Q : X →ₗ[ℝ] Z} {P : Y →ₗ[ℝ] Yb}
  {a b : ℝ}

/-! ### The operators commute with `T_p` -/

namespace Representation.IsKerIntertwining

/-- **`Δ'_𝖺 = DᵀD + a PᵀP` commutes with `T_p`** if `D` and `P` do, for orthogonal
representations (`IsIntertwiningMap.constraintLaplacian`). -/
theorem constraintLaplacian (hD : ρY.IsKerIntertwining ρX ψ₀ D)
    (hP : ρY.IsKerIntertwining ρYb ψ₀ P) (hX : ρX.IsUnitary) (hY : ρY.IsUnitary)
    (hYb : ρYb.IsUnitary) (a : ℝ) :
    ρY.IsKerIntertwining ρY ψ₀ (CoreLean.WilsonLoop.constraintLaplacian D P a) :=
  IsIntertwiningMap.constraintLaplacian hD hP (hX.comp _) (hY.comp _) (hYb.comp _) a

/-- **The projection `R` commutes with `T_p`** if `D` and `P` do, for orthogonal representations
(`IsIntertwiningMap.landauProjection`). -/
theorem landauProjection (hD : ρY.IsKerIntertwining ρX ψ₀ D)
    (hP : ρY.IsKerIntertwining ρYb ψ₀ P) (hX : ρX.IsUnitary) (hY : ρY.IsUnitary)
    (hYb : ρYb.IsUnitary) (a : ℝ) :
    ρY.IsKerIntertwining ρY ψ₀ (CoreLean.WilsonLoop.landauProjection D P a) :=
  IsIntertwiningMap.landauProjection hD hP (hX.comp _) (hY.comp _) (hYb.comp _) a

/-- **`Δ_𝖺 = h + D R Dᵀ + b QᵀQ` commutes with `T_p`** if `h`, `D`, `Q` and `P` do, for orthogonal
representations (`IsIntertwiningMap.landauOperator`). -/
theorem landauOperator (hh : ρX.IsKerIntertwining ρX ψ₀ h) (hD : ρY.IsKerIntertwining ρX ψ₀ D)
    (hQ : ρX.IsKerIntertwining ρZ ψ₀ Q) (hP : ρY.IsKerIntertwining ρYb ψ₀ P)
    (hX : ρX.IsUnitary) (hY : ρY.IsUnitary) (hYb : ρYb.IsUnitary) (hZ : ρZ.IsUnitary)
    (a b : ℝ) : ρX.IsKerIntertwining ρX ψ₀ (CoreLean.WilsonLoop.landauOperator h D Q P a b) :=
  IsIntertwiningMap.landauOperator hh hD hQ hP (hX.comp _) (hY.comp _) (hYb.comp _) (hZ.comp _) a b

end Representation.IsKerIntertwining

/-! ### The blocks -/

namespace CoreLean.WilsonLoop

variable [Fintype H]

/-- **The block of `Δ'_𝖺` is `D_𝒪ᵀ D_𝒪 + a P_𝒪ᵀ P_𝒪`**, for `D` and `P` which commute with
`T_p`. -/
theorem blochBlockMap_constraintLaplacian (hD : ρY.IsKerIntertwining ρX ψ₀ D)
    (hP : ρY.IsKerIntertwining ρYb ψ₀ P)
    (j : Finset (AddChar H ℂ ⧸ AddSubgroup.zmultiples ψ₀)) :
    blochBlockMap ρY ρY ψ₀ (constraintLaplacian D P a) j =
      constraintLaplacian (blochBlockMap ρY ρX ψ₀ D j) (blochBlockMap ρY ρYb ψ₀ P j) a := by
  rw [constraintLaplacian, constraintLaplacian, blochBlockMap_add, blochBlockMap_smul,
    hD.blochBlockMap_comp, hP.blochBlockMap_comp, adjoint_blochBlockMap, adjoint_blochBlockMap]

/-- **The block of the projection `R` is that of the blocks `D_𝒪`, `P_𝒪`**, for `D` and `P` which
commute with `T_p` between orthogonal representations, `Δ'_𝖺` invertible and `P` onto. -/
theorem blochBlockMap_landauProjection (hD : ρY.IsKerIntertwining ρX ψ₀ D)
    (hP : ρY.IsKerIntertwining ρYb ψ₀ P) (hX : ρX.IsUnitary) (hY : ρY.IsUnitary)
    (hYb : ρYb.IsUnitary) (hΔ : IsUnit (constraintLaplacian D P a)) (hsurj : Surjective P)
    (j : Finset (AddChar H ℂ ⧸ AddSubgroup.zmultiples ψ₀)) :
    blochBlockMap ρY ρY ψ₀ (landauProjection D P a) j =
      landauProjection (blochBlockMap ρY ρX ψ₀ D j) (blochBlockMap ρY ρYb ψ₀ P j) a := by
  have hk := hD.constraintLaplacian hP hX hY hYb a
  have hG := IsIntertwiningMap.ringInverse hk
  have hA := hk.averageInverseSq hP hY hYb
  have hPG := hP.comp hG
  have hSPG := (IsIntertwiningMap.ringInverse hA).comp hPG
  rw [landauProjection, blochBlockMap_sub, blochBlockMap_id,
    IsKerIntertwining.blochBlockMap_comp ((hP.adjoint hY hYb).comp hSPG),
    IsKerIntertwining.blochBlockMap_comp hSPG, IsKerIntertwining.blochBlockMap_comp hPG,
    IsKerIntertwining.blochBlockMap_comp hG, hk.blochBlockMap_ringInverse hΔ,
    hA.blochBlockMap_ringInverse (isSymmetric_constraintLaplacian.isUnit_averageInverseSq hΔ hsurj),
    hk.blochBlockMap_averageInverseSq hΔ hP hY hYb, blochBlockMap_constraintLaplacian hD hP,
    ← adjoint_blochBlockMap, landauProjection]

/-- **The block of `Δ_𝖺` is that of the blocks `h_𝒪`, `D_𝒪`, `Q_𝒪`, `P_𝒪`** (Supplement
`S-sec:symbols`, "Cosets"), for `D`, `Q` and `P` which commute with `T_p` between orthogonal
representations, `Δ'_𝖺` invertible and `P` onto. -/
theorem blochBlockMap_landauOperator (h : Module.End ℝ X) (hD : ρY.IsKerIntertwining ρX ψ₀ D)
    (hQ : ρX.IsKerIntertwining ρZ ψ₀ Q) (hP : ρY.IsKerIntertwining ρYb ψ₀ P)
    (hX : ρX.IsUnitary) (hY : ρY.IsUnitary) (hYb : ρYb.IsUnitary)
    (hΔ : IsUnit (constraintLaplacian D P a)) (hsurj : Surjective P)
    (j : Finset (AddChar H ℂ ⧸ AddSubgroup.zmultiples ψ₀)) :
    blochBlockMap ρX ρX ψ₀ (landauOperator h D Q P a b) j =
      landauOperator (blochBlockMap ρX ρX ψ₀ h j) (blochBlockMap ρY ρX ψ₀ D j)
        (blochBlockMap ρX ρZ ψ₀ Q j) (blochBlockMap ρY ρYb ψ₀ P j) a b := by
  have hDa := hD.adjoint hY hX
  have hR := hD.landauProjection hP hX hY hYb a
  rw [landauOperator, landauOperator, blochBlockMap_add, blochBlockMap_add, blochBlockMap_smul,
    hQ.blochBlockMap_comp, IsKerIntertwining.blochBlockMap_comp (hR.comp hDa),
    hDa.blochBlockMap_comp, blochBlockMap_landauProjection hD hP hX hY hYb hΔ hsurj,
    adjoint_blochBlockMap, adjoint_blochBlockMap]

/-- **The block of the coefficient `(Q Δ_𝖺⁻¹ Qᵀ)⁻¹` of the constrained minimum of `Δ_𝖺`** is that of
the blocks `h_𝒪`, `D_𝒪`, `Q_𝒪`, `P_𝒪` (Supplement `S-lem:top-representation` on a coset), for maps
which commute with `T_p` between orthogonal representations, `Δ'_𝖺`, `Δ_𝖺` and `Q Δ_𝖺⁻¹ Qᵀ`
invertible and `P` onto. -/
theorem blochBlockMap_blockFormInverse_landauOperator (hh : ρX.IsKerIntertwining ρX ψ₀ h)
    (hD : ρY.IsKerIntertwining ρX ψ₀ D) (hQ : ρX.IsKerIntertwining ρZ ψ₀ Q)
    (hP : ρY.IsKerIntertwining ρYb ψ₀ P) (hX : ρX.IsUnitary) (hY : ρY.IsUnitary)
    (hYb : ρYb.IsUnitary) (hZ : ρZ.IsUnitary) (hΔ : IsUnit (constraintLaplacian D P a))
    (hsurj : Surjective P) (hT : IsUnit (landauOperator h D Q P a b))
    (hS : IsUnit ((landauOperator h D Q P a b).averageCovariance Q))
    (j : Finset (AddChar H ℂ ⧸ AddSubgroup.zmultiples ψ₀)) :
    blochBlockMap ρZ ρZ ψ₀ ((landauOperator h D Q P a b).blockFormInverse Q) j =
      (landauOperator (blochBlockMap ρX ρX ψ₀ h j) (blochBlockMap ρY ρX ψ₀ D j)
        (blochBlockMap ρX ρZ ψ₀ Q j) (blochBlockMap ρY ρYb ψ₀ P j) a b).blockFormInverse
          (blochBlockMap ρX ρZ ψ₀ Q j) := by
  rw [(hh.landauOperator hD hQ hP hX hY hYb hZ a b).blochBlockMap_blockFormInverse hT hQ hS hX hZ,
    blochBlockMap_landauOperator h hD hQ hP hX hY hYb hΔ hsurj]

end CoreLean.WilsonLoop
