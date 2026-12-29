module

public import CoreLean.WilsonLoop.Core.OneLoopCosets
public import CoreLean.WilsonLoop.ForMathlib.Analysis.InnerProductSpace.CompressionIsometry
public import CoreLean.WilsonLoop.ForMathlib.RepresentationTheory.BlochBlockIsometry

/-!
# The functionals of the levels are invariant under linear isometries

The form and the functional of a level (Supplement `S-def:level-functionals`, `S-eq:level-form`,
`S-eq:level-functional`) are defined by inner products, minima, ranges and determinants, so they are
carried along by linear isometries: if `e_X`, `e_Z`, `e_Ȳ` are linear isometry equivalences with
`h' e_X = e_X h`, `Q' e_X = e_Z Q` and `D̄' e_Ȳ = e_Z D̄`, then the form of the level of
`(h', Q', D̄')` is `e_Z Δ e_Z⁻¹` and the functionals are equal.  This holds at the junk values as
well: a form of the level exists for one datum exactly when it exists for the other.

On the Bloch blocks (Supplement `S-sec:symbols`, "Cosets") the same holds blockwise for isometries
which commute with the translations `T_p`: they preserve each real Bloch block, and the blocks of
the transported operators are the transported blocks, whether or not the operators themselves
commute with `T_p` (`Representation.blochBlockIsometry`,
`Representation.blochBlockMap_apply_of_apply_eq`).  This is the invariance of `F_0` on the cosets
under the gauge transformations which commute with `T_p` in Step 4 of `S-prop:bare-polarisation`.

## Main statements

* `isLevelForm_conj_iff`: `e_Z Δ e_Z⁻¹` is a form of the level of the transported datum exactly
  when `Δ` is a form of the level of the datum.
* `levelForm_of_isometry`, `levelFunctional_of_isometry`: **the form of a level is transported,
  and the functional of a level is invariant**.
* `blochLevelFunctional_eq_of_isometry`: **the functionals of the levels on the blocks agree** for
  data carried to each other by isometries which intertwine the translations of two families of
  representations; `blochLevelFunctional_of_isometry`, `sumBlochLevelFunctional_of_isometry`: **they
  are invariant** under isometries which commute with `T_p`.

## References

* Supplement `S-def:level-functionals`, `S-sec:symbols` ("Cosets"), `S-prop:bare-polarisation`
  (Step 4).
-/

@[expose] public section

open Function LinearMap Module Submodule Representation
open scoped RealInnerProductSpace

noncomputable section

namespace CoreLean.WilsonLoop

/-! ### The functional of a level -/

section Level

variable {X Z Ybar X' Z' Ybar' : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
  [NormedAddCommGroup Ybar] [InnerProductSpace ℝ Ybar]
  [NormedAddCommGroup X'] [InnerProductSpace ℝ X'] [NormedAddCommGroup Z'] [InnerProductSpace ℝ Z']
  [NormedAddCommGroup Ybar'] [InnerProductSpace ℝ Ybar']
  {h : X →ₗ[ℝ] X} {Q : X →ₗ[ℝ] Z} {Dbar : Ybar →ₗ[ℝ] Z}
  {h' : X' →ₗ[ℝ] X'} {Q' : X' →ₗ[ℝ] Z'} {Dbar' : Ybar' →ₗ[ℝ] Z'}
  {eX : X ≃ₗᵢ[ℝ] X'} {eZ : Z ≃ₗᵢ[ℝ] Z'} {eY : Ybar ≃ₗᵢ[ℝ] Ybar'}

/-- **The values of the form of a level are transported**: the values of the transported datum at
`e_Z z` are those of the datum at `z`. -/
theorem levelFormValues_of_isometry (hh : ∀ x, h' (eX x) = eX (h x))
    (hQ : ∀ x, Q' (eX x) = eZ (Q x)) (hD : ∀ y, Dbar' (eY y) = eZ (Dbar y)) (z : Z) :
    levelFormValues h' Q' Dbar' (eZ z) = levelFormValues h Q Dbar z := by
  have hran (z : Z) : eZ z ∈ range Dbar' ↔ z ∈ range Dbar := by
    rw [range_eq_map_of_comp_eq eY.toLinearEquiv eZ.toLinearEquiv (LinearMap.ext hD),
      mem_map_equiv]
    simp
  ext r
  simp only [levelFormValues, Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨A', hA', rfl⟩
    refine ⟨eX.symm A', ?_, ?_⟩
    · rw [← hran, map_sub, ← hQ, eX.apply_symm_apply]
      exact hA'
    · rw [← LinearIsometryEquiv.inner_map_map eX, ← hh, eX.apply_symm_apply]
  · rintro ⟨A, hA, rfl⟩
    refine ⟨eX A, ?_, ?_⟩
    · rwa [hQ, ← map_sub, hran]
    · rw [hh, LinearIsometryEquiv.inner_map_map]

/-- **A form of a level is transported**: if `Δ` is a form of the level of `(h, Q, D̄)`, then
`e_Z Δ e_Z⁻¹` is a form of the level of the transported datum. -/
theorem IsLevelForm.of_isometry (hh : ∀ x, h' (eX x) = eX (h x))
    (hQ : ∀ x, Q' (eX x) = eZ (Q x)) (hD : ∀ y, Dbar' (eY y) = eZ (Dbar y)) {Δ : Z →ₗ[ℝ] Z}
    (hΔ : IsLevelForm h Q Dbar Δ) : IsLevelForm h' Q' Dbar' (eZ.toLinearEquiv.conj Δ) where
  isSymmetric z z' := by
    have := hΔ.isSymmetric (eZ.symm z) (eZ.symm z')
    rwa [← eZ.inner_map_map, ← eZ.inner_map_map (eZ.symm z), eZ.apply_symm_apply,
      eZ.apply_symm_apply] at this
  isLeast z := by
    have := hΔ.isLeast (eZ.symm z)
    rwa [← levelFormValues_of_isometry hh hQ hD, ← eZ.inner_map_map, eZ.apply_symm_apply] at this

/-- **Forms of the level correspond under the transport**: `e_Z Δ e_Z⁻¹` is a form of the level of
the transported datum exactly when `Δ` is a form of the level of the datum. -/
theorem isLevelForm_conj_iff (hh : ∀ x, h' (eX x) = eX (h x))
    (hQ : ∀ x, Q' (eX x) = eZ (Q x)) (hD : ∀ y, Dbar' (eY y) = eZ (Dbar y)) {Δ : Z →ₗ[ℝ] Z} :
    IsLevelForm h' Q' Dbar' (eZ.toLinearEquiv.conj Δ) ↔ IsLevelForm h Q Dbar Δ := by
  refine ⟨fun hΔ ↦ ?_, IsLevelForm.of_isometry hh hQ hD⟩
  have := hΔ.of_isometry (eX := eX.symm) (eZ := eZ.symm) (eY := eY.symm)
    (LinearEquiv.symm_apply_of_apply_eq hh) (LinearEquiv.symm_apply_of_apply_eq hQ)
    (LinearEquiv.symm_apply_of_apply_eq hD)
  convert this using 1
  ext z
  simp

/-- **The form of a level is transported** (Supplement `S-eq:level-form`): the form of the level
of the transported datum is `e_Z Δ e_Z⁻¹`, also at the junk value `0`, since a form exists for
one datum exactly when it exists for the other (`isLevelForm_conj_iff`). -/
theorem levelForm_of_isometry (hh : ∀ x, h' (eX x) = eX (h x))
    (hQ : ∀ x, Q' (eX x) = eZ (Q x)) (hD : ∀ y, Dbar' (eY y) = eZ (Dbar y)) :
    levelForm h' Q' Dbar' = eZ.toLinearEquiv.conj (levelForm h Q Dbar) := by
  by_cases hex : ∃ Δ, IsLevelForm h Q Dbar Δ
  · obtain ⟨Δ, hΔ⟩ := hex
    rw [hΔ.levelForm_eq, (hΔ.of_isometry hh hQ hD).levelForm_eq]
  · have hex' : ¬∃ Δ', IsLevelForm h' Q' Dbar' Δ' := by
      rintro ⟨Δ', hΔ'⟩
      refine hex ⟨eZ.toLinearEquiv.symm.conj Δ', ?_⟩
      rw [← isLevelForm_conj_iff hh hQ hD]
      convert hΔ' using 1
      ext z
      simp
    rw [levelForm, dite_eq_right hex', levelForm, dite_eq_right hex, map_zero]

variable [FiniteDimensional ℝ Z] [FiniteDimensional ℝ Ybar] [FiniteDimensional ℝ Z']
  [FiniteDimensional ℝ Ybar']

/-- **The functional of a level is invariant under linear isometries** (Supplement
`S-eq:level-functional`): if `h' e_X = e_X h`, `Q' e_X = e_Z Q` and `D̄' e_Ȳ = e_Z D̄` for linear
isometry equivalences `e_X`, `e_Z`, `e_Ȳ`, then `F(h', Q', D̄') = F(h, Q, D̄)`. -/
theorem levelFunctional_of_isometry (hh : ∀ x, h' (eX x) = eX (h x))
    (hQ : ∀ x, Q' (eX x) = eZ (Q x)) (hD : ∀ y, Dbar' (eY y) = eZ (Dbar y)) :
    levelFunctional h' Q' Dbar' = levelFunctional h Q Dbar := by
  have hΔ : Semiconj eZ (levelForm h Q Dbar) (levelForm h' Q' Dbar') := fun z ↦ by
    rw [levelForm_of_isometry hh hQ hD]
    simp
  have hDD : Semiconj eY (Dbar.adjoint ∘ₗ Dbar) (Dbar'.adjoint ∘ₗ Dbar') := fun y ↦ by
    refine (ext_inner_right ℝ fun y' ↦ ?_).symm
    rw [LinearMap.comp_apply, adjoint_inner_left, ← eY.apply_symm_apply y', hD, hD,
      eZ.inner_map_map, eY.inner_map_map, LinearMap.comp_apply, adjoint_inner_left]
  rw [levelFunctional, levelFunctional,
    range_eq_map_of_comp_eq eY.toLinearEquiv eZ.toLinearEquiv (LinearMap.ext hD),
    ← map_orthogonal_equiv, det_compress_map_of_semiconj eZ hΔ,
    det_eq_of_semiconj eY.toLinearEquiv hDD]

end Level

end CoreLean.WilsonLoop


namespace CoreLean.WilsonLoop

/-! ### The functionals of the levels on the blocks -/

section Bloch

variable {H : Type*} [AddCommGroup H] [Fintype H] {ψ₀ : AddChar H ℂ} {Zs Ys : ℕ → Type*}
  [∀ j, NormedAddCommGroup (Zs j)] [∀ j, InnerProductSpace ℝ (Zs j)]
  [∀ j, FiniteDimensional ℝ (Zs j)]
  [∀ j, NormedAddCommGroup (Ys j)] [∀ j, InnerProductSpace ℝ (Ys j)]
  [∀ j, FiniteDimensional ℝ (Ys j)]
  {ρZ : ∀ j, Representation ℝ (Multiplicative H) (Zs j)}
  {ρY : ∀ j, Representation ℝ (Multiplicative H) (Ys j)}
  {h h' : Zs 0 →ₗ[ℝ] Zs 0} {Dbar Dbar' : ∀ j, Ys j →ₗ[ℝ] Zs j}
  {Qs Qs' : ∀ j, Zs j →ₗ[ℝ] Zs (j + 1)} {j : ℕ}
  {e₀ : Zs 0 ≃ₗᵢ[ℝ] Zs 0} {eZ : Zs j ≃ₗᵢ[ℝ] Zs j} {eY : Ys j ≃ₗᵢ[ℝ] Ys j}

/-- **The functionals of the levels on a block agree for data carried to each other by isometries
which intertwine the translations** (Supplement `S-def:level-functionals` on the blocks of
`S-sec:symbols`, "Cosets"): if the linear isometries `e₀ : Z_0 ≃ Z'_0`, `e_Z : Z_j ≃ Z'_j` and
`e_Y : Ȳ_j ≃ Ȳ'_j` intertwine the translations `T_p` of the two families of orthogonal
representations and carry `(h, Q_j, D̄_j)` to `(h', Q'_j, D̄'_j)`, then `F_{j,𝒪}` is the same for
both data on every block `𝒪`.  The data need not commute with `T_p`.  The families may differ: for
the change of units of the chain (the lattices of the levels of two chains, equal only
propositionally) as well as for the gauge transformations
(`blochLevelFunctional_of_isometry`). -/
theorem blochLevelFunctional_eq_of_isometry {Zs' Ys' : ℕ → Type*}
    [∀ j, NormedAddCommGroup (Zs' j)] [∀ j, InnerProductSpace ℝ (Zs' j)]
    [∀ j, FiniteDimensional ℝ (Zs' j)]
    [∀ j, NormedAddCommGroup (Ys' j)] [∀ j, InnerProductSpace ℝ (Ys' j)]
    [∀ j, FiniteDimensional ℝ (Ys' j)]
    {ρZ' : ∀ j, Representation ℝ (Multiplicative H) (Zs' j)}
    {ρY' : ∀ j, Representation ℝ (Multiplicative H) (Ys' j)}
    {h' : Zs' 0 →ₗ[ℝ] Zs' 0} {Dbar' : ∀ j, Ys' j →ₗ[ℝ] Zs' j} {Qs' : ∀ j, Zs' j →ₗ[ℝ] Zs' (j + 1)}
    {e₀ : Zs 0 ≃ₗᵢ[ℝ] Zs' 0} {eZ : Zs j ≃ₗᵢ[ℝ] Zs' j} {eY : Ys j ≃ₗᵢ[ℝ] Ys' j}
    (hZ₀ : (ρZ 0).IsUnitary) (hZ : (ρZ j).IsUnitary) (hZ₀' : (ρZ' 0).IsUnitary)
    (hZ' : (ρZ' j).IsUnitary)
    (he₀ : (ρZ 0).IsKerIntertwining (ρZ' 0) ψ₀ (e₀.toLinearEquiv : Zs 0 →ₗ[ℝ] Zs' 0))
    (heZ : (ρZ j).IsKerIntertwining (ρZ' j) ψ₀ (eZ.toLinearEquiv : Zs j →ₗ[ℝ] Zs' j))
    (heY : (ρY j).IsKerIntertwining (ρY' j) ψ₀ (eY.toLinearEquiv : Ys j →ₗ[ℝ] Ys' j))
    (hh : ∀ x, h' (e₀ x) = e₀ (h x)) (hQ : ∀ x, seqComp Qs' j (e₀ x) = eZ (seqComp Qs j x))
    (hD : ∀ y, Dbar' j (eY y) = eZ (Dbar j y))
    (O : Finset (AddChar H ℂ ⧸ AddSubgroup.zmultiples ψ₀)) :
    blochLevelFunctional ρZ' ρY' ψ₀ h' Dbar' Qs' j O =
      blochLevelFunctional ρZ ρY ψ₀ h Dbar Qs j O :=
  levelFunctional_of_isometry (eX := blochBlockIsometry e₀ he₀ O)
    (eZ := blochBlockIsometry eZ heZ O) (eY := blochBlockIsometry eY heY O)
    (blochBlockMap_apply_of_apply_eq he₀ he₀ hZ₀ hZ₀' hh O)
    (blochBlockMap_apply_of_apply_eq he₀ heZ hZ hZ' hQ O)
    (blochBlockMap_apply_of_apply_eq heY heZ hZ hZ' hD O)

/-- **The functional of a level on a block is invariant under isometries which commute with `T_p`**
(Supplement `S-def:level-functionals` on the blocks of `S-sec:symbols`, "Cosets"): if the linear
isometries `e₀` of `Z_0`, `e_Z` of `Z_j` and `e_Y` of `Ȳ_j` commute with `T_p` and carry
`(h, Q_j, D̄_j)` to `(h', Q'_j, D̄'_j)`, then `F_{j,O}` is the same for both data on every block
`O`.  The data need not commute with `T_p`. -/
theorem blochLevelFunctional_of_isometry (hZ₀ : (ρZ 0).IsUnitary) (hZ : (ρZ j).IsUnitary)
    (he₀ : (ρZ 0).IsKerIntertwining (ρZ 0) ψ₀ (e₀.toLinearEquiv : Zs 0 →ₗ[ℝ] Zs 0))
    (heZ : (ρZ j).IsKerIntertwining (ρZ j) ψ₀ (eZ.toLinearEquiv : Zs j →ₗ[ℝ] Zs j))
    (heY : (ρY j).IsKerIntertwining (ρY j) ψ₀ (eY.toLinearEquiv : Ys j →ₗ[ℝ] Ys j))
    (hh : ∀ x, h' (e₀ x) = e₀ (h x)) (hQ : ∀ x, seqComp Qs' j (e₀ x) = eZ (seqComp Qs j x))
    (hD : ∀ y, Dbar' j (eY y) = eZ (Dbar j y))
    (O : Finset (AddChar H ℂ ⧸ AddSubgroup.zmultiples ψ₀)) :
    blochLevelFunctional ρZ ρY ψ₀ h' Dbar' Qs' j O = blochLevelFunctional ρZ ρY ψ₀ h Dbar Qs j O :=
  blochLevelFunctional_eq_of_isometry hZ₀ hZ hZ₀ hZ he₀ heZ heY hh hQ hD O

/-- **The functional of a level on the cosets `𝒪 ≠ ℤp` is invariant under isometries which
commute with `T_p`** (`blochLevelFunctional_of_isometry`, summed over the blocks). -/
theorem sumBlochLevelFunctional_of_isometry (hZ₀ : (ρZ 0).IsUnitary) (hZ : (ρZ j).IsUnitary)
    (he₀ : (ρZ 0).IsKerIntertwining (ρZ 0) ψ₀ (e₀.toLinearEquiv : Zs 0 →ₗ[ℝ] Zs 0))
    (heZ : (ρZ j).IsKerIntertwining (ρZ j) ψ₀ (eZ.toLinearEquiv : Zs j →ₗ[ℝ] Zs j))
    (heY : (ρY j).IsKerIntertwining (ρY j) ψ₀ (eY.toLinearEquiv : Ys j →ₗ[ℝ] Ys j))
    (hh : ∀ x, h' (e₀ x) = e₀ (h x)) (hQ : ∀ x, seqComp Qs' j (e₀ x) = eZ (seqComp Qs j x))
    (hD : ∀ y, Dbar' j (eY y) = eZ (Dbar j y)) :
    sumBlochLevelFunctional ρZ ρY ψ₀ h' Dbar' Qs' j =
      sumBlochLevelFunctional ρZ ρY ψ₀ h Dbar Qs j :=
  Finset.sum_congr rfl fun O _ ↦
    blochLevelFunctional_of_isometry hZ₀ hZ he₀ heZ heY hh hQ hD O

end Bloch

end CoreLean.WilsonLoop
