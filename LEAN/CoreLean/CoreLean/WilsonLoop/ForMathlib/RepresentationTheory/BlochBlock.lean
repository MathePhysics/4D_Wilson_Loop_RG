module

public import CoreLean.WilsonLoop.ForMathlib.Analysis.InnerProductSpace.ProjCompress
public import CoreLean.WilsonLoop.ForMathlib.RepresentationTheory.Bloch
public import CoreLean.WilsonLoop.ForMathlib.RepresentationTheory.Unitary

@[expose] public section

/-!
# The real Bloch blocks, and the blocks of maps on them

Let `ρ` be a real representation of a finite abelian group `H` (the translations of a torus) and
`ψ₀` a character of `H` (the plane wave of a momentum `p`).  The real Bloch block `X_𝒪` of a pair
`{𝒪, -𝒪}` of cosets of `ℤψ₀` is the range of the real Bloch projection
(`Representation.blochBlock`).  For an orthogonal representation these projections are
symmetric, so that the blocks are mutually orthogonal
(`Representation.IsUnitary.isOrtho_blochBlock`).

A map `f` which commutes with the translations `T_p = ker ψ₀` (`Representation.IsKerIntertwining`)
maps each block `X_𝒪` into the block of the same pair; its block `f_𝒪 : X_𝒪 → Y_𝒪`
(`Representation.blochBlockMap`, defined as a compression) is its restriction.  Blocks compose,
the block of the identity is the identity, the block of the adjoint is the adjoint of the block,
and the determinant of an endomorphism is the product of the determinants of its blocks: the
block of the coset `ℤψ₀` times the blocks of the cosets `𝒪 ≠ ℤψ₀`.  This is what Supplement
`S-sec:symbols`, "Cosets", uses when it applies the identities of `S-sec:exact-decomposition`,
which are stated with transposes and determinants, to the blocks `X_𝒪`, `Y_𝒪`, and when Step 1 of
`S-prop:one-loop-window` writes `log Z^{(j)}` as the sum of its restrictions to the cosets.

## Main definitions

* `Representation.blochBlock ρ ψ₀ j`: the real Bloch block of `j = {𝒪, -𝒪}`.
* `Representation.blochBlockMap ρ σ ψ₀ f j`: the block of `f` on it.

## Main statements

* `Representation.mem_blochBlock_iff`, `Representation.blochBlock_eq_bot`,
  `Representation.IsUnitary.isSymmetric_realBlochProj`,
  `Representation.IsUnitary.isOrtho_blochBlock`.
* `Representation.IsKerIntertwining.coe_blochBlockMap_apply`,
  `Representation.IsKerIntertwining.blochBlockMap_eq_restrict`: the block of a map which commutes
  with `T_p` is its restriction.
* `Representation.IsKerIntertwining.mem_orthogonal_range_of_mem_blochBlock`: a vector of a block
  orthogonal to the image of the block is orthogonal to the whole range.
* `Representation.IsKerIntertwining.blochBlockMap_comp`, `Representation.blochBlockMap_id`,
  `Representation.adjoint_blochBlockMap`,
  `Representation.IsKerIntertwining.injective_blochBlockMap`,
  `Representation.IsKerIntertwining.surjective_blochBlockMap`.
* `Representation.IsKerIntertwining.starProjection_range_coe`,
  `Representation.IsKerIntertwining.blochBlockMap_projCompress_orthogonal_range`: the projection
  onto the range of a map which commutes with `T_p` acts on each block as the projection onto the
  range of the block, so the block of `(1 - Π_D) A (1 - Π_D)` is `(1 - Π_{D_𝒪}) A_𝒪 (1 - Π_{D_𝒪})`.
* `Representation.IsKerIntertwining.det_eq_mul_prod_nonzeroBlochPairs`,
  `Representation.IsKerIntertwining.log_det_eq_add_sum_nonzeroBlochPairs`: **the determinant of an
  operator which commutes with `T_p` is the determinant of its block on `ℤψ₀` times those of its
  blocks on the cosets `𝒪 ≠ ℤψ₀`.**

## Implementation notes

The block of a map is defined as a compression `ι_{W_j}^* f ι_{V_j}`, so that it is total; for the
maps which commute with `T_p` it is the restriction (`LinearMap.restrict`), the form of
`Representation.det_eq_prod_det_realBloch`.

## References

* Supplement (`BALABAN_SUPPLEMENT.tex`), `S-sec:symbols` ("Cosets"), `S-sec:exact-decomposition`,
  `S-prop:one-loop-window` (Step 1).
-/

open Finset LinearMap
open scoped InnerProductSpace RealInnerProductSpace

namespace Representation

section Block

variable {H V : Type*} [AddCommGroup H] [Fintype H] [AddCommGroup V] [Module ℝ V]
  (ρ : Representation ℝ (Multiplicative H) V) (ψ₀ : AddChar H ℂ)

/-- **The real Bloch block** `X_𝒪` of `j = {𝒪, -𝒪}`: the range of the real Bloch projection, the
real fields with quasi-momenta in `𝒪 ∪ (-𝒪)` (`Representation.range_realBlochProj`). -/
noncomputable abbrev blochBlock (j : Finset (AddChar H ℂ ⧸ AddSubgroup.zmultiples ψ₀)) :
    Submodule ℝ V :=
  LinearMap.range (ρ.realBlochProj ψ₀ j)

variable {ρ ψ₀} in
theorem mem_blochBlock_iff {j : Finset (AddChar H ℂ ⧸ AddSubgroup.zmultiples ψ₀)} {v : V} :
    v ∈ ρ.blochBlock ψ₀ j ↔ ρ.realBlochProj ψ₀ j v = v :=
  LinearMap.IsIdempotentElem.mem_range_iff
    ((ρ.completeOrthogonalIdempotents_realBlochProj ψ₀).idem j)

/-- The real Bloch block of a set of cosets which is no pair `{𝒪, -𝒪}` is `⊥`
(`Representation.realBlochProj_eq_zero`). -/
theorem blochBlock_eq_bot {j : Finset (AddChar H ℂ ⧸ AddSubgroup.zmultiples ψ₀)}
    (hj : j ∉ univ.image ψ₀.blochPair) : ρ.blochBlock ψ₀ j = ⊥ := by
  rw [blochBlock, ρ.realBlochProj_eq_zero ψ₀ fun ⟨ψ, h⟩ ↦
    hj (h ▸ mem_image_of_mem _ (mem_univ ψ)), LinearMap.range_zero]

end Block

/-! ### The blocks of an orthogonal representation -/

section Orthogonal

variable {H V : Type*} [AddCommGroup H] [Fintype H] [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] {ρ : Representation ℝ (Multiplicative H) V} (ψ₀ : AddChar H ℂ)

namespace IsUnitary

/-- **The real Bloch projections of an orthogonal representation are symmetric**: the projection
onto the block `X_𝒪` of the real fields with quasi-momenta in `𝒪 ∪ (-𝒪)` is orthogonal. -/
theorem isSymmetric_realBlochProj (hρ : ρ.IsUnitary)
    (j : Finset (AddChar H ℂ ⧸ AddSubgroup.zmultiples ψ₀)) :
    (ρ.realBlochProj ψ₀ j).IsSymmetric :=
  hρ.isSymmetric_realIsotypicProj _

/-- **The real Bloch blocks of an orthogonal representation are mutually orthogonal.** -/
theorem isOrtho_blochBlock (hρ : ρ.IsUnitary)
    {j j' : Finset (AddChar H ℂ ⧸ AddSubgroup.zmultiples ψ₀)} (hjj' : j ≠ j') :
    ρ.blochBlock ψ₀ j ⟂ ρ.blochBlock ψ₀ j' := by
  rw [Submodule.isOrtho_iff_inner_eq]
  rintro _ ⟨v, rfl⟩ _ ⟨w, rfl⟩
  rw [hρ.isSymmetric_realBlochProj ψ₀ j]
  change ⟪v, (ρ.realBlochProj ψ₀ j * ρ.realBlochProj ψ₀ j') w⟫ = 0
  rw [(ρ.completeOrthogonalIdempotents_realBlochProj ψ₀).ortho hjj', LinearMap.zero_apply,
    inner_zero_right]

end IsUnitary

end Orthogonal

/-! ### The blocks of a map -/

section BlockMap

variable {H V W U : Type*} [AddCommGroup H] [Fintype H]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U]
  (ρ : Representation ℝ (Multiplicative H) V) (σ : Representation ℝ (Multiplicative H) W)
  (τ : Representation ℝ (Multiplicative H) U) (ψ₀ : AddChar H ℂ)

/-- **The block of a map** `f : V → W` on the real Bloch block of `j`: the compression
`ι_{W_j}^* f ι_{V_j} : V_j → W_j` (for `W = V` the compression `LinearMap.compress`,
`blochBlockMap_self`).  For a map which commutes with the translations `T_p` it is the
restriction of `f` (`IsKerIntertwining.blochBlockMap_eq_restrict`). -/
noncomputable def blochBlockMap (f : V →ₗ[ℝ] W)
    (j : Finset (AddChar H ℂ ⧸ AddSubgroup.zmultiples ψ₀)) :
    ρ.blochBlock ψ₀ j →ₗ[ℝ] σ.blochBlock ψ₀ j :=
  (σ.blochBlock ψ₀ j).subtype.adjoint ∘ₗ f ∘ₗ (ρ.blochBlock ψ₀ j).subtype

variable {ρ σ τ ψ₀}

/-- The block of an endomorphism is its compression to the block. -/
theorem blochBlockMap_self [FiniteDimensional ℝ V] (f : V →ₗ[ℝ] V)
    (j : Finset (AddChar H ℂ ⧸ AddSubgroup.zmultiples ψ₀)) :
    blochBlockMap ρ ρ ψ₀ f j = f.compress (ρ.blochBlock ψ₀ j) :=
  rfl

/-- **The block of the adjoint is the adjoint of the block**: the transposes `Dᵀ`, `Qᵀ`, `Pᵀ` of
Supplement `S-sec:exact-decomposition` may be taken on each block. -/
@[simp]
theorem adjoint_blochBlockMap [FiniteDimensional ℝ V] (f : V →ₗ[ℝ] W)
    (j : Finset (AddChar H ℂ ⧸ AddSubgroup.zmultiples ψ₀)) :
    (blochBlockMap ρ σ ψ₀ f j).adjoint = blochBlockMap σ ρ ψ₀ f.adjoint j := by
  simp only [blochBlockMap, adjoint_comp, adjoint_adjoint, comp_assoc]

/-- The block of `0` is `0`. -/
@[simp]
theorem blochBlockMap_zero (j : Finset (AddChar H ℂ ⧸ AddSubgroup.zmultiples ψ₀)) :
    blochBlockMap ρ σ ψ₀ 0 j = 0 := by
  simp [blochBlockMap]

/-- The block of a sum is the sum of the blocks. -/
theorem blochBlockMap_add (f g : V →ₗ[ℝ] W)
    (j : Finset (AddChar H ℂ ⧸ AddSubgroup.zmultiples ψ₀)) :
    blochBlockMap ρ σ ψ₀ (f + g) j = blochBlockMap ρ σ ψ₀ f j + blochBlockMap ρ σ ψ₀ g j := by
  simp only [blochBlockMap, add_comp, comp_add]

/-- The block of a multiple is the multiple of the block. -/
@[simp]
theorem blochBlockMap_smul (c : ℝ) (f : V →ₗ[ℝ] W)
    (j : Finset (AddChar H ℂ ⧸ AddSubgroup.zmultiples ψ₀)) :
    blochBlockMap ρ σ ψ₀ (c • f) j = c • blochBlockMap ρ σ ψ₀ f j := by
  simp only [blochBlockMap, smul_comp, comp_smul]

omit [FiniteDimensional ℝ W] in
/-- A map which commutes with `T_p` maps each real Bloch block into the block of the same pair. -/
theorem IsKerIntertwining.mem_blochBlock {f : V →ₗ[ℝ] W} (hf : ρ.IsKerIntertwining σ ψ₀ f)
    {j : Finset (AddChar H ℂ ⧸ AddSubgroup.zmultiples ψ₀)} {v : V} (hv : v ∈ ρ.blochBlock ψ₀ j) :
    f v ∈ σ.blochBlock ψ₀ j := by
  obtain ⟨v, rfl⟩ := hv
  exact ⟨f v, (LinearMap.congr_fun (realBlochProj_intertwining ψ₀ hf j) v).symm⟩

omit [FiniteDimensional ℝ W] in
/-- **A vector of a block orthogonal to the image of the block is orthogonal to the whole range**
of a map which commutes with `T_p` into an orthogonal representation: such a map is
block-diagonal and the blocks are mutually orthogonal.  With `f = D`: a `1`-form of the block
`X_𝒪` orthogonal to `D(Y_𝒪)` is orthogonal to `ran D`. -/
theorem IsKerIntertwining.mem_orthogonal_range_of_mem_blochBlock {f : V →ₗ[ℝ] W}
    (hf : ρ.IsKerIntertwining σ ψ₀ f) (hσ : σ.IsUnitary)
    {j : Finset (AddChar H ℂ ⧸ AddSubgroup.zmultiples ψ₀)} {w : W} (hw : w ∈ σ.blochBlock ψ₀ j)
    (h : ∀ v ∈ ρ.blochBlock ψ₀ j, ⟪f v, w⟫ = 0) : w ∈ (range f)ᗮ := by
  rw [Submodule.mem_orthogonal]
  rintro _ ⟨v, rfl⟩
  rw [← mem_blochBlock_iff.1 hw, ← hσ.isSymmetric_realBlochProj ψ₀ j, ← LinearMap.comp_apply,
    ← realBlochProj_intertwining ψ₀ hf j, LinearMap.comp_apply]
  exact h _ ⟨v, rfl⟩

/-- **The block of a map which commutes with `T_p` is its restriction.** -/
@[simp]
theorem IsKerIntertwining.coe_blochBlockMap_apply {f : V →ₗ[ℝ] W}
    (hf : ρ.IsKerIntertwining σ ψ₀ f) {j : Finset (AddChar H ℂ ⧸ AddSubgroup.zmultiples ψ₀)}
    (v : ρ.blochBlock ψ₀ j) : (blochBlockMap ρ σ ψ₀ f j v : W) = f v :=
  congrArg Subtype.val
    ((σ.blochBlock ψ₀ j).adjoint_subtype_apply_coe ⟨f v, hf.mem_blochBlock v.2⟩)

/-- **The block of a map which commutes with `T_p` is its restriction**, as a linear map. -/
theorem IsKerIntertwining.blochBlockMap_eq_restrict {f : V →ₗ[ℝ] W}
    (hf : ρ.IsKerIntertwining σ ψ₀ f) (j : Finset (AddChar H ℂ ⧸ AddSubgroup.zmultiples ψ₀)) :
    blochBlockMap ρ σ ψ₀ f j = f.restrict fun _ hv ↦ hf.mem_blochBlock hv := by
  ext v
  simp [hf.coe_blochBlockMap_apply]

/-- **The block of a composite is the composite of the blocks**, when the first map commutes with
`T_p`. -/
theorem IsKerIntertwining.blochBlockMap_comp {f : V →ₗ[ℝ] W} (hf : ρ.IsKerIntertwining σ ψ₀ f)
    (g : W →ₗ[ℝ] U) (j : Finset (AddChar H ℂ ⧸ AddSubgroup.zmultiples ψ₀)) :
    blochBlockMap ρ τ ψ₀ (g ∘ₗ f) j = blochBlockMap σ τ ψ₀ g j ∘ₗ blochBlockMap ρ σ ψ₀ f j := by
  ext v
  change ((τ.blochBlock ψ₀ j).subtype.adjoint (g (f v)) : U) =
    ((τ.blochBlock ψ₀ j).subtype.adjoint (g (blochBlockMap ρ σ ψ₀ f j v)) : U)
  rw [hf.coe_blochBlockMap_apply]

/-- The block of the identity is the identity. -/
@[simp]
theorem blochBlockMap_id [FiniteDimensional ℝ V]
    (j : Finset (AddChar H ℂ ⧸ AddSubgroup.zmultiples ψ₀)) :
    blochBlockMap ρ ρ ψ₀ LinearMap.id j = LinearMap.id := by
  ext v
  rw [IsKerIntertwining.coe_blochBlockMap_apply (isIntertwiningMap_id _), LinearMap.id_apply,
    LinearMap.id_apply]

/-- The block of a map which commutes with `T_p` and is injective on the block is injective. -/
theorem IsKerIntertwining.injective_blochBlockMap {f : V →ₗ[ℝ] W}
    (hf : ρ.IsKerIntertwining σ ψ₀ f) {j : Finset (AddChar H ℂ ⧸ AddSubgroup.zmultiples ψ₀)}
    (hinj : Set.InjOn f (ρ.blochBlock ψ₀ j)) : Function.Injective (blochBlockMap ρ σ ψ₀ f j) :=
  fun v w hvw ↦ Subtype.ext <| hinj v.2 w.2 <| by
    rw [← hf.coe_blochBlockMap_apply, hvw, hf.coe_blochBlockMap_apply]

/-- **The block of a surjective map which commutes with `T_p` is surjective.** -/
theorem IsKerIntertwining.surjective_blochBlockMap {f : V →ₗ[ℝ] W}
    (hf : ρ.IsKerIntertwining σ ψ₀ f) (hsurj : Function.Surjective f)
    (j : Finset (AddChar H ℂ ⧸ AddSubgroup.zmultiples ψ₀)) :
    Function.Surjective (blochBlockMap ρ σ ψ₀ f j) := by
  rintro ⟨_, w, rfl⟩
  obtain ⟨v, rfl⟩ := hsurj w
  refine ⟨⟨_, v, rfl⟩, Subtype.ext ?_⟩
  rw [hf.coe_blochBlockMap_apply]
  exact LinearMap.congr_fun (realBlochProj_intertwining ψ₀ hf j) v

omit [Fintype H] in
/-- **The adjoint of a map which commutes with `T_p`** between orthogonal representations commutes
with `T_p`. -/
theorem IsKerIntertwining.adjoint [FiniteDimensional ℝ V] {f : V →ₗ[ℝ] W}
    (hf : ρ.IsKerIntertwining σ ψ₀ f) (hρ : ρ.IsUnitary) (hσ : σ.IsUnitary) :
    σ.IsKerIntertwining ρ ψ₀ f.adjoint :=
  IsIntertwiningMap.adjoint hf (hρ.comp _) (hσ.comp _)

/-! ### Determinants over the blocks -/

variable [FiniteDimensional ℝ V]

/-- **The determinant of an operator which commutes with `T_p` is the product of the
determinants of its blocks**, one for each pair `{𝒪, -𝒪}` (`det_eq_prod_det_realBloch` with the
blocks as compressions). -/
theorem IsKerIntertwining.det_eq_prod_det_blochBlockMap {f : V →ₗ[ℝ] V}
    (hf : ρ.IsKerIntertwining ρ ψ₀ f) :
    LinearMap.det f =
      ∏ j ∈ univ.image ψ₀.blochPair, LinearMap.det (blochBlockMap ρ ρ ψ₀ f j) := by
  rw [ρ.det_eq_prod_det_realBloch ψ₀ (isKerIntertwining_iff_commute.1 hf)]
  exact prod_congr rfl fun j _ ↦ by rw [hf.blochBlockMap_eq_restrict]

/-- **The determinant of an operator which commutes with `T_p` is that of its block on the coset
`ℤψ₀` times those of its blocks on the cosets `𝒪 ≠ ℤψ₀`** (Supplement `S-sec:symbols`, "Cosets":
"every such operator is block-diagonal in the cosets"). -/
theorem IsKerIntertwining.det_eq_mul_prod_nonzeroBlochPairs {f : V →ₗ[ℝ] V}
    (hf : ρ.IsKerIntertwining ρ ψ₀ f) :
    LinearMap.det f = LinearMap.det (blochBlockMap ρ ρ ψ₀ f (ψ₀.blochPair 0)) *
      ∏ j ∈ ψ₀.nonzeroBlochPairs, LinearMap.det (blochBlockMap ρ ρ ψ₀ f j) := by
  rw [hf.det_eq_prod_det_blochBlockMap, AddChar.prod_image_blochPair]

/-- **The logarithm of the determinant of an invertible operator which commutes with `T_p` is the
sum of its restrictions to the cosets**: that of the block on `ℤψ₀` plus those of the blocks on
the cosets `𝒪 ≠ ℤψ₀` (Supplement `S-prop:one-loop-window`, Step 1: "each `log Z^{(j)}` is the sum
of its restrictions to the fields of the cosets", for normalisations which are determinants). -/
theorem IsKerIntertwining.log_det_eq_add_sum_nonzeroBlochPairs {f : V →ₗ[ℝ] V}
    (hf : ρ.IsKerIntertwining ρ ψ₀ f) (hdet : LinearMap.det f ≠ 0) :
    Real.log (LinearMap.det f) =
      Real.log (LinearMap.det (blochBlockMap ρ ρ ψ₀ f (ψ₀.blochPair 0))) +
        ∑ j ∈ ψ₀.nonzeroBlochPairs, Real.log (LinearMap.det (blochBlockMap ρ ρ ψ₀ f j)) := by
  rw [hf.det_eq_mul_prod_nonzeroBlochPairs] at hdet ⊢
  rw [Real.log_mul (left_ne_zero_of_mul hdet) (right_ne_zero_of_mul hdet),
    Real.log_prod fun j hj ↦ prod_ne_zero_iff.1 (right_ne_zero_of_mul hdet) j hj]

/-! ### Projections onto ranges over the blocks -/

/-- **The projection onto the range of a map which commutes with `T_p` acts on each block as the
projection onto the range of the block**: for `x ∈ V_j`, `Π_D x = Π_{D_j} x`.  The vector
`Π_{D_j} x` lies in `ran D_j ⊆ ran D`, and `x - Π_{D_j} x`, a vector of the block orthogonal to
`ran D_j`, is orthogonal to `ran D` (`IsKerIntertwining.mem_orthogonal_range_of_mem_blochBlock`). -/
theorem IsKerIntertwining.starProjection_range_coe {D : U →ₗ[ℝ] V}
    (hD : τ.IsKerIntertwining ρ ψ₀ D) (hρ : ρ.IsUnitary)
    {j : Finset (AddChar H ℂ ⧸ AddSubgroup.zmultiples ψ₀)} (x : ρ.blochBlock ψ₀ j) :
    (range D).starProjection (x : V) =
      ((range (blochBlockMap τ ρ ψ₀ D j)).starProjection x : ρ.blochBlock ψ₀ j) := by
  set K := range (blochBlockMap τ ρ ψ₀ D j)
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero ?_ fun w hw ↦ ?_
  · obtain ⟨u, hu⟩ := K.starProjection_apply_mem x
    exact ⟨u, by rw [← hD.coe_blochBlockMap_apply, hu]⟩
  · rw [← Submodule.coe_sub]
    refine (Submodule.mem_orthogonal' _ _).1 (hD.mem_orthogonal_range_of_mem_blochBlock hρ
      (x - K.starProjection x).2 fun u hu ↦ ?_) w hw
    rw [← hD.coe_blochBlockMap_apply ⟨u, hu⟩, ← Submodule.coe_inner]
    exact Submodule.sub_starProjection_mem_orthogonal x _
      (mem_range_self (blochBlockMap τ ρ ψ₀ D j) _)

/-- **The block of `(1 - Π_D) A (1 - Π_D)` is `(1 - Π_{D_j}) A_j (1 - Π_{D_j})`** for maps `A` and
`D` which commute with `T_p` (Supplement `S-sec:symbols`, "Cosets": the gauge invariant Hessian
`h` of a block is formed with the blocks of `𝐇` and `D`), by
`IsKerIntertwining.starProjection_range_coe`. -/
theorem IsKerIntertwining.blochBlockMap_projCompress_orthogonal_range {A : V →ₗ[ℝ] V}
    (hA : ρ.IsKerIntertwining ρ ψ₀ A) {D : U →ₗ[ℝ] V} (hD : τ.IsKerIntertwining ρ ψ₀ D)
    (hρ : ρ.IsUnitary) (j : Finset (AddChar H ℂ ⧸ AddSubgroup.zmultiples ψ₀)) :
    blochBlockMap ρ ρ ψ₀ (A.projCompress (range D)ᗮ) j =
      (blochBlockMap ρ ρ ψ₀ A j).projCompress (range (blochBlockMap τ ρ ψ₀ D j))ᗮ := by
  have hP : ∀ x : ρ.blochBlock ψ₀ j, (range D)ᗮ.starProjection (x : V) =
      ((range (blochBlockMap τ ρ ψ₀ D j))ᗮ.starProjection x : ρ.blochBlock ψ₀ j) := fun x ↦ by
    simp only [Submodule.starProjection_orthogonal_val, hD.starProjection_range_coe hρ,
      Submodule.coe_sub]
  have hh : ρ.IsKerIntertwining ρ ψ₀ (A.projCompress (range D)ᗮ) :=
    IsIntertwiningMap.projCompress_orthogonal_range (hρ.comp _) hA hD
  ext x
  rw [hh.coe_blochBlockMap_apply, projCompress_apply, projCompress_apply, hP,
    ← hA.coe_blochBlockMap_apply, hP]

end BlockMap

end Representation
