module

public import CoreLean.WilsonLoop.ForMathlib.Analysis.Analytic.LinearMap
public import CoreLean.WilsonLoop.ForMathlib.RepresentationTheory.BlochTrace
public import CoreLean.WilsonLoop.ForMathlib.Topology.Algebra.Module.EndRingInverse

/-!
# Inverses and range projections on the Bloch blocks

Let `ρ` be an orthogonal representation of a finite abelian group `H` (the translations of a
torus) on a finite-dimensional real inner product space, and `ψ₀` a character of `H` (the plane
wave of a momentum `p`).  The blocks `f_𝒪` of the operators `f` which commute with the
translations `T_p = ker ψ₀` are multiplicative (`IsKerIntertwining.blochBlockMap_comp`), so:

* the block of the inverse of such an operator is the inverse of its block
  (`IsKerIntertwining.blochBlockMap_ringInverse`), and so is the Bloch fibre of the inverse of an
  operator commuting with all the translations (`IsIntertwiningMap.blochFibre_ringInverse`);
* the real Bloch projection of a pair `j'` vanishes on the blocks `j ≠ j'`
  (`blochBlockMap_realBlochProj_of_ne`), and an operator whose blocks vanish off `j'` factors
  through it (`IsKerIntertwining.comp_realBlochProj_of_blochBlockMap_eq_zero`);
* for `D` and `P` which commute with `T_p`, `P` vanishing on the block `𝒪`, the block on `𝒪` of
  `D (Dᵀ D + P)⁻¹ Dᵀ` is the orthogonal projection onto the range of the block of `D`, where the
  latter is injective (`IsKerIntertwining.blochBlockMap_comp_ringInverse_comp_adjoint`).

The last statement is how the projection `Π_D` onto the range of the covariant derivative, which
jumps at the trivial configuration (where `D` has the constants, of momentum `0`, as kernel), is
replaced by an operator analytic there with the same blocks off the coset `ℤp` of the momentum
`0` (Supplement `S-sec:symbols`, "Cosets": only the cosets `𝒪 ≠ ℤp` enter).

## Implementation notes

Goes with the real Bloch blocks of `Bloch.lean` (the isotypic components of the characters of a
finite abelian group, paired into real blocks); with them, a Mathlib candidate for a new file in
`Mathlib/RepresentationTheory/`, next to `Mathlib/RepresentationTheory/Invariants.lean`.

## References

* Supplement (`BALABAN_SUPPLEMENT.tex`) `S-sec:symbols` ("Cosets").
-/

@[expose] public section

open Filter Function LinearMap
open scoped InnerProductSpace Topology

noncomputable section

namespace Representation

/-! ### Sums and inverses of intertwining maps -/

namespace IsIntertwiningMap

section Semiring

variable {k G V W : Type*} [CommSemiring k] [Monoid G] [AddCommMonoid V] [Module k V]
  [AddCommMonoid W] [Module k W] {ρ : Representation k G V} {σ : Representation k G W}
  {f g : V →ₗ[k] W}

variable (ρ σ) in
/-- The zero map is intertwining. -/
theorem zero : ρ.IsIntertwiningMap σ 0 :=
  ⟨fun _ _ ↦ by simp⟩

/-- The sum of intertwining maps is intertwining. -/
theorem add (hf : ρ.IsIntertwiningMap σ f) (hg : ρ.IsIntertwiningMap σ g) :
    ρ.IsIntertwiningMap σ (f + g) :=
  ⟨fun x v ↦ by simp [hf.isIntertwining, hg.isIntertwining]⟩

/-- A multiple of an intertwining map is intertwining. -/
theorem smul (hf : ρ.IsIntertwiningMap σ f) (c : k) : ρ.IsIntertwiningMap σ (c • f) :=
  ⟨fun x v ↦ by simp [hf.isIntertwining]⟩

/-- **The inverse of an intertwining endomorphism is intertwining** (it is `0` if the endomorphism
is not invertible). -/
theorem ringInverse {f : Module.End k V} (hf : ρ.IsIntertwiningMap ρ f) :
    ρ.IsIntertwiningMap ρ (Ring.inverse f) := by
  refine isIntertwiningMap_iff_commute.2 fun x ↦ ?_
  have h := isIntertwiningMap_iff_commute.1 hf x
  by_cases hu : IsUnit f
  · obtain ⟨u, rfl⟩ := hu
    rw [Ring.inverse_unit]
    exact h.units_inv_left
  · rw [Ring.inverse_non_unit _ hu]
    exact Commute.zero_left _

end Semiring

variable {k G V W : Type*} [CommRing k] [Monoid G] [AddCommGroup V] [Module k V]
  [AddCommGroup W] [Module k W] {ρ : Representation k G V} {σ : Representation k G W}
  {f g : V →ₗ[k] W}

/-- The negative of an intertwining map is intertwining. -/
theorem neg (hf : ρ.IsIntertwiningMap σ f) : ρ.IsIntertwiningMap σ (-f) :=
  ⟨fun x v ↦ by simp [hf.isIntertwining]⟩

/-- The difference of intertwining maps is intertwining. -/
theorem sub (hf : ρ.IsIntertwiningMap σ f) (hg : ρ.IsIntertwiningMap σ g) :
    ρ.IsIntertwiningMap σ (f - g) :=
  ⟨fun x v ↦ by simp [hf.isIntertwining, hg.isIntertwining]⟩

/-- **The inverse of a continuous intertwining endomorphism is intertwining**, on a
finite-dimensional space (`IsIntertwiningMap.ringInverse`,
`ContinuousLinearMap.coe_ringInverse`). -/
theorem ringInverse_continuousLinearMap {𝕜 V : Type*} [NontriviallyNormedField 𝕜]
    [CompleteSpace 𝕜] [NormedAddCommGroup V] [NormedSpace 𝕜 V] [FiniteDimensional 𝕜 V]
    {ρ : Representation 𝕜 G V} {a : V →L[𝕜] V} (ha : ρ.IsIntertwiningMap ρ (a : V →ₗ[𝕜] V)) :
    ρ.IsIntertwiningMap ρ ((Ring.inverse a : V →L[𝕜] V) : V →ₗ[𝕜] V) := by
  have h : ((Ring.inverse a : V →L[𝕜] V) : V →ₗ[𝕜] V) = Ring.inverse (a : V →ₗ[𝕜] V) :=
    ContinuousLinearMap.coe_ringInverse a
  exact h ▸ ha.ringInverse

end IsIntertwiningMap

/-- **The real Bloch projections commute with the representation** of the abelian group. -/
theorem isIntertwiningMap_realBlochProj {H V : Type*} [AddCommGroup H] [Fintype H]
    [AddCommGroup V] [Module ℝ V] (ρ : Representation ℝ (Multiplicative H) V) (ψ₀ : AddChar H ℂ)
    (j : Finset (AddChar H ℂ ⧸ AddSubgroup.zmultiples ψ₀)) :
    ρ.IsIntertwiningMap ρ (ρ.realBlochProj ψ₀ j) :=
  isIntertwiningMap_iff_commute.2 fun g ↦ (ρ.commute_realBlochProj ψ₀ (f := ρ g)
    (fun y _ ↦ by rw [Commute, SemiconjBy, ← map_mul, ← map_mul, mul_comm]) j).symm

/-! ### Fibres of inverses -/

/-- **The fibre of the inverse of an operator commuting with the translations is the inverse of
its fibre** (Supplement `S-sec:symbols`, "Symbols": "inverses ... are taken fibrewise"): the
fibres of `T⁻¹ T = 1` and `T T⁻¹ = 1` are `T⁻¹^(χ) T̂(χ) = 1` and `T̂(χ) T⁻¹^(χ) = 1`
(`IsIntertwiningMap.blochFibre_comp`, `IsIntertwiningMap.ringInverse`). -/
theorem IsIntertwiningMap.blochFibre_ringInverse {k H D X V : Type*} [CommRing k] [AddCommGroup H]
    [AddAction H X] [AddCommGroup V] [Module k V] {c : AddAction.FundamentalChart H D X}
    {χ : AddChar H k} {T : Module.End k (X → V)}
    (hT : (translation k V H X).IsIntertwiningMap (translation k V H X) T) (hU : IsUnit T) :
    blochFibre c c χ (Ring.inverse T) = Ring.inverse (blochFibre c c χ T) := by
  have hfib : ∀ {S S' : Module.End k (X → V)},
      (translation k V H X).IsIntertwiningMap (translation k V H X) S' → S * S' = 1 →
        blochFibre c c χ S * blochFibre c c χ S' = 1 := fun hS' h ↦ by
    rw [Module.End.mul_eq_comp, ← hS'.blochFibre_comp, ← Module.End.mul_eq_comp, h,
      Module.End.one_eq_id, blochFibre_id, Module.End.one_eq_id]
  exact (Ring.inverse_unit ⟨_, _, hfib hT.ringInverse (Ring.mul_inverse_cancel _ hU),
    hfib hT (Ring.inverse_mul_cancel _ hU)⟩).symm

/-! ### Blocks -/

variable {H V W : Type*} [AddCommGroup H] [Fintype H]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  {ρ : Representation ℝ (Multiplicative H) V} {σ : Representation ℝ (Multiplicative H) W}
  {ψ₀ : AddChar H ℂ}

omit [FiniteDimensional ℝ V] in
/-- The block of a difference is the difference of the blocks. -/
theorem blochBlockMap_sub (f g : V →ₗ[ℝ] W)
    (j : Finset (AddChar H ℂ ⧸ AddSubgroup.zmultiples ψ₀)) :
    blochBlockMap ρ σ ψ₀ (f - g) j = blochBlockMap ρ σ ψ₀ f j - blochBlockMap ρ σ ψ₀ g j := by
  simp [blochBlockMap, sub_comp, comp_sub]

variable (ρ ψ₀) in
/-- The block of the identity, as a continuous linear map of the operators, is the identity. -/
@[simp]
theorem blochBlockMapL_one (j : Finset (AddChar H ℂ ⧸ AddSubgroup.zmultiples ψ₀)) :
    ρ.blochBlockMapL ψ₀ j 1 = 1 :=
  ContinuousLinearMap.coe_injective (blochBlockMap_id j)

/-- **The real Bloch projection of a pair `j'` vanishes on the blocks `j ≠ j'`**: the real Bloch
projections are orthogonal idempotents. -/
theorem blochBlockMap_realBlochProj_of_ne {j j' : Finset (AddChar H ℂ ⧸ AddSubgroup.zmultiples ψ₀)}
    (h : j ≠ j') : blochBlockMap ρ ρ ψ₀ (ρ.realBlochProj ψ₀ j') j = 0 := by
  have hP : ρ.IsKerIntertwining ρ ψ₀ (ρ.realBlochProj ψ₀ j') :=
    (isIntertwiningMap_realBlochProj ρ ψ₀ j').comp_monoidHom _
  ext ⟨_, w, rfl⟩
  rw [hP.coe_blochBlockMap_apply, ← mul_apply_eq_comp,
    (ρ.completeOrthogonalIdempotents_realBlochProj ψ₀).ortho h.symm]
  rfl

omit [FiniteDimensional ℝ V] in
/-- **A map which commutes with `T_p` and whose blocks vanish off the pair `j₀` factors through
the real Bloch projection of `j₀`**: `f = f P_{j₀}`, the real Bloch projections being a complete
family of orthogonal idempotents and `f` vanishing on the blocks `j ≠ j₀`. -/
theorem IsKerIntertwining.comp_realBlochProj_of_blochBlockMap_eq_zero {f : V →ₗ[ℝ] W}
    (hf : ρ.IsKerIntertwining σ ψ₀ f) {j₀ : Finset (AddChar H ℂ ⧸ AddSubgroup.zmultiples ψ₀)}
    (h : ∀ j ≠ j₀, blochBlockMap ρ σ ψ₀ f j = 0) : f ∘ₗ ρ.realBlochProj ψ₀ j₀ = f := by
  ext v
  have hv : v = ∑ j, ρ.realBlochProj ψ₀ j v := by
    simpa using congr($((ρ.completeOrthogonalIdempotents_realBlochProj ψ₀).complete) v).symm
  conv_rhs => rw [hv, map_sum]
  rw [LinearMap.comp_apply, Finset.sum_eq_single j₀ (fun j _ hj ↦ ?_)
    fun h ↦ absurd (Finset.mem_univ _) h]
  rw [← hf.coe_blochBlockMap_apply (j := j) ⟨_, v, rfl⟩, h j hj, LinearMap.zero_apply,
    Submodule.coe_zero]

omit [FiniteDimensional ℝ V] in
/-- The form of a real Bloch projection of an orthogonal representation is the square of its
norm. -/
theorem IsUnitary.inner_realBlochProj_self (hρ : ρ.IsUnitary)
    (j : Finset (AddChar H ℂ ⧸ AddSubgroup.zmultiples ψ₀)) (x : V) :
    ⟪x, ρ.realBlochProj ψ₀ j x⟫_ℝ = ‖ρ.realBlochProj ψ₀ j x‖ ^ 2 := by
  conv_lhs => rw [← (ρ.completeOrthogonalIdempotents_realBlochProj ψ₀).idem j, mul_apply_eq_comp,
    ← hρ.isSymmetric_realBlochProj ψ₀ j]
  exact real_inner_self_eq_norm_sq _

omit [FiniteDimensional ℝ V] in
/-- **The real Bloch projections of an orthogonal representation are positive**: they are
symmetric idempotents (`IsUnitary.isSymmetric_realBlochProj`). -/
theorem IsUnitary.isPositive_realBlochProj (hρ : ρ.IsUnitary)
    (j : Finset (AddChar H ℂ ⧸ AddSubgroup.zmultiples ψ₀)) :
    (ρ.realBlochProj ψ₀ j).IsPositive :=
  ((ρ.completeOrthogonalIdempotents_realBlochProj ψ₀).idem j).isPositive_iff_isSymmetric.2
    (hρ.isSymmetric_realBlochProj ψ₀ j)

omit [FiniteDimensional ℝ V] in
/-- **The real Bloch projections of an orthogonal representation are contractions**, being
orthogonal projections. -/
theorem IsUnitary.norm_realBlochProj_apply_le (hρ : ρ.IsUnitary)
    (j : Finset (AddChar H ℂ ⧸ AddSubgroup.zmultiples ψ₀)) (x : V) :
    ‖ρ.realBlochProj ψ₀ j x‖ ≤ ‖x‖ := by
  obtain h | h := (norm_nonneg (ρ.realBlochProj ψ₀ j x)).eq_or_lt
  · exact h ▸ norm_nonneg x
  · refine le_of_mul_le_mul_right ?_ h
    rw [← sq, ← hρ.inner_realBlochProj_self]
    exact real_inner_le_norm _ _

/-- **The block of the inverse of an invertible operator which commutes with `T_p` is the inverse
of its block.** -/
theorem IsKerIntertwining.blochBlockMap_ringInverse {f : Module.End ℝ V}
    (hf : ρ.IsKerIntertwining ρ ψ₀ f) (hu : IsUnit f)
    (j : Finset (AddChar H ℂ ⧸ AddSubgroup.zmultiples ψ₀)) :
    blochBlockMap ρ ρ ψ₀ (Ring.inverse f) j = Ring.inverse (blochBlockMap ρ ρ ψ₀ f j) := by
  have h1 : blochBlockMap ρ ρ ψ₀ (Ring.inverse f) j * blochBlockMap ρ ρ ψ₀ f j = 1 := by
    rw [Module.End.mul_eq_comp, ← hf.blochBlockMap_comp, ← Module.End.mul_eq_comp,
      Ring.inverse_mul_cancel _ hu, Module.End.one_eq_id, blochBlockMap_id, Module.End.one_eq_id]
  exact (Ring.inverse_unit ⟨_, _, mul_eq_one_comm.1 h1, h1⟩).symm

omit [Fintype H] in
/-- The inverse of a continuous operator which commutes with `T_p` commutes with `T_p`. -/
theorem IsKerIntertwining.ringInverse_continuousLinearMap {a : V →L[ℝ] V}
    (ha : ρ.IsKerIntertwining ρ ψ₀ (a : V →ₗ[ℝ] V)) :
    ρ.IsKerIntertwining ρ ψ₀ ((Ring.inverse a : V →L[ℝ] V) : V →ₗ[ℝ] V) :=
  IsIntertwiningMap.ringInverse_continuousLinearMap ha

/-- **The blocks of an invertible continuous operator which commutes with `T_p` are
invertible** (`IsKerIntertwining.isUnit_blochBlockMap`). -/
theorem IsKerIntertwining.isUnit_blochBlockMapL {a : V →L[ℝ] V}
    (ha : ρ.IsKerIntertwining ρ ψ₀ (a : V →ₗ[ℝ] V)) (hu : IsUnit a)
    (j : Finset (AddChar H ℂ ⧸ AddSubgroup.zmultiples ψ₀)) : IsUnit (ρ.blochBlockMapL ψ₀ j a) :=
  (ha.isUnit_blochBlockMap (hu.map (Module.End.toContinuousLinearMap V).symm) j).map
    (Module.End.toContinuousLinearMap _)

/-- **Near a point where a continuous family of operators is invertible and commutes with `T_p`,
its blocks are invertible.** -/
theorem eventually_isUnit_blochBlockMapL {X : Type*} [TopologicalSpace X] {A : X → V →L[ℝ] V}
    {x₀ : X} (hA : ContinuousAt A x₀) (hk : ρ.IsKerIntertwining ρ ψ₀ (A x₀ : V →ₗ[ℝ] V))
    (hu : IsUnit (A x₀)) (j : Finset (AddChar H ℂ ⧸ AddSubgroup.zmultiples ψ₀)) :
    ∀ᶠ x in 𝓝 x₀, IsUnit (ρ.blochBlockMapL ψ₀ j (A x)) :=
  ((ρ.blochBlockMapL ψ₀ j).continuous.continuousAt.comp hA).eventually
    (Units.isOpen.mem_nhds (IsKerIntertwining.isUnit_blochBlockMapL hk hu j))

/-- **On a block where `P` vanishes, `D (Dᵀ D + P)⁻¹ Dᵀ` is the orthogonal projection onto the
range of the block of `D`**: for `D` and `P` which commute with `T_p`, `Dᵀ D + P` invertible, and
the block of `D` injective.  On the block, `Dᵀ D + P` is `D_𝒪ᵀ D_𝒪`, and the projection onto the
range of the injective `D_𝒪` is `D_𝒪 (D_𝒪ᵀ D_𝒪)⁻¹ D_𝒪ᵀ`
(`LinearMap.starProjection_range_of_injective`). -/
theorem IsKerIntertwining.blochBlockMap_comp_ringInverse_comp_adjoint (hρ : ρ.IsUnitary)
    (hσ : σ.IsUnitary) {D : W →ₗ[ℝ] V} (hD : σ.IsKerIntertwining ρ ψ₀ D) {P : Module.End ℝ W}
    (hP : σ.IsKerIntertwining σ ψ₀ P) (hu : IsUnit (D.adjoint ∘ₗ D + P))
    {j : Finset (AddChar H ℂ ⧸ AddSubgroup.zmultiples ψ₀)}
    (hPj : blochBlockMap σ σ ψ₀ P j = 0) (hinj : Injective (blochBlockMap σ ρ ψ₀ D j)) :
    blochBlockMap ρ ρ ψ₀ (D ∘ₗ Ring.inverse (D.adjoint ∘ₗ D + P) ∘ₗ D.adjoint) j =
      ((range (blochBlockMap σ ρ ψ₀ D j)).starProjection : _ →ₗ[ℝ] _) := by
  have hDa : ρ.IsKerIntertwining σ ψ₀ D.adjoint := IsKerIntertwining.adjoint hD hσ hρ
  have hM : σ.IsKerIntertwining σ ψ₀ (D.adjoint ∘ₗ D + P) :=
    IsIntertwiningMap.add (IsIntertwiningMap.comp hDa hD) hP
  have hMj : blochBlockMap σ σ ψ₀ (D.adjoint ∘ₗ D + P) j =
      (blochBlockMap σ ρ ψ₀ D j).adjoint ∘ₗ blochBlockMap σ ρ ψ₀ D j := by
    rw [blochBlockMap_add, hD.blochBlockMap_comp, hPj, add_zero, adjoint_blochBlockMap]
  rw [IsKerIntertwining.blochBlockMap_comp (IsIntertwiningMap.comp
      (IsIntertwiningMap.ringInverse hM) hDa), hDa.blochBlockMap_comp,
    IsKerIntertwining.blochBlockMap_ringInverse hM hu, hMj, ← adjoint_blochBlockMap,
    starProjection_range_of_injective hinj]

end Representation
