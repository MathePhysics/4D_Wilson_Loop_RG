module

public import CoreLean.WilsonLoop.ForMathlib.Analysis.InnerProductSpace.CompressionIsometry
public import CoreLean.WilsonLoop.ForMathlib.Data.Finset.Image
public import CoreLean.WilsonLoop.ForMathlib.RepresentationTheory.BlochBlock

/-!
# The real Bloch blocks along an isomorphism of the groups

Let `R : G ≃+ G'` be an isomorphism of finite abelian groups and `ψ₀`, `ψ₀'` characters with
`ψ₀' ∘ R = ψ₀`, so that `R` carries the kernel `ker ψ₀` (the translations `T_p`) onto `ker ψ₀'`.
The characters `χ ↦ χ ∘ R⁻¹` carry the cosets of `ℤψ₀` onto those of `ℤψ₀'`
(`AddChar.cosetAddEquiv`), hence the pairs `{𝒪, -𝒪}` of cosets `𝒪 ≠ ℤψ₀` onto those of `ψ₀'`
(`AddChar.mem_nonzeroBlochPairs_finsetCongr`).

A linear map `e` with `e ρ(g) = ρ'(R g) e` for the `g ∈ ker ψ₀` carries the real Bloch projection of
a pair `j` to that of the pair `R j` (`Representation.comp_realBlochProj_of_addEquiv`), and a linear
equivalence carries the block `X_j` onto the block `X'_{R j}`
(`Representation.blochBlock_finsetCongr`).  So, for a linear isometry `e` of this kind and operators
with `f' e = e f`, the blocks of `f` and `f'` on `j` and on `R j` have the same determinant
(`Representation.det_blochBlockMap_finsetCongr`), and the coset sums over the pairs `{𝒪, -𝒪}`
with `𝒪 ≠ ℤψ₀` agree (`Representation.sum_nonzeroBlochPairs_of_addEquiv`).  The isometries which
commute with `T_p` and fix `ψ₀` are the case `R = id`
(`Representation.det_blochBlockMap_of_apply_eq`); the symmetries `x ↦ R x + t` of a torus act on
the fields with a linear part `R` which moves the plane waves, `ψ_{Rq} ∘ R = ψ_q`.

## Main definitions

* `AddChar.compAddEquiv R`: the characters along `R : A ≃+ B`, `ψ ↦ ψ ∘ R`.
* `AddChar.cosetAddEquiv R hψ`: the cosets of `ℤψ₀` along `R`, `χ + ℤψ₀ ↦ χ ∘ R⁻¹ + ℤψ₀'`.
* `AddChar.kerAddEquiv R hψ`: `R` restricted to the kernels, `ker ψ₀ ≃+ ker ψ₀'`
  (`AddChar.map_ker_of_compAddMonoidHom_eq`).

## Main statements

* `AddChar.blochPair_compAddEquiv_symm`, `AddChar.mem_nonzeroBlochPairs_finsetCongr`: the pairs
  `{𝒪, -𝒪}` along `R`.
* `Representation.IsIntertwiningMap.comp_realIsotypicProj_addEquiv`: the real isotypic projections
  along an isomorphism of the groups.
* `Representation.comp_realBlochProj_of_addEquiv`, `Representation.blochBlock_finsetCongr`: the
  real Bloch projections and blocks along `R`, for maps which intertwine only the translations of
  `ker ψ₀`.
* `Representation.det_blochBlockMap_finsetCongr`,
  `Representation.sum_nonzeroBlochPairs_of_addEquiv`: **the determinants of the blocks, and their
  coset sums, are invariant**; `Representation.det_blochBlockMap_of_apply_eq` is the case
  `R = id` (`AddChar.cosetAddEquiv_refl`).

## Implementation notes

The hypothesis on `e` is `ρ.IsKerIntertwining (ρ' ∘ R) ψ₀ e`: `e` intertwines the restrictions to
`ker ψ₀` of `ρ` and of `ρ'` along `R`.  It is weaker than intertwining the whole group, which
fails for the isometries which depend on a configuration fixed only by `ker ψ₀`.

Goes with the real Bloch blocks of `Bloch.lean` (the isotypic components of the characters of a
finite abelian group, paired into real blocks); with them, a Mathlib candidate for a new file in
`Mathlib/RepresentationTheory/`, next to `Mathlib/RepresentationTheory/Invariants.lean`.

## References

* Supplement (`BALABAN_SUPPLEMENT.tex`), `S-sec:symbols` ("Cosets"); the invariance of `B_F` under
  the lattice symmetries (the remark after `S-lem:angular-coefficient`).
-/

@[expose] public section

open Finset

noncomputable section

namespace AddChar

section Comp

variable {A B M : Type*} [AddMonoid A] [AddMonoid B] [CommMonoid M]

/-- **The characters along an additive equivalence** `R : A ≃+ B`: `ψ ↦ ψ ∘ R`, an additive
equivalence of the duals. -/
@[simps]
def compAddEquiv (R : A ≃+ B) : AddChar B M ≃+ AddChar A M where
  toFun ψ := ψ.compAddMonoidHom R
  invFun ψ := ψ.compAddMonoidHom R.symm
  left_inv ψ := by ext; simp
  right_inv ψ := by ext; simp
  map_add' ψ φ := by ext; simp

end Comp

section Coset

variable {G G' : Type*} [AddCommGroup G] [AddCommGroup G'] (R : G ≃+ G') {ψ₀ : AddChar G ℂ}
  {ψ₀' : AddChar G' ℂ}

/-- **The cosets of `ℤψ₀` along an isomorphism `R` of the groups with `ψ₀' ∘ R = ψ₀`**:
`χ + ℤψ₀ ↦ χ ∘ R⁻¹ + ℤψ₀'`. -/
def cosetAddEquiv (hψ : ψ₀'.compAddMonoidHom R = ψ₀) :
    AddChar G ℂ ⧸ AddSubgroup.zmultiples ψ₀ ≃+ AddChar G' ℂ ⧸ AddSubgroup.zmultiples ψ₀' :=
  QuotientAddGroup.congr _ _ (compAddEquiv R).symm <| by
    rw [AddMonoidHom.map_zmultiples, ← hψ]
    exact congrArg _ ((compAddEquiv R).symm_apply_apply ψ₀')

@[simp]
theorem cosetAddEquiv_mk (hψ : ψ₀'.compAddMonoidHom R = ψ₀) (χ : AddChar G ℂ) :
    cosetAddEquiv R hψ χ = ((compAddEquiv R).symm χ : AddChar G' ℂ ⧸ _) :=
  rfl

/-- Along the identity the cosets are fixed. -/
@[simp]
theorem cosetAddEquiv_refl (hψ : ψ₀.compAddMonoidHom (AddEquiv.refl G) = ψ₀) :
    cosetAddEquiv (AddEquiv.refl G) hψ = AddEquiv.refl _ := by
  ext O
  induction O using QuotientAddGroup.induction_on
  rfl

/-- **`R` carries the kernel of `ψ₀` onto that of `ψ₀'`** when `ψ₀' ∘ R = ψ₀`; on a torus, with
`R` the linear part of a symmetry, it carries the translations `T_p` which fix `ψ_q` to those which
fix `ψ_{Rq}`. -/
theorem map_ker_of_compAddMonoidHom_eq (hψ : ψ₀'.compAddMonoidHom R = ψ₀) :
    ψ₀.ker.map (R : G →+ G') = ψ₀'.ker := by
  ext g
  simp only [AddSubgroup.mem_map, mem_ker]
  refine ⟨?_, fun hg ↦ ⟨R.symm g, ?_, R.apply_symm_apply g⟩⟩
  · rintro ⟨g, hg, rfl⟩
    rw [← hg, ← hψ]
    rfl
  · rw [← hψ, compAddMonoidHom_apply]
    simpa using hg

/-- **The kernels along `R`**: `R` restricts to an isomorphism `ker ψ₀ ≃+ ker ψ₀'` when
`ψ₀' ∘ R = ψ₀` (`map_ker_of_compAddMonoidHom_eq`). -/
def kerAddEquiv (hψ : ψ₀'.compAddMonoidHom R = ψ₀) : ψ₀.ker ≃+ ψ₀'.ker :=
  (R.addSubgroupMap ψ₀.ker).trans <| AddEquiv.addSubgroupCongr <|
    map_ker_of_compAddMonoidHom_eq R hψ

@[simp]
theorem coe_kerAddEquiv_apply (hψ : ψ₀'.compAddMonoidHom R = ψ₀) (g : ψ₀.ker) :
    (kerAddEquiv R hψ g : G') = R g :=
  rfl

@[simp]
theorem coe_kerAddEquiv_symm_apply (hψ : ψ₀'.compAddMonoidHom R = ψ₀) (g : ψ₀'.ker) :
    ((kerAddEquiv R hψ).symm g : G) = R.symm g :=
  rfl

/-- **The pair `{𝒪, -𝒪}` of `χ ∘ R⁻¹` is the image of that of `χ`.** -/
theorem blochPair_compAddEquiv_symm (hψ : ψ₀'.compAddMonoidHom R = ψ₀) (χ : AddChar G ℂ) :
    ψ₀'.blochPair ((compAddEquiv R).symm χ) =
      (cosetAddEquiv R hψ).toEquiv.finsetCongr (ψ₀.blochPair χ) := by
  classical
  simp [blochPair, Equiv.finsetCongr_apply, Finset.map_insert, map_neg]

/-- **The pair of the coset `ℤψ₀` goes to that of `ℤψ₀'`.** -/
@[simp]
theorem finsetCongr_cosetAddEquiv_blochPair_zero (hψ : ψ₀'.compAddMonoidHom R = ψ₀) :
    (cosetAddEquiv R hψ).toEquiv.finsetCongr (ψ₀.blochPair 0) = ψ₀'.blochPair 0 := by
  rw [← blochPair_compAddEquiv_symm R hψ, map_zero]

variable {R} in
/-- **The pairs `{𝒪, -𝒪}` of cosets `𝒪 ≠ ℤψ₀` correspond along `R`**: `R j` is such a pair for
`ψ₀'` exactly when `j` is one for `ψ₀`. -/
theorem mem_nonzeroBlochPairs_finsetCongr [Fintype G] [Fintype G']
    (hψ : ψ₀'.compAddMonoidHom R = ψ₀) {j : Finset (AddChar G ℂ ⧸ AddSubgroup.zmultiples ψ₀)} :
    (cosetAddEquiv R hψ).toEquiv.finsetCongr j ∈ ψ₀'.nonzeroBlochPairs ↔
      j ∈ ψ₀.nonzeroBlochPairs := by
  set τ := (cosetAddEquiv R hψ).toEquiv.finsetCongr
  have key := blochPair_compAddEquiv_symm R hψ
  rw [mem_nonzeroBlochPairs, mem_nonzeroBlochPairs, ← finsetCongr_cosetAddEquiv_blochPair_zero R hψ,
    τ.injective.ne_iff]
  refine and_congr_right fun _ ↦ ⟨fun ⟨ψ', hψ'⟩ ↦ ⟨compAddEquiv R ψ', τ.injective ?_⟩,
    fun ⟨χ, hχ⟩ ↦ ⟨(compAddEquiv R).symm χ, by rw [key, hχ]⟩⟩
  rw [← key, AddEquiv.symm_apply_apply, hψ']

end Coset

end AddChar

namespace Representation

open AddChar

variable {G G' V V' : Type*} [AddCommGroup G] [Fintype G] [AddCommGroup G'] [Fintype G']

section Module

variable [AddCommGroup V] [Module ℝ V] [AddCommGroup V'] [Module ℝ V']
  {ρ : Representation ℝ (Multiplicative G) V} {ρ' : Representation ℝ (Multiplicative G') V'}
  {R : G ≃+ G'} {e : V →ₗ[ℝ] V'}

/-- **The real isotypic projections along an isomorphism of the groups**: if `e ρ(g) = ρ'(R g) e`
for all `g`, then `e` carries the real isotypic projection of a set `s` of characters closed
under `χ ↦ -χ` to that of the set `s ∘ R⁻¹` (`realIsotypicProj_eq_comp` along `R`). -/
theorem IsIntertwiningMap.comp_realIsotypicProj_addEquiv
    (he : ρ.IsIntertwiningMap (ρ'.comp (R : G →+ G').toMultiplicative) e)
    {s : Finset (AddChar G ℂ)} (hs : ∀ χ ∈ s, -χ ∈ s) :
    e ∘ₗ ρ.realIsotypicProj s =
      ρ'.realIsotypicProj ((compAddEquiv R).symm.toEquiv.finsetCongr s) ∘ₗ e := by
  classical
  rw [ρ'.realIsotypicProj_eq_comp (R : G →+ G') (fun ψ hψ ↦ ?_) fun ψ _ ψ' h ↦ ?_]
  · have : ((compAddEquiv R).symm.toEquiv.finsetCongr s).image
        (·.compAddMonoidHom (R : G →+ G')) = s := by
      ext χ
      simp only [Equiv.finsetCongr_apply, mem_image, mem_map_equiv, AddEquiv.toEquiv_eq_coe,
        AddEquiv.coe_toEquiv_symm, AddEquiv.symm_symm, compAddEquiv_apply]
      exact ⟨fun ⟨a, ha, h⟩ ↦ h ▸ ha, fun h ↦ ⟨(compAddEquiv R).symm χ,
        by rwa [← compAddEquiv_apply, AddEquiv.apply_symm_apply],
        by rw [← compAddEquiv_apply, AddEquiv.apply_symm_apply]⟩⟩
    rw [this]
    exact he.comp_asAlgebraHom _
  · simp only [Equiv.finsetCongr_apply, mem_map_equiv, AddEquiv.toEquiv_eq_coe,
      AddEquiv.coe_toEquiv_symm, AddEquiv.symm_symm, map_neg] at hψ ⊢
    exact hs _ hψ
  · have : ψ' = ψ := (compAddEquiv R).injective h
    rwa [this]

variable {ψ₀ : AddChar G ℂ} {ψ₀' : AddChar G' ℂ}

/-- The real Bloch projection of `j` is the real isotypic projection of the restrictions of its
characters to `ker ψ₀`, for the translations of `ker ψ₀` (`realIsotypicProj_eq_comp`): the
characters of a pair `{𝒪, -𝒪}` are the full fibres of the restriction. -/
theorem realBlochProj_eq_comp_subtype [Fintype ψ₀.ker]
    (ρ : Representation ℝ (Multiplicative G) V)
    (j : Finset (AddChar G ℂ ⧸ AddSubgroup.zmultiples ψ₀)) :
    ρ.realBlochProj ψ₀ j = realIsotypicProj (ρ.comp ψ₀.ker.subtype.toMultiplicative)
      (({χ | ψ₀.blochPair χ = j} : Finset (AddChar G ℂ)).image
        (·.compAddMonoidHom ψ₀.ker.subtype)) := by
  refine ρ.realIsotypicProj_eq_comp _ (fun ψ hψ ↦ ?_) fun ψ hψ ψ' h ↦ ?_
  · simp only [mem_filter, mem_univ, true_and] at hψ ⊢
    rwa [blochPair_neg]
  · simp only [mem_filter, mem_univ, true_and] at hψ ⊢
    rw [← hψ]
    exact blochPair_eq_of_mk_eq (compAddMonoidHom_ker_subtype_eq_iff.1 h)

/-- **The real Bloch projections along an isomorphism of the groups**: if `ψ₀' ∘ R = ψ₀` and
`e ρ(g) = ρ'(R g) e` for the `g ∈ ker ψ₀` (the translations `T_p`), then `e` carries the real
Bloch projection of `j` to that of the pair `R j` (`AddChar.cosetAddEquiv`).  The map `e` need not
intertwine the translations off `ker ψ₀`. -/
theorem comp_realBlochProj_of_addEquiv (hψ : ψ₀'.compAddMonoidHom R = ψ₀)
    (he : ρ.IsKerIntertwining (ρ'.comp (R : G →+ G').toMultiplicative) ψ₀ e)
    (j : Finset (AddChar G ℂ ⧸ AddSubgroup.zmultiples ψ₀)) :
    e ∘ₗ ρ.realBlochProj ψ₀ j =
      ρ'.realBlochProj ψ₀' ((cosetAddEquiv R hψ).toEquiv.finsetCongr j) ∘ₗ e := by
  classical
  set RK := kerAddEquiv R hψ
  have he' : IsIntertwiningMap (ρ.comp ψ₀.ker.subtype.toMultiplicative)
      ((ρ'.comp ψ₀'.ker.subtype.toMultiplicative).comp (RK : ψ₀.ker →+ ψ₀'.ker).toMultiplicative)
      e :=
    ⟨he.isIntertwining⟩
  rw [realBlochProj_eq_comp_subtype, realBlochProj_eq_comp_subtype,
    he'.comp_realIsotypicProj_addEquiv fun χ hχ ↦ ?_]
  · congr 2
    ext χ'
    rw [Equiv.mem_finsetCongr, mem_image, mem_image]
    simp only [mem_filter, mem_univ, true_and]
    simp only [AddEquiv.toEquiv_eq_coe, AddEquiv.coe_toEquiv_symm, AddEquiv.symm_symm]
    constructor
    · rintro ⟨χ, hχ, hχχ'⟩
      refine ⟨(compAddEquiv R).symm χ, by rw [blochPair_compAddEquiv_symm R hψ, hχ]; rfl, ?_⟩
      ext g
      have := DFunLike.congr_fun hχχ' (RK.symm g)
      simp only [compAddEquiv_apply, compAddMonoidHom_apply, AddSubgroup.coe_subtype, RK,
        coe_kerAddEquiv_symm_apply] at this
      simpa using this
    · rintro ⟨χ, hχ, rfl⟩
      refine ⟨compAddEquiv R χ, ?_, rfl⟩
      apply ((cosetAddEquiv R hψ).toEquiv.finsetCongr).injective
      rw [← blochPair_compAddEquiv_symm R hψ, AddEquiv.symm_apply_apply]
      exact hχ
  · simp only [mem_image, mem_filter, mem_univ, true_and] at hχ ⊢
    obtain ⟨ψ, hψ, rfl⟩ := hχ
    exact ⟨-ψ, by rwa [blochPair_neg], rfl⟩

/-- **The real Bloch blocks along an isomorphism of the groups**: a linear equivalence `e` with
`e ρ(g) = ρ'(R g) e` for the `g ∈ ker ψ₀` carries the block `X_j` onto the block `X'_{R j}`. -/
theorem blochBlock_finsetCongr (e : V ≃ₗ[ℝ] V') (hψ : ψ₀'.compAddMonoidHom R = ψ₀)
    (he : ρ.IsKerIntertwining (ρ'.comp (R : G →+ G').toMultiplicative) ψ₀ (e : V →ₗ[ℝ] V'))
    (j : Finset (AddChar G ℂ ⧸ AddSubgroup.zmultiples ψ₀)) :
    ρ'.blochBlock ψ₀' ((cosetAddEquiv R hψ).toEquiv.finsetCongr j) =
      (ρ.blochBlock ψ₀ j).map (e : V →ₗ[ℝ] V') := by
  rw [blochBlock, blochBlock, ← LinearMap.range_comp,
    comp_realBlochProj_of_addEquiv (e := (e : V →ₗ[ℝ] V')) hψ he j,
    LinearMap.range_comp_of_range_eq_top _ e.range]

end Module

section InnerProduct

variable [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup V'] [InnerProductSpace ℝ V'] [FiniteDimensional ℝ V']
  {ρ : Representation ℝ (Multiplicative G) V} {ρ' : Representation ℝ (Multiplicative G') V'}
  {R : G ≃+ G'} {ψ₀ : AddChar G ℂ} {ψ₀' : AddChar G' ℂ} {f : V →ₗ[ℝ] V} {f' : V' →ₗ[ℝ] V'}

/-- **The determinants of the blocks of conjugate operators along an isomorphism of the groups are
equal**: if `f' e = e f` for a linear isometry `e` with `e ρ(g) = ρ'(R g) e` for the `g ∈ ker ψ₀`,
the block of `f'` on `R j` and the block of `f` on `j` have the same determinant
(`blochBlock_finsetCongr`, `LinearMap.det_compress_map_of_semiconj`), whether or not `f`, `f'`
commute with the translations. -/
theorem det_blochBlockMap_finsetCongr (e : V ≃ₗᵢ[ℝ] V') (hψ : ψ₀'.compAddMonoidHom R = ψ₀)
    (he : ρ.IsKerIntertwining (ρ'.comp (R : G →+ G').toMultiplicative) ψ₀
      (e.toLinearEquiv : V →ₗ[ℝ] V'))
    (hf : ∀ v, f' (e v) = e (f v)) (j : Finset (AddChar G ℂ ⧸ AddSubgroup.zmultiples ψ₀)) :
    LinearMap.det (blochBlockMap ρ' ρ' ψ₀' f' ((cosetAddEquiv R hψ).toEquiv.finsetCongr j)) =
      LinearMap.det (blochBlockMap ρ ρ ψ₀ f j) := by
  rw [blochBlockMap_self, blochBlockMap_self,
    blochBlock_finsetCongr e.toLinearEquiv hψ he j]
  exact LinearMap.det_compress_map_of_semiconj e (fun v ↦ (hf v).symm) _

/-- `det_blochBlockMap_finsetCongr` with the image of `j` given as any `j'` equal to it, so that it
may be one which is equal without being so by definition (along the identity, `j` itself). -/
theorem det_blochBlockMap_of_eq_finsetCongr (e : V ≃ₗᵢ[ℝ] V') (hψ : ψ₀'.compAddMonoidHom R = ψ₀)
    (he : ρ.IsKerIntertwining (ρ'.comp (R : G →+ G').toMultiplicative) ψ₀
      (e.toLinearEquiv : V →ₗ[ℝ] V'))
    (hf : ∀ v, f' (e v) = e (f v)) (j : Finset (AddChar G ℂ ⧸ AddSubgroup.zmultiples ψ₀))
    {j' : Finset (AddChar G' ℂ ⧸ AddSubgroup.zmultiples ψ₀')}
    (hj : j' = (cosetAddEquiv R hψ).toEquiv.finsetCongr j) :
    LinearMap.det (blochBlockMap ρ' ρ' ψ₀' f' j') = LinearMap.det (blochBlockMap ρ ρ ψ₀ f j) := by
  subst hj
  exact det_blochBlockMap_finsetCongr e hψ he hf j

/-- **The coset sums over the pairs `{𝒪, -𝒪}` of conjugate operators along an isomorphism of the
groups are equal**: under the hypotheses of `det_blochBlockMap_finsetCongr`, the sums over the
pairs `{𝒪, -𝒪}` with `𝒪 ≠ ℤψ₀'` and `𝒪 ≠ ℤψ₀` of any function `F` of the determinants of the blocks
of `f'` and `f` agree (`AddChar.mem_nonzeroBlochPairs_finsetCongr`).  For `F = log` these are the
coset sums of `log det` of Supplement `S-sec:symbols`, "Cosets". -/
theorem sum_nonzeroBlochPairs_of_addEquiv {M : Type*} [AddCommMonoid M] (F : ℝ → M)
    (e : V ≃ₗᵢ[ℝ] V') (hψ : ψ₀'.compAddMonoidHom R = ψ₀)
    (he : ρ.IsKerIntertwining (ρ'.comp (R : G →+ G').toMultiplicative) ψ₀
      (e.toLinearEquiv : V →ₗ[ℝ] V'))
    (hf : ∀ v, f' (e v) = e (f v)) :
    ∑ j ∈ ψ₀'.nonzeroBlochPairs, F (LinearMap.det (blochBlockMap ρ' ρ' ψ₀' f' j)) =
      ∑ j ∈ ψ₀.nonzeroBlochPairs, F (LinearMap.det (blochBlockMap ρ ρ ψ₀ f j)) :=
  (Finset.sum_equiv (cosetAddEquiv R hψ).toEquiv.finsetCongr
    (fun _ ↦ (mem_nonzeroBlochPairs_finsetCongr hψ).symm)
    fun j _ ↦ by rw [det_blochBlockMap_finsetCongr e hψ he hf j]).symm

omit [Fintype G'] in
/-- **The determinants of the blocks of operators conjugate by an isometry which commutes with
`T_p` are equal** (`det_blochBlockMap_finsetCongr` along the identity of the group): if `f' e = e f`
for a linear isometry `e` which commutes with the translations of `ker ψ₀`, the blocks of `f'` and
`f` on every real Bloch block have the same determinant, whether or not `f` and `f'` commute with
the translations. -/
theorem det_blochBlockMap_of_apply_eq {ρ' : Representation ℝ (Multiplicative G) V'}
    (e : V ≃ₗᵢ[ℝ] V') (he : ρ.IsKerIntertwining ρ' ψ₀ (e.toLinearEquiv : V →ₗ[ℝ] V'))
    (hf : ∀ v, f' (e v) = e (f v)) (j : Finset (AddChar G ℂ ⧸ AddSubgroup.zmultiples ψ₀)) :
    LinearMap.det (blochBlockMap ρ' ρ' ψ₀ f' j) = LinearMap.det (blochBlockMap ρ ρ ψ₀ f j) := by
  have hψ : ψ₀.compAddMonoidHom (AddEquiv.refl G : G →+ G) = ψ₀ := AddChar.ext _ _ fun _ ↦ rfl
  refine det_blochBlockMap_of_eq_finsetCongr e hψ he hf j ?_
  simp only [cosetAddEquiv_refl, AddEquiv.toEquiv_eq_coe, Equiv.finsetCongr_apply]
  exact Finset.map_refl.symm

end InnerProduct

end Representation
