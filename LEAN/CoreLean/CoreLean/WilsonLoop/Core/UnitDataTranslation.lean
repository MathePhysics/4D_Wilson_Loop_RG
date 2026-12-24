module

public import CoreLean.WilsonLoop.Core.GaussianNormalisationLatticeSymm
public import CoreLean.WilsonLoop.Core.ScaleSite
public import CoreLean.WilsonLoop.ForMathlib.RepresentationTheory.BlochGaussian

@[expose] public section

/-!
# The translations of the block lattice on the coordinates of a step

The normalisation `Z^{(n)} = ∏_c |det(L q_c)|⁻¹ ∫ e^{-⟨B̃, Γ B̃⟩/2} dB̃` of a step
(`unitGaussianNormalisation_eq`) is computed from two operators: the form `Γ = C^* Δ^{(n)} C` on
the functions `B̃` on the star bonds `𝖻'^*` with values in `𝔤` (`unitGamma`), and the map
`ν ↦ (L q_c ν(c))_c` on the functions on the bonds `𝖼'` of the block lattice. The translations of
the block lattice act on both spaces of functions, the translation by `a` moving a bond of the
unit lattice by `L a` (it maps the central bonds to the central bonds,
`unitCentralBond_translate`).  This file sets up these actions, as orthogonal representations of
any group `H` mapped to the translations by `φ : H →+ Site m`, and proves that the two operators
commute with the translations under which the data of the form are invariant.  This is Supplement
`S-sec:symbols`, "Cosets": "every operator above is a translation-covariant function of the
background and so commutes with `T_p`".

## Main definitions

* `CoreLean.WilsonLoop.CoordinateSets.IsTranslationInvariant`: the sets of the coordinates are
  invariant under the translations of the block lattice.
* `CoordinateSets.starRep`, `CoordinateSets.coarseRep`: the translations on the `ℓ²` functions on
  `𝖻'^*` and on `𝖼'`.
* `UnitFormData.IsInvariant hG d h`: the data of the form are invariant under the symmetry `h` of
  the block lattice (their average `V` and their form `Δ`).
* `UnitFormData.starGammaOf`: `Γ_β = C^* β C` on `ℓ²` for a form `β` of the unit lattice;
  `UnitFormData.starGamma`, `UnitFormData.centralMap`: `Γ` (at `β = Δ`) and `ν ↦ (L q_c ν(c))_c`
  on `ℓ²`.

## Main statements

* `CoordinateSets.stabilizer_coarse_eq_bot`, `CoordinateSets.stabilizer_starBonds_eq_bot`: the
  translations act freely on the bonds when `φ` is injective.
* `UnitFormData.unitConstraint_translate`, `UnitFormData.unitProjLie_translate`: the constraint
  `L Q̃` and the chart `C` of the step commute with the translations under which the data are
  invariant.
* `UnitFormData.isSymmetric_starGammaOf`, `UnitFormData.inner_starGammaOf_toLp`,
  `UnitFormData.isPositive_starGammaOf`, `UnitFormData.isUnit_starGammaOf`: `Γ_β` is symmetric,
  its form is `Re β(C B̃, C B̃')`, and it is positive and invertible where that form is positive
  definite.
* `UnitFormData.mul_norm_sq_le_inner_starGamma`: `Γ` is coercive on `ℓ²` where the form is.
* `UnitFormData.inner_starGamma_starRep`, `UnitFormData.centralMap_coarseRep`: **`Γ` and
  `ν ↦ (L q_c ν(c))_c` commute with the translations under which the data are invariant**; with
  the translations `T_p = ker ψ₀` they are `UnitFormData.isKerIntertwining_starGamma` and
  `UnitFormData.isKerIntertwining_centralMap` (`Core/BlochNormalisation.lean`).

## Implementation notes

* **The group.**  The translations act through `φ : H →+ Site m`, so that the levels `j < n` of the
  step `n + 1` can be read with the translations of the top lattice `T^{(n+1)}`, as in Step 1 of
  Supplement `S-prop:one-loop-window`; for the translations of the block lattice itself, `φ` is
  the identity.
* **The proofs.**  The covariance of the constraint and the invariance of the form
  (`unitConstraint_lieFormPullback`, `unitFineForm_lieFormPullback`) are those of the proof of
  `Z' = Z` under the symmetries of the lattice; for a translation the pull-back is the plain
  translation of the functions (`LatticeSymm.lieFormPullback_translation_apply`).  The chart `C` is
  covariant because it is determined by the constraint: `C B̃` is the only function with the values
  `B̃` on `𝖻'^*` and `L Q̃ C B̃ = 0` (`UnitFormData.eq_unitProjLie_of_unitConstraint_eq_zero`).

## References

* Supplement `S-sec:symbols` ("Cosets"), `S-prop:one-loop-window` (Step 1).
* Core `def:unit-average`, `def:unit-form`(iii), `lem:average`(iv), `def:grid-maps`(iii).
-/

open Finset Function

noncomputable section

namespace CoreLean

variable {N : ℕ}

namespace WilsonLoop

open GaugeGroup

/-! ### The translations of the bonds -/

/-- **The central bonds are carried by the translations**: the central bond of the translate of
`c` by `a` is the translate of the central bond of `c` by `L a`. -/
theorem unitCentralBond_translate {L m : ℕ} [NeZero m] (c : Fin 4 × Site m) (a : Site m) :
    unitCentralBond L (c.1, c.2 + a) =
      ((unitCentralBond L c).1, (unitCentralBond L c).2 + scaleSite L a) := by
  refine Prod.ext rfl (funext fun σ ↦ ?_)
  simp only [unitCentralBond, Pi.add_apply, blockCtr_add rfl]
  rw [show scaleSite L a σ = blockCtr L (a σ) from rfl]
  abel

/-- **The pull-back along a translation is the translation of the functions**: the weights of
`LatticeSymm.lieFormPullback` are trivial, a translation keeping the orientations. -/
theorem LatticeSymm.lieFormPullback_translation_apply {G : GaugeGroup N} {hG : G.LieInput} {n : ℕ}
    {V : Config N n} {hV : LatticeKappa.IsGField G V} {T T' : Finset (Fin 4 × Site n)} (t : Site n)
    {hT : ∀ b, (translation t).imageBond b ∈ T ↔ b ∈ T'} (B : T → LieSpace hG) (b : T') :
    (translation t).lieFormPullback hG hV T T' hT B b =
      B ⟨(b.1.1, b.1.2 + t), imageBond_translation t b.1 ▸ (hT b).2 b.2⟩ := by
  rw [lieFormPullback_apply]
  exact congrArg B (Subtype.ext (imageBond_translation t b.1))

namespace CoordinateSets

variable {L m : ℕ} [NeZero m] (S : CoordinateSets L m)

/-- **The sets of the coordinates are invariant under the translations of the block lattice**: the
translation by `a` of the block lattice, acting on the bonds of the unit lattice by `L a`,
preserves `𝖻'` and `𝖼'`.  The sets of the torus are all the bonds
(`isTranslationInvariant_of_eq_univ`). -/
structure IsTranslationInvariant : Prop where
  /-- The translations preserve `𝖻'`. -/
  add_mem_fine_iff : ∀ (a : Site m) (b : Fin 4 × Site (L * m)),
    (b.1, b.2 + scaleSite L a) ∈ S.fine ↔ b ∈ S.fine
  /-- The translations preserve `𝖼'`. -/
  add_mem_coarse_iff : ∀ (a : Site m) (c : Fin 4 × Site m),
    (c.1, c.2 + a) ∈ S.coarse ↔ c ∈ S.coarse

variable {S}

theorem isTranslationInvariant_of_eq_univ [NeZero (L * m)] (hf : S.fine = univ)
    (hc : S.coarse = univ) :
    S.IsTranslationInvariant :=
  ⟨fun _ _ ↦ by simp [hf], fun _ _ ↦ by simp [hc]⟩

namespace IsTranslationInvariant

variable (hS : S.IsTranslationInvariant)
include hS

/-- The translations preserve the star bonds `𝖻'^*`. -/
theorem add_mem_starBonds_iff (a : Site m) (b : Fin 4 × Site (L * m)) :
    (b.1, b.2 + scaleSite L a) ∈ S.starBonds ↔ b ∈ S.starBonds := by
  simp only [mem_starBonds, hS.add_mem_fine_iff]
  refine and_congr_right fun _ ↦ ⟨fun h c hc e ↦ ?_, fun h c hc e ↦ ?_⟩
  · refine h (c.1, c.2 + a) ((hS.add_mem_coarse_iff a c).2 hc) ?_
    rw [unitCentralBond_translate, e]
  · refine h (c.1, c.2 + -a) ((hS.add_mem_coarse_iff a _).1 (by simpa using hc)) ?_
    rw [unitCentralBond_translate, e, scaleSite_neg]
    simp

omit [NeZero m] in
theorem imageBond_mem_fine_iff (a : Site m) (b : Fin 4 × Site (L * m)) :
    ((LatticeSymm.translation a).scale L).imageBond b ∈ S.fine ↔ b ∈ S.fine := by
  rw [LatticeSymm.scale_translation, LatticeSymm.imageBond_translation, hS.add_mem_fine_iff]

omit [NeZero m] in
theorem imageBond_mem_coarse_iff (a : Site m) (c : Fin 4 × Site m) :
    (LatticeSymm.translation a).imageBond c ∈ S.coarse ↔ c ∈ S.coarse := by
  rw [LatticeSymm.imageBond_translation, hS.add_mem_coarse_iff]

end IsTranslationInvariant

/-! ### The translations as representations -/

variable (hS : S.IsTranslationInvariant) {H : Type*} [AddCommGroup H] (φ : H →+ Site m)

/-- **The translations on the star bonds**: `g ∈ H` moves a bond of `𝖻'^*` by `L φ(g)`. -/
@[reducible] def starAddAction : AddAction H S.starBonds where
  vadd g b := ⟨(b.1.1, b.1.2 + scaleSite L (φ g)), (hS.add_mem_starBonds_iff _ _).2 b.2⟩
  zero_vadd b := Subtype.ext <| Prod.ext rfl <| by
    change b.1.2 + scaleSite L (φ 0) = b.1.2
    rw [map_zero, scaleSite_zero, add_zero]
  add_vadd g g' b := Subtype.ext <| Prod.ext rfl <| by
    change b.1.2 + scaleSite L (φ (g + g')) = b.1.2 + scaleSite L (φ g') + scaleSite L (φ g)
    rw [map_add, scaleSite_add]
    abel

/-- **The translations on the bonds of the block lattice**: `g ∈ H` moves a bond of `𝖼'` by
`φ(g)`. -/
@[reducible] def coarseAddAction : AddAction H S.coarse where
  vadd g c := ⟨(c.1.1, c.1.2 + φ g), (hS.add_mem_coarse_iff _ _).2 c.2⟩
  zero_vadd c := Subtype.ext <| Prod.ext rfl <| by
    change c.1.2 + φ 0 = c.1.2
    rw [map_zero, add_zero]
  add_vadd g g' c := Subtype.ext <| Prod.ext rfl <| by
    change c.1.2 + φ (g + g') = c.1.2 + φ g' + φ g
    rw [map_add]
    abel

variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **The translations on the `ℓ²` functions on the star bonds** `𝖻'^*`
(`Representation.translationL2`). -/
def starRep : Representation ℝ (Multiplicative H) (PiLp 2 fun _ : S.starBonds ↦ E) :=
  letI := S.starAddAction hS φ
  Representation.translationL2 ℝ E H S.starBonds

/-- **The translations on the `ℓ²` functions on the bonds `𝖼'` of the block lattice**
(`Representation.translationL2`). -/
def coarseRep : Representation ℝ (Multiplicative H) (PiLp 2 fun _ : S.coarse ↦ E) :=
  letI := S.coarseAddAction hS φ
  Representation.translationL2 ℝ E H S.coarse

variable {E}

@[simp]
theorem starRep_apply (g : Multiplicative H) (f : PiLp 2 fun _ : S.starBonds ↦ E)
    (b : S.starBonds) :
    (S.starRep hS φ E g f).ofLp b = f.ofLp ⟨(b.1.1, b.1.2 + scaleSite L (φ g.toAdd)),
      (hS.add_mem_starBonds_iff _ _).2 b.2⟩ :=
  rfl

omit [NeZero m] in
@[simp]
theorem coarseRep_apply (g : Multiplicative H) (f : PiLp 2 fun _ : S.coarse ↦ E) (c : S.coarse) :
    (S.coarseRep hS φ E g f).ofLp c =
      f.ofLp ⟨(c.1.1, c.1.2 + φ g.toAdd), (hS.add_mem_coarse_iff _ _).2 c.2⟩ :=
  rfl

theorem isUnitary_starRep : (S.starRep hS φ E).IsUnitary :=
  letI := S.starAddAction hS φ
  Representation.isUnitary_translationL2

omit [NeZero m] in
theorem isUnitary_coarseRep : (S.coarseRep hS φ E).IsUnitary :=
  letI := S.coarseAddAction hS φ
  Representation.isUnitary_translationL2

omit [NeZero m] in
/-- **The translations act freely on the bonds of the block lattice** when `φ` is injective. -/
theorem stabilizer_coarse_eq_bot (hφ : Function.Injective φ) (c : S.coarse) :
    letI := S.coarseAddAction hS φ
    AddAction.stabilizer H c = ⊥ := by
  let := S.coarseAddAction hS φ
  refine eq_bot_iff.2 fun g hg ↦ AddSubgroup.mem_bot.2 (hφ ?_)
  have h : c.1.2 + φ g = c.1.2 := congrArg (·.1.2) (AddAction.mem_stabilizer_iff.1 hg)
  rwa [add_eq_left, ← map_zero φ] at h

/-- **The translations act freely on the star bonds** when `φ` is injective and `L > 0`
(`scaleSite_injective`). -/
theorem stabilizer_starBonds_eq_bot (hL : 0 < L) (hφ : Function.Injective φ) (b : S.starBonds) :
    letI := S.starAddAction hS φ
    AddAction.stabilizer H b = ⊥ := by
  let := S.starAddAction hS φ
  refine eq_bot_iff.2 fun g hg ↦ AddSubgroup.mem_bot.2 (hφ (scaleSite_injective hL ?_))
  have h : b.1.2 + scaleSite L (φ g) = b.1.2 :=
    congrArg (·.1.2) (AddAction.mem_stabilizer_iff.1 hg)
  rwa [add_eq_left, ← scaleSite_zero L, ← map_zero φ] at h

end CoordinateSets

/-! ### The operators of the step and the translations -/

namespace UnitFormData

variable [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) {L m : ℕ} [NeZero (L * m)]
  (d : UnitFormData N L m)

/-- **The data of the form are invariant under the symmetry `h` of the block lattice**: the
average `V` of the data is invariant under `k = h.scale L`, and the form `Δ` of the data is
invariant under the pull-back `k^*_V` of the `1`-forms.  On the torus this holds at the
configurations invariant under the lift of `h` (`isInvariant_torusUnitData`). -/
structure IsInvariant (h : LatticeSymm m) : Prop where
  /-- The average is invariant. -/
  act_config : AverageHolo.act (h.scale L).bond d.config = d.config
  /-- The form is invariant. -/
  unitForm_formPullback : ∀ X X' : Form1 N (L * m),
    unitForm hG d ((h.scale L).formPullback d.config X) ((h.scale L).formPullback d.config X') =
      unitForm hG d X X'

/-- **The operator `Γ_β = C^* β C` on `ℓ²`** (Core `def:unit-walks`(iii)) of a complex bilinear form
`β` of the unit lattice: the operator of the real quadratic form `B̃ ↦ Re β(C B̃, C B̃)`
(`lieQuadForm`, `C = d.proj`) on the functions on the star bonds `𝖻'^*`, on the inner product
space of their `ℓ²` scalar product `Σ_b tr B̃(b) B̃'(b)`.  `starGamma` is its instance at the form
of the unit lattice; the form of the step with an independent current gives `stepGamma`
(`Core/CurrentDeterminant.lean`). -/
def starGammaOf (β : LinearMap.BilinForm ℂ (Form1 N (L * m))) :
    Module.End ℝ (PiLp 2 fun _ : d.sets.starBonds ↦ LieSpace hG) :=
  (WithLp.linearEquiv 2 ℝ (d.sets.starBonds → LieSpace hG)).symm.conj
    (formOperator (lieQuadForm hG β d.proj d.sets.starBonds))

/-- **The form `Γ` on `ℓ²`**: the operator `Γ = C^* Δ C` of the form of the data on the functions
on the star bonds `𝖻'^*` (`unitGamma`), on the inner product space of their `ℓ²` scalar product
`Σ_b tr B̃(b) B̃'(b)`: `starGammaOf` at the form of the unit lattice.

The form of the unit lattice is upstream's global form: its inverses are upstream's compressed
inverses on the whole space (`CompressedInverse.cinv`).  The source's object is the form with the
outer inverses taken block by block, through compressed Drazin inverses (`PairConcrete.Data.stepG1`,
`stepGamma`).  The two agree where the inverses exist (`PairConcrete.Data.LandauInvertible`,
`PairConcrete.Data.stepG1_current_eq_G1`, `stepUnitForm_current_eq_unitForm`); away from there only
the blockwise form is the source's. -/
def starGamma : Module.End ℝ (PiLp 2 fun _ : d.sets.starBonds ↦ LieSpace hG) :=
  d.starGammaOf hG (unitForm hG d)

/-- **The map of the central bonds on `ℓ²`**: `ν ↦ (L q_c ν(c))_c` on the functions on the bonds
`𝖼'` of the block lattice (`unitQcLie`), the diagonal block of the constraint at the central bonds
(`unitConstraint_piInr`).  Its determinant is `∏_c det(L q_c)` (`det_centralMap`). -/
def centralMap : Module.End ℝ (PiLp 2 fun _ : d.sets.coarse ↦ LieSpace hG) :=
  (WithLp.linearEquiv 2 ℝ (d.sets.coarse → LieSpace hG)).symm.conj
    (LinearMap.pi fun c : d.sets.coarse ↦ unitQcLie hG d.r L d.config c.1 ∘ₗ LinearMap.proj c)

variable {hG d}

omit [NeZero N] in
@[simp]
theorem centralMap_apply (f : PiLp 2 fun _ : d.sets.coarse ↦ LieSpace hG) (c : d.sets.coarse) :
    (d.centralMap hG f).ofLp c = unitQcLie hG d.r L d.config c.1 (f.ofLp c) :=
  rfl

omit [NeZero N] in
/-- **The form of `Γ_β`**: for a symmetric `β`, `⟪Γ_β B̃, B̃'⟫ = Re β(C B̃, C B̃')`, the polar form
of `B̃ ↦ Re β(C B̃, C B̃)`. -/
theorem inner_starGammaOf_toLp {β : LinearMap.BilinForm ℂ (Form1 N (L * m))} (hβ : β.IsSymm)
    (x y : d.sets.starBonds → LieSpace hG) :
    inner ℝ (d.starGammaOf hG β (WithLp.toLp 2 x)) (WithLp.toLp 2 y) =
      (β (d.proj (lieForm hG _ x)) (d.proj (lieForm hG _ y))).re := by
  rw [← associated_lieQuadForm hβ, ← fluctPairing_formOperator, fluctPairing_apply_eq_inner]
  rfl

omit [NeZero N] in
/-- `Γ_β` is symmetric, for every `β`: it is the operator of a quadratic form. -/
theorem isSymmetric_starGammaOf (β : LinearMap.BilinForm ℂ (Form1 N (L * m))) :
    (d.starGammaOf hG β).IsSymmetric := fun f f' ↦ by
  obtain ⟨x, rfl⟩ : ∃ x, WithLp.toLp 2 x = f := ⟨f.ofLp, WithLp.toLp_ofLp 2 f⟩
  obtain ⟨y, rfl⟩ : ∃ y, WithLp.toLp 2 y = f' := ⟨f'.ofLp, WithLp.toLp_ofLp 2 f'⟩
  change inner ℝ (WithLp.toLp 2 (formOperator _ x)) (WithLp.toLp 2 y) =
    inner ℝ (WithLp.toLp 2 x) (WithLp.toLp 2 (formOperator _ y))
  rw [← fluctPairing_apply_eq_inner, ← fluctPairing_apply_eq_inner, fluctPairing_comm x,
    fluctPairing_formOperator, fluctPairing_formOperator, QuadraticMap.associated_isSymm]

omit [NeZero N] in
/-- `⟪B̃, Γ_β B̃⟫ = Re β(C B̃, C B̃)` (`lieQuadForm`), for every `β`. -/
theorem inner_toLp_starGammaOf_toLp (β : LinearMap.BilinForm ℂ (Form1 N (L * m)))
    (x : d.sets.starBonds → LieSpace hG) :
    inner ℝ (WithLp.toLp 2 x) (d.starGammaOf hG β (WithLp.toLp 2 x)) =
      lieQuadForm hG β d.proj d.sets.starBonds x := by
  change inner ℝ (WithLp.toLp 2 x) (WithLp.toLp 2 (formOperator _ x)) = _
  rw [← fluctPairing_apply_eq_inner, fluctPairing_comm, fluctPairing_formOperator_self]

section PosDef

variable {β : LinearMap.BilinForm ℂ (Form1 N (L * m))}
  (hβ : (lieQuadForm hG β d.proj d.sets.starBonds).PosDef)
include hβ

omit [NeZero N] in
/-- `⟪B̃, Γ_β B̃⟫ > 0` for `B̃ ≠ 0` when the form `B̃ ↦ Re β(C B̃, C B̃)` is positive definite. -/
theorem inner_starGammaOf_pos {f : PiLp 2 fun _ : d.sets.starBonds ↦ LieSpace hG} (hf : f ≠ 0) :
    0 < inner ℝ f (d.starGammaOf hG β f) := by
  obtain ⟨x, rfl⟩ : ∃ x, WithLp.toLp 2 x = f := ⟨f.ofLp, WithLp.toLp_ofLp 2 f⟩
  rw [inner_toLp_starGammaOf_toLp]
  exact hβ x fun hx ↦ hf (by rw [hx, WithLp.toLp_zero])

omit [NeZero N] in
/-- **`Γ_β` is a positive operator** when the form `B̃ ↦ Re β(C B̃, C B̃)` is positive definite. -/
theorem isPositive_starGammaOf : (d.starGammaOf hG β).IsPositive :=
  (isSymmetric_starGammaOf β).isPositive_of_forall_inner_self_pos fun _ ↦ inner_starGammaOf_pos hβ

omit [NeZero N] in
/-- **`Γ_β` is invertible** when the form `B̃ ↦ Re β(C B̃, C B̃)` is positive definite. -/
theorem isUnit_starGammaOf : IsUnit (d.starGammaOf hG β) :=
  LinearMap.isUnit_of_forall_inner_self_pos fun _ ↦ inner_starGammaOf_pos hβ

end PosDef

/-- `⟪Γ B̃, B̃'⟫` is the polar form of `B̃ ↦ ⟨C B̃, Δ C B̃⟩` (`fluctPairing_unitGamma`). -/
theorem inner_starGamma_toLp (x y : d.sets.starBonds → LieSpace hG) :
    inner ℝ (d.starGamma hG (WithLp.toLp 2 x)) (WithLp.toLp 2 y) =
      (unitForm hG d (d.proj (lieForm hG _ x)) (d.proj (lieForm hG _ y))).re :=
  inner_starGammaOf_toLp isSymm_unitForm x y

/-- `⟪B̃, Γ B̃⟫ = ⟨C B̃, Δ C B̃⟩` (`unitRealForm`). -/
theorem inner_toLp_starGamma_toLp (x : d.sets.starBonds → LieSpace hG) :
    inner ℝ (WithLp.toLp 2 x) (d.starGamma hG (WithLp.toLp 2 x)) =
      unitRealForm hG d d.sets.starBonds x :=
  inner_toLp_starGammaOf_toLp _ x

/-- `Γ` is symmetric. -/
theorem isSymmetric_starGamma : (d.starGamma hG).IsSymmetric :=
  isSymmetric_starGammaOf _

/-- **`Γ` is coercive on `ℓ²` when the form is** (Core, `thm:unit-lattice`(i)):
`γ Σ_b ‖B̃(b)‖² ≤ ⟨C B̃, Δ C B̃⟩` for the functions `B̃` on `𝖻'^*` gives `γ ‖f‖² ≤ ⟪f, Γ f⟫`. -/
theorem mul_norm_sq_le_inner_starGamma {γ : ℝ}
    (h : ∀ x, γ * ∑ b, ‖x b‖ ^ 2 ≤ unitRealForm hG d d.sets.starBonds x)
    (f : PiLp 2 fun _ : d.sets.starBonds ↦ LieSpace hG) :
    γ * ‖f‖ ^ 2 ≤ inner ℝ f (d.starGamma hG f) := by
  obtain ⟨x, rfl⟩ : ∃ x, WithLp.toLp 2 x = f := ⟨f.ofLp, WithLp.toLp_ofLp 2 f⟩
  rw [inner_toLp_starGamma_toLp, PiLp.norm_sq_eq_of_L2]
  exact h x

omit [NeZero N] in
/-- **The determinant of the map of the central bonds is `∏_c det(L q_c)`**, so that the factor
of the central bonds is `|det|⁻¹` (`centralFactor_eq_inv_abs_det_centralMap`). -/
theorem centralFactor_eq_inv_abs_det_centralMap :
    centralFactor hG d.r L d.config d.sets.coarse = |LinearMap.det (d.centralMap hG)|⁻¹ := by
  rw [centralMap, LinearEquiv.conj_apply, LinearMap.comp_assoc, LinearMap.det_conj, centralFactor,
    ← Finset.prod_coe_sort, Finset.prod_inv_distrib, ← Finset.abs_prod, ← LinearMap.det_pi]

end UnitFormData

/-! ### The constraint and the chart commute with the translations -/

namespace CoordinateSets.IsTranslationInvariant

variable {G : GaugeGroup N} {hG : G.LieInput} {L m : ℕ} [NeZero m] [NeZero (L * m)]
  {S : CoordinateSets L m} (hS : S.IsTranslationInvariant) (hL : Odd L) {V : Config N (L * m)}
  (hV : LatticeKappa.IsGField G V)

omit [NeZero (L * m)] in
/-- The translate of a function on `𝖻'` by `L a` has the translated values on `𝖻'^*`. -/
theorem bondSplit_lieFormPullback_fst (a : Site m) (B : S.fine → LieSpace hG) (b : S.starBonds) :
    (S.bondSplit hL ℝ (LieSpace hG) (((LatticeSymm.translation a).scale L).lieFormPullback hG hV
      S.fine S.fine (hS.imageBond_mem_fine_iff a) B)).1 b =
      (S.bondSplit hL ℝ (LieSpace hG) B).1 ⟨(b.1.1, b.1.2 + scaleSite L a),
        (hS.add_mem_starBonds_iff a b.1).2 b.2⟩ :=
  LatticeSymm.lieFormPullback_translation_apply (hV := hV) (scaleSite L a) B _

omit [NeZero (L * m)] in
/-- The translate of a function on `𝖻'` by `L a` has the translated values at the central
bonds. -/
theorem bondSplit_lieFormPullback_snd (a : Site m) (B : S.fine → LieSpace hG) (c : S.coarse) :
    (S.bondSplit hL ℝ (LieSpace hG) (((LatticeSymm.translation a).scale L).lieFormPullback hG hV
      S.fine S.fine (hS.imageBond_mem_fine_iff a) B)).2 c =
      (S.bondSplit hL ℝ (LieSpace hG) B).2 ⟨(c.1.1, c.1.2 + a),
        (hS.add_mem_coarse_iff a c.1).2 c.2⟩ :=
  (LatticeSymm.lieFormPullback_translation_apply (hV := hV) (scaleSite L a) B _).trans <|
    congrArg B (Subtype.ext (unitCentralBond_translate c.1 a).symm)

end CoordinateSets.IsTranslationInvariant

namespace UnitFormData

variable [NeZero N] {G : GaugeGroup N} {hG : G.LieInput} {L m : ℕ} [NeZero m] [NeZero (L * m)]
  {d : UnitFormData N L m}

/-- **The chart is determined by the constraint** (Core `def:unit-average`(iii)): in a real
setting, a function `B` on `𝖻'` with `L Q̃ B = 0` is `C B̃` for its values `B̃` on `𝖻'^*`, since
the constraint is block triangular with the invertible diagonal block `ν ↦ (L q_c ν(c))_c` at the
central bonds (`unitConstraint_eq`). -/
theorem eq_unitProjLie_of_unitConstraint_eq_zero (hL : Odd L) (hm : 3 ≤ m)
    (hV : IsRealUnitAverage G d.r L d.config d.sets.coarse) {B : d.sets.fine → LieSpace hG}
    (hB : unitConstraint hG d B = 0) :
    B = unitProjLie hG d (d.sets.bondSplit hL ℝ (LieSpace hG) B).1 := by
  rw [← sub_eq_zero]
  set B' := B - unitProjLie hG d (d.sets.bondSplit hL ℝ (LieSpace hG) B).1 with hB'
  have h1 : (d.sets.bondSplit hL ℝ (LieSpace hG) B').1 = 0 := by
    rw [hB', map_sub, Prod.fst_sub, bondSplit_unitProjLie_fst hL, sub_self]
  have h2 : unitConstraint hG d B' = 0 := by
    rw [hB', map_sub, hB, unitConstraint_unitProjLie hL hm hV, sub_self]
  have e := unitConstraint_eq hL hm B'
  rw [h2, h1, Prod.mk_zero_zero, map_zero, map_zero, zero_add] at e
  have h3 : (d.sets.bondSplit hL ℝ (LieSpace hG) B').2 = 0 := funext fun c ↦
    (hV.bijective_unitQcLie hG c.2).1 ((congrFun e c).symm.trans (map_zero _).symm)
  exact (d.sets.bondSplit hL ℝ (LieSpace hG)).injective (by rw [map_zero]; exact Prod.ext h1 h3)

variable (hS : d.sets.IsTranslationInvariant) (hr : G.IsLogRadius d.r)
  (hVG : LatticeKappa.IsGField G d.config) (hl : d.config.AvgLoopsLtIn d.r L) {a : Site m}
  (ha : d.IsInvariant hG (LatticeSymm.translation a))
include hr hVG hl ha

/-- **The constraint commutes with the translations under which the data are invariant**
(`unitConstraint_lieFormPullback`): `L Q̃ (B(· + L a)) = (L Q̃ B)(· + a)`. -/
theorem unitConstraint_translate (B : d.sets.fine → LieSpace hG) (c : d.sets.coarse) :
    unitConstraint hG d (((LatticeSymm.translation a).scale L).lieFormPullback hG hVG d.sets.fine
      d.sets.fine (hS.imageBond_mem_fine_iff a) B) c =
      unitConstraint hG d B ⟨(c.1.1, c.1.2 + a), (hS.add_mem_coarse_iff a c.1).2 c.2⟩ := by
  rw [unitConstraint_lieFormPullback hG hr hVG hl (LatticeSymm.translation a) _
    (hS.imageBond_mem_coarse_iff a) rfl ha.act_config.symm B]
  exact LatticeSymm.lieFormPullback_translation_apply a _ c

/-- **The chart `C` commutes with the translations under which the data are invariant**, in a
real setting: `C(B̃(· + L a)) = (C B̃)(· + L a)`.  Both sides have the values `B̃(· + L a)` on
`𝖻'^*` and satisfy the constraint (`unitConstraint_translate`), which determines the chart
(`eq_unitProjLie_of_unitConstraint_eq_zero`). -/
theorem unitProjLie_translate (hL : Odd L) (hm : 3 ≤ m)
    (hV : IsRealUnitAverage G d.r L d.config d.sets.coarse) (x : d.sets.starBonds → LieSpace hG) :
    unitProjLie hG d (fun b ↦ x ⟨(b.1.1, b.1.2 + scaleSite L a),
        (hS.add_mem_starBonds_iff a b.1).2 b.2⟩) =
      ((LatticeSymm.translation a).scale L).lieFormPullback hG hVG d.sets.fine d.sets.fine
        (hS.imageBond_mem_fine_iff a) (unitProjLie hG d x) := by
  refine (eq_unitProjLie_of_unitConstraint_eq_zero hL hm hV (funext fun c ↦ ?_)).trans ?_ |>.symm
  · rw [unitConstraint_translate hS hr hVG hl ha, unitConstraint_unitProjLie hL hm hV]
    rfl
  · congr 1
    funext b
    rw [hS.bondSplit_lieFormPullback_fst hL, bondSplit_unitProjLie_fst hL]

/-- **The form `Γ` is invariant under the translations under which the data are invariant**, in a
real setting: `⟪Γ B̃(· + L a), B̃'(· + L a)⟫ = ⟪Γ B̃, B̃'⟫`, from the covariance of the chart
(`unitProjLie_translate`) and the invariance of the form `Δ` (`IsInvariant.unitForm_formPullback`).
-/
theorem inner_starGamma_starRep (hL : Odd L) (hm : 3 ≤ m)
    (hV : IsRealUnitAverage G d.r L d.config d.sets.coarse) {H : Type*} [AddCommGroup H]
    (φ : H →+ Site m) {g : Multiplicative H} (hg : φ g.toAdd = a)
    (f f' : PiLp 2 fun _ : d.sets.starBonds ↦ LieSpace hG) :
    inner ℝ (d.starGamma hG (d.sets.starRep hS φ _ g f)) (d.sets.starRep hS φ _ g f') =
      inner ℝ (d.starGamma hG f) f' := by
  subst hg
  obtain ⟨x, rfl⟩ : ∃ x, WithLp.toLp 2 x = f := ⟨f.ofLp, WithLp.toLp_ofLp 2 f⟩
  obtain ⟨y, rfl⟩ : ∃ y, WithLp.toLp 2 y = f' := ⟨f'.ofLp, WithLp.toLp_ofLp 2 f'⟩
  rw [show d.sets.starRep hS φ _ g (WithLp.toLp 2 x) = WithLp.toLp 2 (fun b ↦ x
      ⟨(b.1.1, b.1.2 + scaleSite L (φ g.toAdd)), (hS.add_mem_starBonds_iff _ b.1).2 b.2⟩) from rfl,
    show d.sets.starRep hS φ _ g (WithLp.toLp 2 y) = WithLp.toLp 2 (fun b ↦ y
      ⟨(b.1.1, b.1.2 + scaleSite L (φ g.toAdd)), (hS.add_mem_starBonds_iff _ b.1).2 b.2⟩) from rfl,
    inner_starGamma_toLp, inner_starGamma_toLp, ← lieForm_unitProjLie hV,
    ← lieForm_unitProjLie hV, ← lieForm_unitProjLie hV, ← lieForm_unitProjLie hV,
    unitProjLie_translate hS hr hVG hl ha hL hm hV, unitProjLie_translate hS hr hVG hl ha hL hm hV,
    LatticeSymm.lieForm_lieFormPullback,
    LatticeSymm.lieForm_lieFormPullback, ha.unitForm_formPullback]

/-- **The map of the central bonds commutes with the translations under which the data are
invariant**: `L q_{c + a} = L q_c`, read on the constraint at the functions carried by the central
bonds (`unitConstraint_piInr`, `unitConstraint_translate`). -/
theorem centralMap_coarseRep (hL : Odd L) (hm : 3 ≤ m) {H : Type*} [AddCommGroup H]
    (φ : H →+ Site m) {g : Multiplicative H} (hg : φ g.toAdd = a)
    (f : PiLp 2 fun _ : d.sets.coarse ↦ LieSpace hG) :
    d.centralMap hG (d.sets.coarseRep hS φ _ g f) =
      d.sets.coarseRep hS φ _ g (d.centralMap hG f) := by
  subst hg
  set ι := d.sets.bondSplit hL ℝ (LieSpace hG)
  set τ : d.sets.coarse → d.sets.coarse := fun c ↦
    ⟨(c.1.1, c.1.2 + φ g.toAdd), (hS.add_mem_coarse_iff _ c.1).2 c.2⟩
  -- the translate of the function carried by the central bonds with the values `ν`
  have key : ((LatticeSymm.translation (φ g.toAdd)).scale L).lieFormPullback hG hVG d.sets.fine
      d.sets.fine (hS.imageBond_mem_fine_iff _) (ι.symm (0, f.ofLp)) =
      ι.symm (0, f.ofLp ∘ τ) := by
    rw [ContinuousLinearEquiv.eq_symm_apply]
    refine Prod.ext (funext fun b ↦ ?_) (funext fun c ↦ ?_)
    · rw [hS.bondSplit_lieFormPullback_fst hL, ContinuousLinearEquiv.apply_symm_apply]
      rfl
    · rw [hS.bondSplit_lieFormPullback_snd hL, ContinuousLinearEquiv.apply_symm_apply]
      rfl
  refine WithLp.ofLp_injective 2 (funext fun c ↦ ?_)
  have e := unitConstraint_translate hS hr hVG hl ha (ι.symm (0, f.ofLp)) c
  rw [key, CoordinateSets.bondSplit_symm_zero, CoordinateSets.bondSplit_symm_zero,
    unitConstraint_piInr hL hm, unitConstraint_piInr hL hm] at e
  exact e

end UnitFormData

end WilsonLoop

end CoreLean
