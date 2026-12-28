module

public import CoreLean.SRFam
public import CoreLean.RealWalkFamiliesI
public import CoreLean.SecondEntry12

@[expose] public section

/-!
# Families of walk terms as data — `def:walk-expansion`, `lem:real-walk-families`,
`lem:second-entry`

The step of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`, §12–§13) forms its activities from
*families of walk terms* (`def:walk-expansion`): operators `K_ι`, `ι ∈ I`, each with a walk `ω(ι)`
of cubes with radii and a number `b_ι ≥ 0`, which satisfy (W1)–(W3) on local domains `𝔔`, and
which are an *expansion* of an operator `K` at a quadruple if (W4) `K = Σ_ι K_ι` there.  The
operator with parameters `K(s) = Σ_ι s_ι K_ι` "depends on the family and not on `K` alone" (the
remark after `def:walk-expansion`, l. 9741), so a definition built on it needs the family itself,
not the existence of one.

Upstream (`CoreLean/WalkFamilies.lean`) states (W1)–(W3) as the predicate
`WalkFamilies.IsWalkFamily` of a triple `(ω, b, K)` and (W4) as `WalkFamilies.IsWalkExpansion`.
This file bundles such a triple into one object, `WalkTermFamily`, so that families can be fields
of structures (`Core/StepWalks.lean`) and be operated on: the union of two families and the real
version of a family are definitions here, with the properties the Core proves of them.

## Main definitions

* `CoreLean.WilsonLoop.WalkTermFamily hD RW N E₁ E₂`: an index type, the walks `ω(ι)`, the numbers
  `b_ι` and the terms `K_ι(Φ) : E₁ →L[ℂ] E₂` at the quadruples `Φ`.
* `WalkTermFamily.IsFamily`, `WalkTermFamily.IsExpansion`: upstream's `IsWalkFamily` ((W1)–(W3))
  and `IsWalkExpansion` ((W4)) of the family.
* `WalkTermFamily.opParamWith`, `WalkTermFamily.opParam`: the operator with parameters
  `K(s) = Σ_ι s_ι K_ι` for any parameters `s_ω` of the walks, and for upstream's parameters
  `WalkFamilies.walkParam` (the product over the cubes of `π_n` meeting `X(ω)`).
* `WalkTermFamily.IsCompressedBy`, `WalkTermFamily.MapsToOn`: the terms are compressed by a
  projection, and map a set of inputs to a set of outputs at the admissible quadruples.
* `WalkTermFamily.union`: the union of two families, indexed by the sum of the index types.
* `WalkTermFamily.conjOp`, `WalkTermFamily.realPartOp`, `WalkTermFamily.realVersion`: the
  conjugate `𝒦̄μ = (𝒦μ^*)^*` of an operator, its real part `½(𝒦 + 𝒦̄)`, and the real version
  `𝒦^♯_ι(q) = ½(𝒦_ι(q) + \overline{𝒦_ι(q̄)})` of a family (`lem:real-walk-families`(ii)).
* `WalkFamilies.ObjKind.IsBlockSeminorm`: block norms which also satisfy the triangle inequality.
* `CoreLean.WilsonLoop.SameSecondEntryOn`, `WalkTermFamily.IsPairFunction`: two quadruples with
  the same configuration and the same second entry `𝐉 = D^*_𝐔K + D_𝐔ψ + p` at the bonds of a set
  all of whose plaquettes lie in it, and the property (i) of `lem:second-entry` of a family whose
  terms have their values in data, sources or fields.
* `CoreLean.WilsonLoop.ParamWalkTermFamily`: a family depending on a parameter.

## Main statements

* `WalkTermFamily.IsFamily.union`: the union of families with the constants `(B, p, δ)` and
  `(B', p, δ)` is a family with the constants `(B + B', p, δ)`;
  `WalkTermFamily.IsExpansion.union`: the union of expansions of `K` and `K'` is an expansion of
  `K + K'` (upstream's `WalkFamilies.IsWalkFamily.sum`, `WalkFamilies.IsWalkExpansion.sum`).
  These are the unions of families which `lem:walk-locality`,
  `lem:unit-localised-positivity` and `def:fluctuation-activities`(iii) form.
* `WalkTermFamily.IsExpansion.opParamWith_one`: at the parameters `1`, the operator with
  parameters of an expansion of `K` is `K`.
* `lem:real-walk-families`(ii), in three parts: `WalkTermFamily.IsFamily.realVersion` (the real
  version is a family with the same constants; `sorry`, upstream's unproved
  `WalkFamilies.RealWalkFamiliesStatement`), `WalkTermFamily.MapsToOn.realVersion_term_isReal`
  (at a real quadruple the terms map the objects with values in `𝔤` to such objects), and
  `WalkTermFamily.IsExpansion.realVersion` (at a real quadruple the real version is an expansion of
  the real part `½(𝒦 + 𝒦̄)`, which is `𝒦` on the objects with values in `𝔤^c` if `𝒦` maps the
  objects with values in `𝔤` to such objects, `WalkTermFamily.realPartOp_apply_of_mem`).

## Implementation notes

* **Index types in `Type`.**  Upstream's statements quantify over index types `{I : Type}`, so
  the index type of a family lives in `Type`.
* **The block norms are seminorms.**  The real version satisfies (W1) because the block norm of a
  mean is at most the mean of the block norms.  Upstream's `ObjKind.IsBlockNorm` does not contain
  the triangle inequality; `ObjKind.IsBlockSeminorm` adds it, and `IsFamily.realVersion` takes it
  on the kind of the outputs (`dataKind_isBlockSeminorm` in `Core/StepData.lean` for the data).

## References

* Core, `def:parameter-operators`, `def:walk-expansion`, `lem:walk-expansion-parameters`,
  `lem:real-walk-families`, `lem:walk-locality`, `lem:second-entry`.
-/

noncomputable section

namespace CoreLean.WalkFamilies

open Lattices

variable {N : ℕ} {T : SeqDom}

/-- **Block norms which are seminorms** (Core, `def:block-bounds`: the block norms are maxima of
norms, hence subadditive): `ObjKind.IsBlockNorm` and `[f + g]_y ≤ [f]_y + [g]_y`.  The real
versions of families (`lem:real-walk-families`(ii)) and the bounds of sums of walk terms
(`lem:walk-expansion-parameters`) use the triangle inequality, which upstream's
`ObjKind.IsBlockNorm` does not contain. -/
structure ObjKind.IsBlockSeminorm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (κ : ObjKind (N := N) (S := T) E) : Prop extends κ.IsBlockNorm where
  /-- `[f + g]_y ≤ [f]_y + [g]_y`. -/
  add_le : ∀ U f g y, κ.blk U (f + g) y ≤ κ.blk U f y + κ.blk U g y

end CoreLean.WalkFamilies

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages WalkBridge WalkFamilies

variable {N : ℕ} {T : SeqDom} {hM : 12 ≤ T.L ^ T.mM} {hR : 12 * T.L ≤ T.R}
  {ΩD : Set (Tor (ellT T.L T.mT))}

/-- **A family of walk terms, as data** (Core, `def:walk-expansion`): an index type `Idx`, for each
index `ι` a walk `ω(ι)` of cubes of `𝒟` with radii at most `R_W` (`WalkFamilies.RWalk`), a number
`b_ι` and the term `K_ι(Φ) : E₁ →L[ℂ] E₂` at every quadruple `Φ` (`WalkFamilies.Quad`, the pair
`(𝐔, 𝐉)` with its second entry in divergence form).  The conditions (W1)–(W3) are
`WalkTermFamily.IsFamily`, the expansion (W4) of an operator is `WalkTermFamily.IsExpansion`. -/
structure WalkTermFamily (hD : GridDirichlet T hM hR ΩD) (RW N : ℕ) (E₁ E₂ : Type*)
    [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] [NormedAddCommGroup E₂] [NormedSpace ℂ E₂] where
  /-- The index type `I` of the family. -/
  Idx : Type
  /-- The walk `ω(ι)` of the index `ι`. -/
  walk : Idx → RWalk hD RW
  /-- The number `b_ι` of the index `ι` (the bound of (W1), summed in (W3)). -/
  bound : Idx → ℝ
  /-- The term `K_ι(Φ)` at the quadruple `Φ`. -/
  term : Idx → Quad T N → E₁ →L[ℂ] E₂

namespace WalkTermFamily

variable {hD : GridDirichlet T hM hR ΩD} {RW : ℕ} {E₁ E₂ : Type*} [NormedAddCommGroup E₁]
  [NormedSpace ℂ E₁] [NormedAddCommGroup E₂] [NormedSpace ℂ E₂]
  (F F' : WalkTermFamily hD RW N E₁ E₂)

/-- The empty family, an expansion of `0`. -/
instance : Inhabited (WalkTermFamily hD RW N E₁ E₂) :=
  ⟨⟨Empty, Empty.elim, Empty.elim, Empty.elim⟩⟩

/-- **A family of walk terms on `𝔔` with the constants `(B, p, δ)`** (Core, `def:walk-expansion`
(W1)–(W3)), from objects of the kind `κ₁` to objects of the kind `κ₂`: upstream's
`WalkFamilies.IsWalkFamily` of the walks, the numbers and the terms. -/
def IsFamily (G : GaugeGroup N) (κ₁ : ObjKind (N := N) (S := T) E₁)
    (κ₂ : ObjKind (N := N) (S := T) E₂) (𝔔 : DomFamily (S := T) (hM := hM) (hR := hR) (N := N))
    (B : ℝ) (p : ℤ) (δ : ℝ) : Prop :=
  IsWalkFamily G κ₁ κ₂ 𝔔 B p δ F.walk F.bound F.term

/-- **The family is an expansion of `K` into walks at the quadruple `Φ`** (Core,
`def:walk-expansion` (W4)): `K f = Σ_ι K_ι(Φ) f` for every `f`, upstream's
`WalkFamilies.IsWalkExpansion`. -/
def IsExpansion (Φ : Quad T N) (K : E₁ →L[ℂ] E₂) : Prop :=
  IsWalkExpansion F.term Φ K

/-- **The operator with parameters** `K(s) = Σ_ι s_ω(ι) K_ι` of the family (Core,
`def:walk-expansion`, `eq:parameter-operator`), for parameters `s_ω` of the walks.  The Core forms
`s_ω` as products of the parameters of cubes meeting a set of the walk: the cubes of `π_{n+1}`
meeting `X⁺(ω)` for the activities (the remark after `lem:walk-expansion-parameters`, l. 9764), a
mixed family of cubes of `π_{n+1}` and `π_j` for the component weights
(`def:component-weight`(i)). -/
def opParamWith (par : RWalk hD RW → ℂ) (Φ : Quad T N) (f : E₁) : E₂ :=
  ∑' ι, par (F.walk ι) • F.term ι Φ f

/-- **The operator with parameters of upstream** (`WalkFamilies.opParam`): `opParamWith` with the
parameters `s_ω = Π s(Δ)` over the cubes `Δ` of `π_n` (side `L^m a_n`) outside the centre `Y_c`
which meet `X(ω)` (`WalkFamilies.walkParam`). -/
def opParam (m n : ℕ) (Yc : Set (Tor (ellT T.L T.mT))) (s : Tor (ellT T.L T.mT) → ℂ) :
    Quad T N → E₁ → E₂ :=
  F.opParamWith (walkParam m n Yc s)

theorem opParam_def (m n : ℕ) (Yc : Set (Tor (ellT T.L T.mT))) (s : Tor (ellT T.L T.mT) → ℂ)
    (Φ : Quad T N) (f : E₁) :
    F.opParam m n Yc s Φ f = WalkFamilies.opParam m n Yc F.walk F.term s Φ f :=
  rfl

variable {F} in
/-- **At the parameters `1`, the operator with parameters is the expanded operator** (Core,
`def:walk-expansion`: `K(1) = K`). -/
theorem IsExpansion.opParamWith_one {Φ : Quad T N} {K : E₁ →L[ℂ] E₂} (h : F.IsExpansion Φ K)
    (f : E₁) : F.opParamWith (fun _ ↦ 1) Φ f = K f := by
  simp only [opParamWith, one_smul]
  exact (h f).tsum_eq

/-- **The terms are compressed by `R`**: for a projection `R` (the Core's restriction `1_S` to the
functions on a set `S` of bonds), the outputs of the terms lie in the range of `R` and the terms
read their inputs through `R`, `R K_ι(Φ) = K_ι(Φ) = K_ι(Φ) R` (Core, `lem:unit-form-walks`(i):
"whose outputs vanish off `S`, and which read their inputs on `S`").  This is not
`LinearMap.compress`, the operator induced on a subspace. -/
def IsCompressedBy (R : E₁ →L[ℂ] E₁) (R' : E₂ →L[ℂ] E₂) : Prop :=
  ∀ ι Φ, R'.comp (F.term ι Φ) = F.term ι Φ ∧ (F.term ι Φ).comp R = F.term ι Φ

/-- **The terms map `V₁` to `V₂`** at the quadruples admissible for `𝔔` on the sets of their
walks (Core, `def:unit-walks`(iii): the families of the unit lattice act between data with values
in `𝔤^c`; `lem:real-walk-families`: "between objects with values in `𝔤^c`"). -/
def MapsToOn (𝔔 : DomFamily (S := T) (hM := hM) (hR := hR) (N := N)) (V₁ : Set E₁)
    (V₂ : Set E₂) : Prop :=
  ∀ ι Φ, WalkFamilies.Admissible hD RW 𝔔 (F.walk ι).X Φ → Set.MapsTo (F.term ι Φ) V₁ V₂

/-! ### The union of two families -/

/-- **The union of two families of walk terms** (Core, `lem:walk-locality`: "a union of such
families"; `def:fluctuation-activities`(iii)), indexed by the sum of the index types. -/
@[simps]
def union : WalkTermFamily hD RW N E₁ E₂ where
  Idx := F.Idx ⊕ F'.Idx
  walk := Sum.elim F.walk F'.walk
  bound := Sum.elim F.bound F'.bound
  term := Sum.elim F.term F'.term

variable {F F'}

/-- **The union of two families is a family** (Core, the remark after `def:walk-expansion`): with
the constants `(B, p, δ)` and `(B', p, δ)`, the union has the constants `(B + B', p, δ)`
(upstream's `WalkFamilies.IsWalkFamily.sum`). -/
theorem IsFamily.union {G : GaugeGroup N} {κ₁ : ObjKind (N := N) (S := T) E₁}
    {κ₂ : ObjKind (N := N) (S := T) E₂} {𝔔 : DomFamily (S := T) (hM := hM) (hR := hR) (N := N)}
    {B B' : ℝ} {p : ℤ} {δ : ℝ} (h : F.IsFamily G κ₁ κ₂ 𝔔 B p δ)
    (h' : F'.IsFamily G κ₁ κ₂ 𝔔 B' p δ) : (F.union F').IsFamily G κ₁ κ₂ 𝔔 (B + B') p δ :=
  IsWalkFamily.sum h h'

/-- **The union of two expansions is an expansion of the sum** (Core, `def:walk-expansion` (W4)):
if the families are expansions of `K` and `K'` at `Φ`, their union is an expansion of `K + K'`
(upstream's `WalkFamilies.IsWalkExpansion.sum`). -/
theorem IsExpansion.union {Φ : Quad T N} {K K' : E₁ →L[ℂ] E₂} (h : F.IsExpansion Φ K)
    (h' : F'.IsExpansion Φ K') : (F.union F').IsExpansion Φ (K + K') :=
  IsWalkExpansion.sum h h'

/-- The union of two families compressed by `R`, `R'` is compressed by `R`, `R'`. -/
theorem IsCompressedBy.union {R : E₁ →L[ℂ] E₁} {R' : E₂ →L[ℂ] E₂} (h : F.IsCompressedBy R R')
    (h' : F'.IsCompressedBy R R') : (F.union F').IsCompressedBy R R' :=
  Sum.rec h h'

/-- The union of two families mapping `V₁` to `V₂` maps `V₁` to `V₂`. -/
theorem MapsToOn.union {𝔔 : DomFamily (S := T) (hM := hM) (hR := hR) (N := N)} {V₁ : Set E₁}
    {V₂ : Set E₂} (h : F.MapsToOn 𝔔 V₁ V₂) (h' : F'.MapsToOn 𝔔 V₁ V₂) :
    (F.union F').MapsToOn 𝔔 V₁ V₂ :=
  Sum.rec h h'

/-! ### The real version of a family -/

section Real

variable {κ₁ : ObjKind (N := N) (S := T) E₁} {κ₂ : ObjKind (N := N) (S := T) E₂}
  (c₁ : κ₁.ConjStr) (c₂ : κ₂.ConjStr)

/-- **The conjugate operator** `𝒦̄μ = (𝒦μ^*)^*` (Core, `lem:real-walk-families`), for the
adjoints `μ ↦ μ^*` of the two kinds of objects; it is complex linear, the adjoints being
antilinear. -/
def conjOp (A : E₁ →L[ℂ] E₂) : E₁ →L[ℂ] E₂ where
  toFun f := c₂.star (A (c₁.star f))
  map_add' f g := by simp only [c₁.star_add, map_add, c₂.star_add]
  map_smul' a f := by
    simp only [c₁.star_smul, map_smul, c₂.star_smul, RingHom.id_apply, Complex.conj_conj]
  cont := c₂.cont.comp (A.continuous.comp c₁.cont)

@[simp]
theorem conjOp_apply (A : E₁ →L[ℂ] E₂) (f : E₁) : conjOp c₁ c₂ A f = c₂.star (A (c₁.star f)) :=
  rfl

/-- **The real part** `½(𝒦 + 𝒦̄)` of an operator (Core, `lem:real-walk-families`(ii)): the
operator of which the real version of an expansion of `𝒦` is an expansion
(`IsExpansion.realVersion`); it is `𝒦` on the objects with values in `𝔤^c` if `𝒦` maps the objects
with values in `𝔤` to such objects (`realPartOp_apply_of_mem`). -/
def realPartOp (A : E₁ →L[ℂ] E₂) : E₁ →L[ℂ] E₂ :=
  (1 / 2 : ℂ) • (A + conjOp c₁ c₂ A)

theorem realPartOp_apply (A : E₁ →L[ℂ] E₂) (f : E₁) :
    realPartOp c₁ c₂ A f = (1 / 2 : ℂ) • (A f + c₂.star (A (c₁.star f))) :=
  rfl

variable {c₁ c₂} in
/-- **The real part of an operator which maps the objects with values in `𝔤` to such objects is
the operator on the objects with values in `𝔤^c`** (Core, `lem:real-walk-families`(ii)): if
`(𝒦μ)^* = 𝒦μ` for the `μ` with values in `𝔤`, then `𝒦̄ = 𝒦` on `𝔤^c = 𝔤 + i𝔤`. -/
theorem realPartOp_apply_of_mem {A : E₁ →L[ℂ] E₂}
    (hA : ∀ f ∈ c₁.lieC, c₁.star f = f → c₂.star (A f) = A f) {f : E₁} (hf : f ∈ c₁.lieC) :
    realPartOp c₁ c₂ A f = A f := by
  have hneg : ∀ x, c₁.star (-x) = -c₁.star x := fun x ↦ by simpa using c₁.star_smul (-1) x
  have hsub : ∀ x y, c₁.star (x - y) = c₁.star x - c₁.star y := fun x y ↦ by
    rw [sub_eq_add_neg, c₁.star_add, hneg, ← sub_eq_add_neg]
  -- `f = g + i h` with `g`, `h` with values in `𝔤`
  obtain ⟨g, hg, hgr, h, hh, hhr, rfl⟩ : ∃ g ∈ c₁.lieC, c₁.star g = g ∧
      ∃ h ∈ c₁.lieC, c₁.star h = h ∧ f = g + Complex.I • h := by
    refine ⟨(1 / 2 : ℂ) • (f + c₁.star f),
      c₁.lieC.smul_mem _ (c₁.lieC.add_mem hf (c₁.lieC_star f hf)), ?_,
      (1 / (2 * Complex.I) : ℂ) • (f - c₁.star f),
      c₁.lieC.smul_mem _ (c₁.lieC.sub_mem hf (c₁.lieC_star f hf)), ?_, ?_⟩
    · simp only [c₁.star_smul, c₁.star_add, c₁.star_star]
      simp [map_ofNat, add_comm]
    · simp only [c₁.star_smul, hsub, c₁.star_star]
      rw [← neg_sub, smul_neg, ← neg_smul]
      congr 1
      simp [Complex.ext_iff]
    · simp only [smul_smul]
      rw [smul_add, smul_sub]
      field_simp
      module
  have key : c₂.star (A (c₁.star (g + Complex.I • h))) = A (g + Complex.I • h) := by
    simp only [c₁.star_add, c₁.star_smul, hgr, hhr, map_add, map_smul, c₂.star_add, c₂.star_smul,
      hA g hg hgr, hA h hh hhr, Complex.conj_conj]
  rw [realPartOp_apply, key, ← two_smul ℂ, smul_smul]
  norm_num

variable (F)

/-- **The real version of a family** (Core, `lem:real-walk-families`(ii)): the same walks and
numbers, and the terms `𝒦^♯_ι(q) = ½(𝒦_ι(q) + \overline{𝒦_ι(q̄)})`, with the conjugate quadruple
`q̄ = (Ū, K^*, ψ^*, p^*)` (`WalkFamilies.Quad.conj`). -/
@[simps]
def realVersion : WalkTermFamily hD RW N E₁ E₂ where
  Idx := F.Idx
  walk := F.walk
  bound := F.bound
  term ι Φ := (1 / 2 : ℂ) • (F.term ι Φ + conjOp c₁ c₂ (F.term ι Φ.conj))

variable {F}

/-- **`lem:real-walk-families`(ii), the family** (Core, l. 9768): the real version of a family of
walk terms on conjugation invariant local domains is a family of walk terms on the same local
domains with the same walks, numbers and constants, the block norms of the outputs being
seminorms.  Upstream states the same as a part of the Prop
`WalkFamilies.RealWalkFamiliesStatement`, without a proof. -/
theorem IsFamily.realVersion {G : GaugeGroup N}
    {𝔔 : DomFamily (S := T) (hM := hM) (hR := hR) (N := N)} {B : ℝ} {p : ℤ} {δ : ℝ}
    (h𝔔 : ConjInvariant 𝔔) (hκ₂ : κ₂.IsBlockSeminorm) (h : F.IsFamily G κ₁ κ₂ 𝔔 B p δ) :
    (F.realVersion c₁ c₂).IsFamily G κ₁ κ₂ 𝔔 B p δ := by
  sorry

/-- **`lem:real-walk-families`(ii), the reality** (Core, l. 9768): if the terms map the objects
with values in `𝔤^c` to such objects at the quadruples admissible on the sets of their walks, then
at a real admissible quadruple the terms of the real version map the objects with values in `𝔤`
to such objects. -/
theorem MapsToOn.realVersion_term_isReal {𝔔 : DomFamily (S := T) (hM := hM) (hR := hR) (N := N)}
    (hF : F.MapsToOn 𝔔 c₁.lieC c₂.lieC) {ι : F.Idx} {Φ : Quad T N} (hΦ : Φ.conj = Φ)
    (hadm : WalkFamilies.Admissible hD RW 𝔔 (F.walk ι).X Φ) {f : E₁} (hf : f ∈ c₁.lieC)
    (hfr : c₁.star f = f) :
    (F.realVersion c₁ c₂).term ι Φ f ∈ c₂.lieC ∧
      c₂.star ((F.realVersion c₁ c₂).term ι Φ f) = (F.realVersion c₁ c₂).term ι Φ f := by
  have hK : F.term ι Φ f ∈ c₂.lieC := hF ι Φ hadm hf
  have e : (F.realVersion c₁ c₂).term ι Φ f =
      (1 / 2 : ℂ) • (F.term ι Φ f + c₂.star (F.term ι Φ f)) := by
    rw [realVersion_term, hΦ, smul_apply, add_apply, conjOp_apply, hfr]
  rw [e]
  refine ⟨c₂.lieC.smul_mem _ (c₂.lieC.add_mem hK (c₂.lieC_star _ hK)), ?_⟩
  rw [c₂.star_smul, c₂.star_add, c₂.star_star, add_comm, map_div₀, map_one, map_ofNat]

/-- **`lem:real-walk-families`(ii), the expansion** (Core, l. 9768): at a real quadruple, the real
version of an expansion of `𝒦` is an expansion of the real part `½(𝒦 + 𝒦̄)`; by
`realPartOp_apply_of_mem` this is `𝒦` on the objects with values in `𝔤^c` if `𝒦` maps the objects
with values in `𝔤` to such objects. -/
theorem IsExpansion.realVersion {Φ : Quad T N} (hΦ : Φ.conj = Φ) {K : E₁ →L[ℂ] E₂}
    (hK : F.IsExpansion Φ K) : (F.realVersion c₁ c₂).IsExpansion Φ (realPartOp c₁ c₂ K) := by
  intro f
  have h₂ := (hK (c₁.star f)).map (AddMonoidHom.mk' c₂.star c₂.star_add) c₂.cont
  change HasSum
      (fun ι : F.Idx ↦ (1 / 2 : ℂ) • (F.term ι Φ f + c₂.star (F.term ι Φ.conj (c₁.star f))))
      ((1 / 2 : ℂ) • (K f + c₂.star (K (c₁.star f))))
  rw [hΦ]
  exact ((hK f).add h₂).const_smul (1 / 2 : ℂ)

end Real

end WalkTermFamily

/-! ### The second entry -/

/-- **Two quadruples with the same configuration and the same second entry near a set** (Core,
`lem:second-entry`, `eq:same-second-entry`): `𝐔 = 𝐔'` and `D^*_𝐔K + D_𝐔ψ + p = D^*_𝐔K' + D_𝐔ψ' + p'`
at the bonds `(μ, x)` of `X` all of whose plaquettes are plaquettes of `X` (have their corners in
`X`).  The Core asks `𝐔 = 𝐔'` on `X` only; for the terms of a family the two are equivalent, the
terms depending on the quadruple on `X(ω(ι))` only ((W2), `IsWalkFamily.local_quad`). -/
def SameSecondEntryOn (Φ Φ' : Quad T N) (X : Set (Site (SequenceAverages.N0 T))) : Prop :=
  Φ.U = Φ'.U ∧ ∀ μ x, (∀ ν, ν ≠ μ →
    LatticePaths.PlaqIn X μ ν x ∧ LatticePaths.PlaqIn X μ ν (x - CoreLean.unit _ ν)) →
      Φ.J μ x = Φ'.J μ x

namespace WalkTermFamily

variable {hD : GridDirichlet T hM hR ΩD} {RW : ℕ} {E₁ E₂ : Type*} [NormedAddCommGroup E₁]
  [NormedSpace ℂ E₁] [NormedAddCommGroup E₂] [NormedSpace ℂ E₂]

/-- **The terms depend on the second entry and not on its forms** (Core, `lem:second-entry`(i), for
a family whose terms have their values in sources, fields or data): at two quadruples on the set
`X(ω(ι))` of a walk which are admissible for `𝔔` and have the same configuration and the same
second entry there (`SameSecondEntryOn`), the term is the same.  The quadruples are those of the Core:
the configuration has values in `G^c` and `K` is a `2`-form, `K_{νμ} = -K_{μν}` (`WalkFamilies.VOk`). -/
def IsPairFunction (F : WalkTermFamily hD RW N E₁ E₂) (G : GaugeGroup N)
    (𝔔 : DomFamily (S := T) (hM := hM) (hR := hR) (N := N)) : Prop :=
  ∀ ι Φ Φ', VOk G Φ → VOk G Φ' → WalkFamilies.Admissible hD RW 𝔔 (F.walk ι).X Φ →
    WalkFamilies.Admissible hD RW 𝔔 (F.walk ι).X Φ' → SameSecondEntryOn Φ Φ' (F.walk ι).X →
      F.term ι Φ = F.term ι Φ'

/-- The union of two families whose terms depend on the second entry only depends on the second
entry only. -/
theorem IsPairFunction.union {F F' : WalkTermFamily hD RW N E₁ E₂} {G : GaugeGroup N}
    {𝔔 : DomFamily (S := T) (hM := hM) (hR := hR) (N := N)} (h : F.IsPairFunction G 𝔔)
    (h' : F'.IsPairFunction G 𝔔) : (F.union F').IsPairFunction G 𝔔 :=
  Sum.rec h h'

end WalkTermFamily

/-- **A family of walk terms depending on a parameter** `x ∈ X` (Core, `thm:unit-lattice`(v),
`lem:unit-second-entry`(iii): the families of the resolvents `(x + Γ_S)^{-1}`, "whose constants do
not depend on `x` and whose terms are continuous in `x`"): one index type and one walk for each
index, the numbers and the terms depending on `x`.  `ParamWalkTermFamily.eval x` is the family at
`x`. -/
structure ParamWalkTermFamily (X : Type*) (hD : GridDirichlet T hM hR ΩD) (RW N : ℕ)
    (E₁ E₂ : Type*) [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] [NormedAddCommGroup E₂]
    [NormedSpace ℂ E₂] where
  /-- The index type, which does not depend on the parameter. -/
  Idx : Type
  /-- The walk of an index, which does not depend on the parameter. -/
  walk : Idx → RWalk hD RW
  /-- The number of an index at the parameter `x`. -/
  bound : X → Idx → ℝ
  /-- The term of an index at the parameter `x` and the quadruple `Φ`. -/
  term : X → Idx → Quad T N → E₁ →L[ℂ] E₂

namespace ParamWalkTermFamily

variable {X : Type*} {hD : GridDirichlet T hM hR ΩD} {RW : ℕ} {E₁ E₂ : Type*}
  [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] [NormedAddCommGroup E₂] [NormedSpace ℂ E₂]

/-- The empty family. -/
instance : Inhabited (ParamWalkTermFamily X hD RW N E₁ E₂) :=
  ⟨⟨Empty, Empty.elim, fun _ ↦ Empty.elim, fun _ ↦ Empty.elim⟩⟩

/-- The family at the parameter `x`. -/
@[simps]
def eval (F : ParamWalkTermFamily X hD RW N E₁ E₂) (x : X) : WalkTermFamily hD RW N E₁ E₂ where
  Idx := F.Idx
  walk := F.walk
  bound := F.bound x
  term := F.term x

end ParamWalkTermFamily

end CoreLean.WilsonLoop
