module

public import CoreLean.WilsonLoop.Core.Label
public import CoreLean.WilsonLoop.Core.MinimalSequence
public import CoreLean.WilsonLoop.Core.TermExpansion
public import CoreLean.WilsonLoop.Lattice.Glue

/-!
# The terms of a density of the order `n`: labels and the local form of their measures

A density of the order `n` (Core, `def:density`, `eq:density`; [WL] `eq:density-expansion`) is a
positive measure on the gauge fields `V_n` of `T^{(n)}` which is a sum over terms, each with a
label of the order `n` (Core, `def:label`), of the measures

`𝐓[χ_n(Ω_n) exp(−A(g_n(·)⁻², U_n) + 𝐄_n + 𝐑_n + 𝐁_n − E)]`.

The operation `𝐓` of a term assigns to a function `F` of the *fields of the label* the image of
the measure `F τ` under a map from the fields of the label to `V_n` (Core, `def:density`(iv)).
A term of a density is here a term of an expansion of a measure on the gauge fields of `T^{(n)}`
(`Core/TermExpansion.lean`, which carries the masses `Z_ℓ`, the weights `w_ℓ` and the term
expectations `⟨·⟩_ℓ` of [WL] §8) together with its label (`CoreLean.WilsonLoop.DensityTerm`).

The *local form* of `def:density`(iv), that the field `V_n` on the bonds with an end in `Ω_n` is
a field of the label, distributed by the Haar measure independently of the other fields, on
which the map is the identity, the map on the other bonds reading the other fields only, is a
predicate (`CoreLean.WilsonLoop.ExpansionTerm.IsLocalOn`), not part of the type.  The reason
is a tension in the Core, recorded below.

## Main definitions

* `CoreLean.WilsonLoop.ExpansionTerm.IsHaarOn t B`: the term `t` is Haar on the bonds of `B`,
  independently of its other fields (what a step needs).
* `CoreLean.WilsonLoop.ExpansionTerm.IsLocalOn t B`: moreover the map to the block field is the
  identity on `B` and a function of the other fields off `B` (Core `def:density`(iv) on `B`).
* `CoreLean.WilsonLoop.DensityTerm C G n`: a term of an expansion on the gauge fields of
  `T^{(n)}` with a label of the order `n`.
* `CoreLean.WilsonLoop.DensityTerm.HasLocalForm`: the local form of Core `def:density`(iv);
  `DensityTerm.HasLocalFormOffRelics`, the same off the relic regions of the scale `n`, on the
  bonds `DensityTerm.haarBonds` (ledger #79).
* `CoreLean.WilsonLoop.DensityExpansion C G n`: a countable family of such terms, with its
  measure `DensityExpansion.toMeasure`; `DensityExpansion.IsPositive`: its terms are positive
  (the integrands are complex, `Core/TermExpansion.lean`).

## Main results

* `CoreLean.WilsonLoop.ExpansionTerm.IsLocalOn.isHaarOn`.
* `CoreLean.WilsonLoop.Label.mem_bondsMeeting_Z_of_notMem_haarBonds`: a bond of `T^{(n)}` which is
  not Haar distributed has an end in the region `Z_n` of large fields.
* `CoreLean.WilsonLoop.ExpansionTerm.isLocalOn_ofWithDensity_haarField`: a measure `f dU` with a
  density with respect to the product of the Haar measures is in local form on every set of
  bonds; in particular the bare density `ϱ₀` is.

## Implementation notes

* **The local form against the `𝐑`-operation (ledger #79, tentative, kind `source`).**  Core
  `def:density`(iv) asks of every term that `τ` be the product of the Haar measure of `V_n` on
  the bonds with an end in `Ω_n` and of measures on the other fields.  After the operation of
  Core `def:r-operation` the new label has `Ω_n ∪ 𝒵` in the place of `Ω_n` (Core,
  `sec:r-density`, the paragraph after `lem:r-integrals`; also the proof of
  `lem:component-hypotheses`), so that the components `Y` which remain relic regions lie in the
  new `Ω_n`; their measures are the measures `ν_Y` of Core `thm:r-operation`(v), which by
  `def:box-weight`(ii), (iii) are carried by fields equal to the identity on the trees `G_r`,
  hence singular with respect to the Haar measure there.  So `HasLocalForm` is not imposed on the
  terms: the step (Core `lem:step-term`) needs the Haar measure, independent of the other fields,
  only on the bonds which it integrates, and it is to be required there, as `IsHaarOn` with that
  set of bonds, which lies away from the relic regions (Core, `lem:relic-reach`).
* **The measures `τ_X`.**  The Core allows `τ_X` to depend on the background near `X`, in one
  way only: `τ_X` is a measure free of the background times the exponential of the relic terms of
  the relic regions in `X` (Core, the remark after `def:density`).  Here the measure of a term is
  free of the background, and the exponentials of the relic terms are factors of the integrand;
  the measure `F τ`, hence `𝐓[F]` and every quantity of [WL] §8, is the same.  The Core's step
  does the same: "the exponential of a relic term is therefore moved into the exponent for the
  duration of a step" (ibid.).
* **The components of `Z_n`** and the product structure of `τ` over them are not part of the
  type; they are properties of a term, to be stated with the operations.
* **Countably many terms**: see `Core/TermExpansion.lean` (ledger #82).
-/

@[expose] public section

open MeasureTheory

open scoped ENNReal NNReal

noncomputable section

namespace CoreLean

namespace WilsonLoop

universe u

variable {N : ℕ}

/-! ### The Haar measure on a set of bonds -/

namespace ExpansionTerm

variable {G : GaugeGroup N} [CompactSpace G.carrier] {m : ℕ}

/-- **A term is Haar on the bonds of `B`, independently of its other fields**: its fields are,
up to a measure-preserving equivalence, pairs of a field on the bonds of `B` and of other fields,
with the product of the Haar measures on the bonds of `B` times an s-finite measure on the other
fields, and the block field on the bonds of `B` is the first component.  Nothing is asked of the
block field off `B` (compare `IsLocalOn`).

This is the part of Core `def:density`(iv) which a step needs as a hypothesis, to integrate the
block field on `B` against the Haar measure at fixed values of the other fields
(Core, `lem:step-term`).  The exact set of bonds which the step needs (the bonds of
`𝖻*(Ω_{n+1})` together with the bonds of the layer `n` which it averages) is fixed when
`lem:step-term` is stated; it lies at a distance of at least `M R` from the relic regions
(Core, `lem:relic-reach`), which is why ledger #79 does not affect the step. -/
def IsHaarOn (t : ExpansionTerm.{u} (GField G m)) (B : Finset (Fin 4 × Site m)) : Prop :=
  ∃ (Φ : Type u) (_ : MeasurableSpace Φ) (τ : Measure Φ) (_ : SFinite τ)
    (e : t.Field ≃ᵐ (B → G.carrier) × Φ),
    MeasurePreserving e t.measure ((Measure.pi fun _ ↦ haar G).prod τ) ∧
      ∀ x, GField.restrict B (t.toBlock x) = (e x).1

/-- **The local form of Core `def:density`(iv) on the bonds of `B`**: the fields of the term
are, up to a measure-preserving equivalence, pairs of a field on the bonds of `B` and of other
fields, with the product of the Haar measures on the bonds of `B` times an s-finite measure on
the other fields, and the map to the block field is a product: the identity on the bonds of `B`,
and on the other bonds a measurable function `g` of the other fields alone. -/
def IsLocalOn (t : ExpansionTerm.{u} (GField G m)) (B : Finset (Fin 4 × Site m)) : Prop :=
  ∃ (Φ : Type u) (_ : MeasurableSpace Φ) (τ : Measure Φ) (_ : SFinite τ)
    (e : t.Field ≃ᵐ (B → G.carrier) × Φ) (g : Φ → GField G m),
    MeasurePreserving e t.measure ((Measure.pi fun _ ↦ haar G).prod τ) ∧ Measurable g ∧
      ∀ x, t.toBlock x = GField.glue B (e x).1 (g (e x).2)

/-- A term in local form on `B` is Haar on `B`. -/
theorem IsLocalOn.isHaarOn {t : ExpansionTerm.{u} (GField G m)} {B : Finset (Fin 4 × Site m)}
    (h : t.IsLocalOn B) : t.IsHaarOn B := by
  obtain ⟨Φ, mΦ, τ, hτ, e, g, he, -, hg⟩ := h
  exact ⟨Φ, mΦ, τ, hτ, e, he, fun x ↦ by rw [hg, GField.restrict_glue]⟩

/-- A measure `f dU` with a density with respect to the product `dU` of the Haar measures is in
local form on every set of bonds; in particular so is the bare density `ϱ₀ = e^{−g₀⁻² A} dU`, the
density of the order `0` (Core, `thm:inductive`). -/
theorem isLocalOn_ofWithDensity_haarField [NeZero m] {f : GField G m → ℝ≥0} (hf : Measurable f)
    (B : Finset (Fin 4 × Site m)) :
    (ofWithDensity (haarField G m) f hf).IsLocalOn B := by
  refine ⟨_, inferInstance, _, inferInstance, GField.splitEquiv B, GField.extendOne B,
    GField.measurePreserving_splitEquiv G B, GField.measurable_extendOne B, fun x ↦ ?_⟩
  have key : ∀ V : GField G m,
      V = GField.glue B (GField.restrict B V) (GField.glue B (fun _ ↦ 1) V) := fun V ↦ by
    rw [GField.glue_congr_right _ fun μ y h ↦ GField.glue_of_notMem h, GField.glue_restrict]
  exact key x

end ExpansionTerm

/-! ### The bonds of a label at its order -/

namespace Label

variable {C : CubeSystem} {n : ℕ} (ℓ : Label C n)

/-- The bonds of `T^{(n)}` with an end in the domain `Ω_n` of a label of the order `n` (Core,
`def:density`(iv)). -/
abbrev innerBonds : Finset (Fin 4 × Site (C.cellNum n)) :=
  C.bondsMeeting n ℓ.ord_le (ℓ.Ω n)

/-- The bonds of `T^{(n)}` which meet a relic region of the scale `n` of a label of the order `n`
(Core, the relic regions after `def:label`). -/
def relicBonds : Finset (Fin 4 × Site (C.cellNum n)) :=
  (ℓ.relicsAt n).biUnion fun r ↦ C.bondsMeeting n ℓ.ord_le r.2

/-- **The Haar distributed bonds of a label** (Core, `def:density`(iv), `thm:step-identity`): the
bonds of `T^{(n)}` with an end in `Ω_n` which meet no relic region of the scale `n`.  The field
`V_n` on the bonds with an end in a relic region `(Y, n)` is among the fixed fields of a term, and
on the other bonds with an end in `Ω_n` it is distributed by the Haar measure (ledger #79). -/
def haarBonds : Finset (Fin 4 × Site (C.cellNum n)) := ℓ.innerBonds \ ℓ.relicBonds

theorem mem_relicBonds {b : Fin 4 × Site (C.cellNum n)} :
    b ∈ ℓ.relicBonds ↔ ∃ r ∈ ℓ.relics, r.1 = n ∧ b ∈ C.bondsMeeting n ℓ.ord_le r.2 := by
  simp [relicBonds, and_assoc]

theorem mem_haarBonds {b : Fin 4 × Site (C.cellNum n)} :
    b ∈ ℓ.haarBonds ↔ b ∈ ℓ.innerBonds ∧ b ∉ ℓ.relicBonds :=
  Finset.mem_sdiff

/-- The Haar distributed bonds are bonds with an end in `Ω_n`. -/
theorem haarBonds_subset_innerBonds : ℓ.haarBonds ⊆ ℓ.innerBonds :=
  Finset.sdiff_subset

variable {ℓ} in
/-- **A bond with no end in `Ω_j` has both ends in `Z_j`**, as `𝕋 \ Ω_j ⊆ Z_j`. -/
theorem mem_bondsWithin_Z_of_notMem_bondsMeeting_Ω {i : ℕ} {hi : i ≤ C.k} (j : ℕ)
    {b : Fin 4 × Site (C.cellNum i)} (hb : b ∉ C.bondsMeeting i hi (ℓ.Ω j)) :
    b ∈ C.bondsWithin i hi (ℓ.Z j) := by
  rw [Scales.mem_bondsMeeting, not_or] at hb
  exact Scales.mem_bondsWithin.2 ⟨ℓ.compl_Ω_subset_Z j (Finset.mem_compl.2 hb.1),
    ℓ.compl_Ω_subset_Z j (Finset.mem_compl.2 hb.2)⟩

variable {ℓ} in
/-- **A bond of `T^{(n)}` which is not Haar distributed has an end in `Z_n`** (Core,
`def:density`(iv)): it has no end in `Ω_n`, or it meets a relic region, which lies in `Z_n`. -/
theorem mem_bondsMeeting_Z_of_notMem_haarBonds {b : Fin 4 × Site (C.cellNum n)}
    (hb : b ∉ ℓ.haarBonds) : b ∈ C.bondsMeeting n ℓ.ord_le (ℓ.Z n) := by
  by_cases hi : b ∈ ℓ.innerBonds
  · obtain ⟨r, hr, hrn, hbr⟩ := ℓ.mem_relicBonds.1 (not_not.1 fun h ↦
      hb (ℓ.mem_haarBonds.2 ⟨hi, h⟩))
    refine Scales.bondsMeeting_mono (fun x hx ↦ Finset.mem_compl.2 fun h ↦ ?_) hbr
    exact Finset.disjoint_left.1 (ℓ.relic_disjoint_Λ r hr) hx (hrn ▸ h)
  · exact Scales.bondsWithin_subset_bondsMeeting _ (mem_bondsWithin_Z_of_notMem_bondsMeeting_Ω n hi)

/-- Without relic regions of the scale `n` the Haar distributed bonds are all the bonds with an
end in `Ω_n`, those of Core `def:density`(iv). -/
theorem haarBonds_eq_innerBonds (h : ℓ.relicsAt n = ∅) : ℓ.haarBonds = ℓ.innerBonds := by
  rw [haarBonds, Finset.sdiff_eq_self_iff_disjoint, relicBonds, h, Finset.biUnion_empty]
  exact Finset.disjoint_empty_right _

end Label

/-! ### The terms of a density -/

variable (C : CubeSystem) (G : GaugeGroup N) (n : ℕ)

/-- **A term of a density of the order `n`** (Core, `def:density`; [WL] `eq:density-expansion`):
a term of an expansion of a measure on the gauge fields of `T^{(n)}` (fields of the label, the
measure `τ`, the map to `V_n`, and the integrand) with a label of the order `n` (Core,
`def:label`).  The integrand is the function under the operation times the exponentials of the
relic terms of the measures `τ_X` (see the module docstring). -/
structure DensityTerm extends ExpansionTerm.{0} (GField G (C.cellNum n)) where
  /-- The label of the term. -/
  label : Label C n

namespace DensityTerm

variable {C G n} (t : DensityTerm C G n)

/-- The bonds of `T^{(n)}` with an end in the domain `Ω_n` of the label of the term
(`Label.innerBonds`). -/
abbrev innerBonds : Finset (Fin 4 × Site (C.cellNum n)) :=
  t.label.innerBonds

/-- **The local form of Core `def:density`(iv)**: the field `V_n` on the bonds with an end in
`Ω_n` is a field of the label, distributed by the Haar measure independently of the other
fields; the map to `V_n` is the identity on it, and on the other bonds a function of the other
fields alone.  The Core's `𝐑`-operation produces terms which do not have this form on the boxes
of their relic regions (ledger #79, tentative; see the module docstring), so it is a property of
a term and not part of `DensityTerm`. -/
def HasLocalForm [CompactSpace G.carrier] : Prop :=
  t.toExpansionTerm.IsLocalOn t.innerBonds

/-- The bonds of `T^{(n)}` which meet a relic region of the scale `n` of the label of the term
(`Label.relicBonds`). -/
abbrev relicBonds : Finset (Fin 4 × Site (C.cellNum n)) :=
  t.label.relicBonds

/-- The bonds of `T^{(n)}` with an end in `Ω_n` which meet no relic region of the scale `n`
(`Label.haarBonds`): those on which `DensityTerm.HasLocalFormOffRelics` asks the local form
(ledger #79). -/
abbrev haarBonds : Finset (Fin 4 × Site (C.cellNum n)) :=
  t.label.haarBonds

/-- The bonds off the relic regions are bonds with an end in `Ω_n`. -/
theorem haarBonds_subset_innerBonds : t.haarBonds ⊆ t.innerBonds :=
  t.label.haarBonds_subset_innerBonds

/-- Without relic regions of the scale `n` the bonds off the relic regions are all the bonds with
an end in `Ω_n`, those of Core `def:density`(iv). -/
theorem haarBonds_eq_innerBonds (h : t.label.relicsAt n = ∅) :
    t.haarBonds = t.innerBonds :=
  t.label.haarBonds_eq_innerBonds h

/-- **The local form of Core `def:density`(iv) off the relic regions of the scale `n`**: the
field `V_n` on the bonds with an end in `Ω_n` which meet no relic region of the scale `n` is a
field of the label, Haar distributed independently of the other fields, on which the map to `V_n`
is the identity.

This is **weaker than the letter of `def:density`(iv)**, which asks it on all the bonds with an
end in `Ω_n` (`HasLocalForm`).  It rests on ledger #79 (tentative): the box fields of a relic
region carry the measure `ν_Y` of Core `thm:r-operation`(v), which is not the Haar measure (see
the module docstring).  If #79 is refuted, the density predicate reverts to `HasLocalForm`, on
`innerBonds`; without relic regions of the scale `n` the two agree (`haarBonds_eq_innerBonds`). -/
def HasLocalFormOffRelics [CompactSpace G.carrier] : Prop :=
  t.toExpansionTerm.IsLocalOn t.haarBonds

/-- The integral `Z_ℓ` of a term ([WL] `eq:term-integral`). -/
abbrev mass : ℝ≥0∞ := t.toExpansionTerm.mass

end DensityTerm

/-- **An expansion of a measure on the gauge fields of `T^{(n)}` into terms of the order `n`**
(Core, `def:density`; [WL] `eq:density-expansion`): a countable index type and a labelled term
for each index.  A density of the order `n` is the measure `DensityExpansion.toMeasure` of such
an expansion whose terms have the form of Core `def:density`(i)–(v). -/
structure DensityExpansion where
  /-- The index type of the terms. -/
  Index : Type
  [countable : Countable Index]
  /-- The terms. -/
  term : Index → DensityTerm C G n

attribute [instance] DensityExpansion.countable

namespace DensityExpansion

variable {C G n} (ϱ : DensityExpansion C G n)

/-- The expansion as an expansion of a measure, with the masses, weights and term expectations
of `CoreLean.WilsonLoop.TermExpansion`. -/
def toTermExpansion : TermExpansion.{0, 0, 0} (GField G (C.cellNum n)) where
  Index := ϱ.Index
  term ℓ := (ϱ.term ℓ).toExpansionTerm

@[simp] theorem toTermExpansion_Index : ϱ.toTermExpansion.Index = ϱ.Index := rfl

@[simp] theorem toTermExpansion_term (ℓ : ϱ.Index) :
    ϱ.toTermExpansion.term ℓ = (ϱ.term ℓ).toExpansionTerm := rfl

/-- The measure `ϱ = ∑_ℓ 𝐓_ℓ[F_ℓ]` on the gauge fields of `T^{(n)}` (Core, `eq:density`), for a
positive density (`DensityExpansion.IsPositive`); for a non-positive term it is formed with
`(Re F_ℓ)⁺`, and the complex measures of the terms are `ExpansionTerm.complexMeasure`. -/
def toMeasure : Measure (GField G (C.cellNum n)) := ϱ.toTermExpansion.toMeasure

/-- **An expansion is positive** if the integrands of its terms are real and nonnegative: its
measure is then the positive measure of Core `def:density`, as [WL] (the proof of
`thm:stopping-identity`) asserts of every term of the construction.  That the Core's integrands
are real is ledger #80. -/
def IsPositive : Prop := ϱ.toTermExpansion.IsPositive

/-- The total mass of the measure of an expansion is the sum of the integrals of its terms. -/
@[simp]
theorem toMeasure_apply_univ : ϱ.toMeasure Set.univ = ∑' ℓ, (ϱ.term ℓ).mass :=
  ϱ.toTermExpansion.toMeasure_apply_univ

end DensityExpansion

end WilsonLoop

end CoreLean
