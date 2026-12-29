module

public import CoreLean.WilsonLoop.Proof.Haar
public import CoreLean.WilsonLoop.ForMathlib.MeasureTheory.ProductPi

/-!
# Restricting and gluing gauge fields along a set of bonds

A gauge field `V` on a lattice is an element of `G` for every positive bond `(μ, x)`.  For a set
`B` of positive bonds, `V` splits into its values on `B` and its values on the other bonds, and
two fields can be glued: the field equal to `v` on `B` and to `w` elsewhere.  The product of the
Haar measures over the bonds splits accordingly into the product over `B` and the product over
the other bonds.

The construction occurs throughout the Core: the extension of a field on the bonds of a support
by a background (`CoreLean.WilsonLoop.SupportField.extend`, which is `glue` along `bondsIn D`),
upstream's `CoreLean.supportedConfigValue` (the extension by the identity), and the operations
of the terms of a density, which act as the identity on the block field near their domain (Core,
`def:density`(iv)).

## Main definitions

* `CoreLean.WilsonLoop.GField.restrict B V`: the values of `V` on the bonds of `B`.
* `CoreLean.WilsonLoop.GField.glue B v w`: the field equal to `v` on `B` and to `w` elsewhere.
* `CoreLean.WilsonLoop.GField.splitEquiv B`: the measurable equivalence between the gauge fields
  and the pairs (field on `B`, field on the complement of `B`), Mathlib's
  `MeasurableEquiv.piEquivPiSubtypeProd` after uncurrying; `GField.restrictCompl B V`, its second
  component, the values of `V` off `B` (the Core's `V^out`), and `GField.extendOne B w`, the field
  equal to `1` on `B` and to `w` off `B`.
* `CoreLean.WilsonLoop.GField.extensions B V`: the fields which agree with `V` off `B`, the
  extensions of the outer field `V` into `B` (Core, `prop:free-data`).
* `CoreLean.WilsonLoop.GField.ContainsBondsAt B A`: every bond with an end in the set `A` of sites
  lies in `B`, so that the gauge transformations of the points of `A` act on the values on `B`.
* `CoreLean.WilsonLoop.GField.IsGaugeInvariantOn Z s Φ`: `Φ` is invariant under the gauge
  transformations which are `1` off the set `Z` of sites, on the set `s` of fields
  (`IsGaugeInvariantOn.comp`, `.comp₂`: a function of invariant functions is invariant).

## Main results

* `GField.restrict_glue`, `GField.glue_restrict`: restriction and gluing are inverse.
* `GField.glue_eq_splitEquiv_symm`: gluing is the inverse of the splitting;
  `GField.splitEquiv_apply`: the splitting is the pair of the restrictions to `B` and off `B`;
  `GField.glue_one_eq_extendOne_comp_restrictCompl`: gluing `1` on `B` is the extension by `1` of
  the restriction off `B`.
* `GField.glue_glue`: gluing twice keeps the last values on `B`.
* `GField.measurable_glue` (with `_left`, `_right`, `_swap`), `GField.measurable_restrict`,
  `GField.measurable_restrictCompl`, `GField.measurable_extendOne`,
  `GField.continuous_glue`, `GField.continuous_restrict`.
* `GField.glue_mem_extensions`, `GField.isClosed_setOf_mem_extensions`,
  `GField.smul_mem_extensions_of_mem_trivialOff`: gluing along `B` gives an extension, being an
  extension is a closed relation, and a gauge transformation which is `1` at the ends of the bonds
  off `B` preserves the extensions; `GField.glue_restrict_of_mem_extensions`: an extension of `V`
  into `B` is glued from its values on `B` and `V`.
* `GField.restrict_smul`, `GField.restrict_smul_glue`: the restriction to `B` intertwines the gauge
  actions on the fields and on the values on `B` (`GaugeTransform.instMulActionBonds`);
  `GField.glue_smul`: a gauge transformation of the points of `A` acts on the glued fields through
  the values on `B`, if `B` contains the bonds at `A`.  With the invariance of the product of the
  Haar measures over `B` (`CoreLean.WilsonLoop.measurePreserving_smul_bonds`), this is the
  invariance of the measure under `V_n ↦ V^u_n` in the proof of Core `thm:step-identity`.
* `GField.measurePreserving_splitEquiv`: the product `dU` of the Haar measures is the product of
  the products over `B` and over its complement.
-/

@[expose] public section

open MeasureTheory

namespace CoreLean

namespace WilsonLoop

namespace GField

variable {N m : ℕ} {G : GaugeGroup N} (B : Finset (Fin 4 × Site m))

/-- The values of a gauge field on the positive bonds of `B`. -/
def restrict (V : GField G m) : B → G.carrier := fun b ↦ V b.1.1 b.1.2

/-- The gauge field equal to `v` on the bonds of `B` and to `w` on the other bonds. -/
def glue (v : B → G.carrier) (w : GField G m) : GField G m :=
  fun μ x ↦ if h : (μ, x) ∈ B then v ⟨(μ, x), h⟩ else w μ x

variable {B}

@[simp]
theorem restrict_apply (V : GField G m) (b : B) : restrict B V b = V b.1.1 b.1.2 := rfl

@[simp]
theorem glue_of_mem {v : B → G.carrier} {w : GField G m} {μ : Fin 4} {x : Site m}
    (h : (μ, x) ∈ B) : glue B v w μ x = v ⟨(μ, x), h⟩ := by
  simp [glue, h]

@[simp]
theorem glue_of_notMem {v : B → G.carrier} {w : GField G m} {μ : Fin 4} {x : Site m}
    (h : (μ, x) ∉ B) : glue B v w μ x = w μ x := by
  simp [glue, h]

@[simp]
theorem restrict_glue (v : B → G.carrier) (w : GField G m) : restrict B (glue B v w) = v := by
  funext b
  exact glue_of_mem b.2

@[simp]
theorem glue_restrict (V : GField G m) : glue B (restrict B V) V = V := by
  funext μ x
  by_cases h : (μ, x) ∈ B
  · rw [glue_of_mem h]; rfl
  · rw [glue_of_notMem h]

/-- Gluing reads the second field only off `B`. -/
theorem glue_congr_right (v : B → G.carrier) {w w' : GField G m}
    (h : ∀ μ x, (μ, x) ∉ B → w μ x = w' μ x) : glue B v w = glue B v w' := by
  funext μ x
  by_cases hb : (μ, x) ∈ B
  · rw [glue_of_mem hb, glue_of_mem hb]
  · rw [glue_of_notMem hb, glue_of_notMem hb, h μ x hb]

/-- Gluing twice along `B` keeps the last values on `B`. -/
@[simp]
theorem glue_glue (v v' : B → G.carrier) (V : GField G m) :
    glue B v (glue B v' V) = glue B v V :=
  glue_congr_right v fun _ _ h ↦ glue_of_notMem h

/-! ### The bonds at a set of sites -/

variable (B) in
/-- **`B` contains the bonds at `A`**: no positive bond off `B` has an end in the set `A` of
sites; equivalently (`containsBondsAt_iff`) every bond with an end in `A` lies in `B`.  A gauge
transformation of the points of `A` then changes a field on the bonds of `B` only
(`smul_mem_extensions_of_mem_trivialOff`, `glue_smul`). -/
def ContainsBondsAt (A : Set (Site m)) : Prop :=
  ∀ b ∉ B, b.2 ∉ A ∧ b.2 + unit m b.1 ∉ A

/-- `B` contains the bonds at `A` when every bond with an end in `A` lies in `B`. -/
theorem containsBondsAt_iff {A : Set (Site m)} :
    ContainsBondsAt B A ↔ ∀ b : Fin 4 × Site m, b.2 ∈ A ∨ b.2 + unit m b.1 ∈ A → b ∈ B :=
  ⟨fun h b hA ↦ by_contra fun hb ↦ hA.elim (h b hb).1 (h b hb).2,
    fun h b hb ↦ ⟨fun hA ↦ hb (h b (.inl hA)), fun hA ↦ hb (h b (.inr hA))⟩⟩

/-- The first end of a bond off `B` is not in `A`. -/
theorem ContainsBondsAt.notMem_fst {A : Set (Site m)} (h : ContainsBondsAt B A)
    {b : Fin 4 × Site m} (hb : b ∉ B) : b.2 ∉ A :=
  (h b hb).1

/-- The second end of a bond off `B` is not in `A`. -/
theorem ContainsBondsAt.notMem_snd {A : Set (Site m)} (h : ContainsBondsAt B A)
    {b : Fin 4 × Site m} (hb : b ∉ B) : b.2 + unit m b.1 ∉ A :=
  (h b hb).2

/-- A larger set of bonds contains the bonds at a smaller set of sites. -/
theorem ContainsBondsAt.mono {A A' : Set (Site m)} {B' : Finset (Fin 4 × Site m)}
    (h : ContainsBondsAt B A) (hB : B ⊆ B') (hA : A' ⊆ A) : ContainsBondsAt B' A' :=
  fun b hb ↦ ⟨fun h' ↦ (h b fun h'' ↦ hb (hB h'')).1 (hA h'),
    fun h' ↦ (h b fun h'' ↦ hb (hB h'')).2 (hA h')⟩

/-! ### The extensions of a field off a set of bonds -/

variable (B) in
/-- **The extensions of `V` into `B`**: the gauge fields which agree with `V` on the bonds which
are not in `B` (Core, `prop:free-data`, `def:box-background`(i): the extensions of the outer field
to the bonds with an end in a box). -/
def extensions (V : GField G m) : Set (GField G m) :=
  {W | ∀ b ∉ B, W b.1 b.2 = V b.1 b.2}

/-- An extension of `V` into `B` agrees with `V` on every bond off `B`. -/
theorem mem_extensions {V W : GField G m} :
    W ∈ extensions B V ↔ ∀ b ∉ B, W b.1 b.2 = V b.1 b.2 :=
  Iff.rfl

variable (B) in
@[simp]
theorem self_mem_extensions (V : GField G m) : V ∈ extensions B V := fun _ _ ↦ rfl

theorem mem_extensions_comm {V W : GField G m} : W ∈ extensions B V ↔ V ∈ extensions B W :=
  ⟨fun h b hb ↦ (h b hb).symm, fun h b hb ↦ (h b hb).symm⟩

/-- Two fields which are extensions of each other have the same extensions. -/
theorem extensions_eq_of_mem {V W : GField G m} (h : W ∈ extensions B V) :
    extensions B W = extensions B V :=
  Set.ext fun _ ↦ ⟨fun h' b hb ↦ (h' b hb).trans (h b hb), fun h' b hb ↦ (h' b hb).trans
    (h b hb).symm⟩

/-- The extensions grow with the set of bonds. -/
theorem extensions_mono {B' : Finset (Fin 4 × Site m)} (hBB' : B ⊆ B') (V : GField G m) :
    extensions B V ⊆ extensions B' V := fun _ hW b hb ↦ hW b fun h ↦ hb (hBB' h)

variable (B) in
/-- The glued field is an extension of the second field. -/
theorem glue_mem_extensions (v : B → G.carrier) (V : GField G m) :
    glue B v V ∈ extensions B V := fun _ hb ↦ glue_of_notMem hb

variable (B) in
/-- **The pairs (field, extension) form a closed set.** -/
theorem isClosed_setOf_mem_extensions :
    IsClosed {p : GField G m × GField G m | p.2 ∈ extensions B p.1} := by
  have e : {p : GField G m × GField G m | p.2 ∈ extensions B p.1} =
      ⋂ b : Fin 4 × Site m, ⋂ (_ : b ∉ B), {p | p.2 b.1 b.2 = p.1 b.1 b.2} := by
    ext p
    simp [extensions]
  rw [e]
  exact isClosed_iInter fun b ↦ isClosed_iInter fun _ ↦ isClosed_eq (by fun_prop) (by fun_prop)

variable (B) in
/-- The extensions of a field into `B` form a closed set. -/
theorem isClosed_extensions (V : GField G m) : IsClosed (extensions B V) :=
  (isClosed_setOf_mem_extensions B).preimage (Continuous.prodMk_right V)

/-- A gauge transformation of the points of a set `A` maps an extension of `V` into `B` to an
extension of `V` into `B`, if `B` contains the bonds at `A`. -/
theorem smul_mem_extensions_of_mem_trivialOff {A : Set (Site m)}
    {u : GaugeTransform G.carrier m} (hu : u ∈ GaugeTransform.trivialOff A)
    (hB : ContainsBondsAt B A) {V W : GField G m}
    (hW : W ∈ extensions B V) : u • W ∈ extensions B V := fun b hb ↦
  (GaugeTransform.smul_apply_of_mem_trivialOff hu W (hB.notMem_fst hb) (hB.notMem_snd hb)).trans
    (hW b hb)

/-- An extension of `V` into `B` is glued from its values on `B` and from `V`. -/
theorem glue_restrict_of_mem_extensions {V W : GField G m} (h : W ∈ extensions B V) :
    glue B (restrict B W) V = W :=
  (glue_congr_right _ fun μ x hb ↦ (h (μ, x) hb).symm).trans (glue_restrict W)

/-! ### The gauge action on the values on `B` -/

/-- The restriction to `B` intertwines the gauge actions on the fields and on the values on `B`
(`GaugeTransform.instMulActionBonds`). -/
@[simp]
theorem restrict_smul (u : GaugeTransform G.carrier m) (V : GField G m) :
    restrict B (u • V) = u • restrict B V :=
  rfl

/-- A gauge transform of a glued field reads the field on `B` only on the bonds of `B`. -/
@[simp]
theorem restrict_smul_glue (u : GaugeTransform G.carrier m) (v : B → G.carrier)
    (w : GField G m) : restrict B (u • glue B v w) = u • v := by
  rw [restrict_smul, restrict_glue]

/-- **A gauge transformation of the points of `A` acts on the values on `B`**, if `B` contains the
bonds at `A`: the transform of the field glued from `v` and `w` is glued from `u • v` and `w`. -/
theorem glue_smul {A : Set (Site m)} {u : GaugeTransform G.carrier m}
    (hu : u ∈ GaugeTransform.trivialOff A) (hB : ContainsBondsAt B A) (v : B → G.carrier)
    (w : GField G m) : glue B (u • v) w = u • glue B v w := by
  rw [← restrict_smul_glue u v w]
  exact glue_restrict_of_mem_extensions
    (smul_mem_extensions_of_mem_trivialOff hu hB (glue_mem_extensions B v w))

/-! ### Invariance under the gauge transformations of a set of sites -/

/-- **`Φ` is invariant under the gauge transformations trivial off `Z`, on the fields of `s`**:
`Φ(V^u) = Φ(V)` for every `V ∈ s` and every gauge transformation `u` which is `1` off the set `Z`
of sites (`GaugeTransform.trivialOff Z`).  For `s` the extensions of a field into a set of bonds
(`GField.extensions`) this is the hypothesis of the gauge fixing of a step
(`TransportRule.integral_eq_integral_gaugeFixingWeight_smul`); the factor `Φ` of Core
`thm:step-identity` has it for the points of the blocks of `T^{(n+1)}` off `Z'^{∼5}_n`
(`Label.IsStepGaugeInvariant`). -/
def IsGaugeInvariantOn {α : Type*} (Z : Set (Site m)) (s : Set (GField G m))
    (Φ : GField G m → α) : Prop :=
  ∀ u ∈ GaugeTransform.trivialOff (K := G.carrier) Z, ∀ V ∈ s, Φ (u • V) = Φ V

namespace IsGaugeInvariantOn

variable {α : Type*} {Z Z' : Set (Site m)} {s s' : Set (GField G m)} {Φ : GField G m → α}

/-- A gauge-invariant function is invariant under the gauge transformations of every set, on
every set of fields. -/
theorem of_forall (h : ∀ (u : GaugeTransform G.carrier m) (V : GField G m), Φ (u • V) = Φ V) :
    IsGaugeInvariantOn Z s Φ :=
  fun u _ V _ ↦ h u V

/-- The invariance holds for a smaller set of sites and a smaller set of fields. -/
theorem mono (h : IsGaugeInvariantOn Z s Φ) (hZ : Z' ⊆ Z) (hs : s' ⊆ s) :
    IsGaugeInvariantOn Z' s' Φ :=
  fun u hu V hV ↦ h u (GaugeTransform.trivialOff_mono hZ hu) V (hs hV)

/-- The invariance for the gauge transformation `GaugeTransform.ofFun u` of a function `u` on the
sites which is `1` off `Z`, in terms of `GField.gauge`. -/
theorem gauge_eq (h : IsGaugeInvariantOn Z s Φ) {u : Site m → G.carrier}
    (hu : ∀ x ∉ Z, u x = 1) {V : GField G m} (hV : V ∈ s) : Φ (V.gauge u) = Φ V :=
  h _ (GaugeTransform.mem_trivialOff.2 hu) V hV

/-- A function of an invariant function is invariant. -/
theorem comp {β : Type*} (h : IsGaugeInvariantOn Z s Φ) (g : α → β) :
    IsGaugeInvariantOn Z s fun V ↦ g (Φ V) :=
  fun u hu V hV ↦ congrArg g (h u hu V hV)

/-- A function of two invariant functions is invariant. -/
theorem comp₂ {β γ : Type*} {Ψ : GField G m → β} (h : IsGaugeInvariantOn Z s Φ)
    (h' : IsGaugeInvariantOn Z s Ψ) (g : α → β → γ) :
    IsGaugeInvariantOn Z s fun V ↦ g (Φ V) (Ψ V) :=
  fun u hu V hV ↦ congrArg₂ g (h u hu V hV) (h' u hu V hV)

end IsGaugeInvariantOn

/-! ### The splitting of a field and of the Haar measure -/

variable (B) in
/-- **The splitting of a gauge field along `B`**: its values on the bonds of `B` and on the
other bonds.  It is Mathlib's `MeasurableEquiv.piEquivPiSubtypeProd` for the uncurried field. -/
noncomputable def splitEquiv : GField G m ≃ᵐ (B → G.carrier) × ({b // b ∉ B} → G.carrier) :=
  (MeasurableEquiv.curry (Fin 4) (Site m) G.carrier).symm.trans
    (MeasurableEquiv.piEquivPiSubtypeProd (fun _ ↦ G.carrier) (· ∈ B))

variable (B) in
/-- **The restriction of a gauge field to the bonds off `B`**: the field `V^out` of the Core
(`eq:r-prime`), the second component of the splitting `splitEquiv B`. -/
def restrictCompl (V : GField G m) : {b // b ∉ B} → G.carrier := fun b ↦ V b.1.1 b.1.2

variable (B) in
/-- **The extension by `1`** of values on the bonds off `B` to a gauge field, which is `1` on the
bonds of `B`. -/
noncomputable def extendOne (w : {b // b ∉ B} → G.carrier) : GField G m :=
  (splitEquiv B).symm (1, w)

theorem splitEquiv_apply (V : GField G m) :
    splitEquiv B V = (restrict B V, restrictCompl B V) := rfl

/-- Gluing is the inverse of the splitting. -/
theorem glue_eq_splitEquiv_symm (v : B → G.carrier) (w : GField G m) :
    glue B v w = (splitEquiv B).symm (v, restrictCompl B w) := rfl

/-- The field glued from `1` on `B` and `V` is the extension by `1` of `V` off `B`. -/
theorem glue_one_eq_extendOne_comp_restrictCompl :
    glue B (1 : B → G.carrier) = extendOne B ∘ restrictCompl B (G := G) := rfl

/-- The glued field has the values of the second field off `B`. -/
@[simp]
theorem restrictCompl_glue (v : B → G.carrier) (V : GField G m) :
    restrictCompl B (glue B v V) = restrictCompl B V := by
  funext b
  exact glue_of_notMem b.2

variable (B) in
theorem measurable_restrict : Measurable (restrict B : GField G m → B → G.carrier) :=
  measurable_fst.comp (splitEquiv B).measurable

variable (B) in
theorem measurable_restrictCompl :
    Measurable (restrictCompl B : GField G m → {b // b ∉ B} → G.carrier) :=
  measurable_snd.comp (splitEquiv B).measurable

variable (B) in
theorem measurable_extendOne :
    Measurable (extendOne B : ({b // b ∉ B} → G.carrier) → GField G m) :=
  (splitEquiv B).symm.measurable.comp (measurable_const.prodMk measurable_id)

variable (B) in
/-- The gluing is measurable in the pair of fields. -/
theorem measurable_glue :
    Measurable fun p : (B → G.carrier) × GField G m ↦ glue B p.1 p.2 := by
  simp_rw [glue_eq_splitEquiv_symm]
  refine (splitEquiv B).symm.measurable.comp (measurable_fst.prodMk ?_)
  exact Measurable.of_eval fun b : {b // b ∉ B} ↦ (measurable_pi_apply b.1.2).comp
    ((measurable_pi_apply b.1.1).comp measurable_snd)

/-- The gluing is measurable in the values on `B`. -/
theorem measurable_glue_left (V : GField G m) : Measurable fun v : B → G.carrier ↦ glue B v V :=
  (measurable_glue B).comp (measurable_id.prodMk measurable_const)

/-- The gluing is measurable in the second field. -/
theorem measurable_glue_right (v : B → G.carrier) : Measurable fun V : GField G m ↦ glue B v V :=
  (measurable_glue B).comp (measurable_const.prodMk measurable_id)

/-- The gluing is measurable in the pair (field, values on `B`), the order of the resampling
(`GField.resampleKernel`). -/
theorem measurable_glue_swap :
    Measurable fun p : GField G m × (B → G.carrier) ↦ glue B p.2 p.1 :=
  (measurable_glue B).comp measurable_swap

variable (B) in
/-- The restriction to `B` is continuous. -/
theorem continuous_restrict : Continuous (restrict B : GField G m → B → G.carrier) :=
  continuous_pi fun b ↦ (continuous_apply b.1.2).comp (continuous_apply b.1.1)

variable (B) in
/-- The gluing is continuous in the pair of fields. -/
theorem continuous_glue : Continuous fun p : (B → G.carrier) × GField G m ↦ glue B p.1 p.2 :=
  continuous_pi fun μ ↦ continuous_pi fun x ↦ by
    by_cases h : (μ, x) ∈ B
    · simp only [glue_of_mem h]
      fun_prop
    · simp only [glue_of_notMem h]
      fun_prop

variable (B) in
/-- The gluing is continuous in the field on `B`. -/
theorem continuous_glue_left (w : GField G m) : Continuous fun v : B → G.carrier ↦ glue B v w :=
  (continuous_glue B).comp (continuous_id.prodMk continuous_const)

variable (G) in
/-- **The splitting of the Haar measure** along a set `B` of bonds: under `splitEquiv B`, the
product `dU` of the Haar measures over the bonds is the product of the products over `B` and over
its complement. -/
theorem measurePreserving_splitEquiv [CompactSpace G.carrier] [NeZero m]
    (B : Finset (Fin 4 × Site m)) :
    MeasurePreserving (splitEquiv B) (haarField G m)
      ((Measure.pi fun _ : B ↦ haar G).prod (Measure.pi fun _ : {b // b ∉ B} ↦ haar G)) := by
  have h₁ : MeasurePreserving (MeasurableEquiv.curry (Fin 4) (Site m) G.carrier).symm
      (haarField G m) (Measure.pi fun _ : Fin 4 × Site m ↦ haar G) :=
    (measurePreserving_curry fun (_ : Fin 4) (_ : Site m) ↦ haar G).symm _
  have h₂ := measurePreserving_piEquivPiSubtypeProd (fun _ : Fin 4 × Site m ↦ haar G) (· ∈ B)
  convert h₂.comp h₁ using 2
  · rfl
  · have key : ∀ i₁ i₂ : Fintype B,
        @Measure.pi _ (fun _ ↦ G.carrier) i₁ _ (fun _ ↦ haar G) =
          @Measure.pi _ (fun _ ↦ G.carrier) i₂ _ (fun _ ↦ haar G) := fun i₁ i₂ ↦ by
      obtain rfl : i₁ = i₂ := Subsingleton.elim _ _
      rfl
    exact key _ _

end GField

end WilsonLoop

end CoreLean
