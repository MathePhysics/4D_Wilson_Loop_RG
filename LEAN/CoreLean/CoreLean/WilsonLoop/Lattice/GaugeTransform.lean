module

public import Mathlib.MeasureTheory.Group.Arithmetic
public import Mathlib.Topology.Algebra.Group.Basic
public import CoreLean.Lattice
public import CoreLean.WilsonLoop.ForMathlib.Data.ZMod.Basic

/-!
# Gauge transformations of the lattice — gauge group, group action, `Config.gauge`

A gauge transformation of the lattice `Site n = (ℤ / n ℤ)⁴` with values in a group `K` is a
function `u : Site n → K`.  The gauge transformations form a group under pointwise
multiplication, which acts on the fields `U : Fin 4 → Site n → K` (the values `U_μ(x) = U(b)` on
the positive bonds `b = (x, x + e_μ)`) by
`U^u(b) = u(b₋) U(b) u(b₊)⁻¹`, i.e. `(u • U)_μ(x) = u(x) U_μ(x) u(x + e_μ)⁻¹`
(Core `eq:gauge-transformation`; [WL] `sec:lattice-theory`).  This is a left action:
`(U^v)^u = U^{u v}`.

The configurations `CoreLean.Config N n` of upstream's `CoreLean.Lattice` (`K = GL(N, ℂ)`) and the
gauge fields `CoreLean.WilsonLoop.GField G n` (`K = G`) are fields in this sense, and on them the
action is upstream's `CoreLean.Config.gauge` and `CoreLean.WilsonLoop.GField.gauge`.

## Main definitions

* `CoreLean.WilsonLoop.GaugeTransform K n`: the group of gauge transformations of `Site n` with
  values in `K`, with `GaugeTransform.ofFun` and the coercion to functions.
* The instance `MulAction (GaugeTransform K n) (Fin 4 → Site n → K)`: the gauge action.
* `CoreLean.WilsonLoop.GaugeTransform.map`: the gauge transformations with values in `K'` induced
  by a homomorphism `K →* K'`; `CoreLean.WilsonLoop.GaugeTransform.equivFun`, the isomorphism
  with `Site n → K`.
* The instance `MulAction (GaugeTransform K n) (B → K)` for a set `B` of positive bonds: the
  gauge action on the values of a field on the bonds of `B`, `(u • v)(b) = u(b₋) v(b) u(b₊)⁻¹`,
  which reads the values on `B` only.
* `CoreLean.WilsonLoop.GaugeTransform.trivialOff A`: the subgroup of the gauge transformations
  which are `1` off a set `A` of sites (the transformations of the points of a box, Core
  `prop:free-data`).

## Main statements

* `CoreLean.WilsonLoop.GaugeTransform.smul_apply`: `(u • U)_μ(x) = u(x) U_μ(x) u(x + e_μ)⁻¹`;
  `GaugeTransform.smul_apply_mul_inv_smul_apply`: the quotient of two fields at a bond is
  conjugated by `u(x)`.
* `CoreLean.WilsonLoop.GaugeTransform.comp_smul`: a homomorphism `f : K →* K'` intertwines the
  actions, `f ∘ (u • U) = (f ∘ u) • (f ∘ U)`.
* `CoreLean.Config.smul_eq_gauge`, `CoreLean.Config.val_smul`: on configurations the action is
  `CoreLean.Config.gauge`, and `(u • U)(b) = u(b₋) U(b) u(b₊)⁻¹` on every bond.
* `CoreLean.Config.gauge_one`, `CoreLean.Config.gauge_gauge`, `CoreLean.Config.gauge_gauge_inv`:
  `U^1 = U`, `(U^u)^v = U^{v u}` and `(U^u)^{u⁻¹} = U`.
* `CoreLean.WilsonLoop.GaugeTransform.smul_bonds_apply`: `(u • v)(b) = u(b₋) v(b) u(b₊)⁻¹` on the
  values on a set of bonds.
* The instances `ContinuousSMul`, `MeasurableConstSMul` and `MeasurableSMul₂` of the actions, and
  the topological, compact and measurable structures of the gauge group.
* `CoreLean.WilsonLoop.GaugeTransform.smul_apply_of_mem_trivialOff`: a transformation which is
  `1` off `A` does not change a field on the bonds with no end in `A`;
  `GaugeTransform.measurableSet_trivialOff`: these transformations form a measurable set.

## Implementation notes

`GaugeTransform K n` is a type synonym for `Site n → K`, not an abbreviation.  The fields
`Fin 4 → Site n → K` are themselves functions with values in functions `Site n → K`, so the
action of `Site n → K` on them through `Pi.instSMul` already exists: `u • U = fun μ ↦ u * U μ`,
the pointwise product.  The synonym keeps the gauge action apart from it.  A gauge transformation
is evaluated through its `FunLike` coercion and built from a function with
`GaugeTransform.ofFun`; `GaugeTransform.equivFun` is the isomorphism with `Site n → K`.  Lemmas
about the gauge action take `u : GaugeTransform K n`, never a bare function `Site n → K`: on a
bare function, `u • U` elaborates silently to the pointwise product.

The action is declared on the bare function type `Fin 4 → Site n → K`, not on a synonym of it,
because upstream's `CoreLean.Config N n` and `CoreLean.WilsonLoop.GField G n` are abbreviations
of that type; one instance serves both.  This relies on there being no action of
`GaugeTransform K n` on `Site n → K`: if `MulAction (GaugeTransform K n) (Site n → K)` were ever
added (say for matter fields on the sites), `Pi.instSMul` would give a second, different action
on `Fin 4 → Site n → K`.  Matter fields should get their own type synonym instead.

The gauge transformations are all the functions on the lattice; their group is the product
`K ^ Site n`, with the product topology and the product σ-algebra.
-/

@[expose] public section

open MeasureTheory

namespace CoreLean

namespace WilsonLoop

variable {K K' : Type*} {n : ℕ}

/-- The gauge transformations of the lattice `Site n` with values in `K`: the functions
`u : Site n → K` (Core `eq:gauge-transformation`).  A type synonym, so that the gauge action
`(u • U)_μ(x) = u(x) U_μ(x) u(x + e_μ)⁻¹` on fields does not clash with the pointwise action of
functions. -/
def GaugeTransform (K : Type*) (n : ℕ) : Type _ := Site n → K

namespace GaugeTransform

instance : FunLike (GaugeTransform K n) (Site n) K where
  coe u := u
  coe_injective _ _ h := h

@[ext]
theorem ext {u v : GaugeTransform K n} (h : ∀ x, u x = v x) : u = v := DFunLike.ext _ _ h

/-- The gauge transformation with the values of a function. -/
def ofFun (f : Site n → K) : GaugeTransform K n := f

@[simp]
theorem coe_ofFun (f : Site n → K) : ⇑(ofFun f) = f := rfl

theorem ofFun_apply (f : Site n → K) (x : Site n) : ofFun f x = f x := rfl

@[simp]
theorem ofFun_coe (u : GaugeTransform K n) : ofFun ⇑u = u := rfl

instance [Inhabited K] : Inhabited (GaugeTransform K n) := ⟨ofFun default⟩

/-! ### The group of gauge transformations -/

section Group

variable [Group K] [Group K']

instance : Group (GaugeTransform K n) := inferInstanceAs (Group (Site n → K))

@[simp, norm_cast]
theorem coe_one : ⇑(1 : GaugeTransform K n) = 1 := rfl

@[simp, norm_cast]
theorem coe_mul (u v : GaugeTransform K n) : ⇑(u * v) = ⇑u * ⇑v := rfl

@[simp, norm_cast]
theorem coe_inv (u : GaugeTransform K n) : ⇑u⁻¹ = (⇑u)⁻¹ := rfl

@[simp, norm_cast]
theorem coe_div (u v : GaugeTransform K n) : ⇑(u / v) = ⇑u / ⇑v := rfl

theorem one_apply (x : Site n) : (1 : GaugeTransform K n) x = 1 := rfl

theorem mul_apply (u v : GaugeTransform K n) (x : Site n) : (u * v) x = u x * v x := rfl

theorem inv_apply (u : GaugeTransform K n) (x : Site n) : u⁻¹ x = (u x)⁻¹ := rfl

@[simp]
theorem ofFun_one : ofFun (1 : Site n → K) = 1 := rfl

@[simp]
theorem ofFun_mul (f g : Site n → K) : ofFun (f * g) = ofFun f * ofFun g := rfl

@[simp]
theorem ofFun_inv (f : Site n → K) : ofFun f⁻¹ = (ofFun f)⁻¹ := rfl

/-- The coercion to functions, as a homomorphism of groups. -/
def coeHom : GaugeTransform K n →* Site n → K where
  toFun u := u
  map_one' := rfl
  map_mul' _ _ := rfl

@[simp]
theorem coeHom_apply (u : GaugeTransform K n) : coeHom u = ⇑u := rfl

/-- The gauge transformations with values in `K` are the functions `Site n → K`, as groups. -/
def equivFun : GaugeTransform K n ≃* (Site n → K) where
  toFun u := u
  invFun := ofFun
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

@[simp]
theorem equivFun_apply (u : GaugeTransform K n) : equivFun u = ⇑u := rfl

@[simp]
theorem equivFun_symm_apply (f : Site n → K) : equivFun.symm f = ofFun f := rfl

/-- The gauge transformation `f ∘ u` with values in `K'` induced by a homomorphism
`f : K →* K'`. -/
def map (f : K →* K') : GaugeTransform K n →* GaugeTransform K' n where
  toFun u := ofFun (f ∘ u)
  map_one' := ext fun _ ↦ map_one f
  map_mul' _ _ := ext fun _ ↦ map_mul f _ _

@[simp]
theorem coe_map (f : K →* K') (u : GaugeTransform K n) : ⇑(map f u) = f ∘ u := rfl

@[simp]
theorem map_apply (f : K →* K') (u : GaugeTransform K n) (x : Site n) : map f u x = f (u x) :=
  rfl

@[simp]
theorem map_id : map (MonoidHom.id K) = MonoidHom.id (GaugeTransform K n) := rfl

theorem map_comp {K'' : Type*} [Group K''] (g : K' →* K'') (f : K →* K') :
    map (n := n) (g.comp f) = (map g).comp (map f) := rfl

end Group

/-! ### The gauge action on fields -/

section Action

variable [Group K] [Group K']

/-- The gauge action `(u • U)_μ(x) = u(x) U_μ(x) u(x + e_μ)⁻¹`, i.e. `U^u(b) = u(b₋) U(b) u(b₊)⁻¹`
on the positive bonds `b` (Core `eq:gauge-transformation`), on the fields with values in `K`. -/
instance instMulActionField : MulAction (GaugeTransform K n) (Fin 4 → Site n → K) where
  smul u U μ x := u x * U μ x * (u (x + unit n μ))⁻¹
  one_smul U := by
    funext μ x
    change 1 * U μ x * 1⁻¹ = U μ x
    group
  mul_smul u v U := by
    funext μ x
    change u x * v x * U μ x * (u (x + unit n μ) * v (x + unit n μ))⁻¹ =
      u x * (v x * U μ x * (v (x + unit n μ))⁻¹) * (u (x + unit n μ))⁻¹
    group

theorem smul_def (u : GaugeTransform K n) (U : Fin 4 → Site n → K) :
    u • U = fun μ x ↦ u x * U μ x * (u (x + unit n μ))⁻¹ := rfl

@[simp]
theorem smul_apply (u : GaugeTransform K n) (U : Fin 4 → Site n → K) (μ : Fin 4) (x : Site n) :
    (u • U) μ x = u x * U μ x * (u (x + unit n μ))⁻¹ := rfl

/-- Two fields agree on a bond after a gauge transformation if and only if they agree
before. -/
theorem smul_apply_eq_iff (u : GaugeTransform K n) (U U' : Fin 4 → Site n → K) (μ : Fin 4)
    (x : Site n) : (u • U) μ x = (u • U') μ x ↔ U μ x = U' μ x := by
  simp

/-- **The quotient of two fields at a bond is conjugated by a gauge transformation of both**:
`U^u(b) U'^u(b)⁻¹ = u(b₋) U(b) U'(b)⁻¹ u(b₋)⁻¹`. -/
theorem smul_apply_mul_inv_smul_apply (u : GaugeTransform K n) (U U' : Fin 4 → Site n → K)
    (μ : Fin 4) (x : Site n) :
    (u • U) μ x * ((u • U') μ x)⁻¹ = u x * (U μ x * (U' μ x)⁻¹) * (u x)⁻¹ := by
  simp only [smul_apply]
  group

/-- A homomorphism `f : K →* K'` intertwines the gauge actions: `f ∘ U^u = (f ∘ U)^{f ∘ u}`. -/
theorem comp_smul (f : K →* K') (u : GaugeTransform K n) (U : Fin 4 → Site n → K) :
    (fun μ x ↦ f ((u • U) μ x)) = map f u • fun μ x ↦ f (U μ x) := by
  funext μ x
  simp

/-- **The gauge action on the values on a set `B` of bonds**: `(u • v)(b) = u(b₋) v(b) u(b₊)⁻¹`
for `b ∈ B`.  It is the action on fields read on `B` (`GField.restrict_smul`): the value of a
transformed field on a bond depends on the value of the field on that bond only. -/
instance instMulActionBonds (B : Finset (Fin 4 × Site n)) : MulAction (GaugeTransform K n) (B → K)
    where
  smul u v b := u b.1.2 * v b * (u (b.1.2 + unit n b.1.1))⁻¹
  one_smul v := by
    funext b
    change 1 * v b * 1⁻¹ = v b
    group
  mul_smul u w v := by
    funext b
    change u b.1.2 * w b.1.2 * v b * (u (b.1.2 + unit n b.1.1) * w (b.1.2 + unit n b.1.1))⁻¹ =
      u b.1.2 * (w b.1.2 * v b * (w (b.1.2 + unit n b.1.1))⁻¹) * (u (b.1.2 + unit n b.1.1))⁻¹
    group

@[simp]
theorem smul_bonds_apply {B : Finset (Fin 4 × Site n)} (u : GaugeTransform K n) (v : B → K)
    (b : B) : (u • v) b = u b.1.2 * v b * (u (b.1.2 + unit n b.1.1))⁻¹ := rfl

end Action

/-! ### The gauge transformations which are trivial off a set -/

section TrivialOff

variable [Group K]

/-- **The gauge transformations of the points of `A`**: those which equal `1` at every site
outside `A` (Core, `prop:free-data`(i), `def:box-background`: the gauge transformations of the
points of a box).  It is the subgroup `Subgroup.pi Aᶜ ⊥` of the functions `Site n → K`. -/
def trivialOff (A : Set (Site n)) : Subgroup (GaugeTransform K n) :=
  (Subgroup.pi Aᶜ fun _ ↦ (⊥ : Subgroup K)).comap coeHom

/-- A gauge transformation is trivial off `A` when it is `1` at every site outside `A`. -/
@[simp]
theorem mem_trivialOff {A : Set (Site n)} {u : GaugeTransform K n} :
    u ∈ trivialOff A ↔ ∀ x ∉ A, u x = 1 := by
  simp only [trivialOff, Subgroup.mem_comap, Subgroup.mem_pi, Set.mem_compl_iff,
    Subgroup.mem_bot, coeHom_apply]
  rfl

/-- A gauge transformation is trivial off `A` when its multiplicative support lies in `A`. -/
theorem mem_trivialOff_iff_mulSupport_subset {A : Set (Site n)} {u : GaugeTransform K n} :
    u ∈ trivialOff A ↔ Function.mulSupport ⇑u ⊆ A :=
  mem_trivialOff.trans Function.mulSupport_subset_iff'.symm

/-- The gauge transformations trivial off a set increase with the set. -/
@[gcongr]
theorem trivialOff_mono {A B : Set (Site n)} (h : A ⊆ B) :
    trivialOff (K := K) A ≤ trivialOff B := fun _ hu ↦
  mem_trivialOff.2 fun x hx ↦ mem_trivialOff.1 hu x fun hA ↦ hx (h hA)

/-- A gauge transformation of the points of `A` does not change a field on a bond with no end
in `A`. -/
theorem smul_apply_of_mem_trivialOff {A : Set (Site n)} {u : GaugeTransform K n}
    (hu : u ∈ trivialOff A) (U : Fin 4 → Site n → K) {μ : Fin 4} {x : Site n} (hx : x ∉ A)
    (hx' : x + unit n μ ∉ A) : (u • U) μ x = U μ x := by
  rw [smul_apply, mem_trivialOff.1 hu x hx, mem_trivialOff.1 hu _ hx', one_mul, inv_one, mul_one]

end TrivialOff

/-! ### Topology and measurability -/

section Topology

variable [TopologicalSpace K]

instance : TopologicalSpace (GaugeTransform K n) :=
  inferInstanceAs (TopologicalSpace (Site n → K))

/-- The value of a gauge transformation at a site depends continuously on it. -/
@[fun_prop]
theorem continuous_apply (x : Site n) : Continuous fun u : GaugeTransform K n ↦ u x :=
  _root_.continuous_apply x

@[fun_prop]
theorem continuous_ofFun : Continuous (ofFun : (Site n → K) → GaugeTransform K n) :=
  continuous_id

@[fun_prop]
theorem continuous_coe : Continuous ((⇑) : GaugeTransform K n → Site n → K) :=
  continuous_id

instance [CompactSpace K] : CompactSpace (GaugeTransform K n) :=
  inferInstanceAs (CompactSpace (Site n → K))

instance [T2Space K] : T2Space (GaugeTransform K n) := inferInstanceAs (T2Space (Site n → K))

variable [Group K] [IsTopologicalGroup K]

instance : IsTopologicalGroup (GaugeTransform K n) :=
  inferInstanceAs (IsTopologicalGroup (Site n → K))

/-- The gauge action is jointly continuous in the gauge transformation and the field. -/
instance instContinuousSMulField : ContinuousSMul (GaugeTransform K n) (Fin 4 → Site n → K) where
  continuous_smul := by
    refine continuous_pi fun μ ↦ continuous_pi fun x ↦ ?_
    simp only [smul_apply]
    fun_prop

/-- The gauge action on the values on a set of bonds is jointly continuous. -/
instance instContinuousSMulBonds (B : Finset (Fin 4 × Site n)) :
    ContinuousSMul (GaugeTransform K n) (B → K) where
  continuous_smul := by
    refine continuous_pi fun b ↦ ?_
    simp only [smul_bonds_apply]
    fun_prop

end Topology

section Measurable

variable [MeasurableSpace K]

instance : MeasurableSpace (GaugeTransform K n) :=
  inferInstanceAs (MeasurableSpace (Site n → K))

/-- The value of a gauge transformation at a site is a measurable function of it. -/
@[fun_prop]
theorem measurable_apply (x : Site n) : Measurable fun u : GaugeTransform K n ↦ u x :=
  measurable_pi_apply x

@[fun_prop]
theorem measurable_coe : Measurable ((⇑) : GaugeTransform K n → Site n → K) :=
  measurable_id

@[fun_prop]
theorem measurable_ofFun : Measurable (ofFun : (Site n → K) → GaugeTransform K n) :=
  measurable_id

variable [Group K]

/-- The gauge transformations trivial off a set of sites form a measurable set. -/
theorem measurableSet_trivialOff [MeasurableSingletonClass K] (A : Set (Site n)) :
    MeasurableSet (trivialOff (K := K) (n := n) A : Set (GaugeTransform K n)) := by
  have : (trivialOff (K := K) (n := n) A : Set (GaugeTransform K n)) =
      ⋂ x ∈ Aᶜ, {u | u x = 1} := by
    ext u
    simp only [SetLike.mem_coe, mem_trivialOff, Set.mem_iInter, Set.mem_compl_iff,
      Set.mem_ofPred_eq]
  rw [this]
  exact .biInter (Set.to_countable _) fun x _ ↦ measurable_apply x (measurableSet_singleton 1)

/-- A gauge transformation acts measurably on the fields. -/
instance instMeasurableConstSMulField [MeasurableMul K] :
    MeasurableConstSMul (GaugeTransform K n) (Fin 4 → Site n → K) where
  measurable_const_smul u := by
    refine .of_eval fun μ ↦ .of_eval fun x ↦ ?_
    simp only [smul_apply]
    have h : Measurable fun U : Fin 4 → Site n → K ↦ U μ x := by fun_prop
    exact (h.const_mul _).mul_const _

variable [MeasurableMul₂ K] [MeasurableInv K]

/-- The gauge action is jointly measurable in the gauge transformation and the field. -/
instance instMeasurableSMul₂Field : MeasurableSMul₂ (GaugeTransform K n) (Fin 4 → Site n → K) where
  measurable_smul := by
    refine .of_eval fun μ ↦ .of_eval fun x ↦ ?_
    simp only [Function.uncurry_def, smul_apply]
    fun_prop

/-- The gauge action on the values on a set of bonds is jointly measurable. -/
instance instMeasurableSMul₂Bonds (B : Finset (Fin 4 × Site n)) :
    MeasurableSMul₂ (GaugeTransform K n) (B → K) where
  measurable_smul := by
    refine .of_eval fun b ↦ ?_
    simp only [Function.uncurry_def, smul_bonds_apply]
    fun_prop

end Measurable

end GaugeTransform

end WilsonLoop

/-! ### Configurations -/

namespace Config

open WilsonLoop

variable {N n : ℕ}

local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- On configurations the gauge action is upstream's `CoreLean.Config.gauge`. -/
theorem smul_eq_gauge (u : GaugeTransform GLN n) (U : Config N n) : u • U = U.gauge u := rfl

/-- Upstream's `CoreLean.Config.gauge` is the gauge action. -/
theorem gauge_eq_smul (U : Config N n) (u : Site n → GLN) :
    U.gauge u = GaugeTransform.ofFun u • U := rfl

/-- The trivial gauge transformation acts trivially on the configurations. -/
@[simp]
theorem gauge_one (U : Config N n) : U.gauge 1 = U :=
  (Config.smul_eq_gauge 1 U).symm.trans (one_smul _ U)

/-- `(u • U)(b) = u(b₋) U(b) u(b₊)⁻¹` on every bond (Core `eq:gauge-transformation`). -/
theorem val_smul [NeZero n] (u : GaugeTransform GLN n) (U : Config N n) (b : Bond n) :
    (u • U).val b = u b.site * U.val b * (u b.plus)⁻¹ :=
  U.val_gauge u b

/-- **The gauge action is a left action**: `(U^u)^v = U^{v u}`. -/
theorem gauge_gauge (U : Config N n) (u v : Site n → GLN) :
    (U.gauge u).gauge v = U.gauge (v * u) := by
  rw [gauge_eq_smul, gauge_eq_smul, gauge_eq_smul, smul_smul, GaugeTransform.ofFun_mul]

/-- `(U^u)^{u⁻¹} = U`. -/
@[simp]
theorem gauge_gauge_inv (U : Config N n) (u : Site n → GLN) : (U.gauge u).gauge u⁻¹ = U := by
  rw [gauge_gauge, inv_mul_cancel, gauge_one]

end Config

end CoreLean
