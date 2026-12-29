module

public import Mathlib.Analysis.Calculus.FDeriv.Pi
public import Mathlib.Topology.Homeomorph.Lemmas
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Analytic.RealPoints
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Complex.HolomorphicAnalytic

/-!
# Formations: holomorphic families on connected domains meeting the real points

A complex argument of a term of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`) comes with the
*formation* of its pair (the paragraph "Continuation along a formation" after `def:derived-terms`):
"We form the pair holomorphically on a connected open set `D ⊂ ℂ^m` meeting `ℝ^m`, with real
arguments on `D ∩ ℝ^m`. […] Restrictions, holomorphic substitutions and simultaneous `G`-transforms
retain the original family. At real arguments the value is independent of the formation and we may
take the constant family. Holomorphic prescriptions which agree at real parameters agree throughout
by the identity theorem."

This file sets up the parameter domains of the formations and their maps, for any finite index type
`ι` in place of `Fin m`, and the identity theorem which the continuation uses.  The families
of the pairs of the constructions are in `Core/EvaluationFamilies.lean`.

## Main definitions

* `CoreLean.WilsonLoop.FormationDomain ι`: a connected open set of `ℂ^ι` meeting the real points
  `{z | star z = z}`; `FormationDomain.prod`: the product of two, over `ι ⊕ κ`.
* `CoreLean.WilsonLoop.FormationMap F' F`: a holomorphic substitution of the parameters, from a
  formation domain `F'` into `F`, real at the real points; `FormationMap.fst`, `FormationMap.snd`
  and `FormationMap.prodMk` for the products.
* `CoreLean.WilsonLoop.IsFormationFamily e S F φ`: a map `φ` from `F` to a set `P` is holomorphic
  through the embedding `e : P → E` and takes its values in `S` (the real points of `P`) at the real
  points of `F`.

## Main statements

* `CoreLean.WilsonLoop.FormationDomain.eqOn_of_analyticOnNhd`,
  `CoreLean.WilsonLoop.FormationDomain.eqOn_of_differentiableOn`: **the identity theorem** on a
  formation domain: two holomorphic maps which agree at the real points agree on the domain.
* `CoreLean.WilsonLoop.IsFormationFamily.analyticOnNhd` and `.of_analyticAt`: a family is analytic,
  and an analytic map which is real at the real points is a family.
* `CoreLean.WilsonLoop.IsFormationFamily.comp`: substitutions retain the families;
  `CoreLean.WilsonLoop.isFormationFamily_const`: the constant family at a real point.

## Implementation notes

* The domain is asked to be preconnected; it is connected, since it meets the real points.
* Holomorphy is complex differentiability on the open domain (`DifferentiableOn ℂ`), as in
  `PolydiscFamily.IsHolomorphic`; it gives analyticity by
  `DifferentiableOn.analyticOnNhd_of_finiteDimensional`.  The identity theorem from the real points
  is `AnalyticOnNhd.eqOn_of_preconnected_of_real` (`ForMathlib/Analysis/Analytic/RealPoints.lean`).
* Finiteness of the index types: the statements whose type needs the norm of `ι → ℂ` (analyticity,
  balls) take `[Fintype ι]`; all the others take `[Finite ι]`, and the proofs choose a `Fintype`
  instance.  The definitions of the structures need neither.
-/

@[expose] public section

open Set Filter Topology

noncomputable section

namespace CoreLean.WilsonLoop

/-! ### Formation domains -/

/-- **A domain of a formation** (Core, "Continuation along a formation", after
`def:derived-terms`): a connected open set of `ℂ^ι` meeting the real points
`ℝ^ι = {z | star z = z}`.  The Core takes `ι = Fin m`. -/
structure FormationDomain (ι : Type*) where
  /-- The set of the parameters. -/
  carrier : Set (ι → ℂ)
  /-- The domain is open. -/
  isOpen' : IsOpen carrier
  /-- The domain is preconnected (hence connected, as it is not empty). -/
  isPreconnected' : IsPreconnected carrier
  /-- The domain meets the real points. -/
  exists_real' : ∃ z ∈ carrier, star z = z

namespace FormationDomain

variable {ι κ : Type*}

instance : SetLike (FormationDomain ι) (ι → ℂ) where
  coe := carrier
  coe_injective F F' h := by cases F; cases F'; congr

/-- Membership in the carrier is membership in the domain. -/
@[simp]
theorem mem_carrier {F : FormationDomain ι} {z : ι → ℂ} : z ∈ F.carrier ↔ z ∈ F :=
  Iff.rfl

/-- The set of a domain built from its fields is its carrier. -/
@[simp]
theorem coe_mk (s : Set (ι → ℂ)) (h₁ h₂ h₃) : ((⟨s, h₁, h₂, h₃⟩ : FormationDomain ι) : Set _) = s :=
  rfl

/-- Two formation domains with the same points are equal. -/
@[ext]
theorem ext {F F' : FormationDomain ι} (h : ∀ z, z ∈ F ↔ z ∈ F') : F = F' :=
  SetLike.ext h

variable (F : FormationDomain ι)

/-- A formation domain is open. -/
theorem isOpen : IsOpen (F : Set (ι → ℂ)) := F.isOpen'

/-- A formation domain is preconnected. -/
theorem isPreconnected : IsPreconnected (F : Set (ι → ℂ)) := F.isPreconnected'

/-- A formation domain has a real point. -/
theorem exists_real : ∃ z ∈ F, star z = z := F.exists_real'

/-- A formation domain is connected. -/
theorem isConnected : IsConnected (F : Set (ι → ℂ)) :=
  ⟨let ⟨z, hz, _⟩ := F.exists_real; ⟨z, hz⟩, F.isPreconnected⟩

/-- **The whole space** `ℂ^ι` is a formation domain. -/
protected def univ (ι : Type*) : FormationDomain ι :=
  ⟨univ, isOpen_univ, isPreconnected_univ, 0, mem_univ _, star_zero _⟩

/-- Every point lies in the whole space. -/
@[simp]
theorem mem_univ (z : ι → ℂ) : z ∈ FormationDomain.univ ι :=
  Set.mem_univ z

/-- **A ball about a real point** is a formation domain. -/
protected def ball [Fintype ι] (x : ι → ℂ) (hx : star x = x) {r : ℝ} (hr : 0 < r) :
    FormationDomain ι :=
  ⟨Metric.ball x r, Metric.isOpen_ball, (convex_ball x r).isPreconnected, x,
    Metric.mem_ball_self hr, hx⟩

/-- The set of the ball domain is the ball. -/
@[simp]
theorem coe_ball [Fintype ι] (x : ι → ℂ) (hx : star x = x) {r : ℝ} (hr : 0 < r) :
    (FormationDomain.ball x hx hr : Set (ι → ℂ)) = Metric.ball x r :=
  rfl

/-- **The product of two formation domains**, a domain of the parameters `ι ⊕ κ`: a family of the
first parameters in `F` and of the last ones in `F'`. -/
protected def prod (F : FormationDomain ι) (F' : FormationDomain κ) : FormationDomain (ι ⊕ κ) where
  carrier := Homeomorph.sumArrowHomeomorphProdArrow ⁻¹' ((F : Set (ι → ℂ)) ×ˢ (F' : Set (κ → ℂ)))
  isOpen' := (F.isOpen.prod F'.isOpen).preimage (Homeomorph.continuous _)
  isPreconnected' :=
    (Homeomorph.isPreconnected_preimage _).2 (F.isPreconnected.prod F'.isPreconnected)
  exists_real' := by
    obtain ⟨x, hx, hxr⟩ := F.exists_real
    obtain ⟨x', hx', hxr'⟩ := F'.exists_real
    refine ⟨Sum.elim x x', ⟨?_, ?_⟩, funext fun i ↦ ?_⟩
    · simpa [Function.comp_def] using hx
    · simpa [Function.comp_def] using hx'
    · cases i
      · exact congrFun hxr _
      · exact congrFun hxr' _

/-- A point lies in a product domain iff its two blocks of parameters lie in the factors. -/
@[simp]
theorem mem_prod {F : FormationDomain ι} {F' : FormationDomain κ} {z : ι ⊕ κ → ℂ} :
    z ∈ F.prod F' ↔ (fun i ↦ z (.inl i)) ∈ F ∧ (fun j ↦ z (.inr j)) ∈ F' :=
  Iff.rfl

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- **The identity theorem on a formation domain** (Core, "Continuation along a formation"): a map
analytic on the domain which vanishes at its real points vanishes on it. -/
theorem eqOn_zero_of_analyticOnNhd [Fintype ι] {f : (ι → ℂ) → E} (hf : AnalyticOnNhd ℂ f F)
    (h0 : ∀ z ∈ F, star z = z → f z = 0) : EqOn f 0 F :=
  let ⟨_, hx, hxr⟩ := F.exists_real
  hf.eqOn_zero_of_preconnected_of_real F.isOpen F.isPreconnected hx hxr h0

/-- **The identity theorem on a formation domain**: two maps analytic on the domain which agree at
its real points agree on it. -/
theorem eqOn_of_analyticOnNhd [Fintype ι] {f g : (ι → ℂ) → E} (hf : AnalyticOnNhd ℂ f F)
    (hg : AnalyticOnNhd ℂ g F) (h : ∀ z ∈ F, star z = z → f z = g z) : EqOn f g F :=
  let ⟨_, hx, hxr⟩ := F.exists_real
  hf.eqOn_of_preconnected_of_real hg F.isOpen F.isPreconnected hx hxr h

/-- **The identity theorem on a formation domain, for holomorphic maps** (Core, "Continuation
along a formation": "holomorphic prescriptions which agree at real parameters agree throughout by
the identity theorem"): two maps complex differentiable on the domain, with values in a complete
space, which agree at its real points agree on it. -/
theorem eqOn_of_differentiableOn [Finite ι] [CompleteSpace E] {f g : (ι → ℂ) → E}
    (hf : DifferentiableOn ℂ f F) (hg : DifferentiableOn ℂ g F)
    (h : ∀ z ∈ F, star z = z → f z = g z) : EqOn f g F :=
  have := Fintype.ofFinite ι
  F.eqOn_of_analyticOnNhd (hf.analyticOnNhd_of_finiteDimensional F.isOpen)
    (hg.analyticOnNhd_of_finiteDimensional F.isOpen) h

end FormationDomain

/-! ### Substitutions of the parameters -/

/-- **A holomorphic substitution of the parameters** of a formation (Core, "Continuation along a
formation": "restrictions, holomorphic substitutions […] retain the original family"): a map from
the formation domain `F'` into `F`, complex differentiable on `F'`, with real values at the real
points of `F'`. -/
structure FormationMap {ι κ : Type*} (F' : FormationDomain κ)
    (F : FormationDomain ι) where
  /-- The substitution. -/
  toFun : (κ → ℂ) → ι → ℂ
  /-- The substitution is holomorphic on `F'`. -/
  differentiableOn' : DifferentiableOn ℂ toFun F'
  /-- The substitution maps `F'` into `F`. -/
  mapsTo' : MapsTo toFun F' F
  /-- The substitution is real at the real points. -/
  star_eq' : ∀ z ∈ F', star z = z → star (toFun z) = toFun z

namespace FormationMap

variable {ι κ ν : Type*} {F : FormationDomain ι} {F' : FormationDomain κ}
  {F'' : FormationDomain ν}

instance : FunLike (FormationMap F' F) (κ → ℂ) (ι → ℂ) where
  coe := toFun
  coe_injective g g' h := by cases g; cases g'; congr

/-- The field `toFun` is the coercion to a function. -/
@[simp]
theorem toFun_eq_coe (g : FormationMap F' F) : g.toFun = g :=
  rfl

/-- The function of a substitution built from its fields. -/
@[simp]
theorem coe_mk (f : (κ → ℂ) → ι → ℂ) (h₁ h₂ h₃) :
    ((⟨f, h₁, h₂, h₃⟩ : FormationMap F' F) : (κ → ℂ) → ι → ℂ) = f :=
  rfl

/-- Two substitutions with the same values are equal. -/
@[ext]
theorem ext {g g' : FormationMap F' F} (h : ∀ z, g z = g' z) : g = g' :=
  DFunLike.ext _ _ h

variable (g : FormationMap F' F)

/-- A substitution is holomorphic on its domain. -/
theorem differentiableOn : DifferentiableOn ℂ g F' := g.differentiableOn'

/-- A substitution maps its domain into the target domain. -/
theorem mapsTo : MapsTo g F' F := g.mapsTo'

/-- A substitution is real at the real points of its domain. -/
theorem star_eq {z : κ → ℂ} (hz : z ∈ F') (hzr : star z = z) : star (g z) = g z :=
  g.star_eq' z hz hzr

variable [Finite ι] [Finite κ] [Finite ν]

/-- The identity substitution. -/
protected def id (F : FormationDomain ι) : FormationMap F F :=
  have := Fintype.ofFinite ι
  ⟨id, differentiableOn_id, mapsTo_id _, fun _ _ h ↦ h⟩

/-- The identity substitution is the identity. -/
@[simp]
theorem id_apply (F : FormationDomain ι) (z : ι → ℂ) : FormationMap.id F z = z :=
  rfl

/-- **The restriction of the parameters** to a smaller formation domain. -/
def inclusion {F₀ F : FormationDomain ι} (h : (F₀ : Set (ι → ℂ)) ⊆ F) : FormationMap F₀ F :=
  have := Fintype.ofFinite ι
  ⟨id, differentiableOn_id, fun _ hz ↦ h hz, fun _ _ h ↦ h⟩

/-- The restriction of the parameters is the identity. -/
@[simp]
theorem inclusion_apply {F₀ F : FormationDomain ι} (h : (F₀ : Set (ι → ℂ)) ⊆ F) (z : ι → ℂ) :
    inclusion h z = z :=
  rfl

/-- **The constant substitution** at a real point of `F` (Core: "at real arguments […] we may
take the constant family"). -/
def const (F' : FormationDomain κ) {x : ι → ℂ} (hx : x ∈ F) (hxr : star x = x) :
    FormationMap F' F :=
  have := Fintype.ofFinite κ
  have := Fintype.ofFinite ι
  ⟨fun _ ↦ x, differentiableOn_const x, fun _ _ ↦ hx, fun _ _ _ ↦ hxr⟩

/-- The constant substitution is constant. -/
@[simp]
theorem const_apply (F' : FormationDomain κ) {x : ι → ℂ} (hx : x ∈ F) (hxr : star x = x)
    (z : κ → ℂ) : const F' hx hxr z = x :=
  rfl

/-- The composition of two substitutions. -/
def comp (g : FormationMap F' F) (g' : FormationMap F'' F') : FormationMap F'' F :=
  have := Fintype.ofFinite ι
  have := Fintype.ofFinite κ
  have := Fintype.ofFinite ν
  ⟨g ∘ g', g.differentiableOn.comp g'.differentiableOn g'.mapsTo,
    g.mapsTo.comp g'.mapsTo, fun _ hz hzr ↦ g.star_eq (g'.mapsTo hz) (g'.star_eq hz hzr)⟩

/-- The composition of substitutions is the composition of the maps. -/
@[simp]
theorem comp_apply (g' : FormationMap F'' F') (z : ν → ℂ) : g.comp g' z = g (g' z) :=
  rfl

/-- The composition with the identity on the right. -/
@[simp]
theorem comp_id : g.comp (FormationMap.id F') = g :=
  rfl

/-- The composition with the identity on the left. -/
@[simp]
theorem id_comp : (FormationMap.id F).comp g = g :=
  rfl

/-- The composition of substitutions is associative. -/
theorem comp_assoc {ν' : Type*} [Finite ν'] {F''' : FormationDomain ν'} (g' : FormationMap F'' F')
    (g'' : FormationMap F''' F'') : (g.comp g').comp g'' = g.comp (g'.comp g'') :=
  rfl

/-- **The first block of the parameters** of a product domain. -/
def fst (F : FormationDomain ι) (F' : FormationDomain κ) : FormationMap (F.prod F') F :=
  have := Fintype.ofFinite ι
  have := Fintype.ofFinite κ
  ⟨fun z i ↦ z (.inl i), by fun_prop, fun _ hz ↦ hz.1, fun _ _ hzr ↦ funext fun i ↦
    congrFun hzr (.inl i)⟩

/-- **The last block of the parameters** of a product domain. -/
def snd (F : FormationDomain ι) (F' : FormationDomain κ) : FormationMap (F.prod F') F' :=
  have := Fintype.ofFinite ι
  have := Fintype.ofFinite κ
  ⟨fun z j ↦ z (.inr j), by fun_prop, fun _ hz ↦ hz.2, fun _ _ hzr ↦ funext fun j ↦
    congrFun hzr (.inr j)⟩

/-- The first block of the parameters. -/
@[simp]
theorem fst_apply (F : FormationDomain ι) (F' : FormationDomain κ) (z : ι ⊕ κ → ℂ) (i : ι) :
    fst F F' z i = z (.inl i) :=
  rfl

/-- The last block of the parameters. -/
@[simp]
theorem snd_apply (F : FormationDomain ι) (F' : FormationDomain κ) (z : ι ⊕ κ → ℂ) (j : κ) :
    snd F F' z j = z (.inr j) :=
  rfl

/-- **The pairing of two substitutions**, into the product domain. -/
def prodMk (g : FormationMap F'' F) (g' : FormationMap F'' F') : FormationMap F'' (F.prod F') :=
  have := Fintype.ofFinite ι
  have := Fintype.ofFinite κ
  have := Fintype.ofFinite ν
  ⟨fun z ↦ Sum.elim (g z) (g' z),
    differentiableOn_pi.2 fun i ↦ match i with
      | .inl i => differentiableOn_pi.1 g.differentiableOn i
      | .inr j => differentiableOn_pi.1 g'.differentiableOn j,
    fun _ hz ↦ ⟨g.mapsTo hz, g'.mapsTo hz⟩, fun _ hz hzr ↦ funext fun i ↦ match i with
      | .inl i => congrFun (g.star_eq hz hzr) i
      | .inr j => congrFun (g'.star_eq hz hzr) j⟩

/-- The pairing of two substitutions. -/
@[simp]
theorem prodMk_apply (g : FormationMap F'' F) (g' : FormationMap F'' F') (z : ν → ℂ) :
    prodMk g g' z = Sum.elim (g z) (g' z) :=
  rfl

/-- The first block of a pairing. -/
@[simp]
theorem fst_comp_prodMk (g : FormationMap F'' F) (g' : FormationMap F'' F') :
    (fst F F').comp (prodMk g g') = g :=
  rfl

/-- The last block of a pairing. -/
@[simp]
theorem snd_comp_prodMk (g : FormationMap F'' F) (g' : FormationMap F'' F') :
    (snd F F').comp (prodMk g g') = g' :=
  rfl

/-- A substitution into a product domain is the pairing of its two blocks. -/
@[simp]
theorem prodMk_fst_comp_snd_comp (g : FormationMap F'' (F.prod F')) :
    prodMk ((fst F F').comp g) ((snd F F').comp g) = g := by
  ext z i
  cases i <;> rfl

/-- **Two substitutions into a product domain with the same blocks are equal**: the pairing is
unique. -/
theorem prod_ext {g g' : FormationMap F'' (F.prod F')} (h₁ : (fst F F').comp g = (fst F F').comp g')
    (h₂ : (snd F F').comp g = (snd F F').comp g') : g = g' := by
  rw [← prodMk_fst_comp_snd_comp g, h₁, h₂, prodMk_fst_comp_snd_comp]

end FormationMap

/-! ### Families along a formation -/

section Families

variable {ι κ : Type*} {P E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- **A family along a formation** (Core, "Continuation along a formation"): `φ` is holomorphic on
the formation domain `F` through the embedding `e : P → E` into a complex normed space, and takes
its values in the set `S` of the real points of `P` at the real points of `F` ("with real arguments
on `D ∩ ℝ^m`"). -/
structure IsFormationFamily (e : P → E) (S : Set P) (F : FormationDomain ι) (φ : (ι → ℂ) → P) :
    Prop where
  /-- The family is holomorphic. -/
  differentiableOn : DifferentiableOn ℂ (e ∘ φ) F
  /-- The family is real at the real points. -/
  mem_of_star_eq : ∀ z ∈ F, star z = z → φ z ∈ S

variable {e : P → E} {S : Set P} {F : FormationDomain ι} {F' : FormationDomain κ}
  {φ : (ι → ℂ) → P}

/-- **A family is analytic on the formation domain**, through the embedding. -/
theorem IsFormationFamily.analyticOnNhd [Fintype ι] [CompleteSpace E]
    (hφ : IsFormationFamily e S F φ) : AnalyticOnNhd ℂ (e ∘ φ) F :=
  hφ.differentiableOn.analyticOnNhd_of_finiteDimensional F.isOpen

/-- A map which is analytic at the points of the formation domain through the embedding, and real at
the real points, is a family. -/
theorem IsFormationFamily.of_analyticAt [Fintype ι] (h : ∀ z ∈ F, AnalyticAt ℂ (e ∘ φ) z)
    (hr : ∀ z ∈ F, star z = z → φ z ∈ S) : IsFormationFamily e S F φ :=
  ⟨fun z hz ↦ (h z hz).differentiableAt.differentiableWithinAt, hr⟩

/-- **Substitutions retain the families** (Core, "Continuation along a formation"). -/
theorem IsFormationFamily.comp [Finite ι] [Finite κ] (hφ : IsFormationFamily e S F φ)
    (g : FormationMap F' F) :
    IsFormationFamily e S F' (φ ∘ g) :=
  have := Fintype.ofFinite ι
  have := Fintype.ofFinite κ
  ⟨hφ.differentiableOn.comp g.differentiableOn g.mapsTo,
    fun _ hz hzr ↦ hφ.mem_of_star_eq _ (g.mapsTo hz) (g.star_eq hz hzr)⟩

/-- **The constant family** at a real point. -/
theorem isFormationFamily_const [Finite ι] {p : P} (hp : p ∈ S) :
    IsFormationFamily e S F fun _ ↦ p :=
  have := Fintype.ofFinite ι
  ⟨differentiableOn_const _, fun _ _ _ ↦ hp⟩

/-- A map which agrees with a family on the formation domain is a family. -/
theorem IsFormationFamily.congr (hφ : IsFormationFamily e S F φ) {ψ : (ι → ℂ) → P}
    (h : EqOn ψ φ F) : IsFormationFamily e S F ψ :=
  ⟨hφ.differentiableOn.congr fun _ hz ↦ congrArg e (h hz),
    fun z hz hzr ↦ h hz ▸ hφ.mem_of_star_eq z hz hzr⟩

/-- A family along a formation with values in a larger set of real points. -/
theorem IsFormationFamily.mono (hφ : IsFormationFamily e S F φ) {S' : Set P} (h : S ⊆ S') :
    IsFormationFamily e S' F φ :=
  ⟨hφ.differentiableOn, fun z hz hzr ↦ h (hφ.mem_of_star_eq z hz hzr)⟩

/-- **The image of a family under a map** which is holomorphic through the embeddings and maps the
real points to real points. -/
theorem IsFormationFamily.map [Finite ι] {Q E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℂ E']
    {e' : Q → E'} {S' : Set Q} (hφ : IsFormationFamily e S F φ) {g : P → Q} {L : E → E'}
    (hL : Differentiable ℂ L) (hgL : ∀ p, e' (g p) = L (e p)) (hS : MapsTo g S S') :
    IsFormationFamily e' S' F (g ∘ φ) :=
  have := Fintype.ofFinite ι
  ⟨(hL.comp_differentiableOn hφ.differentiableOn).congr fun z _ ↦ hgL (φ z),
    fun z hz hzr ↦ hS (hφ.mem_of_star_eq z hz hzr)⟩

/-- **Two families which agree at the real points agree** on the formation domain, through an
injective embedding into a complete space. -/
theorem IsFormationFamily.eqOn [Finite ι] [CompleteSpace E] {ψ : (ι → ℂ) → P}
    (hφ : IsFormationFamily e S F φ) (hψ : IsFormationFamily e S F ψ) (he : Function.Injective e)
    (h : ∀ z ∈ F, star z = z → φ z = ψ z) : EqOn φ ψ F :=
  fun _ hz ↦ he <| F.eqOn_of_differentiableOn hφ.differentiableOn hψ.differentiableOn
    (fun w hw hwr ↦ congrArg e (h w hw hwr)) hz

end Families

end CoreLean.WilsonLoop
