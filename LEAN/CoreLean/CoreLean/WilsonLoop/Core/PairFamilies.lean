module

public import CoreLean.WilsonLoop.Core.Pairs
public import Mathlib.Analysis.Calculus.FDeriv.Pi

@[expose] public section

/-!
# Holomorphic families of pairs, and holomorphy on sets of pairs

The terms of an effective action of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`) are
holomorphic in two senses (the paragraph before `def:pair-families` and `def:pair-families`):

* a function on a set `𝔇` of pairs is *holomorphic* if it is the restriction of a holomorphic
  function on an open subset of the complex manifold of the pairs which contains `𝔇` (the regular
  terms of `def:regular-terms`(i) on the closed sets `𝔘^c_j(X; α₀, α₁)`);
* a *family of pairs* is a holomorphic map from an open polydisc of some `ℂ^m` to the manifold of
  the pairs, and a function on `𝔇` is *holomorphic along the families* of `𝔇` if its composition
  with every family with image in `𝔇` is holomorphic (the `𝐑`-terms and the boundary terms of
  `def:other-terms`, defined on sets of pairs fixed by their construction).  The regular terms on
  the pairs of the constructions are holomorphic only along a class of families, those "of the
  pairs of `𝔈°_m(X̂; ρ̄)`" (`def:derived-terms`(i)), the families along which these pairs are
  formed; so the notion is stated for a class `𝒜` of admissible families, all families being the
  class `univ`.

Both notions are stated here for a set `P` with an injection `e : P → E` into a complex normed
space and a subset `M ⊆ P`, the manifold: for the pairs on the bonds of a set `X`, `P` is
`PairOn N X`, `e` is `PairOn.toAmbient` into `M_N(ℂ)^𝖻 × M_N(ℂ)^𝖻`, and `M` is the set of the pairs
with values in `G^c × 𝔤^c`.  The boundary terms are holomorphic jointly in the pair, the rotation
and the boundary field (`def:other-terms`(ii)); this is the same notion for the product of these
arguments.

## Main definitions

* `CoreLean.WilsonLoop.polydisc c r`: the polydisc `∏ᵢ B(cᵢ, rᵢ)` of `ℂ^ι`.
* `CoreLean.WilsonLoop.PolydiscFamily P`: a map from an open polydisc of some `ℂ^m` to `P`;
  `PolydiscFamily.IsHolomorphic e`: it is holomorphic through `e : P → E`.
* `CoreLean.WilsonLoop.HolomorphicAlongFamilies e 𝒜 D f`: `f ∘ φ` is holomorphic for every
  holomorphic family `φ ∈ 𝒜` with values in `D` (Core, `def:pair-families` for `𝒜 = univ`,
  `def:derived-terms`(i) for the families of the constructions).
* `CoreLean.WilsonLoop.HolomorphicOnSet e M D f`: `f` agrees on `D` with a function which is
  holomorphic on an open subset of `M` containing `D` (Core, before `def:pair-families`).
* `CoreLean.WilsonLoop.PairOn.HolomorphicAlong`, `CoreLean.WilsonLoop.PairOn.HolomorphicOn`: the
  two notions for the pairs on the bonds of a set.

## Main results

* `CoreLean.WilsonLoop.HolomorphicOnSet.differentiableOn_comp`: a function which is holomorphic
  on `D` is holomorphic along every holomorphic map into `D ∩ M`, from any set of any complex
  normed space; in particular (`HolomorphicOnSet.holomorphicAlongFamilies`) along all families of
  `D ∩ M`, hence along those of every class.
* `CoreLean.WilsonLoop.PairOn.HolomorphicOn.holomorphicAlong`: the same for pairs.
* Both notions are closed under sums, differences, products by scalar functions, products in a
  normed algebra, finite sums and composition with entire maps (`HolomorphicAlongFamilies.mul`,
  `HolomorphicOnSet.smul`, `HolomorphicOnSet.comp_differentiable`, `HolomorphicOnSet.cexp`, …),
  as the integrand `χ exp A` of a term and the products of the insertions of a word need.

## Implementation notes

* A function on a set `𝔇` is a total function `f : P → F` into a complex normed space `F`; its
  values off `𝔇` do not enter.  The terms of an effective action are scalar (`F = ℂ`); the
  insertions of the words of [WL] (`def:dressed-loop`(iii)) take values in spaces of matrices and
  of tensors, and are holomorphic in the same two senses.
* The matrices carry the operator norm (`Matrix.Norms.L2Operator`), as in upstream; holomorphy
  does not depend on the norm.
* The holomorphy on an open subset `O_M` of a complex submanifold `M` is the local one: near every
  point of `O_M` the function is the restriction of a holomorphic function on an open set of the
  ambient space.  For `G = U(N)` the manifold is open in the ambient space and this is plain
  holomorphy on an open set.
* A holomorphic map from the polydisc to the manifold `(G^c)^𝖻 × (𝔤^c)^𝖻` is a map into the
  pairs whose composition with `e` is holomorphic into the ambient space and which takes its
  values in `M`; with `D ⊆ M` the condition of lying in `M` is that of lying in `D`, and
  `PairOn.HolomorphicAlong G 𝒜 D f` is stated with `D ∩ M`.
-/

open Set Filter Topology

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

namespace WilsonLoop

/-! ### Polydiscs -/

/-- The polydisc `∏ᵢ B(cᵢ, rᵢ)` of `ℂ^ι` with the centre `c` and the radii `r`; it is open for a
finite index type (`isOpen_polydisc`).  The families of `def:pair-families` are given on the
polydiscs of `ℂ^m = ℂ^{Fin m}`. -/
def polydisc {ι : Type*} (c : ι → ℂ) (r : ι → ℝ) : Set (ι → ℂ) :=
  univ.pi fun i ↦ Metric.ball (c i) (r i)

/-- Polydiscs with finitely many coordinates are open. -/
theorem isOpen_polydisc {ι : Type*} [Finite ι] (c : ι → ℂ) (r : ι → ℝ) :
    IsOpen (polydisc c r) :=
  isOpen_set_pi finite_univ fun _ _ ↦ Metric.isOpen_ball

/-- Membership in a polydisc, coordinate by coordinate. -/
theorem mem_polydisc {ι : Type*} {c : ι → ℂ} {r : ι → ℝ} {s : ι → ℂ} :
    s ∈ polydisc c r ↔ ∀ i, s i ∈ Metric.ball (c i) (r i) := by
  simp [polydisc]

/-- A polydisc with equal positive radii is a ball of the sup norm. -/
theorem polydisc_const {ι : Type*} [Fintype ι] (c : ι → ℂ) {r : ℝ} (hr : 0 < r) :
    polydisc c (fun _ ↦ r) = Metric.ball c r :=
  (ball_pi c hr).symm

/-! ### Families on polydiscs -/

/-- **A family of points of `P` on a polydisc**: a map to `P` from the open polydisc of some
`ℂ^m` with a centre and radii (Core, `def:pair-families`, without the holomorphy, which is
`PolydiscFamily.IsHolomorphic`). -/
structure PolydiscFamily (P : Type*) where
  /-- The dimension `m` of the parameter space `ℂ^m`. -/
  dim : ℕ
  /-- The centre of the polydisc. -/
  centre : Fin dim → ℂ
  /-- The radii of the polydisc. -/
  radius : Fin dim → ℝ
  /-- The map; its values off the polydisc do not enter. -/
  toFun : (Fin dim → ℂ) → P

namespace PolydiscFamily

variable {P Q E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The polydisc on which a family is given. -/
def domain (φ : PolydiscFamily P) : Set (Fin φ.dim → ℂ) := polydisc φ.centre φ.radius

/-- The polydisc of a family is open. -/
theorem isOpen_domain (φ : PolydiscFamily P) : IsOpen φ.domain := isOpen_polydisc _ _

/-- The family is holomorphic through the map `e : P → E` into a complex normed space. -/
def IsHolomorphic (e : P → E) (φ : PolydiscFamily P) : Prop :=
  DifferentiableOn ℂ (e ∘ φ.toFun) φ.domain

/-- The image of a family under a map. -/
def map (g : P → Q) (φ : PolydiscFamily P) : PolydiscFamily Q :=
  ⟨φ.dim, φ.centre, φ.radius, g ∘ φ.toFun⟩

@[simp] theorem map_toFun (g : P → Q) (φ : PolydiscFamily P) : (φ.map g).toFun = g ∘ φ.toFun :=
  rfl

@[simp] theorem domain_map (g : P → Q) (φ : PolydiscFamily P) : (φ.map g).domain = φ.domain :=
  rfl

end PolydiscFamily

/-! ### The two notions of holomorphy -/

section General

variable {P E F F' F'' : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedAddCommGroup F'] [NormedSpace ℂ F']
  [NormedAddCommGroup F''] [NormedSpace ℂ F'']

/-- **Holomorphy along the families of a class `𝒜` in a set** (Core, `def:pair-families` for the
class `𝒜 = univ` of all families; `def:derived-terms`(i) for the families of the pairs of the
constructions): for every family `φ ∈ 𝒜` which is holomorphic through the embedding `e : P → E`
and takes its values in `D`, the composition `f ∘ φ` is holomorphic on its polydisc.  The values
of `f` lie in a complex normed space `F`: `ℂ` for the terms of an effective action, a space of
matrices or of tensors for the insertions of the words ([WL] `def:dressed-loop`(iii)). -/
def HolomorphicAlongFamilies (e : P → E) (𝒜 : Set (PolydiscFamily P)) (D : Set P) (f : P → F) :
    Prop :=
  ∀ φ ∈ 𝒜, φ.IsHolomorphic e → MapsTo φ.toFun φ.domain D →
    DifferentiableOn ℂ (f ∘ φ.toFun) φ.domain

/-- **Holomorphy on a set** (Core, the paragraph before `def:pair-families`): `f` agrees on `D`
with a function `g` which is holomorphic on an open subset `O ∩ M` of the manifold `M`
containing `D`, that is, which near every point of `O ∩ M` is the restriction to `M` of a
holomorphic function on a neighbourhood in `E` (through the embedding `e`).  The values of `f`
lie in a complex normed space `F`. -/
def HolomorphicOnSet (e : P → E) (M D : Set P) (f : P → F) : Prop :=
  ∃ O : Set E, IsOpen O ∧ e '' D ⊆ O ∧ ∃ g : P → F, EqOn g f D ∧
    ∀ q ∈ M, e q ∈ O → ∃ V ∈ 𝓝 (e q), ∃ H : E → F, DifferentiableOn ℂ H V ∧
      ∀ p ∈ M, e p ∈ V → e p ∈ O → g p = H (e p)

variable {e : P → E} {𝒜 𝒜' : Set (PolydiscFamily P)} {M D D' : Set P} {f g : P → F}

/-- Holomorphy along the families in a set implies it in a smaller set. -/
theorem HolomorphicAlongFamilies.mono (hf : HolomorphicAlongFamilies e 𝒜 D f) (h : D' ⊆ D) :
    HolomorphicAlongFamilies e 𝒜 D' f :=
  fun φ h𝒜 hφ hD ↦ hf φ h𝒜 hφ (hD.mono_right h)

/-- Holomorphy along the families of a class implies it along those of a smaller class. -/
theorem HolomorphicAlongFamilies.anti (hf : HolomorphicAlongFamilies e 𝒜 D f) (h : 𝒜' ⊆ 𝒜) :
    HolomorphicAlongFamilies e 𝒜' D f :=
  fun φ h𝒜 ↦ hf φ (h h𝒜)

/-- Holomorphy along families depends only on the values in the set. -/
theorem HolomorphicAlongFamilies.congr (hf : HolomorphicAlongFamilies e 𝒜 D f)
    (h : EqOn f g D) : HolomorphicAlongFamilies e 𝒜 D g :=
  fun φ h𝒜 hφ hD ↦ (hf φ h𝒜 hφ hD).congr fun _ hs ↦ (h (hD hs)).symm

/-- The composition with an entire map (such as `exp`, or a continuous linear map) of a function
which is holomorphic along the families of a class is holomorphic along them. -/
theorem HolomorphicAlongFamilies.comp_differentiable (hf : HolomorphicAlongFamilies e 𝒜 D f)
    {h : F → F'} (hh : Differentiable ℂ h) : HolomorphicAlongFamilies e 𝒜 D (h ∘ f) :=
  fun φ h𝒜 hφ hD ↦ hh.comp_differentiableOn (hf φ h𝒜 hφ hD)

/-- The composition with an entire map of two variables of two functions which are holomorphic
along the families of a class is holomorphic along them. -/
theorem HolomorphicAlongFamilies.comp₂_differentiable (hf : HolomorphicAlongFamilies e 𝒜 D f)
    {g : P → F'} (hg : HolomorphicAlongFamilies e 𝒜 D g) {h : F × F' → F''}
    (hh : Differentiable ℂ h) : HolomorphicAlongFamilies e 𝒜 D fun p ↦ h (f p, g p) :=
  fun φ h𝒜 hφ hD ↦ hh.comp_differentiableOn ((hf φ h𝒜 hφ hD).prodMk (hg φ h𝒜 hφ hD))

/-- Constants are holomorphic along every family. -/
theorem holomorphicAlongFamilies_const (z : F) :
    HolomorphicAlongFamilies e 𝒜 D fun _ ↦ z :=
  fun _ _ _ _ ↦ differentiableOn_const z

/-- Sums of functions holomorphic along families are holomorphic along them. -/
theorem HolomorphicAlongFamilies.add (hf : HolomorphicAlongFamilies e 𝒜 D f)
    (hg : HolomorphicAlongFamilies e 𝒜 D g) : HolomorphicAlongFamilies e 𝒜 D (f + g) :=
  fun φ h𝒜 hφ hD ↦ (hf φ h𝒜 hφ hD).add (hg φ h𝒜 hφ hD)

/-- Negation preserves holomorphy along families. -/
theorem HolomorphicAlongFamilies.neg (hf : HolomorphicAlongFamilies e 𝒜 D f) :
    HolomorphicAlongFamilies e 𝒜 D (-f) :=
  fun φ h𝒜 hφ hD ↦ (hf φ h𝒜 hφ hD).neg

/-- Differences preserve holomorphy along families. -/
theorem HolomorphicAlongFamilies.sub (hf : HolomorphicAlongFamilies e 𝒜 D f)
    (hg : HolomorphicAlongFamilies e 𝒜 D g) : HolomorphicAlongFamilies e 𝒜 D (f - g) :=
  fun φ h𝒜 hφ hD ↦ (hf φ h𝒜 hφ hD).sub (hg φ h𝒜 hφ hD)

/-- Products by scalar functions preserve holomorphy along families. -/
theorem HolomorphicAlongFamilies.smul {c : P → ℂ} (hc : HolomorphicAlongFamilies e 𝒜 D c)
    (hf : HolomorphicAlongFamilies e 𝒜 D f) : HolomorphicAlongFamilies e 𝒜 D (c • f) :=
  fun φ h𝒜 hφ hD ↦ (hc φ h𝒜 hφ hD).smul (hf φ h𝒜 hφ hD)

/-- Products preserve holomorphy along families, with values in a normed algebra. -/
theorem HolomorphicAlongFamilies.mul {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸]
    {f g : P → 𝔸} (hf : HolomorphicAlongFamilies e 𝒜 D f)
    (hg : HolomorphicAlongFamilies e 𝒜 D g) : HolomorphicAlongFamilies e 𝒜 D (f * g) :=
  fun φ h𝒜 hφ hD ↦ (hf φ h𝒜 hφ hD).mul (hg φ h𝒜 hφ hD)

/-- Finite sums preserve holomorphy along families. -/
theorem HolomorphicAlongFamilies.sum {ι : Type*} (s : Finset ι) {f : ι → P → F}
    (hf : ∀ i ∈ s, HolomorphicAlongFamilies e 𝒜 D (f i)) :
    HolomorphicAlongFamilies e 𝒜 D fun p ↦ ∑ i ∈ s, f i p :=
  fun φ h𝒜 hφ hD ↦ by
    simpa [Function.comp_def] using
      DifferentiableOn.fun_sum fun i hi ↦ hf i hi φ h𝒜 hφ hD

/-- `exp f` is holomorphic along the families along which `f` is. -/
theorem HolomorphicAlongFamilies.cexp {f : P → ℂ} (hf : HolomorphicAlongFamilies e 𝒜 D f) :
    HolomorphicAlongFamilies e 𝒜 D fun p ↦ Complex.exp (f p) :=
  hf.comp_differentiable Complex.differentiable_exp

/-- Holomorphy on a set implies it on a smaller set. -/
theorem HolomorphicOnSet.mono (hf : HolomorphicOnSet e M D f) (h : D' ⊆ D) :
    HolomorphicOnSet e M D' f := by
  obtain ⟨O, hO, hDO, g, hg, hloc⟩ := hf
  exact ⟨O, hO, (image_mono h).trans hDO, g, hg.mono h, hloc⟩

/-- Holomorphy on a set depends only on the values in the set. -/
theorem HolomorphicOnSet.congr (hf : HolomorphicOnSet e M D f) (h : EqOn f g D) :
    HolomorphicOnSet e M D g := by
  obtain ⟨O, hO, hDO, g₀, hg₀, hloc⟩ := hf
  exact ⟨O, hO, hDO, g₀, hg₀.trans h, hloc⟩

/-- Constants are holomorphic on every set. -/
theorem holomorphicOnSet_const (z : F) : HolomorphicOnSet e M D fun _ ↦ z :=
  ⟨univ, isOpen_univ, subset_univ _, fun _ ↦ z, fun _ _ ↦ rfl, fun _ _ _ ↦
    ⟨univ, univ_mem, fun _ ↦ z, differentiableOn_const z, fun _ _ _ _ ↦ rfl⟩⟩

/-- The composition with an entire map (such as `exp`, or a continuous linear map) of a function
which is holomorphic on a set is holomorphic on it. -/
theorem HolomorphicOnSet.comp_differentiable (hf : HolomorphicOnSet e M D f) {h : F → F'}
    (hh : Differentiable ℂ h) : HolomorphicOnSet e M D (h ∘ f) := by
  obtain ⟨O, hO, hDO, g, hg, hloc⟩ := hf
  refine ⟨O, hO, hDO, h ∘ g, fun p hp ↦ by simp [hg hp], fun q hq hqO ↦ ?_⟩
  obtain ⟨V, hV, H, hH, hgH⟩ := hloc q hq hqO
  exact ⟨V, hV, h ∘ H, hh.comp_differentiableOn hH, fun p hp hpV hpO ↦ by
    simp [hgH p hp hpV hpO]⟩

/-- The composition with an entire map of two variables of two functions which are
holomorphic on a set is holomorphic on it. -/
theorem HolomorphicOnSet.comp₂_differentiable (hf : HolomorphicOnSet e M D f) {g : P → F'}
    (hg : HolomorphicOnSet e M D g) {h : F × F' → F''} (hh : Differentiable ℂ h) :
    HolomorphicOnSet e M D fun p ↦ h (f p, g p) := by
  obtain ⟨O, hO, hDO, f₀, hf₀, hloc⟩ := hf
  obtain ⟨O', hO', hDO', g₀, hg₀, hloc'⟩ := hg
  refine ⟨O ∩ O', hO.inter hO', subset_inter hDO hDO', fun p ↦ h (f₀ p, g₀ p),
    fun p hp ↦ by simp [hf₀ hp, hg₀ hp], fun q hq hqO ↦ ?_⟩
  obtain ⟨V, hV, H, hH, hfH⟩ := hloc q hq hqO.1
  obtain ⟨V', hV', H', hH', hgH'⟩ := hloc' q hq hqO.2
  exact ⟨V ∩ V', inter_mem hV hV', fun x ↦ h (H x, H' x),
    hh.comp_differentiableOn ((hH.mono inter_subset_left).prodMk (hH'.mono inter_subset_right)),
    fun p hp hpV hpO ↦ by simp [hfH p hp hpV.1 hpO.1, hgH' p hp hpV.2 hpO.2]⟩

/-- Sums preserve holomorphy on a set. -/
theorem HolomorphicOnSet.add (hf : HolomorphicOnSet e M D f) (hg : HolomorphicOnSet e M D g) :
    HolomorphicOnSet e M D (f + g) :=
  hf.comp₂_differentiable hg (differentiable_fst.add differentiable_snd)

/-- Differences preserve holomorphy on a set. -/
theorem HolomorphicOnSet.sub (hf : HolomorphicOnSet e M D f) (hg : HolomorphicOnSet e M D g) :
    HolomorphicOnSet e M D (f - g) :=
  hf.comp₂_differentiable hg (differentiable_fst.sub differentiable_snd)

/-- Negation preserves holomorphy on a set. -/
theorem HolomorphicOnSet.neg (hf : HolomorphicOnSet e M D f) : HolomorphicOnSet e M D (-f) :=
  hf.comp_differentiable differentiable_id.neg

/-- Products by scalar functions preserve holomorphy on a set. -/
theorem HolomorphicOnSet.smul {c : P → ℂ} (hc : HolomorphicOnSet e M D c)
    (hf : HolomorphicOnSet e M D f) : HolomorphicOnSet e M D (c • f) :=
  hc.comp₂_differentiable hf (differentiable_fst.smul differentiable_snd)

/-- Products preserve holomorphy on a set, with values in a normed algebra. -/
theorem HolomorphicOnSet.mul {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸] {f g : P → 𝔸}
    (hf : HolomorphicOnSet e M D f) (hg : HolomorphicOnSet e M D g) :
    HolomorphicOnSet e M D (f * g) :=
  hf.comp₂_differentiable hg (h := fun x : 𝔸 × 𝔸 ↦ x.1 * x.2)
    (differentiable_fst.mul differentiable_snd)

/-- Finite sums preserve holomorphy on a set. -/
theorem HolomorphicOnSet.sum {ι : Type*} (s : Finset ι) {f : ι → P → F}
    (hf : ∀ i ∈ s, HolomorphicOnSet e M D (f i)) :
    HolomorphicOnSet e M D fun p ↦ ∑ i ∈ s, f i p := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using holomorphicOnSet_const (e := e) (M := M) (D := D) (0 : F)
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- `exp f` is holomorphic on the sets on which `f` is. -/
theorem HolomorphicOnSet.cexp {f : P → ℂ} (hf : HolomorphicOnSet e M D f) :
    HolomorphicOnSet e M D fun p ↦ Complex.exp (f p) :=
  hf.comp_differentiable Complex.differentiable_exp

/-- **A function which is holomorphic on `D` is holomorphic along every holomorphic map into
`D ∩ M`**: for a map `φ` from a set `U` of a complex normed space to `P` whose composition with
`e` is holomorphic on `U` and which takes `U` into `D ∩ M`, the composition `f ∘ φ` is holomorphic
on `U`.  Near a point of `U` the composition is that of a holomorphic function on a neighbourhood
in `E` with the holomorphic map `e ∘ φ`.  The set `U` need not be open. -/
theorem HolomorphicOnSet.differentiableOn_comp {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℂ V] (hf : HolomorphicOnSet e M D f) {φ : V → P} {U : Set V}
    (hφ : DifferentiableOn ℂ (e ∘ φ) U) (hφU : MapsTo φ U (D ∩ M)) :
    DifferentiableOn ℂ (f ∘ φ) U := by
  obtain ⟨O, hO, hDO, g, hg, hloc⟩ := hf
  intro s hs
  obtain ⟨hsD, hsM⟩ := hφU hs
  have hsO : e (φ s) ∈ O := hDO (mem_image_of_mem e hsD)
  obtain ⟨W, hW, H, hH, hgH⟩ := hloc (φ s) hsM hsO
  have hcont := (hφ s hs).continuousWithinAt
  have hev : H ∘ (e ∘ φ) =ᶠ[𝓝[U] s] f ∘ φ := by
    filter_upwards [self_mem_nhdsWithin, hcont.preimage_mem_nhdsWithin hW,
      hcont.preimage_mem_nhdsWithin (hO.mem_nhds hsO)] with t ht htW htO
    obtain ⟨htD, htM⟩ := hφU ht
    exact (hgH (φ t) htM htW htO).symm.trans (hg htD)
  exact ((hH.differentiableAt hW).comp_differentiableWithinAt s
    (hφ s hs)).congr_of_eventuallyEq_of_mem hev.symm hs

/-- **A function which is holomorphic on `D` is holomorphic along the families of `D ∩ M`**, of
every class (`HolomorphicOnSet.differentiableOn_comp` on the polydisc of a family). -/
theorem HolomorphicOnSet.holomorphicAlongFamilies (hf : HolomorphicOnSet e M D f) :
    HolomorphicAlongFamilies e 𝒜 (D ∩ M) f :=
  fun _ _ hφ hD ↦ hf.differentiableOn_comp hφ hD

end General

/-! ### Holomorphy of functions of pairs -/

namespace PairOn

variable {N n : ℕ} [NeZero n] {X : Finset (Site n)} {G : GaugeGroup N}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]

variable (G) in
/-- **A function of the pairs on `X` holomorphic along the families of the class `𝒜` in the set
`D`** (Core, `def:pair-families` for `𝒜 = univ`; `def:derived-terms`(i)): its composition with
every holomorphic map of `𝒜` from an open polydisc to the complex manifold `(G^c)^𝖻 × (𝔤^c)^𝖻` of
the pairs with image in `D` is holomorphic.  The values lie in a complex normed space `F`. -/
def HolomorphicAlong (𝒜 : Set (PolydiscFamily (PairOn N X))) (D : Set (PairOn N X))
    (f : PairOn N X → F) : Prop :=
  HolomorphicAlongFamilies toAmbient 𝒜 (D ∩ {q | q.MemComplexified G}) f

variable (G) in
/-- **A function holomorphic on a set `D` of pairs on `X`** (Core, the paragraph before
`def:pair-families`): the restriction to `D` of a holomorphic function on an open subset of the
complex manifold `(G^c)^𝖻 × (𝔤^c)^𝖻` of the pairs which contains `D`.  The values lie in a
complex normed space `F`. -/
def HolomorphicOn (D : Set (PairOn N X)) (f : PairOn N X → F) : Prop :=
  HolomorphicOnSet toAmbient {q | q.MemComplexified G} D f

variable {𝒜 𝒜' : Set (PolydiscFamily (PairOn N X))} {D D' : Set (PairOn N X)}
  {f : PairOn N X → F}

/-- A function holomorphic on a set of pairs is holomorphic along every holomorphic map into
the set with values in `(G^c)^𝖻 × (𝔤^c)^𝖻`, on any set of any complex normed space. -/
theorem HolomorphicOn.differentiableOn_comp {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (hf : HolomorphicOn G D f) {φ : V → PairOn N X} {U : Set V}
    (hφ : DifferentiableOn ℂ (toAmbient ∘ φ) U)
    (hφU : MapsTo φ U (D ∩ {q | q.MemComplexified G})) : DifferentiableOn ℂ (f ∘ φ) U :=
  HolomorphicOnSet.differentiableOn_comp hf hφ hφU

/-- A function holomorphic on a set of pairs is holomorphic along its families, of every
class. -/
theorem HolomorphicOn.holomorphicAlong (hf : HolomorphicOn G D f) : HolomorphicAlong G 𝒜 D f :=
  HolomorphicOnSet.holomorphicAlongFamilies hf

theorem HolomorphicAlong.mono (hf : HolomorphicAlong G 𝒜 D f) (h : D' ⊆ D) :
    HolomorphicAlong G 𝒜 D' f :=
  HolomorphicAlongFamilies.mono hf (inter_subset_inter_left _ h)

theorem HolomorphicAlong.anti (hf : HolomorphicAlong G 𝒜 D f) (h : 𝒜' ⊆ 𝒜) :
    HolomorphicAlong G 𝒜' D f :=
  HolomorphicAlongFamilies.anti hf h

theorem HolomorphicOn.mono (hf : HolomorphicOn G D f) (h : D' ⊆ D) : HolomorphicOn G D' f :=
  HolomorphicOnSet.mono hf h

end PairOn

end WilsonLoop

end CoreLean
