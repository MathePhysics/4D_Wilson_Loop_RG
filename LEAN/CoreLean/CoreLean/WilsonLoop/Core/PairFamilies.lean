import CoreLean.WilsonLoop.Core.Pairs
import Mathlib.Analysis.Calculus.FDeriv.Pi

/-!
# Holomorphic families of pairs, and holomorphy on sets of pairs

The terms of an effective action of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`) are
holomorphic in two senses (the paragraph before `def:pair-families` and `def:pair-families`,
l.7507-7511):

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

* `CoreLean.WilsonLoop.polydisc c r`: the open polydisc `∏ᵢ B(cᵢ, rᵢ)` of `ℂ^m`.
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

* `CoreLean.WilsonLoop.HolomorphicOnSet.holomorphicAlongFamilies`: a function which is
  holomorphic on `D` is holomorphic along all families of `D ∩ M`, hence along those of every
  class (`HolomorphicAlongFamilies.anti`).
* `CoreLean.WilsonLoop.PairOn.HolomorphicOn.holomorphicAlong`: the same for pairs.

## Implementation notes

* A function on a set `𝔇` is a total function `f : P → ℂ`; its values off `𝔇` do not enter.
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

/-- The open polydisc `∏ᵢ B(cᵢ, rᵢ)` of `ℂ^m` with the centre `c` and the radii `r`. -/
def polydisc {m : ℕ} (c : Fin m → ℂ) (r : Fin m → ℝ) : Set (Fin m → ℂ) :=
  univ.pi fun i ↦ Metric.ball (c i) (r i)

theorem isOpen_polydisc {m : ℕ} (c : Fin m → ℂ) (r : Fin m → ℝ) : IsOpen (polydisc c r) :=
  isOpen_set_pi finite_univ fun _ _ ↦ Metric.isOpen_ball

theorem mem_polydisc {m : ℕ} {c : Fin m → ℂ} {r : Fin m → ℝ} {s : Fin m → ℂ} :
    s ∈ polydisc c r ↔ ∀ i, s i ∈ Metric.ball (c i) (r i) := by
  simp [polydisc]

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

variable {P E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- **Holomorphy along the families of a class `𝒜` in a set** (Core, `def:pair-families` for the
class `𝒜 = univ` of all families; `def:derived-terms`(i) for the families of the pairs of the
constructions): for every family `φ ∈ 𝒜` which is holomorphic through the embedding `e : P → E`
and takes its values in `D`, the composition `f ∘ φ` is holomorphic on its polydisc. -/
def HolomorphicAlongFamilies (e : P → E) (𝒜 : Set (PolydiscFamily P)) (D : Set P) (f : P → ℂ) :
    Prop :=
  ∀ φ ∈ 𝒜, φ.IsHolomorphic e → MapsTo φ.toFun φ.domain D →
    DifferentiableOn ℂ (f ∘ φ.toFun) φ.domain

/-- **Holomorphy on a set** (Core, the paragraph before `def:pair-families`): `f` agrees on `D`
with a function `F` which is holomorphic on an open subset `O ∩ M` of the manifold `M`
containing `D`, that is, which near every point of `O ∩ M` is the restriction to `M` of a
holomorphic function on a neighbourhood in `E` (through the embedding `e`). -/
def HolomorphicOnSet (e : P → E) (M D : Set P) (f : P → ℂ) : Prop :=
  ∃ O : Set E, IsOpen O ∧ e '' D ⊆ O ∧ ∃ F : P → ℂ, EqOn F f D ∧
    ∀ q ∈ M, e q ∈ O → ∃ V ∈ 𝓝 (e q), ∃ H : E → ℂ, DifferentiableOn ℂ H V ∧
      ∀ p ∈ M, e p ∈ V → e p ∈ O → F p = H (e p)

variable {e : P → E} {𝒜 𝒜' : Set (PolydiscFamily P)} {M D D' : Set P} {f g : P → ℂ}

theorem HolomorphicAlongFamilies.mono (hf : HolomorphicAlongFamilies e 𝒜 D f) (h : D' ⊆ D) :
    HolomorphicAlongFamilies e 𝒜 D' f :=
  fun φ h𝒜 hφ hD ↦ hf φ h𝒜 hφ (hD.mono_right h)

/-- Holomorphy along the families of a class implies it along those of a smaller class. -/
theorem HolomorphicAlongFamilies.anti (hf : HolomorphicAlongFamilies e 𝒜 D f) (h : 𝒜' ⊆ 𝒜) :
    HolomorphicAlongFamilies e 𝒜' D f :=
  fun φ h𝒜 ↦ hf φ (h h𝒜)

theorem HolomorphicAlongFamilies.congr (hf : HolomorphicAlongFamilies e 𝒜 D f)
    (h : EqOn f g D) : HolomorphicAlongFamilies e 𝒜 D g :=
  fun φ h𝒜 hφ hD ↦ (hf φ h𝒜 hφ hD).congr fun _ hs ↦ (h (hD hs)).symm

theorem HolomorphicAlongFamilies.add (hf : HolomorphicAlongFamilies e 𝒜 D f)
    (hg : HolomorphicAlongFamilies e 𝒜 D g) : HolomorphicAlongFamilies e 𝒜 D (f + g) :=
  fun φ h𝒜 hφ hD ↦ (hf φ h𝒜 hφ hD).add (hg φ h𝒜 hφ hD)

theorem holomorphicAlongFamilies_const (z : ℂ) :
    HolomorphicAlongFamilies e 𝒜 D fun _ ↦ z :=
  fun _ _ _ _ ↦ differentiableOn_const z

theorem HolomorphicOnSet.mono (hf : HolomorphicOnSet e M D f) (h : D' ⊆ D) :
    HolomorphicOnSet e M D' f := by
  obtain ⟨O, hO, hDO, F, hF, hloc⟩ := hf
  exact ⟨O, hO, (image_mono h).trans hDO, F, hF.mono h, hloc⟩

/-- **A function which is holomorphic on `D` is holomorphic along the families of `D ∩ M`**, of
every class: near a point of the polydisc the composition is that of a holomorphic function on a
neighbourhood in `E` with the holomorphic map `e ∘ φ`. -/
theorem HolomorphicOnSet.holomorphicAlongFamilies (hf : HolomorphicOnSet e M D f) :
    HolomorphicAlongFamilies e 𝒜 (D ∩ M) f := by
  obtain ⟨O, hO, hDO, F, hF, hloc⟩ := hf
  rintro ⟨m, c, r, φ⟩ - hφ hD s hs
  have hopen := isOpen_polydisc c r
  have hφs : DifferentiableAt ℂ (e ∘ φ) s := hφ.differentiableAt (hopen.mem_nhds hs)
  obtain ⟨hsD, hsM⟩ := hD hs
  obtain ⟨V, hV, H, hH, hFH⟩ := hloc (φ s) hsM (hDO (mem_image_of_mem e hsD))
  have hHd : DifferentiableAt ℂ H (e (φ s)) := hH.differentiableAt hV
  have hev : (fun t ↦ H ((e ∘ φ) t)) =ᶠ[𝓝 s] f ∘ φ := by
    have hcont := hφs.continuousAt
    filter_upwards [hopen.mem_nhds hs, hcont.preimage_mem_nhds hV,
      hcont.preimage_mem_nhds (hO.mem_nhds (hDO (mem_image_of_mem e hsD)))] with t ht htV htO
    obtain ⟨htD, htM⟩ := hD ht
    exact ((hFH (φ t) htM htV htO).symm.trans (hF htD))
  exact ((hHd.comp s hφs).congr_of_eventuallyEq hev.symm).differentiableWithinAt

end General

/-! ### Holomorphy of functions of pairs -/

namespace PairOn

variable {N n : ℕ} [NeZero n] {X : Finset (Site n)} {G : GaugeGroup N}

variable (G) in
/-- **A function of the pairs on `X` holomorphic along the families of the class `𝒜` in the set
`D`** (Core, `def:pair-families` for `𝒜 = univ`; `def:derived-terms`(i)): its composition with
every holomorphic map of `𝒜` from an open polydisc to the complex manifold `(G^c)^𝖻 × (𝔤^c)^𝖻` of
the pairs with image in `D` is holomorphic. -/
def HolomorphicAlong (𝒜 : Set (PolydiscFamily (PairOn N X))) (D : Set (PairOn N X))
    (f : PairOn N X → ℂ) : Prop :=
  HolomorphicAlongFamilies toAmbient 𝒜 (D ∩ {q | q.IsComplex G}) f

variable (G) in
/-- **A function holomorphic on a set `D` of pairs on `X`** (Core, the paragraph before
`def:pair-families`): the restriction to `D` of a holomorphic function on an open subset of the
complex manifold `(G^c)^𝖻 × (𝔤^c)^𝖻` of the pairs which contains `D`. -/
def HolomorphicOn (D : Set (PairOn N X)) (f : PairOn N X → ℂ) : Prop :=
  HolomorphicOnSet toAmbient {q | q.IsComplex G} D f

variable {𝒜 𝒜' : Set (PolydiscFamily (PairOn N X))}

/-- A function holomorphic on a set of pairs is holomorphic along its families, of every
class. -/
theorem HolomorphicOn.holomorphicAlong {D : Set (PairOn N X)} {f : PairOn N X → ℂ}
    (hf : HolomorphicOn G D f) : HolomorphicAlong G 𝒜 D f :=
  HolomorphicOnSet.holomorphicAlongFamilies hf

theorem HolomorphicAlong.mono {D D' : Set (PairOn N X)} {f : PairOn N X → ℂ}
    (hf : HolomorphicAlong G 𝒜 D f) (h : D' ⊆ D) : HolomorphicAlong G 𝒜 D' f :=
  HolomorphicAlongFamilies.mono hf (inter_subset_inter_left _ h)

theorem HolomorphicAlong.anti {D : Set (PairOn N X)} {f : PairOn N X → ℂ}
    (hf : HolomorphicAlong G 𝒜 D f) (h : 𝒜' ⊆ 𝒜) : HolomorphicAlong G 𝒜' D f :=
  HolomorphicAlongFamilies.anti hf h

theorem HolomorphicOn.mono {D D' : Set (PairOn N X)} {f : PairOn N X → ℂ}
    (hf : HolomorphicOn G D f) (h : D' ⊆ D) : HolomorphicOn G D' f :=
  HolomorphicOnSet.mono hf h

end PairOn

end WilsonLoop

end CoreLean
