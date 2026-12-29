module

public import CoreLean.WilsonLoop.Core.RegularFields
public import CoreLean.WilsonLoop.Proof.LatticeSymmetry

/-!
# Pairs on the bonds of a set of sites

The terms of an effective action of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`) are
functions of *pairs* `(𝐔, 𝐉)`: a configuration `𝐔` with values in the complexified group `G^c`
and an independent `1`-form `𝐉` with values in `𝔤^c` in the place of its current, both on the
bonds of a set `X` of sites at scale `0` (Core, `def:current`(ii), and the paragraph before it;
`def:pair-space`; `def:pair-families`).  A density reads its terms at the pair
`(U|_X, J(U)|_X)` of the background `U` and its current on the torus (Core, `eq:regular-sum`,
`def:density`(ii), (iii)); the steps and the operations read them at complex pairs near these
(moved, twisted and derived configurations, Core `def:evaluation-pairs`).

This file sets up the pairs on the bonds of a set of fine sites, their gauge transformations,
restrictions and translations, and the predicates of having values in `G^c × 𝔤^c` (the complex
manifold of the pairs) and in `G × 𝔤` (the real pairs).  At a real spacing the current of a gauge
field with values in `G` has its values in `𝔤` (Core, the remark after `def:current`), so that its
pair is real.  The sets of pairs on which the terms are holomorphic and
bounded, and the holomorphic families of pairs, are in `Core/PairFamilies.lean` and
`Core/EffectiveTerms.lean`.

## Main definitions

* `CoreLean.WilsonLoop.PairOn N X`: a pair `(𝐔, 𝐉)` on the bonds of the set `X` of fine sites.
* `PairOn.toAmbient`: the pair as a point of the complex vector space `M_N(ℂ)^𝖻 × M_N(ℂ)^𝖻`,
  `𝖻` the positive bonds of `X`, in which the complex manifold of the pairs lies.
* `PairOn.trivial`: the trivial pair `(1, 0)`.
* `PairOn.restrict`: the restriction to the bonds of a smaller set.
* `PairOn.gauge`: the transform `(𝐔^u, Ad_u 𝐉)` by a complex gauge transformation `u`.
* `PairOn.translate`: the transport `r_* q` along the translation `r` by a vector `t`
  (Core, `def:regular-terms`(v), `def:grid-maps`(ii)).
* `PairOn.ofConfig`, `PairOn.ofCurrent`: the restriction to `X` of a pair on the torus, and the
  pair `(U|_X, J(U)|_X)` of a configuration and its current.
* `PairOn.MemComplexified G`, `PairOn.IsReal G`: values in `G^c × 𝔤^c`, resp. in `G × 𝔤`.

## Main results

* `CoreLean.WilsonLoop.PairOn.isReal_ofCurrent`: at a real spacing the pair of a gauge field
  with values in `G` is real (`CoreLean.WilsonLoop.current_mem_lie_of_isGField`: its current lies
  in `𝔤`; Core, the remark after `def:current`, by `lem:norms`(iv)).

## Implementation notes

* A pair is a pair of functions on the subtype `bondsIn X` of the positive bonds with both ends
  in `X` (`CoreLean.WilsonLoop.bondsIn`), as the gauge fields on a support
  (`CoreLean.WilsonLoop.SupportField`).  Its first entry has values in `GL(N, ℂ)`, as upstream's
  configurations (`CoreLean.Config`), and its second in `M_N(ℂ)`, as upstream's `1`-forms
  (`CoreLean.Form1`); the conditions of lying in `G^c` and `𝔤^c` are the predicate
  `PairOn.MemComplexified`, with upstream's `CoreLean.GaugeGroup.complexified` and
  `CoreLean.GaugeGroup.lieC`.
* The current is upstream's `CoreLean.current a hG`, at the spacing `a` (the fine spacing `a₀` in
  the densities, as in `CoreLean.WilsonLoop.regularFields`).
* The Core calls the representation `𝐔 = e^{i a₀ A'} U` with a gauge field `U` a *representative*
  of the pair; it is not part of the pair (the remark after `def:pair-space`), and the conditions
  of the spaces of pairs which use it are conditions on the existence of such a representation.
-/

@[expose] public section

open Finset Matrix Complex

open scoped Pointwise

noncomputable section

namespace CoreLean

variable {N n : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

namespace WilsonLoop

variable {G : GaugeGroup N} [NeZero n]

variable (N) in
/-- **A pair on the bonds of `X`** (Core, `def:current`(ii); `def:pair-space`): a configuration
`𝐔` and a `1`-form `𝐉` on the positive bonds with both ends in the set `X` of fine sites.
The pairs of the Core have `𝐔` with values in `G^c` and `𝐉` with values in `𝔤^c`
(`PairOn.MemComplexified`). -/
@[ext]
structure PairOn (X : Finset (Site n)) where
  /-- The configuration `𝐔`. -/
  U : bondsIn X → GLN
  /-- The second entry `𝐉`, in the place of the current of `𝐔`. -/
  J : bondsIn X → Mat

namespace PairOn

variable {X Y Z : Finset (Site n)}

variable (N X) in
/-- The complex vector space `M_N(ℂ)^𝖻 × M_N(ℂ)^𝖻`, `𝖻` the positive bonds of `X`, which
contains the complex manifold `(G^c)^𝖻 × (𝔤^c)^𝖻` of the pairs on the bonds of `X`. -/
abbrev Ambient := (bondsIn X → Mat) × (bondsIn X → Mat)

/-- A pair as a point of `M_N(ℂ)^𝖻 × M_N(ℂ)^𝖻`. -/
def toAmbient (q : PairOn N X) : Ambient N X := (fun b ↦ (q.U b : Mat), q.J)

@[simp]
theorem toAmbient_fst (q : PairOn N X) (b : bondsIn X) : q.toAmbient.1 b = q.U b := rfl

@[simp]
theorem toAmbient_snd (q : PairOn N X) : q.toAmbient.2 = q.J := rfl

/-- A pair is determined by its point of the ambient space. -/
theorem toAmbient_injective : Function.Injective (toAmbient : PairOn N X → Ambient N X) := by
  intro q q' h
  ext : 1
  · funext b
    exact Units.ext (congrFun (congrArg Prod.fst h) b)
  · exact congrArg Prod.snd h

/-! ### The trivial pair -/

/-- The trivial pair `(1, 0)` (Core, `def:other-terms`(i): the domain of an `𝐑`-term contains
it; `def:density`(ii), (iii): the terms are normalised by their values there). -/
def trivial : PairOn N X := ⟨1, 0⟩

@[simp] theorem trivial_U (b : bondsIn X) : (trivial : PairOn N X).U b = 1 := rfl

@[simp] theorem trivial_J (b : bondsIn X) : (trivial : PairOn N X).J b = 0 := rfl

/-! ### Restriction -/

/-- The restriction of a pair to the bonds of a smaller set (Core, `lem:restriction`). -/
def restrict (h : Y ⊆ X) (q : PairOn N X) : PairOn N Y :=
  ⟨fun b ↦ q.U ⟨b, bondsIn_mono h b.2⟩, fun b ↦ q.J ⟨b, bondsIn_mono h b.2⟩⟩

@[simp]
theorem restrict_U (h : Y ⊆ X) (q : PairOn N X) (b : bondsIn Y) :
    (q.restrict h).U b = q.U ⟨b, bondsIn_mono h b.2⟩ := rfl

@[simp]
theorem restrict_J (h : Y ⊆ X) (q : PairOn N X) (b : bondsIn Y) :
    (q.restrict h).J b = q.J ⟨b, bondsIn_mono h b.2⟩ := rfl

@[simp]
theorem restrict_self (q : PairOn N X) : q.restrict Subset.rfl = q := rfl

@[simp]
theorem restrict_restrict (hYX : Y ⊆ X) (hZY : Z ⊆ Y) (q : PairOn N X) :
    (q.restrict hYX).restrict hZY = q.restrict (hZY.trans hYX) := rfl

@[simp]
theorem restrict_trivial (h : Y ⊆ X) : (trivial : PairOn N X).restrict h = trivial := rfl

/-! ### Pairs of configurations on the torus -/

/-- The restriction to the bonds of `X` of a pair `(U, J)` on the torus. -/
def ofConfig (X : Finset (Site n)) (U : Config N n) (J : Form1 N n) : PairOn N X :=
  ⟨fun b ↦ U b.1.1 b.1.2, fun b ↦ J b.1.1 b.1.2⟩

@[simp]
theorem ofConfig_U (U : Config N n) (J : Form1 N n) (b : bondsIn X) :
    (ofConfig X U J).U b = U b.1.1 b.1.2 := rfl

@[simp]
theorem ofConfig_J (U : Config N n) (J : Form1 N n) (b : bondsIn X) :
    (ofConfig X U J).J b = J b.1.1 b.1.2 := rfl

@[simp]
theorem restrict_ofConfig (h : Y ⊆ X) (U : Config N n) (J : Form1 N n) :
    (ofConfig X U J).restrict h = ofConfig Y U J := rfl

/-- The trivial pair is the restriction of the trivial configuration with the current `0`. -/
theorem ofConfig_one_zero : ofConfig X (1 : Config N n) 0 = trivial := rfl

/-- **The pair `(U|_X, J(U)|_X)` of a configuration** (Core, `eq:regular-sum`,
`def:density`(ii), (iii)): the restriction to the bonds of `X` of `U` and of its current
`J(U) = D^*_U F(U)` on the torus (upstream's `CoreLean.current`, at the spacing `a`).  At a bond of
`X` which is not interior the current depends on `U` outside `X` (the remark after
`def:regular-terms`). -/
def ofCurrent (a : ℂ) (hG : G.LieInput) (X : Finset (Site n)) (U : Config N n) : PairOn N X :=
  ofConfig X U (current a hG U)

@[simp]
theorem restrict_ofCurrent (a : ℂ) (hG : G.LieInput) (h : Y ⊆ X) (U : Config N n) :
    (ofCurrent a hG X U).restrict h = ofCurrent a hG Y U := rfl

/-- The pair of the trivial configuration with its current is the trivial pair
(`CoreLean.WilsonLoop.current_one`). -/
@[simp]
theorem ofCurrent_one (a : ℂ) (hG : G.LieInput) :
    ofCurrent a hG X (1 : Config N n) = trivial := by
  rw [ofCurrent, current_one]
  rfl

/-! ### Gauge transformations -/

/-- **The transform of a pair by a complex gauge transformation** `u` of the sites:
`𝐔^u(b) = u(b₋) 𝐔(b) u(b₊)⁻¹` and `(Ad_u 𝐉)(b) = Ad_{u(b₋)} 𝐉(b)` (Core, `def:current`(ii);
`def:evaluation-pairs`(v); `def:regular-terms`(ii) for `u` with values in `G`;
`def:other-terms`(i) for complex `u`).  The values of `u` at sites off `X` do not enter. -/
def gauge (u : Site n → GLN) (q : PairOn N X) : PairOn N X :=
  ⟨fun b ↦ u b.1.2 * q.U b * (u (b.1.2 + unit n b.1.1))⁻¹, fun b ↦ Ad (u b.1.2) (q.J b)⟩

@[simp]
theorem gauge_U (u : Site n → GLN) (q : PairOn N X) (b : bondsIn X) :
    (q.gauge u).U b = u b.1.2 * q.U b * (u (b.1.2 + unit n b.1.1))⁻¹ := rfl

@[simp]
theorem gauge_J (u : Site n → GLN) (q : PairOn N X) (b : bondsIn X) :
    (q.gauge u).J b = Ad (u b.1.2) (q.J b) := rfl

/-- The transform by the trivial gauge transformation is the identity. -/
@[simp]
theorem gauge_one (q : PairOn N X) : q.gauge 1 = q := by
  ext b : 2
  · simp
  · simp

/-- Gauge transformations compose: `(q^u)^v = q^{vu}`. -/
theorem gauge_gauge (u v : Site n → GLN) (q : PairOn N X) :
    (q.gauge u).gauge v = q.gauge (v * u) := by
  ext b : 2
  · simp only [gauge_U, Pi.mul_apply, _root_.mul_inv_rev]
    group
  · simp [Ad_mul]

/-- The gauge transformations commute with the restrictions. -/
theorem restrict_gauge (h : Y ⊆ X) (u : Site n → GLN) (q : PairOn N X) :
    (q.gauge u).restrict h = (q.restrict h).gauge u := rfl

/-- The pair of a gauge transform of a configuration with the transformed form is the transform
of the pair. -/
theorem ofConfig_gauge (U : Config N n) (J : Form1 N n) (u : Site n → GLN) :
    ofConfig X (U.gauge u) (AdF1 u J) = (ofConfig X U J).gauge u := rfl

/-- **The pair of a gauge transform of a configuration is the transform of its pair**, for a
complex gauge transformation with values in `G^c` (Core, `eq:current-covariance`, through
`CoreLean.current_gauge`). -/
theorem ofCurrent_gauge (a : ℂ) (hG : G.LieInput) (U : Config N n) {u : Site n → GLN}
    (hu : ∀ x, u x ∈ G.complexified) :
    ofCurrent a hG X (U.gauge u) = (ofCurrent a hG X U).gauge u := by
  rw [ofCurrent, current_gauge a hG U hu, ofConfig_gauge, ofCurrent]

/-! ### Complex and real pairs -/

variable (G) in
/-- The pair has its values in the complex manifold `(G^c)^𝖻 × (𝔤^c)^𝖻` of the pairs on the bonds
of `X` (Core, `def:pair-space`: `𝐔 = e^{i a₀ A'} U` with `A'` in `𝔤^c`; the paragraph before
`def:pair-families`). -/
def MemComplexified (q : PairOn N X) : Prop := ∀ b, q.U b ∈ G.complexified ∧ q.J b ∈ G.lieC

variable (G) in
/-- The pair has its values in `G × 𝔤`: the pairs at which the terms are real (Core,
`def:regular-terms`(vi), `def:other-terms`(i), (iii): "the pairs with values in `G` and `𝔤`"). -/
def IsReal (q : PairOn N X) : Prop := ∀ b, q.U b ∈ G.carrier ∧ q.J b ∈ G.lie

/-- The trivial pair is complex. -/
theorem trivial_memComplexified : (trivial : PairOn N X).MemComplexified G :=
  fun _ ↦ ⟨G.complexified.one_mem, GaugeGroup.lie_subset_lieC G.zero_mem_lie⟩

/-- The trivial pair is real. -/
theorem trivial_isReal : (trivial : PairOn N X).IsReal G :=
  fun _ ↦ ⟨G.carrier.one_mem, G.zero_mem_lie⟩

/-- The restriction of a complex pair is complex. -/
theorem MemComplexified.restrict {q : PairOn N X} (hq : q.MemComplexified G) (h : Y ⊆ X) :
    (q.restrict h).MemComplexified G :=
  fun _ ↦ hq _

/-- The restriction of a real pair is real. -/
theorem IsReal.restrict {q : PairOn N X} (hq : q.IsReal G) (h : Y ⊆ X) :
    (q.restrict h).IsReal G :=
  fun _ ↦ hq _

/-- The complex gauge transformations with values in `G^c` preserve the complex pairs. -/
theorem MemComplexified.gauge (hG : G.LieInput) {q : PairOn N X} (hq : q.MemComplexified G)
    {u : Site n → GLN} (hu : ∀ x, u x ∈ G.complexified) : (q.gauge u).MemComplexified G :=
  fun b ↦ ⟨G.complexified.mul_mem (G.complexified.mul_mem (hu _) (hq b).1)
      (G.complexified.inv_mem (hu _)), GaugeGroup.Ad_mem_lieC hG (hu _) (hq b).2⟩

/-- The gauge transformations with values in `G` preserve the real pairs. -/
theorem IsReal.gauge {q : PairOn N X} (hq : q.IsReal G) {u : Site n → GLN}
    (hu : ∀ x, u x ∈ G.carrier) : (q.gauge u).IsReal G :=
  fun b ↦ ⟨G.carrier.mul_mem (G.carrier.mul_mem (hu _) (hq b).1) (G.carrier.inv_mem (hu _)),
    GaugeGroup.Ad_mem_lie (hu _) (hq b).2⟩

/-- **The pair of a gauge field with values in `G` is real**, at a real spacing
(`CoreLean.WilsonLoop.current_mem_lie_of_isGField`). -/
theorem isReal_ofCurrent {a : ℂ} (hG : G.LieInput) (ha : a.im = 0) {U : Config N n}
    (hU : LatticeKappa.IsGField G U) : (ofCurrent a hG X U).IsReal G :=
  fun _ ↦ ⟨hU _ _, current_mem_lie_of_isGField hG ha hU _ _⟩

/-! ### Translations -/

/-- The bond of `X` of which a bond of `Y = t +ᵥ X` is the translate by `t`. -/
def untranslateBond (t : Site n) (hY : Y = t +ᵥ X) (b : bondsIn Y) : bondsIn X :=
  ⟨(b.1.1, -t + b.1.2), mem_bondsIn_vadd.1 (hY ▸ b.2)⟩

/-- **The transport of a pair along a translation** (Core, `def:regular-terms`(v): "for a pair
`q` on a set `X` let `r_* q` be the pair on `rX` whose value at the image of a bond is the value of
`q` at the bond"; `def:grid-maps`(ii)): the pair on `Y = t +ᵥ X` whose value at `b + t` is that of
`q` at `b`.  The translation is that of the lattice, `LatticeSymm.translation t`
(`LatticeSymm.image_translation_site`).  The target `Y` is given with the equation `Y = t +ᵥ X`,
so that the transport lands in the pairs of a set which is a translate only up to a proof, such
as the union of the cubes of a translated domain (`CubeGrid.unionSites_vadd`). -/
def translate (t : Site n) (hY : Y = t +ᵥ X) (q : PairOn N X) : PairOn N Y :=
  ⟨fun b ↦ q.U (untranslateBond t hY b), fun b ↦ q.J (untranslateBond t hY b)⟩

variable {t : Site n} {hY : Y = t +ᵥ X}

@[simp]
theorem translate_U (q : PairOn N X) (b : bondsIn Y) :
    (q.translate t hY).U b = q.U ⟨(b.1.1, -t + b.1.2), mem_bondsIn_vadd.1 (hY ▸ b.2)⟩ := rfl

@[simp]
theorem translate_J (q : PairOn N X) (b : bondsIn Y) :
    (q.translate t hY).J b = q.J ⟨(b.1.1, -t + b.1.2), mem_bondsIn_vadd.1 (hY ▸ b.2)⟩ := rfl

@[simp]
theorem translate_trivial : (trivial : PairOn N X).translate t hY = trivial := rfl

/-- The translation by `0` is the identity. -/
@[simp]
theorem translate_zero (q : PairOn N X) : q.translate 0 (zero_vadd _ _).symm = q := by
  ext b : 2 <;> simp

/-- The composition of two translations is the translation by the sum. -/
theorem translate_translate {Z : Finset (Site n)} {s : Site n} (hZ : Z = s +ᵥ Y)
    (q : PairOn N X) :
    (q.translate t hY).translate s hZ = q.translate (s + t) (by rw [hZ, hY, add_vadd]) := by
  ext b : 2 <;> simp [neg_add_rev, add_assoc]

/-- The translate of the pair of a configuration is the pair of the translated configuration. -/
theorem translate_ofConfig (U : Config N n) (J : Form1 N n) :
    (ofConfig X U J).translate t hY =
      ofConfig Y (fun μ y ↦ U μ (-t + y)) (fun μ y ↦ J μ (-t + y)) := rfl

/-- The translation commutes with the restrictions. -/
theorem restrict_translate {X' Y' : Finset (Site n)} (h : X' ⊆ X) (hY' : Y' = t +ᵥ X')
    (h' : Y' ⊆ Y) (q : PairOn N X) :
    (q.translate t hY).restrict h' = (q.restrict h).translate t hY' := rfl

/-- The translation commutes with the gauge transformations, the transformation being translated
as well. -/
theorem translate_gauge (u : Site n → GLN) (q : PairOn N X) :
    (q.gauge u).translate t hY = (q.translate t hY).gauge fun y ↦ u (-t + y) := by
  ext b : 2
  · simp [add_assoc]
  · simp

/-- The translate of a complex pair is complex. -/
theorem MemComplexified.translate {q : PairOn N X} (hq : q.MemComplexified G) :
    (q.translate t hY).MemComplexified G :=
  fun _ ↦ hq _

/-- The translate of a real pair is real. -/
theorem IsReal.translate {q : PairOn N X} (hq : q.IsReal G) : (q.translate t hY).IsReal G :=
  fun _ ↦ hq _

end PairOn

end WilsonLoop

end CoreLean
