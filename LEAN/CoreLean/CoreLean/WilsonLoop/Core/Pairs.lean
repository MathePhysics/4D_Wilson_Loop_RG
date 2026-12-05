import CoreLean.WilsonLoop.Core.RegularFields
import CoreLean.WilsonLoop.Proof.LatticeSymmetry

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
manifold of the pairs) and in `G × 𝔤` (the real pairs).  At a real spacing the curvature and the
current of a gauge field with values in `G` have their values in `𝔤` (Core, the remark after
`def:current`), so that its pair is real.  The sets of pairs on which the terms are holomorphic and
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
* `PairOn.IsComplex G`, `PairOn.IsReal G`: values in `G^c × 𝔤^c`, resp. in `G × 𝔤`.

## Main results

* `CoreLean.GaugeGroup.mem_lie_iff`: `𝔤` is the set of the Hermitian matrices of `𝔤^c`.
* `CoreLean.curv_mem_lie_of_isGField`, `CoreLean.current_mem_lie_of_isGField`: at a real spacing
  the curvature and the current of a gauge field with values in `G` lie in `𝔤` (Core, the remark
  after `def:current`, by `lem:norms`(iv)).
* `CoreLean.WilsonLoop.PairOn.isReal_ofCurrent`: the pair of such a gauge field is real.

## Implementation notes

* A pair is a pair of functions on the subtype `bondsIn X` of the positive bonds with both ends
  in `X` (`CoreLean.WilsonLoop.bondsIn`), as the gauge fields on a support
  (`CoreLean.WilsonLoop.SupportField`).  Its first entry has values in `GL(N, ℂ)`, as upstream's
  configurations (`CoreLean.Config`), and its second in `M_N(ℂ)`, as upstream's `1`-forms
  (`CoreLean.Form1`); the conditions of lying in `G^c` and `𝔤^c` are the predicate
  `PairOn.IsComplex`, with upstream's `CoreLean.GaugeGroup.complexified` and
  `CoreLean.GaugeGroup.lieC`.
* The current is upstream's `CoreLean.current a hG`, at the spacing `a` (the fine spacing `a₀` in
  the densities, as in `CoreLean.WilsonLoop.regularFields`).
* The Core calls the representation `𝐔 = e^{i a₀ A'} U` with a gauge field `U` a *representative*
  of the pair; it is not part of the pair (the remark after `def:pair-space`), and the conditions
  of the spaces of pairs which use it are conditions on the existence of such a representation.
-/

open Finset Matrix Complex

open scoped Pointwise

noncomputable section

namespace CoreLean

variable {N n : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-! ### The curvature and the current of a gauge field with values in `G` -/

namespace GaugeGroup

variable {G : GaugeGroup N}

/-- **`𝔤` is the set of the Hermitian matrices of `𝔤^c`** (Core, `def:group`(i): `𝔤^c = 𝔤 ⊕ i𝔤`
with `𝔤` Hermitian and `i𝔤` anti-Hermitian). -/
theorem mem_lie_iff {X : Mat} : X ∈ G.lie ↔ X ∈ G.lieC ∧ Xᴴ = X := by
  refine ⟨fun hX ↦ ⟨lie_subset_lieC hX, hX.1⟩, fun ⟨hX, hXh⟩ ↦ ?_⟩
  obtain ⟨A, hA, B, hB, rfl⟩ := hX
  rw [conjTranspose_add, conjTranspose_smul, hA.1, hB.1, add_right_inj, star_def, conj_I,
    neg_smul, neg_eq_iff_add_eq_zero, ← add_smul, ← two_mul] at hXh
  rw [(smul_eq_zero.1 hXh).resolve_left (by simp), smul_zero, add_zero]
  exact hA

/-- The orthogonal projection onto `𝔤^c` maps the Hermitian matrices into `𝔤` (Core,
`lem:norms`(iv): `π(X^*) = (πX)^*`). -/
theorem piProj_mem_lie (hG : G.LieInput) {X : Mat} (hX : Xᴴ = X) : piProj hG X ∈ G.lie := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · rw [show piProj hG X = 0 from Matrix.ext fun i ↦ i.elim0]
    exact G.zero_mem_lie
  · have : NeZero N := ⟨hN.ne'⟩
    exact mem_lie_iff.2 ⟨proj_mem hG X, by rw [← proj_conjTranspose, hX]⟩

/-- `𝔤` is closed under finite sums. -/
theorem LieInput.sum_mem (hG : G.LieInput) {ι : Type*} (s : Finset ι) {f : ι → Mat}
    (hf : ∀ i ∈ s, f i ∈ G.lie) : ∑ i ∈ s, f i ∈ G.lie :=
  Finset.sum_induction f (· ∈ G.lie) (fun a b ha hb ↦ hG.add_mem a ha b hb) G.zero_mem_lie hf

theorem LieInput.sub_mem (hG : G.LieInput) {A B : Mat} (hA : A ∈ G.lie) (hB : B ∈ G.lie) :
    A - B ∈ G.lie := by
  rw [sub_eq_add_neg]
  exact hG.add_mem _ hA _ (G.neg_mem_lie hB)

end GaugeGroup

/-- `Im W = (W − W⁻¹)/2i` is Hermitian for a unitary matrix `W`. -/
theorem imW_conjTranspose {W : GLN} (hW : (W : Mat) ∈ unitaryGroup (Fin N) ℂ) :
    (imW W)ᴴ = imW W := by
  have hinv : ((W⁻¹ : GLN) : Mat) = star (W : Mat) := by
    calc ((W⁻¹ : GLN) : Mat) = ((W⁻¹ : GLN) : Mat) * ((W : Mat) * star (W : Mat)) := by
          rw [mem_unitaryGroup_iff.1 hW, mul_one]
      _ = star (W : Mat) := by rw [← mul_assoc, Units.inv_mul, one_mul]
  have e : star (1 / (2 * I) : ℂ) = -(1 / (2 * I)) := by
    simp only [one_div, star_inv₀, star_mul', star_def, conj_I, map_ofNat]
    ring
  rw [imW, hinv, star_eq_conjTranspose, conjTranspose_smul, conjTranspose_sub,
    conjTranspose_conjTranspose, e, neg_smul, ← smul_neg, neg_sub]

variable {G : GaugeGroup N}

/-- A configuration with values in `G` is a gauge field (`G ⊂ U(N)`). -/
theorem LatticeKappa.IsGField.isGaugeField {U : Config N n} (hU : LatticeKappa.IsGField G U) :
    U.IsGaugeField :=
  fun μ x ↦ G.unitary _ (hU μ x)

variable [NeZero n]

/-- **At a real spacing the curvature of a gauge field with values in `G` lies in `𝔤`** (Core,
the remark after `def:current`: "its values lie in `𝔤^c`, and in `𝔤` if `𝐔` is a gauge field, by
Lemma `lem:norms`(iv)"). -/
theorem curv_mem_lie_of_isGField (hG : G.LieInput) {a : ℂ} (ha : a.im = 0) {U : Config N n}
    (hU : LatticeKappa.IsGField G U) (μ ν : Fin 4) (x : Site n) :
    curv a hG U μ ν x ∈ G.lie := by
  have hreal : (a ^ 2)⁻¹ = (((a.re ^ 2)⁻¹ : ℝ) : ℂ) := by
    rw [show a = (a.re : ℂ) from Complex.ext rfl (by simp [ha])]
    push_cast
    simp
  rw [curv, hreal]
  exact G.smul_mem_lie (GaugeGroup.piProj_mem_lie hG
    (imW_conjTranspose (plaq_mem_unitary hU.isGaugeField μ ν x))) _

/-- **At a real spacing the current of a gauge field with values in `G` lies in `𝔤`** (Core,
the remark after `def:current`; `lem:norms`(iv)): the backward differences of the curvature are
formed with `Ad` of the values of the field and with the real number `a⁻¹`. -/
theorem current_mem_lie_of_isGField (hG : G.LieInput) {a : ℂ} (ha : a.im = 0) {U : Config N n}
    (hU : LatticeKappa.IsGField G U) (μ : Fin 4) (x : Site n) :
    current a hG U μ x ∈ G.lie := by
  have hreal : a⁻¹ = ((a.re⁻¹ : ℝ) : ℂ) := by
    rw [show a = (a.re : ℂ) from Complex.ext rfl (by simp [ha])]
    simp
  refine hG.sum_mem _ fun ν _ ↦ ?_
  split_ifs
  · rw [Dbw, hreal]
    exact G.smul_mem_lie (hG.sub_mem (GaugeGroup.Ad_mem_lie (hU.val_mem _)
      (curv_mem_lie_of_isGField hG ha hU _ _ _)) (curv_mem_lie_of_isGField hG ha hU _ _ _)) _
  · exact G.zero_mem_lie

namespace WilsonLoop

/-- The bonds of a translate of a set are the translates of its bonds. -/
theorem mem_bondsIn_vadd {X : Finset (Site n)} {t : Site n} {b : Fin 4 × Site n} :
    b ∈ bondsIn (t +ᵥ X) ↔ (b.1, -t + b.2) ∈ bondsIn X := by
  simp only [mem_bondsIn, ← Finset.neg_vadd_mem_iff, vadd_eq_add, add_assoc]

variable (N) in
/-- **A pair on the bonds of `X`** (Core, `def:current`(ii); `def:pair-space`): a configuration
`𝐔` and a `1`-form `𝐉` on the positive bonds with both ends in the set `X` of fine sites.
The pairs of the Core have `𝐔` with values in `G^c` and `𝐉` with values in `𝔤^c`
(`PairOn.IsComplex`). -/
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

@[simp]
theorem gauge_one (q : PairOn N X) : q.gauge 1 = q := by
  ext b : 2
  · simp
  · simp

theorem gauge_gauge (u v : Site n → GLN) (q : PairOn N X) :
    (q.gauge u).gauge v = q.gauge (v * u) := by
  ext b : 2
  · simp only [gauge_U, Pi.mul_apply, _root_.mul_inv_rev]
    group
  · simp [Ad_mul]

theorem restrict_gauge (h : Y ⊆ X) (u : Site n → GLN) (q : PairOn N X) :
    (q.gauge u).restrict h = (q.restrict h).gauge u := rfl

/-- The pair of a gauge transform of a configuration with the transformed form is the transform
of the pair. -/
theorem ofConfig_gauge (U : Config N n) (J : Form1 N n) (u : Site n → GLN) :
    ofConfig X (U.gauge u) (AdF1 u J) = (ofConfig X U J).gauge u := rfl

/-! ### Complex and real pairs -/

variable (G) in
/-- The pair has its values in the complex manifold `(G^c)^𝖻 × (𝔤^c)^𝖻` of the pairs on the bonds
of `X` (Core, `def:pair-space`: `𝐔 = e^{i a₀ A'} U` with `A'` in `𝔤^c`; the paragraph before
`def:pair-families`). -/
def IsComplex (q : PairOn N X) : Prop := ∀ b, q.U b ∈ G.complexified ∧ q.J b ∈ G.lieC

variable (G) in
/-- The pair has its values in `G × 𝔤`: the pairs at which the terms are real (Core,
`def:regular-terms`(vi), `def:other-terms`(i), (iii): "the pairs with values in `G` and `𝔤`"). -/
def IsReal (q : PairOn N X) : Prop := ∀ b, q.U b ∈ G.carrier ∧ q.J b ∈ G.lie

theorem trivial_isComplex : (trivial : PairOn N X).IsComplex G :=
  fun _ ↦ ⟨G.complexified.one_mem, GaugeGroup.lie_subset_lieC G.zero_mem_lie⟩

theorem trivial_isReal : (trivial : PairOn N X).IsReal G :=
  fun _ ↦ ⟨G.carrier.one_mem, G.zero_mem_lie⟩

theorem IsComplex.restrict {q : PairOn N X} (hq : q.IsComplex G) (h : Y ⊆ X) :
    (q.restrict h).IsComplex G :=
  fun _ ↦ hq _

theorem IsReal.restrict {q : PairOn N X} (hq : q.IsReal G) (h : Y ⊆ X) :
    (q.restrict h).IsReal G :=
  fun _ ↦ hq _

/-- The complex gauge transformations with values in `G^c` preserve the complex pairs. -/
theorem IsComplex.gauge (hG : G.LieInput) {q : PairOn N X} (hq : q.IsComplex G)
    {u : Site n → GLN} (hu : ∀ x, u x ∈ G.complexified) : (q.gauge u).IsComplex G :=
  fun b ↦ ⟨G.complexified.mul_mem (G.complexified.mul_mem (hu _) (hq b).1)
      (G.complexified.inv_mem (hu _)), GaugeGroup.Ad_mem_lieC hG (hu _) (hq b).2⟩

/-- The gauge transformations with values in `G` preserve the real pairs. -/
theorem IsReal.gauge {q : PairOn N X} (hq : q.IsReal G) {u : Site n → GLN}
    (hu : ∀ x, u x ∈ G.carrier) : (q.gauge u).IsReal G :=
  fun b ↦ ⟨G.carrier.mul_mem (G.carrier.mul_mem (hu _) (hq b).1) (G.carrier.inv_mem (hu _)),
    GaugeGroup.Ad_mem_lie (hu _) (hq b).2⟩

/-- **The pair of a gauge field with values in `G` is real**, at a real spacing
(`CoreLean.current_mem_lie_of_isGField`). -/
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

/-- The translation commutes with the gauge transformations, the transformation being translated
as well. -/
theorem translate_gauge (u : Site n → GLN) (q : PairOn N X) :
    (q.gauge u).translate t hY = (q.translate t hY).gauge fun y ↦ u (-t + y) := by
  ext b : 2
  · simp [add_assoc]
  · simp

theorem IsComplex.translate {q : PairOn N X} (hq : q.IsComplex G) :
    (q.translate t hY).IsComplex G :=
  fun _ ↦ hq _

theorem IsReal.translate {q : PairOn N X} (hq : q.IsReal G) : (q.translate t hY).IsReal G :=
  fun _ ↦ hq _

end PairOn

end WilsonLoop

end CoreLean
