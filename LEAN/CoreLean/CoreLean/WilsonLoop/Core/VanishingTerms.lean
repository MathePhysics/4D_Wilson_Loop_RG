module

public import CoreLean.WilsonLoop.Core.EffectiveTerms

@[expose] public section

/-!
# Vanishing families of terms: the classes of terms are satisfiable

The classes of families of `𝐑`-terms, of boundary terms and of relic terms of the Core
(`Continuum Limit Drafts/BALABAN_CORE.tex`, `def:other-terms`(i)–(iii);
`RTermFamily.IsBounded`, `BoundaryFamily.IsBounded`, `BoundaryFamily.IsRelicTerm`) ask for
domains which are rich enough (they contain the trivial pair, are invariant under the gauge
transformations with values in `G`, and are covariant under the isometries) and lie in given
spaces of pairs.  This file gives, for each class, a family of terms which vanish identically and
satisfy every clause, under hypotheses on the spaces which the Core's spaces have: the classes
are not empty.  They witness only that: the vanishing boundary terms are defined only at the
boundary fields which vanish on `𝖲_i`, and the vanishing `𝐑`-terms only at the pure gauges, so
neither hosts the background of a step (`TermAction.BackgroundIn`).

## Main definitions

* `CoreLean.WilsonLoop.PairOn.trivialOrbit`: the orbit of the trivial pair under the gauge
  transformations with values in `G`.
* `CoreLean.WilsonLoop.RTermFamily.vanishing`: the family of vanishing `𝐑`-terms of the width `0`
  on the orbit of the trivial pair.
* `CoreLean.WilsonLoop.BoundaryFamily.vanishing`: the family of vanishing boundary terms of the
  width and the range `0` on the support of the label, defined at the pairs of the given spaces,
  the rotations with values in `G` and the boundary fields which vanish on the bonds of `𝖲_i`.

## Main statements

* `CoreLean.WilsonLoop.PairOn.translate_mem_trivialOrbit_iff`,
  `PairOn.transport_mem_trivialOrbit_iff`: the orbit of the trivial pair is covariant under the
  translations and the symmetries of the lattice.
* `CoreLean.WilsonLoop.RTermFamily.isBounded_vanishing`: the vanishing `𝐑`-terms form a family of
  the class `def:other-terms`(i) if the spaces contain the orbit of the trivial pair.
* `CoreLean.WilsonLoop.BoundaryFamily.isBounded_vanishing`,
  `BoundaryFamily.isRelicTerm_vanishing`: the vanishing boundary terms form a family of the class
  `def:other-terms`(ii), and a relic term of `def:other-terms`(iii), if the spaces are invariant
  under the gauge transformations with values in `G`, `G ⊂ G^c`, and the support of the label
  contains the domain.
-/

open Finset

open scoped Matrix.Norms.L2Operator Pointwise

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N n : ℕ} [NeZero n]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-! ### The orbit of the trivial pair -/

namespace PairOn

variable (G : GaugeGroup N) {X Y : Finset (Site n)}

/-- **The orbit of the trivial pair** under the gauge transformations with values in `G`: the
pairs `(w(b₋) w(b₊)⁻¹, 0)`. -/
def trivialOrbit : Set (PairOn N X) :=
  {q | ∃ w : Site n → GLN, (∀ x, w x ∈ G.carrier) ∧ q = trivial.gauge w}

theorem trivial_mem_trivialOrbit : (trivial : PairOn N X) ∈ trivialOrbit G :=
  ⟨1, fun _ ↦ G.carrier.one_mem, (gauge_one _).symm⟩

variable {G}

/-- The orbit of the trivial pair is invariant under the gauge transformations with values in
`G`. -/
theorem gauge_mem_trivialOrbit {q : PairOn N X} (hq : q ∈ trivialOrbit G) {u : Site n → GLN}
    (hu : ∀ x, u x ∈ G.carrier) : q.gauge u ∈ trivialOrbit G := by
  obtain ⟨w, hw, rfl⟩ := hq
  exact ⟨u * w, fun x ↦ G.carrier.mul_mem (hu x) (hw x), gauge_gauge _ _ _⟩

/-- A pair lies in the orbit of the trivial pair iff its translate does. -/
theorem translate_mem_trivialOrbit_iff {t : Site n} (hY : Y = t +ᵥ X) {q : PairOn N X} :
    q.translate t hY ∈ trivialOrbit G ↔ q ∈ trivialOrbit G := by
  constructor
  · rintro ⟨w, hw, hq⟩
    refine ⟨fun x ↦ w (t + x), fun _ ↦ hw _, translate_injective hY ?_⟩
    rw [hq, translate_gauge, translate_trivial]
    simp
  · rintro ⟨w, hw, rfl⟩
    exact ⟨fun y ↦ w (-t + y), fun _ ↦ hw _, by rw [translate_gauge, translate_trivial]⟩

/-- A pair lies in the orbit of the trivial pair iff its transport along a symmetry of the
lattice does. -/
theorem transport_mem_trivialOrbit_iff {h : LatticeSymm n} (hY : Y = X.image h.site)
    {q : PairOn N X} : q.transport h hY ∈ trivialOrbit G ↔ q ∈ trivialOrbit G := by
  constructor
  · rintro ⟨w, hw, hq⟩
    refine ⟨w ∘ h.site, fun _ ↦ hw _, transport_injective (h := h) (hY := hY) ?_⟩
    rw [hq, transport_gauge, transport_trivial]
    congr 1
    funext y
    simp [LatticeSymm.site_invSite]
  · rintro ⟨w, hw, rfl⟩
    exact ⟨w ∘ h.invSite, fun _ ↦ hw _, by rw [transport_gauge, transport_trivial]⟩

end PairOn

/-! ### Vanishing `𝐑`-terms -/

namespace RTermFamily

variable (G : GaugeGroup N) {π : CubeGrid n}

/-- **The family of vanishing `𝐑`-terms**: the width `0`, the domains the orbit of the trivial
pair, and the terms `0`. -/
def vanishing : RTermFamily N π := ⟨0, fun _ ↦ PairOn.trivialOrbit G, fun _ _ ↦ 0⟩

@[simp] theorem vanishing_width : (vanishing G : RTermFamily N π).width = 0 := rfl

@[simp]
theorem vanishing_domain (X : Finset π.Idx) :
    (vanishing G : RTermFamily N π).domain X = PairOn.trivialOrbit G := rfl

@[simp]
theorem vanishing_apply (X : Finset π.Idx)
    (q : PairOn N ((vanishing G : RTermFamily N π).sites X)) :
    (vanishing G : RTermFamily N π) X q = 0 := rfl

/-- **The vanishing `𝐑`-terms form a family of `𝐑`-terms** (Core, `def:other-terms`(i)) with
every bound `ϱ ≥ 0`, inside spaces `𝔘` which contain the orbit of the trivial pair. -/
theorem isBounded_vanishing
    {𝔘 : (X : Finset π.Idx) → Set (PairOn N ((vanishing G : RTermFamily N π).sites X))}
    (h𝔘 : ∀ X ∈ Cubes.domains π.num, PairOn.trivialOrbit G ⊆ 𝔘 X) (ρ : CubeGrid n) {ϱ : ℝ}
    (hϱ : 0 ≤ ϱ) (κ : ℝ) : (vanishing G : RTermFamily N π).IsBounded G 𝔘 ρ ϱ κ where
  width_eq := Or.inl rfl
  domain_subset := h𝔘
  gauge_mem _ _ _ hq _ hw := PairOn.gauge_mem_trivialOrbit hq hw
  trivial_mem _ _ := PairOn.trivial_mem_trivialOrbit G
  holomorphicAlong _ _ := holomorphicAlongFamilies_const 0
  gauge_invariant _ _ _ _ _ _ _ := rfl
  norm_le _ _ _ _ := by simpa using mul_nonneg hϱ (Real.exp_pos _).le
  translationCovariant X _ _ u _ q hq := by
    have h := PairOn.translate_mem_trivialOrbit_iff (G := G)
      ((vanishing G : RTermFamily N π).sites_vadd u X) (q := q)
    exact ⟨hq.elim id h.1, hq.elim h.2 id, rfl⟩
  isometryCovariant X _ h _ q _ hq := by
    have h := PairOn.transport_mem_trivialOrbit_iff (G := G)
      ((vanishing G : RTermFamily N π).sites_image h X) (q := q)
    exact ⟨hq.elim id h.1, hq.elim h.2 id, rfl⟩

end RTermFamily

/-! ### Vanishing boundary terms and relic terms -/

/-- The margin of a family with valid numbers is positive. -/
theorem BoundaryRadii.IsValid.margin_pos {ρ : BoundaryRadii} {j : ℕ} (hρ : ρ.IsValid j) :
    0 < ρ.margin := by
  rcases hρ.margin_eq with h | h <;> rw [h] <;> norm_num

/-- An element of `G` satisfies `‖Ad_g^{±1}‖ ≤ c` for every `c ≥ 1`: `Ad_g` is an isometry. -/
theorem adBound_of_mem {G : GaugeGroup N} {g : GLN} (hg : g ∈ G.carrier) {c : ℝ} (hc : 1 ≤ c) :
    AdBound g c := fun Z ↦ by
  rw [GaugeGroup.opNorm_Ad hg, GaugeGroup.opNorm_Ad (G.carrier.inv_mem hg)]
  have := norm_nonneg Z
  constructor <;> nlinarith

namespace BoundaryFamily

variable (G : GaugeGroup N) {π : CubeGrid n} {j : ℕ} {P : Type*}

/-- **The family of vanishing boundary terms** with the sets `geo` of a label, the bonds `S` and
the spaces `𝔘`: the width and the range `0`, the supports `geo.support 0 0 X`, the domains the
triples `(q, r, h)` with `q ∈ 𝔘 X`, `r` with values in `G` on the support and `h` vanishing on
the bonds of `𝖲_i` in the support, and the terms `0`; it does not depend on the fluctuation
fields nor on the pending variables. -/
def vanishing (geo : BoundaryGeometry π) (S : ℕ → Set (Fin 4 × Site n))
    (𝔘 : (X : Finset π.Idx) → Set (PairOn N (geo.support 0 0 X))) : BoundaryFamily N π j P where
  width := 0
  range := 0
  support := geo.support 0 0
  domain X _ _ := {t | t.1 ∈ 𝔘 X ∧ (∀ x ∈ geo.support 0 0 X, t.2.1 x ∈ G.carrier) ∧
    ∀ (i : Fin j) μ x, (μ, x) ∈ geo.boundaryBondsIn S (geo.support 0 0 X) (i + 1) → t.2.2 i μ x = 0}
  toFun _ _ _ _ _ _ := 0

variable {G}
variable {geo : BoundaryGeometry π} {S : ℕ → Set (Fin 4 × Site n)}
  {𝔘 : (X : Finset π.Idx) → Set (PairOn N (geo.support 0 0 X))}

@[simp]
theorem vanishing_apply (X : Finset π.Idx) (q) (F : ScaleForms N n) (p : P) (r : Site n → GLN)
    (h : Fin j → Form1 N n) : (vanishing G geo S 𝔘 : BoundaryFamily N π j P) X q F p r h = 0 :=
  rfl

theorem vanishing_pendingFree (X : Finset π.Idx) :
    (vanishing G geo S 𝔘 : BoundaryFamily N π j P).PendingFree X :=
  fun _ _ _ ↦ ⟨rfl, fun _ _ ↦ rfl⟩

theorem vanishing_isRealOnReal : (vanishing G geo S 𝔘 : BoundaryFamily N π j P).IsRealOnReal G :=
  fun _ _ _ _ _ _ ↦ Complex.zero_im

variable (G) in
/-- **The vanishing boundary terms have the shape of boundary terms** (Core,
`def:other-terms`(ii)) for every set of admissible rotations, if the spaces `𝔘` are invariant
under the gauge transformations with values in `G`, `G ⊂ G^c`, the numbers are valid, and the
support of the label for the width and the range `0` contains the domain. -/
theorem isBoundaryShape_vanishing {𝒟 : Set (Finset π.Idx)}
    (h𝔘 : ∀ X ∈ 𝒟, ∀ q ∈ 𝔘 X, ∀ u : Site n → GLN, (∀ x, u x ∈ G.carrier) → q.gauge u ∈ 𝔘 X)
    (hcomplex : G.carrier ≤ G.complexified) (Ω : ℕ → Finset (Site n)) {ρ : BoundaryRadii}
    (hρ : ρ.IsValid j) (hgeo : ∀ X ∈ 𝒟, π.unionSites X ⊆ geo.support 0 0 X)
    (adm : Set (Site n → GLN)) :
    (vanishing G geo S 𝔘 : BoundaryFamily N π j P).IsBoundaryShape G 𝒟 𝔘 Ω ρ geo S adm where
  width_eq := Or.inl rfl
  range_le := Nat.zero_le _
  radii_valid := hρ
  support_eq _ _ := rfl
  enlarge_subset_support := hgeo
  domain_subset _ _ _ _ _ ht := ht.1
  domain_admissible _ _ _ _ t ht := by
    refine ⟨fun x hx ↦ ⟨hcomplex (ht.2.1 x hx), fun i hi hij _ _ ↦ adBound_of_mem (ht.2.1 x hx) ?_⟩,
      fun i μ x hb ↦ ?_⟩
    · have := (hρ.rotation_mem i hi hij).1
      have := hρ.margin_pos
      have : (0 : ℝ) < 2⁻¹ ^ (j - i) := by positivity
      nlinarith [mul_pos (mul_pos ‹0 < ρ.margin› ‹0 < ρ.rotation i›) this]
    · rw [ht.2.2 i μ x hb, norm_zero]
      have := (hρ.field_mem (i + 1) (by omega) (by omega)).1
      have := hρ.margin_pos
      refine ⟨GaugeGroup.lie_subset_lieC G.zero_mem_lie, by positivity⟩
  gauge_mem X hX _ _ t ht u hu _ := ⟨h𝔘 X hX _ ht.1 u hu,
    fun x hx ↦ G.carrier.mul_mem (hu x) (ht.2.1 x hx),
    fun i μ x hb ↦ by simp [adForms, AdF1, Ad, ht.2.2 i μ x hb]⟩
  holomorphicAlong _ _ _ _ := holomorphicAlongFamilies_const 0
  gauge_invariant _ _ _ _ _ _ _ _ _ := rfl
  rotation_local X _ _ _ q h r r' hr := by
    refine ⟨?_, rfl⟩
    exact and_congr Iff.rfl (and_congr (forall₂_congr fun x hx ↦ by dsimp only; rw [hr x hx])
      Iff.rfl)
  boundary_local X _ _ _ q r h h' hh := by
    refine ⟨?_, rfl⟩
    exact and_congr Iff.rfl (and_congr Iff.rfl (forall_congr' fun i ↦ forall_congr' fun μ ↦
      forall_congr' fun x ↦ forall_congr' fun hb ↦ by dsimp only; rw [hh i μ x hb]))
  boundary_reach _ _ _ _ _ _ _ _ _ _ _ := rfl
  far_local _ _ _ _ _ _ _ _ _ _ _ _ _ := rfl
  scale_local _ _ _ _ _ _ := ⟨rfl, fun _ _ _ ↦ rfl⟩

variable (G) in
/-- **The vanishing boundary terms form a family of boundary terms** (Core,
`def:other-terms`(ii)) with every bound `B₀ ≥ 0`, under the hypotheses of
`isBoundaryShape_vanishing`. -/
theorem isBounded_vanishing {𝒟 : Set (Finset π.Idx)}
    (h𝔘 : ∀ X ∈ 𝒟, ∀ q ∈ 𝔘 X, ∀ u : Site n → GLN, (∀ x, u x ∈ G.carrier) → q.gauge u ∈ 𝔘 X)
    (hcomplex : G.carrier ≤ G.complexified) (Ω : ℕ → Finset (Site n)) {ρ : BoundaryRadii}
    (hρ : ρ.IsValid j) (hgeo : ∀ X ∈ 𝒟, π.unionSites X ⊆ geo.support 0 0 X)
    (adm : Set (Site n → GLN)) {B₀ : ℝ} (hB₀ : 0 ≤ B₀) (κ : ℝ) :
    (vanishing G geo S 𝔘 : BoundaryFamily N π j P).IsBounded G 𝒟 𝔘 Ω ρ geo S adm B₀ κ where
  toIsBoundaryShape := isBoundaryShape_vanishing G h𝔘 hcomplex Ω hρ hgeo adm
  norm_le _ _ _ _ _ _ := by simpa using mul_nonneg hB₀ (Real.exp_pos _).le

variable (G) in
/-- **The vanishing boundary term is a relic term** (Core, `def:other-terms`(iii)) of every
marked cube, every class of families, every `B₀ 𝒩 ≥ 0` and all anchors, under the hypotheses of
`isBoundaryShape_vanishing` at the domain `{□}` and with the margin `7/8`; it does not depend on
the pending variables, so the anchor conditions are void. -/
theorem isRelicTerm_vanishing {cube : π.Idx}
    (h𝔘 : ∀ q ∈ 𝔘 {cube}, ∀ u : Site n → GLN, (∀ x, u x ∈ G.carrier) → q.gauge u ∈ 𝔘 {cube})
    (hcomplex : G.carrier ≤ G.complexified) (Ω : ℕ → Finset (Site n)) {ρ : BoundaryRadii}
    (hρ : ρ.IsValid j) (hmargin : ρ.margin = 7 / 8)
    (hgeo : π.unionSites {cube} ⊆ geo.support 0 0 {cube})
    (𝒜 : Set (PolydiscFamily (PairOn N (geo.support 0 0 {cube}) × (Site n → GLN) ×
      (Fin j → Form1 N n))))
    {B₀ 𝒩 : ℝ} (h𝒩 : 0 ≤ B₀ * 𝒩) (anchors : Finset (Site n)) (θa : ℝ) :
    (vanishing G geo S 𝔘 : BoundaryFamily N π j P).IsRelicTerm G cube 𝔘 Ω ρ geo S 𝒜 B₀ 𝒩
      anchors θa where
  toIsBoundaryShape := isBoundaryShape_vanishing G
    (fun X hX ↦ (Set.mem_singleton_iff.1 hX) ▸ h𝔘) hcomplex Ω hρ
    (fun X hX ↦ (Set.mem_singleton_iff.1 hX) ▸ hgeo) _
  margin_eq := hmargin
  isRealAt := vanishing_isRealOnReal {cube}
  bddAbove := ⟨0, fun _ _ _ _ _ ↦ le_rfl⟩
  dist_le _ _ _ _ _ _ _ _ _ _ := by simpa using h𝒩
  anchor_rotation h := absurd (vanishing_pendingFree {cube}) h

end BoundaryFamily

end WilsonLoop

end CoreLean
