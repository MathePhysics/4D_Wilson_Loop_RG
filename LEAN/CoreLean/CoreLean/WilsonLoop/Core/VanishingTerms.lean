module

public import CoreLean.WilsonLoop.Core.EffectiveTerms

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
* `CoreLean.WilsonLoop.PairOn.trivialClass`: the pairs which agree with a pair of this orbit up to the
  second entry at the bonds which are not interior.
* `CoreLean.WilsonLoop.RTermFamily.vanishing`: the family of vanishing `𝐑`-terms of the width `0`
  on this class.
* `CoreLean.WilsonLoop.BoundaryFamily.vanishing`: the family of vanishing boundary terms of the
  width and the range `0` on the support of the label, defined at the pairs of the given spaces,
  the rotations with values in `G` and the boundary fields which vanish on the bonds of `𝖲_i`.

## Main statements

* `CoreLean.WilsonLoop.PairOn.translate_mem_trivialOrbit_iff`,
  `PairOn.transport_mem_trivialOrbit_iff`: the orbit of the trivial pair is covariant under the
  translations and the symmetries of the lattice.
* `CoreLean.WilsonLoop.RTermFamily.isBounded_vanishing`: the vanishing `𝐑`-terms form a family of
  the class `def:other-terms`(i) if the spaces contain `PairOn.trivialClass`.
* `CoreLean.WilsonLoop.BoundaryFamily.isBounded_vanishing`,
  `BoundaryFamily.isRelicTerm_vanishing`: the vanishing boundary terms form a family of the class
  `def:other-terms`(ii), and a relic term of `def:other-terms`(iii), if the spaces are invariant
  under the gauge transformations with values in `G`, `G ⊂ G^c`, and the support of the label
  contains the domain.
-/

@[expose] public section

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

/-- **The pairs which agree with a pair of the orbit** of the trivial pair up to the second entry at the bonds which are not
interior. -/
def trivialClass : Set (PairOn N X) := {q | ∃ q₀ ∈ trivialOrbit G, q.EqInner q₀}

theorem trivialOrbit_subset_trivialClass : trivialOrbit G ⊆ (trivialClass G : Set (PairOn N X)) :=
  fun q hq ↦ ⟨q, hq, rfl, fun _ _ ↦ rfl⟩

variable {G}

theorem EqInner.symm {q q' : PairOn N X} (h : q.EqInner q') : q'.EqInner q := ⟨h.1.symm, fun b hb ↦ (h.2 b hb).symm⟩

theorem EqInner.trans {q q' q'' : PairOn N X} (h : q.EqInner q') (h' : q'.EqInner q'') : q.EqInner q'' :=
  ⟨h.1.trans h'.1, fun b hb ↦ (h.2 b hb).trans (h'.2 b hb)⟩

theorem EqInner.gauge {q q' : PairOn N X} (h : q.EqInner q') (u : Site n → GLN) : (q.gauge u).EqInner (q'.gauge u) :=
  ⟨by funext b; rw [gauge_U, gauge_U, h.1], fun b hb ↦ by rw [gauge_J, gauge_J, h.2 b hb]⟩

theorem mem_trivialClass_congr {q q' : PairOn N X} (h : q.EqInner q') : q ∈ trivialClass G ↔ q' ∈ trivialClass G :=
  ⟨fun ⟨q₀, h0, h1⟩ ↦ ⟨q₀, h0, h.symm.trans h1⟩, fun ⟨q₀, h0, h1⟩ ↦ ⟨q₀, h0, h.trans h1⟩⟩

/-- The interior bonds of a translated set. -/
theorem vadd_mem_innerBondsIn_iff {t : Site n} {μ : Fin 4} {x : Site n} : (μ, t + x) ∈ innerBondsIn (t +ᵥ X) ↔ (μ, x) ∈ innerBondsIn X := by
  have h : ∀ z : Site n, t + z ∈ t +ᵥ X ↔ z ∈ X := fun z ↦ Finset.vadd_mem_vadd_finset_iff t
  have e1 : ∀ y a : Site n, t + y + a = t + (y + a) := fun y a ↦ add_assoc _ _ _
  have e2 : ∀ y a : Site n, t + y - a = t + (y - a) := fun y a ↦ add_sub_assoc _ _ _
  simp only [mem_innerBondsIn, plaqCorners_subset_iff, e1, e2, h]

/-- The interior bonds of the image under a symmetry which does not reverse directions. -/
theorem site_mem_innerBondsIn_iff {h : LatticeSymm n} (hs : ∀ μ, h.sign μ = true) {μ : Fin 4} {x : Site n} :
    (h.perm μ, h.site x) ∈ innerBondsIn (X.image h.site) ↔ (μ, x) ∈ innerBondsIn X := by
  have e1 : ∀ (y : Site n) ν, h.site y + unit n (h.perm ν) = h.site (y + unit n ν) := fun y ν ↦ by
    simp [LatticeSymm.site_add_unit, LatticeSymm.eps, hs]
  have e2 : ∀ (y : Site n) ν, h.site y - unit n (h.perm ν) = h.site (y - unit n ν) := fun y ν ↦ by
    simp [LatticeSymm.site_sub_unit, LatticeSymm.eps, hs]
  rw [mem_innerBondsIn, mem_innerBondsIn, ← h.perm.forall_congr_right]
  simp only [plaqCorners_subset_iff, e1, e2, LatticeSymm.site_mem_image_site, ne_eq, EmbeddingLike.apply_eq_iff_eq]

theorem EqInner.translate {t : Site n} {hY : Y = t +ᵥ X} {q q' : PairOn N X} (h : q.EqInner q') :
    (q.translate t hY).EqInner (q'.translate t hY) := by
  refine ⟨funext fun b ↦ by rw [translate_U, translate_U, h.1], fun b hb ↦ ?_⟩
  rw [translate_J, translate_J]
  refine h.2 _ (vadd_mem_innerBondsIn_iff (t := t).1 ?_)
  subst hY
  simpa using hb

theorem EqInner.transport {h : LatticeSymm n} {hY : Y = X.image h.site} (hs : ∀ μ, h.sign μ = true) {q q' : PairOn N X}
    (hq : q.EqInner q') : (q.transport h hY).EqInner (q'.transport h hY) := by
  refine ⟨funext fun b ↦ by rw [transport_U, transport_U, hq.1], fun b hb ↦ ?_⟩
  rw [transport_J, transport_J, if_pos (hs _), if_pos (hs _)]
  subst hY
  have h1 : (preBondIn h rfl b).1 = (h.perm.symm b.1.1, h.invSite b.1.2) := if_pos (hs _)
  have h2 := (site_mem_innerBondsIn_iff (X := X) hs (μ := h.perm.symm b.1.1) (x := h.invSite b.1.2)).1 (by
    rw [Equiv.apply_symm_apply, LatticeSymm.site_invSite]; exact hb)
  exact hq.2 _ (h1.symm ▸ h2)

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

theorem gauge_mem_trivialClass {q : PairOn N X} (hq : q ∈ trivialClass G) {u : Site n → GLN} (hu : ∀ x, u x ∈ G.carrier) :
    q.gauge u ∈ trivialClass G := by
  obtain ⟨q₀, h0, h1⟩ := hq
  exact ⟨_, gauge_mem_trivialOrbit h0 hu, h1.gauge u⟩

/-- The class of the trivial pair is carried by the translations. -/
theorem translate_mem_trivialClass_iff {t : Site n} (hY : Y = t +ᵥ X) {q : PairOn N X} :
    q.translate t hY ∈ trivialClass G ↔ q ∈ trivialClass G := by
  constructor
  · rintro ⟨q₀, h0, h1⟩
    have hX : X = -t +ᵥ Y := by rw [hY, neg_vadd_vadd]
    have e : (q.translate t hY).translate (-t) hX = q := by
      rw [translate_translate]; ext b : 2 <;> simp
    exact ⟨_, (translate_mem_trivialOrbit_iff hX).2 h0, e ▸ h1.translate⟩
  · rintro ⟨q₀, h0, h1⟩
    exact ⟨_, (translate_mem_trivialOrbit_iff hY).2 h0, h1.translate⟩

/-- The class of the trivial pair is carried by the symmetries which do not reverse directions. -/
theorem transport_mem_trivialClass_iff {h : LatticeSymm n} (hs : ∀ μ, h.sign μ = true) (hY : Y = X.image h.site) {q : PairOn N X} :
    q.transport h hY ∈ trivialClass G ↔ q ∈ trivialClass G := by
  constructor
  · rintro ⟨q₀, ⟨w, hw, rfl⟩, h1⟩
    have e : trivial.gauge w = (trivial.gauge (w ∘ h.site) : PairOn N X).transport h hY := by
      rw [transport_gauge, transport_trivial]
      congr 1
      funext y
      simp [LatticeSymm.site_invSite]
    rw [e] at h1
    refine ⟨_, ⟨w ∘ h.site, fun _ ↦ hw _, rfl⟩, funext fun b ↦ ?_, fun b hb ↦ ?_⟩
    · have h2 := congrFun h1.1 (imageBondIn h hY b)
      rwa [transport_U, transport_U, if_pos (hs _), if_pos (hs _), preBondIn_imageBondIn] at h2
    · have h2 := h1.2 (imageBondIn h hY b) (by
        have h3 : (imageBondIn h hY b).1 = (h.perm b.1.1, h.site b.1.2) := if_pos (hs _)
        rw [h3, hY]
        exact (site_mem_innerBondsIn_iff hs).2 hb)
      rwa [transport_J, transport_J, if_pos (hs _), if_pos (hs _), preBondIn_imageBondIn] at h2
  · rintro ⟨q₀, h0, h1⟩
    exact ⟨_, (transport_mem_trivialOrbit_iff hY).2 h0, h1.transport hs⟩

end PairOn

/-! ### Vanishing `𝐑`-terms -/

namespace RTermFamily

variable (G : GaugeGroup N) {π : CubeGrid n}

/-- **The family of vanishing `𝐑`-terms**: the width `0`, the domains the pairs which agree
with a pair of the orbit of the trivial pair up to the second entry at the bonds which are not interior, and the terms `0`. -/
def vanishing : RTermFamily N π := ⟨0, fun _ ↦ PairOn.trivialClass G, fun _ _ ↦ 0⟩

@[simp] theorem vanishing_width : (vanishing G : RTermFamily N π).width = 0 := rfl

@[simp]
theorem vanishing_domain (X : Finset π.Idx) :
    (vanishing G : RTermFamily N π).domain X = PairOn.trivialClass G := rfl

@[simp]
theorem vanishing_apply (X : Finset π.Idx)
    (q : PairOn N ((vanishing G : RTermFamily N π).sites X)) :
    (vanishing G : RTermFamily N π) X q = 0 := rfl

/-- **The vanishing `𝐑`-terms form a family of `𝐑`-terms** (Core, `def:other-terms`(i)) with
every bound `ϱ ≥ 0`, inside spaces `𝔘` which contain the pairs of the class with second entries in `𝔤^c`. -/
theorem isBounded_vanishing
    {𝔘 : (X : Finset π.Idx) → Set (PairOn N ((vanishing G : RTermFamily N π).sites X))}
    (h𝔘 : ∀ X ∈ Cubes.domains π.num, ∀ q ∈ PairOn.trivialClass G, (∀ b, q.J b ∈ G.lieC) → q ∈ 𝔘 X) (ρ : CubeGrid n) {ϱ : ℝ}
    (hϱ : 0 ≤ ϱ) (κ : ℝ) : (vanishing G : RTermFamily N π).IsBounded G 𝔘 ρ ϱ κ where
  width_eq := Or.inl rfl
  domain_subset := h𝔘
  gauge_mem _ _ _ hq _ hw := PairOn.gauge_mem_trivialClass hq hw
  trivial_mem _ _ := PairOn.trivialOrbit_subset_trivialClass G (PairOn.trivial_mem_trivialOrbit G)
  holomorphicAlong _ _ := holomorphicAlongFamilies_const 0
  gauge_invariant _ _ _ _ _ _ _ := rfl
  interior_local _ _ _ _ h := ⟨PairOn.mem_trivialClass_congr h, rfl⟩
  norm_le _ _ _ _ := by simpa using mul_nonneg hϱ (Real.exp_pos _).le
  translationCovariant X _ _ u _ q hq := by
    have h := PairOn.translate_mem_trivialClass_iff (G := G)
      ((vanishing G : RTermFamily N π).sites_vadd u X) (q := q)
    exact ⟨hq.elim id h.1, hq.elim h.2 id, rfl⟩
  isometryCovariant X _ h hs _ _ q _ hq := by
    have h := PairOn.transport_mem_trivialClass_iff (G := G) (h := π.liftSymm h) (fun μ ↦ hs μ)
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
  fun _ _ _ ↦ ⟨rfl, fun _ _ _ ↦ rfl⟩

theorem vanishing_isRealOnReal : (vanishing G geo S 𝔘 : BoundaryFamily N π j P).IsRealOnReal G :=
  fun _ _ _ _ _ _ ↦ Complex.zero_im

variable (G) in
/-- **The vanishing boundary terms have the shape of boundary terms** (Core,
`def:other-terms`(ii)) for every set of admissible rotations, if the spaces `𝔘` are invariant
under the gauge transformations with values in `G`, `G ⊂ G^c`, and the numbers are valid. -/
theorem isBoundaryShape_vanishing {𝒟 : Set (Finset π.Idx)}
    (h𝔘 : ∀ X ∈ 𝒟, ∀ q ∈ 𝔘 X, ∀ u : Site n → GLN, (∀ x, u x ∈ G.carrier) → q.gauge u ∈ 𝔘 X)
    (hcomplex : G.carrier ≤ G.complexified) (Ω : ℕ → Finset (Site n)) {ρ : BoundaryRadii}
    (hρ : ρ.IsValid j)
    (adm : Finset π.Idx → Set (Site n → GLN)) :
    (vanishing G geo S 𝔘 : BoundaryFamily N π j P).IsBoundaryShape G 𝒟 𝔘 Ω ρ geo S adm where
  width_eq := Or.inl rfl
  range_le := Nat.zero_le _
  radii_valid := hρ
  support_eq _ _ := rfl
  domain_subset _ _ _ _ _ ht _ := ht.1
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
  gauge_invariant _ _ _ _ _ _ _ _ _ _ := rfl
  rotation_local X _ _ _ q h r r' hr := by
    refine ⟨?_, rfl⟩
    exact and_congr Iff.rfl (and_congr (forall₂_congr fun x hx ↦ by dsimp only; rw [hr x hx])
      Iff.rfl)
  boundary_local X _ _ _ q r h h' hh := by
    refine ⟨?_, rfl⟩
    exact and_congr Iff.rfl (and_congr Iff.rfl (forall_congr' fun i ↦ forall_congr' fun μ ↦
      forall_congr' fun x ↦ forall_congr' fun hb ↦ by dsimp only; rw [hh i μ x hb]))
  boundary_reach _ _ _ _ _ _ _ _ _ _ _ := rfl
  scale_local _ _ _ _ _ _ := ⟨rfl, fun _ _ _ ↦ rfl⟩

variable (G) in
/-- **The vanishing boundary terms form a family of boundary terms** (Core,
`def:other-terms`(ii)) with every bound `B₀ ≥ 0`, under the hypotheses of
`isBoundaryShape_vanishing`. -/
theorem isBounded_vanishing {𝒟 : Set (Finset π.Idx)}
    (h𝔘 : ∀ X ∈ 𝒟, ∀ q ∈ 𝔘 X, ∀ u : Site n → GLN, (∀ x, u x ∈ G.carrier) → q.gauge u ∈ 𝔘 X)
    (hcomplex : G.carrier ≤ G.complexified) (Ω : ℕ → Finset (Site n)) {ρ : BoundaryRadii}
    (hρ : ρ.IsValid j)
    (adm : Finset π.Idx → Set (Site n → GLN)) {B₀ : ℝ} (hB₀ : 0 ≤ B₀) (κ : ℝ) :
    (vanishing G geo S 𝔘 : BoundaryFamily N π j P).IsBounded G 𝒟 𝔘 Ω ρ geo S adm B₀ κ where
  toIsBoundaryShape := isBoundaryShape_vanishing G h𝔘 hcomplex Ω hρ adm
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
    (𝒜 : Set (PolydiscFamily (PairOn N (geo.support 0 0 {cube}) × (Site n → GLN) ×
      (Fin j → Form1 N n))))
    {B₀ 𝒩 : ℝ} (h𝒩 : 0 ≤ B₀ * 𝒩) (anchors : Finset (Site n)) (θa : ℝ) :
    (vanishing G geo S 𝔘 : BoundaryFamily N π j P).IsRelicTerm G cube 𝔘 Ω ρ geo S 𝒜 B₀ 𝒩
      anchors θa where
  toIsBoundaryShape := isBoundaryShape_vanishing G
    (fun X hX ↦ (Set.mem_singleton_iff.1 hX) ▸ h𝔘) hcomplex Ω hρ _
  margin_eq := hmargin
  isRealAt := vanishing_isRealOnReal {cube}
  bddAbove := ⟨0, fun _ _ _ _ _ ↦ le_rfl⟩
  dist_le _ _ _ _ _ _ _ _ _ _ := by simpa using h𝒩
  anchor_rotation h := absurd (vanishing_pendingFree {cube}) h

end BoundaryFamily

end WilsonLoop

end CoreLean
