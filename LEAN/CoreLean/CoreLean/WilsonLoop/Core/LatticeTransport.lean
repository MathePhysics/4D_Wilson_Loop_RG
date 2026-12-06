import CoreLean.WilsonLoop.Core.Pairs
import CoreLean.WilsonLoop.Core.Localisation

/-!
# The transport of pairs along the symmetries of the lattice

The symmetries of the fine lattice are the maps `h(x) = O x + t` with a signed permutation matrix
`O`, `CoreLean.WilsonLoop.LatticeSymm` ([WL], the paragraph before `cor:symmetries`;
`Proof/LatticeSymmetry.lean`).  The Core
(`Continuum Limit Drafts/BALABAN_CORE.tex`) uses them in three places: the translations by the
vectors of a grid (`def:regular-terms`(v), `def:grid-maps`(i)), the signed permutations of the
coordinates (`def:regular-terms`(vi), `def:derived-terms`(vi)), and the isometries of the torus
which preserve a grid (`def:other-terms`(i)).  Under them a term is covariant: its value at the
transported pair on the image of its domain is its value at the pair.  This file sets up the
action of a symmetry on the sites, on the unions of cubes of a grid and their enlargements, and
on the pairs.

## Main definitions

* `CoreLean.WilsonLoop.LatticeSymm.signedPerm`: the signed permutations `x ↦ P x` of the
  coordinates.
* `CoreLean.WilsonLoop.LatticeSymm.preBond`: the bond of `X` which a symmetry maps onto a positive
  bond of the image of `X`, up to orientation.
* `CoreLean.WilsonLoop.PairOn.transport`: **the transport `r_* q` of a pair along a symmetry**
  (Core, `def:grid-maps`(iii)): `(r_* 𝐔)(r b) = 𝐔(b)` on the oriented bonds, and the `1`-form is
  carried by `(r_* 𝐉)(r b) = 𝐉(b)` if `r b` is positive and
  `(r_* 𝐉)((r b)⁻¹) = -Ad_{𝐔(b)}⁻¹ 𝐉(b)` if it is negative.
* `CoreLean.WilsonLoop.CubeGrid.liftSymm`: a symmetry of the lattice of the cubes of a grid as a
  symmetry of the fine lattice, the shift being the centre of a cube (the isometries of the torus
  which preserve the grid).

## Main results

* `CoreLean.WilsonLoop.PairOn.transport_translation`: along a translation the transport is the
  transport `PairOn.translate` of `def:regular-terms`(v) (Core: "for `ε_μ = 1` for all `μ` these
  are the transports of (ii)").
* `CoreLean.WilsonLoop.PairOn.transport_gauge`: the transport commutes with the gauge
  transformations, the transformation being transported as well.
* `CoreLean.WilsonLoop.PairOn.IsReal.transport`, `PairOn.MemComplexified.transport`,
  `PairOn.transport_trivial`: the transport preserves the real pairs, the complex pairs and the
  trivial pair.
* `CoreLean.WilsonLoop.CubeGrid.unionSites_image_site`: a lifted symmetry maps the union of the
  cubes of `X` onto the union of the cubes of the image of `X`;
  `CoreLean.WilsonLoop.Cubes.enlargeIter_image_site`: the enlargements commute with the
  symmetries of the lattice of the cubes.

## Implementation notes

* A pair lives on the positive bonds of its set, recorded at their first end
  (`CoreLean.WilsonLoop.bondsIn`).  A symmetry with `ε_μ = -1` maps the positive bond `(μ, x)`
  onto a negative bond, the reverse of the positive bond `(σ μ, h(x + e_μ))`; the transported
  pair has there the values of the reversed bond, `𝐔(b)⁻¹` and `-Ad_{𝐔(b)}⁻¹ 𝐉(b)`, as the Core
  prescribes (`def:grid-maps`(iii)).  The target set is given with an equation
  `Y = X.image h.site`, as for `PairOn.translate`.
* The isometries of the torus which preserve a grid of cubes centred at the multiples of the
  side are the maps `x ↦ O x + t` with `t` a centre of the grid; they are the lifts
  `CubeGrid.liftSymm` of the symmetries of the lattice of the cubes.
-/

open Finset

open scoped Pointwise

noncomputable section

namespace CoreLean

variable {N n : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- `𝔤^c` is closed under negation. -/
theorem GaugeGroup.neg_mem_lieC {G : GaugeGroup N} {X : Mat} (hX : X ∈ G.lieC) : -X ∈ G.lieC := by
  obtain ⟨A, hA, B, hB, rfl⟩ := hX
  exact ⟨-A, G.neg_mem_lie hA, -B, G.neg_mem_lie hB, by rw [smul_neg, neg_add]⟩

namespace WilsonLoop

/-! ### Signed permutations and the bonds -/

namespace LatticeSymm

variable (h : LatticeSymm n)

/-- `ε_μ = 1` or `ε_μ = -1`. -/
theorem eps_eq (μ : Fin 4) : h.eps μ = if h.sign μ then 1 else -1 := rfl

/-- The inverse of the translation by `t` is the translation by `-t`. -/
@[simp]
theorem invSite_translation (t y : Site n) : (translation t).invSite y = -t + y := by
  funext μ
  simp [invSite, translation, eps, neg_add_eq_sub]

/-- **The signed permutation `x ↦ P x` of the coordinates**, `(P x)_{σ μ} = ε_μ x_μ` (Core,
`def:regular-terms`(vi), `def:grid-maps`(iii)): the symmetry without shift. -/
def signedPerm (σ : Equiv.Perm (Fin 4)) (ε : Fin 4 → Bool) : LatticeSymm n := ⟨σ, ε, 0⟩

@[simp] theorem signedPerm_perm (σ : Equiv.Perm (Fin 4)) (ε : Fin 4 → Bool) :
    (signedPerm σ ε : LatticeSymm n).perm = σ := rfl

@[simp] theorem signedPerm_sign (σ : Equiv.Perm (Fin 4)) (ε : Fin 4 → Bool) :
    (signedPerm σ ε : LatticeSymm n).sign = ε := rfl

@[simp] theorem signedPerm_shift (σ : Equiv.Perm (Fin 4)) (ε : Fin 4 → Bool) :
    (signedPerm σ ε : LatticeSymm n).shift = 0 := rfl

/-! ### The bonds -/

/-- **The bond of `X` which `h` maps onto the positive bond `b = (ν, y)`, up to orientation**:
with `μ = σ⁻¹ ν` and `x = h⁻¹(y)`, the bond `(μ, x)` if `ε_μ = 1`, which `h` maps onto `b`, and
the bond `(μ, x - e_μ)` if `ε_μ = -1`, which `h` maps onto the reverse of `b`. -/
def preBond (b : Fin 4 × Site n) : Fin 4 × Site n :=
  if h.sign (h.perm.symm b.1) then (h.perm.symm b.1, h.invSite b.2)
  else (h.perm.symm b.1, h.invSite b.2 - unit n (h.perm.symm b.1))

@[simp]
theorem preBond_fst (b : Fin 4 × Site n) : (h.preBond b).1 = h.perm.symm b.1 := by
  unfold preBond; split_ifs <;> rfl

/-- The ends of the bond `h.preBond b` for `ε_μ = 1`: `h` maps them onto `y` and `y + e_ν`. -/
theorem site_preBond_of_sign {b : Fin 4 × Site n} (hs : h.sign (h.perm.symm b.1)) :
    h.site (h.preBond b).2 = b.2 ∧
      h.site ((h.preBond b).2 + unit n (h.perm.symm b.1)) = b.2 + unit n b.1 := by
  simp only [preBond, hs, ↓reduceIte, site_invSite, site_add_unit, eps, one_smul,
    Equiv.apply_symm_apply, and_self]

/-- The ends of the bond `h.preBond b` for `ε_μ = -1`: `h` maps them onto `y + e_ν` and `y`. -/
theorem site_preBond_of_not_sign {b : Fin 4 × Site n} (hs : ¬ h.sign (h.perm.symm b.1)) :
    h.site (h.preBond b).2 = b.2 + unit n b.1 ∧
      h.site ((h.preBond b).2 + unit n (h.perm.symm b.1)) = b.2 := by
  simp only [preBond, hs, Bool.false_eq_true, ↓reduceIte, site_sub_unit, site_invSite, eps,
    Equiv.apply_symm_apply, neg_smul, one_smul, sub_neg_eq_add, sub_add_cancel, and_self]

/-- The preimage of a positive bond of `h(X)` is a bond of `X`. -/
theorem preBond_mem_bondsIn [NeZero n] {X : Finset (Site n)} {b : Fin 4 × Site n}
    (hb : b ∈ bondsIn (X.image h.site)) : h.preBond b ∈ bondsIn X := by
  rw [mem_bondsIn] at hb ⊢
  by_cases hs : h.sign (h.perm.symm b.1)
  · obtain ⟨h1, h2⟩ := h.site_preBond_of_sign hs
    rw [preBond_fst, ← h.site_mem_image_site, ← h.site_mem_image_site (x := _ + _), h1, h2]
    exact hb
  · obtain ⟨h1, h2⟩ := h.site_preBond_of_not_sign hs
    rw [preBond_fst, ← h.site_mem_image_site, ← h.site_mem_image_site (x := _ + _), h1, h2]
    exact hb.symm

/-- The preimage of the end of a positive bond: `h⁻¹(y + e_ν)` is the end `x + e_μ` of
`h.preBond b` for `ε_μ = 1`, and its first end for `ε_μ = -1`. -/
theorem invSite_add_unit (b : Fin 4 × Site n) :
    h.invSite (b.2 + unit n b.1) = if h.sign (h.perm.symm b.1) then
      (h.preBond b).2 + unit n (h.perm.symm b.1) else (h.preBond b).2 := by
  split_ifs with hs
  · rw [← (h.site_preBond_of_sign hs).2, invSite_site]
  · rw [← (h.site_preBond_of_not_sign hs).1, invSite_site]

/-- The preimage of the first end of a positive bond: `h⁻¹(y)` is the first end of
`h.preBond b` for `ε_μ = 1`, and its end `x - e_μ + e_μ` for `ε_μ = -1`. -/
theorem invSite_snd (b : Fin 4 × Site n) :
    h.invSite b.2 = if h.sign (h.perm.symm b.1) then
      (h.preBond b).2 else (h.preBond b).2 + unit n (h.perm.symm b.1) := by
  split_ifs with hs
  · rw [← (h.site_preBond_of_sign hs).1, invSite_site]
  · rw [← (h.site_preBond_of_not_sign hs).2, invSite_site]

/-- **The positive bond onto which `h` maps the bond `b = (μ, x)`, up to orientation**: the bond
`(σ μ, h(x))` if `ε_μ = 1` and `(σ μ, h(x + e_μ))` if `ε_μ = -1`; the inverse of `preBond`
(`preBond_imageBond`). -/
def imageBond (b : Fin 4 × Site n) : Fin 4 × Site n :=
  if h.sign b.1 then (h.perm b.1, h.site b.2) else (h.perm b.1, h.site (b.2 + unit n b.1))

@[simp]
theorem imageBond_fst (b : Fin 4 × Site n) : (h.imageBond b).1 = h.perm b.1 := by
  unfold imageBond; split_ifs <;> rfl

/-- `preBond` undoes `imageBond`. -/
@[simp]
theorem preBond_imageBond (b : Fin 4 × Site n) : h.preBond (h.imageBond b) = b := by
  by_cases hs : h.sign b.1
  · simp [imageBond, preBond, hs, invSite_site]
  · simp [imageBond, preBond, hs, invSite_site]

/-- The image of a bond of `X` is a bond of `h(X)`. -/
theorem imageBond_mem_bondsIn [NeZero n] {X : Finset (Site n)} {b : Fin 4 × Site n}
    (hb : b ∈ bondsIn X) : h.imageBond b ∈ bondsIn (X.image h.site) := by
  rw [mem_bondsIn] at hb ⊢
  by_cases hs : h.sign b.1
  · simp only [imageBond, hs, ↓reduceIte]
    rw [← show h.site (b.2 + unit n b.1) = h.site b.2 + unit n (h.perm b.1) by
      simp [site_add_unit, eps, hs]]
    exact ⟨h.site_mem_image_site.2 hb.1, h.site_mem_image_site.2 hb.2⟩
  · simp only [imageBond, hs, Bool.false_eq_true, ↓reduceIte]
    rw [show h.site (b.2 + unit n b.1) + unit n (h.perm b.1) = h.site b.2 by
      simp [site_add_unit, eps, hs]]
    exact ⟨h.site_mem_image_site.2 hb.2, h.site_mem_image_site.2 hb.1⟩

end LatticeSymm

/-! ### The transport of pairs -/

namespace PairOn

variable {G : GaugeGroup N} [NeZero n] {X Y : Finset (Site n)}

/-- The bond of `X` which the symmetry `h` maps onto the bond `b` of `Y = h(X)`, up to
orientation (`LatticeSymm.preBond`). -/
def preBondIn (h : LatticeSymm n) (hY : Y = X.image h.site) (b : bondsIn Y) : bondsIn X :=
  ⟨h.preBond b, h.preBond_mem_bondsIn (by rw [← hY]; exact b.2)⟩

@[simp]
theorem coe_preBondIn (h : LatticeSymm n) (hY : Y = X.image h.site) (b : bondsIn Y) :
    (preBondIn h hY b : Fin 4 × Site n) = h.preBond b := rfl

/-- **The transport `r_* q` of a pair along a symmetry `h` of the lattice** (Core,
`def:grid-maps`(iii)): the pair on `Y = h(X)` whose configuration has at the image of an oriented
bond the value of `𝐔` at the bond, `(r_* 𝐔)(r b) = 𝐔(b)`, and whose `1`-form is
`(r_* 𝐉)(r b) = 𝐉(b)` if `r b` is positive and `(r_* 𝐉)((r b)⁻¹) = -Ad_{𝐔(b)}⁻¹ 𝐉(b)` if it is
negative.  For a translation this is `PairOn.translate` (`PairOn.transport_translation`). -/
def transport (h : LatticeSymm n) (hY : Y = X.image h.site) (q : PairOn N X) : PairOn N Y where
  U b := if h.sign (h.perm.symm b.1.1) then q.U (preBondIn h hY b) else (q.U (preBondIn h hY b))⁻¹
  J b := if h.sign (h.perm.symm b.1.1) then q.J (preBondIn h hY b)
    else -Ad (q.U (preBondIn h hY b))⁻¹ (q.J (preBondIn h hY b))

variable {h : LatticeSymm n} {hY : Y = X.image h.site}

theorem transport_U (q : PairOn N X) (b : bondsIn Y) : (q.transport h hY).U b =
    if h.sign (h.perm.symm b.1.1) then q.U (preBondIn h hY b) else (q.U (preBondIn h hY b))⁻¹ :=
  rfl

theorem transport_J (q : PairOn N X) (b : bondsIn Y) : (q.transport h hY).J b =
    if h.sign (h.perm.symm b.1.1) then q.J (preBondIn h hY b)
      else -Ad (q.U (preBondIn h hY b))⁻¹ (q.J (preBondIn h hY b)) :=
  rfl

/-- The transport of the trivial pair is the trivial pair. -/
@[simp]
theorem transport_trivial : (trivial : PairOn N X).transport h hY = trivial := by
  ext b : 2 <;> simp only [transport_U, transport_J, trivial_U, trivial_J, inv_one, ite_self]
  simp [Ad]

/-- The transport of a real pair is real. -/
theorem IsReal.transport {q : PairOn N X} (hq : q.IsReal G) : (q.transport h hY).IsReal G := by
  intro b
  obtain ⟨hU, hJ⟩ := hq (preBondIn h hY b)
  rw [transport_U, transport_J]
  split_ifs
  · exact ⟨hU, hJ⟩
  · exact ⟨G.carrier.inv_mem hU,
      G.neg_mem_lie (GaugeGroup.Ad_mem_lie (G.carrier.inv_mem hU) hJ)⟩

/-- The transport of a complex pair is complex. -/
theorem MemComplexified.transport (hG : G.LieInput) {q : PairOn N X} (hq : q.MemComplexified G) :
    (q.transport h hY).MemComplexified G := by
  intro b
  obtain ⟨hU, hJ⟩ := hq (preBondIn h hY b)
  rw [transport_U, transport_J]
  split_ifs
  · exact ⟨hU, hJ⟩
  · exact ⟨G.complexified.inv_mem hU,
      GaugeGroup.neg_mem_lieC (GaugeGroup.Ad_mem_lieC hG (G.complexified.inv_mem hU) hJ)⟩

/-- **The transport commutes with the gauge transformations**, the transformation being transported
as well: `r_*(q^u) = (r_* q)^{u ∘ r⁻¹}`.  The terms which are invariant under the gauge
transformations are therefore covariant under a symmetry at a pair iff they are at its gauge
transforms. -/
theorem transport_gauge (u : Site n → GLN) (q : PairOn N X) :
    (q.gauge u).transport h hY = (q.transport h hY).gauge (u ∘ h.invSite) := by
  have key (a c d : GLN) (Z : Mat) : -Ad (a * c * d⁻¹)⁻¹ (Ad a Z) = Ad d (-Ad c⁻¹ Z) := by
    rw [← Ad_mul, show (a * c * d⁻¹)⁻¹ * a = d * c⁻¹ by group, Ad_mul]
    simp [Ad]
  ext b : 2
  · rw [gauge_U, transport_U, transport_U, gauge_U, Function.comp_apply, Function.comp_apply,
      h.invSite_add_unit, h.invSite_snd]
    simp only [coe_preBondIn, LatticeSymm.preBond_fst]
    split_ifs <;> simp [mul_assoc]
  · rw [gauge_J, transport_J, transport_J, gauge_J, gauge_U, Function.comp_apply, h.invSite_snd]
    simp only [coe_preBondIn, LatticeSymm.preBond_fst]
    split_ifs
    · rfl
    · exact key _ _ _ _

/-- **Along a translation the transport is the translation of pairs** (Core, `def:grid-maps`(iii):
"for `ε_μ = 1` for all `μ` these are the transports of (ii)"; `def:regular-terms`(v)). -/
theorem transport_translation (t : Site n) (hY : Y = t +ᵥ X) (q : PairOn N X) :
    q.transport (LatticeSymm.translation t) (hY.trans (LatticeSymm.image_translation_site t X).symm)
      = q.translate t hY := by
  have hb : ∀ b : bondsIn Y, (preBondIn (LatticeSymm.translation t)
      (hY.trans (LatticeSymm.image_translation_site t X).symm) b : Fin 4 × Site n) =
        (b.1.1, -t + b.1.2) := fun b ↦ by
    simp only [coe_preBondIn, LatticeSymm.preBond, LatticeSymm.invSite_translation]
    rfl
  ext b : 2
  · rw [transport_U, translate_U]
    simp only [LatticeSymm.translation, ↓reduceIte]
    exact congrArg q.U (Subtype.ext (hb b))
  · rw [transport_J, translate_J]
    simp only [LatticeSymm.translation, ↓reduceIte]
    exact congrArg q.J (Subtype.ext (hb b))

/-- The bond of `Y = h(X)` onto which `h` maps a bond of `X`, up to orientation
(`LatticeSymm.imageBond`). -/
def imageBondIn (h : LatticeSymm n) (hY : Y = X.image h.site) (b : bondsIn X) : bondsIn Y :=
  ⟨h.imageBond b, by rw [hY]; exact h.imageBond_mem_bondsIn b.2⟩

@[simp]
theorem preBondIn_imageBondIn (b : bondsIn X) : preBondIn h hY (imageBondIn h hY b) = b :=
  Subtype.ext (h.preBond_imageBond b)

/-- **The transport along a symmetry is injective**: a pair is determined by its transport. -/
theorem transport_injective : Function.Injective (transport (N := N) h hY) := by
  intro q q' hq
  have hU (b : bondsIn X) : q.U b = q'.U b := by
    have := congrArg (fun p : PairOn N Y ↦ p.U (imageBondIn h hY b)) hq
    simp only [transport_U, preBondIn_imageBondIn] at this
    split_ifs at this
    · exact this
    · exact inv_injective this
  ext b : 2
  · exact hU b
  · have := congrArg (fun p : PairOn N Y ↦ p.J (imageBondIn h hY b)) hq
    simp only [transport_J, preBondIn_imageBondIn, hU b] at this
    split_ifs at this
    · exact this
    · have h' := congrArg (Ad (q'.U b)) (neg_injective this)
      simpa [← Ad_mul] using h'

/-- **The translation of pairs is injective**. -/
theorem translate_injective {t : Site n} (hY : Y = t +ᵥ X) :
    Function.Injective (translate (N := N) t hY) := by
  intro q q' hq
  rw [← transport_translation, ← transport_translation] at hq
  exact transport_injective hq

end PairOn

/-! ### Symmetries of the lattice of the cubes of a grid -/

section Block

variable {m : ℕ} [NeZero m] [NeZero n]

/-- The arcs of an odd number of points centred at the multiples of `s` are symmetric: the arc of
`-v` is the negative of the arc of `v`. -/
theorem blockIdx_neg {s : ℕ} (h : s * m = n) (hs : Odd s) (v : ZMod n) :
    blockIdx s m (-v) = -blockIdx s m v := by
  rw [← cd_sub_blockCtr_le_iff_eq h hs, blockCtr_neg h, ← neg_add', Blocks.cd_neg,
    ← sub_eq_add_neg]
  exact cd_sub_blockCtr_blockIdx_le h hs v

end Block

namespace CubeGrid

variable (g : CubeGrid n)

/-- **A symmetry of the lattice of the cubes of `g` as a symmetry of the fine lattice**: the same
signed permutation of the coordinates, and the shift by the centre of the cube `h.shift`.  These
are the isometries of the torus which preserve the grid `g`: they map its cubes onto its cubes
(`CubeGrid.unionSites_image_site`). -/
def liftSymm (h : LatticeSymm g.num) : LatticeSymm n := ⟨h.perm, h.sign, g.centre h.shift⟩

variable {g} (h : LatticeSymm g.num)

@[simp] theorem liftSymm_perm : (g.liftSymm h).perm = h.perm := rfl

@[simp] theorem liftSymm_sign : (g.liftSymm h).sign = h.sign := rfl

@[simp] theorem liftSymm_shift : (g.liftSymm h).shift = g.centre h.shift := rfl

/-- The lift of the translation by the vector `u` of the indices is the translation by the centre
of `u`. -/
@[simp]
theorem liftSymm_translation (u : g.Idx) :
    g.liftSymm (LatticeSymm.translation u) = LatticeSymm.translation (g.centre u) := rfl

/-- The lift of a signed permutation of the indices is the signed permutation of the sites. -/
@[simp]
theorem liftSymm_signedPerm (σ : Equiv.Perm (Fin 4)) (ε : Fin 4 → Bool) :
    g.liftSymm (LatticeSymm.signedPerm σ ε) = LatticeSymm.signedPerm σ ε := by
  simp only [liftSymm, LatticeSymm.signedPerm, LatticeSymm.mk.injEq, true_and]
  funext μ
  exact blockCtr_zero

variable [NeZero n]

/-- The signs of a symmetry, read in the indices and in the fine lattice. -/
theorem blockIdx_eps_mul (μ : Fin 4) (v : ZMod n) :
    blockIdx g.side g.num ((g.liftSymm h).eps μ * v) = h.eps μ * blockIdx g.side g.num v := by
  simp only [LatticeSymm.eps, liftSymm_sign]
  by_cases hs : h.sign μ
  · simp only [hs, ↓reduceIte, one_mul]
  · simp only [hs, Bool.false_eq_true, ↓reduceIte, neg_one_mul,
      blockIdx_neg g.side_mul_num g.odd_side]

/-- **The cube of the image of a site is the image of its cube.** -/
theorem cubeOf_liftSymm_site (x : Site n) :
    g.cubeOf ((g.liftSymm h).site x) = h.site (g.cubeOf x) := by
  funext ν
  obtain ⟨μ, rfl⟩ := h.perm.surjective ν
  have := (g.liftSymm h).site_apply_perm x μ
  rw [liftSymm_perm] at this
  simp only [cubeOf, this, liftSymm_shift, centre,
    blockIdx_add_blockCtr g.side_mul_num g.odd_side, blockIdx_eps_mul, h.site_apply_perm]

/-- **The centre of the image of a cube is the image of its centre.** -/
theorem centre_site (c : g.Idx) : g.centre (h.site c) = (g.liftSymm h).site (g.centre c) := by
  funext ν
  obtain ⟨μ, rfl⟩ := h.perm.surjective ν
  have := (g.liftSymm h).site_apply_perm (g.centre c) μ
  rw [liftSymm_perm] at this
  rw [this, centre, h.site_apply_perm, blockCtr_add g.side_mul_num, liftSymm_shift]
  simp only [centre, LatticeSymm.eps, liftSymm_sign]
  by_cases hs : h.sign μ
  · simp only [hs, ↓reduceIte, one_mul]
  · simp only [hs, Bool.false_eq_true, ↓reduceIte, neg_one_mul, blockCtr_neg g.side_mul_num]

/-- **A lifted symmetry maps the union of the cubes of `X` onto the union of the cubes of the
image of `X`.** -/
theorem unionSites_image_site (X : Finset g.Idx) :
    g.unionSites (X.image h.site) = (g.unionSites X).image (g.liftSymm h).site := by
  ext y
  have hy : g.cubeOf ((g.liftSymm h).invSite y) = h.invSite (g.cubeOf y) := by
    conv_rhs => rw [← (g.liftSymm h).site_invSite y, cubeOf_liftSymm_site, LatticeSymm.invSite_site]
  rw [(g.liftSymm h).mem_image_site, mem_unionSites, mem_unionSites, h.mem_image_site, hy]

end CubeGrid

/-! ### The enlargements under the symmetries -/

namespace Cubes

variable {m : ℕ} [NeZero m] (h : LatticeSymm m)

/-- **The symmetries of the lattice of the cubes preserve the distances of the cubes.** -/
theorem near_site_iff {r : ℕ} {c c' : Fin 4 → ZMod m} :
    Near r (h.site c) (h.site c') ↔ Near r c c' := by
  rw [near_iff, near_iff, ← h.perm.forall_congr_right]
  refine forall_congr' fun μ ↦ ?_
  rw [h.site_apply_perm, h.site_apply_perm, add_sub_add_right_eq_sub, ← mul_sub,
    LatticeSymm.eps_eq]
  cases h.sign μ
  · simp only [Bool.false_eq_true, ↓reduceIte, neg_one_mul, Blocks.cd_neg]
  · simp only [↓reduceIte, one_mul]

/-- The enlargement commutes with the symmetries: `(hX)^∼ = h(X^∼)`. -/
theorem enlarge_image_site (X : Finset (Fin 4 → ZMod m)) :
    enlarge (X.image h.site) = (enlarge X).image h.site := by
  ext c'
  rw [h.mem_image_site, mem_enlarge, mem_enlarge]
  constructor
  · rintro ⟨_, hd, hcc'⟩
    obtain ⟨c, hc, rfl⟩ := mem_image.1 hd
    rw [← h.site_invSite c'] at hcc'
    exact ⟨c, hc, (near_site_iff h).1 hcc'⟩
  · rintro ⟨c, hc, hcc'⟩
    have := (near_site_iff h).2 hcc'
    rw [h.site_invSite] at this
    exact ⟨h.site c, mem_image_of_mem _ hc, this⟩

/-- `(hX)^{∼k} = h(X^{∼k})`. -/
theorem enlargeIter_image_site (k : ℕ) (X : Finset (Fin 4 → ZMod m)) :
    enlargeIter k (X.image h.site) = (enlargeIter k X).image h.site := by
  induction k generalizing X with
  | zero => rfl
  | succ k ih =>
    simp only [enlargeIter, Function.iterate_succ_apply] at ih ⊢
    rw [enlarge_image_site, ih]

end Cubes

end WilsonLoop

end CoreLean
