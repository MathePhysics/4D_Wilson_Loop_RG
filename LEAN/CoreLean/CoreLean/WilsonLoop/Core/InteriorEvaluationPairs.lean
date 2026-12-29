module

public import CoreLean.WilsonLoop.Core.ExplicitLayerBounds
public import CoreLean.WilsonLoop.Core.MovedPairs
public import CoreLean.WilsonLoop.Core.SiteSets

/-!
# The pairs of the constructions with fixed radii — the sets `𝔈°_m(X̂; ρ̄)`

The terms of the second family of a density are read at the pairs of the sets
`𝔈°_m(X̂; θρ̄) ⊂ 𝔈°_m(X̂; ρ̄)` of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`, the
definition before `prop:deep-membership`, from `def:evaluation-pairs`): on the domains `X̂` which
are *interior* for the label (every point within the `ℓ^∞`-distance `20 M a_m` of `X̂` lies in the
domain `Ω_m`), the pairs which satisfy the explicit conditions (E1)–(E4) with the radii `ρ̄⁺`
(`θρ̄` for the smaller set) and are obtained from roots by finitely many formations:

* the roots (kind (i)): the trivial pair, the first representatives of the minimisers of two forms
  (over the trivial gauge field, and over a base with the conditions of `def:evaluation-pairs`(i)
  for the radii of `prop:chain-membership`), and the roots of the third form, the restrictions to
  `X̂` of pairs of the sets `𝔈_{m'}(Y; ρ)` of `prop:chain-membership`, `m' ≥ m`, `X̂ ⊆ Y`;
* the moved pairs (kind (iii)) over the restriction to `X̂` of a pair of `𝔈°_{i+1}(X̂'; ρ̄)`,
  `i ≥ m`, `X̂ ⊆ X̂'`, by a field and a function whose five numbers of `eq:shift-domain` at the
  scale `i` are at most `ρ̄₂`;
* the pairs with a free field (kind (iv)) over the restriction to `X̂` of a root of the first two
  forms (or the trivial pair) of `𝔈°_i(X̂'; ρ̄)`, `i ≥ m`;
* the simultaneous `G`-transforms of these, of the pair and of its gauge field.

This file defines these sets by induction on the formation (`IsEvaluationPair`), for general
radii (`EvaluationRadii`; the Core's `𝔈°` has constant radii, `EvaluationRadii.IsConstant`), a
general sequence of domains `Ω` of the label and a family `D` of admissible domains (the Core's
`𝐃_j`; `D = ⊤` admits every finite set of sites), and proves their basic properties.

## Main definitions

* `CoreLean.WilsonLoop.IsInteriorDomain`: a domain is interior for the label at the scale `m`.
* `CoreLean.WilsonLoop.EvaluationRoots`: the roots of the minimisers of the first two forms and the
  sets `𝔈_{m'}(Y; ρ)` of `prop:chain-membership`; `EvaluationRoots.chainRestrict`, the roots of
  the third form; `EvaluationRoots.IsMinimiserRoot`, the roots over which the free fields are
  formed.
* `CoreLean.WilsonLoop.HasExplicitConditions`: the explicit conditions (E1)–(E4) of a pair with its
  gauge field, for bounds `LayerBounds`.
* `CoreLean.WilsonLoop.IsEvaluationPair`: the pair `q`, with the gauge field `U` of its base, is a
  pair of `𝔈°_j(X; ρ̄)`.
* `CoreLean.WilsonLoop.evaluationPairs`, `CoreLean.WilsonLoop.scaledEvaluationPairs`: the sets
  `𝔈°_j(X; ρ̄)` and `𝔈°_j(X; θρ̄)`.

## Main statements

* `CoreLean.WilsonLoop.IsEvaluationPair.hasExplicitConditions`: a pair of the set satisfies the
  explicit conditions with the radii `ρ̄⁺`, with the gauge field of its base;
  `IsEvaluationPair.mem_layerPairSpace`: so it lies in the space of several scales
  `𝔘̃^c_j(X; ρ̄₀, ρ̄₁)` (`def:evaluation-pairs`: "the explicit conditions are the conditions of the
  space of `def:pair-space-layers`").
* `CoreLean.WilsonLoop.IsEvaluationPair.mono`: the sets grow with the radii and the roots.
* `CoreLean.WilsonLoop.IsEvaluationPair.gauge`, `CoreLean.WilsonLoop.trivial_mem_evaluationPairs`:
  the `G`-transforms, and the trivial pair.
* `CoreLean.WilsonLoop.EvaluationRadii.IsConstant.deepRestriction`: constant radii satisfy
  `eq:deep-restriction`, the hypothesis of **`prop:deep-membership`**
  (`IsEvaluationPair.exists_restrict`, `Core/DeepSpaceMembership.lean`): the restriction of a pair of
  `𝔈°_m(X̂; ρ̄)` to `X ⊆ X̂` at a scale `j < m` is a pair of `𝔈°_j(X; θρ̄)` with the restricted
  gauge field of its base.

## Implementation notes

* **The gauge field of the base.**  The explicit conditions ask `𝐔 = e^{ia₀A'}U` with the gauge
  field `U` of the base of the pair, and the formations (iii) and (iv) bound their fields with the
  transports of `U` (`def:evaluation-pairs`: "in each of them the gauge field `U` is that of the
  base").  So the sets are defined for the pair together with this gauge field; the moved pairs and
  the pairs with a free field keep the gauge field of the pair over which they are formed,
  restricted, and a `G`-transform transforms it.
* **The roots are parameters** (`EvaluationRoots`).  The roots of the third form are restrictions of
  the pairs of the sets `𝔈_{m'}(Y; ρ)` of `prop:chain-membership`, which are formed with the chains
  of the `𝐑`-operation (`def:chain-entries`); these are not formalised, and the sets are a parameter
  (`EvaluationRoots.chain`).  The roots of the minimisers are first representatives
  `(e^{ia₀ℋ(𝔟_B)}U₀, J)` of the configurations `U(B)` of `thm:background-field` (for upstream's
  background fields on the torus, `RetainedVariational.IsBackgroundFieldOn.ofCurrent_J` gives the
  pair of `U(B)` as the transform of the moved pair of the base); the conditions of their two forms
  (the weighted supremum `eq:weighted-data` of `B`, the base conditions of
  `def:evaluation-pairs`(i)) are not yet formalised, and the sets of these roots are a parameter
  as well (`EvaluationRoots.minimiser`), closed under the restrictions to subsets at lower
  scales, as the Core shows in the proof of `prop:deep-membership`.
* **The domains.**  The sets take a family `D` of admissible domains, and every pair of the set
  at the scale `j` lies on a domain of `D j`; the Core's sets are formed on the domains `𝐃_j`
  (connected unions of cubes of `π_j`), and `D = ⊤` admits every finite set of sites.  On the tori
  of the chain every domain is interior (`isInteriorDomain_univ`, Core, the proof of
  `thm:collected-step`).
* **The second entry at the bonds which are not interior.**  The moved pairs use `eq:moved-pair` at
  every bond (`PairOn.move`), where the Core defines the second entry at the interior bonds only; so
  the restriction of a moved pair agrees with the moved pair of the restriction at the interior
  bonds only (`PairOn.restrict_move_J`), and `IsEvaluationPair.exists_restrict`
  (`Core/DeepSpaceMembership.lean`) states the
  restriction up to the second entry at the bonds which are not interior.
* The requirement of `def:evaluation-pairs` on the current of the base of the pairs of the kinds
  (iv) and (v) concerns the pairs over which a chain is formed, and `𝔈°` is formed without it.

## References

* Core `def:evaluation-pairs`, `eq:layer-factor-plus`, the sets `𝔈°` before `prop:deep-membership`,
  `prop:deep-membership`, `lem:deep-restriction`, `def:derived-terms`, `prop:space-stability`,
  `eq:moved-pair`, `eq:shift-domain`, `thm:background-field`.
-/

@[expose] public section

open Finset

noncomputable section

namespace CoreLean

variable {N : ℕ}

local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

namespace WilsonLoop

open Blocks

/-! ### Interior domains -/

/-- **A domain is interior for the label at the scale `m`** (Core, the sets `𝔈°` before
`prop:deep-membership`): every site within the `ℓ^∞`-distance `20 M a_m = 20 M L^m a₀` of a site of
`X` lies in the domain `Ω_m` of the label.  The Core asks it of the points of the closed union of
the cells of `X`; on the sites it is the condition at the centres of the cells. -/
def IsInteriorDomain (C : CubeSystem) (Ω : ℕ → Finset (Site C.size)) (m : ℕ)
    (X : Finset (Site C.size)) : Prop :=
  ∀ x ∈ X, ∀ y : Site C.size, dinf x y ≤ 20 * C.M * C.L ^ m → y ∈ Ω m

section Interior

variable {C : CubeSystem} {Ω : ℕ → Finset (Site C.size)} {m j : ℕ} {X Y : Finset (Site C.size)}

/-- **On the torus every domain is interior** (Core, the proof of `thm:collected-step`: "in the
torus settings all the domains of the sequences are the torus, and every domain is interior"). -/
theorem isInteriorDomain_univ (C : CubeSystem) (m : ℕ) (X : Finset (Site C.size)) :
    IsInteriorDomain C (fun _ ↦ univ) m X :=
  fun _ _ y _ ↦ mem_univ y

/-- A subset of an interior domain is interior. -/
theorem IsInteriorDomain.mono (h : IsInteriorDomain C Ω m X) (hYX : Y ⊆ X) :
    IsInteriorDomain C Ω m Y :=
  fun x hx ↦ h x (hYX hx)

/-- **An interior domain is interior for the lower scales** (Core, the proof of
`prop:deep-membership`, "Constant radii"), for a label whose domains decrease with the index. -/
theorem IsInteriorDomain.anti (h : IsInteriorDomain C Ω m X) (hΩ : Antitone Ω) (hjm : j ≤ m) :
    IsInteriorDomain C Ω j X := fun x hx y hy ↦
  hΩ hjm <| h x hx y <| hy.trans <|
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right C.L_pos hjm)

end Interior

/-! ### The roots -/

variable {C : CubeSystem} {G : GaugeGroup N}

/-- **A family of sets of pairs closed under the restrictions to the subsets at the lower
scales**: the restriction to `X ⊆ Y` of a pair of `S m Y`, with its gauge field, is a pair of
`S j X` for `j ≤ m` (Core, the proof of `prop:deep-membership`: the conditions of the roots weaken
on a subset and at a lower scale). -/
def IsRestrictClosed
    (S : (m : ℕ) → (X : Finset (Site C.size)) → Set (PairOn N X × SupportField G X)) : Prop :=
  ∀ ⦃j m : ℕ⦄ ⦃X Y : Finset (Site C.size)⦄ (hXY : X ⊆ Y) ⦃p : PairOn N Y × SupportField G Y⦄,
    j ≤ m → p ∈ S m Y → (p.1.restrict hXY, SupportField.restrict X (p.2.extend 1)) ∈ S j X

variable (C G) in
/-- **The roots of the sets `𝔈°`** (Core, the sets `𝔈°` before `prop:deep-membership`), other than
the trivial pair, as pairs with the gauge fields of their bases:

* `minimiser m X`: the roots of the first two forms at the scale `m` on `X`, the restrictions to `X`
  of the first representatives of the minimisers `U(B)` of `def:evaluation-pairs`(i) (over the
  trivial gauge field with the weighted supremum of `B` at most `ϱ⋆ = min{1/(2K_lr), ρ̄₁}`, and over
  a base with the conditions of `def:evaluation-pairs`(i) for the radii of `prop:chain-membership`).
  Their conditions weaken on a subset and at a lower scale (the proof of `prop:deep-membership`,
  "Minimisers"): `minimiser_restrict`.
* `chain m' Y`: the pairs of the set `𝔈_{m'}(Y; ρ)` of `prop:chain-membership`, whose restrictions
  are the roots of the third form (`EvaluationRoots.chainRestrict`).

The Core's roots depend on the label `Ω` and on the radii `R` (the weighted supremum of `B` is
bounded by `ρ̄₁`, the base conditions are those for the radii of `prop:chain-membership`), and the
sets `𝔈_{m'}(Y; ρ)` on the constructions of the `𝐑`-operation; here they are a parameter until
they are formalised.  **The rule for the users of the sets:** an analytic statement on the pairs of
`𝔈°` (holomorphy, bounds of terms) is made only for the concrete roots of the Core, or under a named
hypothesis `ρ ≤ coreRoots` comparing the parameter with them; never with `∃ ρ`, which would choose
the roots; `∀ ρ` only for the structural lemmas of this file (explicit conditions, monotonicity,
restriction), which hold for every choice. -/
structure EvaluationRoots where
  /-- The roots of the minimisers of the first two forms at the scale `m` on `X`. -/
  minimiser : (m : ℕ) → (X : Finset (Site C.size)) → Set (PairOn N X × SupportField G X)
  /-- The roots of the minimisers restrict to roots on the subsets at the lower scales. -/
  minimiser_restrict : IsRestrictClosed minimiser
  /-- The pairs of the sets `𝔈_{m'}(Y; ρ)` of `prop:chain-membership`, with their gauge fields. -/
  chain : (m' : ℕ) → (Y : Finset (Site C.size)) → Set (PairOn N Y × SupportField G Y)

namespace EvaluationRoots

variable (ρ : EvaluationRoots C G)

/-- **The roots of the third form** at the scale `m` on `X` (Core, the sets `𝔈°` before
`prop:deep-membership`): the restrictions to `X` of the pairs of the sets `𝔈_{m'}(Y; ρ)`,
`m' ≥ m`, `X ⊆ Y`, with their gauge fields. -/
def chainRestrict (m : ℕ) (X : Finset (Site C.size)) : Set (PairOn N X × SupportField G X) :=
  {p | ∃ (m' : ℕ) (Y : Finset (Site C.size)) (hXY : X ⊆ Y) (q : PairOn N Y)
    (U : SupportField G Y), m ≤ m' ∧ (q, U) ∈ ρ.chain m' Y ∧
      p = (q.restrict hXY, SupportField.restrict X (U.extend 1))}

/-- **The roots over which the free fields are formed** (Core, the sets `𝔈°`: "in forming (iv)
take as roots only the trivial pair and the first two forms of minimisers", with their simultaneous
`G`-transforms): `(q, U)` is a `G`-transform of the trivial pair with the gauge field `1` or of a
root of the minimisers. -/
def IsMinimiserRoot (m : ℕ) {X : Finset (Site C.size)} (q : PairOn N X) (U : SupportField G X) :
    Prop :=
  ∃ (q₀ : PairOn N X) (U₀ : SupportField G X) (u : Site C.size → G.carrier),
    ((q₀ = PairOn.trivial ∧ U₀ = 1) ∨ (q₀, U₀) ∈ ρ.minimiser m X) ∧
      q = q₀.gauge (fun x ↦ (u x : GLN)) ∧ U = U₀.gauge u

/-- **The order of the roots**: the roots of `ρ` are roots of `ρ'`. -/
instance : Preorder (EvaluationRoots C G) where
  le ρ ρ' := (∀ m X, ρ.minimiser m X ⊆ ρ'.minimiser m X) ∧ ∀ m Y, ρ.chain m Y ⊆ ρ'.chain m Y
  le_refl _ := ⟨fun _ _ ↦ subset_rfl, fun _ _ ↦ subset_rfl⟩
  le_trans _ _ _ h h' :=
    ⟨fun m X ↦ (h.1 m X).trans (h'.1 m X), fun m Y ↦ (h.2 m Y).trans (h'.2 m Y)⟩

variable {ρ} {ρ' : EvaluationRoots C G}

theorem chainRestrict_mono (h : ρ ≤ ρ') (m : ℕ) (X : Finset (Site C.size)) :
    ρ.chainRestrict m X ⊆ ρ'.chainRestrict m X :=
  fun _ ⟨m', Y, hXY, q, U, hm, hq, hp⟩ ↦ ⟨m', Y, hXY, q, U, hm, h.2 m' Y hq, hp⟩

theorem IsMinimiserRoot.mono {m : ℕ} {X : Finset (Site C.size)} {q : PairOn N X}
    {U : SupportField G X} (hq : ρ.IsMinimiserRoot m q U) (h : ρ ≤ ρ') :
    ρ'.IsMinimiserRoot m q U :=
  let ⟨q₀, U₀, u, h₀, hq, hU⟩ := hq
  ⟨q₀, U₀, u, h₀.imp_right (h.1 m X ·), hq, hU⟩

end EvaluationRoots

/-! ### The explicit conditions -/

variable [NeZero N]

/-- **The explicit conditions** (E1)–(E4) of Core `def:evaluation-pairs` for a pair `q` with the
gauge field `U` of its base, at the scale `j` with the layers of the label `Ω`, for the bounds
`bd` (`EvaluationRadii.plusBounds` for the radii `ρ⁺`, `EvaluationRadii.scaledBounds` for `θρ`):
`𝐔 = e^{ia₀A'}U` and `𝐉 = D^*_U K + D_U ψ + p` with a form `A'` and forms `(K, ψ, p)` which satisfy
the conditions of `IsLayerPairRep`. -/
def HasExplicitConditions (P : PairSpaceParams N C G) (Ω : ℕ → Finset (Site C.size))
    (bd : LayerBounds) (j : ℕ) {X : Finset (Site C.size)} (q : PairOn N X) (U : SupportField G X) :
    Prop :=
  ∃ (A' : Form1 N C.size) (F : SecondEntryForms N C.size),
    IsLayerPairRep C G P.βd P.Br Ω j bd q U A' F

namespace HasExplicitConditions

variable {P : PairSpaceParams N C G} {Ω : ℕ → Finset (Site C.size)} {R R' : EvaluationRadii}
  {j : ℕ} {X : Finset (Site C.size)} {q : PairOn N X} {U : SupportField G X}

/-- **The explicit conditions with the radii `ρ⁺` grow with the radii.** -/
theorem mono_plusBounds (hR : R ≤ R') (h : HasExplicitConditions P Ω (R.plusBounds P.β j) j q U) :
    HasExplicitConditions P Ω (R'.plusBounds P.β j) j q U :=
  let ⟨A', F, hA⟩ := h
  ⟨A', F, hA.mono P.Br_nonneg
    (EvaluationRadii.plusBounds_leUpTo_of_le hR P.β_pos.le P.β_lt_one.le)⟩

/-- **The explicit conditions with the radii `θρ̄` grow with the radii.** -/
theorem mono_scaledBounds (hR : R ≤ R')
    (h : HasExplicitConditions P Ω (R.scaledBounds P.β j) j q U) :
    HasExplicitConditions P Ω (R'.scaledBounds P.β j) j q U :=
  let ⟨A', F, hA⟩ := h
  ⟨A', F, hA.mono P.Br_nonneg (EvaluationRadii.scaledBounds_leUpTo_of_le hR P.β_lt_one.le)⟩

/-- **The explicit conditions with the radii `θρ̄` give those with the radii `ρ̄⁺`**
(`IsLayerPairRep.plusBounds_of_scaledBounds`). -/
theorem plusBounds_of_scaledBounds (h : HasExplicitConditions P Ω (R.scaledBounds P.β j) j q U) :
    HasExplicitConditions P Ω (R.plusBounds P.β j) j q U :=
  let ⟨A', F, hA⟩ := h
  ⟨A', F, hA.plusBounds_of_scaledBounds P.β_pos.le P.β_lt_one.le P.Br_nonneg⟩

/-- **The explicit conditions are invariant under the gauge transformations with values in `G`**
(`IsLayerPairRep.gauge`). -/
theorem gauge {bd : LayerBounds} (h : HasExplicitConditions P Ω bd j q U) (hj : j ≤ C.k)
    (u : Site C.size → G.carrier) :
    HasExplicitConditions P Ω bd j (q.gauge fun x ↦ (u x : GLN)) (U.gauge u) :=
  let ⟨_, _, hA⟩ := h
  ⟨_, _, hA.gauge hj u⟩

end HasExplicitConditions

/-! ### The sets `𝔈°` -/

/-- **The pairs of the constructions with fixed radii** `𝔈°_j(X; ρ̄)` (Core, the sets `𝔈°` before
`prop:deep-membership`, from `def:evaluation-pairs`): `IsEvaluationPair P Ω D R ρ j X q U` says that
`q`, with the gauge field `U` of its base, is a pair of `𝔈°_j(X; ρ̄)` for the radii `R`, the label
`Ω`, the admissible domains `D` and the roots `ρ`.  Every pair lies on a domain `X ∈ D j` which is
interior at its scale `j ≤ k`, and satisfies the explicit conditions with the radii `ρ⁺`; it is

* `trivial`: the trivial pair, with the gauge field `1`;
* `minimiser`, `chainRoot`: a root of the first two forms or of the third form;
* `move`: the moved pair (kind (iii), `eq:moved-pair`) over the restriction to `X` of a pair of
  `𝔈°_{i+1}(X'; ρ̄)`, `j ≤ i`, `X ⊆ X'`, by a field and a function whose five numbers of
  `eq:shift-domain` at the scale `i` are at most `ρ_{2,i}`;
* `freeField`: a pair with a free field (kind (iv)) over the restriction to `X` of a root of the
  minimisers of `𝔈°_i(X'; ρ̄)`, `j ≤ i`, `X ⊆ X'`, the field of the size `ρ_{2,i}` and the second
  entry of the size `ρ_{0,i}/C_J` at the scale `i`;
* `gauge`: a simultaneous `G`-transform of a pair of the set and of its gauge field. -/
inductive IsEvaluationPair (P : PairSpaceParams N C G) (Ω : ℕ → Finset (Site C.size))
    (D : ℕ → Set (Finset (Site C.size))) (R : EvaluationRadii) (ρ : EvaluationRoots C G) :
    (j : ℕ) → (X : Finset (Site C.size)) → PairOn N X → SupportField G X → Prop
  | trivial {j : ℕ} {X : Finset (Site C.size)} (hXD : X ∈ D j) (hX : IsInteriorDomain C Ω j X)
      (hj : j ≤ C.k) :
      IsEvaluationPair P Ω D R ρ j X PairOn.trivial 1
  | minimiser {j : ℕ} {X : Finset (Site C.size)} {q : PairOn N X} {U : SupportField G X}
      (hXD : X ∈ D j) (hX : IsInteriorDomain C Ω j X) (hj : j ≤ C.k)
      (hr : (q, U) ∈ ρ.minimiser j X)
      (h : HasExplicitConditions P Ω (R.plusBounds P.β j) j q U) :
      IsEvaluationPair P Ω D R ρ j X q U
  | chainRoot {j : ℕ} {X : Finset (Site C.size)} {q : PairOn N X} {U : SupportField G X}
      (hXD : X ∈ D j) (hX : IsInteriorDomain C Ω j X) (hj : j ≤ C.k)
      (hr : (q, U) ∈ ρ.chainRestrict j X)
      (h : HasExplicitConditions P Ω (R.plusBounds P.β j) j q U) :
      IsEvaluationPair P Ω D R ρ j X q U
  | move {j i : ℕ} {X X' : Finset (Site C.size)} {q' : PairOn N X'} {U' : SupportField G X'}
      {q : PairOn N X} (hij : j ≤ i) (hXX' : X ⊆ X') (hXD : X ∈ D j)
      (hX : IsInteriorDomain C Ω j X) (h' : IsEvaluationPair P Ω D R ρ (i + 1) X' q' U')
      (hm : (q'.restrict hXX').IsMovedPair C P.setting.hG P.βd (R.ρ₂ i) i
        (SupportField.restrict X (U'.extend 1)) q)
      (h : HasExplicitConditions P Ω (R.plusBounds P.β j) j q
        (SupportField.restrict X (U'.extend 1))) :
      IsEvaluationPair P Ω D R ρ j X q (SupportField.restrict X (U'.extend 1))
  | freeField {j i : ℕ} {X X' : Finset (Site C.size)} {q' : PairOn N X'} {U' : SupportField G X'}
      {q : PairOn N X} (A : Form1 N C.size) (hij : j ≤ i) (hXX' : X ⊆ X') (hXD : X ∈ D j)
      (hX : IsInteriorDomain C Ω j X) (h' : IsEvaluationPair P Ω D R ρ i X' q' U')
      (hr : ρ.IsMinimiserRoot i q' U')
      (hf : (q'.restrict hXX').IsFreeFieldPair C G P.βd (R.ρ₂ i) (R.ρ₀ i / R.CJ) i
        (SupportField.restrict X (U'.extend 1)) q A)
      (h : HasExplicitConditions P Ω (R.plusBounds P.β j) j q
        (SupportField.restrict X (U'.extend 1))) :
      IsEvaluationPair P Ω D R ρ j X q (SupportField.restrict X (U'.extend 1))
  | gauge {j : ℕ} {X : Finset (Site C.size)} {q : PairOn N X} {U : SupportField G X}
      (h : IsEvaluationPair P Ω D R ρ j X q U) (u : Site C.size → G.carrier) :
      IsEvaluationPair P Ω D R ρ j X (q.gauge fun x ↦ (u x : GLN)) (U.gauge u)

/-- **The set `𝔈°_j(X; ρ̄)`** (Core, the sets `𝔈°` before `prop:deep-membership`): the pairs on
the bonds of `X` which, with some gauge field of a base, are pairs of the constructions with fixed
radii (`IsEvaluationPair`). -/
def evaluationPairs (P : PairSpaceParams N C G) (Ω : ℕ → Finset (Site C.size))
    (D : ℕ → Set (Finset (Site C.size))) (R : EvaluationRadii) (ρ : EvaluationRoots C G) (j : ℕ)
    (X : Finset (Site C.size)) : Set (PairOn N X) :=
  {q | ∃ U, IsEvaluationPair P Ω D R ρ j X q U}

/-- **The set `𝔈°_j(X; θρ̄)`** (Core, the sets `𝔈°` before `prop:deep-membership`): the pairs of
`𝔈°_j(X; ρ̄)` which satisfy the explicit conditions with the radii `θρ̄`, with the gauge field of
their base. -/
def scaledEvaluationPairs (P : PairSpaceParams N C G) (Ω : ℕ → Finset (Site C.size))
    (D : ℕ → Set (Finset (Site C.size))) (R : EvaluationRadii) (ρ : EvaluationRoots C G) (j : ℕ)
    (X : Finset (Site C.size)) : Set (PairOn N X) :=
  {q | ∃ U, IsEvaluationPair P Ω D R ρ j X q U ∧
    HasExplicitConditions P Ω (R.scaledBounds P.β j) j q U}

section API

variable {P : PairSpaceParams N C G} {Ω : ℕ → Finset (Site C.size)}
  {D D' : ℕ → Set (Finset (Site C.size))} {R R' : EvaluationRadii} {ρ ρ' : EvaluationRoots C G}
  {j : ℕ} {X : Finset (Site C.size)} {q : PairOn N X} {U : SupportField G X}

@[simp]
theorem mem_evaluationPairs :
    q ∈ evaluationPairs P Ω D R ρ j X ↔ ∃ U, IsEvaluationPair P Ω D R ρ j X q U :=
  Iff.rfl

/-- `𝔈°_j(X; θρ̄) ⊂ 𝔈°_j(X; ρ̄)`. -/
theorem scaledEvaluationPairs_subset :
    scaledEvaluationPairs P Ω D R ρ j X ⊆ evaluationPairs P Ω D R ρ j X :=
  fun _ ⟨U, h, _⟩ ↦ ⟨U, h⟩

namespace IsEvaluationPair

/-- **The domain of a pair of the set is admissible** at its scale. -/
theorem mem_domains (h : IsEvaluationPair P Ω D R ρ j X q U) : X ∈ D j := by
  induction h with
  | trivial hXD | minimiser hXD | chainRoot hXD | move _ _ hXD | freeField _ _ _ hXD => exact hXD
  | gauge _ _ ih => exact ih

/-- **The domain of a pair of the set is interior** at its scale. -/
theorem isInteriorDomain (h : IsEvaluationPair P Ω D R ρ j X q U) : IsInteriorDomain C Ω j X := by
  induction h with
  | trivial _ hX | minimiser _ hX | chainRoot _ hX | move _ _ _ hX | freeField _ _ _ _ hX =>
    exact hX
  | gauge _ _ ih => exact ih

/-- **The scale of a pair of the set is at most `k`.** -/
theorem le_k (h : IsEvaluationPair P Ω D R ρ j X q U) : j ≤ C.k := by
  induction h with
  | trivial _ _ hj | minimiser _ _ hj | chainRoot _ _ hj => exact hj
  | move hij _ _ _ _ _ _ ih => omega
  | freeField _ hij _ _ _ _ _ _ _ ih => omega
  | gauge _ _ ih => exact ih

/-- **A pair of the set satisfies the explicit conditions with the radii `ρ⁺`** (Core
`def:evaluation-pairs`), with the gauge field of its base: they are asked of every formation, the
trivial pair satisfies them (`isLayerPairRep_trivial_plusBounds`), and they are invariant under the
`G`-transforms (`IsLayerPairRep.gauge`). -/
theorem hasExplicitConditions (h : IsEvaluationPair P Ω D R ρ j X q U) :
    HasExplicitConditions P Ω (R.plusBounds P.β j) j q U := by
  induction h with
  | trivial => exact ⟨0, 0, isLayerPairRep_trivial_plusBounds P.β_pos.le P.β_lt_one.le P.Br_nonneg⟩
  | minimiser _ _ _ _ h | chainRoot _ _ _ _ h | move _ _ _ _ _ _ h
  | freeField _ _ _ _ _ _ _ _ h => exact h
  | gauge h u ih => exact ih.gauge h.le_k u

/-- **A pair of the set lies in the space of several scales** `𝔘̃^c_j(X; ρ₀, ρ₁)` (Core
`def:evaluation-pairs`: "the explicit conditions are the conditions of the space of
`def:pair-space-layers`"). -/
theorem mem_layerPairSpace (h : IsEvaluationPair P Ω D R ρ j X q U) :
    q ∈ layerPairSpace P Ω j X R.ρ₀ R.ρ₁ :=
  let ⟨_, _, hA⟩ := h.hasExplicitConditions
  hA.mem_layerPairSpace_of_plusBounds

/-- **The sets grow with the admissible domains, the radii and the roots** (Core
`def:evaluation-pairs`): every condition of a formation is a bound by the radii, and the roots of
`ρ` are roots of `ρ'`. -/
theorem mono (h : IsEvaluationPair P Ω D R ρ j X q U) (hD : ∀ i, D i ⊆ D' i) (hR : R ≤ R')
    (hρ : ρ ≤ ρ') : IsEvaluationPair P Ω D' R' ρ' j X q U := by
  induction h with
  | trivial hXD hX hj => exact .trivial (hD _ hXD) hX hj
  | minimiser hXD hX hj hr h =>
    exact .minimiser (hD _ hXD) hX hj (hρ.1 _ _ hr) (h.mono_plusBounds hR)
  | chainRoot hXD hX hj hr h =>
    exact .chainRoot (hD _ hXD) hX hj (EvaluationRoots.chainRestrict_mono hρ _ _ hr)
      (h.mono_plusBounds hR)
  | move hij hXX' hXD hX _ hm h ih =>
    exact .move hij hXX' (hD _ hXD) hX ih (hm.mono (hR.2.2.1 _)) (h.mono_plusBounds hR)
  | freeField A hij hXX' hXD hX _ hr hf h ih =>
    exact .freeField A hij hXX' (hD _ hXD) hX ih (hr.mono hρ)
      (hf.mono (hR.2.2.1 _) (EvaluationRadii.ρ₀_div_CJ_le_of_le hR _)) (h.mono_plusBounds hR)
  | gauge _ u ih => exact .gauge ih u

end IsEvaluationPair

/-- **The trivial pair** is a pair of `𝔈°_j(X; θρ̄)` on an admissible interior domain (Core
`def:evaluation-pairs`(i)). -/
theorem trivial_mem_scaledEvaluationPairs (hXD : X ∈ D j) (hX : IsInteriorDomain C Ω j X)
    (hj : j ≤ C.k) : (PairOn.trivial : PairOn N X) ∈ scaledEvaluationPairs P Ω D R ρ j X :=
  ⟨1, .trivial hXD hX hj, 0, 0, isLayerPairRep_trivial_scaledBounds P.β_lt_one.le P.Br_nonneg⟩

/-- **The trivial pair** is a pair of `𝔈°_j(X; ρ̄)` on an admissible interior domain. -/
theorem trivial_mem_evaluationPairs (hXD : X ∈ D j) (hX : IsInteriorDomain C Ω j X)
    (hj : j ≤ C.k) : (PairOn.trivial : PairOn N X) ∈ evaluationPairs P Ω D R ρ j X :=
  scaledEvaluationPairs_subset (trivial_mem_scaledEvaluationPairs hXD hX hj)

/-- **The sets are invariant under the gauge transformations with values in `G`** (Core
`def:evaluation-pairs`(i), the simultaneous `G`-transforms). -/
theorem PairOn.gauge_mem_evaluationPairs (hq : q ∈ evaluationPairs P Ω D R ρ j X)
    (u : Site C.size → G.carrier) :
    q.gauge (fun x ↦ (u x : GLN)) ∈ evaluationPairs P Ω D R ρ j X :=
  let ⟨U, h⟩ := hq
  ⟨U.gauge u, h.gauge u⟩

/-- **The sets `𝔈°_j(X; θρ̄)` are invariant under the gauge transformations with values in
`G`.** -/
theorem PairOn.gauge_mem_scaledEvaluationPairs (hq : q ∈ scaledEvaluationPairs P Ω D R ρ j X)
    (u : Site C.size → G.carrier) :
    q.gauge (fun x ↦ (u x : GLN)) ∈ scaledEvaluationPairs P Ω D R ρ j X :=
  let ⟨U, h, hs⟩ := hq
  ⟨U.gauge u, h.gauge u, hs.gauge h.le_k u⟩

/-- **The sets `𝔈°_j(X; ρ̄)` lie in the spaces of several scales** `𝔘̃^c_j(X; ρ₀, ρ₁)`. -/
theorem evaluationPairs_subset_layerPairSpace :
    evaluationPairs P Ω D R ρ j X ⊆ layerPairSpace P Ω j X R.ρ₀ R.ρ₁ :=
  fun _ ⟨_, h⟩ ↦ h.mem_layerPairSpace

/-- **The sets grow with the admissible domains, the radii and the roots.** -/
theorem evaluationPairs_mono (hD : ∀ i, D i ⊆ D' i) (hR : R ≤ R') (hρ : ρ ≤ ρ') :
    evaluationPairs P Ω D R ρ j X ⊆ evaluationPairs P Ω D' R' ρ' j X :=
  fun _ ⟨U, h⟩ ↦ ⟨U, h.mono hD hR hρ⟩

/-- **The sets `𝔈°_j(X; θρ̄)` grow with the admissible domains, the radii and the roots.** -/
theorem scaledEvaluationPairs_mono (hD : ∀ i, D i ⊆ D' i) (hR : R ≤ R') (hρ : ρ ≤ ρ') :
    scaledEvaluationPairs P Ω D R ρ j X ⊆ scaledEvaluationPairs P Ω D' R' ρ' j X :=
  fun _ ⟨U, h, hs⟩ ↦ ⟨U, h.mono hD hR hρ, hs.mono_scaledBounds hR⟩

end API

/-! ### Restriction: `prop:deep-membership` -/

/-- **Constant radii satisfy `eq:deep-restriction`** (Core, the last statement of
`prop:deep-membership`): for `L ≥ 2` and `j < m`, `L^{-(m-j)} ρ̄_l ≤ θ ρ̄_l`, as `θ ≥ ½`. -/
theorem EvaluationRadii.IsConstant.deepRestriction {R : EvaluationRadii} (hR : R.IsConstant)
    {L : ℕ} (hL : 2 ≤ L) {j m : ℕ} (hjm : j < m) :
    ((L : ℝ) ^ (m - j))⁻¹ * R.ρ₀ m ≤ R.θ * R.ρ₀ j ∧
      ((L : ℝ) ^ (m - j))⁻¹ * R.ρ₁ m ≤ R.θ * R.ρ₁ j := by
  have h2 : (2 : ℝ) ≤ (L : ℝ) ^ (m - j) :=
    calc (2 : ℝ) ≤ (L : ℝ) ^ 1 := by rw [pow_one]; exact_mod_cast hL
      _ ≤ (L : ℝ) ^ (m - j) := pow_le_pow_right₀ (by norm_cast; omega) (by omega)
  have hθ : ((L : ℝ) ^ (m - j))⁻¹ ≤ R.θ :=
    (inv_anti₀ (by norm_num) h2).trans (by linarith [R.half_le_θ])
  obtain ⟨hm₀, hm₁, -⟩ := hR m
  obtain ⟨hj₀, hj₁, -⟩ := hR j
  rw [hm₀, hj₀, hm₁, hj₁]
  exact ⟨mul_le_mul_of_nonneg_right hθ (R.ρ₀_pos 0).le,
    mul_le_mul_of_nonneg_right hθ (R.ρ₁_pos 0).le⟩

end WilsonLoop

end CoreLean
