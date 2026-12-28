module

public import CoreLean.WilsonLoop.Core.InteriorEvaluationPairs
public import CoreLean.WilsonLoop.Core.LogMoveField

/-!
# The pairs of the constructions — the sets `𝔈_j(X; ρ)` and `𝔈_j(X; θρ)`

The terms of a density are read at the pairs of the sets `𝔈_j(X; θρ) ⊂ 𝔈_j(X; ρ)` of Core
`def:evaluation-pairs` (`Continuum Limit Drafts/BALABAN_CORE.tex`): on the domains `X ∈ 𝐃_j` of the
terms at the scale `j`, with the layers of the label, the pairs which satisfy the explicit
conditions (E1)–(E4) with the radii `ρ⁺` (with `θρ` for the smaller set) and are obtained by
finitely many formations of five kinds:

* (i) *minimisers*: the trivial pair, and the first representatives of the minimisers `U(B)`;
* (ii) *configurations of a chain*: the restrictions of the pairs of the frames of the chain of an
  `𝐑`-operation of an order `n ≥ j`, formed over a pair of `𝔈_n(Y; θρ)` in whose formation no
  chain of an order at most `n` occurs (`def:chain-entries`, `prop:third-pair`);
* (iii) *moved pairs* over the restriction of a pair of `𝔈_{i+1}(X'; ρ)`, `i ≥ j`;
* (iv) *pairs with a free field* over the restriction of a pair of the kind (i) or (ii) of
  `𝔈_i(X'; ρ)`;
* (v) *twisted pairs* `(𝐔^s, Ad_s 𝐉)`, `s = e^{iλ}`, over the restriction of a pair of one of the
  kinds (i)–(iv) of `𝔈_i(X'; ρ)`;

and their simultaneous `G`-transforms.  Every pair carries the gauge field `U` of its base, its base
`W` and its *field of the move* `𝔄`, with `𝐔 = e^{ia₀𝔄} W`: `𝔄 = 0` for the kinds (i) and (ii), and
`e^{ia₀𝔄'} = e^{ia₀𝐀} e^{ia₀𝔄}` for a formation of the kinds (iii)–(v) by the field `𝐀`.  The pairs
of the kinds (iv) and (v) belong to a set only if the current `J(W)` of the base satisfies (E4)
with the factors of that set.

## Main definitions

* `CoreLean.WilsonLoop.ConstructionKind`: the five kinds.
* `CoreLean.WilsonLoop.PairOn.base`, `PairOn.basePair`: the base `W = e^{-ia₀𝔄}𝐔` of a pair with
  the field of the move `𝔄`, and the pair `(W, J(W))`.
* `CoreLean.WilsonLoop.IsMoveFieldProduct`: `e^{ia₀𝔄'} = e^{ia₀𝐀} e^{ia₀𝔄}` on the bonds of `X`.
* `CoreLean.WilsonLoop.HasLayerDivergenceConditions`: the condition (E4) alone;
  `HasBaseCurrentConditions`: (E4) for the current of the base.
* `CoreLean.WilsonLoop.ConstructionClasses`: the classes of the roots of the kind (i), of the
  configurations of the chains (kind (ii)) and of the twists (kind (v)), which later sections
  construct; a complete lattice, order-isomorphic to the triples of families of sets
  (`ConstructionClasses.orderIsoTriple`).
* `CoreLean.WilsonLoop.PairOn.IsStep`: the formations (iii), (iv) and (v), each with its own
  conditions; `CoreLean.WilsonLoop.IsStage`: the conditions which these three kinds have in common;
  `CoreLean.WilsonLoop.IsFormedAt`: the part of them which the chains (ii) have as well.
* `CoreLean.WilsonLoop.IsConstructionPair`: the pair, with the gauge field of its base and its field
  of the move, is a pair of `𝔈_j(X; ρ)` of the given kind, the least order of a chain in its
  formation being `o`.
* `CoreLean.WilsonLoop.constructionPairs`, `CoreLean.WilsonLoop.scaledConstructionPairs`: the sets
  `𝔈_j(X; ρ)` and `𝔈_j(X; θρ)`.

## Main statements

* `IsConstructionPair.hasExplicitConditions`: the explicit conditions with the radii `ρ⁺`.
* `IsConstructionPair.moveField_eq_zero`: the field of the move of a pair of the kinds (i) and (ii)
  is zero (so these pairs satisfy the anchor condition `eq:anchor-move`).
* `IsConstructionPair.mono`, `constructionPairs_mono`: monotonicity in the domains, the radii and
  the classes; `scaledConstructionPairs_subset`: `𝔈_j(X; θρ) ⊂ 𝔈_j(X; ρ)`;
  `trivial_mem_scaledConstructionPairs`, `PairOn.gauge_mem_constructionPairs`.

## Implementation notes

* **The classes are parameters** (`ConstructionClasses`), as the class `𝓡` of the maintainers'
  `EvalPair 𝓡` (`Core/EvaluationPairs.lean`) and the roots `EvaluationRoots` of the sets `𝔈°`: the
  minimisers of the kind (i) with the conditions of `def:evaluation-pairs`(i), the configurations of
  the chains (`def:chain-entries`, `prop:third-pair`, `prop:third-pair-base`) and the twists of
  `lem:twist-interpolation` are constructed in later sections.  The rule of `EvaluationRoots`
  applies: analytic statements on these sets only for the concrete classes or under a named
  comparison with them, never with `∃` over the classes; `∀` for the structural lemmas.
* **The label is an index.**  In the formations (ii)–(v) the sequence of the label of the new pair
  is contained in that of the pair over which it is formed (`def:evaluation-pairs`, "the labels are
  nested"), up to the scale of the new pair.
* **The least order of a chain** in the formation, `o : ℕ∞` (`⊤` if there is none), is an index, so
  that the kind (ii) asks "no chain of an order of at most `n`" of the pair over which the chain is
  formed.  The kinds are an index, so that the kinds (iv) and (v) ask the kind of the pair over
  which they are formed.
* **The conditions of a stage are stated once**, by `PairOn.IsStep`, `IsStage` and `IsFormedAt`.
  Three inductive predicates follow the formations and quote them: `IsConstructionPair`, with the
  real point `HasRealPoint` (`Core/ConstructionRealPoint.lean`), and along a parameter
  `IsConstructionFamily`.  So a change of a condition is made here for all three.
* **The base** is not recorded: it is `W = e^{-ia₀𝔄}𝐔` (`PairOn.base`), continued off `X` with the
  configuration of the pair continued by `1`; the conditions read its current at the interior bonds
  of `X` only (`current_congr_of_eqOnBondsIn`).
* The sets are defined pointwise, with the conditions of every stage at the single pair; the
  families along which the Core imposes them are `IsConstructionFamily`
  (`Core/ConstructionFamilies.lean`), as `IsEvaluationFamily` is for the sets `𝔈°`.

## References

* Core `def:evaluation-pairs`, `eq:layer-factor-plus`, `lem:base-current`, `def:chain-entries`,
  `prop:third-pair`, `lem:membership-twist`, `lem:twist-interpolation`, `eq:anchor-move`,
  `def:other-terms`(iii).
-/

@[expose] public section

open Finset Complex

noncomputable section

namespace CoreLean

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

namespace WilsonLoop

/-! ### The kinds -/

/-- **The five kinds of the pairs of the constructions** (Core `def:evaluation-pairs`(i)–(v)). -/
inductive ConstructionKind
  /-- (i) the minimisers, and the trivial pair. -/
  | minimiser
  /-- (ii) the configurations of a chain. -/
  | chain
  /-- (iii) the moved pairs. -/
  | moved
  /-- (iv) the pairs with a free field. -/
  | freeField
  /-- (v) the twisted pairs. -/
  | twisted
  deriving DecidableEq

namespace ConstructionKind

/-- The kinds (i) and (ii), over which the free fields are formed and whose field of the move is
zero. -/
def IsRoot (κ : ConstructionKind) : Prop := κ = minimiser ∨ κ = chain

/-- The kinds (iv) and (v), whose pairs ask the condition (E4) of the current of their base
(`lem:base-current`). -/
def ReadsBaseCurrent (κ : ConstructionKind) : Prop := κ = freeField ∨ κ = twisted

end ConstructionKind

/-! ### The base and the field of the move -/

namespace PairOn

variable {n : ℕ} [NeZero n] {G : GaugeGroup N} {X : Finset (Site n)}

/-- **The base** `W = e^{-ia𝔄}𝐔` of a pair with the field of the move `𝔄` (Core
`def:evaluation-pairs`: "`𝐔 = e^{ia₀𝔄} W`"), as a configuration on the torus; off the bonds of `X`
it continues the configuration of the pair by `1`. -/
def base (a : ℂ) (q : PairOn N X) (𝔄 : Form1 N n) : Config N n :=
  expMul a (-𝔄) q.toConfig

/-- **The pair `(W, J(W))` of the base** on the bonds of `X`. -/
def basePair (a : ℂ) (hG : G.LieInput) (q : PairOn N X) (𝔄 : Form1 N n) : PairOn N X :=
  ofCurrent a hG X (q.base a 𝔄)

/-- The base of a pair with the field of the move zero is its configuration. -/
@[simp]
theorem base_zero (a : ℂ) (q : PairOn N X) : q.base a 0 = q.toConfig := by
  simp [base]

end PairOn

variable {C : CubeSystem} {G : GaugeGroup N}

/-! ### The condition (E4) -/

section E4

variable [NeZero N]

/-- **The condition (E4)** of Core `def:evaluation-pairs` for a second entry `J` on the bonds of
`X`, with the gauge field `U`, at the scale `j` with the layers of the label `Ω` and the bounds
`bd`: `J = D^*_U K + D_U ψ + p` at the interior bonds of `X`, with forms whose five numbers of
`eq:local-divergence-size` on the layer `X_m` are at most `bd.size m` (the condition `forms`, `size`
of `IsLayerPairRep`). -/
def HasLayerDivergenceConditions (P : PairSpaceParams N C G) (Ω : ℕ → Finset (Site C.size))
    (bd : LayerBounds) (j : ℕ) {X : Finset (Site C.size)} (U : SupportField G X)
    (J : bondsIn X → Mat) : Prop :=
  ∃ F : SecondEntryForms N C.size, F.IsFormOf G (C.spacing 0) (U.extend 1).toConfig X J ∧
    ∀ m ≤ j, F.IsOfSizeOn (U.extend 1).toConfig X (layerOf Ω j X m) m P.βd (bd.size m)

/-- **(E4) for the current of the base** (Core `def:evaluation-pairs`, `lem:base-current`): the
current `J(W)` of the base `W = e^{-ia₀𝔄}𝐔` of the pair satisfies (E4) for the scale `j` on `X`
with the gauge field `U` of the base and the bounds `bd`. -/
def HasBaseCurrentConditions (P : PairSpaceParams N C G) (Ω : ℕ → Finset (Site C.size))
    (bd : LayerBounds) (j : ℕ) {X : Finset (Site C.size)} (q : PairOn N X) (U : SupportField G X)
    (𝔄 : Form1 N C.size) : Prop :=
  HasLayerDivergenceConditions P Ω bd j U (q.basePair ((C.spacing 0 : ℝ) : ℂ) P.setting.hG 𝔄).J

variable {P : PairSpaceParams N C G} {Ω : ℕ → Finset (Site C.size)} {bd bd' : LayerBounds}
  {j : ℕ} {X : Finset (Site C.size)} {q : PairOn N X} {U : SupportField G X}
  {J : bondsIn X → Matrix (Fin N) (Fin N) ℂ}

/-- (E4) weakens as the bounds grow. -/
theorem HasLayerDivergenceConditions.mono (h : HasLayerDivergenceConditions P Ω bd j U J)
    (hbd : bd.LeUpTo j bd') : HasLayerDivergenceConditions P Ω bd' j U J := by
  obtain ⟨F, hF, hs⟩ := h
  exact ⟨F, hF, fun m hm ↦ (hs m hm).mono_const (hbd m hm).2.1⟩

/-- (E4) of the current of the base weakens as the bounds grow. -/
theorem HasBaseCurrentConditions.mono {𝔄 : Form1 N C.size}
    (h : HasBaseCurrentConditions P Ω bd j q U 𝔄) (hbd : bd.LeUpTo j bd') :
    HasBaseCurrentConditions P Ω bd' j q U 𝔄 :=
  HasLayerDivergenceConditions.mono (P := P) (U := U) h hbd

/-- **The explicit conditions contain (E4)** for the second entry of the pair. -/
theorem HasExplicitConditions.hasLayerDivergenceConditions
    (h : HasExplicitConditions P Ω bd j q U) : HasLayerDivergenceConditions P Ω bd j U q.J :=
  let ⟨_, F, hA⟩ := h
  ⟨F, hA.forms, hA.size⟩

end E4

/-! ### The classes of the roots, of the chains and of the twists -/

variable (C G) in
/-- **The classes of the formations of the kinds (i), (ii) and (v)** of Core `def:evaluation-pairs`,
which later sections of the Core construct:

* `minimiser Ω j X`: the roots of the kind (i) on `X` at the scale `j` for the label `Ω` other than
  the trivial pair, with the gauge fields of their bases: the restrictions to `X` of the first
  representatives `(W₀, J(W₀))`, `W₀ = e^{ia₀ℋ(𝔟_B)}U₀`, of the minimisers `U(B)` with the
  conditions of `def:evaluation-pairs`(i) (their base is `W₀`, their field of the move zero);
* `chain Ω' n Y q₀ U₀ 𝔄₀ Y₁`: the pairs `(W_i, 𝕁_{W_i})` on the domain `Y₁` of the frames of the
  chains of the `𝐑`-operations of the order `n` of a term with the label `Ω'`, formed over the pair
  `q₀` on `Y` with the gauge field `U₀` and the field of the move `𝔄₀` (`def:chain-entries`;
  `(R, 𝕁_R)` of `prop:third-pair`, its transform by `u♭` of `prop:third-pair-base`, and the pair of
  the plain chain of `lem:chain-far`), with their gauge fields (their base is `W_i`, `R`, `R^{u♭}`
  or `W^p_1`, their field of the move zero);
* `twist i X U`: the `0`-forms `λ` of the twists `s = e^{iλ}` admitted at the scale `i` on `X` with
  the gauge field `U`, those with the bounds of `lem:twist-interpolation` on each supporting block
  of the sites of `X`.

For `lem:base-current`(ii), `ConstructionClasses.HasRootCurrents` requires that the second
entries of the minimiser and chain roots agree with the currents of their configurations
at the interior bonds. It imposes no condition on the twists. Once the classes of the Core
are defined, it remains to prove `HasRootCurrents` for those classes.

**No statement may quantify `∃ 𝓚`** (or use `⊥` or `⊤`) in the place of the classes of the Core.
The classes form a complete lattice whose extremes are degenerate: with `⊥` the kind (i) is only
the trivial pair and the kinds (ii) and (v) are empty, with `⊤` every pair with the explicit
conditions is a root.  A statement on the sets
`𝔈_j(X; ρ)` holds for all classes, or compares them with the classes of the Core: `𝓚_Core ≤ 𝓚` for
a statement that a domain contains the sets, `𝓚 ≤ 𝓚_Core` for a statement that a pair lies in
them. -/
@[ext]
structure ConstructionClasses where
  /-- The roots of the kind (i) other than the trivial pair. -/
  minimiser : (ℕ → Finset (Site C.size)) → (j : ℕ) → (X : Finset (Site C.size)) →
    Set (PairOn N X × SupportField G X)
  /-- The configurations of the chains, with their gauge fields. -/
  chain : (ℕ → Finset (Site C.size)) → (n : ℕ) → (Y : Finset (Site C.size)) → PairOn N Y →
    SupportField G Y → Form1 N C.size → (Y₁ : Finset (Site C.size)) →
      Set (PairOn N Y₁ × SupportField G Y₁)
  /-- The twists admitted at a scale on a domain, with a gauge field. -/
  twist : (i : ℕ) → (X : Finset (Site C.size)) → SupportField G X → Set (Form0 N C.size)

namespace ConstructionClasses

/-- The three classes as a triple of families of sets. -/
def toTriple (𝓚 : ConstructionClasses C G) :
    ((Ω : ℕ → Finset (Site C.size)) → (j : ℕ) → (X : Finset (Site C.size)) →
        Set (PairOn N X × SupportField G X)) ×
      ((Ω' : ℕ → Finset (Site C.size)) → (n : ℕ) → (Y : Finset (Site C.size)) → PairOn N Y →
        SupportField G Y → Form1 N C.size → (Y₁ : Finset (Site C.size)) →
          Set (PairOn N Y₁ × SupportField G Y₁)) ×
      ((i : ℕ) → (X : Finset (Site C.size)) → SupportField G X → Set (Form0 N C.size)) :=
  (𝓚.minimiser, 𝓚.chain, 𝓚.twist)

/-- The classes of a triple of families of sets. -/
def ofTriple
    (t : ((Ω : ℕ → Finset (Site C.size)) → (j : ℕ) → (X : Finset (Site C.size)) →
        Set (PairOn N X × SupportField G X)) ×
      ((Ω' : ℕ → Finset (Site C.size)) → (n : ℕ) → (Y : Finset (Site C.size)) → PairOn N Y →
        SupportField G Y → Form1 N C.size → (Y₁ : Finset (Site C.size)) →
          Set (PairOn N Y₁ × SupportField G Y₁)) ×
      ((i : ℕ) → (X : Finset (Site C.size)) → SupportField G X → Set (Form0 N C.size))) :
    ConstructionClasses C G :=
  ⟨t.1, t.2.1, t.2.2⟩

theorem toTriple_injective : Function.Injective (toTriple (C := C) (G := G)) := by
  rintro ⟨_, _, _⟩ ⟨_, _, _⟩ h
  simp only [toTriple, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl⟩ := h
  rfl

/-- **The order of the classes**: `𝓚 ≤ 𝓚'` if every root, configuration and twist of `𝓚` is one
of `𝓚'`. -/
instance : LE (ConstructionClasses C G) := ⟨fun 𝓚 𝓚' ↦ 𝓚.toTriple ≤ 𝓚'.toTriple⟩

instance : LT (ConstructionClasses C G) := ⟨fun 𝓚 𝓚' ↦ 𝓚 ≤ 𝓚' ∧ ¬𝓚' ≤ 𝓚⟩

instance : Max (ConstructionClasses C G) := ⟨fun 𝓚 𝓚' ↦ ofTriple (𝓚.toTriple ⊔ 𝓚'.toTriple)⟩

instance : Min (ConstructionClasses C G) := ⟨fun 𝓚 𝓚' ↦ ofTriple (𝓚.toTriple ⊓ 𝓚'.toTriple)⟩

instance : SupSet (ConstructionClasses C G) := ⟨fun s ↦ ofTriple (⨆ 𝓚 ∈ s, toTriple 𝓚)⟩

instance : InfSet (ConstructionClasses C G) := ⟨fun s ↦ ofTriple (⨅ 𝓚 ∈ s, toTriple 𝓚)⟩

instance : Top (ConstructionClasses C G) := ⟨ofTriple ⊤⟩

instance : Bot (ConstructionClasses C G) := ⟨ofTriple ⊥⟩

/-- **The classes form a complete lattice**, that of the triples of families of sets.  Its bottom
`⊥` has no roots other than the trivial pair, no configurations of chains and no twists; its top
`⊤` has every pair as a root, every pair as a configuration of a chain and every `0`-form as a
twist.  Both are degenerate: a statement which quantifies over the classes must compare them with
the classes of the Core (see `ConstructionClasses`). -/
instance : CompleteLattice (ConstructionClasses C G) :=
  toTriple_injective.completeLattice _ Iff.rfl lt_iff_le_not_ge (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ ↦ rfl) (fun _ ↦ rfl) rfl rfl

/-- **The classes are the triples of families of sets**, as ordered types (so as complete
lattices). -/
def orderIsoTriple : ConstructionClasses C G ≃o
    ((Ω : ℕ → Finset (Site C.size)) → (j : ℕ) → (X : Finset (Site C.size)) →
        Set (PairOn N X × SupportField G X)) ×
      ((Ω' : ℕ → Finset (Site C.size)) → (n : ℕ) → (Y : Finset (Site C.size)) → PairOn N Y →
        SupportField G Y → Form1 N C.size → (Y₁ : Finset (Site C.size)) →
          Set (PairOn N Y₁ × SupportField G Y₁)) ×
      ((i : ℕ) → (X : Finset (Site C.size)) → SupportField G X → Set (Form0 N C.size)) where
  toFun := toTriple
  invFun := ofTriple
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

@[simp] theorem orderIsoTriple_apply (𝓚 : ConstructionClasses C G) :
    orderIsoTriple 𝓚 = 𝓚.toTriple := rfl

theorem le_def {𝓚 𝓚' : ConstructionClasses C G} :
    𝓚 ≤ 𝓚' ↔ (∀ Ω j X, 𝓚.minimiser Ω j X ⊆ 𝓚'.minimiser Ω j X) ∧
      (∀ Ω' n Y q U 𝔄 Y₁, 𝓚.chain Ω' n Y q U 𝔄 Y₁ ⊆ 𝓚'.chain Ω' n Y q U 𝔄 Y₁) ∧
      ∀ i X U, 𝓚.twist i X U ⊆ 𝓚'.twist i X U :=
  Iff.rfl

@[simp] theorem bot_minimiser (Ω : ℕ → Finset (Site C.size)) (j : ℕ) (X : Finset (Site C.size)) :
    (⊥ : ConstructionClasses C G).minimiser Ω j X = ∅ := rfl

@[simp] theorem bot_twist (i : ℕ) (X : Finset (Site C.size)) (U : SupportField G X) :
    (⊥ : ConstructionClasses C G).twist i X U = ∅ := rfl

@[simp] theorem bot_chain (Ω' : ℕ → Finset (Site C.size)) (n : ℕ) (Y : Finset (Site C.size))
    (q : PairOn N Y) (U : SupportField G Y) (𝔄 : Form1 N C.size) (Y₁ : Finset (Site C.size)) :
    (⊥ : ConstructionClasses C G).chain Ω' n Y q U 𝔄 Y₁ = ∅ := rfl

@[simp] theorem top_minimiser (Ω : ℕ → Finset (Site C.size)) (j : ℕ) (X : Finset (Site C.size)) :
    (⊤ : ConstructionClasses C G).minimiser Ω j X = Set.univ := rfl

@[simp] theorem top_twist (i : ℕ) (X : Finset (Site C.size)) (U : SupportField G X) :
    (⊤ : ConstructionClasses C G).twist i X U = Set.univ := rfl

@[simp] theorem top_chain (Ω' : ℕ → Finset (Site C.size)) (n : ℕ) (Y : Finset (Site C.size))
    (q : PairOn N Y) (U : SupportField G Y) (𝔄 : Form1 N C.size) (Y₁ : Finset (Site C.size)) :
    (⊤ : ConstructionClasses C G).chain Ω' n Y q U 𝔄 Y₁ = Set.univ := rfl

end ConstructionClasses

/-! ### The sets -/

variable [NeZero N]

/-- **The conditions of `𝔈_j(X; θρ)` beyond those of `𝔈_j(X; ρ)`** (Core `def:evaluation-pairs`):
the explicit conditions with the radii `θρ`, and for a pair of the kind (iv) or (v) the condition
(E4) of the current of its base with these radii. -/
def HasScaledConditions (P : PairSpaceParams N C G) (Ω : ℕ → Finset (Site C.size))
    (R : EvaluationRadii) (κ : ConstructionKind) (j : ℕ) {X : Finset (Site C.size)}
    (q : PairOn N X) (U : SupportField G X) (𝔄 : Form1 N C.size) : Prop :=
  HasExplicitConditions P Ω (R.scaledBounds P.β j) j q U ∧
    (κ.ReadsBaseCurrent → HasBaseCurrentConditions P Ω (R.scaledBounds P.β j) j q U 𝔄)

/-! ### The conditions of a stage -/

/-- **The formations (iii), (iv) and (v)** of Core `def:evaluation-pairs`, each with the conditions
which the Core asks of that kind alone: `p.IsStep P R 𝓚 κ' i V 𝐀 ψ g κ q` says that `q` is a pair
of the kind `κ` formed over `p`, by the field `𝐀` and the `0`-form `ψ` of the scale `i`.  Here `p`,
with the gauge field `V`, is the restriction to `X` of a pair of the kind `κ'` of a set at the scale
`g`.  The conditions which the three kinds have in common are `IsStage`. -/
inductive PairOn.IsStep (P : PairSpaceParams N C G) (R : EvaluationRadii)
    (𝓚 : ConstructionClasses C G) (κ' : ConstructionKind) (i : ℕ) {X : Finset (Site C.size)}
    (p : PairOn N X) (V : SupportField G X) (A : Form1 N C.size) (ψ : Form0 N C.size) :
    ℕ → ConstructionKind → PairOn N X → Prop
  /-- (iii) **Moved pairs**, over a pair of `𝔈_{i+1}(X'; ρ)`: the moved pair `eq:moved-pair` by a
  field `𝐀` and a function `ψ' = ψ` whose five numbers `eq:shift-domain` at the scale `i` are at
  most `ρ_{2,i}`. -/
  | moved {q : PairOn N X} (hm : p.IsMoveBy C P.setting.hG P.βd (R.ρ₂ i) i V q A ψ) :
      IsStep P R 𝓚 κ' i p V A ψ (i + 1) .moved q
  /-- (iv) **Pairs with a free field**, over a pair of the kind (i) or (ii) of `𝔈_i(X'; ρ)`: a field
  `𝐀` of the size `ρ_{2,i}` and a second entry of the size `ρ_{0,i}/C_J` at the scale `i`.  The
  `0`-form is not read. -/
  | freeField {q : PairOn N X} (hκ : κ'.IsRoot)
      (hf : p.IsFreeFieldPair C G P.βd (R.ρ₂ i) (R.ρ₀ i / R.CJ) i V q A) :
      IsStep P R 𝓚 κ' i p V A ψ i .freeField q
  /-- (v) **Twisted pairs** `(𝐔^s, Ad_s 𝐉)`, `s = e^{iλ}`, over a pair of one of the kinds (i)–(iv)
  of `𝔈_i(X'; ρ)`: the `0`-form `λ = ψ` is an admitted twist, and `𝐔^s = e^{ia₀𝐀}𝐔` for a field `𝐀`
  with values in `𝔤^c` of the size `ρ_{2,i}`. -/
  | twisted (hκ : κ' ≠ .twisted) (hlam : ψ ∈ 𝓚.twist i X V)
      (hU : ∀ b, (p.gauge fun x ↦ expU (I • ψ x)).U b =
        expU ((I * C.spacing 0) • A b.1.1 b.1.2) * p.U b)
      (hA : ∀ b ∈ bondsIn X, A b.1 b.2 ∈ G.lieC)
      (hsize : IsFieldOfSize C.toScales (V.extend 1).toConfig X i (R.ρ₂ i) A) :
      IsStep P R 𝓚 κ' i p V A ψ i .twisted (p.gauge fun x ↦ expU (I • ψ x))

/-- **The conditions of a pair which is formed over another one**, in the kinds (ii)–(v) of Core
`def:evaluation-pairs`: the pair `q` on `X ∈ D j`, with the gauge field `V`, is formed at a scale
`i ≥ j` over a pair for the label `Ω'`, which contains the label `Ω` up to the scale `j` ("the
labels are nested"), and satisfies the explicit conditions with the radii `ρ⁺`. -/
structure IsFormedAt (P : PairSpaceParams N C G) (D : ℕ → Set (Finset (Site C.size)))
    (R : EvaluationRadii) (Ω' Ω : ℕ → Finset (Site C.size)) (i j : ℕ) {X : Finset (Site C.size)}
    (q : PairOn N X) (V : SupportField G X) : Prop where
  /-- The scale of the pair is at most that of the formation. -/
  le : j ≤ i
  /-- The labels are nested. -/
  label : ∀ l ≤ j, Ω l ⊆ Ω' l
  /-- The domain is admissible. -/
  dom : X ∈ D j
  /-- The explicit conditions with the radii `ρ⁺`. -/
  explicit : HasExplicitConditions P Ω (R.plusBounds P.β j) j q V

/-- **The conditions which the kinds (iii)–(v) of Core `def:evaluation-pairs` have in common**:
those of `IsFormedAt`; the field of the move `𝔄` of the new pair is that of the formation by `𝐀`
over a pair with the field of the move `𝔄'`, on the bonds of `X` the logarithm of
`e^{ia₀𝐀}e^{ia₀𝔄'}` (`IsLogMoveField`); and "a pair of the kind (iv) or (v) belongs to a set
only if the current of its base satisfies (E4)", here with the radii `ρ⁺`, which is not asked of the
kind (iii). -/
structure IsStage (P : PairSpaceParams N C G) (D : ℕ → Set (Finset (Site C.size)))
    (R : EvaluationRadii) (κ : ConstructionKind) (Ω' Ω : ℕ → Finset (Site C.size)) (i j : ℕ)
    {X : Finset (Site C.size)} (A 𝔄' 𝔄 : Form1 N C.size) (q : PairOn N X) (V : SupportField G X) :
    Prop extends IsFormedAt P D R Ω' Ω i j q V where
  /-- The field of the move. -/
  field : IsLogMoveField (C.spacing 0) X A 𝔄' 𝔄
  /-- (E4) of the current of the base, for the kinds (iv) and (v). -/
  base : κ.ReadsBaseCurrent → HasBaseCurrentConditions P Ω (R.plusBounds P.β j) j q V 𝔄

section Stage

variable {P : PairSpaceParams N C G} {D D' : ℕ → Set (Finset (Site C.size))}
  {R R' : EvaluationRadii} {𝓚 𝓚' : ConstructionClasses C G} {κ κ' : ConstructionKind}
  {Ω' Ω : ℕ → Finset (Site C.size)} {g i j : ℕ} {X : Finset (Site C.size)} {p q : PairOn N X}
  {V : SupportField G X} {A 𝔄' 𝔄 : Form1 N C.size} {ψ : Form0 N C.size}

/-- The pair over which a step is formed belongs to a set at a scale of at least that of the
step. -/
theorem PairOn.IsStep.le (h : p.IsStep P R 𝓚 κ' i V A ψ g κ q) : i ≤ g := by
  cases h
  · exact i.le_succ
  · exact le_rfl
  · exact le_rfl

/-- The first entry of the pair of a step is `e^{ia₀𝐀}𝐔` (Core `def:evaluation-pairs`(iii)–(v)). -/
theorem PairOn.IsStep.U_eq (h : p.IsStep P R 𝓚 κ' i V A ψ g κ q) :
    ∀ b, q.U b = expU ((I * C.spacing 0) • A b.1.1 b.1.2) * p.U b := by
  cases h with
  | moved hm => exact hm.eq ▸ PairOn.move_U (hG := P.setting.hG) _ A ψ
  | freeField _ hf => exact hf.U_eq
  | twisted _ _ hU => exact hU

/-- A step remains one for larger radii and classes. -/
theorem PairOn.IsStep.mono (h : p.IsStep P R 𝓚 κ' i V A ψ g κ q) (hR : R ≤ R') (h𝓚 : 𝓚 ≤ 𝓚') :
    p.IsStep P R' 𝓚' κ' i V A ψ g κ q := by
  cases h with
  | moved hm => exact .moved (hm.mono (hR.2.2.1 _))
  | freeField hκ hf =>
    exact .freeField hκ (hf.mono (hR.2.2.1 _) (EvaluationRadii.ρ₀_div_CJ_le_of_le hR _))
  | twisted hκ hlam hU hA hs =>
    exact .twisted hκ (h𝓚.2.2 _ _ _ hlam) hU hA (hs.mono_const (hR.2.2.1 _))

/-- The conditions of a formation weaken as the domains and the radii grow. -/
theorem IsFormedAt.mono (h : IsFormedAt P D R Ω' Ω i j q V) (hD : ∀ i, D i ⊆ D' i)
    (hR : R ≤ R') : IsFormedAt P D' R' Ω' Ω i j q V :=
  ⟨h.le, h.label, hD _ h.dom, h.explicit.mono_plusBounds hR⟩

/-- The conditions of a stage weaken as the domains and the radii grow. -/
theorem IsStage.mono (h : IsStage P D R κ Ω' Ω i j A 𝔄' 𝔄 q V) (hD : ∀ i, D i ⊆ D' i)
    (hR : R ≤ R') : IsStage P D' R' κ Ω' Ω i j A 𝔄' 𝔄 q V :=
  ⟨h.toIsFormedAt.mono hD hR, h.field, fun hκ ↦ (h.base hκ).mono
    (EvaluationRadii.plusBounds_leUpTo_of_le hR P.β_pos.le P.β_lt_one.le)⟩

end Stage

/-! ### The pairs -/

/-- **The pairs of the constructions** `𝔈_j(X; ρ)` (Core `def:evaluation-pairs`):
`IsConstructionPair P D R 𝓚 o κ Ω j X q U 𝔄` says that `q`, with the gauge field `U` of its base and
the field of the move `𝔄`, is a pair of `𝔈_j(X; ρ)` of the kind `κ` for the label `Ω`, the least
order of a chain in its formation being `o` (`⊤` if there is none), for the radii `R`, the domains
`D` and the classes `𝓚`.  Every pair lies on a domain `X ∈ D j`, `j ≤ k`, and satisfies the explicit
conditions with the radii `ρ⁺` with the gauge field of its base; it is

* `trivial`, `minimiser`: the trivial pair, with the gauge field `1`, or a root of the kind (i);
  the field of the move is zero;
* `chain`: the restriction to `X` of a configuration `(q, U)` on `Y₁` of the chain of an operation
  of the order `n ≥ j`, formed over a pair `q₀` of `𝔈_n(Y; θρ)` for a label `Ω'` containing `Ω`, in
  whose formation every chain has an order `> n`; the field of the move is zero;
* `step`: a pair of one of the kinds (iii), (iv) and (v), formed over the restriction to `X` of a
  pair of `𝔈_g(X'; ρ)`.  What the Core asks of each kind, and the scale `g`, are in the constructors
  `moved`, `freeField` and `twisted` of `PairOn.IsStep`; the conditions which the kinds have in
  common, with the field of the move, are in `IsStage`;
* `gauge`: the simultaneous `G`-transform of a pair, of its gauge field and of its field of the
  move.

In the kinds (iii)–(v) the gauge field is the restriction of that of the pair over which the pair is
formed.  `HasRealPoint` and `IsConstructionFamily` have the same constructors, with the same
conditions. -/
inductive IsConstructionPair (P : PairSpaceParams N C G) (D : ℕ → Set (Finset (Site C.size)))
    (R : EvaluationRadii) (𝓚 : ConstructionClasses C G) :
    ℕ∞ → ConstructionKind → (ℕ → Finset (Site C.size)) → (j : ℕ) → (X : Finset (Site C.size)) →
      PairOn N X → SupportField G X → Form1 N C.size → Prop
  | trivial {Ω : ℕ → Finset (Site C.size)} {j : ℕ} {X : Finset (Site C.size)} (hXD : X ∈ D j)
      (hj : j ≤ C.k) :
      IsConstructionPair P D R 𝓚 ⊤ .minimiser Ω j X PairOn.trivial 1 0
  | minimiser {Ω : ℕ → Finset (Site C.size)} {j : ℕ} {X : Finset (Site C.size)} {q : PairOn N X}
      {U : SupportField G X} (hXD : X ∈ D j) (hj : j ≤ C.k) (hr : (q, U) ∈ 𝓚.minimiser Ω j X)
      (h : HasExplicitConditions P Ω (R.plusBounds P.β j) j q U) :
      IsConstructionPair P D R 𝓚 ⊤ .minimiser Ω j X q U 0
  | chain {o₀ : ℕ∞} {κ₀ : ConstructionKind} {Ω' Ω : ℕ → Finset (Site C.size)} {n j : ℕ}
      {Y Y₁ X : Finset (Site C.size)} {q₀ : PairOn N Y} {U₀ : SupportField G Y}
      {𝔄₀ : Form1 N C.size} {q : PairOn N Y₁} {U : SupportField G Y₁}
      (h₀ : IsConstructionPair P D R 𝓚 o₀ κ₀ Ω' n Y q₀ U₀ 𝔄₀)
      (hs₀ : HasScaledConditions P Ω' R κ₀ n q₀ U₀ 𝔄₀) (ho : (n : ℕ∞) < o₀)
      (hc : (q, U) ∈ 𝓚.chain Ω' n Y q₀ U₀ 𝔄₀ Y₁) (hXY : X ⊆ Y₁)
      (h : IsFormedAt P D R Ω' Ω n j (q.restrict hXY) (SupportField.restrict X (U.extend 1))) :
      IsConstructionPair P D R 𝓚 n .chain Ω j X (q.restrict hXY)
        (SupportField.restrict X (U.extend 1)) 0
  | step {o : ℕ∞} {κ' κ : ConstructionKind} {Ω' Ω : ℕ → Finset (Site C.size)} {g i j : ℕ}
      {X' X : Finset (Site C.size)} {q' : PairOn N X'} {U' : SupportField G X'}
      {𝔄' 𝔄 : Form1 N C.size} {q : PairOn N X} (A : Form1 N C.size) (ψ : Form0 N C.size)
      (h' : IsConstructionPair P D R 𝓚 o κ' Ω' g X' q' U' 𝔄') (hXX' : X ⊆ X')
      (hs : (q'.restrict hXX').IsStep P R 𝓚 κ' i (SupportField.restrict X (U'.extend 1)) A ψ g κ q)
      (h : IsStage P D R κ Ω' Ω i j A 𝔄' 𝔄 q (SupportField.restrict X (U'.extend 1))) :
      IsConstructionPair P D R 𝓚 o κ Ω j X q (SupportField.restrict X (U'.extend 1)) 𝔄
  | gauge {o : ℕ∞} {κ : ConstructionKind} {Ω : ℕ → Finset (Site C.size)} {j : ℕ}
      {X : Finset (Site C.size)} {q : PairOn N X} {U : SupportField G X} {𝔄 : Form1 N C.size}
      (h : IsConstructionPair P D R 𝓚 o κ Ω j X q U 𝔄) (u : Site C.size → G.carrier) :
      IsConstructionPair P D R 𝓚 o κ Ω j X (q.gauge fun x ↦ (u x : GLN)) (U.gauge u)
        (AdF1 (fun x ↦ (u x : GLN)) 𝔄)

/-- **The set `𝔈_j(X; ρ)`** (Core `def:evaluation-pairs`): the pairs on the bonds of `X` which, with
some formation (a kind, a least order of its chains, a gauge field of the base and a field of the
move), are pairs of the constructions for the label `Ω`. -/
def constructionPairs (P : PairSpaceParams N C G) (D : ℕ → Set (Finset (Site C.size)))
    (R : EvaluationRadii) (𝓚 : ConstructionClasses C G) (Ω : ℕ → Finset (Site C.size)) (j : ℕ)
    (X : Finset (Site C.size)) : Set (PairOn N X) :=
  {q | ∃ o κ U 𝔄, IsConstructionPair P D R 𝓚 o κ Ω j X q U 𝔄}

/-- **The set `𝔈_j(X; θρ)`** (Core `def:evaluation-pairs`): the pairs of `𝔈_j(X; ρ)` with a
formation which satisfies the explicit conditions with the radii `θρ` and, for the kinds (iv) and
(v), the condition (E4) of the current of the base with these radii. -/
def scaledConstructionPairs (P : PairSpaceParams N C G) (D : ℕ → Set (Finset (Site C.size)))
    (R : EvaluationRadii) (𝓚 : ConstructionClasses C G) (Ω : ℕ → Finset (Site C.size)) (j : ℕ)
    (X : Finset (Site C.size)) : Set (PairOn N X) :=
  {q | ∃ o κ U 𝔄, IsConstructionPair P D R 𝓚 o κ Ω j X q U 𝔄 ∧
    HasScaledConditions P Ω R κ j q U 𝔄}

section API

variable {P : PairSpaceParams N C G} {D D' : ℕ → Set (Finset (Site C.size))}
  {R R' : EvaluationRadii} {𝓚 𝓚' : ConstructionClasses C G} {o : ℕ∞} {κ : ConstructionKind}
  {Ω : ℕ → Finset (Site C.size)} {j : ℕ} {X : Finset (Site C.size)} {q : PairOn N X}
  {U : SupportField G X} {𝔄 : Form1 N C.size}

@[simp]
theorem mem_constructionPairs :
    q ∈ constructionPairs P D R 𝓚 Ω j X ↔ ∃ o κ U 𝔄, IsConstructionPair P D R 𝓚 o κ Ω j X q U 𝔄 :=
  Iff.rfl

@[simp]
theorem mem_scaledConstructionPairs :
    q ∈ scaledConstructionPairs P D R 𝓚 Ω j X ↔ ∃ o κ U 𝔄,
      IsConstructionPair P D R 𝓚 o κ Ω j X q U 𝔄 ∧ HasScaledConditions P Ω R κ j q U 𝔄 :=
  Iff.rfl

/-- `𝔈_j(X; θρ) ⊂ 𝔈_j(X; ρ)`. -/
theorem scaledConstructionPairs_subset :
    scaledConstructionPairs P D R 𝓚 Ω j X ⊆ constructionPairs P D R 𝓚 Ω j X :=
  fun _ ⟨o, κ, U, 𝔄, h, _⟩ ↦ ⟨o, κ, U, 𝔄, h⟩

/-- The conditions with the radii `θρ` grow with the radii. -/
theorem HasScaledConditions.mono (h : HasScaledConditions P Ω R κ j q U 𝔄) (hR : R ≤ R') :
    HasScaledConditions P Ω R' κ j q U 𝔄 :=
  ⟨h.1.mono_scaledBounds hR, fun hκ ↦ (h.2 hκ).mono
    (EvaluationRadii.scaledBounds_leUpTo_of_le hR P.β_lt_one.le)⟩

namespace IsConstructionPair

/-- **The domain of a pair of the set is admissible** at its scale. -/
theorem mem_domains (h : IsConstructionPair P D R 𝓚 o κ Ω j X q U 𝔄) : X ∈ D j := by
  induction h with
  | trivial hXD | minimiser hXD => exact hXD
  | chain _ _ _ _ _ h | step _ _ _ _ _ h => exact h.dom
  | gauge _ _ ih => exact ih

/-- **The scale of a pair of the set is at most `k`.** -/
theorem le_k (h : IsConstructionPair P D R 𝓚 o κ Ω j X q U 𝔄) : j ≤ C.k := by
  induction h with
  | trivial _ hj | minimiser _ hj => exact hj
  | chain _ _ _ _ _ h ih => exact h.le.trans ih
  | step _ _ _ _ hs h ih => exact h.le.trans (hs.le.trans ih)
  | gauge _ _ ih => exact ih

/-- **A pair of the set satisfies the explicit conditions with the radii `ρ⁺`** (Core
`def:evaluation-pairs`), with the gauge field of its base. -/
theorem hasExplicitConditions (h : IsConstructionPair P D R 𝓚 o κ Ω j X q U 𝔄) :
    HasExplicitConditions P Ω (R.plusBounds P.β j) j q U := by
  induction h with
  | trivial => exact ⟨0, 0, isLayerPairRep_trivial_plusBounds P.β_pos.le P.β_lt_one.le P.Br_nonneg⟩
  | minimiser _ _ _ h => exact h
  | chain _ _ _ _ _ h | step _ _ _ _ _ h => exact h.explicit
  | gauge h u ih => exact ih.gauge h.le_k u

/-- **The field of the move of a pair of the kind (i) or (ii) is zero** (Core
`def:evaluation-pairs`(i), (ii); `eq:anchor-move`: "the pairs of the kinds (i) and (ii), whose field
of the move is zero, satisfy it"). -/
theorem moveField_eq_zero (h : IsConstructionPair P D R 𝓚 o κ Ω j X q U 𝔄) (hκ : κ.IsRoot) :
    𝔄 = 0 := by
  induction h with
  | trivial | minimiser | chain => rfl
  | step _ _ _ _ hs => cases hs <;> simp [ConstructionKind.IsRoot] at hκ
  | gauge _ u ih =>
    rw [ih hκ]
    funext μ x
    simp [AdF1, Ad]

/-- **The field of the move of a pair of the set is the logarithm of its exponential** on the bonds
of `X`: it is a field of the move of the formation by the zero field over the pair.  So the
restriction of a pair, which is its move by zero (`IsConstructionPair.restrict_of_le`), keeps the
field of the move, without a bound of it. -/
theorem isLogMoveField_zero (h : IsConstructionPair P D R 𝓚 o κ Ω j X q U 𝔄) :
    IsLogMoveField (C.spacing 0) X 0 𝔄 𝔄 := by
  induction h with
  | trivial | minimiser | chain => exact WilsonLoop.isLogMoveField_zero _ _
  | step _ _ _ _ _ h => exact h.field.zero_left
  | gauge _ u ih =>
    have h0 : AdF1 (fun x ↦ (u x : GLN)) (0 : Form1 N C.size) = 0 := by
      funext μ x
      simp [AdF1, Ad]
    exact h0 ▸ ih.gauge fun x ↦ (u x : GLN)

/-- **The sets grow with the domains, the radii and the classes** (Core `def:evaluation-pairs`):
every condition of a formation is a bound by the radii, and the roots, configurations and twists of
`𝓚` are those of `𝓚'`. -/
theorem mono (h : IsConstructionPair P D R 𝓚 o κ Ω j X q U 𝔄) (hD : ∀ i, D i ⊆ D' i)
    (hR : R ≤ R') (h𝓚 : 𝓚 ≤ 𝓚') : IsConstructionPair P D' R' 𝓚' o κ Ω j X q U 𝔄 := by
  induction h with
  | trivial hXD hj => exact .trivial (hD _ hXD) hj
  | minimiser hXD hj hr h =>
    exact .minimiser (hD _ hXD) hj (h𝓚.1 _ _ _ hr) (h.mono_plusBounds hR)
  | chain _ hs₀ ho hc hXY h ih =>
    exact .chain ih (hs₀.mono hR) ho (h𝓚.2.1 _ _ _ _ _ _ _ hc) hXY (h.mono hD hR)
  | step A ψ _ hXX' hs h ih => exact .step A ψ ih hXX' (hs.mono hR h𝓚) (h.mono hD hR)
  | gauge _ u ih => exact .gauge ih u

end IsConstructionPair

/-- **The trivial pair** is a pair of `𝔈_j(X; θρ)` on an admissible domain (Core
`def:evaluation-pairs`(i)). -/
theorem trivial_mem_scaledConstructionPairs (hXD : X ∈ D j) (hj : j ≤ C.k) :
    (PairOn.trivial : PairOn N X) ∈ scaledConstructionPairs P D R 𝓚 Ω j X :=
  ⟨⊤, .minimiser, 1, 0, .trivial hXD hj,
    ⟨0, 0, isLayerPairRep_trivial_scaledBounds P.β_lt_one.le P.Br_nonneg⟩,
    fun hκ ↦ by simp [ConstructionKind.ReadsBaseCurrent] at hκ⟩

/-- **The trivial pair** is a pair of `𝔈_j(X; ρ)` on an admissible domain. -/
theorem trivial_mem_constructionPairs (hXD : X ∈ D j) (hj : j ≤ C.k) :
    (PairOn.trivial : PairOn N X) ∈ constructionPairs P D R 𝓚 Ω j X :=
  scaledConstructionPairs_subset (trivial_mem_scaledConstructionPairs hXD hj)

/-- **The sets `𝔈_j(X; ρ)` are invariant under the gauge transformations with values in `G`**
(Core `def:evaluation-pairs`(i): "throughout this definition, the simultaneous `G`-transforms"). -/
theorem PairOn.gauge_mem_constructionPairs (hq : q ∈ constructionPairs P D R 𝓚 Ω j X)
    (u : Site C.size → G.carrier) :
    q.gauge (fun x ↦ (u x : GLN)) ∈ constructionPairs P D R 𝓚 Ω j X :=
  let ⟨o, κ, U, _, h⟩ := hq
  ⟨o, κ, U.gauge u, _, h.gauge u⟩

/-- **The sets `𝔈_j(X; ρ)` grow with the domains, the radii and the classes.** -/
theorem constructionPairs_mono (hD : ∀ i, D i ⊆ D' i) (hR : R ≤ R') (h𝓚 : 𝓚 ≤ 𝓚') :
    constructionPairs P D R 𝓚 Ω j X ⊆ constructionPairs P D' R' 𝓚' Ω j X :=
  fun _ ⟨o, κ, U, 𝔄, h⟩ ↦ ⟨o, κ, U, 𝔄, h.mono hD hR h𝓚⟩

/-- **The sets `𝔈_j(X; θρ)` grow with the domains, the radii and the classes.** -/
theorem scaledConstructionPairs_mono (hD : ∀ i, D i ⊆ D' i) (hR : R ≤ R') (h𝓚 : 𝓚 ≤ 𝓚') :
    scaledConstructionPairs P D R 𝓚 Ω j X ⊆ scaledConstructionPairs P D' R' 𝓚' Ω j X :=
  fun _ ⟨o, κ, U, 𝔄, h, hs⟩ ↦ ⟨o, κ, U, 𝔄, h.mono hD hR h𝓚, hs.mono hR⟩

/-- **The sets `𝔈_j(X; ρ)` lie in the spaces of several scales** `𝔘̃^c_j(X; ρ₀, ρ₁)` (Core
`def:evaluation-pairs`: "the explicit conditions are the conditions of the space of
`def:pair-space-layers`"). -/
theorem constructionPairs_subset_layerPairSpace :
    constructionPairs P D R 𝓚 Ω j X ⊆ layerPairSpace P Ω j X R.ρ₀ R.ρ₁ :=
  fun _ ⟨_, _, _, _, h⟩ ↦
    let ⟨_, _, hA⟩ := h.hasExplicitConditions
    hA.mem_layerPairSpace_of_plusBounds

end API

end WilsonLoop

end CoreLean
