module

public import CoreLean.Hessian
public import CoreLean.WilsonLoop.Lattice.CurrentLie
public import CoreLean.WilsonLoop.Lattice.GField
public import CoreLean.WilsonLoop.Lattice.Glue
public import CoreLean.WilsonLoop.Lattice.TrivialPlaquettes
public import CoreLean.WilsonLoop.Proof.PlaquetteTest
public import CoreLean.WilsonLoop.Core.MinimalSequence
public import Mathlib.Algebra.Group.Action.Pointwise.Finset

/-!
# Gauge fields on a support and the regular fields

This file formalises the fields of the variational problem of the Core
(`Continuum Limit Drafts/BALABAN_CORE.tex`) on a set of fine sites `W`: the gauge fields on the
bonds of `W`, the plaquettes and the action of `W`, the regular fields `𝔘_W(α)`, and their gauge
transformations.

## The definitions of the Core

* `def:regular-fields`(i): `𝔘(α₀)` is the set of the gauge fields `U` on `T^{(0)}`
  with `|U(∂p) - 1| ≤ α₀ (a₀/a_j)²` and `‖J(U)(b)‖ ≤ α₀ a_j⁻³` (`eq:plaquette-regular`) for the
  plaquettes `p` and the bonds `b` of `Ω_j` at scale `0`, for `j ∈ [k]₀`.  Here `|·|` is the
  Hilbert–Schmidt norm and `‖·‖` the operator norm (`def:group`(ii)), and `J(U) = D^*_U F(U)`
  is the current of `def:current`.
* `def:support`(i), (iii): on a support `W` the fields are the gauge fields on the
  bonds of `W` at scale `0`; `𝔘_W(ε₀)` asks `eq:plaquette-regular` for the plaquettes of `W` and for
  the bonds of `W` all of whose plaquettes are plaquettes of `W`; `A_W(U)` is the sum
  `eq:action` over the plaquettes of `W`.
* `lem:action`: `A(U^u) = A(U)`; `eq:current-covariance`:
  `J(U^u) = Ad_u J(U)`.

## The model

* A bond of `W` is a positive fine bond `(μ, x)`, from `x` to `x + e_μ`, with both ends in `W`
  (`CoreLean.WilsonLoop.bondsIn`); a plaquette of `W` is a positive plaquette with its four corners
  in `W` (`CoreLean.WilsonLoop.plaquettesIn`).  The plaquettes of a bond `(μ, x)` are the six
  plaquettes `p_{νμ}(x)` and `p_{νμ}(x - e_ν)`, `ν ≠ μ` (the plaquettes of
  `lem:current-plaquettes`); `CoreLean.WilsonLoop.innerBondsIn W` are the bonds of `W` all of
  whose plaquettes are plaquettes of `W`.
* A field on `W` is a function `CoreLean.WilsonLoop.SupportField G W` from the bonds of `W` to
  `G`.  Every quantity of the Core is formed from the field extended to the whole lattice by a
  background field (`CoreLean.WilsonLoop.SupportField.extend`).  The plaquettes of `W` and the
  action `A_W` do not depend on the background (`plaq_extend_congr`); the current at an inner bond
  of `W` does not either (`current_extend_congr`).  The regularity conditions are formed with the
  background `1`.
* The spacings are `a_j = L^{j - k}` (`CoreLean.WilsonLoop.Scales.spacing`; they are upstream's
  `CoreLean.Blocks.DomSeq.spacing` with `η = a₀`, by
  `CoreLean.WilsonLoop.DomainSeq.toDomSeq_spacing`), and the current is
  `CoreLean.current a₀ hG`, with the spacing `a₀` of the fine lattice and the input
  `hG : G.LieInput` of `CoreLean` (`lem:lie-algebra`), which holds for a closed group
  (`CoreLean.GaugeGroup.lieInput_of_isClosed`).

## Main definitions

* `CoreLean.WilsonLoop.bondsIn`, `CoreLean.WilsonLoop.innerBondsIn`;
  `CoreLean.WilsonLoop.EqOnBondsIn X U U'`: two configurations (or gauge fields, or any functions
  on the bonds) agree on the bonds of `X`.
* `CoreLean.WilsonLoop.SupportField`, `.extend`, `.restrict`, `.gauge` (the gauge transformation
  of a gauge field on the whole lattice is `CoreLean.WilsonLoop.GField.gauge` of
  `CoreLean.WilsonLoop.Sanity.Gauge`).
* `CoreLean.WilsonLoop.SupportField.action`: the action `A_W`.
* `CoreLean.WilsonLoop.SupportField.plaqSup`: `sup_{p ⊂ T} |U(∂p) - 1|` over the plaquettes in a
  set `T ⊆ W`.
* `CoreLean.WilsonLoop.regularFields D W hG α`: the set `𝔘_W(α)` of `def:support`(i) for the
  sequence of domains `D`.
* `CoreLean.WilsonLoop.DomainSeq.HasSmallPlaquettes D n U α`: the plaquette bound of `𝔘(α)` at
  the order `n`, `|U(∂p) - 1| ≤ α (a₀/a_n)²` for the plaquettes of `Ω_n`.

## Main results

* `CoreLean.WilsonLoop.SupportField.continuous_extend`: the extension is continuous; the space of
  the fields on `W` is compact when `G` is (an instance of `Mathlib`).
* `CoreLean.WilsonLoop.SupportField.continuous_action`,
  `CoreLean.WilsonLoop.SupportField.continuous_plaqSup`: the action and the plaquette suprema are
  continuous.
* `CoreLean.WilsonLoop.SupportField.action_univ`: on `W = 𝕋` the action is `A` of `eq:action`.
* `CoreLean.WilsonLoop.isClosed_regularFields`, `CoreLean.WilsonLoop.isCompact_regularFields`:
  `𝔘_W(α)` is closed, hence compact; `CoreLean.WilsonLoop.regularFields_mono`,
  `CoreLean.WilsonLoop.monotone_regularFields`: it is monotone in `α`;
  `CoreLean.WilsonLoop.eventually_mem_regularFields_of_lt`,
  `CoreLean.WilsonLoop.regularFields_subset_interior_of_lt`: it lies in the interior of `𝔘_W(α')`
  for `α < α'`.
* `CoreLean.WilsonLoop.SupportField.action_gauge`, `CoreLean.WilsonLoop.SupportField.plaqSup_gauge`:
  `A_W` and the plaquette suprema are gauge invariant (`lem:action`(ii)).
* `CoreLean.WilsonLoop.gauge_mem_regularFields`: `𝔘_W(α)` is invariant under the gauge
  transformations (the remark after `def:regular-fields`).
* `CoreLean.WilsonLoop.plaqDev_extend_le_of_mem_regularFields`: the plaquettes of a field of
  `𝔘_W(α)` with corners in `W ∩ Ω_j` are at most `α (a₀/a_j)²`, of either orientation;
  `CoreLean.WilsonLoop.DomainSeq.HasSmallPlaquettes.of_mem_regularFields`,
  `CoreLean.WilsonLoop.DomainSeq.HasSmallPlaquettes.of_restrict_mem_regularFields_univ`: hence
  the plaquette bound of `𝔘(α)` at the orders `n ≤ k` with `Ω_n ⊆ W`.

## Implementation notes

* **The group.**  The statements do not assume the group connected; the Core's group is compact
  and connected (`sec:group`).  `gauge_mem_regularFields` holds for every gauge group, compact or
  not.
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator NNReal ENNReal Pointwise Topology

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N n : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-! ### Bonds of a set of sites -/

section Bonds

variable [NeZero n]

/-- The positive bonds `(μ, x)`, from `x` to `x + e_μ`, with both ends in the set `D` of sites:
the bonds of `D` at scale `0` (Core, `def:support`). -/
def bondsIn (D : Finset (Site n)) : Finset (Fin 4 × Site n) :=
  univ.filter fun b ↦ b.2 ∈ D ∧ b.2 + unit n b.1 ∈ D

theorem mem_bondsIn {D : Finset (Site n)} {b : Fin 4 × Site n} :
    b ∈ bondsIn D ↔ b.2 ∈ D ∧ b.2 + unit n b.1 ∈ D := by
  simp [bondsIn]

theorem bondsIn_mono {D D' : Finset (Site n)} (h : D ⊆ D') : bondsIn D ⊆ bondsIn D' :=
  fun _ hb ↦ mem_bondsIn.2 ⟨h (mem_bondsIn.1 hb).1, h (mem_bondsIn.1 hb).2⟩

@[simp]
theorem bondsIn_univ : bondsIn (univ : Finset (Site n)) = univ := by
  ext b
  simp [mem_bondsIn]

/-- **A set of `k` sites carries at most `4k` bonds**: every bond of `D` has its first end in `D`
and one of the four directions. -/
theorem card_bondsIn_le (D : Finset (Site n)) : #(bondsIn D) ≤ 4 * #D := by
  calc #(bondsIn D) ≤ #((univ : Finset (Fin 4)) ×ˢ D) :=
        card_le_card fun b hb ↦ mem_product.2 ⟨mem_univ _, (mem_bondsIn.1 hb).1⟩
    _ = 4 * #D := by rw [card_product, card_univ, Fintype.card_fin]

/-- The bonds `(μ, x)` of `D` all of whose plaquettes `p_{νμ}(x)` and `p_{νμ}(x - e_ν)`,
`ν ≠ μ`, are plaquettes of `D` (Core, `def:support`(i)). -/
def innerBondsIn (D : Finset (Site n)) : Finset (Fin 4 × Site n) :=
  univ.filter fun b ↦ ∀ ν, ν ≠ b.1 →
    plaqCorners b.2 ν b.1 ⊆ D ∧ plaqCorners (b.2 - unit n ν) ν b.1 ⊆ D

theorem mem_innerBondsIn {D : Finset (Site n)} {b : Fin 4 × Site n} :
    b ∈ innerBondsIn D ↔ ∀ ν, ν ≠ b.1 →
      plaqCorners b.2 ν b.1 ⊆ D ∧ plaqCorners (b.2 - unit n ν) ν b.1 ⊆ D := by
  simp [innerBondsIn]

omit [NeZero n] in
/-- The corners of `p_{μν}(x)`, element by element. -/
theorem plaqCorners_subset_iff {x : Site n} {μ ν : Fin 4} {D : Finset (Site n)} :
    plaqCorners x μ ν ⊆ D ↔
      x ∈ D ∧ x + unit n μ ∈ D ∧ x + unit n ν ∈ D ∧ x + unit n μ + unit n ν ∈ D := by
  simp [plaqCorners, insert_subset_iff]

/-- The bonds of a translate of a set are the translates of its bonds. -/
theorem mem_bondsIn_vadd {X : Finset (Site n)} {t : Site n} {b : Fin 4 × Site n} :
    b ∈ bondsIn (t +ᵥ X) ↔ (b.1, -t + b.2) ∈ bondsIn X := by
  simp only [mem_bondsIn, ← Finset.neg_vadd_mem_iff, vadd_eq_add, add_assoc]

/-- The inner bonds of a set are inner bonds of every larger set. -/
theorem innerBondsIn_mono {D D' : Finset (Site n)} (h : D ⊆ D') :
    innerBondsIn D ⊆ innerBondsIn D' :=
  fun _ hb ↦ mem_innerBondsIn.2 fun ν hν ↦
    ⟨((mem_innerBondsIn.1 hb) ν hν).1.trans h, ((mem_innerBondsIn.1 hb) ν hν).2.trans h⟩

/-- **Two fields agree on the bonds of `X`**: on the positive bonds with both ends in
`X`.  Stated for functions `Fin 4 → Site n → α`, so for configurations and for gauge fields
alike. -/
def EqOnBondsIn {α : Type*} (X : Finset (Site n)) (U U' : Fin 4 → Site n → α) : Prop :=
  ∀ b ∈ bondsIn X, U b.1 b.2 = U' b.1 b.2

namespace EqOnBondsIn

variable {α β : Type*} {X Y : Finset (Site n)} {U U' U'' : Fin 4 → Site n → α}

@[refl]
theorem refl (X : Finset (Site n)) (U : Fin 4 → Site n → α) : EqOnBondsIn X U U :=
  fun _ _ ↦ rfl

@[symm]
theorem symm (h : EqOnBondsIn X U U') : EqOnBondsIn X U' U := fun b hb ↦ (h b hb).symm

theorem trans (h : EqOnBondsIn X U U') (h' : EqOnBondsIn X U' U'') : EqOnBondsIn X U U'' :=
  fun b hb ↦ (h b hb).trans (h' b hb)

/-- Agreement on the bonds of `X` gives agreement on the bonds of every smaller set. -/
theorem mono (h : EqOnBondsIn X U U') (hY : Y ⊆ X) : EqOnBondsIn Y U U' :=
  fun b hb ↦ h b (bondsIn_mono hY hb)

/-- Agreement on the bonds of `X` is preserved by applying a function to the values. -/
theorem comp_left (h : EqOnBondsIn X U U') (f : α → β) :
    EqOnBondsIn X (fun μ x ↦ f (U μ x)) (fun μ x ↦ f (U' μ x)) :=
  fun b hb ↦ congrArg f (h b hb)

end EqOnBondsIn

/-- Two gauge fields agree on the bonds of `X` if and only if their configurations do. -/
theorem eqOnBondsIn_toConfig_iff {G : GaugeGroup N} {X : Finset (Site n)} {V V' : GField G n} :
    EqOnBondsIn X V.toConfig V'.toConfig ↔ EqOnBondsIn X V V' :=
  ⟨fun h b hb ↦ Subtype.ext (h b hb), fun h ↦ h.comp_left Subtype.val⟩

/-- The holonomy of a plaquette of `X` reads the configuration on the bonds of `X` only. -/
theorem plaq_congr_of_bondsIn {U U' : Config N n} {X : Finset (Site n)} (h : EqOnBondsIn X U U')
    {x : Site n} {μ ν : Fin 4} (hp : plaqCorners x μ ν ⊆ X) : plaq U μ ν x = plaq U' μ ν x := by
  obtain ⟨hx, hxμ, hxν, hxμν⟩ := plaqCorners_subset_iff.1 hp
  have hxνμ : x + unit n ν + unit n μ ∈ X := by rwa [add_right_comm]
  rw [plaq_eq, plaq_eq, h (μ, x) (mem_bondsIn.2 ⟨hx, hxμ⟩),
    h (ν, x + unit n μ) (mem_bondsIn.2 ⟨hxμ, hxμν⟩),
    h (μ, x + unit n ν) (mem_bondsIn.2 ⟨hxν, hxνμ⟩), h (ν, x) (mem_bondsIn.2 ⟨hx, hxν⟩)]

omit [NeZero n] in
/-- The corners of the plaquette `p_{μν}(y)` of `T^{(j)}`, as fine sites, are the centres of the
corners of the plaquette (`DomainSeq.plaqCornerSites`). -/
theorem DomainSeq.centre_mem_plaqCornerSites_of_mem {S : Scales} {j : ℕ} (hj : j ≤ S.k)
    {y x : Site (S.cellNum j)} {μ ν : Fin 4} (hx : x ∈ plaqCorners y μ ν) :
    (S.cells j hj).centre x ∈ DomainSeq.plaqCornerSites j hj (y, μ, ν) := by
  have h := DomainSeq.centre_mem_plaqCornerSites hj y μ ν
  simp only [plaqCorners, mem_insert, mem_singleton] at hx
  rcases hx with rfl | rfl | rfl | rfl
  exacts [h.1, h.2.1, h.2.2.1, h.2.2.2.1]

/-- An inner bond of `D` is a bond of `D`. -/
theorem innerBondsIn_subset_bondsIn (D : Finset (Site n)) : innerBondsIn D ⊆ bondsIn D := by
  intro b hb
  obtain ⟨ν, hν⟩ : ∃ ν : Fin 4, ν ≠ b.1 := ⟨b.1 + 1, by simp⟩
  obtain ⟨h1, -⟩ := mem_innerBondsIn.1 hb ν hν
  obtain ⟨hx, -, hxμ, -⟩ := plaqCorners_subset_iff.1 h1
  exact mem_bondsIn.2 ⟨hx, hxμ⟩

open scoped Classical in
/-- **The bonds of `T^{(j)}` with both ends in `Λ` are the bonds of the points of `T^{(j)}` in
`Λ`.** -/
theorem Scales.bondsWithin_eq_bondsIn (S : Scales) (j : ℕ) (hj : j ≤ S.k)
    (Λ : Finset (Site S.size)) :
    S.bondsWithin j hj Λ =
      bondsIn (n := S.cellNum j) {y | (S.cells j hj).centre y ∈ Λ} := by
  ext b
  rw [Scales.mem_bondsWithin, mem_bondsIn, mem_filter, mem_filter]
  simp only [mem_univ, true_and]
  exact Iff.rfl

end Bonds

/-! ### Fields on a set of sites -/

/-- A gauge field on the bonds of the set `D` of fine sites: an element of `G` for every positive
bond with both ends in `D` (Core, `def:support`). -/
abbrev SupportField (G : GaugeGroup N) {n : ℕ} [NeZero n] (D : Finset (Site n)) :=
  bondsIn D → G.carrier


namespace SupportField

variable {G : GaugeGroup N} [NeZero n] {D : Finset (Site n)}

/-- The extension of a field on `D` to all bonds by a background field `B`: the field equals `U`
on the bonds of `D` and `B` on the others. -/
def extend (B : GField G n) (U : SupportField G D) : GField G n :=
  fun μ x ↦ if h : (μ, x) ∈ bondsIn D then U ⟨(μ, x), h⟩ else B μ x

/-- The restriction of a gauge field to the bonds of `D`. -/
def restrict (D : Finset (Site n)) (V : GField G n) : SupportField G D := fun b ↦ V b.1.1 b.1.2

/-- The extension of a field on `D` by a background is the gluing along the bonds of `D`. -/
theorem extend_eq_glue (B : GField G n) (U : SupportField G D) :
    U.extend B = GField.glue (bondsIn D) U B := rfl

/-- The restriction to the bonds of `D` is the restriction of `GField` to `bondsIn D`. -/
theorem restrict_eq_restrict (V : GField G n) : restrict D V = GField.restrict (bondsIn D) V :=
  rfl

theorem extend_of_mem (B : GField G n) (U : SupportField G D) {μ : Fin 4} {x : Site n}
    (h : (μ, x) ∈ bondsIn D) : U.extend B μ x = U ⟨(μ, x), h⟩ := by
  simp [extend, h]

theorem extend_of_notMem (B : GField G n) (U : SupportField G D) {μ : Fin 4} {x : Site n}
    (h : (μ, x) ∉ bondsIn D) : U.extend B μ x = B μ x := by
  simp [extend, h]

@[simp]
theorem restrict_extend (B : GField G n) (U : SupportField G D) : restrict D (U.extend B) = U := by
  funext b
  exact extend_of_mem B U b.2

@[simp]
theorem extend_restrict (V : GField G n) : (restrict D V).extend V = V := by
  funext μ x
  by_cases h : (μ, x) ∈ bondsIn D
  · rw [extend_of_mem _ _ h]; rfl
  · rw [extend_of_notMem _ _ h]

/-- On the whole lattice the extension of the restriction does not read the background. -/
@[simp]
theorem extend_restrict_univ (V B : GField G n) : (restrict Finset.univ V).extend B = V := by
  funext μ x
  simp [extend, restrict, bondsIn_univ]

/-- The field `1` continued by `1` is the trivial field. -/
@[simp]
theorem extend_one_one : extend 1 (1 : SupportField G D) = 1 := by
  funext μ x
  simp [extend]

/-- The field `1` continued by `1` is the trivial configuration. -/
theorem toConfig_extend_one_one : (extend 1 (1 : SupportField G D)).toConfig = 1 := by
  rw [extend_one_one, GField.toConfig_one]

/-- Two backgrounds give extensions which agree on the bonds of `D`. -/
theorem extend_congr (B B' : GField G n) (U : SupportField G D) {μ : Fin 4} {x : Site n}
    (h : (μ, x) ∈ bondsIn D) : U.extend B μ x = U.extend B' μ x := by
  rw [extend_of_mem _ _ h, extend_of_mem _ _ h]

/-- Two backgrounds give extensions which agree on the bonds of `D`, as configurations. -/
theorem eqOnBondsIn_extend (B B' : GField G n) (U : SupportField G D) :
    EqOnBondsIn D (U.extend B).toConfig (U.extend B').toConfig :=
  fun _ hb ↦ congrArg Subtype.val (extend_congr B B' U hb)

/-- **The continuation reads the background off the bonds of `D` only**: two backgrounds which
agree on the bonds which are not bonds of `D` give the same continuation. -/
theorem extend_congr_background {B B' : GField G n} (h : ∀ b ∉ bondsIn D, B b.1 b.2 = B' b.1 b.2)
    (U : SupportField G D) : U.extend B = U.extend B' := by
  funext μ x
  by_cases hb : (μ, x) ∈ bondsIn D
  · exact extend_congr B B' U hb
  · rw [extend_of_notMem _ _ hb, extend_of_notMem _ _ hb]
    exact h _ hb

/-- The extension depends continuously on the field. -/
theorem continuous_extend (B : GField G n) :
    Continuous fun U : SupportField G D ↦ U.extend B := by
  refine continuous_pi fun μ ↦ continuous_pi fun x ↦ ?_
  by_cases h : (μ, x) ∈ bondsIn D
  · simp only [extend, h, ↓reduceDIte]
    exact continuous_apply _
  · simp only [extend, h, ↓reduceDIte]
    exact continuous_const

/-- The restriction depends continuously on the field. -/
theorem continuous_restrict : Continuous (restrict (G := G) D) :=
  continuous_pi fun b ↦ (continuous_apply b.1.2).comp (continuous_apply b.1.1)

/-- The gauge transformation `U^u(b) = u(b₋) U(b) u(b₊)⁻¹` of a field on `D` by a gauge
transformation of the sites (Core, `thm:support`: "the gauge transformations are those of the
sites of `W`"; the values of `u` off `D` do not enter). -/
def gauge (U : SupportField G D) (u : Site n → G.carrier) : SupportField G D :=
  fun b ↦ u b.1.2 * U b * (u (b.1.2 + unit n b.1.1))⁻¹

/-- The extension of a gauge transform by the gauge transform of the background. -/
theorem extend_gauge (B : GField G n) (U : SupportField G D) (u : Site n → G.carrier) :
    (U.gauge u).extend (B.gauge u) = (U.extend B).gauge u := by
  funext μ x
  by_cases h : (μ, x) ∈ bondsIn D
  · simp [extend, h, gauge, GField.gauge]
  · simp [extend, h, GField.gauge]

/-- The gauge transformation is continuous. -/
theorem continuous_gauge (u : Site n → G.carrier) :
    Continuous fun U : SupportField G D ↦ U.gauge u :=
  continuous_pi fun b ↦ (continuous_const.mul (continuous_apply b)).mul continuous_const

theorem gauge_gauge (U : SupportField G D) (u v : Site n → G.carrier) :
    (U.gauge u).gauge v = U.gauge (v * u) := by
  funext b
  simp only [gauge, Pi.mul_apply, mul_inv_rev]
  group

theorem gauge_one (U : SupportField G D) : U.gauge 1 = U := by
  funext b
  simp [gauge]

/-- The gauge action on the fields on `D` (Core, `thm:support`), the action
`GaugeTransform.instMulActionBonds` on the values on the bonds `bondsIn D`, is
`SupportField.gauge`. -/
theorem smul_eq_gauge (u : GaugeTransform G.carrier n) (U : SupportField G D) :
    u • U = U.gauge u := rfl

/-- `SupportField.gauge` is the gauge action. -/
theorem gauge_eq_smul (U : SupportField G D) (u : Site n → G.carrier) :
    U.gauge u = GaugeTransform.ofFun u • U := rfl

@[simp]
theorem smul_apply (u : GaugeTransform G.carrier n) (U : SupportField G D) (b : bondsIn D) :
    (u • U) b = u b.1.2 * U b * (u (b.1.2 + unit n b.1.1))⁻¹ := rfl

/-- The restriction to `D` commutes with the gauge action. -/
@[simp]
theorem restrict_smul (u : GaugeTransform G.carrier n) (V : GField G n) :
    restrict D (u • V) = u • restrict D V := rfl

/-- The extension of `u • U` by `u • B` is `u • (U.extend B)`. -/
theorem extend_smul (u : GaugeTransform G.carrier n) (B : GField G n) (U : SupportField G D) :
    (u • U).extend (u • B) = u • U.extend B :=
  extend_gauge B U u

/-! ### Plaquettes of `D` -/

/-- The holonomy of a plaquette of `D` does not depend on the background. -/
theorem plaq_extend_congr (B B' : GField G n) (U : SupportField G D) {x : Site n} {μ ν : Fin 4}
    (hp : (x, μ, ν) ∈ plaquettesIn D) :
    plaq (U.extend B).toConfig μ ν x = plaq (U.extend B').toConfig μ ν x :=
  plaq_congr_of_bondsIn (eqOnBondsIn_extend B B' U) (mem_plaquettesIn.1 hp).2

/-- **The deviation of a plaquette reads the field on the bonds of the plaquette only**: two
fields which agree on the four bonds of `p_{μν}(x)` have the same `|V(∂p) - 1|`. -/
theorem _root_.CoreLean.WilsonLoop.plaqDev_congr {V V' : GField G n}
    {p : Site n × Fin 4 × Fin 4}
    (h : EqOnBondsIn (plaqCorners p.1 p.2.1 p.2.2) V.toConfig V'.toConfig) :
    plaqDev V p = plaqDev V' p := by
  ext
  simp only [coe_plaqDev, plaq_congr_of_bondsIn h subset_rfl]

/-- `|U(∂p) - 1|` for a plaquette of `D` does not depend on the background. -/
theorem plaqDev_extend_congr (B B' : GField G n) (U : SupportField G D)
    {p : Site n × Fin 4 × Fin 4} (hp : p ∈ plaquettesIn D) :
    plaqDev (U.extend B) p = plaqDev (U.extend B') p :=
  plaqDev_congr ((eqOnBondsIn_extend B B' U).mono (mem_plaquettesIn.1 hp).2)

/-- The plaquettes of a gauge transform of a gauge field are conjugated: `|V^u(∂p) - 1|` equals
`|V(∂p) - 1|` (`lem:norms`(ii)). -/
theorem _root_.CoreLean.WilsonLoop.plaqDev_gauge (V : GField G n) (u : Site n → G.carrier)
    (p : Site n × Fin 4 × Fin 4) : plaqDev (V.gauge u) p = plaqDev V p := by
  ext
  simp only [coe_plaqDev, GField.toConfig_gauge, plaq_gauge]
  have h := G.hs_Ad (u p.1).2 (((plaq V.toConfig p.2.1 p.2.2 p.1 : GLN) : Mat) - 1)
  rw [← h]
  congr 1
  simp only [Ad, Units.val_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one]
  rw [Units.mul_inv]

/-- **The local gauge invariance of the deviation of a plaquette** (`lem:norms`(ii)): if a field
`V'` agrees with the gauge transform `V^u` of `V` on the four bonds of a plaquette, then
`|V'(∂p) - 1| = |V(∂p) - 1|`. -/
theorem _root_.CoreLean.WilsonLoop.plaqDev_eq_of_eqOnBondsIn_gauge {V V' : GField G n}
    (u : Site n → G.carrier) {p : Site n × Fin 4 × Fin 4}
    (h : EqOnBondsIn (plaqCorners p.1 p.2.1 p.2.2) V'.toConfig (V.gauge u).toConfig) :
    plaqDev V' p = plaqDev V p :=
  (plaqDev_congr h).trans (plaqDev_gauge V u p)

/-- The supremum `sup_{p ⊂ T} |U(∂p) - 1|` over the plaquettes in a set `T` of sites, for a field
on `D` (the supremum of `eq:plaquette-test`, without the factor `(a_j/a₀)²`).  For `T ⊆ D` it does
not depend on the background `1`. -/
def plaqSup (T : Finset (Site n)) (U : SupportField G D) : ℝ≥0 :=
  (plaquettesIn T).sup (plaqDev (U.extend 1))

theorem plaqSup_congr {T : Finset (Site n)} (hT : T ⊆ D) (B : GField G n) (U : SupportField G D) :
    U.plaqSup T = (plaquettesIn T).sup (plaqDev (U.extend B)) :=
  Finset.sup_congr rfl fun _ hp ↦ plaqDev_extend_congr 1 B U (plaquettesIn_mono hT hp)

/-- The plaquette supremum is a continuous function of the field. -/
theorem continuous_plaqSup (T : Finset (Site n)) :
    Continuous fun U : SupportField G D ↦ U.plaqSup T :=
  Continuous.finset_sup_apply fun p _ ↦ (continuous_plaqDev p).comp (continuous_extend 1)

/-- The plaquette supremum is gauge invariant. -/
theorem plaqSup_gauge {T : Finset (Site n)} (hT : T ⊆ D) (U : SupportField G D)
    (u : Site n → G.carrier) : (U.gauge u).plaqSup T = U.plaqSup T := by
  rw [plaqSup_congr hT (GField.gauge 1 u), extend_gauge]
  exact Finset.sup_congr rfl fun p _ ↦ plaqDev_gauge _ u p

/-! ### The action of `D` -/

/-- The action `A_D(U) = Σ_p (1 - tr Re U(∂p))`, the sum over the plaquettes of `D`
(Core, `def:support`(iii), `eq:action`); it is real for a gauge field, and this is its real
part. -/
def action (U : SupportField G D) : ℝ :=
  ∑ p ∈ plaquettesIn D, (actionTerm (U.extend 1).toConfig p.2.1 p.2.2 p.1).re

theorem action_congr (B : GField G n) (U : SupportField G D) :
    U.action = ∑ p ∈ plaquettesIn D, (actionTerm (U.extend B).toConfig p.2.1 p.2.2 p.1).re :=
  Finset.sum_congr rfl fun p hp ↦ by
    obtain ⟨x, μ, ν⟩ := p
    simp only [actionTerm, plaq_extend_congr 1 B U hp]

/-- The action of `D` is a continuous function of the field. -/
theorem continuous_action : Continuous (action : SupportField G D → ℝ) :=
  continuous_finsetSum _ fun p _ ↦ Complex.continuous_re.comp
    ((continuous_actionTerm p.2.1 p.2.2 p.1).comp
      (GField.continuous_toConfig.comp (continuous_extend 1)))

/-- The action is gauge invariant (`lem:action`(ii)). -/
theorem action_gauge (U : SupportField G D) (u : Site n → G.carrier) :
    (U.gauge u).action = U.action := by
  rw [action_congr (GField.gauge 1 u), extend_gauge]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [GField.toConfig_gauge]
  simp only [actionTerm, plaq_gauge, reW_conj, ntr, trace_conj]

/-- On the whole lattice the action of a field is the action `A` of `eq:action`. -/
theorem action_univ (V : GField G n) :
    (restrict univ V).action = (CoreLean.action V.toConfig).re := by
  rw [action_congr V, extend_restrict, CoreLean.action, Complex.re_sum]
  have hP : plaquettesIn (univ : Finset (Site n)) = univ.filter fun p ↦ p.2.1 < p.2.2 := by
    ext p
    simp [mem_plaquettesIn]
  rw [hP, Finset.sum_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Complex.re_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun ν _ ↦ ?_
  split_ifs <;> simp

/-- **The action of the trivial field vanishes.** -/
@[simp]
theorem action_one [NeZero N] : (1 : SupportField G D).action = 0 := by
  simp [action]

/-- **The action of a field is nonnegative** (Core, the inequality of `lem:action`(i)): the
plaquettes of a gauge field are unitary, and the action term of a unitary plaquette is
`½ |U(∂p) - 1|² ≥ 0` (`re_actionTerm_nonneg`).  Upstream's form on a support is
`RetainedVariational.supportAction_nonneg` (`supportAction_toSupported`). -/
theorem action_nonneg [NeZero N] (U : SupportField G D) : 0 ≤ U.action :=
  Finset.sum_nonneg fun p _ ↦
    re_actionTerm_nonneg (plaq_mem_unitary (GField.isGField_toConfig _).gauge p.2.1 p.2.2 p.1)

/-- **The trivial field has the least action**: `A_D(1) = 0 ≤ A_D(U)` (`action_nonneg`). -/
theorem action_one_le [NeZero N] (U : SupportField G D) :
    (1 : SupportField G D).action ≤ U.action := by
  rw [action_one]
  exact U.action_nonneg

end SupportField

/-! ### The current at the inner bonds -/

section Current

variable {G : GaugeGroup N}

/-- The orthogonal projection `π` onto `𝔤^c` is continuous. -/
theorem continuous_piProj (hG : G.LieInput) : Continuous (piProj hG) := by
  unfold piProj
  exact (LinearMap.continuous_of_finiteDimensional _).comp
    ((lieCE hG).starProjection.continuous.comp (LinearMap.continuous_of_finiteDimensional _))

/-- The current of a configuration at a bond `(μ, x)` is formed from the plaquettes
`p_{νμ}(x)`, `p_{νμ}(x - e_ν)` and the values `U_ν(x - e_ν)`, `ν ≠ μ` (`eq:current`,
`eq:backward-difference`). -/
theorem current_congr (a : ℂ) (hG : G.LieInput) {U U' : Config N n} {μ : Fin 4} {x : Site n}
    (h : ∀ ν, ν ≠ μ → plaq U ν μ x = plaq U' ν μ x ∧
      plaq U ν μ (x - unit n ν) = plaq U' ν μ (x - unit n ν) ∧
      U ν (x - unit n ν) = U' ν (x - unit n ν)) :
    current a hG U μ x = current a hG U' μ x := by
  simp only [current, Ds2]
  refine Finset.sum_congr rfl fun ν _ ↦ ?_
  split_ifs with hν
  · obtain ⟨h1, h2, h3⟩ := h ν hν
    simp only [Dbw, curv, Config.val, Bool.false_eq_true, ↓reduceIte, h1, h2, h3]
  · rfl

/-- The current of a configuration at a bond depends continuously on a gauge field. -/
theorem continuous_current (a : ℂ) (hG : G.LieInput) (μ : Fin 4) (x : Site n) :
    Continuous fun V : GField G n ↦ current a hG V.toConfig μ x := by
  have hplaq : ∀ ν μ z, Continuous fun V : GField G n ↦ plaq V.toConfig ν μ z := fun ν μ z ↦
    continuous_subtype_val.comp (GField.continuous_hol (G := G) (plaqPath ν μ z))
  have hcurv : ∀ ν μ z, Continuous fun V : GField G n ↦ curv a hG V.toConfig ν μ z :=
    fun ν μ z ↦ by
      unfold curv imW
      have h := ((Units.continuous_val.comp (hplaq ν μ z)).sub
        (Units.continuous_val.comp ((hplaq ν μ z).inv))).const_smul (1 / (2 * Complex.I))
      exact ((continuous_piProj hG).comp h).const_smul ((a ^ 2)⁻¹ : ℂ)
  simp only [current, Ds2]
  refine continuous_finsetSum _ fun ν _ ↦ ?_
  split_ifs
  · simp only [Dbw, Ad]
    have hv := GField.continuous_val_toConfig (G := G) (n := n) ⟨x, ν, false⟩
    refine Continuous.const_smul ?_ (a⁻¹ : ℂ)
    refine Continuous.sub (Continuous.mul (Continuous.mul ?_ (hcurv ν μ (x - unit n ν))) ?_)
      (hcurv ν μ x)
    · exact Units.continuous_val.comp hv
    · exact Units.continuous_val.comp hv.inv
  · exact continuous_const

variable [NeZero n]

namespace SupportField

variable {D : Finset (Site n)}

/-- At an inner bond of `D` the current does not depend on the background. -/
theorem current_extend_congr (a : ℂ) (hG : G.LieInput) (B B' : GField G n)
    (U : SupportField G D) {b : Fin 4 × Site n} (hb : b ∈ innerBondsIn D) :
    current a hG (U.extend B).toConfig b.1 b.2 = current a hG (U.extend B').toConfig b.1 b.2 := by
  refine current_congr a hG fun ν hν ↦ ?_
  obtain ⟨h1, h2⟩ := mem_innerBondsIn.1 hb ν hν
  have hp1 : (b.2, ν, b.1) ∈ plaquettesIn D ∨ (b.2, b.1, ν) ∈ plaquettesIn D := by
    rcases lt_or_gt_of_ne hν with h | h
    · exact Or.inl (mem_plaquettesIn.2 ⟨h, h1⟩)
    · refine Or.inr (mem_plaquettesIn.2 ⟨h, ?_⟩)
      rwa [plaqCorners_comm]
  have hp2 : (b.2 - unit n ν, ν, b.1) ∈ plaquettesIn D ∨
      (b.2 - unit n ν, b.1, ν) ∈ plaquettesIn D := by
    rcases lt_or_gt_of_ne hν with h | h
    · exact Or.inl (mem_plaquettesIn.2 ⟨h, h2⟩)
    · refine Or.inr (mem_plaquettesIn.2 ⟨h, ?_⟩)
      rwa [plaqCorners_comm]
  have key : ∀ z, ((z, ν, b.1) ∈ plaquettesIn D ∨ (z, b.1, ν) ∈ plaquettesIn D) →
      plaq (U.extend B).toConfig ν b.1 z = plaq (U.extend B').toConfig ν b.1 z := by
    intro z hz
    rcases hz with hz | hz
    · exact plaq_extend_congr B B' U hz
    · rw [plaq_swap (U.extend B).toConfig b.1 ν z, plaq_swap (U.extend B').toConfig b.1 ν z,
        plaq_extend_congr B B' U hz]
  refine ⟨key _ hp1, key _ hp2, ?_⟩
  obtain ⟨hx, hxν, -, -⟩ := plaqCorners_subset_iff.1 h2
  simp only [GField.toConfig]
  rw [extend_congr B B' U (mem_bondsIn.2 ⟨hx, hxν⟩)]

end SupportField

end Current

/-! ### The regular fields `𝔘_W(α)` -/

section Regular

variable {G : GaugeGroup N} {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ}

/-- The set `𝔘_W(α)` of the regular fields on a set `W` of fine sites, for the sequence of
domains `D` (Core, `def:regular-fields`(i) and `def:support`(i)): the fields `U` on the bonds of
`W` with `|U(∂p) - 1| ≤ α (a₀/a_j)²` for the plaquettes `p` of `W` in `Ω_j`, and with
`‖J(U)(b)‖ ≤ α a_j⁻³` for the bonds `b` of `W` in `Ω_j` all of whose plaquettes are plaquettes of
`W`, for all `j ≤ k`.  The current is that of the fine lattice, with the spacing `a₀`. -/
def regularFields (D : DomainSeq S e he R) (W : Finset (Site S.size)) (hG : G.LieInput)
    (α : ℝ) : Set (SupportField G W) :=
  {U | (∀ j ≤ S.k, ∀ p ∈ plaquettesIn (W ∩ D.Ω j),
      (plaqDev (U.extend 1) p : ℝ) ≤ α * (S.spacing 0 / S.spacing j) ^ 2) ∧
    (∀ j ≤ S.k, ∀ b ∈ innerBondsIn W, b ∈ bondsIn (D.Ω j) →
      ‖current (S.spacing 0 : ℂ) hG (U.extend 1).toConfig b.1 b.2‖ ≤ α / S.spacing j ^ 3)}

variable (D : DomainSeq S e he R) (W : Finset (Site S.size)) (hG : G.LieInput) (α : ℝ)

/-- `𝔘_W(α)` is closed. -/
theorem isClosed_regularFields : IsClosed (regularFields D W hG α) := by
  rw [regularFields, Set.ofPred_and]
  refine IsClosed.inter ?_ ?_
  · simp only [Set.ofPred_forall]
    refine isClosed_iInter fun (j : ℕ) ↦ isClosed_iInter fun (_ : j ≤ S.k) ↦
      isClosed_iInter fun (p : Site S.size × Fin 4 × Fin 4) ↦
      isClosed_iInter fun (_ : p ∈ plaquettesIn (W ∩ D.Ω j)) ↦
      isClosed_le ?_ continuous_const
    exact NNReal.continuous_coe.comp ((continuous_plaqDev p).comp
      (SupportField.continuous_extend 1))
  · simp only [Set.ofPred_forall]
    refine isClosed_iInter fun (j : ℕ) ↦ isClosed_iInter fun (_ : j ≤ S.k) ↦
      isClosed_iInter fun (b : Fin 4 × Site S.size) ↦
      isClosed_iInter fun (_ : b ∈ innerBondsIn W) ↦ isClosed_iInter fun (_ : b ∈ bondsIn (D.Ω j)) ↦
      isClosed_le ?_ continuous_const
    exact ((continuous_current _ hG b.1 b.2).comp (SupportField.continuous_extend 1)).norm

/-- `𝔘_W(α)` is compact, for a compact group. -/
theorem isCompact_regularFields [CompactSpace G.carrier] :
    IsCompact (regularFields D W hG α) :=
  (isClosed_regularFields D W hG α).isCompact

variable {D W hG α}

/-- `𝔘_W(α)` is monotone in `α`: the bounds of `def:regular-fields`(i) are. -/
@[gcongr]
theorem regularFields_mono {α' : ℝ} (h : α ≤ α') :
    regularFields D W hG α ⊆ regularFields D W hG α' :=
  fun _ hU ↦ ⟨fun j hj p hp ↦ (hU.1 j hj p hp).trans (by gcongr),
    fun j hj b hb hbj ↦ (hU.2 j hj b hb hbj).trans
      (div_le_div_of_nonneg_right h (pow_pos (S.spacing_pos j) 3).le)⟩

variable (D W hG) in
/-- `α ↦ 𝔘_W(α)` is monotone. -/
theorem monotone_regularFields : Monotone (regularFields D W hG) :=
  fun _ _ h ↦ regularFields_mono h

/-- **The fields near a field of `𝔘_W(α)` lie in `𝔘_W(α')` for `α < α'`**: the conditions of
`def:regular-fields`(i) are finitely many inequalities between continuous functions of the field
(`continuous_plaqDev`, `continuous_current`) and the bounds `α (a₀/a_j)²`, `α a_j⁻³`, which
increase strictly from `α` to `α'`. -/
theorem eventually_mem_regularFields_of_lt {U : SupportField G W}
    (hU : U ∈ regularFields D W hG α) {α' : ℝ} (h : α < α') :
    ∀ᶠ V in 𝓝 U, V ∈ regularFields D W hG α' := by
  have hev : ∀ {f : SupportField G W → ℝ} {a a' : ℝ}, Continuous f → f U ≤ a → a < a' →
      ∀ᶠ V in 𝓝 U, f V ≤ a' := fun hf hU h ↦
    (hf.continuousAt.eventually (gt_mem_nhds (hU.trans_lt h))).mono fun _ h ↦ h.le
  refine (Filter.eventually_and.2 ⟨?_, ?_⟩).mono fun _ h ↦ h <;>
    refine (Filter.eventually_all_finite (Set.finite_le_nat S.k)).2 fun j hj ↦ ?_
  · refine (Filter.eventually_all_finset _).2 fun p hp ↦ hev (NNReal.continuous_coe.comp
      ((continuous_plaqDev p).comp (SupportField.continuous_extend 1))) (hU.1 j hj p hp) ?_
    exact mul_lt_mul_of_pos_right h (pow_pos (div_pos (S.spacing_pos 0) (S.spacing_pos j)) 2)
  · refine (Filter.eventually_all_finset _).2 fun b hb ↦ Filter.eventually_imp_distrib_left.2
      fun hbj ↦ hev ((continuous_current _ hG b.1 b.2).comp
        (SupportField.continuous_extend 1)).norm (hU.2 j hj b hb hbj) ?_
    exact div_lt_div_of_pos_right h (pow_pos (S.spacing_pos j) 3)

/-- **`𝔘_W(α)` lies in the interior of `𝔘_W(α')` for `α < α'`**
(`eventually_mem_regularFields_of_lt`). -/
theorem regularFields_subset_interior_of_lt {α' : ℝ} (h : α < α') :
    regularFields D W hG α ⊆ interior (regularFields D W hG α') :=
  fun _ hU ↦ mem_interior_iff_mem_nhds.2 (eventually_mem_regularFields_of_lt hU h)

/-- **The trivial field lies in `𝔘_W(α)` for every `α ≥ 0`**: its plaquettes are `1` and its
current vanishes (`plaq_one`, `current_one`). -/
theorem one_mem_regularFields [NeZero N] (hα : 0 ≤ α) : (1 : SupportField G W) ∈
    regularFields D W hG α := by
  refine ⟨fun j _ p _ ↦ ?_, fun j _ b _ _ ↦ ?_⟩
  · simp only [coe_plaqDev, SupportField.toConfig_extend_one_one, plaq_one, Units.val_one,
      sub_self, CoreLean.SupportCont.hs_zero]
    positivity
  · rw [SupportField.toConfig_extend_one_one, current_one, Pi.zero_apply, Pi.zero_apply,
      norm_zero]
    exact div_nonneg hα (pow_pos (S.spacing_pos j) 3).le

/-- **`𝔘_W(α)` is invariant under the gauge transformations** (the remark after
`def:regular-fields`, from `lem:action`(ii), `lem:norms`(ii) and `eq:current-covariance`).  It
holds for every gauge group: the argument does not use the connectedness of the Core's group
(`CoreLean.current_gauge_of_mem_carrier`). -/
theorem gauge_mem_regularFields {U : SupportField G W} (hU : U ∈ regularFields D W hG α)
    (u : Site S.size → G.carrier) : U.gauge u ∈ regularFields D W hG α := by
  obtain ⟨h1, h2⟩ := hU
  refine ⟨fun j hj p hp ↦ ?_, fun j hj b hb hbj ↦ ?_⟩
  · have hpW : p ∈ plaquettesIn W := plaquettesIn_mono inter_subset_left hp
    rw [SupportField.plaqDev_extend_congr 1 (GField.gauge 1 u) _ hpW,
      SupportField.extend_gauge, plaqDev_gauge]
    exact h1 j hj p hp
  · rw [SupportField.current_extend_congr _ hG 1 (GField.gauge 1 u) _ hb,
      SupportField.extend_gauge, GField.toConfig_gauge,
      current_gauge_of_mem_carrier _ hG _ fun x ↦ (u x).2, AdF1, G.opNorm_Ad (u b.2).2]
    exact h2 j hj b hb hbj

end Regular

/-! ### The plaquette bound of `𝔘(α)` at one order -/

section SmallPlaquettes

variable {G : GaugeGroup N} {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ}

/-- **The plaquettes of a regular field on `W ∩ Ω_j`** (`def:regular-fields`(i)): the plaquettes
of a field of `𝔘_W(α)`, `α ≥ 0`, with corners in `W ∩ Ω_j`, of either orientation and for any
background, are at most `α (a₀/a_j)²`. -/
theorem plaqDev_extend_le_of_mem_regularFields (D : DomainSeq S e he R)
    {W : Finset (Site S.size)} (hG : G.LieInput) {α : ℝ} (hα : 0 ≤ α) {U : SupportField G W}
    (hU : U ∈ regularFields D W hG α) (B : GField G S.size) {j : ℕ} (hj : j ≤ S.k)
    {x : Site S.size} {ν ρ : Fin 4} (hx : plaqCorners x ν ρ ⊆ W ∩ D.Ω j) :
    (plaqDev (U.extend B) (x, ν, ρ) : ℝ) ≤ α * (S.spacing 0 / S.spacing j) ^ 2 := by
  refine plaqDev_le_of_forall_mem_plaquettesIn (by positivity) (fun p hp ↦ ?_) hx
  rw [SupportField.plaqDev_extend_congr B 1 U (plaquettesIn_mono inter_subset_left hp)]
  exact hU.1 j hj p hp

namespace DomainSeq

/-- **The plaquette bound of `𝔘(α)` at the order `n`** (Core, `def:regular-fields`(i),
`eq:plaquette-regular`, the plaquettes of `Ω_n`): the plaquettes of the gauge field `U` of the
torus with corners in `Ω_n`, of either orientation, satisfy `|U(∂p) - 1| ≤ α (a₀/a_n)²`.

A field of the torus whose restriction lies in `𝔘(α)` has this bound at every order `n ≤ k`
(`HasSmallPlaquettes.of_restrict_mem_regularFields_univ`); the statements about a step ask it of
the field at the order `n` of the step.  It is upstream's `PlaqBoundHS` on `Ω_n`
(`DomainSeq.hasSmallPlaquettes_iff_plaqBoundHS`, `Core/SupportedConfigBridge.lean`). -/
def HasSmallPlaquettes (D : DomainSeq S e he R) (n : ℕ) (U : GField G S.size) (α : ℝ) : Prop :=
  ∀ x ν ρ, plaqCorners x ν ρ ⊆ D.Ω n →
    (plaqDev U (x, ν, ρ) : ℝ) ≤ α * (S.spacing 0 / S.spacing n) ^ 2

variable {D : DomainSeq S e he R} {n : ℕ} {U : GField G S.size} {α β : ℝ}

/-- The bound on one plaquette with corners in `Ω_n`. -/
theorem HasSmallPlaquettes.plaqDev_le (h : D.HasSmallPlaquettes n U α) {x : Site S.size}
    {ν ρ : Fin 4} (hx : plaqCorners x ν ρ ⊆ D.Ω n) :
    (plaqDev U (x, ν, ρ) : ℝ) ≤ α * (S.spacing 0 / S.spacing n) ^ 2 :=
  h x ν ρ hx

/-- The bound is monotone in `α`. -/
theorem HasSmallPlaquettes.mono (h : D.HasSmallPlaquettes n U α) (hαβ : α ≤ β) :
    D.HasSmallPlaquettes n U β :=
  fun x ν ρ hx ↦ (h.plaqDev_le hx).trans (by gcongr)

/-- The bound passes to a sequence of domains (of the same scales) with a smaller `Ω_n`. -/
theorem HasSmallPlaquettes.of_Ω_subset {e' : ℕ} {he' : e' ≤ S.mT} {R' : ℕ}
    {D' : DomainSeq S e' he' R'} (h : D.HasSmallPlaquettes n U α) (hΩ : D'.Ω n ⊆ D.Ω n) :
    D'.HasSmallPlaquettes n U α :=
  fun _ _ _ hx ↦ h.plaqDev_le (hx.trans hΩ)

/-- The bound holds at every order whose domain `Ω_n` is empty. -/
theorem hasSmallPlaquettes_of_Ω_eq_empty (h : D.Ω n = ∅) : D.HasSmallPlaquettes n U α :=
  fun x _ _ hx ↦ by simpa [h] using hx (mem_plaqCorners_self x _ _)

/-- For `α ≥ 0` the bound need only be asked of the positive plaquettes of `Ω_n`. -/
theorem hasSmallPlaquettes_iff_forall_mem_plaquettesIn (hα : 0 ≤ α) :
    D.HasSmallPlaquettes n U α ↔
      ∀ p ∈ plaquettesIn (D.Ω n), (plaqDev U p : ℝ) ≤ α * (S.spacing 0 / S.spacing n) ^ 2 :=
  ⟨fun h p hp ↦ h.plaqDev_le (mem_plaquettesIn.1 hp).2,
    fun h _ _ _ hx ↦ plaqDev_le_of_forall_mem_plaquettesIn (by positivity) h hx⟩

/-- The trivial field has the bound, for every `α ≥ 0`. -/
theorem hasSmallPlaquettes_one (hα : 0 ≤ α) : D.HasSmallPlaquettes n (1 : GField G S.size) α :=
  fun _ _ _ _ ↦ by rw [plaqDev_one, NNReal.coe_zero]; positivity

/-- **A field of `𝔘_W(α)` has the bound of `𝔘(α)` at every order `n ≤ k` with `Ω_n ⊆ W`**, for
any background (`def:regular-fields`(i), `def:support`(i)). -/
theorem HasSmallPlaquettes.of_mem_regularFields {W : Finset (Site S.size)} (hG : G.LieInput)
    (hα : 0 ≤ α) {U : SupportField G W} (hU : U ∈ regularFields D W hG α) (B : GField G S.size)
    (hn : n ≤ S.k) (hW : D.Ω n ⊆ W) : D.HasSmallPlaquettes n (U.extend B) α :=
  fun _ _ _ hx ↦ plaqDev_extend_le_of_mem_regularFields D hG hα hU B hn (subset_inter
    (hx.trans hW) hx)

/-- **A field of the torus in `𝔘(α)` has the bound of `𝔘(α)` at every order `n ≤ k`**
(`def:regular-fields`(i), the support `W = 𝕋`). -/
theorem HasSmallPlaquettes.of_restrict_mem_regularFields_univ (hG : G.LieInput) (hα : 0 ≤ α)
    (hU : SupportField.restrict univ U ∈ regularFields D univ hG α) (hn : n ≤ S.k) :
    D.HasSmallPlaquettes n U α := by
  simpa only [SupportField.extend_restrict] using
    of_mem_regularFields hG hα hU U hn (subset_univ _)

end DomainSeq

end SmallPlaquettes

end WilsonLoop

end CoreLean
