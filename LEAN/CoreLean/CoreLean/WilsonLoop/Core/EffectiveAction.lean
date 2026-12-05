import CoreLean.WilsonLoop.Core.EffectiveTerms
import CoreLean.WilsonLoop.Core.Label
import CoreLean.WilsonLoop.Lattice.WeightedAction

/-!
# The effective action of a term of a density

A term of a density of the order `n` of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`,
`def:density`, `eq:density`; [WL] `eq:density-expansion`, `eq:effective-action`) carries the
function

`χ_n(Ω_n) exp A_n(g_n(·)⁻², U_n)`,
`A_n = -A(g_n(·)⁻², U_n) + 𝐄_n(U_n) + 𝐑_n(U_n) + 𝐁_n(U_n, A) - E`,

under its operation.  This file defines, for a label of the order `n`, the data of a density
shared by its terms (the couplings `g_j`, the coefficients `β_j`, `β^c_j` and the families of
regular terms, `DensityCouplings`), and the data of a term (the cut-off functions `φ_j`, the
families of `𝐑`-terms and of boundary terms, the constant `E` and the relic terms,
`TermAction`):

* the regular part `𝐄_n` ([WL] `eq:regular-part`; Core `def:density`(ii)), the `𝐑`-part and the
  boundary part (Core `def:density`(iii)), and the effective action `A_n`
  ([WL] `eq:effective-action`);
* the integrand `χ exp A` of a term, the integrand of `CoreLean.WilsonLoop.ExpansionTerm`, which
  is real and nonnegative at a real exponent (ledger #80).

## Main definitions

* `CoreLean.WilsonLoop.DensityCouplings`, `CoreLean.WilsonLoop.TermAction`: the data of an
  effective action shared by the terms of a density, and the data of one term.
* `CoreLean.WilsonLoop.RelicTerm`: the relic term of a relic region.
* `TermAction.regularPart`, `TermAction.rPart`, `TermAction.boundaryPart`, `TermAction.eval`:
  `𝐄_n`, `𝐑_n`, `𝐁_n` and `A_n`; `TermAction.relicPart`: the sum of the relic terms, whose
  exponential the measures `τ_X` carry.
* `DensityCouplings.IsRealOnReal`, `TermAction.IsRealOnReal`: the families take real values at the
  real arguments of their domains (ledger #80); `TermAction.BackgroundIn`: the background lies in
  the domains of the terms (Core, `def:density`(v)).
* `CoreLean.WilsonLoop.coreIntegrand`: `χ exp A`.
* `TermAction.ofCutoff`, `DensityCouplings.ofCoupling`: the data with no terms besides the action
  (those of the density `ϱ₀`).

## Main results

* `CoreLean.WilsonLoop.TermAction.im_eval_eq_zero`: the effective action is real at a gauge
  field with values in `G`, at a real spacing, at real fluctuation and boundary fields, when the
  background lies in the domains of the terms and the families are real at the real arguments of
  their domains; `TermAction.im_relicPart_eq_zero`, the same for the relic terms.
* `CoreLean.WilsonLoop.TermAction.eval_of_ord_zero`: at the order `0` the effective action is
  `−g₀⁻² A(U) − E`.
* `CoreLean.WilsonLoop.coreIntegrand_nonneg`: at a nonnegative test function and a real exponent,
  `χ exp A` is real and nonnegative; `ExpansionTerm.isPositive_of_coreIntegrand`.

## Implementation notes

* The action `A(w, U)` with the plaquette at `x` weighted by `w(x)`
  (`CoreLean.WilsonLoop.weightedAction`) and the position-dependent coupling `g_n(x)⁻²`
  (`CoreLean.WilsonLoop.invCouplingSq`) are in `Lattice/WeightedAction.lean`; the regions
  `Λ_j^{∼-1}`, `Z_j^∼`, the cut-off functions `φ_j` and the domains of the boundary terms are in
  `Core/Label.lean`.
* The fine lattice is that of the cube system, `Site C.size`; the current is formed at the
  spacing `a`, the fine spacing `a₀` in the Core, which is real.  The background `U_n`, the
  fluctuation fields of the label, its pending variables and the boundary fields of the
  background are arguments of `TermAction.eval`; the step and the operation which form a term
  supply them.
* The terms of the regular families and of the `𝐑`-families are normalised by their values at
  the trivial configuration `1`, read at its pair `(1, J(1)|_X)`; `J(1) = 0`
  (`CoreLean.WilsonLoop.current_one`), so this is the trivial pair.
* `Λ_j^{∼-1}` is formed with the grid `𝗋_j` (Core, the last sentence of `def:density`); `Z_j^∼`,
  in the condition on the domains of the boundary terms, with the grid `π_j` of the family (Core,
  `def:other-terms`(ii), which does not name the grid; the support `X^♮` is formed with `π_j`).
* The domains of the `𝐑`-terms which are collected (Core, `def:collection`) are data of the
  term (ledger #90).
-/

open Finset

open scoped NNReal

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N n : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-! ### The data of an effective action -/


variable (N) in
/-- **A relic term** of a relic region `(X, m)` (Core, `def:other-terms`(iii)): a marked cube `□`
of `π_m` and a function `𝖢(q, Ad_r F, h)`, a family of boundary terms at the scale `m` read at
the domain `{□}`; it may depend on the pending variables of the region.  Its properties, every
property of a boundary term except the bound, and the reality, the bound above and the bound of
the differences in the place of the bound, are `BoundaryFamily.IsRelicTerm`. -/
structure RelicTerm (C : CubeSystem) (P : Type*) (m : ℕ) (hm : m ≤ C.k) where
  /-- The marked cube `□`. -/
  cube : (C.pi m hm).Idx
  /-- The term, as a family of boundary terms at the scale `m` read at the domain `{□}`. -/
  term : BoundaryFamily N (C.pi m hm) m P

/-- The vanishing relic term, with the marked cube `0`. -/
instance {C : CubeSystem} {P : Type*} {m : ℕ} {hm : m ≤ C.k} : Zero (RelicTerm N C P m hm) :=
  ⟨⟨0, 0⟩⟩

@[simp]
theorem RelicTerm.zero_term {C : CubeSystem} {P : Type*} {m : ℕ} {hm : m ≤ C.k} :
    (0 : RelicTerm N C P m hm).term = 0 := rfl

variable (N) in
/-- **The data of an effective action shared by the terms of a density** (Core, `def:density`:
"there are numbers `β_1, …, β_n` and families `𝐄^{(j)}` of regular terms …, numbers
`β^c_1, …, β^c_n` and families `𝐄^{(j)}_c` … and a finite set of terms"): the couplings `g_j`,
the coefficients `β_j` and `β^c_j`, and the two families of regular terms `𝐄^{(j)}` and
`𝐄^{(j)}_c`, for every scale `j ≤ k`.  The data of each term is a `TermAction`.  The properties
of the Core are predicates on these data (`Core/EffectiveTerms.lean`). -/
structure DensityCouplings (C : CubeSystem) where
  /-- The couplings `g_j`. -/
  coupling : ℕ → ℝ
  /-- The coefficients `β_j` of the first family of regular terms. -/
  β : ℕ → ℝ
  /-- The coefficients `β^c_j` of the second family of regular terms. -/
  βc : ℕ → ℝ
  /-- The first family of regular terms `𝐄^{(j)}`. -/
  E : (j : ℕ) → (hj : j ≤ C.k) → RegularFamily N (C.pi j hj) (C.cells j hj)
  /-- The second family of regular terms `𝐄^{(j)}_c` (Core, `def:derived-terms`). -/
  Ec : (j : ℕ) → (hj : j ≤ C.k) → RegularFamily N (C.pi j hj) (C.cells j hj)

variable (N) in
/-- **The data of the effective action of one term of a density** (Core, `def:density`: "a finite
set of terms, each with a label of the order `n`, with families `𝐑^{(j)}` of `𝐑`-terms and
`𝐁^{(j)}` of boundary terms for its label, a number `E`"; [WL] `eq:effective-action`): the cut-off
functions `φ_j` of the position-dependent coupling, which depend on the regions `Λ_j` of the
label, the families of `𝐑`-terms `𝐑^{(j)}` with the domains which are collected, the families of
boundary terms `𝐁^{(j)}` (whose terms may depend on pending variables of type `P`), the constant
`E`, and the relic terms of the relic regions. -/
structure TermAction (C : CubeSystem) (P : Type*) where
  /-- The cut-off functions `φ_j` of the position-dependent coupling. -/
  cutoff : ℕ → Site C.size → ℝ
  /-- The families of `𝐑`-terms `𝐑^{(j)}`. -/
  R : (j : ℕ) → (hj : j ≤ C.k) → RTermFamily N (C.pi j hj)
  /-- The domains of the `𝐑`-terms of the scale `j` which are collected (Core,
  `def:collection`); their terms are not part of `𝐑_n`. -/
  collected : (j : ℕ) → (hj : j ≤ C.k) → Set (Finset (C.pi j hj).Idx)
  /-- The families of boundary terms `𝐁^{(j)}`. -/
  B : (j : ℕ) → (hj : j ≤ C.k) → BoundaryFamily N (C.pi j hj) j P
  /-- The constant `E`. -/
  const : ℝ
  /-- The relic term of a relic region `(X, m)`, given as the pair `(m, X)`. -/
  relic : (r : ℕ × Finset (Site C.size)) → (hr : r.1 ≤ C.k) → RelicTerm N C P r.1 hr


namespace TermAction

variable {C : CubeSystem} {P : Type*} (T : TermAction N C P) (D : DensityCouplings N C) {m : ℕ}
  (ℓ : Label C m) {G : GaugeGroup N} (a : ℂ) (hG : G.LieInput)

/-- **The regular part** `𝐄_m(U)` ([WL] `eq:regular-part`; Core, `def:density`(ii)):
`∑_{j=1}^{m} ∑_{z ∈ T^{(j)} ∩ Λ_j^{∼-1}} [𝐄^{(j)}(Λ_j, U, z) - 𝐄^{(j)}(Λ_j, 1, z)
+ 𝐄^{(j)}_c(Λ_j, U, z) - 𝐄^{(j)}_c(Λ_j, 1, z)] - ∑_{j=1}^{m} (β_j + β^c_j) A(φ_j, U)`, with the
families and coefficients of the density and the cut-off functions of the term. -/
def regularPart (U : Config N C.size) : ℂ :=
  ∑ j : Fin m,
    ((∑ z ∈ (C.cells (j + 1) (ℓ.succ_le_k j)).pointsIn (ℓ.innerΛ (j + 1) (ℓ.succ_le_k j)),
      ((D.E (j + 1) (ℓ.succ_le_k j)).sumIn a hG (ℓ.Λ (j + 1)) U z -
          (D.E (j + 1) (ℓ.succ_le_k j)).sumIn a hG (ℓ.Λ (j + 1)) 1 z +
        ((D.Ec (j + 1) (ℓ.succ_le_k j)).sumIn a hG (ℓ.Λ (j + 1)) U z -
          (D.Ec (j + 1) (ℓ.succ_le_k j)).sumIn a hG (ℓ.Λ (j + 1)) 1 z))) -
      ((D.β (j + 1) + D.βc (j + 1) : ℝ) : ℂ) * weightedAction (T.cutoff (j + 1)) U)

open Classical in
/-- The domains `X ∈ 𝐃_{j+1}` with `X ⊂ Λ_{j+1}^{∼-1}` which are not collected: those of the terms
of the `𝐑`-part (Core, `def:density`(iii)). -/
noncomputable def rDomains (j : Fin m) : Finset (Finset (C.pi (j + 1) (ℓ.succ_le_k j)).Idx) :=
  (Cubes.domains (C.pi (j + 1) (ℓ.succ_le_k j)).num).filter fun X ↦
    (C.pi (j + 1) (ℓ.succ_le_k j)).unionSites X ⊆ ℓ.innerΛ (j + 1) (ℓ.succ_le_k j) ∧
      X ∉ T.collected (j + 1) (ℓ.succ_le_k j)

/-- **The `𝐑`-part** `𝐑_m(U)` (Core, `def:density`(iii); [WL] `eq:effective-action`(c)): the sum
over the scales `1 ≤ j ≤ m` and the domains `X ∈ 𝐃_j` with `X ⊂ Λ_j^{∼-1}` which are not
collected of `𝐑^{(j)}(X, U) - 𝐑^{(j)}(X, 1)`, the terms read at the pairs `(U|_{X^{∼w}},
J(U)|_{X^{∼w}})`. -/
def rPart (U : Config N C.size) : ℂ :=
  ∑ j : Fin m, ∑ X ∈ T.rDomains ℓ j,
    (T.R (j + 1) (ℓ.succ_le_k j) X (PairOn.ofCurrent a hG _ U) -
      T.R (j + 1) (ℓ.succ_le_k j) X (PairOn.ofCurrent a hG _ 1))

/-- **The boundary part** `𝐁_m(U, A)` (Core, `def:density`(iii); [WL] `eq:effective-action`(d)):
the sum over the scales `1 ≤ j ≤ m` and the domains `X ∈ 𝐃_j` which meet `Ω_j` and `Z_j^∼` of the
boundary terms at the pair `(U|_{X^♮}, J(U)|_{X^♮})`, at the fluctuation fields `F` and the
pending variables `p` of the label, at the rotation `1`, and at the boundary fields `h_i`,
`1 ≤ i ≤ j`. -/
def boundaryPart (U : Config N C.size) (F : ScaleForms N C.size) (p : P)
    (h : ScaleForms N C.size) : ℂ :=
  ∑ j : Fin m, ∑ X ∈ ℓ.boundaryDomains j,
    T.B (j + 1) (ℓ.succ_le_k j) X (PairOn.ofCurrent a hG _ U) F p 1 fun i ↦ h (i + 1)

/-- **The effective action** `A_m(g_m(·)⁻², U)` ([WL] `eq:effective-action`; Core, `eq:density`):
`-A(g_m(·)⁻², U) + 𝐄_m(U) + 𝐑_m(U) + 𝐁_m(U, A) - E`, with the data `D` of the density and the
data of the term, at the background `U`, the fluctuation fields `F`, the pending variables `p` and
the boundary fields `h`. -/
def eval (U : Config N C.size) (F : ScaleForms N C.size) (p : P) (h : ScaleForms N C.size) : ℂ :=
  -weightedAction (invCouplingSq D.coupling T.cutoff m) U + T.regularPart D ℓ a hG U +
    T.rPart ℓ a hG U + T.boundaryPart ℓ a hG U F p h - T.const

/-- **The relic part**: the sum over the relic regions `(X, m)` of the label of their relic
terms, at the pair `(U|_{□^♮}, J(U)|_{□^♮})` of the marked cube, at the fluctuation fields `F`,
the pending variables `p`, the rotation `1` and the boundary fields `h_i`, `1 ≤ i ≤ m`.  Its
exponential is the factor of the measures `τ_X` which depends on the background (Core, the remark
after `def:density`: the measures are free of the background up to relic terms); a term of a
density carries it in its integrand (`CoreLean.WilsonLoop.DensityTerm`). -/
def relicPart (U : Config N C.size) (F : ScaleForms N C.size) (p : P)
    (h : ScaleForms N C.size) : ℂ :=
  ∑ r ∈ ℓ.relics.attach,
    (T.relic r.1 (ℓ.relic_scale_le_k r.2)).term {(T.relic r.1 (ℓ.relic_scale_le_k r.2)).cube}
      (PairOn.ofCurrent a hG _ U) F p 1 fun i ↦ h (i + 1)

variable (G)

/-- **The terms of a term action of the order `ord` take real values at the real arguments of
their domains** (ledger #80; see `PairOn.IsRealOn`; for the relic terms, Core
`def:other-terms`(iii)): the families of the scales `1 ≤ j ≤ ord` and the relic terms of the
scales `1 ≤ m ≤ ord`, the ones which the effective action of a term of the order `ord` reads.
The families of the other scales are not constrained. -/
structure IsRealOnReal (ord : ℕ) : Prop where
  /-- The `𝐑`-terms are real at the real pairs of their domains. -/
  rTerm : ∀ j hj, 1 ≤ j → j ≤ ord → (T.R j hj).IsRealOnReal G
  /-- The boundary terms are real at the real arguments of their domains. -/
  boundary : ∀ j hj, 1 ≤ j → j ≤ ord → (T.B j hj).IsRealOnReal G
  /-- The relic terms are real at the real arguments of their domains. -/
  relic : ∀ r hr, 1 ≤ r.1 → r.1 ≤ ord → (T.relic r hr).term.IsRealAt G {(T.relic r hr).cube}

/-- At the order `0` there is nothing to ask. -/
theorem isRealOnReal_zero : T.IsRealOnReal G 0 :=
  ⟨fun _ _ h1 h0 ↦ absurd (h1.trans h0) (by norm_num),
    fun _ _ h1 h0 ↦ absurd (h1.trans h0) (by norm_num),
    fun _ _ h1 h0 ↦ absurd (h1.trans h0) (by norm_num)⟩

variable {G T}

/-- The reality up to the order `m` gives the reality up to every lower order. -/
theorem IsRealOnReal.mono {m m' : ℕ} (h : T.IsRealOnReal G m) (hm : m' ≤ m) :
    T.IsRealOnReal G m' :=
  ⟨fun j hj h1 h' ↦ h.rTerm j hj h1 (h'.trans hm),
    fun j hj h1 h' ↦ h.boundary j hj h1 (h'.trans hm),
    fun r hr h1 h' ↦ h.relic r hr h1 (h'.trans hm)⟩

/-- The `𝐑`-terms of the scale `j + 1` of a term with a label of the order `m`, `j : Fin m`, are
real at the real pairs of their domains. -/
theorem IsRealOnReal.rTerm_succ (h : T.IsRealOnReal G m) (j : Fin m) :
    (T.R (j + 1) (ℓ.succ_le_k j)).IsRealOnReal G :=
  h.rTerm _ _ (Nat.succ_pos _) j.isLt

/-- The boundary terms of the scale `j + 1` of a term with a label of the order `m`, `j : Fin m`,
are real at the real arguments of their domains. -/
theorem IsRealOnReal.boundary_succ (h : T.IsRealOnReal G m) (j : Fin m) :
    (T.B (j + 1) (ℓ.succ_le_k j)).IsRealOnReal G :=
  h.boundary _ _ (Nat.succ_pos _) j.isLt

variable {ℓ} in
/-- The relic terms of the relic regions of a label of the order `m` are real at the real
arguments of their domains. -/
theorem IsRealOnReal.relic_mem (h : T.IsRealOnReal G m) {r : ℕ × Finset (Site C.size)}
    (hr : r ∈ ℓ.relics) :
    (T.relic r (ℓ.relic_scale_le_k hr)).term.IsRealAt G
      {(T.relic r (ℓ.relic_scale_le_k hr)).cube} :=
  h.relic _ _ (ℓ.relic_scale _ hr).1 (ℓ.relic_scale _ hr).2

/-- **The background lies in the domains of the terms** (Core, `def:density`(v), and the spaces of
the regular terms, on which these are defined): the pairs `(U|_X, J(U)|_X)` of the background `U`
and of the trivial configuration lie in the sets `𝔘` and `𝔓` of the regular terms at the domains
in `Λ_j` and in the domains of the `𝐑`-terms of the `𝐑`-part, and the triples of the pair, the
rotation `1` and the boundary fields `h` lie in the domains of the boundary terms of the boundary
part and of the relic terms, at the fluctuation fields `F` and the pending variables `p`.  The
membership of the trivial pair in the domains of the `𝐑`-terms is also a property of the
families (`RTermFamily.IsBounded.trivial_mem`). -/
structure BackgroundIn (𝔘 𝔓 : (j : ℕ) → (hj : j ≤ C.k) → PairSets N (C.pi j hj))
    (U : Config N C.size) (F : ScaleForms N C.size) (p : P) (h : ScaleForms N C.size) : Prop where
  /-- The background and the trivial configuration lie in the sets of the regular terms. -/
  regular : ∀ (j : Fin m), ∀ X ∈ Cubes.domains (C.pi (j + 1) (ℓ.succ_le_k j)).num,
    (C.pi (j + 1) (ℓ.succ_le_k j)).unionSites X ⊆ ℓ.Λ (j + 1) → ∀ V ∈ ({U, 1} : Set _),
      PairOn.ofCurrent a hG _ V ∈ 𝔘 (j + 1) (ℓ.succ_le_k j) X ∧
        PairOn.ofCurrent a hG _ V ∈ 𝔓 (j + 1) (ℓ.succ_le_k j) X
  /-- The background and the trivial configuration lie in the domains of the `𝐑`-terms. -/
  rTerm : ∀ (j : Fin m), ∀ X ∈ T.rDomains ℓ j, ∀ V ∈ ({U, 1} : Set _),
    PairOn.ofCurrent a hG _ V ∈ (T.R (j + 1) (ℓ.succ_le_k j)).domain X
  /-- The background lies in the domains of the boundary terms. -/
  boundary : ∀ (j : Fin m), ∀ X ∈ ℓ.boundaryDomains j,
    (PairOn.ofCurrent a hG _ U, 1, fun i : Fin _ ↦ h (i + 1)) ∈
      (T.B (j + 1) (ℓ.succ_le_k j)).domain X F p
  /-- The background lies in the domains of the relic terms. -/
  relic : ∀ r (hr : r ∈ ℓ.relics),
    (PairOn.ofCurrent a hG _ U, 1, fun i : Fin _ ↦ h (i + 1)) ∈
      (T.relic r (ℓ.relic_scale_le_k hr)).term.domain {(T.relic r (ℓ.relic_scale_le_k hr)).cube} F p

end TermAction

namespace DensityCouplings

variable {C : CubeSystem} (D : DensityCouplings N C) (G : GaugeGroup N)

/-- **The regular terms of a density of the order `ord` take real values at the real pairs of
their sets** `𝔘`, `𝔓` (ledger #80), at the scales `1 ≤ j ≤ ord`.  The families of the other
scales are not constrained. -/
structure IsRealOnReal (𝔘 𝔓 : (j : ℕ) → (hj : j ≤ C.k) → PairSets N (C.pi j hj)) (ord : ℕ) :
    Prop where
  /-- The regular terms `𝐄^{(j)}` are real at the real pairs of `𝔘`. -/
  regular : ∀ j hj, 1 ≤ j → j ≤ ord → (D.E j hj).IsRealOnReal G (𝔘 j hj)
  /-- The regular terms `𝐄^{(j)}_c` are real at the real pairs of `𝔓`. -/
  regularC : ∀ j hj, 1 ≤ j → j ≤ ord → (D.Ec j hj).IsRealOnReal G (𝔓 j hj)

variable {𝔘 𝔓 : (j : ℕ) → (hj : j ≤ C.k) → PairSets N (C.pi j hj)}

/-- At the order `0` there is nothing to ask. -/
theorem isRealOnReal_zero : D.IsRealOnReal G 𝔘 𝔓 0 :=
  ⟨fun _ _ h1 h0 ↦ absurd (h1.trans h0) (by norm_num),
    fun _ _ h1 h0 ↦ absurd (h1.trans h0) (by norm_num)⟩

variable {D G}

/-- The reality up to the order `m` gives the reality up to every lower order. -/
theorem IsRealOnReal.mono {m m' : ℕ} (h : D.IsRealOnReal G 𝔘 𝔓 m) (hm : m' ≤ m) :
    D.IsRealOnReal G 𝔘 𝔓 m' :=
  ⟨fun j hj h1 h' ↦ h.regular j hj h1 (h'.trans hm),
    fun j hj h1 h' ↦ h.regularC j hj h1 (h'.trans hm)⟩

/-- The regular terms `𝐄^{(j+1)}` of a density with a label of the order `m`, `j : Fin m`, are
real at the real pairs of `𝔘`. -/
theorem IsRealOnReal.regular_succ {m : ℕ} (h : D.IsRealOnReal G 𝔘 𝔓 m) (ℓ : Label C m)
    (j : Fin m) : (D.E (j + 1) (ℓ.succ_le_k j)).IsRealOnReal G (𝔘 _ (ℓ.succ_le_k j)) :=
  h.regular _ _ (Nat.succ_pos _) j.isLt

/-- The regular terms `𝐄^{(j+1)}_c` of a density with a label of the order `m`, `j : Fin m`, are
real at the real pairs of `𝔓`. -/
theorem IsRealOnReal.regularC_succ {m : ℕ} (h : D.IsRealOnReal G 𝔘 𝔓 m) (ℓ : Label C m)
    (j : Fin m) : (D.Ec (j + 1) (ℓ.succ_le_k j)).IsRealOnReal G (𝔓 _ (ℓ.succ_le_k j)) :=
  h.regularC _ _ (Nat.succ_pos _) j.isLt

end DensityCouplings

namespace TermAction

variable {C : CubeSystem} {P : Type*} {T : TermAction N C P} {D : DensityCouplings N C} {m : ℕ}
  {ℓ : Label C m} {G : GaugeGroup N} {a : ℂ} {hG : G.LieInput}

/-- The sum of a family of regular terms which are real at the real pairs of the sets `𝔘` is real
at a configuration whose pairs at the domains in `Λ` are real and lie in the sets. -/
theorem im_sumIn_eq_zero {π c : CubeGrid C.size} {E : RegularFamily N π c} {𝔘 : PairSets N π}
    (hE : E.IsRealOnReal G 𝔘) {Λ : Finset (Site C.size)} {V : Config N C.size}
    (hV : ∀ X ∈ Cubes.domains π.num, π.unionSites X ⊆ Λ →
      PairOn.ofCurrent a hG _ V ∈ 𝔘 X ∧ (PairOn.ofCurrent a hG (π.unionSites X) V).IsReal G)
    (z : c.Idx) : (E.sumIn a hG Λ V z).im = 0 := by
  simp only [RegularFamily.sumIn, Complex.im_sum]
  refine sum_eq_zero fun X hX ↦ ?_
  obtain ⟨hXd, -, hXΛ⟩ := by simpa only [mem_filter] using hX
  exact hE X z _ (hV X hXd hXΛ).1 (hV X hXd hXΛ).2

/-- **The effective action is real** at a gauge field `U` with values in `G`, at a real spacing,
at fluctuation fields and boundary fields with values in `𝔤`, when the background lies in the
domains of the terms (Core, `def:density`(v)) and all the families of terms take real values at
the real arguments of their domains (ledger #80: the exponent of a term of a density is real at
the real configurations). -/
theorem im_eval_eq_zero {𝔘 𝔓 : (j : ℕ) → (hj : j ≤ C.k) → PairSets N (C.pi j hj)}
    (hD : D.IsRealOnReal G 𝔘 𝔓 m) (hT : T.IsRealOnReal G m) (ha : a.im = 0) {U : Config N C.size}
    (hU : LatticeKappa.IsGField G U) {F : ScaleForms N C.size} (hF : ∀ i μ x, F i μ x ∈ G.lie)
    {p : P} {h : ScaleForms N C.size} (hh : ∀ i μ x, h i μ x ∈ G.lie)
    (hmem : T.BackgroundIn ℓ a hG 𝔘 𝔓 U F p h) : (T.eval D ℓ a hG U F p h).im = 0 := by
  have hgf := hU.gauge
  have hq : ∀ X : Finset (Site C.size), (PairOn.ofCurrent a hG X U).IsReal G :=
    fun _ ↦ PairOn.isReal_ofCurrent hG ha hU
  have h1 : ∀ X : Finset (Site C.size), (PairOn.ofCurrent a hG X (1 : Config N C.size)).IsReal G :=
    fun X ↦ by rw [PairOn.ofCurrent_one]; exact PairOn.trivial_isReal
  have hreg : (T.regularPart D ℓ a hG U).im = 0 := by
    simp only [regularPart, Complex.im_sum, Complex.sub_im, Complex.add_im, Complex.mul_im,
      Complex.ofReal_im, Complex.ofReal_re, zero_mul, im_weightedAction_eq_zero _ hgf, mul_zero,
      add_zero, sub_zero]
    refine sum_eq_zero fun j _ ↦ sum_eq_zero fun z _ ↦ ?_
    have hE := hD.regular_succ ℓ j
    have hEc := hD.regularC_succ ℓ j
    rw [im_sumIn_eq_zero hE (fun X hX hXΛ ↦ ⟨(hmem.regular j X hX hXΛ U (by simp)).1, hq _⟩),
      im_sumIn_eq_zero hE (fun X hX hXΛ ↦ ⟨(hmem.regular j X hX hXΛ 1 (by simp)).1, h1 _⟩),
      im_sumIn_eq_zero hEc (fun X hX hXΛ ↦ ⟨(hmem.regular j X hX hXΛ U (by simp)).2, hq _⟩),
      im_sumIn_eq_zero hEc (fun X hX hXΛ ↦ ⟨(hmem.regular j X hX hXΛ 1 (by simp)).2, h1 _⟩)]
    simp
  have hr : (T.rPart ℓ a hG U).im = 0 := by
    simp only [rPart, Complex.im_sum, Complex.sub_im]
    refine sum_eq_zero fun j _ ↦ sum_eq_zero fun X hX ↦ ?_
    have hR := hT.rTerm_succ ℓ j
    rw [hR X _ (hmem.rTerm j X hX U (by simp)) (hq _),
      hR X _ (hmem.rTerm j X hX 1 (by simp)) (h1 _), sub_zero]
  have hb : (T.boundaryPart ℓ a hG U F p h).im = 0 := by
    simp only [boundaryPart, Complex.im_sum]
    exact sum_eq_zero fun j _ ↦ sum_eq_zero fun X hX ↦
      hT.boundary_succ ℓ j X F p _
        (hmem.boundary j X hX) ⟨hq _, hF, fun _ ↦ G.carrier.one_mem, fun i ↦ hh (i + 1)⟩
  simp [eval, hreg, hr, hb, im_weightedAction_eq_zero _ hgf]

/-- **The relic part is real** at a gauge field with values in `G`, at a real spacing, at
fluctuation and boundary fields with values in `𝔤`, when the background lies in the domains of
the relic terms (Core, `def:density`(v)) and these take real values at the real arguments of
their domains (Core, `def:other-terms`(iii)). -/
theorem im_relicPart_eq_zero (hT : T.IsRealOnReal G m) (ha : a.im = 0) {U : Config N C.size}
    (hU : LatticeKappa.IsGField G U) {F : ScaleForms N C.size} (hF : ∀ i μ x, F i μ x ∈ G.lie)
    {p : P} {h : ScaleForms N C.size} (hh : ∀ i μ x, h i μ x ∈ G.lie)
    (hmem : ∀ r (hr : r ∈ ℓ.relics), (PairOn.ofCurrent a hG _ U, 1, fun i : Fin _ ↦ h (i + 1)) ∈
      (T.relic r (ℓ.relic_scale_le_k hr)).term.domain
        {(T.relic r (ℓ.relic_scale_le_k hr)).cube} F p) :
    (T.relicPart ℓ a hG U F p h).im = 0 := by
  simp only [relicPart, Complex.im_sum]
  exact sum_eq_zero fun r _ ↦ hT.relic_mem r.2 F p _ (hmem r.1 r.2)
    ⟨PairOn.isReal_ofCurrent hG ha hU, hF, fun _ ↦ G.carrier.one_mem, fun i ↦ hh (i + 1)⟩

end TermAction

/-! ### Effective actions with no terms, and the order `0` -/

namespace TermAction

variable {C : CubeSystem} {P : Type*}

/-- **The effective action with no terms besides the action**: the cut-off functions `φ`, the
constant `E`, vanishing families and relic terms, and no collected domains. -/
def ofCutoff (φ : ℕ → Site C.size → ℝ) (E : ℝ) : TermAction N C P where
  cutoff := φ
  R _ _ := 0
  collected _ _ := ∅
  B _ _ := 0
  const := E
  relic _ _ := 0

@[simp] theorem ofCutoff_cutoff (φ : ℕ → Site C.size → ℝ) (E : ℝ) :
    (ofCutoff (N := N) (P := P) φ E).cutoff = φ := rfl

@[simp] theorem ofCutoff_R (φ : ℕ → Site C.size → ℝ) (E : ℝ) (j : ℕ) (hj : j ≤ C.k) :
    (ofCutoff (N := N) (P := P) φ E).R j hj = 0 := rfl

@[simp] theorem ofCutoff_B (φ : ℕ → Site C.size → ℝ) (E : ℝ) (j : ℕ) (hj : j ≤ C.k) :
    (ofCutoff (N := N) (P := P) φ E).B j hj = 0 := rfl

@[simp] theorem ofCutoff_const (φ : ℕ → Site C.size → ℝ) (E : ℝ) :
    (ofCutoff (N := N) (P := P) φ E).const = E := rfl

@[simp] theorem ofCutoff_relic (φ : ℕ → Site C.size → ℝ) (E : ℝ) (r : ℕ × Finset (Site C.size))
    (hr : r.1 ≤ C.k) : (ofCutoff (N := N) (P := P) φ E).relic r hr = 0 := rfl

variable (T : TermAction N C P) (D : DensityCouplings N C) (ℓ : Label C 0) {G : GaugeGroup N}
  (a : ℂ) (hG : G.LieInput) (U : Config N C.size) (F : ScaleForms N C.size) (p : P)
  (h : ScaleForms N C.size)

/-- **The effective action of a term of the order `0`** is `−g₀⁻² A(U) − E`: there are no regular,
`𝐑`- or boundary terms. -/
theorem eval_of_ord_zero :
    T.eval D ℓ a hG U F p h = -weightedAction (fun _ ↦ (D.coupling 0 ^ 2)⁻¹) U - T.const := by
  simp [eval, regularPart, rPart, boundaryPart, invCouplingSq]

/-- A term of the order `0` has no relic terms. -/
@[simp]
theorem relicPart_of_ord_zero : T.relicPart ℓ a hG U F p h = 0 :=
  sum_eq_zero fun ⟨r, hr⟩ _ ↦ by simp at hr

end TermAction

namespace DensityCouplings

variable {C : CubeSystem}

/-- The data shared by the terms of a density with the couplings `g`, the coefficients `0` and no
regular terms. -/
def ofCoupling (g : ℕ → ℝ) : DensityCouplings N C where
  coupling := g
  β _ := 0
  βc _ := 0
  E _ _ := 0
  Ec _ _ := 0

@[simp] theorem ofCoupling_coupling (g : ℕ → ℝ) : (ofCoupling (N := N) (C := C) g).coupling = g :=
  rfl

@[simp] theorem ofCoupling_β (g : ℕ → ℝ) : (ofCoupling (N := N) (C := C) g).β = 0 := rfl

@[simp] theorem ofCoupling_βc (g : ℕ → ℝ) : (ofCoupling (N := N) (C := C) g).βc = 0 := rfl

@[simp] theorem ofCoupling_E (g : ℕ → ℝ) (j : ℕ) (hj : j ≤ C.k) :
    (ofCoupling (N := N) (C := C) g).E j hj = 0 := rfl

@[simp] theorem ofCoupling_Ec (g : ℕ → ℝ) (j : ℕ) (hj : j ≤ C.k) :
    (ofCoupling (N := N) (C := C) g).Ec j hj = 0 := rfl

end DensityCouplings

/-! ### The integrand of a term -/

open scoped ComplexOrder

/-- **The function `χ exp A` under the operation of a term** (Core, `def:density`, `eq:density`):
the integrand `χ_n(Ω_n) exp A_n` of a term, a complex number, the integrand of
`CoreLean.WilsonLoop.ExpansionTerm`.  It is meaningful as the density of a positive measure,
that is, it is real and nonnegative, when the test function `χ` is nonnegative and the exponent
`A` is real (`coreIntegrand_nonneg`); the exponent of a term of a density is real at the real
fields by `TermAction.im_eval_eq_zero`, given that the families of terms are real at real
arguments (ledger #80). -/
def coreIntegrand (χ : ℝ) (A : ℂ) : ℂ := χ * Complex.exp A

/-- At a nonnegative test function and a real exponent, `χ exp A` is the nonnegative real
`χ e^{Re A}`. -/
theorem coreIntegrand_eq_ofReal {χ : ℝ} {A : ℂ} (hA : A.im = 0) :
    coreIntegrand χ A = ((χ * Real.exp A.re : ℝ) : ℂ) := by
  have hA' : A = (A.re : ℂ) := Complex.ext rfl (by simpa using hA)
  rw [coreIntegrand, hA', ← Complex.ofReal_exp]
  push_cast
  simp

/-- **`χ exp A` is real and nonnegative** at a nonnegative test function and a real exponent
(ledger #80). -/
theorem coreIntegrand_nonneg {χ : ℝ} {A : ℂ} (hχ : 0 ≤ χ) (hA : A.im = 0) :
    0 ≤ coreIntegrand χ A := by
  rw [coreIntegrand_eq_ofReal hA]
  exact Complex.zero_le_real.2 (mul_nonneg hχ (Real.exp_pos _).le)

/-- A term whose integrand is `χ exp A` with a nonnegative test function and a real exponent is
positive. -/
theorem ExpansionTerm.isPositive_of_coreIntegrand {V : Type*} [MeasurableSpace V]
    {t : ExpansionTerm V} {χ : t.Field → ℝ} {A : t.Field → ℂ}
    (ht : ∀ x, t.integrand x = coreIntegrand (χ x) (A x)) (hχ : ∀ x, 0 ≤ χ x)
    (hA : ∀ x, (A x).im = 0) : t.IsPositive :=
  fun x ↦ (ht x).symm ▸ coreIntegrand_nonneg (hχ x) (hA x)

/-- The integrand of the fields of a term is measurable when the test function and the exponent
are. -/
theorem Measurable.coreIntegrand {Φ : Type*} [MeasurableSpace Φ] {χ : Φ → ℝ} {A : Φ → ℂ}
    (hχ : Measurable χ) (hA : Measurable A) :
    Measurable fun φ ↦ CoreLean.WilsonLoop.coreIntegrand (χ φ) (A φ) :=
  (Complex.measurable_ofReal.comp hχ).mul (Complex.measurable_exp.comp hA)

end WilsonLoop

end CoreLean
