module

public import CoreLean.OldTerms
public import CoreLean.DT4c
public import CoreLean.DA4
public import CoreLean.CubeAsm3

@[expose] public section

/-! # `def:constituents`: the constituents of the old terms

BALABAN_CORE.tex, `def:constituents` (in the setting of `prop:localised-action`): "for a union `S` of cubes of `π^1_0`
let `Ŝ` be the union of the cubes of `π_n` whose interiors meet `S`. A constituent `𝔠` is one of the following, with
its centre `Y_𝔠`, a union of cubes of `π_n`, and with its function `𝖪_𝔠` of a pair and of a `1`-form `𝓗`.
(i) A pair `(τ, □)` of a term `τ = (j, X, z) ∈ 𝒯` which is treated directly and of an index `□ ∈ 𝒢` whose function
`ζ_□` does not vanish at some site of `X`. Its centre is `X̂`, and `𝖪_𝔠 ≔ ∫₀¹D_{X,ζ_□}(t) dt` […].
(ii) A pair `(τ, □)` of an action term `τ = (j, z) ∈ 𝒯` which is treated directly and of an index `□ ∈ 𝒢` whose
function does not vanish at some site of the cube `X'` of the radius `a_j + a₀` about `z`. Its centre is `X̂'`, and
`𝖪_𝔠 ≔ −β_j∫₀¹𝖣^a(t) dt`, with the function of Lemma `lem:direct-action` for `w = φ_j` and `ζ = ζ_□`.
(iii) A cube `□ ∈ 𝒢_l`, `2 ≤ l ≤ n + 1`, whose function `ζ_□` does not vanish identically. Its centre is `□̂₀`, and
`𝖪_□ ≔ Σ_τ w_τ𝖼^{Z_τ}_τ` (`eq:cube-constituent`)."

The cubes of `π_n` are the cells of the side `Ma_n = stepSide S n` about the points of the lattice of that spacing,
and a union of them is given by its set of centres (`hatSet`). The partition of the sequence is `seqZeta S n` on the
indices `GIdx S n` (a cube of `𝒢_l` is an index `some ⟨m, k⟩` with `m = l − 1`). The functions of the first two kinds
(`KDirect`, `KAction`) are those of the definition at a pair on `X` and a form `𝓗`; the function of the third kind is
formed from the gauge of the cube (`h = 𝔥`, `Θ`) and from charts of the boxes (`cZ`), as in `lem:cube-terms`, with the
function `ζ_□` of the partition of the sequence (`KCube`).
* `hatSet`, `actCube`, `Constituent`, `Constituent.Valid`, `Constituent.centreOf`, `zetaSite`, `KDirect`, `KAction`,
  `boxFn`, `termWeight`, `KCube`. -/

open Set
open scoped Matrix.Norms.L2Operator Interval

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete StepCubes

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

variable (S : SeqDom) (n : ℕ)

/-- **`Ŝ`**: the centres of the cubes of `π_n` whose interiors meet `X`. -/
def hatSet (X : Set (Tor (ellT S.L S.mT))) : Set (Tor (ellT S.L S.mT)) :=
  {c | c ∈ Lat (ellT S.L S.mT) (stepSide S n) ∧ ∃ x ∈ X, ‖x - c‖ < stepSide S n / 2}

/-- **The cube `X'` of the radius `a_j + a₀` about `z`**, as a set of the torus. -/
def actCube (j : ℕ) (z : Site (SequenceAverages.N0 S)) : Set (Tor (ellT S.L S.mT)) :=
  S.ef '' DirectAction.cubeX S.L j z

/-- **The constituents** (before the conditions of `Constituent.Valid`): `direct j X z □`, `action j z □`, and
`cube m k` for the cube `k` of `𝒢_{m+1}`. -/
inductive Constituent
  | direct (j : ℕ) (X : Set (Tor (ellT S.L S.mT))) (z : Tor (ellT S.L S.mT)) (i : GIdx S n)
  | action (j : ℕ) (z : Site (SequenceAverages.N0 S)) (i : GIdx S n)
  | cube (m : Fin (n + 1)) (k : {k : Fin 4 → Fin (stepQ S m) // IsGood S m k})

variable {S n}

/-- **The conditions of `def:constituents`**: the term is in `𝒯` and treated directly, and `ζ_□` does not vanish at
some site of `X`, respectively of `X'`; for the third kind, `l = m + 1 ≥ 2` and `ζ_□ ≢ 0`. -/
def Constituent.Valid (D : OldTermData S n) : Constituent S n → Prop
  | .direct j X z i => (OldTerm.triple j X z).Mem D ∧ ¬ TreatedByBox S D (.triple j X z) ∧
      ∃ x : Site (SequenceAverages.N0 S), S.ef x ∈ X ∧ seqZeta S n i (S.ef x) ≠ 0
  | .action j z i => (OldTerm.pair j z).Mem D ∧ ¬ TreatedByBox S D (.pair j z) ∧
      ∃ x ∈ DirectAction.cubeX S.L j z, seqZeta S n i (S.ef x) ≠ 0
  | .cube m k => 1 ≤ (m : ℕ) ∧ ∃ y, seqZeta S n (some ⟨m, k⟩) y ≠ 0

/-- **The centre `Y_𝔠`** (as the set of the centres of its cubes of `π_n`): `X̂`, `X̂'`, `□̂₀`. -/
def Constituent.centreOf : Constituent S n → Set (Tor (ellT S.L S.mT))
  | .direct _ X _ _ => hatSet S n X
  | .action j z _ => hatSet S n (actCube S j z)
  | .cube m k => hatSet S n (cube0 S m k.1)

/-- The function `ζ_□` of an index at the sites. -/
def zetaSite (i : GIdx S n) (x : Site (SequenceAverages.N0 S)) : ℝ := seqZeta S n i (S.ef x)

variable {G : GaugeGroup N}

/-- **The restriction of a `1`-form to the bonds of `X`**: `𝓗` on the bonds of `X`, `0` on the others. -/
def restrictH (X : Set (Tor (ellT S.L S.mT))) (H : Form1 N (SequenceAverages.N0 S)) : Form1 N (SequenceAverages.N0 S) :=
  formValue S X (restrictForm S X H)

omit [NeZero N] in
theorem restrictH_eq {X : Set (Tor (ellT S.L S.mT))} (H : Form1 N (SequenceAverages.N0 S)) {μ : Fin 4}
    {x : Site (SequenceAverages.N0 S)} (hx : x ∈ SequenceOperators.bondsOf (fineSet S X) μ) :
    restrictH X H μ x = H μ x := by
  unfold restrictH formValue
  rw [dif_pos (show (μ, x) ∈ RetainedVariational.supportBondSet S (fineSet S X) from hx)]
  rfl

/-- **`𝖪_𝔠` of the first kind**: `∫₀¹D_{X,ζ_□}(t) dt` for the term `E(X, ·, z)` at the pair `q` on `X` and the
restriction of the form `𝓗` to the bonds of `X`. -/
def KDirect (hG : G.LieInput) (E : TermFamily (N := N) S) {X : Set (Tor (ellT S.L S.mT))} (z : Tor (ellT S.L S.mT))
    (i : GIdx S n) (q : PairOn (N := N) S X) (H : Form1 N (SequenceAverages.N0 S)) : ℂ :=
  ∫ t in (0 : ℝ)..1, directTerm S hG E z q (restrictH X H) (zetaSite i) t

/-- **`𝖪_𝔠` of the second kind**: `−β_j∫₀¹𝖣^a(t) dt` with the weight `φ_jh^{(j)}_z`, at the configuration `U` and
the form `𝓗`. -/
def KAction (β : ℝ) (φ : Site (SequenceAverages.N0 S) → ℝ) (j : ℕ) (z : Site (SequenceAverages.N0 S))
    (i : GIdx S n) (U : Config N (SequenceAverages.N0 S)) (H : Form1 N (SequenceAverages.N0 S)) : ℂ :=
  -(β : ℂ) * ∫ t in (0 : ℝ)..1,
    DirectAction.Da (a0 S) (fun x => φ x * hBase S.L j z x) U H (zetaSite i) t

/-- **The box function of a term treated by its box**, in a chart of its box: `𝐄̃^{(j)}_X` for a term `(j, X, z)`
(`nearTerm`), and the action `A(h^{(j)}_z, ·)` at the configuration of the data for an action term `(j, z)`. -/
def boxFn {hG : G.LieInput} {Q : PairSetting hG S} (E : ℕ → TermFamily (N := N) S) (τ : OldTerm S)
    {Z : Set (Tor (ellT S.L S.mT))} (hj : τ.scale ≤ S.k) (cZ : ZoneChart S Q Z τ.scale hj) :
    (LBond (zoneT S Q Z τ.scale hj) → G.lieCSubmodule hG) → ℂ :=
  match τ, hj, cZ with
  | .triple j X z, _, cZ => nearTerm cZ (E j) X z
  | .pair j z, _, cZ => fun B => actionW (hBase S.L j z) (zoneE cZ (dataL hG _ B))

/-- The weight `w_τ`: `1` for a term, `−β_j` for an action term at scale `j`. -/
def termWeight (β : ℕ → ℝ) : OldTerm S → ℂ
  | .triple _ _ _ => 1
  | .pair j _ => -(β j : ℂ)

open Classical in
/-- **`𝖪_□` of the third kind** (`eq:cube-constituent`): `Σ_τ w_τ𝖼^{Z_τ}_τ` over the terms of `𝒯` treated by their
boxes at whose box `ζ_□` does not vanish at some site, for the cube `k` of `𝒢_{m+1}` with the gauge form `𝔥`, the
transformation `Θ`, and the form `𝓗`; the number `𝖼^{Z_τ}_τ` is `boxInt` with the chart `cZ τ` of the box. -/
def KCube {hG : G.LieInput} (Q : PairSetting hG S) (D : OldTermData S n) (E : ℕ → TermFamily (N := N) S)
    (β : ℕ → ℝ) (m : Fin (n + 1)) (k : {k : Fin 4 → Fin (stepQ S m) // IsGood S m k})
    (cZ : ∀ (τ : OldTerm S) (hj : τ.scale ≤ S.k), ZoneChart S Q (box S n τ) τ.scale hj)
    (h : Form1 N (SequenceAverages.N0 S)) (Θ : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ)
    (H : Form1 N (SequenceAverages.N0 S)) : ℂ :=
  ∑ᶠ τ : OldTerm S,
    if hτ : τ.Mem D ∧ TreatedByBox S D τ ∧ τ.scale ≤ S.k ∧
        ∃ x : Site (SequenceAverages.N0 S), S.ef x ∈ box S n τ ∧ zetaSite (some ⟨m, k⟩) x ≠ 0 then
      termWeight β τ * boxInt Q (box S n τ) hτ.2.2.1 (boxFn E τ hτ.2.2.1 (cZ τ hτ.2.2.1)) h
        (cubeAp S m k.1 Θ H) (cubeFieldA S Θ (zetaSite (some ⟨m, k⟩)) H)
    else 0

end RetainedSmallField
end CoreLean
