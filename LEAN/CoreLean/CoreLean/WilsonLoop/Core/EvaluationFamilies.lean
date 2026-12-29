module

public import CoreLean.WilsonLoop.Core.FormationFamilies
public import CoreLean.WilsonLoop.Core.InteriorEvaluationPairs

/-!
# The families of the pairs of the constructions

The Core (`Continuum Limit Drafts/BALABAN_CORE.tex`, `def:evaluation-pairs` and the sets `𝔈°`
before `prop:deep-membership`) forms its pairs along holomorphic families: "impose the conditions
at every stage on the whole family of the formation before restricting the parameters"; "a pair
belongs to a set if it is obtained from a pair of the kind (i) by finitely many of these formations
and satisfies the conditions at every stage of the formation throughout the family"; "a family of
such pairs is […] obtained by letting the function `B` of (i), the fields and the functions of (iii)
and (iv), the second entry of (iv), the transformation of (v), and the parameters of (ii) vary
holomorphically within their bounds".  A complex pair is formed "holomorphically on a connected
open set `D ⊂ ℂ^m` meeting `ℝ^m`, with real arguments on `D ∩ ℝ^m`" ("Continuation along a
formation", after `def:derived-terms`).

The sets `𝔈°` of `Core/InteriorEvaluationPairs.lean` (`IsEvaluationPair`) ask the conditions of
each stage at the single pair.  This file defines the sets of the Core, by induction on the
formation of a whole family over a formation domain (`FormationDomain`), and proves that they lie
in the pointwise sets.

## Main definitions

* `CoreLean.WilsonLoop.PairOn.IsFormationFamily G F φ`: `φ` is a family of pairs on the bonds of
  `X` along the formation domain `F`: holomorphic, and real (values in `G × 𝔤`) at the real points.
* `CoreLean.WilsonLoop.IsEvaluationFamily P Ω D R ρ F j X φ U`: the family `φ`, with the gauge
  field `U` of its base, is a family of pairs of `𝔈°_j(X; ρ̄)` along `F`.
* `CoreLean.WilsonLoop.evaluationFamilyPairs`, `CoreLean.WilsonLoop.scaledEvaluationFamilyPairs`:
  the pairs of such families, the sets `𝔈°_j(X; ρ̄)` and `𝔈°_j(X; θρ̄)` of the Core.

## Main statements

* `CoreLean.WilsonLoop.IsEvaluationFamily.isEvaluationPair`: every pair of a family of the set is
  a pair of the pointwise set; `evaluationFamilyPairs_subset_evaluationPairs`,
  `scaledEvaluationFamilyPairs_subset_scaledEvaluationPairs`.
* `CoreLean.WilsonLoop.IsEvaluationFamily.isFormationFamily`: a family of the set is holomorphic and
  real at the real points.
* `CoreLean.WilsonLoop.IsEvaluationFamily.comp`: holomorphic substitutions of the parameters, among
  them the restrictions of the domain and the constant families at real points, retain the
  families (Core: "restrictions, holomorphic substitutions and simultaneous `G`-transforms retain
  the original family").
* `CoreLean.WilsonLoop.IsEvaluationFamily.mono`, `.gauge`, `.trivial`: monotonicity, the
  `G`-transforms and the trivial family.

## Implementation notes

* **The formations mirror `IsEvaluationPair`**: the same six kinds of formation, the roots `ρ`,
  the radii `R`, the label `Ω` and the admissible domains `D`.  At every stage the family is
  holomorphic and real at the real points (`PairOn.IsFormationFamily`), the conditions of the
  stage hold at every parameter of the domain, and the fields `𝐀` and the functions `ψ'` of the
  moves and the fields of the free fields are holomorphic families with values in `𝔤` at the real
  parameters (the Core: "a complex argument includes the formation of the pair, with its base and
  successive moves", formed "with real arguments on `D ∩ ℝ^m`": at a real parameter the whole
  formation is real); the forms of (E4) exist
  pointwise (`HasExplicitConditions` at each parameter: "the forms in (E4) need only exist
  pointwise").  The gauge field of the base is fixed along the family ("with the real gauge field
  fixed"), and so is the gauge transformation of a `G`-transform.
* **The roots.**  A family of roots is a family of pairs, holomorphic and real at the real points,
  whose pairs are roots (`EvaluationRoots.minimiser`, `EvaluationRoots.chainRestrict`) at every
  parameter: the source's "let `B` vary holomorphically" for the roots of the minimisers, and "the
  parameters of (ii)" for those of the chains, as the roots are parameters of the sets.
* **The parameters** range over a formation domain of `ℂ^ι` for some finite type `ι : Type`; the
  Core takes `ι = Fin m`.
* **The two sets.**  The sets of families lie in the pointwise sets
  (`evaluationFamilyPairs_subset_evaluationPairs`).  Whether they agree is not claimed by the Core
  and not settled here: a pair of the pointwise set at a complex point need not be a value of a
  family of the set, since the nonlinear conditions of a stage (the explicit conditions (E1)–(E4),
  the roots, the five numbers of `eq:shift-domain`) need not hold along any holomorphic family
  through it which is real at real points.  The terms of `def:derived-terms` are holomorphic along
  the families, and their values at complex pairs are continuations from the real pairs along a
  family; this is why the Core's sets are formed with families.

## References

* Core `def:evaluation-pairs`, the sets `𝔈°` before `prop:deep-membership`, "Continuation along a
  formation" after `def:derived-terms`, `def:pair-families`.
-/

@[expose] public section

open Set

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

namespace WilsonLoop

/-! ### Families of pairs along a formation -/

namespace PairOn

variable {n : ℕ} [NeZero n] {X : Finset (Site n)} {ι : Type*}

variable (G : GaugeGroup N) in
/-- **A family of pairs along a formation** (Core, "Continuation along a formation"): the pairs
`φ z` on the bonds of `X` depend holomorphically on the parameters `z` of the formation domain `F`
(through `PairOn.toAmbient`), and are real, with values in `G × 𝔤`, at the real parameters. -/
abbrev IsFormationFamily (F : FormationDomain ι) (φ : (ι → ℂ) → PairOn N X) : Prop :=
  WilsonLoop.IsFormationFamily PairOn.toAmbient {q | q.IsReal G} F φ

/-- The gauge transform of the pairs by a gauge transformation `u`, as a linear map of the ambient
space: `PairOn.toAmbient (q.gauge u) = gaugeAmbient u q.toAmbient`. -/
def gaugeAmbient (u : Site n → GLN) : Ambient N X → Ambient N X := fun a ↦
  (fun b ↦ (u b.1.2 : Mat) * a.1 b * ((u (b.1.2 + unit n b.1.1))⁻¹ : GLN),
    fun b ↦ (u b.1.2 : Mat) * a.2 b * ((u b.1.2)⁻¹ : GLN))

theorem toAmbient_gauge (u : Site n → GLN) (q : PairOn N X) :
    (q.gauge u).toAmbient = gaugeAmbient u q.toAmbient :=
  rfl

theorem differentiable_gaugeAmbient (u : Site n → GLN) :
    Differentiable ℂ (gaugeAmbient (N := N) (X := X) u) := by
  unfold gaugeAmbient
  fun_prop

variable {G : GaugeGroup N} {F : FormationDomain ι} {φ : (ι → ℂ) → PairOn N X}

/-- **The `G`-transforms of a family** by a fixed gauge transformation are families. -/
theorem IsFormationFamily.gauge [Finite ι] (hφ : IsFormationFamily G F φ)
    (u : Site n → G.carrier) : IsFormationFamily G F fun z ↦ (φ z).gauge fun x ↦ (u x : GLN) :=
  hφ.map (g := PairOn.gauge fun x ↦ (u x : GLN)) (differentiable_gaugeAmbient _)
    (toAmbient_gauge _) fun _ hq ↦ IsReal.gauge hq fun x ↦ (u x).2

/-- **The constant family** at the trivial pair. -/
theorem isFormationFamily_trivial [Finite ι] :
    IsFormationFamily G F fun _ ↦ (trivial : PairOn N X) :=
  isFormationFamily_const (S := {q : PairOn N X | q.IsReal G}) trivial_isReal

end PairOn

/-! ### The families of the sets `𝔈°` -/

variable {C : CubeSystem} {G : GaugeGroup N} [NeZero N]

/-- **The families of the pairs of the constructions with fixed radii** (Core `def:evaluation-pairs`
and the sets `𝔈°` before `prop:deep-membership`, formed along families): `IsEvaluationFamily P Ω D
R ρ F j X φ U` says that `φ`, with the gauge field `U` of its base, is a family of pairs of
`𝔈°_j(X; ρ̄)` along the formation domain `F`, for the radii `R`, the label `Ω`, the admissible
domains `D` and the roots `ρ`.  Every family lies on a domain `X ∈ D j` which is interior at its
scale `j ≤ k`; at every stage it is holomorphic and real at the real parameters, and its pairs
satisfy the explicit conditions with the radii `ρ⁺` at every parameter.  It is

* `trivial`: the constant family at the trivial pair, with the gauge field `1`;
* `minimiser`, `chainRoot`: a family of roots of the first two forms or of the third form;
* `move`: the family of the moved pairs over the restrictions to `X` of a family of `𝔈°_{i+1}(X';
  ρ̄)`, `j ≤ i`, `X ⊆ X'`, by holomorphic families of fields `𝐀` and functions `ψ'`, with values
  in `𝔤` at the real parameters, whose five numbers of `eq:shift-domain` at the scale `i` are at
  most `ρ_{2,i}` at every parameter;
* `freeField`: a family of pairs with a free field over the restrictions to `X` of a family of
  roots of the minimisers of `𝔈°_i(X'; ρ̄)`, `j ≤ i`, `X ⊆ X'`, with a holomorphic family of fields
  of the size `ρ_{2,i}`, with values in `𝔤` at the real parameters, and second entries of the size
  `ρ_{0,i}/C_J` at the scale `i`;
* `gauge`: the simultaneous `G`-transform of a family and of its gauge field by a fixed gauge
  transformation. -/
inductive IsEvaluationFamily (P : PairSpaceParams N C G) (Ω : ℕ → Finset (Site C.size))
    (D : ℕ → Set (Finset (Site C.size))) (R : EvaluationRadii) (ρ : EvaluationRoots C G)
    {ι : Type*} (F : FormationDomain ι) :
    (j : ℕ) → (X : Finset (Site C.size)) → ((ι → ℂ) → PairOn N X) → SupportField G X → Prop
  | trivial {j : ℕ} {X : Finset (Site C.size)} (hXD : X ∈ D j) (hX : IsInteriorDomain C Ω j X)
      (hj : j ≤ C.k) :
      IsEvaluationFamily P Ω D R ρ F j X (fun _ ↦ PairOn.trivial) 1
  | minimiser {j : ℕ} {X : Finset (Site C.size)} {φ : (ι → ℂ) → PairOn N X}
      {U : SupportField G X} (hXD : X ∈ D j) (hX : IsInteriorDomain C Ω j X) (hj : j ≤ C.k)
      (hφ : PairOn.IsFormationFamily G F φ) (hr : ∀ z ∈ F, (φ z, U) ∈ ρ.minimiser j X)
      (h : ∀ z ∈ F, HasExplicitConditions P Ω (R.plusBounds P.β j) j (φ z) U) :
      IsEvaluationFamily P Ω D R ρ F j X φ U
  | chainRoot {j : ℕ} {X : Finset (Site C.size)} {φ : (ι → ℂ) → PairOn N X}
      {U : SupportField G X} (hXD : X ∈ D j) (hX : IsInteriorDomain C Ω j X) (hj : j ≤ C.k)
      (hφ : PairOn.IsFormationFamily G F φ) (hr : ∀ z ∈ F, (φ z, U) ∈ ρ.chainRestrict j X)
      (h : ∀ z ∈ F, HasExplicitConditions P Ω (R.plusBounds P.β j) j (φ z) U) :
      IsEvaluationFamily P Ω D R ρ F j X φ U
  | move {j i : ℕ} {X X' : Finset (Site C.size)} {φ' : (ι → ℂ) → PairOn N X'}
      {U' : SupportField G X'} {φ : (ι → ℂ) → PairOn N X} (A : (ι → ℂ) → Form1 N C.size)
      (ψ : (ι → ℂ) → Form0 N C.size) (hij : j ≤ i) (hXX' : X ⊆ X') (hXD : X ∈ D j)
      (hX : IsInteriorDomain C Ω j X) (h' : IsEvaluationFamily P Ω D R ρ F (i + 1) X' φ' U')
      (hA : DifferentiableOn ℂ A F) (hψ : DifferentiableOn ℂ ψ F)
      (hAr : ∀ z ∈ F, star z = z → ∀ μ x, A z μ x ∈ G.lie)
      (hψr : ∀ z ∈ F, star z = z → ∀ x, ψ z x ∈ G.lie)
      (hφ : PairOn.IsFormationFamily G F φ)
      (hm : ∀ z ∈ F, ((φ' z).restrict hXX').IsMoveBy C P.setting.hG P.βd (R.ρ₂ i) i
        (SupportField.restrict X (U'.extend 1)) (φ z) (A z) (ψ z))
      (h : ∀ z ∈ F, HasExplicitConditions P Ω (R.plusBounds P.β j) j (φ z)
        (SupportField.restrict X (U'.extend 1))) :
      IsEvaluationFamily P Ω D R ρ F j X φ (SupportField.restrict X (U'.extend 1))
  | freeField {j i : ℕ} {X X' : Finset (Site C.size)} {φ' : (ι → ℂ) → PairOn N X'}
      {U' : SupportField G X'} {φ : (ι → ℂ) → PairOn N X} (A : (ι → ℂ) → Form1 N C.size)
      (hij : j ≤ i) (hXX' : X ⊆ X') (hXD : X ∈ D j) (hX : IsInteriorDomain C Ω j X)
      (h' : IsEvaluationFamily P Ω D R ρ F i X' φ' U')
      (hr : ∀ z ∈ F, ρ.IsMinimiserRoot i (φ' z) U') (hA : DifferentiableOn ℂ A F)
      (hAr : ∀ z ∈ F, star z = z → ∀ μ x, A z μ x ∈ G.lie)
      (hφ : PairOn.IsFormationFamily G F φ)
      (hf : ∀ z ∈ F, ((φ' z).restrict hXX').IsFreeFieldPair C G P.βd (R.ρ₂ i) (R.ρ₀ i / R.CJ) i
        (SupportField.restrict X (U'.extend 1)) (φ z) (A z))
      (h : ∀ z ∈ F, HasExplicitConditions P Ω (R.plusBounds P.β j) j (φ z)
        (SupportField.restrict X (U'.extend 1))) :
      IsEvaluationFamily P Ω D R ρ F j X φ (SupportField.restrict X (U'.extend 1))
  | gauge {j : ℕ} {X : Finset (Site C.size)} {φ : (ι → ℂ) → PairOn N X} {U : SupportField G X}
      (h : IsEvaluationFamily P Ω D R ρ F j X φ U) (u : Site C.size → G.carrier) :
      IsEvaluationFamily P Ω D R ρ F j X (fun z ↦ (φ z).gauge fun x ↦ (u x : GLN)) (U.gauge u)

/-- **The set `𝔈°_j(X; ρ̄)` of the Core** (the sets `𝔈°` before `prop:deep-membership`, from
`def:evaluation-pairs`): the pairs of the families of `𝔈°_j(X; ρ̄)` along the formation domains of
the spaces `ℂ^ι`, `ι` finite. -/
def evaluationFamilyPairs (P : PairSpaceParams N C G) (Ω : ℕ → Finset (Site C.size))
    (D : ℕ → Set (Finset (Site C.size))) (R : EvaluationRadii) (ρ : EvaluationRoots C G) (j : ℕ)
    (X : Finset (Site C.size)) : Set (PairOn N X) :=
  {q | ∃ (ι : Type) (_ : Finite ι) (F : FormationDomain ι) (φ : (ι → ℂ) → PairOn N X)
    (U : SupportField G X), IsEvaluationFamily P Ω D R ρ F j X φ U ∧ ∃ z ∈ F, φ z = q}

/-- **The set `𝔈°_j(X; θρ̄)` of the Core**: the pairs of the families of `𝔈°_j(X; ρ̄)` which
satisfy the explicit conditions with the radii `θρ̄` throughout the family. -/
def scaledEvaluationFamilyPairs (P : PairSpaceParams N C G) (Ω : ℕ → Finset (Site C.size))
    (D : ℕ → Set (Finset (Site C.size))) (R : EvaluationRadii) (ρ : EvaluationRoots C G) (j : ℕ)
    (X : Finset (Site C.size)) : Set (PairOn N X) :=
  {q | ∃ (ι : Type) (_ : Finite ι) (F : FormationDomain ι) (φ : (ι → ℂ) → PairOn N X)
    (U : SupportField G X), IsEvaluationFamily P Ω D R ρ F j X φ U ∧
      (∀ z ∈ F, HasExplicitConditions P Ω (R.scaledBounds P.β j) j (φ z) U) ∧ ∃ z ∈ F, φ z = q}

section API

variable {P : PairSpaceParams N C G} {Ω : ℕ → Finset (Site C.size)}
  {D D' : ℕ → Set (Finset (Site C.size))} {R R' : EvaluationRadii} {ρ ρ' : EvaluationRoots C G}
  {j : ℕ} {X : Finset (Site C.size)} {U : SupportField G X} {ι κ : Type*}
  {F : FormationDomain ι} {φ : (ι → ℂ) → PairOn N X}

/-- The pairs of `𝔈°_j(X; ρ̄)` are the values of the families. -/
@[simp]
theorem mem_evaluationFamilyPairs {q : PairOn N X} :
    q ∈ evaluationFamilyPairs P Ω D R ρ j X ↔
      ∃ (ι : Type) (_ : Finite ι) (F : FormationDomain ι) (φ : (ι → ℂ) → PairOn N X)
        (U : SupportField G X), IsEvaluationFamily P Ω D R ρ F j X φ U ∧ ∃ z ∈ F, φ z = q :=
  Iff.rfl

/-- The pairs of `𝔈°_j(X; θρ̄)` are the values of the families which satisfy the explicit
conditions with the radii `θρ̄` throughout. -/
@[simp]
theorem mem_scaledEvaluationFamilyPairs {q : PairOn N X} :
    q ∈ scaledEvaluationFamilyPairs P Ω D R ρ j X ↔
      ∃ (ι : Type) (_ : Finite ι) (F : FormationDomain ι) (φ : (ι → ℂ) → PairOn N X)
        (U : SupportField G X), IsEvaluationFamily P Ω D R ρ F j X φ U ∧
          (∀ z ∈ F, HasExplicitConditions P Ω (R.scaledBounds P.β j) j (φ z) U) ∧
            ∃ z ∈ F, φ z = q :=
  Iff.rfl

namespace IsEvaluationFamily

/-- **Every pair of a family of `𝔈°_j(X; ρ̄)` is a pair of the pointwise set**, with the gauge
field of the base of the family: the conditions of every stage hold at its parameter. -/
theorem isEvaluationPair (h : IsEvaluationFamily P Ω D R ρ F j X φ U) {z : ι → ℂ} (hz : z ∈ F) :
    IsEvaluationPair P Ω D R ρ j X (φ z) U := by
  induction h with
  | trivial hXD hX hj => exact .trivial hXD hX hj
  | minimiser hXD hX hj _ hr h => exact .minimiser hXD hX hj (hr z hz) (h z hz)
  | chainRoot hXD hX hj _ hr h => exact .chainRoot hXD hX hj (hr z hz) (h z hz)
  | move A ψ hij hXX' hXD hX _ _ _ _ _ _ hm h ih =>
    exact .move hij hXX' hXD hX ih ⟨A z, ψ z, hm z hz⟩ (h z hz)
  | freeField A hij hXX' hXD hX _ hr _ _ _ hf h ih =>
    exact .freeField (A z) hij hXX' hXD hX ih (hr z hz) (hf z hz) (h z hz)
  | gauge _ u ih => exact .gauge ih u

/-- **A family of `𝔈°_j(X; ρ̄)` is holomorphic and real at the real parameters.** -/
theorem isFormationFamily [Finite ι] (h : IsEvaluationFamily P Ω D R ρ F j X φ U) :
    PairOn.IsFormationFamily G F φ := by
  induction h with
  | trivial => exact PairOn.isFormationFamily_trivial (ι := ι)
  | minimiser _ _ _ hφ | chainRoot _ _ _ hφ | move _ _ _ _ _ _ _ _ _ _ _ hφ
  | freeField _ _ _ _ _ _ _ _ _ hφ => exact hφ
  | gauge _ u ih => exact ih.gauge u

/-- **The domain of a family of the set is admissible** at its scale. -/
theorem mem_domains (h : IsEvaluationFamily P Ω D R ρ F j X φ U) : X ∈ D j := by
  obtain ⟨z, hz, -⟩ := F.exists_real
  exact (h.isEvaluationPair hz).mem_domains

/-- **The domain of a family of the set is interior** at its scale. -/
theorem isInteriorDomain (h : IsEvaluationFamily P Ω D R ρ F j X φ U) :
    IsInteriorDomain C Ω j X := by
  obtain ⟨z, hz, -⟩ := F.exists_real
  exact (h.isEvaluationPair hz).isInteriorDomain

/-- **The scale of a family of the set is at most `k`.** -/
theorem le_k (h : IsEvaluationFamily P Ω D R ρ F j X φ U) : j ≤ C.k := by
  obtain ⟨z, hz, -⟩ := F.exists_real
  exact (h.isEvaluationPair hz).le_k

/-- **The pairs of a family of the set satisfy the explicit conditions with the radii `ρ⁺`**
throughout the family. -/
theorem hasExplicitConditions (h : IsEvaluationFamily P Ω D R ρ F j X φ U) {z : ι → ℂ}
    (hz : z ∈ F) : HasExplicitConditions P Ω (R.plusBounds P.β j) j (φ z) U :=
  (h.isEvaluationPair hz).hasExplicitConditions

/-- **Holomorphic substitutions of the parameters retain the families** (Core, "Continuation
along a formation": "restrictions, holomorphic substitutions […] retain the original family"):
the conditions of every stage hold at the substituted parameters, and the families of the pairs
and of the fields stay holomorphic and real at the real parameters. -/
theorem comp [Finite ι] [Finite κ] (h : IsEvaluationFamily P Ω D R ρ F j X φ U)
    {F' : FormationDomain κ} (g : FormationMap F' F) :
    IsEvaluationFamily P Ω D R ρ F' j X (φ ∘ g) U := by
  have := Fintype.ofFinite ι
  have := Fintype.ofFinite κ
  have hd := g.differentiableOn
  induction h with
  | trivial hXD hX hj => exact .trivial hXD hX hj
  | minimiser hXD hX hj hφ hr h =>
    exact .minimiser hXD hX hj (hφ.comp g) (fun z hz ↦ hr _ (g.mapsTo hz))
      fun z hz ↦ h _ (g.mapsTo hz)
  | chainRoot hXD hX hj hφ hr h =>
    exact .chainRoot hXD hX hj (hφ.comp g) (fun z hz ↦ hr _ (g.mapsTo hz))
      fun z hz ↦ h _ (g.mapsTo hz)
  | move A ψ hij hXX' hXD hX _ hA hψ hAr hψr hφ hm h ih =>
    exact .move (A ∘ g) (ψ ∘ g) hij hXX' hXD hX ih (hA.comp hd g.mapsTo)
      (hψ.comp hd g.mapsTo) (fun z hz hzr ↦ hAr _ (g.mapsTo hz) (g.star_eq hz hzr))
      (fun z hz hzr ↦ hψr _ (g.mapsTo hz) (g.star_eq hz hzr)) (hφ.comp g)
      (fun z hz ↦ hm _ (g.mapsTo hz)) fun z hz ↦ h _ (g.mapsTo hz)
  | freeField A hij hXX' hXD hX _ hr hA hAr hφ hf h ih =>
    exact .freeField (A ∘ g) hij hXX' hXD hX ih (fun z hz ↦ hr _ (g.mapsTo hz))
      (hA.comp hd g.mapsTo) (fun z hz hzr ↦ hAr _ (g.mapsTo hz) (g.star_eq hz hzr))
      (hφ.comp g) (fun z hz ↦ hf _ (g.mapsTo hz)) fun z hz ↦ h _ (g.mapsTo hz)
  | gauge _ u ih => exact .gauge ih u

/-- **The families grow with the admissible domains, the radii and the roots.** -/
theorem mono (h : IsEvaluationFamily P Ω D R ρ F j X φ U) (hD : ∀ i, D i ⊆ D' i) (hR : R ≤ R')
    (hρ : ρ ≤ ρ') : IsEvaluationFamily P Ω D' R' ρ' F j X φ U := by
  induction h with
  | trivial hXD hX hj => exact .trivial (hD _ hXD) hX hj
  | minimiser hXD hX hj hφ hr h =>
    exact .minimiser (hD _ hXD) hX hj hφ (fun z hz ↦ hρ.1 _ _ (hr z hz))
      fun z hz ↦ (h z hz).mono_plusBounds hR
  | chainRoot hXD hX hj hφ hr h =>
    exact .chainRoot (hD _ hXD) hX hj hφ
      (fun z hz ↦ EvaluationRoots.chainRestrict_mono hρ _ _ (hr z hz))
      fun z hz ↦ (h z hz).mono_plusBounds hR
  | move A ψ hij hXX' hXD hX _ hA hψ hAr hψr hφ hm h ih =>
    exact .move A ψ hij hXX' (hD _ hXD) hX ih hA hψ hAr hψr hφ
      (fun z hz ↦ (hm z hz).mono (hR.2.2.1 _)) fun z hz ↦ (h z hz).mono_plusBounds hR
  | freeField A hij hXX' hXD hX _ hr hA hAr hφ hf h ih =>
    exact .freeField A hij hXX' (hD _ hXD) hX ih (fun z hz ↦ (hr z hz).mono hρ) hA hAr hφ
      (fun z hz ↦ (hf z hz).mono (hR.2.2.1 _) (EvaluationRadii.ρ₀_div_CJ_le_of_le hR _))
      fun z hz ↦ (h z hz).mono_plusBounds hR
  | gauge _ u ih => exact .gauge ih u

end IsEvaluationFamily

/-- **The domain of a pair of the sets of the families is admissible** at its scale. -/
theorem mem_domains_of_mem_evaluationFamilyPairs {q : PairOn N X}
    (hq : q ∈ evaluationFamilyPairs P Ω D R ρ j X) : X ∈ D j :=
  let ⟨_, _, _, _, _, h, _⟩ := hq
  h.mem_domains

/-- **The pairs of the families lie in the pointwise sets** `𝔈°_j(X; ρ̄)` of `IsEvaluationPair`. -/
theorem evaluationFamilyPairs_subset_evaluationPairs :
    evaluationFamilyPairs P Ω D R ρ j X ⊆ evaluationPairs P Ω D R ρ j X :=
  fun _ ⟨_, _, _, _, U, h, _, hz, hq⟩ ↦ ⟨U, hq ▸ h.isEvaluationPair hz⟩

/-- **The pairs of the families lie in the pointwise sets** `𝔈°_j(X; θρ̄)`. -/
theorem scaledEvaluationFamilyPairs_subset_scaledEvaluationPairs :
    scaledEvaluationFamilyPairs P Ω D R ρ j X ⊆ scaledEvaluationPairs P Ω D R ρ j X :=
  fun _ ⟨_, _, _, _, U, h, hs, _, hz, hq⟩ ↦ ⟨U, hq ▸ h.isEvaluationPair hz, hq ▸ hs _ hz⟩

/-- `𝔈°_j(X; θρ̄) ⊂ 𝔈°_j(X; ρ̄)`, for the sets of the families. -/
theorem scaledEvaluationFamilyPairs_subset :
    scaledEvaluationFamilyPairs P Ω D R ρ j X ⊆ evaluationFamilyPairs P Ω D R ρ j X :=
  fun _ ⟨ι, hι, F, φ, U, h, _, hq⟩ ↦ ⟨ι, hι, F, φ, U, h, hq⟩

/-- **The trivial pair** is a pair of the sets of the families `𝔈°_j(X; θρ̄)` on an admissible
interior domain (Core `def:evaluation-pairs`(i)), as the value of the constant family. -/
theorem trivial_mem_scaledEvaluationFamilyPairs (hXD : X ∈ D j) (hX : IsInteriorDomain C Ω j X)
    (hj : j ≤ C.k) : (PairOn.trivial : PairOn N X) ∈ scaledEvaluationFamilyPairs P Ω D R ρ j X :=
  ⟨Empty, inferInstance, FormationDomain.univ Empty, _, 1, .trivial hXD hX hj,
    fun _ _ ↦ ⟨0, 0, isLayerPairRep_trivial_scaledBounds P.β_lt_one.le P.Br_nonneg⟩, 0,
    FormationDomain.mem_univ _, rfl⟩

/-- **The trivial pair** is a pair of the sets of the families `𝔈°_j(X; ρ̄)` on an admissible
interior domain. -/
theorem trivial_mem_evaluationFamilyPairs (hXD : X ∈ D j) (hX : IsInteriorDomain C Ω j X)
    (hj : j ≤ C.k) : (PairOn.trivial : PairOn N X) ∈ evaluationFamilyPairs P Ω D R ρ j X :=
  scaledEvaluationFamilyPairs_subset (trivial_mem_scaledEvaluationFamilyPairs hXD hX hj)

/-- **The sets of the families are invariant under the gauge transformations with values in `G`**
(Core `def:evaluation-pairs`, the simultaneous `G`-transforms of the formations). -/
theorem PairOn.gauge_mem_evaluationFamilyPairs {q : PairOn N X}
    (hq : q ∈ evaluationFamilyPairs P Ω D R ρ j X) (u : Site C.size → G.carrier) :
    q.gauge (fun x ↦ (u x : GLN)) ∈ evaluationFamilyPairs P Ω D R ρ j X :=
  let ⟨ι, hι, F, _, U, h, z, hz, hq⟩ := hq
  ⟨ι, hι, F, _, U.gauge u, h.gauge u, z, hz, hq ▸ rfl⟩

/-- **The sets `𝔈°_j(X; θρ̄)` of the families are invariant under the gauge transformations with
values in `G`.** -/
theorem PairOn.gauge_mem_scaledEvaluationFamilyPairs {q : PairOn N X}
    (hq : q ∈ scaledEvaluationFamilyPairs P Ω D R ρ j X) (u : Site C.size → G.carrier) :
    q.gauge (fun x ↦ (u x : GLN)) ∈ scaledEvaluationFamilyPairs P Ω D R ρ j X :=
  let ⟨ι, hι, F, _, U, h, hs, z, hz, hq⟩ := hq
  ⟨ι, hι, F, _, U.gauge u, h.gauge u, fun w hw ↦ (hs w hw).gauge h.le_k u, z, hz, hq ▸ rfl⟩

/-- **The sets of the families grow with the admissible domains, the radii and the roots.** -/
theorem evaluationFamilyPairs_mono (hD : ∀ i, D i ⊆ D' i) (hR : R ≤ R') (hρ : ρ ≤ ρ') :
    evaluationFamilyPairs P Ω D R ρ j X ⊆ evaluationFamilyPairs P Ω D' R' ρ' j X :=
  fun _ ⟨ι, hι, F, φ, U, h, hq⟩ ↦ ⟨ι, hι, F, φ, U, h.mono hD hR hρ, hq⟩

/-- **The sets `𝔈°_j(X; θρ̄)` of the families grow with the admissible domains, the radii and the
roots.** -/
theorem scaledEvaluationFamilyPairs_mono (hD : ∀ i, D i ⊆ D' i) (hR : R ≤ R') (hρ : ρ ≤ ρ') :
    scaledEvaluationFamilyPairs P Ω D R ρ j X ⊆ scaledEvaluationFamilyPairs P Ω D' R' ρ' j X :=
  fun _ ⟨ι, hι, F, φ, U, h, hs, hq⟩ ↦
    ⟨ι, hι, F, φ, U, h.mono hD hR hρ, fun z hz ↦ (hs z hz).mono_scaledBounds hR, hq⟩

end API

end WilsonLoop

end CoreLean
