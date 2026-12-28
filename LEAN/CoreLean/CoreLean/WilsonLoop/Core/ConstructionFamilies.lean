module

public import CoreLean.WilsonLoop.Core.PairMoveFamilies
public import CoreLean.WilsonLoop.Core.RealPointMembership

/-!
# The families of the pairs of the constructions with one formation

The last sentence of Core `def:evaluation-pairs` (`Continuum Limit Drafts/BALABAN_CORE.tex`): "A
*family* of such pairs is a family of pairs […] which is obtained by letting the function `B` of
(i), the fields and the functions of (iii) and (iv), the second entry of (iv), the transformation of
(v), and the parameters of (ii) vary holomorphically within their bounds."  The formation itself is
fixed, and with it the real point: "along a family […] the regular data of the minimisers of the
kind (i), the fields of the terms of the chains, and the formation are fixed, […] the real point
sets the parameters to one, the transformations to `id`, and the others to zero at every stage of
the formation, so that it is the same for all the pairs of the family" (the proof of
`lem:real-point`).

`IsConstructionFamily` forms the pairs of `IsConstructionPair` along a formation domain, stage by
stage, together with the one real point of the family.

## Main definitions

* `IsForm0Family G F lam`, `IsForm1Family G F A`: holomorphic families of `0`-forms and of `1`-forms
  along `F`, with values in `𝔤` at the real parameters.
* `ConstructionClasses.RealRoots.IsLE`: the roots of one correspondence are roots of another one,
  with the same real points.
* `IsConstructionFamily P D R 𝓡 F o κ Ω j X φ U 𝔄 p`: the pairs `φ z`, `z ∈ F`, with the gauge field
  `U` of their base and the fields of the move `𝔄 z`, form a family of `𝔈_j(X; ρ)` with one
  formation and the real point `p`.

## Main statements

* `IsConstructionFamily.hasRealPoint`: **every pair of a family has the real point of the family**
  (Core `lem:real-point`, "All the pairs of a family of `def:evaluation-pairs` have the same real
  point"); `IsConstructionFamily.isConstructionPair`: every pair of a family is a pair of the set.
* `isForm1Family_movedFormOn`: the canonical fields of the move of two families of small fields.
* `IsConstructionFamily.isFormationFamily`, `IsConstructionFamily.isForm1Family`: the pairs and the
  fields of the move are holomorphic, and real at the real parameters.
* `IsConstructionFamily.realPoint`: the common real point is real and lies in the sets.
* `IsConstructionFamily.comp`, `.const`, `.mono`: substitutions of the parameters, constant families
  at real parameters, monotonicity.  The trivial family and the `G`-transforms of a family are
  constructors of the definition.

## Implementation notes

* **The stages mirror `IsConstructionPair` and `HasRealPoint`.**  The conditions of every stage hold
  at every parameter of the domain ("impose the conditions at every stage on the whole family of the
  formation"), and the forms of (E4) exist pointwise.  The gauge field, the kind, the least order of
  a chain, the label and the domains do not depend on the parameter.
* **The fixed data of the roots** (the regular data of (i); the term, the frame and the fields of
  (ii)) are not visible in a pair.  The correspondence `𝓡 : RealRoots` is their only record: it
  relates a root to the root of *the same data* at `B = 0`, or at the parameters one.  A family of
  roots has one such root for all its members, which is what the later statements read of the fixed
  data.  The classes `𝓚` and the correspondence `𝓡` are parameters: with the classes of the roots of
  one choice of the data, the data are fixed as in the Core, and `IsConstructionFamily.mono` makes a
  family for these classes one for the full classes.  Neither are the function `B` and the
  parameters of a chain visible: the roots are asked to be holomorphic as pairs, and real at the
  real parameters, which they are when `B` and the parameters are.
* **In the kind (ii) the argument is a family**, and the configurations of the chain are formed over
  its members, so that the argument and the parameters of the chain vary together.
* A family is not a constant family at each of its pairs: a complex pair is not real at the real
  parameters.  At a real parameter the constant family is one (`IsConstructionFamily.const`), as the
  whole formation is real there.
* The fields of the move are real at the real parameters.  The equation `e^{ia₀𝔄'} =
  e^{ia₀𝐀}e^{ia₀𝔄}` does not determine `𝔄'`, and the Core's `𝔄'` is given by the logarithm
  (`lem:factor-field`).

## References

* Core `def:evaluation-pairs`, `lem:real-point`, `def:pair-families`, "Continuation along a
  formation" after `def:other-terms`.
-/

@[expose] public section

open Finset Complex

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-! ### Families of forms and of gauge transformations -/

section Forms

variable {n : ℕ} [NeZero n] {ι : Type*} {G : GaugeGroup N} {F : FormationDomain ι}

/-- **A family of `0`-forms along a formation**: holomorphic, with values in `𝔤` at the real
parameters. -/
abbrev IsForm0Family (G : GaugeGroup N) (F : FormationDomain ι) (lam : (ι → ℂ) → Form0 N n) :
    Prop :=
  IsFormationFamily id {l : Form0 N n | ∀ x, l x ∈ G.lie} F lam

/-- **A family of `1`-forms along a formation**: holomorphic, with values in `𝔤` at the real
parameters. -/
abbrev IsForm1Family (G : GaugeGroup N) (F : FormationDomain ι) (A : (ι → ℂ) → Form1 N n) :
    Prop :=
  IsFormationFamily id {A : Form1 N n | ∀ μ x, A μ x ∈ G.lie} F A

/-- The values of a family of `1`-forms at a bond are holomorphic. -/
theorem IsForm1Family.analyticAt [Fintype ι] {A : (ι → ℂ) → Form1 N n} (hA : IsForm1Family G F A)
    {z : ι → ℂ} (hz : z ∈ F) (μ : Fin 4) (x : Site n) : AnalyticAt ℂ (fun z ↦ A z μ x) z := by
  have h : AnalyticAt ℂ A z :=
    hA.differentiableOn.analyticOnNhd_of_finiteDimensional F.isOpen z hz
  have hμ : AnalyticAt ℂ (fun z ↦ A z μ) z := analyticAt_pi_iff.1 h μ
  exact analyticAt_pi_iff.1 hμ x

/-- The zero family of `1`-forms. -/
theorem isForm1Family_zero [Finite ι] : IsForm1Family G F fun _ ↦ (0 : Form1 N n) :=
  isFormationFamily_const (S := {A : Form1 N n | ∀ μ x, A μ x ∈ G.lie}) fun _ _ ↦ G.zero_mem_lie

/-- The transforms of a family of `1`-forms by a fixed gauge transformation with values in `G`. -/
theorem IsForm1Family.gauge [Finite ι] {A : (ι → ℂ) → Form1 N n} (hA : IsForm1Family G F A)
    (u : Site n → G.carrier) : IsForm1Family G F fun z ↦ AdF1 (fun x ↦ (u x : GLN)) (A z) :=
  hA.map (L := AdF1 fun x ↦ (u x : GLN)) (g := AdF1 fun x ↦ (u x : GLN))
    (by unfold AdF1 Ad; fun_prop) (fun _ ↦ rfl) fun _ h μ x ↦ GaugeGroup.Ad_mem_lie (u x).2 (h μ x)

variable {X : Finset (Site n)}

/-- **The canonical fields of the move of a family are a family** (Core `def:evaluation-pairs`): for
families `𝐀` and `𝔄` with `a‖𝐀‖ + a‖𝔄‖ < 1/10` on the bonds of `X`, the logarithms of
`e^{ia𝐀}e^{ia𝔄}` are holomorphic, and have their values in `𝔤` at the real parameters. -/
theorem isForm1Family_movedFormOn [Finite ι] (hG : G.LieInput) {a : ℝ} (ha : 0 < a)
    {A 𝔄 : (ι → ℂ) → Form1 N n} (hA : IsForm1Family G F A) (h𝔄 : IsForm1Family G F 𝔄)
    (h : ∀ z ∈ F, ∀ b ∈ bondsIn X, a * ‖A z b.1 b.2‖ + a * ‖𝔄 z b.1 b.2‖ < 1 / 10) :
    IsForm1Family G F fun z ↦ movedFormOn a X (A z) (𝔄 z) := by
  have := Fintype.ofFinite ι
  refine ⟨fun z hz ↦ ?_, fun z hz hzr μ x ↦ ?_⟩
  · have hval (μ : Fin 4) (x : Site n) :
        AnalyticAt ℂ (fun z ↦ movedFormOn a X (A z) (𝔄 z) μ x) z := by
      by_cases hb : (μ, x) ∈ bondsIn X
      · simp only [movedFormOn_of_mem _ _ hb]
        exact analyticAt_movedForm ha (hA.analyticAt hz μ x) (h𝔄.analyticAt hz μ x)
          ((h z hz _ hb).trans (by linarith [Real.log_two_gt_d9]))
      · simp only [movedFormOn_of_notMem _ _ hb]
        exact analyticAt_const
    have key : AnalyticAt ℂ (fun z ↦ movedFormOn a X (A z) (𝔄 z)) z :=
      analyticAt_pi_iff.2 fun μ ↦ analyticAt_pi_iff.2 fun x ↦ hval μ x
    exact key.differentiableAt.differentiableWithinAt
  · have hAr : A z μ x ∈ G.lie := hA.mem_of_star_eq z hz hzr μ x
    have h𝔄r : 𝔄 z μ x ∈ G.lie := h𝔄.mem_of_star_eq z hz hzr μ x
    change movedFormOn a X (A z) (𝔄 z) μ x ∈ G.lie
    by_cases hb : (μ, x) ∈ bondsIn X
    · rw [movedFormOn_of_mem _ _ hb]
      exact movedForm_mem_lie hG ha hAr h𝔄r (h z hz (μ, x) hb)
    · rw [movedFormOn_of_notMem _ _ hb]
      exact G.zero_mem_lie

/-- **The transforms of a family of pairs by a holomorphic family of gauge transformations** with
values in `G` at the real parameters are a family (Core `def:evaluation-pairs`(v)). -/
theorem PairOn.IsFormationFamily.gauge_family [Finite ι] {φ : (ι → ℂ) → PairOn N X}
    (hφ : PairOn.IsFormationFamily G F φ) {s : (ι → ℂ) → Site n → GLN}
    (hs : ∀ x, DifferentiableOn ℂ (fun z ↦ (s z x : Mat)) F)
    (hsr : ∀ z ∈ F, star z = z → ∀ x, s z x ∈ G.carrier) :
    PairOn.IsFormationFamily G F fun z ↦ (φ z).gauge (s z) := by
  have := Fintype.ofFinite ι
  refine ⟨fun z hz ↦ ?_, fun z hz hzr ↦ (hφ.mem_of_star_eq z hz hzr).gauge (hsr z hz hzr)⟩
  have hq := hφ.differentiableOn.analyticOnNhd_of_finiteDimensional F.isOpen z hz
  have hs' (x) := (hs x).analyticOnNhd_of_finiteDimensional F.isOpen z hz
  have key : AnalyticAt ℂ (fun z ↦ ((φ z).gauge (s z)).toAmbient) z :=
    AnalyticAt.prod
      (analyticAt_pi_iff.2 fun b ↦ ((hs' _).fun_mul (PairOn.analyticAt_U hq b)).fun_mul
        (RelativeAverage.inv_analyticAt (hs' _)))
      (analyticAt_pi_iff.2 fun b ↦ SFBounds.Ad_analyticAt (hs' _) (PairOn.analyticAt_J hq b))
  exact key.differentiableAt.differentiableWithinAt

/-- **The twists of a family of pairs** by `s = e^{iλ}` for a family `λ` of `0`-forms (Core
`def:evaluation-pairs`(v)). -/
theorem PairOn.IsFormationFamily.twist [Finite ι] {φ : (ι → ℂ) → PairOn N X}
    (hφ : PairOn.IsFormationFamily G F φ) {lam : (ι → ℂ) → Form0 N n}
    (hlam : IsForm0Family G F lam) :
    PairOn.IsFormationFamily G F fun z ↦ (φ z).gauge fun x ↦ expU (I • lam z x) := by
  have := Fintype.ofFinite ι
  refine hφ.gauge_family (fun x z hz ↦ ?_)
    fun z hz hzr x ↦ GaugeGroup.expU_I_smul_mem (hlam.mem_of_star_eq z hz hzr x)
  have h := hlam.differentiableOn.analyticOnNhd_of_finiteDimensional F.isOpen z hz
  exact (analyticAt_expU (analyticAt_pi_iff.1 h x) I).differentiableAt.differentiableWithinAt

end Forms

variable {C : CubeSystem} {G : GaugeGroup N}

/-! ### The comparison of two correspondences of the roots -/

/-- **`𝓡 ≤ 𝓡'`** for correspondences of the roots of the classes `𝓚` and `𝓚'`: the roots of `𝓚` are
roots of `𝓚'`, with the real points of `𝓡`.  With it a family whose roots have fixed data, taken
from a part `𝓚` of the classes, is a family for the full classes `𝓚'`. -/
structure ConstructionClasses.RealRoots.IsLE {𝓚 𝓚' : ConstructionClasses C G} (𝓡 : 𝓚.RealRoots)
    (𝓡' : 𝓚'.RealRoots) : Prop where
  /-- The classes are contained. -/
  le : 𝓚 ≤ 𝓚'
  /-- The minimisers at zero correspond. -/
  minimiser : ∀ {Ω j X} {q p : PairOn N X} {U} (hr : (q, U) ∈ 𝓚.minimiser Ω j X),
    𝓡.minimiser hr p → 𝓡'.minimiser (le.1 _ _ _ hr) p
  /-- The chains at one correspond. -/
  chain : ∀ {Ω n Y q₀ U₀ B Z} {p₀ : PairOn N Y} {q p : PairOn N Z} {U}
    (hc : (q, U) ∈ 𝓚.chain Ω n Y q₀ U₀ B Z),
    𝓡.chain hc p₀ p → 𝓡'.chain (le.2.1 _ _ _ _ _ _ _ hc) p₀ p

/-- A correspondence is contained in itself. -/
theorem ConstructionClasses.RealRoots.IsLE.refl {𝓚 : ConstructionClasses C G} (𝓡 : 𝓚.RealRoots) :
    𝓡.IsLE 𝓡 :=
  ⟨le_rfl, fun _ h ↦ h, fun _ h ↦ h⟩

/-! ### The families -/

variable [NeZero N] {𝓚 : ConstructionClasses C G}

/-- **A family of the pairs of the constructions** (Core `def:evaluation-pairs`, last sentence):
`IsConstructionFamily P D R 𝓡 F o κ Ω j X φ U 𝔄 p` says that the pairs `φ z`, `z ∈ F`, with the
gauge field `U` of their base and the fields of the move `𝔄 z`, are pairs of `𝔈_j(X; ρ)` of the kind
`κ` with one formation, whose real point is `p` (`lem:real-point`).  The other indices are those of
`IsConstructionPair` and of `HasRealPoint`.  The conditions of every stage hold at every parameter
of the formation domain `F`, and at every stage:

* `trivial`: the family is constant;
* `minimiser`: the function `B` varies: the pairs are a holomorphic family, real at the real
  parameters, of roots with one pair `p` at `B = 0`.  To see a family of the Core as one of these
  needs that the minimiser is holomorphic in `B` (`lem:complex-minimisers`), which gives `hφ`;
* `chain`: the argument and the parameters of the chain vary: the configurations are a holomorphic
  family, real at the real parameters, formed over the members of a family with the real point `p₀`,
  and one configuration `p` over `p₀` at the parameters one belongs to all of them;
* `moved`: the field `𝐀` and the function `ψ'` vary, `p` is the restriction of the real point;
* `freeField`: the field `𝐀` and the second entry vary, `p` has the second entry zero.  Here `hφ`
  asks that the pairs are holomorphic: the first entry is so over a holomorphic family of roots, as
  for `minimiser`, and the second entry by the Core's definition;
* `twisted`: the `0`-form `λ` of the transformation `e^{iλ}` varies, and with it the field `𝐀`;
* `gauge`: a fixed simultaneous `G`-transform.

**What is fixed.**  The Core fixes along a family "the regular data of the minimisers of the kind
(i), the fields of the terms of the chains, and the formation".  The formation is fixed by the
induction.  The data of the roots are recorded by `𝓡` alone, which relates a root to the root of the
same data at `B = 0`, and a chain to the same chain at the parameters one: `hp` asks for one such
root for all the members.  `𝓚` and `𝓡` are parameters: with the classes of the roots of one choice
of the data, the data are fixed as in the Core, and by `IsConstructionFamily.mono` such a family is
one for all larger classes. -/
inductive IsConstructionFamily (P : PairSpaceParams N C G) (D : ℕ → Set (Finset (Site C.size)))
    (R : EvaluationRadii) (𝓡 : 𝓚.RealRoots) {ι : Type*} (F : FormationDomain ι) :
    ℕ∞ → ConstructionKind → (ℕ → Finset (Site C.size)) → (j : ℕ) → (X : Finset (Site C.size)) →
      ((ι → ℂ) → PairOn N X) → SupportField G X → ((ι → ℂ) → Form1 N C.size) → PairOn N X → Prop
  /-- The constant family at the trivial pair. -/
  | trivial {Ω : ℕ → Finset (Site C.size)} {j : ℕ} {X : Finset (Site C.size)} (hXD : X ∈ D j)
      (hj : j ≤ C.k) :
      IsConstructionFamily P D R 𝓡 F ⊤ .minimiser Ω j X (fun _ ↦ PairOn.trivial) 1 (fun _ ↦ 0)
        PairOn.trivial
  /-- A family of minimisers with one pair at `B = 0`. -/
  | minimiser {Ω : ℕ → Finset (Site C.size)} {j : ℕ} {X : Finset (Site C.size)}
      {φ : (ι → ℂ) → PairOn N X} {U : SupportField G X} {p : PairOn N X} (hXD : X ∈ D j)
      (hj : j ≤ C.k) (hφ : PairOn.IsFormationFamily G F φ)
      (hr : ∀ z ∈ F, (φ z, U) ∈ 𝓚.minimiser Ω j X) (hp : ∀ z (hz : z ∈ F), 𝓡.minimiser (hr z hz) p)
      (h : ∀ z ∈ F, HasExplicitConditions P Ω (R.plusBounds P.β j) j (φ z) U) :
      IsConstructionFamily P D R 𝓡 F ⊤ .minimiser Ω j X φ U (fun _ ↦ 0) p
  /-- The configurations of one chain over the members of a family. -/
  | chain {o₀ : ℕ∞} {κ₀ : ConstructionKind} {Ω' Ω : ℕ → Finset (Site C.size)} {n j : ℕ}
      {Y Y₁ X : Finset (Site C.size)} {φ₀ : (ι → ℂ) → PairOn N Y} {U₀ : SupportField G Y}
      {𝔄₀ : (ι → ℂ) → Form1 N C.size} {φ : (ι → ℂ) → PairOn N Y₁} {U : SupportField G Y₁}
      {p₀ : PairOn N Y} {p : PairOn N Y₁}
      (h₀ : IsConstructionFamily P D R 𝓡 F o₀ κ₀ Ω' n Y φ₀ U₀ 𝔄₀ p₀)
      (hs₀ : ∀ z ∈ F, HasScaledConditions P Ω' R κ₀ n (φ₀ z) U₀ (𝔄₀ z)) (ho : (n : ℕ∞) < o₀)
      (hjn : j ≤ n) (hΩ : ∀ l ≤ j, Ω l ⊆ Ω' l) (hφ : PairOn.IsFormationFamily G F φ)
      (hc : ∀ z ∈ F, (φ z, U) ∈ 𝓚.chain Ω' n Y (φ₀ z) U₀ (𝔄₀ z) Y₁)
      (hp : ∀ z (hz : z ∈ F), 𝓡.chain (hc z hz) p₀ p) (hXY : X ⊆ Y₁) (hXD : X ∈ D j)
      (h : ∀ z ∈ F, HasExplicitConditions P Ω (R.plusBounds P.β j) j ((φ z).restrict hXY)
        (SupportField.restrict X (U.extend 1))) :
      IsConstructionFamily P D R 𝓡 F n .chain Ω j X (fun z ↦ (φ z).restrict hXY)
        (SupportField.restrict X (U.extend 1)) (fun _ ↦ 0) (p.restrict hXY)
  /-- The moves of a family by families of fields and functions. -/
  | moved {o : ℕ∞} {κ' : ConstructionKind} {Ω' Ω : ℕ → Finset (Site C.size)} {i j : ℕ}
      {X' X : Finset (Site C.size)} {φ' : (ι → ℂ) → PairOn N X'} {U' : SupportField G X'}
      {𝔄' 𝔄 : (ι → ℂ) → Form1 N C.size} {φ : (ι → ℂ) → PairOn N X} {p' : PairOn N X'}
      (A : (ι → ℂ) → Form1 N C.size) (ψ : (ι → ℂ) → Form0 N C.size)
      (h' : IsConstructionFamily P D R 𝓡 F o κ' Ω' (i + 1) X' φ' U' 𝔄' p') (hij : j ≤ i)
      (hXX' : X ⊆ X') (hΩ : ∀ l ≤ j, Ω l ⊆ Ω' l) (hXD : X ∈ D j) (hA : IsForm1Family G F A)
      (hψ : IsForm0Family G F ψ) (h𝔄F : IsForm1Family G F 𝔄)
      (hm : ∀ z ∈ F, ((φ' z).restrict hXX').IsMoveBy C P.setting.hG P.βd (R.ρ₂ i) i
        (SupportField.restrict X (U'.extend 1)) (φ z) (A z) (ψ z))
      (h𝔄 : ∀ z ∈ F, IsMoveFieldProduct (C.spacing 0) X (A z) (𝔄' z) (𝔄 z))
      (h : ∀ z ∈ F, HasExplicitConditions P Ω (R.plusBounds P.β j) j (φ z)
        (SupportField.restrict X (U'.extend 1))) :
      IsConstructionFamily P D R 𝓡 F o .moved Ω j X φ (SupportField.restrict X (U'.extend 1)) 𝔄
        (p'.restrict hXX')
  /-- Families of free fields and second entries over a family of roots. -/
  | freeField {o : ℕ∞} {κ' : ConstructionKind} {Ω' Ω : ℕ → Finset (Site C.size)} {i j : ℕ}
      {X' X : Finset (Site C.size)} {φ' : (ι → ℂ) → PairOn N X'} {U' : SupportField G X'}
      {𝔄' 𝔄 : (ι → ℂ) → Form1 N C.size} {φ : (ι → ℂ) → PairOn N X} {p' : PairOn N X'}
      (A : (ι → ℂ) → Form1 N C.size)
      (h' : IsConstructionFamily P D R 𝓡 F o κ' Ω' i X' φ' U' 𝔄' p') (hκ : κ'.IsRoot) (hij : j ≤ i)
      (hXX' : X ⊆ X') (hΩ : ∀ l ≤ j, Ω l ⊆ Ω' l) (hXD : X ∈ D j) (hA : IsForm1Family G F A)
      (hφ : PairOn.IsFormationFamily G F φ) (h𝔄F : IsForm1Family G F 𝔄)
      (hf : ∀ z ∈ F, ((φ' z).restrict hXX').IsFreeFieldPair C G P.βd (R.ρ₂ i) (R.ρ₀ i / R.CJ) i
        (SupportField.restrict X (U'.extend 1)) (φ z) (A z))
      (h𝔄 : ∀ z ∈ F, IsMoveFieldProduct (C.spacing 0) X (A z) (𝔄' z) (𝔄 z))
      (h : ∀ z ∈ F, HasExplicitConditions P Ω (R.plusBounds P.β j) j (φ z)
        (SupportField.restrict X (U'.extend 1)))
      (hb : ∀ z ∈ F, HasBaseCurrentConditions P Ω (R.plusBounds P.β j) j (φ z)
        (SupportField.restrict X (U'.extend 1)) (𝔄 z)) :
      IsConstructionFamily P D R 𝓡 F o .freeField Ω j X φ (SupportField.restrict X (U'.extend 1)) 𝔄
        ⟨(p'.restrict hXX').U, 0⟩
  /-- The twists of a family by a family of `0`-forms. -/
  | twisted {o : ℕ∞} {κ' : ConstructionKind} {Ω' Ω : ℕ → Finset (Site C.size)} {i j : ℕ}
      {X' X : Finset (Site C.size)} {φ' : (ι → ℂ) → PairOn N X'} {U' : SupportField G X'}
      {𝔄' 𝔄 : (ι → ℂ) → Form1 N C.size} {p' : PairOn N X'}
      (lam : (ι → ℂ) → Form0 N C.size) (A : (ι → ℂ) → Form1 N C.size)
      (h' : IsConstructionFamily P D R 𝓡 F o κ' Ω' i X' φ' U' 𝔄' p') (hκ : κ' ≠ .twisted)
      (hij : j ≤ i) (hXX' : X ⊆ X') (hΩ : ∀ l ≤ j, Ω l ⊆ Ω' l) (hXD : X ∈ D j)
      (hlamF : IsForm0Family G F lam) (hAF : IsForm1Family G F A) (h𝔄F : IsForm1Family G F 𝔄)
      (hlam : ∀ z ∈ F, lam z ∈ 𝓚.twist i X (SupportField.restrict X (U'.extend 1)))
      (hU : ∀ z ∈ F, ∀ b, (((φ' z).restrict hXX').gauge fun x ↦ expU (I • lam z x)).U b =
        expU ((I * C.spacing 0) • A z b.1.1 b.1.2) * ((φ' z).restrict hXX').U b)
      (hA : ∀ z ∈ F, ∀ b ∈ bondsIn X, A z b.1 b.2 ∈ G.lieC)
      (hsize : ∀ z ∈ F, IsFieldOfSize C.toScales
        ((SupportField.restrict X (U'.extend 1)).extend 1).toConfig X i (R.ρ₂ i) (A z))
      (h𝔄 : ∀ z ∈ F, IsMoveFieldProduct (C.spacing 0) X (A z) (𝔄' z) (𝔄 z))
      (h : ∀ z ∈ F, HasExplicitConditions P Ω (R.plusBounds P.β j) j
        (((φ' z).restrict hXX').gauge fun x ↦ expU (I • lam z x))
        (SupportField.restrict X (U'.extend 1)))
      (hb : ∀ z ∈ F, HasBaseCurrentConditions P Ω (R.plusBounds P.β j) j
        (((φ' z).restrict hXX').gauge fun x ↦ expU (I • lam z x))
        (SupportField.restrict X (U'.extend 1)) (𝔄 z)) :
      IsConstructionFamily P D R 𝓡 F o .twisted Ω j X
        (fun z ↦ ((φ' z).restrict hXX').gauge fun x ↦ expU (I • lam z x))
        (SupportField.restrict X (U'.extend 1)) 𝔄 (p'.restrict hXX')
  /-- A fixed simultaneous transform. -/
  | gauge {o : ℕ∞} {κ : ConstructionKind} {Ω : ℕ → Finset (Site C.size)} {j : ℕ}
      {X : Finset (Site C.size)} {φ : (ι → ℂ) → PairOn N X} {U : SupportField G X}
      {𝔄 : (ι → ℂ) → Form1 N C.size} {p : PairOn N X}
      (h : IsConstructionFamily P D R 𝓡 F o κ Ω j X φ U 𝔄 p) (u : Site C.size → G.carrier) :
      IsConstructionFamily P D R 𝓡 F o κ Ω j X (fun z ↦ (φ z).gauge fun x ↦ (u x : GLN)) (U.gauge u)
        (fun z ↦ AdF1 (fun x ↦ (u x : GLN)) (𝔄 z)) (p.gauge fun x ↦ (u x : GLN))

namespace IsConstructionFamily

variable {P : PairSpaceParams N C G} {D D' : ℕ → Set (Finset (Site C.size))}
  {R R' : EvaluationRadii} {𝓡 : 𝓚.RealRoots} {o : ℕ∞} {κ : ConstructionKind}
  {Ω : ℕ → Finset (Site C.size)} {j : ℕ} {X : Finset (Site C.size)} {U : SupportField G X}
  {p : PairOn N X} {ι ι' : Type*} {F : FormationDomain ι} {φ : (ι → ℂ) → PairOn N X}
  {𝔄 : (ι → ℂ) → Form1 N C.size}

/-! ### The pairs of a family -/

/-- **All the pairs of a family have the same real point** (Core `lem:real-point`): the real point
`p` of the family is the real point of each of its pairs, for the formation of the family.

At the roots and at the chains the common real point is part of the definition: the fields `hp` of
the constructors `minimiser` and `chain` ask for one pair which `𝓡` relates to all the members.
The induction carries it through the later stages, which is the part of the Core's assertion proved
here.  Concrete classes `𝓚` with a correspondence `𝓡` have to supply the rest: that the minimisers
with the same regular data have one minimiser at `B = 0`, and that the configurations of one chain,
over arguments with one real point, have one configuration at the parameters one. -/
theorem hasRealPoint (h : IsConstructionFamily P D R 𝓡 F o κ Ω j X φ U 𝔄 p) {z : ι → ℂ}
    (hz : z ∈ F) : HasRealPoint P D R 𝓡 o κ Ω j X (φ z) U (𝔄 z) p := by
  induction h with
  | trivial hXD hj => exact .trivial hXD hj
  | minimiser hXD hj _ hr hp h => exact .minimiser hXD hj (hr z hz) (hp z hz) (h z hz)
  | chain _ hs₀ ho hjn hΩ _ hc hp hXY hXD h ih =>
    exact .chain ih (hs₀ z hz) ho hjn hΩ (hc z hz) (hp z hz) hXY hXD (h z hz)
  | moved A ψ _ hij hXX' hΩ hXD _ _ _ hm h𝔄 h ih =>
    exact .moved (A z) (ψ z) ih hij hXX' hΩ hXD (hm z hz) (h𝔄 z hz) (h z hz)
  | freeField A _ hκ hij hXX' hΩ hXD _ _ _ hf h𝔄 h hb ih =>
    exact .freeField (A z) ih hκ hij hXX' hΩ hXD (hf z hz) (h𝔄 z hz) (h z hz) (hb z hz)
  | twisted lam A _ hκ hij hXX' hΩ hXD _ _ _ hlam hU hA hsize h𝔄 h hb ih =>
    exact .twisted (lam z) (A z) ih hκ hij hXX' hΩ hXD (hlam z hz) (hU z hz) (hA z hz) (hsize z hz)
      (h𝔄 z hz) (h z hz) (hb z hz)
  | gauge _ u ih => exact .gauge ih u

/-- **Every pair of a family is a pair of the set** `𝔈_j(X; ρ)`, with the kind, the least order of a
chain and the gauge field of the family. -/
theorem isConstructionPair (h : IsConstructionFamily P D R 𝓡 F o κ Ω j X φ U 𝔄 p) {z : ι → ℂ}
    (hz : z ∈ F) : IsConstructionPair P D R 𝓚 o κ Ω j X (φ z) U (𝔄 z) :=
  (h.hasRealPoint hz).isConstructionPair

/-- The pairs of a family lie in `𝔈_j(X; ρ)`. -/
theorem mem_constructionPairs (h : IsConstructionFamily P D R 𝓡 F o κ Ω j X φ U 𝔄 p) {z : ι → ℂ}
    (hz : z ∈ F) : φ z ∈ constructionPairs P D R 𝓚 Ω j X :=
  ⟨o, κ, U, 𝔄 z, h.isConstructionPair hz⟩

/-- **A family is holomorphic, and real at the real parameters.** -/
theorem isFormationFamily [Finite ι] (h : IsConstructionFamily P D R 𝓡 F o κ Ω j X φ U 𝔄 p) :
    PairOn.IsFormationFamily G F φ := by
  induction h with
  | trivial => exact PairOn.isFormationFamily_trivial
  | minimiser _ _ hφ | freeField _ _ _ _ _ _ _ _ hφ => exact hφ
  | chain _ _ _ _ _ hφ _ _ hXY => exact hφ.restrict hXY
  | moved A ψ _ _ hXX' _ _ hA hψ _ hm _ _ ih =>
    exact ((ih.restrict hXX').move P.setting.hG (C.spacing 0) hA.differentiableOn hA.mem_of_star_eq
      hψ.differentiableOn hψ.mem_of_star_eq).congr fun z hz ↦ (hm z hz).eq
  | twisted _ _ _ _ _ hXX' _ _ hlam _ _ _ _ _ _ _ _ _ ih => exact (ih.restrict hXX').twist hlam
  | gauge _ u ih => exact ih.gauge u

/-- **The fields of the move of a family are holomorphic, and real at the real parameters.** -/
theorem isForm1Family [Finite ι] (h : IsConstructionFamily P D R 𝓡 F o κ Ω j X φ U 𝔄 p) :
    IsForm1Family G F 𝔄 := by
  induction h with
  | trivial | minimiser | chain => exact isForm1Family_zero
  | moved _ _ _ _ _ _ _ _ _ h𝔄 | freeField _ _ _ _ _ _ _ _ _ h𝔄
  | twisted _ _ _ _ _ _ _ _ _ _ h𝔄 => exact h𝔄
  | gauge _ u ih => exact ih.gauge u

/-- **Core `lem:real-point` for a family.**  The real point of the family, which is the real point
of each of its pairs (`hasRealPoint`), is a real pair of `𝔈_j(X; ρ)` with the gauge field of the
bases of the pairs and the field of the move zero.  If one of the pairs satisfies the conditions
with the radii `θρ` and no chain of the order `j` occurs in the formation, the real point satisfies
them. -/
theorem realPoint (h : IsConstructionFamily P D R 𝓡 F o κ Ω j X φ U 𝔄 p) (hc : 𝓡.Conditions P D R)
    (hR : R.IsValidForBaseCurrent P.β C.L) (h₁ : RadiusGrowth R.ρ₁) :
    p.IsReal G ∧ IsConstructionPair P D R 𝓚 o κ Ω j X p U 0 ∧
      ((∃ z ∈ F, HasScaledConditions P Ω R κ j (φ z) U (𝔄 z)) → (j : ℕ∞) < o →
        HasScaledConditions P Ω R κ j p U 0) := by
  obtain ⟨x, hx, -⟩ := F.exists_real
  obtain ⟨hr, hm, -⟩ := (h.hasRealPoint hx).realPoint hc hR h₁
  exact ⟨hr, hm, fun ⟨z, hz, hs⟩ ho ↦
    ((h.hasRealPoint hz).realPoint hc hR h₁).2.2 hs ho⟩

/-! ### Operations on families -/

/-- **Holomorphic substitutions of the parameters retain the families**, with their real point
(Core, "Continuation along a formation": "restrictions, holomorphic substitutions and simultaneous
`G`-transforms retain the original family"). -/
theorem comp [Finite ι] [Finite ι'] (h : IsConstructionFamily P D R 𝓡 F o κ Ω j X φ U 𝔄 p)
    {F' : FormationDomain ι'} (g : FormationMap F' F) :
    IsConstructionFamily P D R 𝓡 F' o κ Ω j X (φ ∘ g) U (𝔄 ∘ g) p := by
  have hg {z} (hz : z ∈ F') : g z ∈ F := g.mapsTo hz
  induction h with
  | trivial hXD hj => exact .trivial hXD hj
  | minimiser hXD hj hφ hr hp h =>
    exact .minimiser hXD hj (hφ.comp g) (fun z hz ↦ hr _ (hg hz)) (fun z hz ↦ hp _ (hg hz))
      fun z hz ↦ h _ (hg hz)
  | chain _ hs₀ ho hjn hΩ hφ hc hp hXY hXD h ih =>
    exact .chain ih (fun z hz ↦ hs₀ _ (hg hz)) ho hjn hΩ (hφ.comp g) (fun z hz ↦ hc _ (hg hz))
      (fun z hz ↦ hp _ (hg hz)) hXY hXD fun z hz ↦ h _ (hg hz)
  | moved A ψ _ hij hXX' hΩ hXD hA hψ h𝔄F hm h𝔄 h ih =>
    exact .moved (A ∘ g) (ψ ∘ g) ih hij hXX' hΩ hXD (hA.comp g) (hψ.comp g) (h𝔄F.comp g)
      (fun z hz ↦ hm _ (hg hz)) (fun z hz ↦ h𝔄 _ (hg hz)) fun z hz ↦ h _ (hg hz)
  | freeField A _ hκ hij hXX' hΩ hXD hA hφ h𝔄F hf h𝔄 h hb ih =>
    exact .freeField (A ∘ g) ih hκ hij hXX' hΩ hXD (hA.comp g) (hφ.comp g) (h𝔄F.comp g)
      (fun z hz ↦ hf _ (hg hz)) (fun z hz ↦ h𝔄 _ (hg hz)) (fun z hz ↦ h _ (hg hz))
      fun z hz ↦ hb _ (hg hz)
  | twisted lam A _ hκ hij hXX' hΩ hXD hlamF hAF h𝔄F hlam hU hA hsize h𝔄 h hb ih =>
    exact .twisted (lam ∘ g) (A ∘ g) ih hκ hij hXX' hΩ hXD (hlamF.comp g) (hAF.comp g) (h𝔄F.comp g)
      (fun z hz ↦ hlam _ (hg hz)) (fun z hz ↦ hU _ (hg hz)) (fun z hz ↦ hA _ (hg hz))
      (fun z hz ↦ hsize _ (hg hz)) (fun z hz ↦ h𝔄 _ (hg hz)) (fun z hz ↦ h _ (hg hz))
      fun z hz ↦ hb _ (hg hz)
  | gauge _ u ih => exact .gauge ih u

/-- **The constant family at a real parameter of a family** (Core, "Continuation along a formation":
"At real arguments […] we may take the constant family"), along any formation domain.  At a complex
parameter there is none: a constant family is real, and `φ z` need not be. -/
theorem const [Finite ι] [Finite ι'] (h : IsConstructionFamily P D R 𝓡 F o κ Ω j X φ U 𝔄 p)
    (F' : FormationDomain ι') {x : ι → ℂ} (hx : x ∈ F) (hxr : star x = x) :
    IsConstructionFamily P D R 𝓡 F' o κ Ω j X (fun _ ↦ φ x) U (fun _ ↦ 𝔄 x) p :=
  h.comp (.const F' hx hxr)

/-- **The families grow with the domains, the radii and the correspondence of the roots.** -/
theorem mono {𝓚' : ConstructionClasses C G} {𝓡' : 𝓚'.RealRoots}
    (h : IsConstructionFamily P D R 𝓡 F o κ Ω j X φ U 𝔄 p) (hD : ∀ i, D i ⊆ D' i) (hR : R ≤ R')
    (h𝓡 : 𝓡.IsLE 𝓡') : IsConstructionFamily P D' R' 𝓡' F o κ Ω j X φ U 𝔄 p := by
  have hb {Ω : ℕ → Finset (Site C.size)} {j : ℕ} {X : Finset (Site C.size)} {q : PairOn N X}
      {U : SupportField G X} {B : Form1 N C.size}
      (hb : HasBaseCurrentConditions P Ω (R.plusBounds P.β j) j q U B) :
      HasBaseCurrentConditions P Ω (R'.plusBounds P.β j) j q U B :=
    hb.mono (EvaluationRadii.plusBounds_leUpTo_of_le hR P.β_pos.le P.β_lt_one.le)
  induction h with
  | trivial hXD hj => exact .trivial (hD _ hXD) hj
  | minimiser hXD hj hφ hr hp h =>
    exact .minimiser (hD _ hXD) hj hφ (fun z hz ↦ h𝓡.le.1 _ _ _ (hr z hz))
      (fun z hz ↦ h𝓡.minimiser _ (hp z hz)) fun z hz ↦ (h z hz).mono_plusBounds hR
  | chain _ hs₀ ho hjn hΩ hφ hc hp hXY hXD h ih =>
    exact .chain ih (fun z hz ↦ (hs₀ z hz).mono hR) ho hjn hΩ hφ
      (fun z hz ↦ h𝓡.le.2.1 _ _ _ _ _ _ _ (hc z hz)) (fun z hz ↦ h𝓡.chain _ (hp z hz)) hXY
      (hD _ hXD) fun z hz ↦ (h z hz).mono_plusBounds hR
  | moved A ψ _ hij hXX' hΩ hXD hA hψ h𝔄F hm h𝔄 h ih =>
    exact .moved A ψ ih hij hXX' hΩ (hD _ hXD) hA hψ h𝔄F (fun z hz ↦ (hm z hz).mono (hR.2.2.1 _)) h𝔄
      fun z hz ↦ (h z hz).mono_plusBounds hR
  | freeField A _ hκ hij hXX' hΩ hXD hA hφ h𝔄F hf h𝔄 h hb' ih =>
    exact .freeField A ih hκ hij hXX' hΩ (hD _ hXD) hA hφ h𝔄F
      (fun z hz ↦ (hf z hz).mono (hR.2.2.1 _) (EvaluationRadii.ρ₀_div_CJ_le_of_le hR _)) h𝔄
      (fun z hz ↦ (h z hz).mono_plusBounds hR) fun z hz ↦ hb (hb' z hz)
  | twisted lam A _ hκ hij hXX' hΩ hXD hlamF hAF h𝔄F hlam hU hA hsize h𝔄 h hb' ih =>
    exact .twisted lam A ih hκ hij hXX' hΩ (hD _ hXD) hlamF hAF h𝔄F
      (fun z hz ↦ h𝓡.le.2.2 _ _ _ (hlam z hz)) hU hA
      (fun z hz ↦ (hsize z hz).mono_const (hR.2.2.1 _)) h𝔄 (fun z hz ↦ (h z hz).mono_plusBounds hR)
      fun z hz ↦ hb (hb' z hz)
  | gauge _ u ih => exact .gauge ih u

end IsConstructionFamily

-- The definition has instances: the trivial family, along every formation domain.
example {P : PairSpaceParams N C G} {D : ℕ → Set (Finset (Site C.size))} {R : EvaluationRadii}
    {𝓡 : 𝓚.RealRoots} {Ω : ℕ → Finset (Site C.size)} {X : Finset (Site C.size)} (hX : X ∈ D 0) :
    IsConstructionFamily P D R 𝓡 (FormationDomain.univ (Fin 1)) ⊤ .minimiser Ω 0 X
      (fun _ ↦ PairOn.trivial) 1 (fun _ ↦ 0) PairOn.trivial :=
  .trivial hX (Nat.zero_le _)

end CoreLean.WilsonLoop
