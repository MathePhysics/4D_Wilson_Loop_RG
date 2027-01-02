module

public import CoreLean.WilsonLoop.Proof.HistoryJointLaw
public import Mathlib.MeasureTheory.Category.MeasCat

/-!
# Transport of the joint law of a loop

## Main definitions

A map of loops transports the joint law if it preserves bounded Borel loops and pulls back
key tests independently of the loop (`TermExpansion.Transports`). For `MarkedDensity.Transports`
the observables include the recorded fluctuations and pending variables.

## Main statements

* `SameKeyLaw.transport` preserves equality of laws under maps with the same pullback of tests.
* `Transports.id` and `Transports.comp` give the identity and composition laws.
* `Transports.of_kernel` constructs the pullback from almost everywhere factorisation of a kernel.
* `Transports.of_parent` constructs the pullback from pullbacks over the new terms of each old term.
  `Transports.of_parent_prod` does so for a pair of observables and records which tests read the
  second.
* `Transports.exists_comp_obs` passes to coarser observables.

## Implementation notes

The predicate on the output keys is part of the input to the test map. The resulting test is
integrated over all input keys. The sums are `∑ᶠ`, with no finiteness assumption on the index types.

## References

Supplement `prop:ensemble-operation`(ii), [WL] `thm:inductive-step`, `sec:assembly`.
-/

@[expose] public section

open MeasureTheory

noncomputable section

namespace CoreLean.WilsonLoop

namespace TermExpansion

universe u v w u' v' w'

variable {V : Type v} [MeasurableSpace V] {V' : Type v'} [MeasurableSpace V']
  {κ κ' Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']

/-- A loop as in Supplement `prop:ensemble-operation`, measurable on each term and bounded
uniformly over the terms. -/
def IsBoundedLoop (𝔈 : TermExpansion.{u, v, w} V) (W : ∀ i, (𝔈.term i).Field → ℂ) : Prop :=
  (∀ i, Measurable (W i)) ∧ ∃ B, ∀ i y, ‖W i y‖ ≤ B

/-- **Transport of the joint law** for Supplement `prop:ensemble-operation`(ii). For every bounded
Borel loop `W` on `𝔈`, `A W` is bounded Borel. Its integral over the keys of `𝔈'` satisfying `p`
against `h` is the integral of `W` over all keys of `𝔈` against `K p h`. -/
structure Transports (𝔈 : TermExpansion.{u, v, w} V) (k : 𝔈.Index → κ)
    (obs : ∀ i, (𝔈.term i).Field → Ω) (𝔈' : TermExpansion.{u', v', w'} V') (k' : 𝔈'.Index → κ')
    (obs' : ∀ i, (𝔈'.term i).Field → Ω')
    (A : (∀ i, (𝔈.term i).Field → ℂ) → ∀ i, (𝔈'.term i).Field → ℂ)
    (K : (κ' → Prop) → (κ' → Ω' → ℂ) → κ → Ω → ℂ) : Prop where
  /-- The output loop is bounded and measurable. -/
  isBoundedLoop : ∀ W, 𝔈.IsBoundedLoop W → 𝔈'.IsBoundedLoop (A W)
  /-- The pullback of a test is a test. -/
  isKeyTest : ∀ p h, IsKeyTest h → IsKeyTest (K p h)
  /-- The pullback preserves the tested integrals. -/
  keyIntegral_eq : ∀ W, 𝔈.IsBoundedLoop W → ∀ p h, IsKeyTest h →
    𝔈'.keyIntegral k' obs' (A W) p h = 𝔈.keyIntegral k obs W (fun _ ↦ True) (K p h)

variable {U : Type*} [MeasurableSpace U] {U' : Type*} [MeasurableSpace U']
  {𝔈₁ : TermExpansion.{u, v, w} V} {k₁ : 𝔈₁.Index → κ} {obs₁ : ∀ i, (𝔈₁.term i).Field → Ω}
  {𝔈₂ : TermExpansion.{u', v', w'} V'} {k₂ : 𝔈₂.Index → κ} {obs₂ : ∀ i, (𝔈₂.term i).Field → Ω}
  {𝔉₁ : TermExpansion U} {l₁ : 𝔉₁.Index → κ'} {o₁ : ∀ i, (𝔉₁.term i).Field → Ω'}
  {𝔉₂ : TermExpansion U'} {l₂ : 𝔉₂.Index → κ'} {o₂ : ∀ i, (𝔉₂.term i).Field → Ω'}
  {A₁ : (∀ i, (𝔈₁.term i).Field → ℂ) → ∀ i, (𝔉₁.term i).Field → ℂ}
  {A₂ : (∀ i, (𝔈₂.term i).Field → ℂ) → ∀ i, (𝔉₂.term i).Field → ℂ}
  {K : (κ' → Prop) → (κ' → Ω' → ℂ) → κ → Ω → ℂ}

/-- **Two expansions with the same law keep it under maps which transport by the same map of
tests** (the step of the induction of [WL] `sec:assembly` for the summed loops). -/
theorem SameKeyLaw.transport (t₁ : 𝔈₁.Transports k₁ obs₁ 𝔉₁ l₁ o₁ A₁ K)
    (t₂ : 𝔈₂.Transports k₂ obs₂ 𝔉₂ l₂ o₂ A₂ K) {W₁ : ∀ i, (𝔈₁.term i).Field → ℂ}
    {W₂ : ∀ i, (𝔈₂.term i).Field → ℂ} (hW₁ : 𝔈₁.IsBoundedLoop W₁) (hW₂ : 𝔈₂.IsBoundedLoop W₂)
    (e : 𝔈₁.SameKeyLaw k₁ obs₁ W₁ 𝔈₂ k₂ obs₂ W₂) :
    𝔉₁.SameKeyLaw l₁ o₁ (A₁ W₁) 𝔉₂ l₂ o₂ (A₂ W₂) :=
  e.of_kernel K t₁.isKeyTest (t₁.keyIntegral_eq W₁ hW₁) (t₂.keyIntegral_eq W₂ hW₂)

/-- The composite pulls a test back through the two maps in reverse order, as for the step
and operation in [WL] `sec:assembly`. -/
theorem Transports.comp {U'' : Type*} [MeasurableSpace U''] {κ'' Ω'' : Type*}
    [MeasurableSpace Ω''] {𝔊 : TermExpansion U''} {m : 𝔊.Index → κ''}
    {o : ∀ i, (𝔊.term i).Field → Ω''}
    {A : (∀ i, (𝔈₁.term i).Field → ℂ) → ∀ i, (𝔉₁.term i).Field → ℂ}
    {B : (∀ i, (𝔉₁.term i).Field → ℂ) → ∀ i, (𝔊.term i).Field → ℂ}
    {K : (κ' → Prop) → (κ' → Ω' → ℂ) → κ → Ω → ℂ}
    {K' : (κ'' → Prop) → (κ'' → Ω'' → ℂ) → κ' → Ω' → ℂ}
    (tA : 𝔈₁.Transports k₁ obs₁ 𝔉₁ l₁ o₁ A K) (tB : 𝔉₁.Transports l₁ o₁ 𝔊 m o B K') :
    𝔈₁.Transports k₁ obs₁ 𝔊 m o (B ∘ A) (fun p h ↦ K (fun _ ↦ True) (K' p h)) where
  isBoundedLoop W hW := tB.isBoundedLoop _ (tA.isBoundedLoop W hW)
  isKeyTest p h hh := tA.isKeyTest _ _ (tB.isKeyTest p h hh)
  keyIntegral_eq W hW p h hh :=
    (tB.keyIntegral_eq _ (tA.isBoundedLoop W hW) p h hh).trans
      (tA.keyIntegral_eq W hW _ _ (tB.isKeyTest p h hh))

open scoped Classical in
omit [MeasurableSpace Ω] in
/-- The restriction to keys in Supplement `prop:ensemble-operation`(ii) can be imposed by
setting the other summands to zero. -/
theorem keyIntegral_eq_finsum (W : ∀ i, (𝔈₁.term i).Field → ℂ) (p : κ → Prop) (h : κ → Ω → ℂ) :
    𝔈₁.keyIntegral k₁ obs₁ W p h =
      ∑ᶠ i, if p (k₁ i) then ∫ y, h (k₁ i) (obs₁ i y) * W i y ∂(𝔈₁.term i).weighted else 0 := by
  exact (finsum_subtype_eq_finsum_cond (f := fun i ↦
    ∫ y, h (k₁ i) (obs₁ i y) * W i y ∂(𝔈₁.term i).weighted) (fun i ↦ p (k₁ i))).trans
    (finsum_congr fun _ ↦ finsum_eq_if)

open scoped Classical in
/-- Identity transport for Supplement `prop:ensemble-operation`(ii). The pullback restricts
the test to the keys satisfying the predicate. -/
theorem Transports.id (𝔈 : TermExpansion.{u, v, w} V) (k : 𝔈.Index → κ)
    (obs : ∀ i, (𝔈.term i).Field → Ω) :
    𝔈.Transports k obs 𝔈 k obs id (fun p h j ω ↦ if p j then h j ω else 0) where
  isBoundedLoop _ hW := hW
  isKeyTest p h hh j := by
    by_cases hj : p j
    · simpa only [ite_eq_left hj] using hh j
    · simp only [ite_eq_right hj]
      exact ⟨measurable_const, 0, fun _ ↦ by simp⟩
  keyIntegral_eq W _ p h _ := by
    rw [keyIntegral_eq_finsum, keyIntegral_eq_finsum]
    refine finsum_congr fun i ↦ ?_
    by_cases hi : p (k i) <;> simp [hi]

/-- A kernel reading the key and the observables transports the law
(Supplement `prop:ensemble-operation`(ii)).
If the integrals of `A W` are those of `W` against functions `Φ p h`, and each `Φ p h` is almost
everywhere a test of the key and the observables, the tests give the map `K`. -/
theorem Transports.of_kernel
    {A : (∀ i, (𝔈₁.term i).Field → ℂ) → ∀ i, (𝔉₁.term i).Field → ℂ}
    (Φ : (κ' → Prop) → (κ' → Ω' → ℂ) → ∀ i, (𝔈₁.term i).Field → ℂ)
    (hA : ∀ W, 𝔈₁.IsBoundedLoop W → 𝔉₁.IsBoundedLoop (A W))
    (hΦ : ∀ W, 𝔈₁.IsBoundedLoop W → ∀ p h, IsKeyTest h →
      𝔉₁.keyIntegral l₁ o₁ (A W) p h = ∑ᶠ i, ∫ y, Φ p h i y * W i y ∂(𝔈₁.term i).weighted)
    (hfac : ∀ p h, IsKeyTest h → ∃ g : κ → Ω → ℂ, IsKeyTest g ∧
      ∀ i, Φ p h i =ᵐ[(𝔈₁.term i).weighted] fun y ↦ g (k₁ i) (obs₁ i y)) :
    ∃ K, 𝔈₁.Transports k₁ obs₁ 𝔉₁ l₁ o₁ A K := by
  choose! K hK heq using hfac
  refine ⟨K, hA, hK, fun W hW p h hh ↦ ?_⟩
  rw [hΦ W hW p h hh, keyIntegral_eq_finsum]
  refine finsum_congr fun i ↦ ?_
  rw [ite_eq_left trivial]
  exact integral_congr_ae ((heq p h hh i).mul (Filter.EventuallyEq.refl _ _))

omit [MeasurableSpace Ω'] in
/-- A test read through a measurable map of the observables is a test. -/
theorem IsKeyTest.comp_obs {Ω₀ : Type*} [MeasurableSpace Ω₀] {h : κ → Ω₀ → ℂ} (hh : IsKeyTest h)
    {f : Ω → Ω₀} (hf : Measurable f) : IsKeyTest fun j ω ↦ h j (f ω) := fun j ↦
  ⟨(hh j).1.comp hf, (hh j).2.imp fun _ hB ω ↦ hB (f ω)⟩

/-- A test of two observables which does not depend on the second is a test of the first. -/
theorem IsKeyTest.exists_eq_fst {Θ : Type*} [MeasurableSpace Θ] [Nonempty Θ]
    {g : κ → Ω × Θ → ℂ} (hg : IsKeyTest g) (h : ∀ j ω a b, g j (ω, a) = g j (ω, b)) :
    ∃ g₀ : κ → Ω → ℂ, IsKeyTest g₀ ∧ g = fun j ω ↦ g₀ j ω.1 :=
  let a := Classical.arbitrary Θ
  ⟨_, hg.comp_obs (f := fun ω ↦ (ω, a)) measurable_prodMk_right,
    funext fun j ↦ funext fun ω ↦ h j ω.1 ω.2 a⟩

/-- Transport of a joint law passes to coarser observables if the pullback of a test which reads
only the coarser ones is again such a test (Supplement `prop:ensemble-operation`(ii)). -/
theorem Transports.exists_comp_obs {Ω₀ Ω₀' : Type*} [MeasurableSpace Ω₀] [MeasurableSpace Ω₀']
    {A : (∀ i, (𝔈₁.term i).Field → ℂ) → ∀ i, (𝔉₁.term i).Field → ℂ}
    (t : 𝔈₁.Transports k₁ obs₁ 𝔉₁ l₁ o₁ A K) (f : Ω → Ω₀) {f' : Ω' → Ω₀'} (hf' : Measurable f')
    (hK : ∀ (p : κ' → Prop) (h : κ' → Ω₀' → ℂ), IsKeyTest h →
      ∃ g : κ → Ω₀ → ℂ, IsKeyTest g ∧ K p (fun j ω ↦ h j (f' ω)) = fun j ω ↦ g j (f ω)) :
    ∃ K₀, 𝔈₁.Transports k₁ (fun i ↦ f ∘ obs₁ i) 𝔉₁ l₁ (fun i ↦ f' ∘ o₁ i) A K₀ := by
  choose! K₀ hK₀ heq using hK
  refine ⟨K₀, t.isBoundedLoop, hK₀, fun W hW p h hh ↦ ?_⟩
  have e := t.keyIntegral_eq W hW p _ (hh.comp_obs hf')
  rw [heq p h hh] at e
  exact e

/-- **Transport term by term** (Supplement `prop:ensemble-operation`(ii)). Let every term of `𝔉₁`
have a parent among the terms of `𝔈₁`. Suppose that, for each predicate on the keys and each test,
the tested integrals of `A W` over the children of any one term `i` sum to the integral of `W i`
against one key test, the same for all `i`. Then `A` transports the joint law. A property `P` of
these key tests holds for the map of tests. -/
theorem Transports.of_parent_with [Finite 𝔉₁.Index]
    {A : (∀ i, (𝔈₁.term i).Field → ℂ) → ∀ i, (𝔉₁.term i).Field → ℂ}
    {P : (κ' → Prop) → (κ' → Ω' → ℂ) → (κ → Ω → ℂ) → Prop}
    (parent : 𝔉₁.Index → 𝔈₁.Index) (hA : ∀ W, 𝔈₁.IsBoundedLoop W → 𝔉₁.IsBoundedLoop (A W))
    (hpull : ∀ (p : κ' → Prop) (h : κ' → Ω' → ℂ), IsKeyTest h →
      ∃ g : κ → Ω → ℂ, IsKeyTest g ∧ P p h g ∧ ∀ W, 𝔈₁.IsBoundedLoop W → ∀ i,
        ∑ᶠ q : {q // parent q = i ∧ p (l₁ q)},
            ∫ y, h (l₁ q.1) (o₁ q.1 y) * A W q.1 y ∂(𝔉₁.term q.1).weighted =
          ∫ x, g (k₁ i) (obs₁ i x) * W i x ∂(𝔈₁.term i).weighted) :
    ∃ K, 𝔈₁.Transports k₁ obs₁ 𝔉₁ l₁ o₁ A K ∧ ∀ p h, IsKeyTest h → P p h (K p h) := by
  classical
  have := Fintype.ofFinite 𝔉₁.Index
  choose! K hK hP heq using hpull
  refine ⟨K, ⟨hA, hK, fun W hW p h hh ↦ ?_⟩, hP⟩
  let c (q : 𝔉₁.Index) : ℂ :=
    if p (l₁ q) then ∫ y, h (l₁ q) (o₁ q y) * A W q y ∂(𝔉₁.term q).weighted else 0
  have hfibre (i : 𝔈₁.Index) : ∑ q, (if parent q = i then c q else 0) =
      ∫ x, K p h (k₁ i) (obs₁ i x) * W i x ∂(𝔈₁.term i).weighted := by
    rw [← heq p h hh W hW i, ← finsum_eq_sum_of_fintype]
    refine Eq.trans (finsum_congr fun q ↦ ?_) (finsum_subtype_eq_finsum_cond
      (f := fun q ↦ ∫ y, h (l₁ q) (o₁ q y) * A W q y ∂(𝔉₁.term q).weighted)
      (fun q ↦ parent q = i ∧ p (l₁ q))).symm
    rw [finsum_eq_if, ite_and]
  calc 𝔉₁.keyIntegral l₁ o₁ (A W) p h
      = ∑ q, c q := by rw [keyIntegral_eq_finsum, finsum_eq_sum_of_fintype]
    _ = ∑ q, ∑ᶠ i, if parent q = i then c q else 0 :=
        Finset.sum_congr rfl fun q _ ↦ by
          rw [finsum_eq_single _ (parent q) fun i hi ↦ ite_eq_right hi.symm, ite_eq_left rfl]
    _ = ∑ᶠ i, ∑ q, if parent q = i then c q else 0 :=
        (finsum_sum_comm _ _ fun q _ ↦ (Set.finite_singleton (parent q)).subset fun i hi ↦ by
          by_contra hne
          exact hi (ite_eq_right fun h ↦ hne h.symm)).symm
    _ = 𝔈₁.keyIntegral k₁ obs₁ W (fun _ ↦ True) (K p h) := by
        rw [keyIntegral_eq_finsum]
        exact finsum_congr fun i ↦ (hfibre i).trans (ite_eq_left trivial).symm

/-- **Transport term by term** (Supplement `prop:ensemble-operation`(ii)). Let every term of `𝔉₁`
have a parent among the terms of `𝔈₁`. Suppose that, for each predicate on the keys and each test,
the tested integrals of `A W` over the children of any one term `i` sum to the integral of `W i`
against one key test, the same for all `i`. Then `A` transports the joint law. -/
theorem Transports.of_parent [Finite 𝔉₁.Index]
    {A : (∀ i, (𝔈₁.term i).Field → ℂ) → ∀ i, (𝔉₁.term i).Field → ℂ}
    (parent : 𝔉₁.Index → 𝔈₁.Index) (hA : ∀ W, 𝔈₁.IsBoundedLoop W → 𝔉₁.IsBoundedLoop (A W))
    (hpull : ∀ (p : κ' → Prop) (h : κ' → Ω' → ℂ), IsKeyTest h →
      ∃ g : κ → Ω → ℂ, IsKeyTest g ∧ ∀ W, 𝔈₁.IsBoundedLoop W → ∀ i,
        ∑ᶠ q : {q // parent q = i ∧ p (l₁ q)},
            ∫ y, h (l₁ q.1) (o₁ q.1 y) * A W q.1 y ∂(𝔉₁.term q.1).weighted =
          ∫ x, g (k₁ i) (obs₁ i x) * W i x ∂(𝔈₁.term i).weighted) :
    ∃ K, 𝔈₁.Transports k₁ obs₁ 𝔉₁ l₁ o₁ A K :=
  have ⟨K, t, _⟩ := Transports.of_parent_with (P := fun _ _ _ ↦ True) parent hA fun p h hh ↦
    (hpull p h hh).imp fun _ hg ↦ ⟨hg.1, trivial, hg.2⟩
  ⟨K, t⟩

/-- **Transport term by term, with a further observable.** As `Transports.of_parent`, where the
observables are pairs. If the key test at the parents does not read the second observable
whenever the test at the children does not, the pullback of a test of the first observable is such
a test. So the law of the first observable is transported too (`Transports.exists_comp_obs`). -/
theorem Transports.of_parent_prod {Θ Θ' : Type*} [MeasurableSpace Θ] [MeasurableSpace Θ']
    [Nonempty Θ] [Finite 𝔉₁.Index] {obs : ∀ i, (𝔈₁.term i).Field → Ω × Θ}
    {o : ∀ i, (𝔉₁.term i).Field → Ω' × Θ'}
    {A : (∀ i, (𝔈₁.term i).Field → ℂ) → ∀ i, (𝔉₁.term i).Field → ℂ}
    (parent : 𝔉₁.Index → 𝔈₁.Index) (hA : ∀ W, 𝔈₁.IsBoundedLoop W → 𝔉₁.IsBoundedLoop (A W))
    (hpull : ∀ (p : κ' → Prop) (h : κ' → Ω' × Θ' → ℂ), IsKeyTest h →
      ∃ g : κ → Ω × Θ → ℂ, IsKeyTest g ∧
        ((∀ j ω a b, h j (ω, a) = h j (ω, b)) → ∀ j ω a b, g j (ω, a) = g j (ω, b)) ∧
        ∀ W, 𝔈₁.IsBoundedLoop W → ∀ i,
          ∑ᶠ q : {q // parent q = i ∧ p (l₁ q)},
              ∫ y, h (l₁ q.1) (o q.1 y) * A W q.1 y ∂(𝔉₁.term q.1).weighted =
            ∫ x, g (k₁ i) (obs i x) * W i x ∂(𝔈₁.term i).weighted) :
    ∃ K, 𝔈₁.Transports k₁ obs 𝔉₁ l₁ o A K ∧
      ∀ (p : κ' → Prop) (h : κ' → Ω' → ℂ), IsKeyTest h → ∃ g : κ → Ω → ℂ, IsKeyTest g ∧
        K p (fun j ω ↦ h j ω.1) = fun j ω ↦ g j ω.1 := by
  obtain ⟨K, t, hK⟩ := Transports.of_parent_with parent hA hpull
  refine ⟨K, t, fun p h hh ↦ ?_⟩
  have h' : IsKeyTest fun j (ω : Ω' × Θ') ↦ h j ω.1 := hh.comp_obs measurable_fst
  exact (t.isKeyTest p _ h').exists_eq_fst (hK p _ h' fun _ _ _ _ ↦ rfl)

end TermExpansion

namespace MarkedDensity

variable {N : ℕ} {C : CubeSystem} {G : GaugeGroup N} [CompactSpace G.carrier] {n m : ℕ}
  {hn : n ≤ C.k} {hm : m ≤ C.k}

/-- The variables tested at a key in Supplement `prop:ensemble-operation`(ii).
Bundle the pending space with its value since `CoreTerm.Pending` can vary by term. -/
abbrev RouteObs (C : CubeSystem) (G : GaugeGroup N) (n : ℕ) :=
  (GField G (C.cellNum n) × GField G C.size) × ScaleForms N C.size × (Σ T : MeasCat.{0}, T)

/-- The block field, background, recorded outer fields and pending value of a term
(Core `thm:r-operation`(v)). This reads the pending data actually stored in the state. -/
def routeObs (s : MarkedDensity C G n hn) (i : s.density.Index)
    (x : (s.density.term i).Field) : RouteObs C G n :=
  ((s.density.term i).blockBackground x, (s.density.term i).fluct x,
    ⟨MeasCat.of (s.density.term i).Pending, (s.density.term i).pending x⟩)

omit [CompactSpace G.carrier] in
/-- The joint observation in Supplement `prop:ensemble-operation`(ii) is measurable. -/
theorem measurable_routeObs (s : MarkedDensity C G n hn) (i : s.density.Index) :
    Measurable (s.routeObs i) := by
  have h (T : MeasCat.{0}) : Measurable (Sigma.mk (β := MeasCat.carrier) T) :=
    Measurable.of_le_map (iInf_le (fun S : MeasCat.{0} ↦
      S.str.map (Sigma.mk (β := MeasCat.carrier) S)) T)
  exact (s.density.term i).measurable_blockBackground.prodMk
    ((s.density.term i).measurable_fluct.prodMk
      ((h (MeasCat.of (s.density.term i).Pending)).comp (s.density.term i).measurable_pending))

/-- Equality of loop laws against all bounded measurable tests of the four coordinates
in Supplement `prop:ensemble-operation`(ii), with labels and marks as keys. -/
def SameRouteLaw (s : MarkedDensity C G n hn) (W : ∀ i, (s.density.term i).Field → ℂ)
    (t : MarkedDensity C G n hn) (W' : ∀ i, (t.density.term i).Field → ℂ) : Prop :=
  s.density.toDensityExpansion.toTermExpansion.SameKeyLaw s.key s.routeObs W
    t.density.toDensityExpansion.toTermExpansion t.key t.routeObs W'

/-- Pullbacks of tests of all four coordinates in Supplement `prop:ensemble-operation`(ii). -/
abbrev TestMap (C : CubeSystem) (G : GaugeGroup N) (hn : n ≤ C.k) (hm : m ≤ C.k) :=
  ((Label C m × (C.HistorySlot m hm → Density.HistoryMark)) → Prop) →
    ((Label C m × (C.HistorySlot m hm → Density.HistoryMark)) →
      RouteObs C G m → ℂ) →
    (Label C n × (C.HistorySlot n hn → Density.HistoryMark)) →
      RouteObs C G n → ℂ

/-- Transport of the full observation at each key (Supplement `prop:ensemble-operation`(ii)). -/
def Transports (s : MarkedDensity C G n hn) (t : MarkedDensity C G m hm)
    (A : (∀ i, (s.density.term i).Field → ℂ) → ∀ i, (t.density.term i).Field → ℂ)
    (K : TestMap C G hn hm) : Prop :=
  s.density.toDensityExpansion.toTermExpansion.Transports s.key
    s.routeObs t.density.toDensityExpansion.toTermExpansion t.key t.routeObs A K

/-! ### A further reading of each term -/

section With

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The variables of `routeObs` with a further reading `A` of each term, such as the pending
variables of its relic regions ([WL] `sec:old-regions`). -/
def routeObsWith (s : MarkedDensity C G n hn) (A : ∀ i, (s.density.term i).Field → Ω)
    (i : s.density.Index) (x : (s.density.term i).Field) : RouteObs C G n × Ω :=
  (s.routeObs i x, A i x)

/-- Equality of the laws of two loops of one density against the tests of `routeObsWith`
(Supplement `prop:ensemble-operation`(ii)), with labels and marks as keys. -/
def SameRouteLawWith (s : MarkedDensity C G n hn) (A : ∀ i, (s.density.term i).Field → Ω)
    (W W' : ∀ i, (s.density.term i).Field → ℂ) : Prop :=
  s.density.toDensityExpansion.toTermExpansion.SameKeyLaw s.key (s.routeObsWith A) W
    s.density.toDensityExpansion.toTermExpansion s.key (s.routeObsWith A) W'

omit [CompactSpace G.carrier] in
/-- Forgetting the further reading gives the law of Supplement `prop:ensemble-operation`(ii) for
the variables of `routeObs`. -/
theorem SameRouteLawWith.sameRouteLaw {s : MarkedDensity C G n hn}
    {A : ∀ i, (s.density.term i).Field → Ω} {W W' : ∀ i, (s.density.term i).Field → ℂ}
    (h : s.SameRouteLawWith A W W') : s.SameRouteLaw W s W' :=
  TermExpansion.SameKeyLaw.comp_obs Prod.fst measurable_fst h

end With

end MarkedDensity

end CoreLean.WilsonLoop
