module

public import CoreLean.GridFam
public import Mathlib.Algebra.Group.ForwardDiff
public import Mathlib.Algebra.Lie.Semisimple.Basic
public import Mathlib.Algebra.Lie.TraceForm
public import Mathlib.Analysis.CStarAlgebra.Unitary.Connected
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.InnerProductSpace.NormDet
public import Mathlib.GroupTheory.GroupAction.Blocks
public import Mathlib.GroupTheory.SemidirectProduct
public import Mathlib.MeasureTheory.Measure.Complex
public import Mathlib.MeasureTheory.Measure.Haar.MulEquivHaarChar
public import Mathlib.MeasureTheory.Measure.Tilted
public import Mathlib.MeasureTheory.VectorMeasure.WithDensity

@[expose] public section

/-! # `eq:walk-locality` for families with a parameter

The families of `lem:unit-inverse-walks`(iv), of `lem:unit-second-entry`(iii), and the integrands of
`lem:square-root-walks` and `lem:logarithm-walks` depend on a number `x` (or `s`, `t`), with walks which do not. For
the integrals over the number, the bijection of the indices of `eq:walk-locality` has to be one for all the values
(`FamTransportP`); a family which does not depend on the number gives one (`FamTransport.toP`), and one value of the
number gives a `FamTransport` (`FamTransportP.at`). The bijections built by the combinators of the walk calculus from
those of their arguments do not see the terms, so the combinators hold with the parameter: reindexing, union,
compositions with transported operators depending on the parameter, equal terms, negation, products, chains, smaller
local domains (`FamTransportP.equiv`, `.sumElim`, `.comp_left`, `.comp_right`, `.congr`, `.neg`, `.product`, `.chains`,
`.mono_dom`).
* `FamTransportP`, `FamTransportP.at`, `FamTransport.toP`, `FamTransportP.equiv`, `FamTransportP.sumElim`,
  `FamTransportP.comp_left`, `FamTransportP.comp_right`, `FamTransportP.congr`, `FamTransportP.neg`,
  `FamTransportP.product`, `FamTransportP.chains`, `FamTransportP.mono_dom`. -/

noncomputable section

namespace CoreLean
namespace GridMaps

open Lattices WalkFamilies WalkBridge PartitionUnity WalkLocal

variable {N n : ℕ} {T T' : SeqDom} {hM : 12 ≤ T.L ^ T.mM} {hR : 12 * T.L ≤ T.R} {hM' : 12 ≤ T'.L ^ T'.mM}
  {hR' : 12 * T'.L ≤ T'.R} {X : Set (Site (SequenceAverages.N0 T))}
  {ΩD : Set (Tor (ellT T.L T.mT))} {ΩD' : Set (Tor (ellT T'.L T'.mT))} {RW : ℕ}
  {hD : GridDirichlet T hM hR ΩD} {hD' : GridDirichlet T' hM' hR' ΩD'}

/-- **`eq:walk-locality` for two families with a parameter**, with one bijection of the indices for all the values of
the parameter. -/
def FamTransportP (τ : GridMap T T' n X) (hk : T'.k = T.k) {E₁ E₂ E₁' E₂' : Type*} [NormedAddCommGroup E₁]
    [NormedSpace ℂ E₁] [NormedAddCommGroup E₂] [NormedSpace ℂ E₂] [NormedAddCommGroup E₁'] [NormedSpace ℂ E₁']
    [NormedAddCommGroup E₂'] [NormedSpace ℂ E₂'] (T₁ : E₁ → E₁') (T₂ : E₂ → E₂')
    (𝔔 : DomFamily (S := T) (hM := hM) (hR := hR) (N := N)) (supp : RWalk hD RW → Set (Site (SequenceAverages.N0 T)))
    (supp' : RWalk hD' RW → Set (Site (SequenceAverages.N0 T'))) {P : Type*} {I I' : Type*} (ω : I → RWalk hD RW)
    (K : P → I → Quad T N → E₁ →L[ℂ] E₂) (ω' : I' → RWalk hD' RW) (K' : P → I' → Quad T' N → E₁' →L[ℂ] E₂') :
    Prop :=
  ∃ e : {ι : I // supp (ω ι) ⊆ X} ≃ {ι' : I' // supp' (ω' ι') ⊆ τ.map '' X},
    ∀ ι, WalkImage τ hk (ω ι.1) (ω' (e ι).1) ∧
      ∀ (p : P) (Φ : Quad T N) (Φ' : Quad T' N), WalkFamilies.Admissible hD RW 𝔔 (ω ι.1).X Φ →
        τ.QuadCorr (ω ι.1).X Φ Φ' → ∀ f, K' p (e ι).1 Φ' (T₁ f) = T₂ (K p ι.1 Φ f)

section Combinators

variable {τ : GridMap T T' n X} {hk : T'.k = T.k} {E₁ E₂ E₃ E₁' E₂' E₃' : Type*} [NormedAddCommGroup E₁]
  [NormedSpace ℂ E₁] [NormedAddCommGroup E₂] [NormedSpace ℂ E₂] [NormedAddCommGroup E₃] [NormedSpace ℂ E₃]
  [NormedAddCommGroup E₁'] [NormedSpace ℂ E₁'] [NormedAddCommGroup E₂'] [NormedSpace ℂ E₂'] [NormedAddCommGroup E₃']
  [NormedSpace ℂ E₃'] {T₁ : E₁ → E₁'} {T₂ : E₂ → E₂'} {T₃ : E₃ → E₃'}
  {𝔔 : DomFamily (S := T) (hM := hM) (hR := hR) (N := N)}
  {supp : RWalk hD RW → Set (Site (SequenceAverages.N0 T))} {supp' : RWalk hD' RW → Set (Site (SequenceAverages.N0 T'))}
  {P : Type*}

/-- **One value of the parameter.** -/
theorem FamTransportP.at {I I' : Type*} {ω : I → RWalk hD RW} {K : P → I → Quad T N → E₁ →L[ℂ] E₂}
    {ω' : I' → RWalk hD' RW} {K' : P → I' → Quad T' N → E₁' →L[ℂ] E₂'}
    (h : FamTransportP τ hk T₁ T₂ 𝔔 supp supp' ω K ω' K') (p : P) :
    FamTransport τ hk T₁ T₂ 𝔔 supp supp' ω (K p) ω' (K' p) := by
  obtain ⟨e, he⟩ := h
  exact ⟨e, fun ι => ⟨(he ι).1, fun Φ Φ' hΦ hE f => (he ι).2 p Φ Φ' hΦ hE f⟩⟩

/-- **A family which does not depend on the parameter.** -/
theorem FamTransport.toP {I I' : Type*} {ω : I → RWalk hD RW} {K : I → Quad T N → E₁ →L[ℂ] E₂}
    {ω' : I' → RWalk hD' RW} {K' : I' → Quad T' N → E₁' →L[ℂ] E₂'}
    (h : FamTransport τ hk T₁ T₂ 𝔔 supp supp' ω K ω' K') :
    FamTransportP (P := P) τ hk T₁ T₂ 𝔔 supp supp' ω (fun _ => K) ω' (fun _ => K') := by
  obtain ⟨e, he⟩ := h
  exact ⟨e, fun ι => ⟨(he ι).1, fun _ Φ Φ' hΦ hE f => (he ι).2 Φ Φ' hΦ hE f⟩⟩

/-- **Reindexing** by equivalences of the two index sets. -/
theorem FamTransportP.equiv {I I' J J' : Type*} {ω : I → RWalk hD RW} {K : P → I → Quad T N → E₁ →L[ℂ] E₂}
    {ω' : I' → RWalk hD' RW} {K' : P → I' → Quad T' N → E₁' →L[ℂ] E₂'}
    (h : FamTransportP τ hk T₁ T₂ 𝔔 supp supp' ω K ω' K') (eJ : J ≃ I) (eJ' : J' ≃ I') :
    FamTransportP τ hk T₁ T₂ 𝔔 supp supp' (ω ∘ eJ) (fun p j => K p (eJ j)) (ω' ∘ eJ') (fun p j => K' p (eJ' j)) := by
  obtain ⟨e, he⟩ := h
  let a : {j : J // supp ((ω ∘ eJ) j) ⊆ X} ≃ {ι : I // supp (ω ι) ⊆ X} :=
    eJ.subtypeEquiv fun _ => Iff.rfl
  let a' : {j : J' // supp' ((ω' ∘ eJ') j) ⊆ τ.map '' X} ≃ {ι : I' // supp' (ω' ι) ⊆ τ.map '' X} :=
    eJ'.subtypeEquiv fun _ => Iff.rfl
  refine ⟨(a.trans e).trans a'.symm, fun j => ?_⟩
  have hj := he (a j)
  have hb : eJ' (((a.trans e).trans a'.symm) j).1 = (e (a j)).1 := by
    show eJ' (a'.symm (e (a j))).1 = (e (a j)).1
    have := congrArg Subtype.val (a'.apply_symm_apply (e (a j)))
    exact this
  simp only [Function.comp_apply]
  rw [hb]
  exact hj

/-- **The disjoint union** of two families. -/
theorem FamTransportP.sumElim {I I' J J' : Type*} {ω : I → RWalk hD RW} {K : P → I → Quad T N → E₁ →L[ℂ] E₂}
    {ω' : I' → RWalk hD' RW} {K' : P → I' → Quad T' N → E₁' →L[ℂ] E₂'} {ν : J → RWalk hD RW}
    {L : P → J → Quad T N → E₁ →L[ℂ] E₂} {ν' : J' → RWalk hD' RW} {L' : P → J' → Quad T' N → E₁' →L[ℂ] E₂'}
    (h : FamTransportP τ hk T₁ T₂ 𝔔 supp supp' ω K ω' K')
    (h₂ : FamTransportP τ hk T₁ T₂ 𝔔 supp supp' ν L ν' L') :
    FamTransportP τ hk T₁ T₂ 𝔔 supp supp' (Sum.elim ω ν) (fun p => Sum.elim (K p) (L p)) (Sum.elim ω' ν')
      (fun p => Sum.elim (K' p) (L' p)) := by
  obtain ⟨e, he⟩ := h
  obtain ⟨e₂, he₂⟩ := h₂
  let s : {ι : I ⊕ J // supp (Sum.elim ω ν ι) ⊆ X} ≃ {ι : I // supp (ω ι) ⊆ X} ⊕ {ι : J // supp (ν ι) ⊆ X} :=
    Equiv.subtypeSum.trans (Equiv.sumCongr (Equiv.refl _) (Equiv.refl _))
  let s' : {ι : I' ⊕ J' // supp' (Sum.elim ω' ν' ι) ⊆ τ.map '' X} ≃
      {ι : I' // supp' (ω' ι) ⊆ τ.map '' X} ⊕ {ι : J' // supp' (ν' ι) ⊆ τ.map '' X} :=
    Equiv.subtypeSum.trans (Equiv.sumCongr (Equiv.refl _) (Equiv.refl _))
  refine ⟨(s.trans (Equiv.sumCongr e e₂)).trans s'.symm, fun ι => ?_⟩
  obtain ⟨ι, hι⟩ := ι
  rcases ι with i | j
  · have hs : (((s.trans (Equiv.sumCongr e e₂)).trans s'.symm) ⟨Sum.inl i, hι⟩).1 = Sum.inl (e ⟨i, hι⟩).1 := rfl
    rw [hs]
    exact he ⟨i, hι⟩
  · have hs : (((s.trans (Equiv.sumCongr e e₂)).trans s'.symm) ⟨Sum.inr j, hι⟩).1 = Sum.inr (e₂ ⟨j, hι⟩).1 := rfl
    rw [hs]
    exact he₂ ⟨j, hι⟩

/-- **Composition on the left** with operators depending on the parameter which correspond under the transports. -/
theorem FamTransportP.comp_left {I I' : Type*} {ω : I → RWalk hD RW} {K : P → I → Quad T N → E₁ →L[ℂ] E₂}
    {ω' : I' → RWalk hD' RW} {K' : P → I' → Quad T' N → E₁' →L[ℂ] E₂'}
    (h : FamTransportP τ hk T₁ T₂ 𝔔 supp supp' ω K ω' K') (M : P → E₂ →L[ℂ] E₃) (M' : P → E₂' →L[ℂ] E₃')
    (hMM : ∀ p g, M' p (T₂ g) = T₃ (M p g)) :
    FamTransportP τ hk T₁ T₃ 𝔔 supp supp' ω (fun p ι Φ => (M p).comp (K p ι Φ)) ω'
      (fun p ι Φ => (M' p).comp (K' p ι Φ)) := by
  obtain ⟨e, he⟩ := h
  refine ⟨e, fun ι => ⟨(he ι).1, fun p Φ Φ' hΦ hE f => ?_⟩⟩
  simp only [ContinuousLinearMap.comp_apply]
  rw [(he ι).2 p Φ Φ' hΦ hE f, hMM]

/-- **Composition on the right** with operators depending on the parameter which correspond under the transports. -/
theorem FamTransportP.comp_right {I I' : Type*} {ω : I → RWalk hD RW} {K : P → I → Quad T N → E₂ →L[ℂ] E₃}
    {ω' : I' → RWalk hD' RW} {K' : P → I' → Quad T' N → E₂' →L[ℂ] E₃'}
    (h : FamTransportP τ hk T₂ T₃ 𝔔 supp supp' ω K ω' K') (M : P → E₁ →L[ℂ] E₂) (M' : P → E₁' →L[ℂ] E₂')
    (hMM : ∀ p g, M' p (T₁ g) = T₂ (M p g)) :
    FamTransportP τ hk T₁ T₃ 𝔔 supp supp' ω (fun p ι Φ => (K p ι Φ).comp (M p)) ω'
      (fun p ι Φ => (K' p ι Φ).comp (M' p)) := by
  obtain ⟨e, he⟩ := h
  refine ⟨e, fun ι => ⟨(he ι).1, fun p Φ Φ' hΦ hE f => ?_⟩⟩
  simp only [ContinuousLinearMap.comp_apply]
  rw [hMM, (he ι).2 p Φ Φ' hΦ hE (M p f)]

/-- **Equal terms.** -/
theorem FamTransportP.congr {I I' : Type*} {ω : I → RWalk hD RW} {K K₂ : P → I → Quad T N → E₁ →L[ℂ] E₂}
    {ω' : I' → RWalk hD' RW} {K' K₂' : P → I' → Quad T' N → E₁' →L[ℂ] E₂'}
    (h : FamTransportP τ hk T₁ T₂ 𝔔 supp supp' ω K ω' K') (hK : ∀ p ι Φ, K₂ p ι Φ = K p ι Φ)
    (hK' : ∀ p ι Φ, K₂' p ι Φ = K' p ι Φ) : FamTransportP τ hk T₁ T₂ 𝔔 supp supp' ω K₂ ω' K₂' := by
  obtain ⟨e, he⟩ := h
  exact ⟨e, fun ι => ⟨(he ι).1, fun p Φ Φ' hΦ hE f => by rw [hK, hK']; exact (he ι).2 p Φ Φ' hΦ hE f⟩⟩

/-- **Negation.** -/
theorem FamTransportP.neg {I I' : Type*} {ω : I → RWalk hD RW} {K : P → I → Quad T N → E₁ →L[ℂ] E₂}
    {ω' : I' → RWalk hD' RW} {K' : P → I' → Quad T' N → E₁' →L[ℂ] E₂'} (hT₂ : ∀ g, T₂ (-g) = -T₂ g)
    (h : FamTransportP τ hk T₁ T₂ 𝔔 supp supp' ω K ω' K') :
    FamTransportP τ hk T₁ T₂ 𝔔 supp supp' ω (fun p ι Φ => -(K p ι Φ)) ω' (fun p ι Φ => -(K' p ι Φ)) := by
  obtain ⟨e, he⟩ := h
  refine ⟨e, fun ι => ⟨(he ι).1, fun p Φ Φ' hΦ hE f => ?_⟩⟩
  simp only [ContinuousLinearMap.neg_apply]
  rw [(he ι).2 p Φ Φ' hΦ hE f, hT₂]

/-- **Smaller local domains.** -/
theorem FamTransportP.mono_dom {𝔔₀ : DomFamily (S := T) (hM := hM) (hR := hR) (N := N)}
    (h𝔔 : ∀ q r, 𝔔₀ q r ⊆ 𝔔 q r) {I I' : Type*} {ω : I → RWalk hD RW} {K : P → I → Quad T N → E₁ →L[ℂ] E₂}
    {ω' : I' → RWalk hD' RW} {K' : P → I' → Quad T' N → E₁' →L[ℂ] E₂'}
    (h : FamTransportP τ hk T₁ T₂ 𝔔 (fun w => w.X) (fun w => w.X) ω K ω' K') :
    FamTransportP τ hk T₁ T₂ 𝔔₀ (fun w => w.X) (fun w => w.X) ω K ω' K' := by
  obtain ⟨e, he⟩ := h
  exact ⟨e, fun ι => ⟨(he ι).1, fun p Φ Φ' hΦ hE f =>
    (he ι).2 p Φ Φ' (fun q r hq hr hX => h𝔔 q r (hΦ q r hq hr hX)) hE f⟩⟩

/-- **The product of two families** (`lem:walk-expansion-product`(i)), with the parameter. -/
theorem FamTransportP.product {I I' J J' : Type*} {ω : I → RWalk hD RW} {K : P → I → Quad T N → E₂ →L[ℂ] E₃}
    {ω₁ : I' → RWalk hD' RW} {K₁ : P → I' → Quad T' N → E₂' →L[ℂ] E₃'} {ν : J → RWalk hD RW}
    {L : P → J → Quad T N → E₁ →L[ℂ] E₂} {ν₁ : J' → RWalk hD' RW} {L₁ : P → J' → Quad T' N → E₁' →L[ℂ] E₂'}
    (h : FamTransportP τ hk T₂ T₃ 𝔔 supp supp' ω K ω₁ K₁) (h' : FamTransportP τ hk T₁ T₂ 𝔔 supp supp' ν L ν₁ L₁)
    (W : {q : I × J // (ω q.1).Linked (ν q.2)} → RWalk hD RW)
    (hW : ∀ q, (W q).cubes = (ω q.1.1).cubes ++ (ν q.1.2).cubes)
    (W₁ : {q : I' × J' // (ω₁ q.1).Linked (ν₁ q.2)} → RWalk hD' RW)
    (hW₁ : ∀ q, (W₁ q).cubes = (ω₁ q.1.1).cubes ++ (ν₁ q.1.2).cubes)
    (hsupp : ∀ q, supp (W q) = supp (ω q.1.1) ∪ supp (ν q.1.2))
    (hsupp' : ∀ q, supp' (W₁ q) = supp' (ω₁ q.1.1) ∪ supp' (ν₁ q.1.2))
    (hXω : ∀ ι, supp (ω ι) ⊆ X → (ω ι).X ⊆ X) (hXν : ∀ κ, supp (ν κ) ⊆ X → (ν κ).X ⊆ X)
    (hlink : ∀ ι κ ι' κ', supp (ω ι) ⊆ X → supp (ν κ) ⊆ X → supp' (ω₁ ι') ⊆ τ.map '' X →
      supp' (ν₁ κ') ⊆ τ.map '' X → WalkImage τ hk (ω ι) (ω₁ ι') →
      WalkImage τ hk (ν κ) (ν₁ κ') → ((ω ι).Linked (ν κ) ↔ (ω₁ ι').Linked (ν₁ κ'))) :
    FamTransportP τ hk T₁ T₃ 𝔔 supp supp' W (fun p q Φ => (K p q.1.1 Φ).comp (L p q.1.2 Φ)) W₁
      (fun p q Φ => (K₁ p q.1.1 Φ).comp (L₁ p q.1.2 Φ)) := by
  obtain ⟨e, he⟩ := h
  obtain ⟨e', he'⟩ := h'
  have himg : ∀ ι', WalkImage τ hk (ω (e.symm ι').1) (ω₁ ι'.1) := fun ι' => by
    have := (he (e.symm ι')).1
    rwa [e.apply_symm_apply] at this
  have himg' : ∀ κ', WalkImage τ hk (ν (e'.symm κ').1) (ν₁ κ'.1) := fun κ' => by
    have := (he' (e'.symm κ')).1
    rwa [e'.apply_symm_apply] at this
  have hs₁ : ∀ q : {q : {q : I × J // (ω q.1).Linked (ν q.2)} // supp (W q) ⊆ X}, supp (ω q.1.1.1) ⊆ X :=
    fun q => (hsupp q.1 ▸ q.2 : supp (ω q.1.1.1) ∪ supp (ν q.1.1.2) ⊆ X).trans' (Set.subset_union_left)
  have hs₂ : ∀ q : {q : {q : I × J // (ω q.1).Linked (ν q.2)} // supp (W q) ⊆ X}, supp (ν q.1.1.2) ⊆ X :=
    fun q => (hsupp q.1 ▸ q.2 : supp (ω q.1.1.1) ∪ supp (ν q.1.1.2) ⊆ X).trans' (Set.subset_union_right)
  have hs₁' : ∀ q : {q : {q : I' × J' // (ω₁ q.1).Linked (ν₁ q.2)} // supp' (W₁ q) ⊆ τ.map '' X},
      supp' (ω₁ q.1.1.1) ⊆ τ.map '' X := fun q =>
    (hsupp' q.1 ▸ q.2 : supp' (ω₁ q.1.1.1) ∪ supp' (ν₁ q.1.1.2) ⊆ τ.map '' X).trans' (Set.subset_union_left)
  have hs₂' : ∀ q : {q : {q : I' × J' // (ω₁ q.1).Linked (ν₁ q.2)} // supp' (W₁ q) ⊆ τ.map '' X},
      supp' (ν₁ q.1.1.2) ⊆ τ.map '' X := fun q =>
    (hsupp' q.1 ▸ q.2 : supp' (ω₁ q.1.1.1) ∪ supp' (ν₁ q.1.1.2) ⊆ τ.map '' X).trans' (Set.subset_union_right)
  let fwd : {q : {q : I × J // (ω q.1).Linked (ν q.2)} // supp (W q) ⊆ X} →
      {q : {q : I' × J' // (ω₁ q.1).Linked (ν₁ q.2)} // supp' (W₁ q) ⊆ τ.map '' X} := fun q =>
    ⟨⟨((e ⟨q.1.1.1, hs₁ q⟩).1, (e' ⟨q.1.1.2, hs₂ q⟩).1),
      (hlink _ _ _ _ (hs₁ q) (hs₂ q) (e ⟨q.1.1.1, hs₁ q⟩).2 (e' ⟨q.1.1.2, hs₂ q⟩).2 (he ⟨q.1.1.1, hs₁ q⟩).1
        (he' ⟨q.1.1.2, hs₂ q⟩).1).1 q.1.2⟩,
      by rw [hsupp']; exact Set.union_subset (e ⟨q.1.1.1, hs₁ q⟩).2 (e' ⟨q.1.1.2, hs₂ q⟩).2⟩
  let bwd : {q : {q : I' × J' // (ω₁ q.1).Linked (ν₁ q.2)} // supp' (W₁ q) ⊆ τ.map '' X} →
      {q : {q : I × J // (ω q.1).Linked (ν q.2)} // supp (W q) ⊆ X} := fun q =>
    ⟨⟨((e.symm ⟨q.1.1.1, hs₁' q⟩).1, (e'.symm ⟨q.1.1.2, hs₂' q⟩).1),
      (hlink _ _ _ _ (e.symm ⟨q.1.1.1, hs₁' q⟩).2 (e'.symm ⟨q.1.1.2, hs₂' q⟩).2 (hs₁' q) (hs₂' q)
        (himg ⟨q.1.1.1, hs₁' q⟩) (himg' ⟨q.1.1.2, hs₂' q⟩)).2 q.1.2⟩,
      by rw [hsupp]; exact Set.union_subset (e.symm ⟨q.1.1.1, hs₁' q⟩).2 (e'.symm ⟨q.1.1.2, hs₂' q⟩).2⟩
  have hfb : ∀ q, bwd (fwd q) = q := fun q => by
    apply Subtype.ext; apply Subtype.ext
    show ((e.symm (e ⟨q.1.1.1, hs₁ q⟩)).1, (e'.symm (e' ⟨q.1.1.2, hs₂ q⟩)).1) = q.1.1
    rw [e.symm_apply_apply, e'.symm_apply_apply]
  have hbf : ∀ q, fwd (bwd q) = q := fun q => by
    apply Subtype.ext; apply Subtype.ext
    show ((e (e.symm ⟨q.1.1.1, hs₁' q⟩)).1, (e' (e'.symm ⟨q.1.1.2, hs₂' q⟩)).1) = q.1.1
    rw [e.apply_symm_apply, e'.apply_symm_apply]
  refine ⟨⟨fwd, bwd, hfb, hbf⟩, fun q => ⟨?_, fun p Φ Φ' hΦ hE f => ?_⟩⟩
  · show (W₁ (fwd q).1).cubes = _
    rw [hW₁, hW q.1, List.map_append, (he ⟨q.1.1.1, hs₁ q⟩).1, (he' ⟨q.1.1.2, hs₂ q⟩).1]
  · have hXW := RWalk.X_of_append (hW q.1)
    have hX1 : (ω q.1.1.1).X ⊆ X := hXω _ (hs₁ q)
    have hX2 : (ν q.1.1.2).X ⊆ X := hXν _ (hs₂ q)
    have hsub1 : (ω q.1.1.1).X ⊆ (W q.1).X := hXW ▸ Set.subset_union_left
    have hsub2 : (ν q.1.1.2).X ⊆ (W q.1).X := hXW ▸ Set.subset_union_right
    have hE1 : τ.QuadCorr (ω q.1.1.1).X Φ Φ' :=
      hE.mono hsub1 hX1
    have hE2 : τ.QuadCorr (ν q.1.1.2).X Φ Φ' :=
      hE.mono hsub2 hX2
    show (K₁ p (e ⟨q.1.1.1, hs₁ q⟩).1 Φ') ((L₁ p (e' ⟨q.1.1.2, hs₂ q⟩).1 Φ') (T₁ f)) =
      T₃ ((K p q.1.1.1 Φ) ((L p q.1.1.2 Φ) f))
    rw [(he' ⟨q.1.1.2, hs₂ q⟩).2 p Φ Φ' (hΦ.mono hsub2) hE2 f,
      (he ⟨q.1.1.1, hs₁ q⟩).2 p Φ Φ' (hΦ.mono hsub1) hE1]

end Combinators

section Chains

variable {τ : GridMap T T' n X} {hk : T'.k = T.k}
  {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup E'] [NormedSpace ℂ E']
  {Tt : E → E'} {𝔔 : DomFamily (S := T) (hM := hM) (hR := hR) (N := N)}
  {supp : RWalk hD RW → Set (Site (SequenceAverages.N0 T))} {supp' : RWalk hD' RW → Set (Site (SequenceAverages.N0 T'))}
  {P : Type*}

/-- **The chains of a family** (`lem:walk-expansion-product`(ii)), with the parameter. -/
theorem FamTransportP.chains {I I' : Type*} {ω : I → RWalk hD RW} {R : P → I → Quad T N → E →L[ℂ] E}
    {ω₁ : I' → RWalk hD' RW} {R₁ : P → I' → Quad T' N → E' →L[ℂ] E'}
    (h : FamTransportP τ hk Tt Tt 𝔔 supp supp' ω R ω₁ R₁)
    (W : {l : List I // l ≠ [] ∧ l.IsChain fun ι ι' => (ω ι).Linked (ω ι')} → RWalk hD RW)
    (hW : ∀ j, (W j).cubes = (j.1.map fun ι => (ω ι).cubes).flatten)
    (W₁ : {l : List I' // l ≠ [] ∧ l.IsChain fun ι ι' => (ω₁ ι).Linked (ω₁ ι')} → RWalk hD' RW)
    (hW₁ : ∀ j, (W₁ j).cubes = (j.1.map fun ι => (ω₁ ι).cubes).flatten)
    (hsupp : ∀ j, supp (W j) = {x | ∃ ι ∈ j.1, x ∈ supp (ω ι)})
    (hsupp' : ∀ j, supp' (W₁ j) = {x | ∃ ι ∈ j.1, x ∈ supp' (ω₁ ι)})
    (hXω : ∀ ι, supp (ω ι) ⊆ X → (ω ι).X ⊆ X)
    (hlink : ∀ ι κ ι' κ', supp (ω ι) ⊆ X → supp (ω κ) ⊆ X → supp' (ω₁ ι') ⊆ τ.map '' X →
      supp' (ω₁ κ') ⊆ τ.map '' X → WalkImage τ hk (ω ι) (ω₁ ι') →
      WalkImage τ hk (ω κ) (ω₁ κ') → ((ω ι).Linked (ω κ) ↔ (ω₁ ι').Linked (ω₁ κ'))) :
    FamTransportP τ hk Tt Tt 𝔔 supp supp' W
      (fun p j Φ => j.1.foldr (fun ι A => (R p ι Φ).comp A) (ContinuousLinearMap.id ℂ E)) W₁
      (fun p j Φ => j.1.foldr (fun ι A => (R₁ p ι Φ).comp A) (ContinuousLinearMap.id ℂ E')) := by
  obtain ⟨e, he⟩ := h
  have himg : ∀ ι', WalkImage τ hk (ω (e.symm ι').1) (ω₁ ι'.1) := fun ι' => by
    have := (he (e.symm ι')).1
    rwa [e.apply_symm_apply] at this
  have hmem : ∀ j : {j : {l : List I // l ≠ [] ∧ l.IsChain fun ι ι' => (ω ι).Linked (ω ι')} // supp (W j) ⊆ X},
      ∀ ι ∈ j.1.1, supp (ω ι) ⊆ X := fun j ι hι x hx => j.2 (by rw [hsupp]; exact ⟨ι, hι, hx⟩)
  have hmem' : ∀ j : {j : {l : List I' // l ≠ [] ∧ l.IsChain fun ι ι' => (ω₁ ι).Linked (ω₁ ι')} //
      supp' (W₁ j) ⊆ τ.map '' X}, ∀ ι ∈ j.1.1, supp' (ω₁ ι) ⊆ τ.map '' X :=
    fun j ι hι x hx => j.2 (by rw [hsupp']; exact ⟨ι, hι, hx⟩)
  let fe : ∀ ι, supp (ω ι) ⊆ X → I' := fun ι hι => (e ⟨ι, hι⟩).1
  let fs : ∀ ι', supp' (ω₁ ι') ⊆ τ.map '' X → I := fun ι' hι' => (e.symm ⟨ι', hι'⟩).1
  let fwd : {j : {l : List I // l ≠ [] ∧ l.IsChain fun ι ι' => (ω ι).Linked (ω ι')} // supp (W j) ⊆ X} →
      {j : {l : List I' // l ≠ [] ∧ l.IsChain fun ι ι' => (ω₁ ι).Linked (ω₁ ι')} // supp' (W₁ j) ⊆ τ.map '' X} :=
    fun j => ⟨⟨j.1.1.pmap fe (hmem j), by
      rw [Ne, List.pmap_eq_nil_iff]; exact j.1.2.1,
      isChain_pmap fe (fun a b ha hb hab => (hlink a b _ _ ha hb (e ⟨a, ha⟩).2 (e ⟨b, hb⟩).2 (he ⟨a, ha⟩).1
        (he ⟨b, hb⟩).1).1 hab) _ _ j.1.2.2⟩,
      by
        rw [hsupp']
        rintro x ⟨ι', hι', hx⟩
        obtain ⟨ι, hι, rfl⟩ := List.mem_pmap.1 hι'
        exact (e ⟨ι, hmem j ι hι⟩).2 hx⟩
  let bwd : {j : {l : List I' // l ≠ [] ∧ l.IsChain fun ι ι' => (ω₁ ι).Linked (ω₁ ι')} // supp' (W₁ j) ⊆ τ.map '' X} →
      {j : {l : List I // l ≠ [] ∧ l.IsChain fun ι ι' => (ω ι).Linked (ω ι')} // supp (W j) ⊆ X} :=
    fun j => ⟨⟨j.1.1.pmap fs (hmem' j), by
      rw [Ne, List.pmap_eq_nil_iff]; exact j.1.2.1,
      isChain_pmap fs (fun a b ha hb hab => (hlink _ _ a b (e.symm ⟨a, ha⟩).2 (e.symm ⟨b, hb⟩).2 ha hb (himg ⟨a, ha⟩)
        (himg ⟨b, hb⟩)).2 hab) _ _ j.1.2.2⟩,
      by
        rw [hsupp]
        rintro x ⟨ι, hι, hx⟩
        obtain ⟨ι', hι', rfl⟩ := List.mem_pmap.1 hι
        exact (e.symm ⟨ι', hmem' j ι' hι'⟩).2 hx⟩
  have pp : ∀ (l : List I) (hl : ∀ a ∈ l, supp (ω a) ⊆ X) (hl' : ∀ a ∈ l.pmap fe hl, supp' (ω₁ a) ⊆ τ.map '' X),
      (l.pmap fe hl).pmap fs hl' = l := by
    intro l
    induction l with
    | nil => intro _ _; rfl
    | cons a t ih =>
      intro hl hl'
      simp only [List.pmap]
      congr 1
      · simp only [fs, fe, Subtype.coe_eta, Equiv.symm_apply_apply]
      · exact ih _ _
  have pp' : ∀ (l : List I') (hl : ∀ a ∈ l, supp' (ω₁ a) ⊆ τ.map '' X) (hl' : ∀ a ∈ l.pmap fs hl, supp (ω a) ⊆ X),
      (l.pmap fs hl).pmap fe hl' = l := by
    intro l
    induction l with
    | nil => intro _ _; rfl
    | cons a t ih =>
      intro hl hl'
      simp only [List.pmap]
      congr 1
      · simp only [fs, fe, Subtype.coe_eta, Equiv.apply_symm_apply]
      · exact ih _ _
  have hfb : ∀ j, bwd (fwd j) = j := fun j => by
    apply Subtype.ext; apply Subtype.ext
    exact pp _ _ _
  have hbf : ∀ j, fwd (bwd j) = j := fun j => by
    apply Subtype.ext; apply Subtype.ext
    exact pp' _ _ _
  refine ⟨⟨fwd, bwd, hfb, hbf⟩, fun j => ⟨?_, fun p Φ Φ' hΦ hE f => ?_⟩⟩
  · show (W₁ (fwd j).1).cubes = _
    rw [hW₁, hW j.1, List.map_flatten, List.map_pmap, List.map_map]
    congr 1
    rw [← List.pmap_eq_map (p := fun ι => supp (ω ι) ⊆ X) (H := hmem j)]
    exact List.pmap_congr_left _ fun a _ h₁ h₂ => (he ⟨a, h₁⟩).1
  · have hXW := RWalk.X_of_flatten ω j.1.1 (hW j.1)
    have key : ∀ (l : List I) (hl : ∀ ι ∈ l, supp (ω ι) ⊆ X), (∀ ι ∈ l, (ω ι).X ⊆ (W j.1).X) →
        (l.pmap fe hl).foldr (fun ι A => (R₁ p ι Φ').comp A) (ContinuousLinearMap.id ℂ E') (Tt f) =
          Tt (l.foldr (fun ι A => (R p ι Φ).comp A) (ContinuousLinearMap.id ℂ E) f) := by
      intro l
      induction l with
      | nil => intro _ _; rfl
      | cons a t ih =>
        intro hl hsub
        have ha := hl a (List.mem_cons_self)
        have hsa := hsub a List.mem_cons_self
        have hEa : τ.QuadCorr (ω a).X Φ Φ' :=
          hE.mono hsa (hXω a ha)
        simp only [List.pmap, List.foldr_cons, ContinuousLinearMap.comp_apply]
        rw [ih (fun ι hι => hl ι (List.mem_cons_of_mem a hι)) (fun ι hι => hsub ι (List.mem_cons_of_mem a hι))]
        exact (he ⟨a, ha⟩).2 p Φ Φ' (hΦ.mono hsa) hEa _
    exact key j.1.1 (hmem j) fun ι hι x hx => by rw [hXW]; exact ⟨ι, hι, hx⟩

end Chains

end GridMaps
end CoreLean
