module

public import CoreLean.GridPerm
public import CoreLean.WalkLemmaStatements
public import CoreLean.WalkProductI
public import CoreLean.GridTransport
public import CoreLean.GridWalks
public import CoreLean.ParamLocR

@[expose] public section

/-! # `lem:walk-locality`: the transport of a family of walk terms

`lem:walk-locality`: for a grid map `τ` of `X` there is a bijection `ι ↦ ι'` of the indices whose walks lie in `X` onto
the indices of the family formed in the second setting whose walks lie in `τ(X)`, with `ω(ι') = τω(ι)`, such that a
quadruple on `X(ω(ι))` is admissible if and only if its transport is, and then `K'_{ι'}(τ_*q) = τ_*(K_ι(q))`
(`eq:walk-locality`). `FamTransport` is this relation between two families, in the form used for the sums: for an
admissible quadruple `Φ` on `X(ω(ι))` and every quadruple `Φ'` which agrees with `τ_*Φ` on `τ(X(ω(ι)))`,
`K'_{ι'}(Φ')(T₁f) = T₂(K_ι(Φ)f)`, for given transports `T₁`, `T₂` of the
objects and a given set `supp ω` of the sites on which the terms of the walk `ω` are formed (`X(ω)`, or the sites of
`X⁺(ω)`). It is preserved by the combinators of the walk calculus: reindexing (`FamTransport.equiv`), disjoint union
(`FamTransport.sumElim`), composition with transported operators (`FamTransport.comp_left`, `FamTransport.comp_right`).
Linked walks have linked images (`GridMap.linked_iff`) where `τ` carries the points of `𝐁`.
* `WalkImage`, `FamTransport`, `FamTransport.equiv`, `FamTransport.sumElim`, `FamTransport.comp_left`,
  `FamTransport.comp_right`, `WalkImage.last`, `WalkImage.first`, `GridMap.linked_iff`, `GridMap.transportQuad_eqOn`,
  `Quad.EqOn.trans'`, `RWalk.X_of_append`, `FamTransport.product`, `isChain_pmap`, `RWalk.X_of_flatten`,
  `FamTransport.chains`. -/

noncomputable section

namespace CoreLean
namespace GridMaps

open Lattices WalkFamilies WalkBridge PartitionUnity WalkLocal

variable {N n : ℕ} {T T' : SeqDom} {hM : 12 ≤ T.L ^ T.mM} {hR : 12 * T.L ≤ T.R} {hM' : 12 ≤ T'.L ^ T'.mM}
  {hR' : 12 * T'.L ≤ T'.R} {X : Set (Site (SequenceAverages.N0 T))}
  {ΩD : Set (Tor (ellT T.L T.mT))} {ΩD' : Set (Tor (ellT T'.L T'.mT))} {RW : ℕ}
  {hD : GridDirichlet T hM hR ΩD} {hD' : GridDirichlet T' hM' hR' ΩD'}

/-- **`ω' = τω`** (`def:grid-maps`(ii)): the cubes of `ω'` are the images of those of `ω`, with the same radii. -/
def WalkImage (τ : GridMap T T' n X) (hk : T'.k = T.k) (ω : RWalk hD RW) (ω' : RWalk hD' RW) : Prop :=
  ω'.cubes = ω.cubes.map fun c => (τ.cubeMap (hM' := hM') (hR' := hR') hk c.1, c.2)

/-- `(Ū)‾ = U`. -/
lemma conjCfg_conjCfg {S : SeqDom} (U : Config N (SequenceAverages.N0 S)) : conjCfg (S := S) (conjCfg (S := S) U) = U := by
  funext μ x
  show (star ((star (U μ x))⁻¹))⁻¹ = U μ x
  rw [star_inv, star_star, inv_inv]

/-- **The transports of the averages do not depend on the first path** for the configuration and for its conjugate: the condition
on the configurations at which the real versions of the families are transported (`GridMap.eqOn_conj`). For a unitary
configuration `Ū = U`. -/
def SGoodC (S : SeqDom) (U : Config N (SequenceAverages.N0 S)) (x : Site (SequenceAverages.N0 S)) (J : ℕ) : Prop :=
  SGood S U x J ∧ SGood S (conjCfg (S := S) U) x J

/-- The same with the condition only where the averages read `U` in `X` (`SGoodOn`). -/
def SGoodCOn {S : SeqDom} (X : Set (Site (SequenceAverages.N0 S))) (U : Config N (SequenceAverages.N0 S))
    (x : Site (SequenceAverages.N0 S)) (J : ℕ) : Prop :=
  SGoodOn X U x J ∧ SGoodOn X (conjCfg (S := S) U) x J

lemma SGoodC.on {S : SeqDom} {X : Set (Site (SequenceAverages.N0 S))} {U : Config N (SequenceAverages.N0 S)}
    {x : Site (SequenceAverages.N0 S)} {J : ℕ} (h : SGoodC S U x J) : SGoodCOn X U x J := ⟨h.1.on, h.2.on⟩

lemma SGoodCOn.mono_set {S : SeqDom} {X X₁ : Set (Site (SequenceAverages.N0 S))} {U : Config N (SequenceAverages.N0 S)}
    {x : Site (SequenceAverages.N0 S)} {J : ℕ} (h : SGoodCOn X U x J) (hX : X₁ ⊆ X) : SGoodCOn X₁ U x J :=
  ⟨h.1.mono_set hX, h.2.mono_set hX⟩

lemma SGoodCOn.conj {S : SeqDom} {X : Set (Site (SequenceAverages.N0 S))} {U : Config N (SequenceAverages.N0 S)}
    {x : Site (SequenceAverages.N0 S)} {J : ℕ} (h : SGoodCOn X U x J) : SGoodCOn X (conjCfg (S := S) U) x J :=
  ⟨h.2, by rw [conjCfg_conjCfg]; exact h.1⟩

lemma SGoodC.conj {S : SeqDom} {U : Config N (SequenceAverages.N0 S)} {x : Site (SequenceAverages.N0 S)} {J : ℕ}
    (h : SGoodC S U x J) : SGoodC S (conjCfg (S := S) U) x J :=
  ⟨h.2, by rw [conjCfg_conjCfg]; exact h.1⟩

/-- **The quadruples `Φ` and `Φ'` correspond on `Y` under the grid map `τ`**: `Φ'` agrees with `τ_*Φ` on `τ(Y)`, and, unless the
permutation `σ` of the directions is trivial, the transports of the averages of the configuration of `Φ` and of its conjugate
from the sites of `Y`, of the levels up to their scales and where they read it in `X` only, do not depend on the first path. -/
def GridMap.QuadCorr (τ : GridMap T T' n X) (Y : Set (Site (SequenceAverages.N0 T))) (Φ : Quad T N) (Φ' : Quad T' N) : Prop :=
  Φ'.EqOn (τ.transportQuad Y Φ) (τ.map '' Y) ∧ (τ.σ = 1 ∨ ∀ x ∈ Y, SGoodCOn X Φ.U x (T.toDomSeq.sc x + 1))

/-- **`eq:walk-locality` for two families** (see the module documentation). -/
def FamTransport (τ : GridMap T T' n X) (hk : T'.k = T.k) {E₁ E₂ E₁' E₂' : Type*} [NormedAddCommGroup E₁]
    [NormedSpace ℂ E₁] [NormedAddCommGroup E₂] [NormedSpace ℂ E₂] [NormedAddCommGroup E₁'] [NormedSpace ℂ E₁']
    [NormedAddCommGroup E₂'] [NormedSpace ℂ E₂'] (T₁ : E₁ → E₁') (T₂ : E₂ → E₂')
    (𝔔 : DomFamily (S := T) (hM := hM) (hR := hR) (N := N)) (supp : RWalk hD RW → Set (Site (SequenceAverages.N0 T)))
    (supp' : RWalk hD' RW → Set (Site (SequenceAverages.N0 T'))) {I I' : Type*} (ω : I → RWalk hD RW)
    (K : I → Quad T N → E₁ →L[ℂ] E₂) (ω' : I' → RWalk hD' RW) (K' : I' → Quad T' N → E₁' →L[ℂ] E₂') : Prop :=
  ∃ e : {ι : I // supp (ω ι) ⊆ X} ≃ {ι' : I' // supp' (ω' ι') ⊆ τ.map '' X},
    ∀ ι, WalkImage τ hk (ω ι.1) (ω' (e ι).1) ∧
      ∀ (Φ : Quad T N) (Φ' : Quad T' N), WalkFamilies.Admissible hD RW 𝔔 (ω ι.1).X Φ →
        τ.QuadCorr (ω ι.1).X Φ Φ' → ∀ f, K' (e ι).1 Φ' (T₁ f) = T₂ (K ι.1 Φ f)

section Combinators

variable {τ : GridMap T T' n X} {hk : T'.k = T.k} {E₁ E₂ E₃ E₁' E₂' E₃' : Type*} [NormedAddCommGroup E₁]
  [NormedSpace ℂ E₁] [NormedAddCommGroup E₂] [NormedSpace ℂ E₂] [NormedAddCommGroup E₃] [NormedSpace ℂ E₃]
  [NormedAddCommGroup E₁'] [NormedSpace ℂ E₁'] [NormedAddCommGroup E₂'] [NormedSpace ℂ E₂'] [NormedAddCommGroup E₃']
  [NormedSpace ℂ E₃'] {T₁ : E₁ → E₁'} {T₂ : E₂ → E₂'} {T₃ : E₃ → E₃'}
  {𝔔 : DomFamily (S := T) (hM := hM) (hR := hR) (N := N)}
  {supp : RWalk hD RW → Set (Site (SequenceAverages.N0 T))} {supp' : RWalk hD' RW → Set (Site (SequenceAverages.N0 T'))}

/-- **Reindexing** by equivalences of the two index sets. -/
theorem FamTransport.equiv {I I' J J' : Type*} {ω : I → RWalk hD RW} {K : I → Quad T N → E₁ →L[ℂ] E₂}
    {ω' : I' → RWalk hD' RW} {K' : I' → Quad T' N → E₁' →L[ℂ] E₂'}
    (h : FamTransport τ hk T₁ T₂ 𝔔 supp supp' ω K ω' K') (eJ : J ≃ I) (eJ' : J' ≃ I') :
    FamTransport τ hk T₁ T₂ 𝔔 supp supp' (ω ∘ eJ) (fun j => K (eJ j)) (ω' ∘ eJ') (fun j => K' (eJ' j)) := by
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
theorem FamTransport.sumElim {I I' J J' : Type*} {ω : I → RWalk hD RW} {K : I → Quad T N → E₁ →L[ℂ] E₂}
    {ω' : I' → RWalk hD' RW} {K' : I' → Quad T' N → E₁' →L[ℂ] E₂'} {ν : J → RWalk hD RW}
    {L : J → Quad T N → E₁ →L[ℂ] E₂} {ν' : J' → RWalk hD' RW} {L' : J' → Quad T' N → E₁' →L[ℂ] E₂'}
    (h : FamTransport τ hk T₁ T₂ 𝔔 supp supp' ω K ω' K')
    (h₂ : FamTransport τ hk T₁ T₂ 𝔔 supp supp' ν L ν' L') :
    FamTransport τ hk T₁ T₂ 𝔔 supp supp' (Sum.elim ω ν) (Sum.elim K L) (Sum.elim ω' ν') (Sum.elim K' L') := by
  obtain ⟨e, he⟩ := h
  obtain ⟨e₂, he₂⟩ := h₂
  -- the subtypes of a sum are the sums of the subtypes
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

/-- **Composition on the left** with operators `M`, `M'` which correspond under the transports. -/
theorem FamTransport.comp_left {I I' : Type*} {ω : I → RWalk hD RW} {K : I → Quad T N → E₁ →L[ℂ] E₂}
    {ω' : I' → RWalk hD' RW} {K' : I' → Quad T' N → E₁' →L[ℂ] E₂'}
    (h : FamTransport τ hk T₁ T₂ 𝔔 supp supp' ω K ω' K') (M : E₂ →L[ℂ] E₃) (M' : E₂' →L[ℂ] E₃')
    (hMM : ∀ g, M' (T₂ g) = T₃ (M g)) :
    FamTransport τ hk T₁ T₃ 𝔔 supp supp' ω (fun ι Φ => M.comp (K ι Φ)) ω' (fun ι Φ => M'.comp (K' ι Φ)) := by
  obtain ⟨e, he⟩ := h
  refine ⟨e, fun ι => ⟨(he ι).1, fun Φ Φ' hΦ hE f => ?_⟩⟩
  simp only [ContinuousLinearMap.comp_apply]
  rw [(he ι).2 Φ Φ' hΦ hE f, hMM]

/-- **Composition on the right** with operators `M`, `M'` which correspond under the transports. -/
theorem FamTransport.comp_right {I I' : Type*} {ω : I → RWalk hD RW} {K : I → Quad T N → E₂ →L[ℂ] E₃}
    {ω' : I' → RWalk hD' RW} {K' : I' → Quad T' N → E₂' →L[ℂ] E₃'}
    (h : FamTransport τ hk T₂ T₃ 𝔔 supp supp' ω K ω' K') (M : E₁ →L[ℂ] E₂) (M' : E₁' →L[ℂ] E₂')
    (hMM : ∀ g, M' (T₁ g) = T₂ (M g)) :
    FamTransport τ hk T₁ T₃ 𝔔 supp supp' ω (fun ι Φ => (K ι Φ).comp M) ω' (fun ι Φ => (K' ι Φ).comp M') := by
  obtain ⟨e, he⟩ := h
  refine ⟨e, fun ι => ⟨(he ι).1, fun Φ Φ' hΦ hE f => ?_⟩⟩
  simp only [ContinuousLinearMap.comp_apply]
  rw [hMM, (he ι).2 Φ Φ' hΦ hE (M f)]

end Combinators

section Linked

variable {T T' : SeqDom} {hM : 12 ≤ T.L ^ T.mM} {hR : 12 * T.L ≤ T.R} {hM' : 12 ≤ T'.L ^ T'.mM}
  {hR' : 12 * T'.L ≤ T'.R} {X : Set (Site (SequenceAverages.N0 T))}
  {ΩD : Set (Tor (ellT T.L T.mT))} {ΩD' : Set (Tor (ellT T'.L T'.mT))} {RW : ℕ}
  {hD : GridDirichlet T hM hR ΩD} {hD' : GridDirichlet T' hM' hR' ΩD'}

/-- The last cube of the image walk is the image of the last cube. -/
lemma WalkImage.last {τ : GridMap T T' n X} {hk : T'.k = T.k} {ω : RWalk hD RW} {ω' : RWalk hD' RW}
    (h : WalkImage τ hk ω ω') : ω'.last = (τ.cubeMap (hM' := hM') (hR' := hR') hk ω.last.1, ω.last.2) := by
  unfold RWalk.last
  have key : ∀ (l : List (Cube T hM hR × ℕ)) (l' : List (Cube T' hM' hR' × ℕ)) (hl : l ≠ []) (hl' : l' ≠ []),
      l' = l.map (fun c => (τ.cubeMap (hM' := hM') (hR' := hR') hk c.1, c.2)) →
      l'.getLast hl' = (τ.cubeMap (hM' := hM') (hR' := hR') hk (l.getLast hl).1, (l.getLast hl).2) := by
    intro l l' hl hl' e
    subst e
    exact List.getLast_map _
  exact key _ _ ω.ne ω'.ne h

/-- The first cube of the image walk is the image of the first cube. -/
lemma WalkImage.first {τ : GridMap T T' n X} {hk : T'.k = T.k} {ω : RWalk hD RW} {ω' : RWalk hD' RW}
    (h : WalkImage τ hk ω ω') : ω'.first = (τ.cubeMap (hM' := hM') (hR' := hR') hk ω.first.1, ω.first.2) := by
  unfold RWalk.first
  have key : ∀ (l : List (Cube T hM hR × ℕ)) (l' : List (Cube T' hM' hR' × ℕ)) (hl : l ≠ []) (hl' : l' ≠ []),
      l' = l.map (fun c => (τ.cubeMap (hM' := hM') (hR' := hR') hk c.1, c.2)) →
      l'.head hl' = (τ.cubeMap (hM' := hM') (hR' := hR') hk (l.head hl).1, (l.head hl).2) := by
    intro l l' hl hl' e
    subst e
    exact List.head_map _
  exact key _ _ ω.ne ω'.ne h

/-- **Linked walks have linked images**, and conversely: for the last cube of the first walk and the first cube of the
second, of levels at most `n + 1`, small against the torus, with their enlargements of the radius `r + 4` in `X`, where
`τ` carries the points of `𝐁`. -/
theorem GridMap.linked_iff (τ : GridMap T T' n X) (hk : T'.k = T.k) (hL : T'.L = T.L) (hmM : T'.mM = T.mM)
    {ω₁ ω₂ : RWalk hD RW} {ω₁' ω₂' : RWalk hD' RW} (h₁ : WalkImage τ hk ω₁ ω₁') (h₂ : WalkImage τ hk ω₂ ω₂')
    (hl₁ : (ω₁.last.1.1 : ℕ) ≤ n + 1) (hl₂ : (ω₂.first.1.1 : ℕ) ≤ n + 1)
    (hs₁ : enl ω₁.last.1 (ω₁.last.2 + 4) ⊆ X) (hs₂ : enl ω₂.first.1 (ω₂.first.2 + 4) ⊆ X)
    (hsm₁ : 4 * (ω₁.last.2 + 4 + 1) * T.L ^ (T.mM + (ω₁.last.1.1 : ℕ)) ≤ SequenceAverages.N0 T)
    (hB : ∀ x ∈ enl ω₁.last.1 (ω₁.last.2 + 4), x ∈ SmallFieldBlocks.detB T.toDomSeq ↔
      τ.map x ∈ SmallFieldBlocks.detB T'.toDomSeq) :
    ω₁.Linked ω₂ ↔ ω₁'.Linked ω₂' := by
  have href₁ := hs₁ (refSite_mem_enl ω₁.last.1 (ω₁.last.2 + 4))
  have hci₁ := hs₁ (ciSite_mem_enl ω₁.last.1 (ω₁.last.2 + 4))
  have href₂ := hs₂ (refSite_mem_enl ω₂.first.1 (ω₂.first.2 + 4))
  have hci₂ := hs₂ (ciSite_mem_enl ω₂.first.1 (ω₂.first.2 + 4))
  unfold RWalk.Linked
  rw [h₁.last, h₂.first]
  constructor
  · rintro ⟨y, hy1, hy2⟩
    have hyX : y.1 ∈ X := hs₁ hy1
    refine ⟨⟨τ.map y.1, (hB y.1 hy1).1 y.2⟩, ?_, ?_⟩
    · exact (τ.mem_enl_map hk hL hmM ω₁.last.1 hl₁ href₁ hci₁ _ hyX).1 hy1
    · exact (τ.mem_enl_map hk hL hmM ω₂.first.1 hl₂ href₂ hci₂ _ hyX).1 hy2
  · rintro ⟨z, hz1, hz2⟩
    obtain ⟨x, hx, hxz⟩ := τ.enl_image hk hL hmM ω₁.last.1 hl₁ _ hs₁ hsm₁ hz1
    have hxX : x ∈ X := hs₁ hx
    have hzB : τ.map x ∈ SmallFieldBlocks.detB T'.toDomSeq := by rw [hxz]; exact z.2
    have hz2' : τ.map x ∈ enl (τ.cubeMap (hM' := hM') (hR' := hR') hk ω₂.first.1) (ω₂.first.2 + 4) := by
      rw [hxz]; exact hz2
    exact ⟨⟨x, (hB x hx).2 hzB⟩, hx, (τ.mem_enl_map hk hL hmM ω₂.first.1 hl₂ href₂ hci₂ _ hxX).2 hz2'⟩

end Linked

section Product

variable {τ : GridMap T T' n X} {hk : T'.k = T.k}

/-- The transports of a quadruple on `Y ⊇ Y₁` and on `Y₁` agree on `τ(Y₁)`. -/
lemma GridMap.transportQuad_eqOn {Y Y₁ : Set (Site (SequenceAverages.N0 T))} (hY : Y₁ ⊆ Y) (hX : Y₁ ⊆ X)
    (Φ : Quad T N) : (τ.transportQuad Y Φ).EqOn (τ.transportQuad Y₁ Φ) (τ.map '' Y₁) := by
  have key : ∀ x ∈ Y₁, (∀ μ, (τ.transportQuad Y Φ).U μ (τ.map x) = (τ.transportQuad Y₁ Φ).U μ (τ.map x)) ∧
      (∀ μ ν, (τ.transportQuad Y Φ).K μ ν (τ.map x) = (τ.transportQuad Y₁ Φ).K μ ν (τ.map x)) ∧
      (τ.transportQuad Y Φ).ψ (τ.map x) = (τ.transportQuad Y₁ Φ).ψ (τ.map x) ∧
      (∀ μ, (τ.transportQuad Y Φ).p μ (τ.map x) = (τ.transportQuad Y₁ Φ).p μ (τ.map x)) := fun x hx => by
    obtain ⟨a1, a2, a3, a4⟩ := τ.transportQuad_map Φ (hY hx) (hX hx)
    obtain ⟨b1, b2, b3, b4⟩ := τ.transportQuad_map Φ hx (hX hx)
    exact ⟨τ.σ.forall_congr_right.1 fun μ => (a1 μ).trans (b1 μ).symm,
      τ.σ.forall_congr_right.1 fun μ => τ.σ.forall_congr_right.1 fun ν => (a2 μ ν).trans (b2 μ ν).symm, a3.trans b3.symm,
      τ.σ.forall_congr_right.1 fun μ => (a4 μ).trans (b4 μ).symm⟩
  refine ⟨fun x' hx' => ?_, fun μ x' hx' _ => ?_, fun μ ν x' hx' _ _ _ => ?_⟩
  · obtain ⟨x, hx, rfl⟩ := hx'
    exact (key x hx).2.2.1
  · obtain ⟨x, hx, rfl⟩ := hx'
    exact ⟨(key x hx).1 μ, (key x hx).2.2.2 μ⟩
  · obtain ⟨x, hx, rfl⟩ := hx'
    exact (key x hx).2.1 μ ν

/-- Agreement on a set is transitive. -/
lemma Quad.EqOn.trans' {S₀ : SeqDom} {Φ₁ Φ₂ Φ₃ : Quad S₀ N} {Z : Set (Site (SequenceAverages.N0 S₀))}
    (h₁ : Φ₁.EqOn Φ₂ Z) (h₂ : Φ₂.EqOn Φ₃ Z) : Φ₁.EqOn Φ₃ Z :=
  ⟨fun x hx => (h₁.1 x hx).trans (h₂.1 x hx),
    fun μ x hx hx' => ⟨(h₁.2.1 μ x hx hx').1.trans (h₂.2.1 μ x hx hx').1,
      (h₁.2.1 μ x hx hx').2.trans (h₂.2.1 μ x hx hx').2⟩,
    fun μ ν x h1 h2 h3 h4 => (h₁.2.2 μ ν x h1 h2 h3 h4).trans (h₂.2.2 μ ν x h1 h2 h3 h4)⟩

/-- The correspondence on a set gives that on its subsets in `X`. -/
lemma GridMap.QuadCorr.mono {Y Y₁ : Set (Site (SequenceAverages.N0 T))} {Φ : Quad T N} {Φ' : Quad T' N}
    (h : τ.QuadCorr Y Φ Φ') (hY : Y₁ ⊆ Y) (hX : Y₁ ⊆ X) : τ.QuadCorr Y₁ Φ Φ' :=
  ⟨Quad.EqOn.trans' (h.1.mono (Set.image_mono hY)) (τ.transportQuad_eqOn hY hX Φ), h.2.imp id fun hg x hx => hg x (hY hx)⟩

/-- The sites of a walk whose cubes are those of two walks are the sites of the two walks. -/
lemma RWalk.X_of_append {S₀ : SeqDom} {hM₀ : 12 ≤ S₀.L ^ S₀.mM} {hR₀ : 12 * S₀.L ≤ S₀.R}
    {Ω₀ : Set (Tor (ellT S₀.L S₀.mT))} {hD₀ : GridDirichlet S₀ hM₀ hR₀ Ω₀} {a b c : RWalk hD₀ RW}
    (h : c.cubes = a.cubes ++ b.cubes) : c.X = a.X ∪ b.X := by
  unfold RWalk.X
  rw [h]
  ext x
  simp only [List.mem_append, Set.mem_iUnion, Set.mem_union, exists_prop]
  constructor
  · rintro ⟨q, hq | hq, hx⟩
    · exact Or.inl ⟨q, hq, hx⟩
    · exact Or.inr ⟨q, hq, hx⟩
  · rintro (⟨q, hq, hx⟩ | ⟨q, hq, hx⟩)
    · exact ⟨q, Or.inl hq, hx⟩
    · exact ⟨q, Or.inr hq, hx⟩

variable {E₁ E₂ E₃ E₁' E₂' E₃' : Type*} [NormedAddCommGroup E₁]
  [NormedSpace ℂ E₁] [NormedAddCommGroup E₂] [NormedSpace ℂ E₂] [NormedAddCommGroup E₃] [NormedSpace ℂ E₃]
  [NormedAddCommGroup E₁'] [NormedSpace ℂ E₁'] [NormedAddCommGroup E₂'] [NormedSpace ℂ E₂'] [NormedAddCommGroup E₃']
  [NormedSpace ℂ E₃'] {T₁ : E₁ → E₁'} {T₂ : E₂ → E₂'} {T₃ : E₃ → E₃'}
  {𝔔 : DomFamily (S := T) (hM := hM) (hR := hR) (N := N)}
  {supp : RWalk hD RW → Set (Site (SequenceAverages.N0 T))} {supp' : RWalk hD' RW → Set (Site (SequenceAverages.N0 T'))}

/-- **The product of two families** (`lem:walk-expansion-product`(i)): the products `K_ι ∘ L_κ` of the linked pairs,
with the walks of the concatenated cubes, correspond to the products of the corresponding pairs. -/
theorem FamTransport.product {I I' J J' : Type*} {ω : I → RWalk hD RW} {K : I → Quad T N → E₂ →L[ℂ] E₃}
    {ω₁ : I' → RWalk hD' RW} {K₁ : I' → Quad T' N → E₂' →L[ℂ] E₃'} {ν : J → RWalk hD RW}
    {L : J → Quad T N → E₁ →L[ℂ] E₂} {ν₁ : J' → RWalk hD' RW} {L₁ : J' → Quad T' N → E₁' →L[ℂ] E₂'}
    (h : FamTransport τ hk T₂ T₃ 𝔔 supp supp' ω K ω₁ K₁) (h' : FamTransport τ hk T₁ T₂ 𝔔 supp supp' ν L ν₁ L₁)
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
    FamTransport τ hk T₁ T₃ 𝔔 supp supp' W (fun q Φ => (K q.1.1 Φ).comp (L q.1.2 Φ)) W₁
      (fun q Φ => (K₁ q.1.1 Φ).comp (L₁ q.1.2 Φ)) := by
  obtain ⟨e, he⟩ := h
  obtain ⟨e', he'⟩ := h'
  -- the walk images of the inverse correspondences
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
      (hlink _ _ _ _ (e.symm ⟨q.1.1.1, hs₁' q⟩).2 (e'.symm ⟨q.1.1.2, hs₂' q⟩).2 (hs₁' q) (hs₂' q) (himg ⟨q.1.1.1, hs₁' q⟩)
        (himg' ⟨q.1.1.2, hs₂' q⟩)).2 q.1.2⟩,
      by rw [hsupp]; exact Set.union_subset (e.symm ⟨q.1.1.1, hs₁' q⟩).2 (e'.symm ⟨q.1.1.2, hs₂' q⟩).2⟩
  have hfb : ∀ q, bwd (fwd q) = q := fun q => by
    apply Subtype.ext; apply Subtype.ext
    show ((e.symm (e ⟨q.1.1.1, hs₁ q⟩)).1, (e'.symm (e' ⟨q.1.1.2, hs₂ q⟩)).1) = q.1.1
    rw [e.symm_apply_apply, e'.symm_apply_apply]
  have hbf : ∀ q, fwd (bwd q) = q := fun q => by
    apply Subtype.ext; apply Subtype.ext
    show ((e (e.symm ⟨q.1.1.1, hs₁' q⟩)).1, (e' (e'.symm ⟨q.1.1.2, hs₂' q⟩)).1) = q.1.1
    rw [e.apply_symm_apply, e'.apply_symm_apply]
  refine ⟨⟨fwd, bwd, hfb, hbf⟩, fun q => ⟨?_, fun Φ Φ' hΦ hE f => ?_⟩⟩
  · -- the concatenated walks are images
    show (W₁ (fwd q).1).cubes = _
    rw [hW₁, hW q.1, List.map_append, (he ⟨q.1.1.1, hs₁ q⟩).1, (he' ⟨q.1.1.2, hs₂ q⟩).1]
  · -- the operator identity, factor by factor
    have hXW := RWalk.X_of_append (hW q.1)
    have hX1 : (ω q.1.1.1).X ⊆ X := hXω _ (hs₁ q)
    have hX2 : (ν q.1.1.2).X ⊆ X := hXν _ (hs₂ q)
    have hsub1 : (ω q.1.1.1).X ⊆ (W q.1).X := hXW ▸ Set.subset_union_left
    have hsub2 : (ν q.1.1.2).X ⊆ (W q.1).X := hXW ▸ Set.subset_union_right
    have hE1 := hE.mono hsub1 hX1
    have hE2 := hE.mono hsub2 hX2
    show (K₁ (e ⟨q.1.1.1, hs₁ q⟩).1 Φ') ((L₁ (e' ⟨q.1.1.2, hs₂ q⟩).1 Φ') (T₁ f)) =
      T₃ ((K q.1.1.1 Φ) ((L q.1.1.2 Φ) f))
    rw [(he' ⟨q.1.1.2, hs₂ q⟩).2 Φ Φ' (hΦ.mono hsub2) hE2 f, (he ⟨q.1.1.1, hs₁ q⟩).2 Φ Φ' (hΦ.mono hsub1) hE1]

end Product

section Chains

variable {τ : GridMap T T' n X} {hk : T'.k = T.k}

/-- `pmap` keeps the chains of a relation carried by the map. -/
lemma isChain_pmap {α β : Type*} {R : α → α → Prop} {Q : β → β → Prop} {p : α → Prop} (f : ∀ a, p a → β)
    (hR : ∀ a b (ha : p a) (hb : p b), R a b → Q (f a ha) (f b hb)) :
    ∀ (l : List α) (hl : ∀ a ∈ l, p a), l.IsChain R → (l.pmap f hl).IsChain Q
  | [], _, _ => List.IsChain.nil
  | [_], _, _ => List.IsChain.singleton _
  | a :: b :: t, hl, h => by
    rw [List.isChain_cons_cons] at h
    simp only [List.pmap]
    rw [List.isChain_cons_cons]
    exact ⟨hR a b _ _ h.1, isChain_pmap f hR (b :: t) (fun c hc => hl c (List.mem_cons_of_mem a hc)) h.2⟩

/-- The sites of a walk whose cubes are those of a list of walks. -/
lemma RWalk.X_of_flatten {S₀ : SeqDom} {hM₀ : 12 ≤ S₀.L ^ S₀.mM} {hR₀ : 12 * S₀.L ≤ S₀.R}
    {Ω₀ : Set (Tor (ellT S₀.L S₀.mT))} {hD₀ : GridDirichlet S₀ hM₀ hR₀ Ω₀} {I₀ : Type*} (ω₀ : I₀ → RWalk hD₀ RW)
    (l : List I₀) {c : RWalk hD₀ RW} (h : c.cubes = (l.map fun ι => (ω₀ ι).cubes).flatten) :
    c.X = {x | ∃ ι ∈ l, x ∈ (ω₀ ι).X} := by
  unfold RWalk.X
  rw [h]
  ext x
  simp only [List.mem_flatten, List.mem_map, Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
  constructor
  · rintro ⟨q, ⟨L₀, ⟨ι, hι, rfl⟩, hq⟩, hx⟩
    exact ⟨ι, hι, q, hq, hx⟩
  · rintro ⟨ι, hι, q, hq, hx⟩
    exact ⟨q, ⟨_, ⟨ι, hι, rfl⟩, hq⟩, hx⟩

variable {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup E'] [NormedSpace ℂ E']
  {Tt : E → E'} {𝔔 : DomFamily (S := T) (hM := hM) (hR := hR) (N := N)}
  {supp : RWalk hD RW → Set (Site (SequenceAverages.N0 T))} {supp' : RWalk hD' RW → Set (Site (SequenceAverages.N0 T'))}

/-- **The chains of a family** (`lem:walk-expansion-product`(ii)): the products along the nonempty linked chains, with the
walks of the concatenated cubes, correspond to the products along the corresponding chains. -/
theorem FamTransport.chains {I I' : Type*} {ω : I → RWalk hD RW} {R : I → Quad T N → E →L[ℂ] E}
    {ω₁ : I' → RWalk hD' RW} {R₁ : I' → Quad T' N → E' →L[ℂ] E'}
    (h : FamTransport τ hk Tt Tt 𝔔 supp supp' ω R ω₁ R₁)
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
    FamTransport τ hk Tt Tt 𝔔 supp supp' W
      (fun j Φ => j.1.foldr (fun ι A => (R ι Φ).comp A) (ContinuousLinearMap.id ℂ E)) W₁
      (fun j Φ => j.1.foldr (fun ι A => (R₁ ι Φ).comp A) (ContinuousLinearMap.id ℂ E')) := by
  obtain ⟨e, he⟩ := h
  have himg : ∀ ι', WalkImage τ hk (ω (e.symm ι').1) (ω₁ ι'.1) := fun ι' => by
    have := (he (e.symm ι')).1
    rwa [e.apply_symm_apply] at this
  -- the members of a chain in `X`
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
  refine ⟨⟨fwd, bwd, hfb, hbf⟩, fun j => ⟨?_, fun Φ Φ' hΦ hE f => ?_⟩⟩
  · -- the chain of the images is the image of the chain
    show (W₁ (fwd j).1).cubes = _
    rw [hW₁, hW j.1, List.map_flatten, List.map_pmap, List.map_map]
    congr 1
    rw [← List.pmap_eq_map (p := fun ι => supp (ω ι) ⊆ X) (H := hmem j)]
    exact List.pmap_congr_left _ fun a _ h₁ h₂ => (he ⟨a, h₁⟩).1
  · -- the products along the chain, by induction on its members
    have hXW := RWalk.X_of_flatten ω j.1.1 (hW j.1)
    have key : ∀ (l : List I) (hl : ∀ ι ∈ l, supp (ω ι) ⊆ X), (∀ ι ∈ l, (ω ι).X ⊆ (W j.1).X) →
        (l.pmap fe hl).foldr (fun ι A => (R₁ ι Φ').comp A) (ContinuousLinearMap.id ℂ E') (Tt f) =
          Tt (l.foldr (fun ι A => (R ι Φ).comp A) (ContinuousLinearMap.id ℂ E) f) := by
      intro l
      induction l with
      | nil => intro _ _; rfl
      | cons a t ih =>
        intro hl hsub
        have ha := hl a (List.mem_cons_self)
        have hsa := hsub a List.mem_cons_self
        have hEa := hE.mono hsa (hXω a ha)
        simp only [List.pmap, List.foldr_cons, ContinuousLinearMap.comp_apply]
        rw [ih (fun ι hι => hl ι (List.mem_cons_of_mem a hι)) (fun ι hι => hsub ι (List.mem_cons_of_mem a hι))]
        exact (he ⟨a, ha⟩).2 Φ Φ' (hΦ.mono hsa) hEa _
    exact key j.1.1 (hmem j) fun ι hι x hx => by rw [hXW]; exact ⟨ι, hι, hx⟩

end Chains

end GridMaps
end CoreLean
