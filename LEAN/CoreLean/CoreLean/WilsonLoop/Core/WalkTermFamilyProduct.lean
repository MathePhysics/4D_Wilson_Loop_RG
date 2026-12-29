module

public import CoreLean.WilsonLoop.Core.WalkFamilyIntegral
public import CoreLean.WalkProductII

/-!
# Products and series of families of walk terms — `lem:walk-expansion-product`

The Core (`Continuum Limit Drafts/BALABAN_CORE.tex`), `lem:walk-expansion-product`: (i) the
products `K_ιK'_{ι'}` of the terms of two families, for the linked pairs of indices, with the
composed walks and the numbers `c₁(¼, δ)L^{|p'|}b_ιb_{ι'}`, form a family of walk terms with the
constants `(c₁(¼, δ)L^{|p'|}N''BB', p + p', δ/2)`, an expansion of `KK'` where the two families are
expansions of `K` and `K'`; (ii) the products `𝓡_{ι₁}⋯𝓡_{ιₙ}` of the terms of a family along the
chains of linked indices, with the numbers `c'^{n-1}b_{ι₁}⋯b_{ιₙ}`, form a family with the constants
`(2θ, 0, δ/2)` if `c'N''θ ≤ ½`, an expansion of `(I - 𝓡)^{-1} - I`.

Upstream proves the lemma for the triples `(ω, b, K)` of `WalkFamilies.IsWalkFamily`
(`WalkFamilies.prod_family`, `WalkFamilies.prod_expansion`, `WalkFamilies.chain_family`,
`WalkFamilies.chain_expansion`, collected in `WalkFamilies.walk_expansion_product`).  This file
makes the two families of the lemma operations on the bundled families of walk terms
(`WalkTermFamily`), with the properties which pass to them, and lifts the operations to the
families depending on a parameter (`ParamWalkTermFamily`), with the same index sets and walks for
all parameters, so that the terms stay continuous in the parameter.

## Main definitions

* `WalkTermFamily.comp c F F'`: the products of the linked pairs, with the composed walks and the
  numbers `c b_ι b'_{ι'}`.
* `WalkTermFamily.chains c F`: the products along the chains of linked indices, with the walks of
  the chains and the numbers `c^{n-1}b_{ι₁}⋯b_{ιₙ}`.
* `ParamWalkTermFamily.const`, `ParamWalkTermFamily.union`, `ParamWalkTermFamily.comp`,
  `ParamWalkTermFamily.chains`: the families which do not depend on the parameter, and the union,
  the products and the products along chains of families depending on a parameter, at each
  parameter those of the families there (`eval_comp`, …).

## Main statements

* `WalkTermFamily.IsFamily.comp`, `WalkTermFamily.IsExpansion.comp`:
  `lem:walk-expansion-product`(i).
* `WalkTermFamily.IsFamily.chains`, `WalkTermFamily.IsExpansion.chains`:
  `lem:walk-expansion-product`(ii).
* `IsCompressedBy`, `MapsToOn` and `IsPairFunction` of the products and of the products along
  chains, from those of the factors.
* `WalkTermFamily.IsExpansion.comp_eq_of_isCompressedBy`, `WalkTermFamily.IsExpansion.mapsTo`:
  an expansion by a compressed family is compressed, and one by a family mapping `V` to a closed
  subspace `W` maps `V` to `W`.
* `ParamWalkTermFamily.continuousOn_comp_term`, `ParamWalkTermFamily.continuousOn_chains_term`:
  the terms of the products are continuous in the parameter if those of the factors are.

## References

* Core, `def:walk-expansion`, `lem:walk-expansion-product`, the proofs of `lem:square-root-walks`
  and `lem:logarithm-walks`.
-/

@[expose] public section

noncomputable section

open Set

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages WalkBridge WalkFamilies

variable {N : ℕ} {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}
  {ΩD : Set (Tor (ellT S.L S.mT))} {hD : GridDirichlet S hM hR ΩD} {RW : ℕ}
  {E E₁ E₂ E₃ : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup E₁]
  [NormedSpace ℂ E₁] [NormedAddCommGroup E₂] [NormedSpace ℂ E₂] [NormedAddCommGroup E₃]
  [NormedSpace ℂ E₃] {G : GaugeGroup N} {𝔔 : DomFamily (S := S) (hM := hM) (hR := hR) (N := N)}

/-! ### The second entry on a smaller set -/

/-- **Two quadruples with the same second entry near a set have it near every subset**: the
plaquettes of a subset are plaquettes of the set. -/
theorem SameSecondEntryOn.mono {Φ Φ' : Quad S N} {X Y : Set (Site (SequenceAverages.N0 S))}
    (h : SameSecondEntryOn Φ Φ' Y) (hXY : X ⊆ Y) : SameSecondEntryOn Φ Φ' X := by
  refine ⟨h.1, fun μ x hx ↦ h.2 μ x fun ν hν ↦ ?_⟩
  obtain ⟨⟨h₁, h₂, h₃, h₄⟩, ⟨h₅, h₆, h₇, h₈⟩⟩ := hx ν hν
  exact ⟨⟨hXY h₁, hXY h₂, hXY h₃, hXY h₄⟩, ⟨hXY h₅, hXY h₆, hXY h₇, hXY h₈⟩⟩

namespace WalkTermFamily

/-! ### The products of two families -/

section Comp

variable (c : ℝ) (F : WalkTermFamily hD RW N E₂ E₃) (F' : WalkTermFamily hD RW N E₁ E₂)

/-- **The products of two families of walk terms** (Core, `lem:walk-expansion-product`(i)): the
operators `K_ιK'_{ι'}` for the pairs of indices whose walks are linked (the last enlarged cube of
`ω(ι)` meets the first of `ω'(ι')`; the products of the other pairs vanish,
`WalkFamilies.prod_unlinked`), with the composed walks and the numbers `c b_ι b'_{ι'}`; the lemma
takes `c = c₁(¼, δ)L^{|p'|}`. -/
@[simps]
def comp : WalkTermFamily hD RW N E₁ E₃ where
  Idx := {q : F.Idx × F'.Idx // (F.walk q.1).Linked (F'.walk q.2)}
  walk q := RWalk.compose q.2
  bound q := c * F.bound q.1.1 * F'.bound q.1.2
  term q Φ := (F.term q.1.1 Φ).comp (F'.term q.1.2 Φ)

variable {c F F'}
variable {κ₁ : ObjKind (N := N) (S := S) E₁} {κ₂ : ObjKind (N := N) (S := S) E₂}
  {κ₃ : ObjKind (N := N) (S := S) E₃} {B B' δ : ℝ} {p p' : ℤ}

/-- **`lem:walk-expansion-product`(i), the family**: for families with the constants `(B, p, δ)`
and `(B', p', δ)`, `δ > 0`, on a sequence with the separation `27(20 + 2R_W)L ≤ R` and
`r₁(¼, δ) ≤ RM`, `4|p'| log L ≤ δRM`, the products of the linked pairs form a family with the
constants `(c₁(¼, δ)L^{|p'|}N''BB', p + p', δ/2)` (upstream's `WalkFamilies.prod_family`). -/
theorem IsFamily.comp (hsep : 27 * ((20 + 2 * RW) * S.L) ≤ S.R)
    (hF : F.IsFamily G κ₂ κ₃ 𝔔 B p δ) (hF' : F'.IsFamily G κ₁ κ₂ 𝔔 B' p' δ)
    (hκ₁ : κ₁.IsBlockNorm) (hκ₂ : κ₂.IsBlockNorm) (hδ : 0 < δ)
    (hr1 : (S.toContSeq).r1 (1 / 4) δ ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hp' : 4 * |(p' : ℝ)| * Real.log S.L ≤ δ * ((S.R * S.L ^ S.mM : ℕ) : ℝ)) :
    (F.comp ((S.toContSeq).c1 (1 / 4) δ * (S.L : ℝ) ^ p'.natAbs) F').IsFamily G κ₁ κ₃ 𝔔
      ((S.toContSeq).c1 (1 / 4) δ * (S.L : ℝ) ^ p'.natAbs * countN2 S.L RW * B * B')
      (p + p') (δ / 2) :=
  prod_family hsep hF hF' hκ₁ hκ₂ hδ hr1 hp'

/-- **`lem:walk-expansion-product`(i), the expansion**: where two families as in `IsFamily.comp`
are expansions of `K` and `K'` at a quadruple admissible on `T^{(0)}`, the products of the linked
pairs are an expansion of `KK'` there (upstream's `WalkFamilies.prod_expansion`). -/
theorem IsExpansion.comp [FiniteDimensional ℂ E₃] (hsep : 27 * ((20 + 2 * RW) * S.L) ≤ S.R)
    (hF : F.IsFamily G κ₂ κ₃ 𝔔 B p δ) (hF' : F'.IsFamily G κ₁ κ₂ 𝔔 B' p' δ)
    (hκ₁ : κ₁.IsBlockNorm) (hκ₂ : κ₂.IsBlockNorm) (hκ₃ : κ₃.IsBlockNorm) (hδ : 0 < δ)
    (hr1 : (S.toContSeq).r1 (1 / 4) δ ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hp' : 4 * |(p' : ℝ)| * Real.log S.L ≤ δ * ((S.R * S.L ^ S.mM : ℕ) : ℝ)) {Φ : Quad S N}
    (hΦ : WalkFamilies.Admissible hD RW 𝔔 Set.univ Φ) {K : E₂ →L[ℂ] E₃} {K' : E₁ →L[ℂ] E₂}
    (h : F.IsExpansion Φ K) (h' : F'.IsExpansion Φ K') (c : ℝ) :
    (F.comp c F').IsExpansion Φ (K.comp K') :=
  prod_expansion hsep hF hF' hκ₁ hκ₂ hκ₃ hδ hr1 hp' Φ K K' hΦ h h'

/-- The products of compressed families are compressed. -/
theorem IsCompressedBy.comp {R₁ : E₁ →L[ℂ] E₁} {R₂ : E₂ →L[ℂ] E₂} {R₃ : E₃ →L[ℂ] E₃}
    (h : F.IsCompressedBy R₂ R₃) (h' : F'.IsCompressedBy R₁ R₂) :
    (F.comp c F').IsCompressedBy R₁ R₃ := fun q Φ ↦ by
  refine ⟨?_, ?_⟩
  · change R₃.comp ((F.term q.1.1 Φ).comp (F'.term q.1.2 Φ)) = _
    rw [← ContinuousLinearMap.comp_assoc, (h q.1.1 Φ).1]
    rfl
  · change ((F.term q.1.1 Φ).comp (F'.term q.1.2 Φ)).comp R₁ = _
    rw [ContinuousLinearMap.comp_assoc, (h' q.1.2 Φ).2]
    rfl

/-- The products of families mapping `V₁` to `V₂` and `V₂` to `V₃` map `V₁` to `V₃`: a quadruple
admissible on the set of a composed walk is admissible on the sets of the two walks. -/
theorem MapsToOn.comp {V₁ : Set E₁} {V₂ : Set E₂} {V₃ : Set E₃} (h : F.MapsToOn 𝔔 V₂ V₃)
    (h' : F'.MapsToOn 𝔔 V₁ V₂) : (F.comp c F').MapsToOn 𝔔 V₁ V₃ := fun q Φ hΦ ↦ by
  have hX := RWalk.compose_X q.2
  exact (h q.1.1 Φ (hΦ.mono (hX ▸ subset_union_left))).comp
    (h' q.1.2 Φ (hΦ.mono (hX ▸ subset_union_right)))

/-- The products of families whose terms depend on the second entry only depend on the second
entry only (`lem:second-entry`(i)). -/
theorem IsPairFunction.comp (h : F.IsPairFunction G 𝔔) (h' : F'.IsPairFunction G 𝔔) :
    (F.comp c F').IsPairFunction G 𝔔 := fun q Φ Φ' ho ho' hΦ hΦ' hJ ↦ by
  have hX := RWalk.compose_X q.2
  have hl : (F.walk q.1.1).X ⊆ (RWalk.compose q.2).X := hX ▸ subset_union_left
  have hr : (F'.walk q.1.2).X ⊆ (RWalk.compose q.2).X := hX ▸ subset_union_right
  change (F.term q.1.1 Φ).comp (F'.term q.1.2 Φ) = (F.term q.1.1 Φ').comp (F'.term q.1.2 Φ')
  rw [h q.1.1 Φ Φ' ho ho' (hΦ.mono hl) (hΦ'.mono hl) (hJ.mono hl),
    h' q.1.2 Φ Φ' ho ho' (hΦ.mono hr) (hΦ'.mono hr) (hJ.mono hr)]

end Comp

/-! ### The products along chains -/

section Chains

variable (c : ℝ) (F : WalkTermFamily hD RW N E E)

/-- **The products of a family of walk terms along the chains of linked indices** (Core,
`lem:walk-expansion-product`(ii)): the operators `𝓡_{ι₁}⋯𝓡_{ιₙ}`, `n ≥ 1`, for the sequences in
which consecutive walks are linked (`WalkFamilies.Chains`), with the walks of the chains
(`WalkFamilies.chainRW`) and the numbers `c^{n-1}b_{ι₁}⋯b_{ιₙ}`; the lemma takes
`c = c₁(½, δ/2)`. -/
@[simps]
def chains : WalkTermFamily hD RW N E E where
  Idx := Chains F.walk
  walk j := chainRW F.walk j.1 j.2.1 j.2.2
  bound j := c ^ (j.1.length - 1) * (j.1.map F.bound).prod
  term j Φ := chainProd F.term j.1 Φ

variable {c F} {κ : ObjKind (N := N) (S := S) E} {θ δ : ℝ}

/-- **`lem:walk-expansion-product`(ii), the family**: for a family with the constants
`(θ, 0, δ)`, `δ > 0`, on a sequence with the separation `27(20 + 2R_W)L ≤ R` and
`r₁(½, δ/2) ≤ RM`, with `c₁(½, δ/2)N''θ ≤ ½`, the products along the chains form a family with the
constants `(2θ, 0, δ/2)` (upstream's `WalkFamilies.chain_family`). -/
theorem IsFamily.chains (hF : F.IsFamily G κ κ 𝔔 θ 0 δ) (hκ : κ.IsBlockNorm) (hδ : 0 < δ)
    (hr1 : (S.toContSeq).r1 (1 / 2) (δ / 2) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hsep : 27 * ((20 + 2 * RW) * S.L) ≤ S.R)
    (hsmall : (S.toContSeq).c1 (1 / 2) (δ / 2) * countN2 S.L RW * θ ≤ 1 / 2) :
    (F.chains ((S.toContSeq).c1 (1 / 2) (δ / 2))).IsFamily G κ κ 𝔔 (2 * θ) 0 (δ / 2) :=
  chain_family hF hκ hδ hr1 hsep hsmall

/-- **`lem:walk-expansion-product`(ii), the expansion**: where a family as in `IsFamily.chains` is
an expansion of `𝓡` at a quadruple admissible on `T^{(0)}`, `I - 𝓡` has an inverse `J` and the
products along the chains are an expansion of `J - I` there (upstream's
`WalkFamilies.chain_expansion`). -/
theorem IsExpansion.chains [FiniteDimensional ℂ E] (hF : F.IsFamily G κ κ 𝔔 θ 0 δ)
    (hκ : κ.IsBlockNorm) (hδ : 0 < δ)
    (hr1 : (S.toContSeq).r1 (1 / 2) (δ / 2) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hsep : 27 * ((20 + 2 * RW) * S.L) ≤ S.R)
    (hsmall : (S.toContSeq).c1 (1 / 2) (δ / 2) * countN2 S.L RW * θ ≤ 1 / 2) {Φ : Quad S N}
    (hΦ : WalkFamilies.Admissible hD RW 𝔔 Set.univ Φ) {K : E →L[ℂ] E} (h : F.IsExpansion Φ K)
    (c : ℝ) :
    ∃ J : E →L[ℂ] E, (ContinuousLinearMap.id ℂ E - K).comp J = ContinuousLinearMap.id ℂ E ∧
      J.comp (ContinuousLinearMap.id ℂ E - K) = ContinuousLinearMap.id ℂ E ∧
      (F.chains c).IsExpansion Φ (J - ContinuousLinearMap.id ℂ E) :=
  chain_expansion hF hκ hδ hr1 hsep hsmall Φ K hΦ h

/-- The product of compressed operators along a nonempty list is compressed. -/
theorem _root_.CoreLean.WalkFamilies.chainProd_compressed {I : Type*}
    {T : I → Quad S N → E →L[ℂ] E} {R : E →L[ℂ] E}
    (hT : ∀ ι Φ, R.comp (T ι Φ) = T ι Φ ∧ (T ι Φ).comp R = T ι Φ) (Φ : Quad S N) :
    ∀ l : List I, l ≠ [] → R.comp (chainProd T l Φ) = chainProd T l Φ ∧
      (chainProd T l Φ).comp R = chainProd T l Φ
  | [], h => absurd rfl h
  | [ι], _ => by
    simp only [chainProd, List.foldr_cons, List.foldr_nil, ContinuousLinearMap.comp_id]
    exact hT ι Φ
  | ι :: ι' :: l, _ => by
    have ih := chainProd_compressed hT Φ (ι' :: l) (List.cons_ne_nil _ _)
    change R.comp ((T ι Φ).comp (chainProd T (ι' :: l) Φ)) = (T ι Φ).comp (chainProd T (ι' :: l) Φ)
      ∧ ((T ι Φ).comp (chainProd T (ι' :: l) Φ)).comp R = (T ι Φ).comp (chainProd T (ι' :: l) Φ)
    rw [← ContinuousLinearMap.comp_assoc, (hT ι Φ).1, ContinuousLinearMap.comp_assoc, ih.2]
    exact ⟨rfl, rfl⟩

/-- The products along the chains of a compressed family are compressed. -/
theorem IsCompressedBy.chains {R : E →L[ℂ] E} (h : F.IsCompressedBy R R) :
    (F.chains c).IsCompressedBy R R := fun j Φ ↦ chainProd_compressed h Φ j.1 j.2.1

/-- The product of operators mapping `V` to `V` along a list maps `V` to `V`. -/
theorem _root_.CoreLean.WalkFamilies.chainProd_mapsTo {I : Type*} {T : I → Quad S N → E →L[ℂ] E}
    {V : Set E} {Φ : Quad S N} :
    ∀ l : List I, (∀ ι ∈ l, MapsTo (T ι Φ) V V) → MapsTo (chainProd T l Φ) V V
  | [], _ => fun _ hf ↦ hf
  | ι :: l, h => (h ι List.mem_cons_self).comp
      (chainProd_mapsTo l fun ι' h' ↦ h ι' (List.mem_cons_of_mem _ h'))

/-- The products along the chains of a family mapping `V` to `V` map `V` to `V`: a quadruple
admissible on the set of the walk of a chain is admissible on the sets of its walks. -/
theorem MapsToOn.chains {V : Set E} (h : F.MapsToOn 𝔔 V V) : (F.chains c).MapsToOn 𝔔 V V :=
  fun j _ hΦ ↦ chainProd_mapsTo j.1 fun _ hι ↦ h _ _ (Admissible.mono_chain j.2.1 j.2.2 hΦ hι)

/-- The product along a list of terms which agree at two quadruples agrees at them. -/
theorem _root_.CoreLean.WalkFamilies.chainProd_congr {I : Type*} {T : I → Quad S N → E →L[ℂ] E}
    {Φ Φ' : Quad S N} : ∀ l : List I, (∀ ι ∈ l, T ι Φ = T ι Φ') →
      chainProd T l Φ = chainProd T l Φ'
  | [], _ => rfl
  | ι :: l, h => by
    change (T ι Φ).comp (chainProd T l Φ) = (T ι Φ').comp (chainProd T l Φ')
    rw [h ι List.mem_cons_self,
      chainProd_congr l fun ι' h' ↦ h ι' (List.mem_cons_of_mem _ h')]

/-- The products along the chains of a family whose terms depend on the second entry only depend
on the second entry only (`lem:second-entry`(i)). -/
theorem IsPairFunction.chains (h : F.IsPairFunction G 𝔔) : (F.chains c).IsPairFunction G 𝔔 :=
  fun j Φ Φ' ho ho' hΦ hΦ' hJ ↦ chainProd_congr j.1 fun ι hι ↦ by
    have hX : (F.walk ι).X ⊆ (chainRW F.walk j.1 j.2.1 j.2.2).X := by
      rw [chainRW_X]
      exact fun x hx ↦ mem_iUnion₂.mpr ⟨ι, hι, hx⟩
    exact h ι Φ Φ' ho ho' (hΦ.mono hX) (hΦ'.mono hX) (hJ.mono hX)

end Chains

/-! ### The properties of the terms inherited by the expanded operator -/

section Expansion

variable {F : WalkTermFamily hD RW N E₁ E₂} {Φ : Quad S N} {K : E₁ →L[ℂ] E₂}

/-- **An expansion by a compressed family is compressed** (Core, `lem:unit-form-walks`(i): `Γ^0`
vanishes off `S` and reads its input on `S`, since its terms do): if `R' K_ι(Φ) = K_ι(Φ) =
K_ι(Φ) R` for all `ι`, then `R' K = K = K R`. -/
theorem IsExpansion.comp_eq_of_isCompressedBy {R : E₁ →L[ℂ] E₁} {R' : E₂ →L[ℂ] E₂}
    (h : F.IsExpansion Φ K) (hR : F.IsCompressedBy R R') : R'.comp K = K ∧ K.comp R = K := by
  refine ⟨ContinuousLinearMap.ext fun f ↦ ((h f).mapL R').unique ?_,
    ContinuousLinearMap.ext fun f ↦ (h (R f)).unique ?_⟩
  · convert h f using 1
    funext ι
    exact DFunLike.congr_fun (hR ι Φ).1 f
  · convert h f using 1
    funext ι
    exact DFunLike.congr_fun (hR ι Φ).2 f

/-- **An expansion by a family mapping `V` to a closed subspace `W` maps `V` to `W`**, at a
quadruple admissible on the torus (Core, `def:unit-walks`(iii): the operators of the unit lattice
act between data with values in `𝔤^c`, since their terms do): the partial sums lie in `W`. -/
theorem IsExpansion.mapsTo {V : Set E₁} {W : Submodule ℂ E₂} (h : F.IsExpansion Φ K)
    (hF : F.MapsToOn 𝔔 V W) (hΦ : WalkFamilies.Admissible hD RW 𝔔 Set.univ Φ)
    (hW : IsClosed (W : Set E₂)) : Set.MapsTo K V W := fun f hf ↦
  hW.mem_of_tendsto (h f) (Filter.Eventually.of_forall fun _ ↦
    W.sum_mem fun ι _ ↦ hF ι Φ (hΦ.mono (Set.subset_univ _)) hf)

end Expansion

end WalkTermFamily

/-! ### Families depending on a parameter -/

namespace ParamWalkTermFamily

variable {X : Type*}

/-- **A family which does not depend on the parameter.** -/
@[simps]
def const (F : WalkTermFamily hD RW N E₁ E₂) : ParamWalkTermFamily X hD RW N E₁ E₂ where
  Idx := F.Idx
  walk := F.walk
  bound _ := F.bound
  term _ := F.term

@[simp]
theorem eval_const (F : WalkTermFamily hD RW N E₁ E₂) (x : X) :
    (const F : ParamWalkTermFamily X hD RW N E₁ E₂).eval x = F :=
  rfl

/-- **The union of two families depending on a parameter**, indexed by the sum of the index
types. -/
@[simps]
def union (F F' : ParamWalkTermFamily X hD RW N E₁ E₂) : ParamWalkTermFamily X hD RW N E₁ E₂ where
  Idx := F.Idx ⊕ F'.Idx
  walk := Sum.elim F.walk F'.walk
  bound x := Sum.elim (F.bound x) (F'.bound x)
  term x := Sum.elim (F.term x) (F'.term x)

theorem eval_union (F F' : ParamWalkTermFamily X hD RW N E₁ E₂) (x : X) :
    (F.union F').eval x = (F.eval x).union (F'.eval x) :=
  rfl

/-- **The products of two families depending on a parameter** (`WalkTermFamily.comp` at each
parameter): the index set and the walks, which are those of the linked pairs, do not depend on
the parameter. -/
@[simps]
def comp (c : ℝ) (F : ParamWalkTermFamily X hD RW N E₂ E₃)
    (F' : ParamWalkTermFamily X hD RW N E₁ E₂) : ParamWalkTermFamily X hD RW N E₁ E₃ where
  Idx := {q : F.Idx × F'.Idx // (F.walk q.1).Linked (F'.walk q.2)}
  walk q := RWalk.compose q.2
  bound x q := c * F.bound x q.1.1 * F'.bound x q.1.2
  term x q Φ := (F.term x q.1.1 Φ).comp (F'.term x q.1.2 Φ)

theorem eval_comp (c : ℝ) (F : ParamWalkTermFamily X hD RW N E₂ E₃)
    (F' : ParamWalkTermFamily X hD RW N E₁ E₂) (x : X) :
    (F.comp c F').eval x = (F.eval x).comp c (F'.eval x) :=
  rfl

/-- **The products along the chains of a family depending on a parameter**
(`WalkTermFamily.chains` at each parameter): the index set and the walks, which are those of the
chains of linked indices, do not depend on the parameter. -/
@[simps]
def chains (c : ℝ) (F : ParamWalkTermFamily X hD RW N E E) : ParamWalkTermFamily X hD RW N E E where
  Idx := Chains F.walk
  walk j := chainRW F.walk j.1 j.2.1 j.2.2
  bound x j := c ^ (j.1.length - 1) * (j.1.map (F.bound x)).prod
  term x j Φ := chainProd (F.term x) j.1 Φ

theorem eval_chains (c : ℝ) (F : ParamWalkTermFamily X hD RW N E E) (x : X) :
    (F.chains c).eval x = (F.eval x).chains c :=
  rfl

variable [TopologicalSpace X] {s : Set X}

/-- The terms of the union are continuous on `s` if those of the two families are. -/
theorem continuousOn_union_term {F F' : ParamWalkTermFamily X hD RW N E₁ E₂}
    (h : ∀ ι Φ, ContinuousOn (fun x ↦ F.term x ι Φ) s)
    (h' : ∀ ι Φ, ContinuousOn (fun x ↦ F'.term x ι Φ) s) :
    ∀ ι Φ, ContinuousOn (fun x ↦ (F.union F').term x ι Φ) s
  | .inl ι, Φ => h ι Φ
  | .inr ι, Φ => h' ι Φ

/-- The terms of the products are continuous on `s` if those of the two families are. -/
theorem continuousOn_comp_term {c : ℝ} {F : ParamWalkTermFamily X hD RW N E₂ E₃}
    {F' : ParamWalkTermFamily X hD RW N E₁ E₂} (h : ∀ ι Φ, ContinuousOn (fun x ↦ F.term x ι Φ) s)
    (h' : ∀ ι Φ, ContinuousOn (fun x ↦ F'.term x ι Φ) s) (q : (F.comp c F').Idx) (Φ : Quad S N) :
    ContinuousOn (fun x ↦ (F.comp c F').term x q Φ) s :=
  (h q.1.1 Φ).clm_comp (h' q.1.2 Φ)

/-- The product along a list of terms continuous on `s` is continuous on `s`. -/
theorem _root_.CoreLean.WalkFamilies.continuousOn_chainProd {I : Type*}
    {T : X → I → Quad S N → E →L[ℂ] E} (h : ∀ ι Φ, ContinuousOn (fun x ↦ T x ι Φ) s)
    (Φ : Quad S N) : ∀ l : List I, ContinuousOn (fun x ↦ chainProd (T x) l Φ) s
  | [] => continuousOn_const
  | ι :: l => (h ι Φ).clm_comp (continuousOn_chainProd h Φ l)

/-- The terms of the products along the chains are continuous on `s` if those of the family
are. -/
theorem continuousOn_chains_term {c : ℝ} {F : ParamWalkTermFamily X hD RW N E E}
    (h : ∀ ι Φ, ContinuousOn (fun x ↦ F.term x ι Φ) s) (j : (F.chains c).Idx) (Φ : Quad S N) :
    ContinuousOn (fun x ↦ (F.chains c).term x j Φ) s :=
  continuousOn_chainProd h Φ j.1

end ParamWalkTermFamily

end CoreLean.WilsonLoop
