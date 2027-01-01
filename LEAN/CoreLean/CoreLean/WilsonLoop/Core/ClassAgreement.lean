module

public import CoreLean.WilsonLoop.Core.SmallDomainAgreement

/-!
# Agreement of families of terms on small domains, on classes of pairs

Core `eq:small-domain-agreement` compares two families of terms on a torus and on a covering torus
at the pairs of the spaces `𝔘^c_j(X; α₀, α₁)` (`Cover.AgreeOnSmallDomains`). The terms of the second
family (Core `def:derived-terms`) are given on smaller classes of pairs only, and their comparison
is known only there. `Cover.AgreeOnClasses` is the comparison on two arbitrary classes.

## Main definitions

* `CoreLean.Cover.AgreeOnClasses`: two families of terms agree on the small domains, at the pairs of
  two classes.

## Main statements

* `CoreLean.Cover.agreeOnClasses_pairSpace_iff`: on the spaces it is `AgreeOnSmallDomains`.
* `CoreLean.Cover.AgreeOnClasses.mono`: it passes to smaller classes.

## References

Core `lem:polarisation-covering`, `eq:small-domain-agreement`, `def:derived-terms`.
-/

@[expose] public section

open Set

noncomputable section

namespace CoreLean

namespace Cover

open Lattices SeqDom RetainedSmallField

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {hG : G.LieInput} {S S' : SeqDom} {d : ℕ}

/-- **Two families of terms agree on the small domains at the pairs of two classes** (Core
`eq:small-domain-agreement`, for the classes `𝒮` on `𝕋` and `𝒮'` on the covering torus `𝕋'`): for
every domain `X'` of `𝐃_j` on `𝕋'` which is the image of a set in a cube of side less than `ℓ_𝕋/2`,
the set `πX'` is a domain of `𝐃_j` on `𝕋`, and `𝐄'(X', q ∘ π, z') = 𝐄(πX', q, πz')` for the points
`z'` of `T^{(j)}` in `X'` and the pairs `q ∈ 𝒮(πX')` with `q ∘ π ∈ 𝒮'(X')`.

With the classes `F.dom.set`, `F'.dom.set` of two families of old terms it is the hypothesis on the
agreement in `CoveringProperty`; with the spaces `𝔘^c_j(·; α₀, α₁)` it is `AgreeOnSmallDomains`. -/
def AgreeOnClasses (hc : IsCover S S' d) (j : ℕ)
    (𝒮 : ∀ X : Set (Tor (ellT S.L S.mT)), Set (PairOn (N := N) S X))
    (𝒮' : ∀ X : Set (Tor (ellT S'.L S'.mT)), Set (PairOn (N := N) S' X))
    (E : TermFamily (N := N) S) (E' : TermFamily (N := N) S') : Prop :=
  ∀ X' : Set (Tor (ellT S'.L S'.mT)), IsLocDomain S' j X' →
    SmallIn (ellT S'.L S'.mT) (ellT S.L S.mT) X' →
    IsLocDomain S j (torCovT (coverMul hc) '' X') ∧
    ∀ z' ∈ S'.TL j ∩ X', ∀ q ∈ 𝒮 (torCovT (coverMul hc) '' X'),
      pullPair hc X' q ∈ 𝒮' X' →
      E' X' (pullPair hc X' q) z' =
        E (torCovT (coverMul hc) '' X') q (torCovT (coverMul hc) z')

/-- The agreement at all pairs of the spaces `𝔘^c_j(X; α₀, α₁)` is the agreement on the classes of
these spaces. -/
theorem agreeOnClasses_pairSpace_iff {hc : IsCover S S' d} {Q : PairSetting hG S}
    {Q' : PairSetting hG S'} {j : ℕ} {α₀ α₁ : ℝ} {E : TermFamily (N := N) S}
    {E' : TermFamily (N := N) S'} :
    AgreeOnClasses hc j (fun X ↦ pairSpace₂ Q j X α₀ α₁) (fun X ↦ pairSpace₂ Q' j X α₀ α₁) E E' ↔
      AgreeOnSmallDomains hc Q Q' j α₀ α₁ E E' :=
  Iff.rfl

omit [NeZero N] in
/-- Families which agree on two classes agree on smaller classes. -/
theorem AgreeOnClasses.mono {hc : IsCover S S' d} {j : ℕ}
    {𝒮 𝒯 : ∀ X : Set (Tor (ellT S.L S.mT)), Set (PairOn (N := N) S X)}
    {𝒮' 𝒯' : ∀ X : Set (Tor (ellT S'.L S'.mT)), Set (PairOn (N := N) S' X)}
    {E : TermFamily (N := N) S} {E' : TermFamily (N := N) S'} (h : AgreeOnClasses hc j 𝒮 𝒮' E E')
    (h𝒯 : ∀ X, 𝒯 X ⊆ 𝒮 X) (h𝒯' : ∀ X, 𝒯' X ⊆ 𝒮' X) : AgreeOnClasses hc j 𝒯 𝒯' E E' :=
  fun X' hX' hs ↦ ⟨(h X' hX' hs).1, fun z' hz' q hq hq' ↦
    (h X' hX' hs).2 z' hz' q (h𝒯 _ hq) (h𝒯' _ hq')⟩

end Cover

end CoreLean
