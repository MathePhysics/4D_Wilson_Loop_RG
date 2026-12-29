module

public import CoreLean.CoverFibre
public import CoreLean.CoverPair
public import CoreLean.DT1

/-!
# Families of terms which agree on the small domains — `eq:small-domain-agreement`

The hypothesis of Core `lem:polarisation-covering` and `cor:infinite-volume-coefficient` on the
families of regular terms of a torus `𝕋` and of a torus `𝕋'` which covers it: they agree on the
domains of `𝕋'` which are small in `𝕋`.  [WL] `lem:infinite-volume`(ii) says that the families of
the steps on two tori of the chain `𝔗_∞` do.

## Main definitions

* `CoreLean.Cover.AgreeOnSmallDomains`: two families of terms agree on the small domains, as
  upstream's `polarisation_covering` and `infinite_volume_coefficient` take it.

## References

* Core `lem:polarisation-covering`, `eq:small-domain-agreement`, `cor:infinite-volume-coefficient`.
* [WL] `lem:infinite-volume`(ii).
-/

@[expose] public section

open Set

noncomputable section

namespace CoreLean

namespace Cover

open Lattices SeqDom RetainedSmallField

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {hG : G.LieInput} {S S' : SeqDom} {d : ℕ}

/-- **Two families of terms agree on the small domains** (Core `lem:polarisation-covering`,
`eq:small-domain-agreement`): for a torus `𝕋'` which covers `𝕋`, with the covering map `π`, and for
every domain `X'` of `𝐃_j` on `𝕋'` which is the image of a set in a cube of side less than `ℓ_𝕋/2`,
the set `πX'` is a domain of `𝐃_j` on `𝕋`, and `𝐄'(X', q ∘ π, z') = 𝐄(πX', q, πz')` for the points
`z'` of `T^{(j)}` in `X'` and the pairs `q` of `𝔘^c_j(πX'; α₀, α₁)` whose pull-back `q ∘ π` lies in
`𝔘^c_j(X'; α₀, α₁)`.  It is the form in which upstream's `polarisation_covering` and
`infinite_volume_coefficient` take the agreement; that `π` is injective on `X'`, which the Core
adds, is not used there. -/
def AgreeOnSmallDomains (hc : IsCover S S' d) (Q : PairSetting hG S) (Q' : PairSetting hG S')
    (j : ℕ) (α₀ α₁ : ℝ) (E : TermFamily (N := N) S) (E' : TermFamily (N := N) S') : Prop :=
  ∀ X' : Set (Tor (ellT S'.L S'.mT)), IsLocDomain S' j X' →
    SmallIn (ellT S'.L S'.mT) (ellT S.L S.mT) X' →
    IsLocDomain S j (torCovT (coverMul hc) '' X') ∧
    ∀ z' ∈ S'.TL j ∩ X', ∀ q ∈ pairSpace₂ Q j (torCovT (coverMul hc) '' X') α₀ α₁,
      pullPair hc X' q ∈ pairSpace₂ Q' j X' α₀ α₁ →
      E' X' (pullPair hc X' q) z' =
        E (torCovT (coverMul hc) '' X') q (torCovT (coverMul hc) z')

/-- Families which agree on the small domains agree there with smaller constants `α₀, α₁`
(`pairSpace_mono`). -/
theorem AgreeOnSmallDomains.mono {hc : IsCover S S' d} {Q : PairSetting hG S}
    {Q' : PairSetting hG S'} {j : ℕ} {α₀ α₁ α₀' α₁' : ℝ} {E : TermFamily (N := N) S}
    {E' : TermFamily (N := N) S'} (h : AgreeOnSmallDomains hc Q Q' j α₀ α₁ E E') (h0 : α₀' ≤ α₀)
    (h1 : α₁' ≤ α₁) : AgreeOnSmallDomains hc Q Q' j α₀' α₁' E E' := fun X' hX' hs ↦
  ⟨(h X' hX' hs).1, fun z' hz' q hq hq' ↦
    (h X' hX' hs).2 z' hz' q (pairSpace_mono h0 h1 hq) (pairSpace_mono h0 h1 hq')⟩

end Cover

end CoreLean
