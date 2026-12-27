module

public import CoreLean.WilsonLoop.Core.ChainSupports
public import CoreLean.WilsonLoop.Core.JoinSequence

/-!
# The support `𝖸 ∩ W` of the sequence of `lem:join-plaquettes`

In the proof of `lem:join-plaquettes` (Core, `Continuum Limit Drafts/BALABAN_CORE.tex`, "The
sequence") the set `W_𝖸 = 𝖸 ∩ W` is a support of the sequence
`Ω^𝖸_i = Ω_i ∩ Ω_{min{i, i₀}}(𝖸)` (`CoreLean.WilsonLoop.DomainSeq.joinSeq`): "the points within the
distance `R₂ M₁ a₁` of `Ω₁` lie in `W`, and those within this distance of `Ω₁(𝖸)` lie in `𝖸`, by
the remark after `def:minimal-sequence`".

## Main definitions

* `CoreLean.WilsonLoop.DomainSeq.Support.joinInter`: the support `𝖸 ∩ W` of `Ω^𝖸`.

## Implementation notes

As for the localised sequences (`CoreLean.WilsonLoop.DomainSeq.Support.localisedInter`), `𝖸` is a
support of the minimal sequence of `𝖸` of the order `i₀` (`minimalSeqSupport`), whose first domain
contains that of `Ω^𝖸`, and `W` one of `Ω^𝖸`, whose first domain lies in `Ω₁`.  The set `𝖸` is a
union of cubes of the side `L M_c`, as a union of cubes of `π^{M_c}_{i₀}`, `i₀ ≥ 1`, is.

## References

* Core, `lem:join-plaquettes` and its proof ("The sequence"), `def:support`, the remark after
  `def:minimal-sequence`.
-/

@[expose] public section

open Finset

noncomputable section

namespace CoreLean

namespace WilsonLoop

namespace DomainSeq.Support

variable {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} {D : DomainSeq S e he R} {eM₁ : ℕ}
  {heM₁ : eM₁ ≤ S.mT + S.k} {R₂ : ℕ}

/-- **The part in `𝖸` of a support is a support of the sequence of `lem:join-plaquettes`** (Core,
the proof of `lem:join-plaquettes`, "The sequence": "`W_𝖸 ≔ 𝖸 ∩ W` is a support of it"): the
intersection of `𝖸`, a support of the minimal sequence of `𝖸` of the order `i₀`
(`minimalSeqSupport`), with a support `W` of the given sequence. -/
def joinInter (W : D.Support eM₁ heM₁ R₂) {eMc M₁ : ℕ} {Y : Finset (Site S.size)} {i₀ : ℕ}
    {heMc : eMc ≤ S.mT} {heMc_le : eMc ≤ e} {hR : 27 * S.L ^ eMc ≤ R * S.L ^ e} {hi₀ : 1 ≤ i₀}
    {hK : D.JoinCollar eMc M₁ Y i₀} (hi₀k : i₀ ≤ S.k) {hg : eMc + 1 ≤ S.mT + S.k}
    (hY : (S.grid (eMc + 1) hg).IsUnion Y) (he₁ : eM₁ ≤ eMc + 1) (hM₁ : 0 < M₁)
    (hR₂ : R₂ * S.L ^ eM₁ ≤ S.L ^ eMc) :
    (D.joinSeq eMc M₁ Y i₀ heMc heMc_le hR hi₀ hK).Support eM₁ heM₁ R₂ :=
  ((minimalSeqSupport (heMc := heMc) (hn := hi₀k) (hY.of_dvd (Scales.grid_side_dvd _ _ he₁))
      (fun _ ↦ hY) hM₁ hR₂).ofΩOneSubset (joinSeq_Ω_one_subset_minimalSeq hi₀k)).inter
    (W.ofΩOneSubset (joinSeq_Ω_subset 1))

/-- The sites of the support `joinInter` are `𝖸 ∩ W`. -/
@[simp]
theorem joinInter_sites (W : D.Support eM₁ heM₁ R₂) {eMc M₁ : ℕ} {Y : Finset (Site S.size)}
    {i₀ : ℕ} {heMc : eMc ≤ S.mT} {heMc_le : eMc ≤ e} {hR : 27 * S.L ^ eMc ≤ R * S.L ^ e}
    {hi₀ : 1 ≤ i₀} {hK : D.JoinCollar eMc M₁ Y i₀} (hi₀k : i₀ ≤ S.k)
    {hg : eMc + 1 ≤ S.mT + S.k} (hY : (S.grid (eMc + 1) hg).IsUnion Y) (he₁ : eM₁ ≤ eMc + 1)
    (hM₁ : 0 < M₁) (hR₂ : R₂ * S.L ^ eM₁ ≤ S.L ^ eMc) :
    (W.joinInter (heMc := heMc) (heMc_le := heMc_le) (hR := hR) (hi₀ := hi₀) (hK := hK) hi₀k hY
      he₁ hM₁ hR₂).sites = Y ∩ W.sites :=
  rfl

end DomainSeq.Support

end WilsonLoop

end CoreLean
