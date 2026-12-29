module

public import CoreLean.WilsonLoop.Core.DeterminingSet
public import CoreLean.WilsonLoop.Core.LocalisedSequence
public import CoreLean.WilsonLoop.Core.MinimalSequenceDepth
public import CoreLean.WilsonLoop.Core.OuterLayerBonds
public import CoreLean.WilsonLoop.Core.SmallerSupport

/-!
# The collar of a localised sequence

Core `lem:localised-background` (`Continuum Limit Drafts/BALABAN_CORE.tex`) compares the
background of a sequence of domains with that of a second sequence on a smaller support `Y`, away
from the set `S` of the bonds of the layers of the second sequence near the complement of `Y`
(`DomainSeq.collarBonds`).  This file has the geometry of the setting of the lemma
(`MinimiserConstants.IsLocalisedBackgroundSetting`, `Core/SmallerSupport.lean`) which does not
depend on the fields:

* the first property of the lemma for the sequence localised to `Y` (`def:localised-sequence`):
  its layers differ from those of the sequence only within `20 M_c a_p` of the complement of `Y`,
  `p` its order;
* the points of (ii) and (iii) of the lemma, from their `ℓ^∞`-distance to the complement of `Y`.

## Main statements

* `CoreLean.WilsonLoop.DomainSeq.layerBonds_localisedSeq_sdiff_subset`: the first property.
* `CoreLean.WilsonLoop.DomainSeq.collarDistGE_of_distGE`, `DomainSeq.IsDeep.of_distGE`: a point of
  a sequence of order at most `n + 1` at the `ℓ^∞`-distance `(d + 2) a_{n+1} + r` from the
  complement of `Y` has `d'(y, S) ≥ d`.

## References

* Core, `lem:localised-background` and its proof, `def:localised-sequence`,
  `def:minimal-sequence` and the remark after it, `def:distance`.
-/

@[expose] public section

noncomputable section

open Finset

namespace CoreLean

namespace WilsonLoop

open Blocks

namespace DomainSeq

variable {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} (D : DomainSeq S e he R)

/-! ### The first property for a localised sequence -/

section Localised

variable (eMc M₁ : ℕ) (X : Finset (Site S.size)) {heMc : eMc ≤ S.mT} {heMc_le : eMc ≤ e}
  {hR : 27 ≤ R} {p : ℕ} {hp : p ≤ S.k}

/-- **The first property of `lem:localised-background` for a localised sequence** (Core, the
proof of `prop:boundary-change`(i), "the localised sequence has the first property", with the
remark after `def:minimal-sequence`): for a sequence of order at most `p` and `M₁ ≤ M_c`, a bond
of a layer of the sequence localised to `X` of the order `p` (`def:localised-sequence`) which is
not a bond of that layer of the sequence has an end within `20 M_c a_p` of the complement of `X`.

Such a bond of the layer `i` has an end in `Ω_{i+1}` which is not in `Ω_{i+1}(X)`.  So `i < p`,
and the end is not at the depth `t_{i+1} ≤ 20 M_c a_{i+1}` of `Ω_{i+1}(X)` from the complement of
`X` (`mem_minimalDomain_of_distGE`, `minimalDepth_le_twenty_mul`). -/
theorem layerBonds_localisedSeq_sdiff_subset (hM₁ : M₁ ≤ S.L ^ eMc) (hD : D.Ω (p + 1) = ∅)
    (i : ℕ) (hi : i ≤ S.k) :
    (D.localisedSeq eMc M₁ X heMc heMc_le hR p hp).layerBonds i hi \ D.layerBonds i hi ⊆
      S.bondsMeeting i hi (siteNbhd Xᶜ (20 * S.L ^ eMc * S.L ^ p)) := by
  intro b hb
  rw [mem_sdiff] at hb
  -- an end in `Ω_{i+1}` outside `Ω_{i+1} ∩ Ω_{i+1}(X)`, near the complement of `X`
  obtain ⟨y, hy, hyΩ, hy'⟩ :=
    exists_end_mem_sdiff_of_notMem_layerBonds (fun _ h ↦ localisedSeq_Ω_subset i h) hb.1 hb.2
  have hip : i + 1 ≤ p := by
    by_contra hlt
    exact notMem_empty _ (hD ▸ D.Ω_anti (by omega) hyΩ)
  rw [localisedSeq_Ω_of_le hip, mem_inter, not_and] at hy'
  have hyX := siteNbhd_mono Subset.rfl ((minimalDepth_le_twenty_mul hM₁ (i + 1)).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right S.L_pos hip)))
    (mem_siteNbhd_of_notMem_minimalDomain (by omega) (hy' hyΩ))
  rw [Scales.mem_bondsMeeting]
  rcases hy with rfl | rfl
  exacts [.inl hyX, .inr hyX]

end Localised

/-! ### The points far from the complement of the support -/

variable [NeZero R] {D} {Y : Finset (Site S.size)} {r n d : ℕ}

/-- **`d'(y, S) ≥ d` far from the complement of `Y`** (Core, `lem:localised-background`,
`def:distance`): for a sequence of order at most `n + 1`, a site `y` at the `ℓ^∞`-distance
`d a_{n+1} + r + a_{n+1}` from the complement of `Y` has the weighted distance `d'(y, S) ≥ d` to
the bonds of the layers with an end within `r` of the complement of `Y`
(`DomainSeq.collarBonds`).  The ends of these bonds are within `r + a_{n+1}` of the complement of
`Y`, and the weights of the distance are at least `a_{n+1}⁻¹` (`dinf_div_pow_le_siteDist`). -/
theorem collarDistGE_of_distGE (hΩ : D.Ω (n + 2) = ∅) {y : Site S.size}
    (h : DistGE (d * S.L ^ (n + 1) + r + S.L ^ (n + 1)) Yᶜ {y}) :
    D.CollarDistGE Y r d y := by
  intro j hj b hb z hz
  rw [mem_collarBonds] at hb
  -- the layer is one of `Γ_0, …, Γ_{n+1}`
  have hjn : j ≤ n + 1 := by
    by_contra hlt
    rcases (D.mem_layerBonds.1 hb.1).1 with h' | h' <;>
      exact notMem_empty _ (hΩ ▸ D.Ω_anti (by omega) h')
  obtain ⟨y', hy', hzy'⟩ := mem_siteNbhd.1
    (siteNbhd_siteNbhd_subset _ _ _ (S.centre_mem_siteNbhd_of_mem_bondsMeeting hb.2 hz))
  have hpow : S.L ^ j ≤ S.L ^ (n + 1) := Nat.pow_le_pow_right S.L_pos hjn
  have hdist := h y' hy' y (mem_singleton_self y)
  have htri := dinf_triangle y' ((S.cells j hj).centre z) y
  rw [dinf_comm y' ((S.cells j hj).centre z), dinf_comm ((S.cells j hj).centre z) y] at htri
  have hle : d * S.L ^ (n + 1) ≤ dinf y ((S.cells j hj).centre z) := by omega
  have hpos : (0 : ℝ) < (S.L : ℝ) ^ (n + 1) := pow_pos (Nat.cast_pos.2 S.L_pos) _
  refine le_trans ?_ (D.dinf_div_pow_le_siteDist hΩ y _)
  rw [le_div_iff₀ hpos]
  exact_mod_cast hle

/-- **The points of `lem:localised-background`(ii) far from the complement of `Y`** (Core): for a
sequence of order at most `n + 1`, a point of `Y ∩ Ω_n` at the `ℓ^∞`-distance
`d a_{n+1} + r + 2 a_{n+1}` from the complement of `Y` is a point of (ii) with `d'(y, S) ≥ d`
(`DomainSeq.IsDeep`): the centre `y` of its block, a cell of the scale `n` or `n + 1`, is within
`a_{n+1}` of it (`SmallFieldBlocks.dinf_bc_le`, `collarDistGE_of_distGE`). -/
theorem IsDeep.of_distGE (hΩ : D.Ω (n + 2) = ∅) {x : Site S.size} (hx : x ∈ Y)
    (hxΩ : x ∈ D.Ω n) (h : DistGE (d * S.L ^ (n + 1) + r + 2 * S.L ^ (n + 1)) Yᶜ {x}) :
    D.IsDeep Y r n d x := by
  have hsc : n ≤ D.toDomSeq.sc x := (D.toDomSeq.mem_iff _ _).1 hxΩ
  refine ⟨hx, hsc, collarDistGE_of_distGE hΩ ?_⟩
  -- the block of `x` is a cell of a scale `≤ n + 1`
  have hsc' : D.toDomSeq.sc x ≤ n + 1 := by
    by_contra hlt
    have hmem : x ∈ D.Ω (n + 2) :=
      D.Ω_anti (by omega) ((D.toDomSeq.mem_iff _ _).2 le_rfl)
    exact notMem_empty x (hΩ ▸ hmem)
  have hbc : dinf x (SmallFieldBlocks.bc D.toDomSeq x) ≤ (S.L ^ D.toDomSeq.sc x - 1) / 2 :=
    SmallFieldBlocks.dinf_bc_le D.toDomSeq x
  have hpow : S.L ^ D.toDomSeq.sc x ≤ S.L ^ (n + 1) := Nat.pow_le_pow_right S.L_pos hsc'
  intro y' hy' z hz
  rw [mem_singleton] at hz
  subst hz
  have hdist := h y' hy' x (mem_singleton_self x)
  have htri := dinf_triangle y' (SmallFieldBlocks.bc D.toDomSeq x) x
  rw [dinf_comm (SmallFieldBlocks.bc D.toDomSeq x) x] at htri
  omega

end DomainSeq

end WilsonLoop

end CoreLean

end
