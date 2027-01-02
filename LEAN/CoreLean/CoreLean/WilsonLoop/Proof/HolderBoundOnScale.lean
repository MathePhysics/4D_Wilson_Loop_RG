module

public import CoreLean.WilsonLoop.Core.DivergenceForm
public import CoreLean.WilsonLoop.Core.SiteNeighbourhood
import CoreLean.SupportContinuation
import CoreLean.WilsonLoop.Core.CutoffForms

/-!
# Transported Hölder bounds at a larger scale and on a larger set of second sites

## Main statements

* `HolderBoundOn.of_le_scale` passes from the scale `s` to a larger scale `s'`. The pairs
  beyond `s` are bounded by the supremum over the sites whose cell lies in the set.
* `HolderBoundOn.of_local` passes from a set of second sites to a larger one which agrees
  with it near the first sites.

## Implementation notes

`HolderBoundOn.of_scale_le` is the opposite change of scale and keeps the constant. Here the
constant grows with the ratio `s' / s`, so the lemma is useful for comparable scales.

## References

Core `eq:holder`, `eq:local-divergence-size`. Supplement `eq:cut-holder`.
-/

public section

open Finset
open scoped Matrix.Norms.L2Operator

namespace CoreLean.WilsonLoop

open Blocks LatticePaths

/-- **Locality in the second endpoint** of Core `eq:local-divergence-size`.
For cells with offsets in `[0, 2]` in each coordinate, a bound on pairs from `Y`
into `Z` suffices for pairs from `Y` into `X` if `Z` contains the part of `X` within
`s + 2` steps of `Y`. The same shortest path is tested in both bounds. -/
theorem HolderBoundOn.of_local {N n : ℕ} [NeZero n] {U : Config N n}
    {X Y Z : Finset (Site n)} {s : ℕ} {ι : Type*} {cell : ι → Set (Fin 4 → ℤ)}
    {f : ι → Form0 N n} {c β : ℝ} (h : HolderBoundOn U Z Y s cell f c β)
    (hcell : ∀ i, ∀ o ∈ cell i, ∀ ν, o ν ∈ Set.Icc 0 2)
    (hZ : X ∩ siteNbhd Y (s + 2) ⊆ Z) :
    HolderBoundOn U X Y s cell f c β := by
  intro i x x' γ hx hx' hγ h0 hd hbox
  have hx'Z : x' ∈ Z := by
    refine hZ (mem_inter.mpr ⟨hx', mem_siteNbhd.mpr ⟨x, hx, ?_⟩⟩)
    rw [dinf_comm]
    exact (dinf_le_d1 x x').trans (hd.trans (Nat.le_add_right _ 2))
  refine h i x x' γ hx hx'Z hγ h0 hd fun z hz ↦ ?_
  exact hZ (mem_inter.mpr ⟨hbox z hz,
    siteNbhd_mono (singleton_subset_iff.mpr hx) (Nat.add_le_add_right hd 2)
      (ofs_mem_siteNbhd_of_mem_boxHull (hcell i) hz)⟩)

variable {N n : ℕ} [NeZero n] {U : Config N n} {X T : Finset (Site n)} {s : ℕ} {ι : Type*}
  {cell : ι → Set (Fin 4 → ℤ)} {f : ι → Form0 N n} {c β : ℝ}

/-- **The Hölder bound at a larger scale** (Core `eq:holder`), for a gauge field and a family
bounded by `M` at the sites of both sets whose cell lies in `X`. The pairs at most `s` apart
use the given bound, and the pairs between `s` and `s'` the supremum, as at the end of the
proof of Supplement `eq:cut-holder`. The opposite direction is `HolderBoundOn.of_scale_le`. -/
theorem HolderBoundOn.of_le_scale (hU : U.IsGaugeField) {s' : ℕ} {M : ℝ}
    (h : HolderBoundOn U X T s cell f c β) (hc : 0 ≤ c) (hβ : 0 ≤ β)
    (hs : 0 < s) (hss : s ≤ s')
    (hT : ∀ i, ∀ x ∈ T, (∀ o ∈ cell i, ofs x o ∈ X) → ‖f i x‖ ≤ M)
    (hX : ∀ i, ∀ x ∈ X, (∀ o ∈ cell i, ofs x o ∈ X) → ‖f i x‖ ≤ M) :
    HolderBoundOn U X T s' cell f ((c + 2 * M) * ((s' : ℝ) / s) ^ β) β := by
  intro i x x' γ hx hx' hγ h0 hd hbox
  -- The box of the pair contains both cells.
  have hfx : ‖f i x‖ ≤ M := hT i x hx fun o ho ↦ hbox o (subset_boxHull _ (Or.inl ho))
  have hfx' : ‖f i x'‖ ≤ M := hX i x' hx' fun o ho ↦ by
    have h := hbox _ (subset_boxHull _ (Or.inr (Set.vadd_mem_vadd_set ho)))
    rwa [vadd_eq_add, ← ofs_ofs, ofs_displacement] at h
  have hM : 0 ≤ M := (norm_nonneg _).trans hfx
  have hs₀ : (0 : ℝ) < s := by exact_mod_cast hs
  have hs' : (0 : ℝ) < s' := by exact_mod_cast hs.trans_le hss
  have hsplit : ((s' : ℝ) / s) ^ β * ((d1 x x' : ℝ) / s') ^ β = ((d1 x x' : ℝ) / s) ^ β := by
    rw [← Real.mul_rpow (by positivity) (by positivity)]
    congr 1
    field_simp
  rw [mul_assoc, hsplit]
  rcases le_or_gt (d1 x x') s with hle | hlt
  · exact (h i x x' γ hx hx' hγ h0 hle hbox).trans
      (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  · have hone : 1 ≤ ((d1 x x' : ℝ) / s) ^ β :=
      Real.one_le_rpow ((one_le_div₀ hs₀).mpr (by exact_mod_cast hlt.le)) hβ
    calc ‖Ad (U.hol γ) (f i x') - f i x‖ ≤ ‖f i x'‖ + ‖f i x‖ := by
          refine (norm_sub_le _ _).trans_eq ?_
          rw [SupportCont.opNorm_Ad_unitary (hol_isU hU γ)]
      _ ≤ c + 2 * M := by linarith
      _ ≤ _ := le_mul_of_one_le_right (by positivity) hone

end CoreLean.WilsonLoop
