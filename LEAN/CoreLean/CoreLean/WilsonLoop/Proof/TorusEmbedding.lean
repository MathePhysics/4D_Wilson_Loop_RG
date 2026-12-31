module

public import CoreLean.WilsonLoop.Proof.TorusCover
public import CoreLean.WilsonLoop.Proof.TorusCondition

/-!
# Sets which embed in a torus

[WL] (after `lem:torus-condition`): "A cluster `Γ` *embeds* in `T` if its dependence set, the
`R^{(k)}_D`-neighbourhood of its network, has diameter less than `ι_{T,k}/4`; the covering map of a
torus `T' ∈ 𝔗` over `T` is then injective on its lifts". The same definition applies to a group
(with its domain in the place of the network), to a local term (with its cluster), and to the
localisation domains of `lem:action-two-tori`. This file states it for a set of fine sites, the
network, and proves the two facts [WL] uses: a set which embeds lifts isometrically to every
cover, as a small shift (`LocalShift`) of the type used by the Core; and
under the torus condition a set which does not embed is large (the proof of
`prop:torus-consistency`(iii), the clusters of `Ψ⁰_∘(M)`).

## Main definitions

* `CubeSystem.dependenceSet C k S`: the `R^{(k)}_D`-neighbourhood of `S`, in fine sites.
* `CubeSystem.Embeds C k S`: its diameter is less than `ι_{T,k}/4`.

## Main statements

* `CubeSystem.embeds_iff`: `S` embeds iff `16 diam < ℓ_𝕋` for its dependence set, in fine
  sites: the condition does not depend on the scale in whose units it is read.
* `CubeSystem.Embeds.exists_localShift`: every part of the dependence set of a set which embeds
  lifts to every cover, as a small shift with the vector `0` which is a section of the covering
  map and isometric.
* `CubeSystem.Embeds.exists_localShift_onTorus`: the same for the tori `C.onTorus m` of the Core.
* `CubeSystem.torusMargin_mul_pow_le_eight_mul_dinfDiam_of_not_embeds`: under
  `16 L R^{(k)}_D ≤ ι_{T,k}`, a set which does not embed has diameter at least `ι_{T,k}/8`;
  `TubeSetting.torusMargin_mul_pow_le_eight_mul_dinfDiam_of_not_embeds` at the scales of a run,
  by `lem:torus-condition`. Conversely a set of diameter less than `ι_{T,k}/8` embeds
  (`CubeSystem.embeds_of_eight_mul_dinfDiam_lt`; `TubeSetting.embeds_singleton`).

## Implementation notes

* **Units.** The sets are sets of fine sites, of `ℓ^∞`-distance `dinf`, and one unit of the scale
  `k` is `L^k` fine units. The dependence range `R^{(k)}_D` is a real number in units of the scale
  `k`; the neighbourhood of radius `R^{(k)}_D L^k` is that of the integer radius
  `⌊R^{(k)}_D L^k⌋`, the distances being integers.
* **What is not claimed here.** `dependenceSet` is the neighbourhood of radius
  `CubeSystem.dependenceRange`, the numerical radius of `eq:dependence-range`. That the objects of
  the step `k + 1` depend only on the fields in it (the geometric half of `eq:dependence-range`) is
  a statement about the construction, not made here.

## References

* [WL] `eq:torus-margin`, `eq:dependence-range`, `lem:torus-condition`, the definition of
  "embeds" after it, `lem:action-two-tori`, `prop:torus-consistency`, `lem:locality`(i).
-/

@[expose] public section

open Finset

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks RetainedVariational

namespace CubeSystem

variable (C : CubeSystem)

/-- **The dependence set** ([WL] after `lem:torus-condition`): the `R^{(k)}_D`-neighbourhood of a
set `S` of fine sites (the network of an object of the step `k + 1`), with the numerical radius
`CubeSystem.dependenceRange k` of `eq:dependence-range` in units of the scale `k`.
`InsertionGroup.dependenceSet` uses the radius `8M` for the support of an insertion. -/
def dependenceSet (k : ℕ) (S : Finset (Site C.size)) : Finset (Site C.size) :=
  siteNbhd S ⌊C.dependenceRange k * (C.L : ℝ) ^ k⌋₊

/-- **A set embeds in the torus** at the scale `k` ([WL] after `lem:torus-condition`): its
dependence set has a diameter less than `ι_{T,k}/4`, in units of the scale `k`.
`InsertionGroup.Embeds` tests the comparison regions of [WL] `def:dressed-loop`(ii). -/
def Embeds (k : ℕ) (S : Finset (Site C.size)) : Prop :=
  (dinfDiam (C.dependenceSet k S) : ℝ) < C.torusMargin k * (C.L : ℝ) ^ k / 4

variable {C}

/-- The network lies in its [WL] `eq:dependence-range` neighbourhood. -/
theorem subset_dependenceSet (k : ℕ) (S : Finset (Site C.size)) : S ⊆ C.dependenceSet k S :=
  subset_siteNbhd _ _

/-- **Embedding does not depend on the units** ([WL]: "since `ι_{T,j} = L ι_{T,j+1}`, the
condition does not depend on the step in whose units it is read"): a set embeds iff sixteen times
the diameter of its dependence set is less than the side of the torus in fine sites. -/
theorem embeds_iff {k : ℕ} (hk : k ≤ C.mT + C.k) {S : Finset (Site C.size)} :
    C.Embeds k S ↔ 16 * dinfDiam (C.dependenceSet k S) < C.size := by
  rw [Embeds, C.torusMargin_mul_pow hk, div_div, lt_div_iff₀ (by norm_num), mul_comm]
  norm_cast

/-- **A set which embeds lifts isometrically to every cover** ([WL] after `lem:torus-condition`:
"the covering map of a torus `T' ∈ 𝔗` over `T` is then injective on its lifts"; `lem:locality`(i):
"the dependence set of `Γ` embeds isometrically in `T'`"): every part `Y` of its dependence set
(the domains of its terms) has a lift to the torus of side `n'`, `ℓ_𝕋 ∣ n'`, as a small shift
with the vector `0` (for any `d`), which is a section of the covering map and isometric on `Y`.
These shifts have the type with which the Core compares the families of two tori
(`StepFrame.FamiliesAgree`): the regular terms and the `𝐑`-terms of `lem:action-two-tori`. -/
theorem Embeds.exists_localShift {k : ℕ} (hk : k ≤ C.mT + C.k) {S : Finset (Site C.size)}
    (h : C.Embeds k S) {Y : Finset (Site C.size)} (hY : Y ⊆ C.dependenceSet k S) {n' : ℕ}
    [NeZero n'] (hd : C.size ∣ n') (d : ℕ) :
    ∃ τ : LocalShift C.size n' d (Y : Set (Site C.size)),
      (∀ x, criticalRegularPeriodReduction hd (τ.map x) = x) ∧
        ∀ x ∈ Y, ∀ y ∈ Y, dinf (τ.map x) (τ.map y) = dinf x y := by
  have h16 := (embeds_iff hk).1 h
  have hmono := dinfDiam_mono hY
  have h5 : 4 < C.size := by simpa using C.four_mul_pow_lt_size (Nat.zero_le C.k)
  exact LocalShift.exists_of_dinfDiam_lt hd (by omega) d

/-- The side of the torus divides the side of every larger torus of the Core. -/
theorem size_dvd_size_onTorus {m : ℕ} (h : C.mT ≤ m) : C.size ∣ (C.onTorus m h).size :=
  Nat.mul_dvd_mul_left 2 (Nat.pow_dvd_pow _ (Nat.add_le_add_right h C.k))

/-- **A set which embeds lifts to the tori of the Core** `C.onTorus m` (`CubeSystem.onTorus`, the
tori of the families compared by `StepFrame.FamiliesAgree`). -/
theorem Embeds.exists_localShift_onTorus {k : ℕ} (hk : k ≤ C.mT + C.k)
    {S : Finset (Site C.size)} (h : C.Embeds k S) {Y : Finset (Site C.size)}
    (hY : Y ⊆ C.dependenceSet k S) {m : ℕ} (hm : C.mT ≤ m) (d : ℕ) :
    ∃ τ : LocalShift C.size (C.onTorus m hm).size d (Y : Set (Site C.size)),
      (∀ x, criticalRegularPeriodReduction (size_dvd_size_onTorus hm) (τ.map x) = x) ∧
        ∀ x ∈ Y, ∀ y ∈ Y, dinf (τ.map x) (τ.map y) = dinf x y :=
  h.exists_localShift hk hY (size_dvd_size_onTorus hm) d

/-- The dependence set is at most `2 R^{(k)}_D` wider than the set. -/
theorem dinfDiam_dependenceSet_le (k : ℕ) (S : Finset (Site C.size)) :
    (dinfDiam (C.dependenceSet k S) : ℝ) ≤ dinfDiam S + 2 * (C.dependenceRange k * C.L ^ k) := by
  have hρ : 0 ≤ C.dependenceRange k * (C.L : ℝ) ^ k :=
    mul_nonneg (C.dependenceRange_nonneg k) (by positivity)
  have h : dinfDiam (C.dependenceSet k S) ≤
      dinfDiam S + 2 * ⌊C.dependenceRange k * (C.L : ℝ) ^ k⌋₊ := dinfDiam_siteNbhd_le
  have h' : (dinfDiam (C.dependenceSet k S) : ℝ) ≤
      dinfDiam S + 2 * (⌊C.dependenceRange k * (C.L : ℝ) ^ k⌋₊ : ℝ) := by
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using (Nat.cast_le (α := ℝ)).2 h
  linarith [Nat.floor_le hρ]

/-- `16 L R^{(k)}_D ≤ ι_{T,k}` gives `16 R^{(k)}_D ≤ ι_{T,k}`, in fine units. -/
theorem sixteen_mul_dependenceRange_mul_pow_le {k : ℕ}
    (hR : C.TorusCondition k) :
    16 * (C.dependenceRange k * C.L ^ k) ≤ C.torusMargin k * C.L ^ k := by
  have hL : (1 : ℝ) ≤ C.L := by exact_mod_cast C.L_pos
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right (le_trans ?_ hR) (by positivity)
  nlinarith [C.dependenceRange_nonneg k]

/-- **A set which does not embed is large** ([WL] `prop:torus-consistency`, proof of (iii): a
cluster which does not embed "has a dependence set of diameter at least `ι_{T,k}/4`, hence a
connected support of diameter at least `ι_{T,k}/8` in the units of the scale `k`, by
`lem:torus-condition`"): if `16 L R^{(k)}_D ≤ ι_{T,k}`, a set which does not embed has a diameter
of at least `ι_{T,k}/8`, in units of the scale `k`. -/
theorem torusMargin_mul_pow_le_eight_mul_dinfDiam_of_not_embeds {k : ℕ}
    {S : Finset (Site C.size)} (hS : ¬C.Embeds k S)
    (hR : C.TorusCondition k) :
    C.torusMargin k * (C.L : ℝ) ^ k ≤ 8 * dinfDiam S := by
  have hne := not_lt.1 hS
  linarith [C.dinfDiam_dependenceSet_le k S, sixteen_mul_dependenceRange_mul_pow_le hR]

/-- **A set of diameter less than `ι_{T,k}/8` embeds** (the converse of
`torusMargin_mul_pow_le_eight_mul_dinfDiam_of_not_embeds`), if `16 L R^{(k)}_D ≤ ι_{T,k}`. -/
theorem embeds_of_eight_mul_dinfDiam_lt {k : ℕ} {S : Finset (Site C.size)}
    (hR : C.TorusCondition k)
    (hS : 8 * (dinfDiam S : ℝ) < C.torusMargin k * C.L ^ k) : C.Embeds k S := by
  unfold Embeds
  linarith [C.dinfDiam_dependenceSet_le k S, sixteen_mul_dependenceRange_mul_pow_le hR]

end CubeSystem

namespace ParameterConstants.TubeSetting

variable {L : ℕ} {PC : ParameterConstants L}

/-- **A set which does not embed is large, at the scales of a run** ([WL] `prop:torus-consistency`,
proof of (iii), with `lem:torus-condition`): at every scale `j ≤ k` up to the stopping step, a set
of fine sites which does not embed has a diameter of at least `ι_{T,j}/8`, in units of the scale
`j`. -/
theorem torusMargin_mul_pow_le_eight_mul_dinfDiam_of_not_embeds (S : PC.TubeSetting)
    (h : S.Admits) (hL : 192 ≤ L) {j : ℕ}
    (hj : j ≤ S.k) {X : Finset (Site S.cubeSystem.size)} (hX : ¬S.cubeSystem.Embeds j X) :
    S.cubeSystem.torusMargin j * (L : ℝ) ^ j ≤ 8 * dinfDiam X := by
  simpa only [cubeSystem_L] using
    CubeSystem.torusMargin_mul_pow_le_eight_mul_dinfDiam_of_not_embeds hX
      (h.sixteen_mul_dependenceRange_le_torusMargin hL hj)

/-- **Points embed, at the scales of a run**: under `lem:torus-condition` every single site
embeds, so that `CubeSystem.Embeds` is not vacuous there. -/
theorem embeds_singleton (S : PC.TubeSetting) (h : S.Admits) (hL : 192 ≤ L) {j : ℕ}
    (hj : j ≤ S.k) (x : Site S.cubeSystem.size) : S.cubeSystem.Embeds j {x} := by
  refine CubeSystem.embeds_of_eight_mul_dinfDiam_lt
    (h.sixteen_mul_dependenceRange_le_torusMargin hL hj) ?_
  rw [dinfDiam_singleton, Nat.cast_zero, mul_zero, S.cubeSystem.torusMargin_mul_pow
    (hj.trans (Nat.le_add_left _ _))]
  have : 0 < S.cubeSystem.size := NeZero.pos _
  positivity

end ParameterConstants.TubeSetting

end CoreLean.WilsonLoop
