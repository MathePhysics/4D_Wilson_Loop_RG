module

public import CoreLean.WilsonLoop.Core.ArtefactIncrementSums
public import CoreLean.WilsonLoop.Core.TwoRunCubes
import CoreLean.WalkZone
import CoreLean.WilsonLoop.Core.PhiBoxLayers
import CoreLean.WilsonLoop.Core.TwoRunShiftedArgument
import CoreLean.WilsonLoop.Lattice.WeightedActionActionW
import Mathlib.Topology.MetricSpace.ThickenedIndicator

/-!
# The weight of a cube near the bonds of the fields of two runs

The change `Φ(A) = A(w, e^{iaA} U) - A(w, U)` of a weighted action reads the weight `w` only at the
plaquettes with a bond at which the field `A` does not vanish.  In a step of two runs the fields
`𝓗^B` and `Y(𝓗^B)` vanish off the bonds of `Z(σ)`, while the cube of the weight may leave the set on
which the quadruples are controlled.  So the weight is cut off at the distance `a_n / 2` from `Z(σ)`
before the increment of the artefact is estimated, and neither action changes.

## Main statements

* `IsLocalisedWeight.mul`: the product of a localised weight and a Lipschitz function.
* `IsLocalisedWeight.mono`, `IsLocalisedWeight.smul_of_abs_le_one`: a larger Lipschitz constant
  and scaling by a number of absolute value at most one.
* `IsLocalisedWeight.exists_near`: a localised weight cut off near a set of the torus.
* `DirectAction.phiBox_eq_of_eq_near`: `Φ(A)` reads the weight within one spacing of the first ends
  of the bonds at which `A` does not vanish.
* `TwoRunStep.fieldB_apply_eq_zero`: the field `𝓗^B` vanishes off the bonds of `Z(σ)`.
* `TwoRunStep.exists_weight_near_zB`: the weight cut off near `Z(σ)`.
* `TwoRunStep.phiBox_eq_of_eq_near_zB`: the actions of both runs for two weights which agree near
  `Z(σ)`.

## References

* Supplement `def:two-run-step`, `eq:localised-artefact`, `lem:artefact-increment`,
  `prop:two-run-remainder`(ii).
* Core `def:parameter-operators`, `lem:remainder-local`.
-/

@[expose] public section

noncomputable section

namespace CoreLean

open Lattices SeqDom SequenceAverages

/-! ### The cutoff of a localised weight -/

namespace WilsonLoop.IsLocalisedWeight

/-- **The product of a localised weight and a function bounded by one** with the Lipschitz constant
`Λ'` is a localised weight, with the sum of the Lipschitz constants. -/
theorem mul {n : ℕ} {a r Λ Λ' : ℝ} {w χ : Site n → ℝ} (hw : IsLocalisedWeight a r Λ w)
    (hχ : ∀ x, |χ x| ≤ 1) (hχ' : ∀ x x', |χ x - χ x'| ≤ Λ' * (a * Blocks.dinf x x')) :
    IsLocalisedWeight a r (Λ + Λ') (w * χ) where
  abs_le_one x := by
    rw [Pi.mul_apply, abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hχ x)).trans (hw.abs_le_one x)
  abs_sub_le x x' := by
    have h : (w * χ) x - (w * χ) x' = (w x - w x') * χ x + w x' * (χ x - χ x') := by
      simp only [Pi.mul_apply]; ring
    rw [h, add_mul]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_) <;> rw [abs_mul]
    · exact (mul_le_of_le_one_right (abs_nonneg _) (hχ x)).trans (hw.abs_sub_le x x')
    · exact (mul_le_of_le_one_left (abs_nonneg _) (hw.abs_le_one x')).trans (hχ' x x')
  exists_centre := by
    obtain ⟨z, hz⟩ := hw.exists_centre
    exact ⟨z, fun x hx ↦ hz x (left_ne_zero_of_mul hx)⟩

/-- A localised weight has every larger Lipschitz constant. -/
theorem mono {n : ℕ} {a r Λ Λ' : ℝ} {w : Site n → ℝ} (hw : IsLocalisedWeight a r Λ w)
    (ha : 0 ≤ a) (hΛ : Λ ≤ Λ') : IsLocalisedWeight a r Λ' w where
  abs_le_one := hw.abs_le_one
  abs_sub_le x x' := (hw.abs_sub_le x x').trans (by gcongr)
  exists_centre := hw.exists_centre

/-- For `|c| ≤ 1`, the weight `c • w` is localised with Lipschitz constant `|c| Λ` (Supplement
`lem:artefact-increment`, allowing signed weights). -/
theorem smul_of_abs_le_one {n : ℕ} {a r Λ c : ℝ} {w : Site n → ℝ}
    (hw : IsLocalisedWeight a r Λ w) (hc : |c| ≤ 1) :
    IsLocalisedWeight a r (|c| * Λ) (c • w) where
  abs_le_one x := by
    rw [Pi.smul_apply, smul_eq_mul, abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hc).trans (hw.abs_le_one x)
  abs_sub_le x x' := by
    rw [Pi.smul_apply, Pi.smul_apply, ← smul_sub, smul_eq_mul, abs_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hw.abs_sub_le x x') (abs_nonneg c)
  exists_centre := by
    obtain ⟨z, hz⟩ := hw.exists_centre
    exact ⟨z, fun x hx ↦ hz x (right_ne_zero_of_mul hx)⟩

/-- Scaling a localised weight by `c ∈ [0, 1]` gives Lipschitz constant `c Λ` (Supplement
`lem:artefact-increment`). -/
theorem smul {n : ℕ} {a r Λ c : ℝ} {w : Site n → ℝ} (hw : IsLocalisedWeight a r Λ w)
    (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1) : IsLocalisedWeight a r (c * Λ) (c • w) := by
  simpa only [abs_of_nonneg hc₀] using
    hw.smul_of_abs_le_one ((abs_of_nonneg hc₀).trans_le hc₁)

/-- **A localised weight cut off near a set `Z` of the torus**: for `t > 0` there is a weight which
agrees with `w` within `t / 4` of `Z`, vanishes at the sites farther than `t / 2` from `Z`, and has
the Lipschitz constant `Λ + 4 / t`.  The set may be empty. -/
theorem exists_near {S : SeqDom} {r Λ t : ℝ} {w : Site (SequenceAverages.N0 S) → ℝ}
    (hw : IsLocalisedWeight (a0 S) r Λ w) (ht : 0 < t) (Z : Set (Tor (ellT S.L S.mT))) :
    ∃ v : Site (SequenceAverages.N0 S) → ℝ, IsLocalisedWeight (a0 S) r (Λ + 4 / t) v ∧
      (∀ p, v p ≠ 0 → ∃ z ∈ Z, dist (S.ef p) z ≤ t / 2) ∧
      ∀ p, (∃ z ∈ Z, dist (S.ef p) z ≤ t / 4) → v p = w p := by
  have ht' : 0 < t / 4 := by positivity
  let χ := thickenedIndicator ht' (Metric.cthickening (t / 4) Z)
  refine ⟨w * fun p ↦ (χ (S.ef p) : ℝ), hw.mul (fun p ↦ ?_) (fun p p' ↦ ?_), fun p hp ↦ ?_,
    fun p ⟨z, hz, hd⟩ ↦ ?_⟩
  · rw [NNReal.abs_eq]
    exact_mod_cast thickenedIndicator_le_one ht' _ _
  · have h := (lipschitzWith_thickenedIndicator ht' (Metric.cthickening (t / 4) Z)).dist_le_mul
      (S.ef p) (S.ef p')
    rwa [NNReal.dist_eq, WalkFamilies.dist_ef_eq, NNReal.coe_inv, Real.coe_toNNReal _ ht'.le,
      inv_div, mul_comm (Blocks.dinf p p' : ℝ)] at h
  · have hmem : S.ef p ∈ Metric.thickening (t / 4) (Metric.cthickening (t / 4) Z) := by
      by_contra h
      exact right_ne_zero_of_mul hp (NNReal.coe_eq_zero.2 (thickenedIndicator_zero ht' _ h))
    obtain ⟨z, hz, hd⟩ := Metric.mem_thickening_iff.1
      (Metric.thickening_cthickening_subset (t / 4) ht'.le Z hmem)
    exact ⟨z, hz, by linarith⟩
  · have h : χ (S.ef p) = 1 :=
      thickenedIndicator_one ht' _ (Metric.mem_cthickening_of_dist_le _ z _ _ hz hd)
    simp [h]

end WilsonLoop.IsLocalisedWeight

/-! ### The weights which the action of a field reads -/

namespace DirectAction

variable {N : ℕ}

/-- The change of the weighted action is linear in the weight. -/
theorem phiBox_sub_weight {n : ℕ} [NeZero n] (v w : Site n → ℝ) (U : Config N n) (η : ℝ)
    (A : Form1 N n) : phiBox (v - w) U η A = phiBox v U η A - phiBox w U η A := by
  simp only [phiBox, ← WilsonLoop.weightedAction_eq_actionW, WilsonLoop.weightedAction_sub]
  ring

/-- **The change of the weighted action reads the weight near the bonds of the field** (Core
`lem:remainder-local`): if the bonds at which `A` does not vanish begin in `Z`, and two weights
agree within the distance `a₀` of `Z`, they give the same `Φ(A)`. -/
theorem phiBox_eq_of_eq_near {S : SeqDom} {Z : Set (Tor (ellT S.L S.mT))}
    {A : Form1 N (SequenceAverages.N0 S)} (hA : ∀ μ x, A μ x ≠ 0 → S.ef x ∈ Z)
    {v w : Site (SequenceAverages.N0 S) → ℝ}
    (h : ∀ x, (∃ z ∈ Z, dist (S.ef x) z ≤ a0 S) → v x = w x)
    (U : Config N (SequenceAverages.N0 S)) (η : ℝ) : phiBox v U η A = phiBox w U η A := by
  rw [← sub_eq_zero, ← phiBox_sub_weight, ← phiBox_zero (v - w) U η]
  refine phiBox_congr_or _ U U η A 0 fun x hx μ ν _ ↦ Or.inr ⟨?_, rfl, rfl, rfl, rfl⟩
  have h₀ (κ : Fin 4) (y : Site (SequenceAverages.N0 S)) (hy : dist (S.ef y) (S.ef x) ≤ a0 S) :
      A κ y = 0 := by
    by_contra hne
    exact hx (sub_eq_zero.2 (h x ⟨_, hA κ y hne, by rwa [dist_comm]⟩))
  have hx₀ : dist (S.ef x) (S.ef x) ≤ a0 S := by simpa using (a0_pos S).le
  exact ⟨h₀ μ x hx₀, h₀ ν _ (WalkFamilies.dist_ef_add_unit x μ),
    h₀ μ _ (WalkFamilies.dist_ef_add_unit x ν), h₀ ν x hx₀⟩

end DirectAction

/-! ### The weights of a step of two runs -/

namespace WilsonLoop.TwoRunStep

open SequenceIndex MultiscaleAverages WalkLocal

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {hG : G.LieInput} {ν : TwoRunNumbers}
  (T : TwoRunStep hG ν)

/-- `a₀ ≤ a_n / 4`. -/
theorem a0_le_spacing_div_four : a0 T.A ≤ T.spacing / 4 := by
  have h₁ : sp T.A.L T.A.k 1 ≤ T.spacing := T.A.sp_mono T.one_le_n
  have h₂ : sp T.A.L T.A.k 1 = T.A.L * a0 T.A := by rw [← SeqDom.sp_zero, ← sp_succ]
  have hL : (12 : ℝ) ≤ T.A.L := by exact_mod_cast T.twelve_le_L
  nlinarith [a0_pos T.A]

/-- `a₋₁ ≤ a_n / 4`. -/
theorem a0_fine_le_spacing_div_four : a0 T.shift.fine ≤ T.spacing / 4 := by
  have h : (T.A.L : ℝ) * a0 T.shift.fine = a0 T.A := SeqDom.IsLocalShift.L_mul_a0_fine
  have hL : (12 : ℝ) ≤ T.A.L := by exact_mod_cast T.twelve_le_L
  nlinarith [a0_pos T.shift.fine, T.a0_le_spacing_div_four]

/-- **A weight of a step of two runs cut off near `Z(σ)`** (Supplement `lem:artefact-increment`, for
`prop:two-run-remainder`(ii)): a weight with the Lipschitz constant `K / a_n` agrees within
`a_n / 4` of `Z(σ)` with a weight with the constant `(K + 4) / a_n`, which vanishes at the sites
farther than `a_n / 2` from `Z(σ)` and outside a cube of side `2 R`. -/
theorem exists_weight_near_zB (Yc : Set (Tor (ellT T.A.L T.A.mT)))
    (σ : Finset (Tor (ellT T.A.L T.A.mT))) {w : Site (SequenceAverages.N0 T.shift.fine) → ℝ}
    {K R : ℝ} (hw : IsLocalisedWeight (a0 T.shift.fine) R (K / T.spacing) w) :
    ∃ v : Site (SequenceAverages.N0 T.shift.fine) → ℝ,
      IsLocalisedWeight (a0 T.shift.fine) R ((K + 4) / T.spacing) v ∧
      (∀ p, v p ≠ 0 → ∃ z ∈ T.zB Yc σ, dist (T.shift.fine.ef p) z ≤ T.spacing / 2) ∧
      ∀ p, (∃ z ∈ T.zB Yc σ, dist (T.shift.fine.ef p) z ≤ T.spacing / 4) → v p = w p := by
  rw [add_div]
  exact hw.exists_near T.spacing_pos (T.zB Yc σ)

variable {T} {Yc : Set (Tor (ellT T.A.L T.A.mT))} {σ : Finset (Tor (ellT T.A.L T.A.mT))}
  {s : Tor (ellT T.A.L T.A.mT) → ℂ}

/-- The field `𝓗^B` vanishes off the bonds of `Z(σ)` (Core `def:parameter-operators`). -/
theorem fieldB_apply_eq_zero (𝔟 : LBond T.shift.fine → Matrix (Fin N) (Fin N) ℂ) {μ : Fin 4}
    {x : Site (SequenceAverages.N0 T.shift.fine)}
    (hx : x ∉ SequenceOperators.bondsOf (T.shift.fine.ef ⁻¹' T.zB Yc σ) μ) :
    T.fieldB Yc σ s 𝔟 μ x = 0 :=
  ((mem_retainedTripleFineSpace_iff _).1 (T.famB.solution Yc σ s T.quadB 𝔟).2).2 μ x hx

/-- **The actions of the two runs read the weight near `Z(σ)`** (Supplement
`prop:two-run-remainder`(ii), `eq:localised-artefact`): if two weights agree within `a_n / 4` of
`Z(σ)`, they give the same change of the action of run B at `𝓗^B`, and their values at the centres
of the blocks give the same change of the action of run A at `Y(𝓗^B)`.  The data `𝔟` are arbitrary,
and nothing is asked of the weights farther from `Z(σ)`. -/
theorem phiBox_eq_of_eq_near_zB (hs : T.IsParameter Yc σ s)
    {v w : Site (SequenceAverages.N0 T.shift.fine) → ℝ}
    (h : ∀ p, (∃ z ∈ T.zB Yc σ, dist (T.shift.fine.ef p) z ≤ T.spacing / 4) → v p = w p)
    (𝔟 : LBond T.shift.fine → Matrix (Fin N) (Fin N) ℂ) :
    DirectAction.phiBox v T.quadB.U (a0 T.shift.fine) (T.fieldB Yc σ s 𝔟) =
        DirectAction.phiBox w T.quadB.U (a0 T.shift.fine) (T.fieldB Yc σ s 𝔟) ∧
      DirectAction.phiBox (v ∘ (firstGrid (hS T.A) T.A.mT T.A.k).centre) T.quadA.U (a0 T.A)
          (T.averagedField Yc σ s 𝔟) =
        DirectAction.phiBox (w ∘ (firstGrid (hS T.A) T.A.mT T.A.k).centre) T.quadA.U (a0 T.A)
          (T.averagedField Yc σ s 𝔟) := by
  constructor
  · refine DirectAction.phiBox_eq_of_eq_near (Z := T.zB Yc σ) (fun μ x hx ↦ ?_)
      (fun p ⟨z, hz, hd⟩ ↦ h p ⟨z, hz, hd.trans T.a0_fine_le_spacing_div_four⟩) _ _
    by_contra hxZ
    exact hx (fieldB_apply_eq_zero 𝔟 fun hb ↦ hxZ hb.1)
  · refine DirectAction.phiBox_eq_of_eq_near (Z := T.zA Yc σ) (fun μ x hx ↦ ?_)
      (fun x ⟨z, hz, hd⟩ ↦ ?_) _ _
    · by_contra hxZ
      exact hx (averagedField_apply_eq_zero 𝔟 fun hb ↦ hxZ hb.1)
    · obtain ⟨y, rfl⟩ := (Site.castEquiv (nn_succ_succ (hS T.A) T.A.mT T.A.k 0)).surjective x
      refine h _ ⟨z, zA_subset_zB hs hz, ?_⟩
      have hy := T.shift.ef_up y
      exact (congrArg (dist · z) hy).trans_le (hd.trans T.a0_le_spacing_div_four)

end WilsonLoop.TwoRunStep

end CoreLean
