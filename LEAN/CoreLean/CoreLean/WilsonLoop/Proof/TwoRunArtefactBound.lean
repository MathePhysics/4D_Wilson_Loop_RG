module

public import CoreLean.PhiBox
public import CoreLean.WilsonLoop.Core.ArtefactIncrementSums
public import CoreLean.WilsonLoop.Core.TwoRunFields
import CoreLean.WilsonLoop.Core.ArtefactIncrementBound
import CoreLean.WilsonLoop.Core.MovedFieldSample
import CoreLean.WilsonLoop.Core.RegularRealPoints
import CoreLean.WilsonLoop.Core.TwoRunCubeComplex
import CoreLean.WilsonLoop.Core.TwoRunResponseSamples
import CoreLean.WilsonLoop.Core.TwoRunWeightCutoff
import CoreLean.WilsonLoop.Proof.TwoRunArtefactIdentity

/-!
# The increment of the blocking artefact at the parameter fields of two runs

The change of the weighted action of run A at the averaged field `Y(𝓗^B)` and the change of the
weighted action of run B at `𝓗^B` differ by the increment of the blocking artefact, which is small
by Supplement `lem:artefact-increment`.

## Main statements

* `TwoRunStep.exists_sample_averagedField_le`: the field `Y(𝓗^B)` and its gradient near the support
  of a weight supported near `Z^B(σ)` are bounded by `α + ‖𝓗^B‖^B_{1,β₀}`.
* `TwoRunStep.exists_norm_phiBox_averagedField_sub_le`: the two changes of the actions differ by at
  most `C (K + 20) r⁴ ε_n`, for a weight with the Lipschitz constant `K / a_n` which is supported in
  a cube of side `2 r a_n`.

## Implementation notes

The bound of `Y(𝓗^B)` comes from `𝓗^B` alone, by `lem:moved-average`(iii), and not from the
comparison of `Y(𝓗^B)` with the field `𝓗^A` of run A.

The weight is cut off near `Z^B(σ)`, where the plaquettes of `U^B` are small, which changes neither
action, and multiplied by `20 / (K + 20)`, so that its Lipschitz constant is at most `20 / a_n` as
`lem:artefact-increment` asks. Both sides of the estimate are linear in the weight.

That `𝓗^B` has values in `𝔤`, the average of the moved configuration, and the smallness of
`‖𝓗^B‖^B_{1,β₀}` are hypotheses here.

## References

Supplement `def:two-run-step`, `lem:moved-average`, `prop:two-run-parameter-fields`,
`eq:localised-artefact`, `lem:artefact-increment`, `prop:two-run-remainder`(ii).
-/

public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceIndex MultiscaleAverages WalkLocal WalkFamilies
  LatticePaths RegularAverages PairConcrete

namespace TwoRunStep

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {hG : G.LieInput} {ν : TwoRunNumbers}

/-- The block half-width of run A in terms of the scale factor of the step (Supplement
`def:two-run-step`). -/
theorem hS_eq (T : TwoRunStep hG ν) : hS T.A = (ν.L - 1) / 2 := by
  rw [hS, T.L_eq]

/-- The block half-width is positive whenever the numbers admit a step (Supplement
`def:two-run-step`). -/
theorem one_le_L_sub_one_div_two (T : TwoRunStep hG ν) : 1 ≤ (ν.L - 1) / 2 :=
  (SFBounds.one_le_hS T.A T.A.three_le_L).trans_eq T.hS_eq

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- The condition of the averages on the size of the lattice of run B. -/
private theorem two_mul_add_two_le (T : TwoRunStep hG ν) :
    2 * (6 * ((2 * hS T.A + 1 : ℕ) : ℤ)) + 2 ≤ nn (hS T.A) T.A.mT (T.A.k + 1) 0 :=
  IsLocalShift.two_mul_add_two_le_N0 (s := T.shift) (by
    have := T.A.one_le_mT
    have := T.one_le_n
    have := T.n_le
    omega)

variable (hG ν) in
/-- **The averaged field near the support of a weight** (Supplement `lem:moved-average`(iii), for
the condition on `Y(𝓗^B)` of `lem:artefact-increment`): if the weight is supported within `a_n / 2`
of `Z^B(σ)`, then at the sites `y` of run A whose block centre is in the support, and at the sites
`z` next to `y`, `a_n ‖Y(𝓗^B)(z)‖ + a_n² ‖∇Y(𝓗^B)(y)‖ ≤ C (α + ‖𝓗^B‖^B_{1,β₀})`. -/
theorem exists_sample_averagedField_le (hGc : IsClosed G.mats) :
    ∃ c > 0, ∃ C, 0 ≤ C ∧ ∀ (T : TwoRunStep hG ν) {Yc : Set (Tor (ellT T.A.L T.A.mT))}
      {σ : Finset (Tor (ellT T.A.L T.A.mT))} {s : Tor (ellT T.A.L T.A.mT) → ℂ}
      {𝔟 : LBond T.shift.fine → Mat}, T.IsParameter Yc σ s →
      T.α + T.normB (T.fieldB Yc σ s 𝔟) ≤ c →
      ∀ {w : Site (SequenceAverages.N0 T.shift.fine) → ℝ},
      (∀ p, w p ≠ 0 → ∃ z ∈ T.zB Yc σ, dist (T.shift.fine.ef p) z ≤ T.spacing / 2) →
      ∀ y : Site (nn (hS T.A) T.A.mT (T.A.k + 1) 1),
        w (up (hS T.A) T.A.mT (T.A.k + 1) 0 y) ≠ 0 →
      ∀ κ κ' z, Blocks.dinf z (y.cast (nn_succ_succ (hS T.A) T.A.mT T.A.k 0)) ≤ 1 →
        T.spacing * ‖T.averagedField Yc σ s 𝔟 κ z‖ +
          T.spacing ^ 2 * ‖Dfw (aC T.A) T.quadA.U κ' (T.averagedField Yc σ s 𝔟 κ)
            (y.cast (nn_succ_succ (hS T.A) T.A.mT T.A.k 0))‖ ≤
          C * (T.α + T.normB (T.fieldB Yc σ s 𝔟)) := by
  obtain ⟨c, C, hc, hC, H⟩ := exists_sample_firstMovedField_le G hGc
    (max 1 ((ν.L - 1) / 2)) (le_max_left _ _)
  refine ⟨c, hc, 2 * C, by positivity, ?_⟩
  intro T Yc σ s 𝔟 hs hρc w hw y hy κ κ' z hz
  rw [max_eq_right T.one_le_L_sub_one_div_two, ← T.hS_eq] at H
  have hL : T.A.L = 2 * hS T.A + 1 := L_eq T.A
  have ha := a0_pos T.shift.fine
  have ht := T.spacing_pos
  have hLa : ((2 * hS T.A + 1 : ℕ) : ℝ) * a0 T.shift.fine = a0 T.A := by
    rw [← hL]
    exact IsLocalShift.L_mul_a0_fine
  have hB : 0 ≤ T.normB (T.fieldB Yc σ s 𝔟) := T.normB_nonneg _
  -- the two numbers at a site next to `y`: the sites they read are within `8L` of the centre of `y`
  have key (y' : Site (nn (hS T.A) T.A.mT (T.A.k + 1) 1)) (hy' : Blocks.dinf y' y ≤ 1) :=
    H T.two_mul_add_two_le T.quadB.U T.gauge (T.fieldB Yc σ s 𝔟) ha
      (hLa.trans_le (T.A.sp_zero ▸ T.A.sp_mono (Nat.zero_le T.n)))
      (add_nonneg T.α_nonneg hB) hρc y' (fun i j x hx ↦ by
        have hx' : Blocks.dinf x (up (hS T.A) T.A.mT (T.A.k + 1) 0 y) ≤ 8 * T.A.L :=
          ((Blocks.dinf_triangle _ _ _).trans (add_le_add hx
            ((dinf_up_le (Nat.succ_pos T.A.k) y' y).trans (Nat.mul_le_mul_left _ hy')))).trans
            (by omega)
        refine (hs.hs_plaq_quadB_le (mem_enlargement_of_dinf_le_of_near_zB hw hy hx') i j).trans ?_
        gcongr
        exact le_add_of_nonneg_right hB)
      (fun i j x _ ↦ (T.sample_le_normB _ i j x x).trans (le_add_of_nonneg_left T.α_nonneg))
  obtain ⟨z, rfl⟩ := (Site.castEquiv (nn_succ_succ (hS T.A) T.A.mT T.A.k 0)).surjective z
  have h₁ := le_of_add_le_of_nonneg_left (key z ((Blocks.dinf_cast _ z y).symm.trans_le hz) κ κ')
    (by positivity)
  have h₂ := le_of_add_le_of_nonneg_right (key y (by simp) κ κ')
    (mul_nonneg ht.le (norm_nonneg _))
  rw [hLa] at h₂
  exact (add_le_add h₁ h₂).trans_eq (by ring)

variable (hG ν) in
/-- **The two changes of the weighted actions at the parameter fields** (Supplement
`prop:two-run-remainder`(ii), from `lem:artefact-increment`): for a weight `w` of the lattice of run
B with the Lipschitz constant `K / a_n`, which vanishes outside a cube of side `2 r a_n`, `r ≥ 1`,
the change of the action of run A at `Y(𝓗^B)` with the weight at the block centres and the change of
the action of run B at `𝓗^B` differ by at most `C (K + 20) r⁴ ε_n`, if `α + ‖𝓗^B‖^B_{1,β₀} ≤ c`.
Nothing is asked of the position of the cube. That `𝓗^B` has values in `𝔤` and the average of the
moved configuration at the bonds whose box lies in `Y` are assumed here (expected from
`prop:two-run-parameter-fields` and `lem:moved-average`). -/
theorem exists_norm_phiBox_averagedField_sub_le (hGc : IsClosed G.mats) :
    ∃ c > 0, ∃ C, 0 ≤ C ∧ ∀ (T : TwoRunStep hG ν) {Yc : Set (Tor (ellT T.A.L T.A.mT))}
      {σ : Finset (Tor (ellT T.A.L T.A.mT))} {s : Tor (ellT T.A.L T.A.mT) → ℂ}
      {𝔟 : LBond T.shift.fine → Mat} {C₂ C₃ : ℝ}, T.IsParameter Yc σ s →
      (∀ μ x, T.fieldB Yc σ s 𝔟 μ x ∈ G.lie) →
      (∀ (μ : Fin 4) (y : Site (nn (hS T.A) T.A.mT (T.A.k + 1) 1)),
        boxR (up (hS T.A) T.A.mT (T.A.k + 1) 0 y) (loD (hS T.A)) (hiD (hS T.A) μ μ) ⊆
            T.shift.fine.ef ⁻¹' T.Y →
          MovedAverageAt (h := hS T.A) (m := T.A.mT) (k := T.A.k) G T.quadB.U (a0 T.shift.fine)
            T.spacing (T.fieldB Yc σ s 𝔟) μ y C₂ C₃) →
      T.α + T.normB (T.fieldB Yc σ s 𝔟) ≤ c →
      ∀ {K r : ℝ}, 0 ≤ K → 1 ≤ r → ∀ {w : Site (SequenceAverages.N0 T.shift.fine) → ℝ},
      IsLocalisedWeight (a0 T.shift.fine) (r * T.spacing) (K / T.spacing) w →
        ‖DirectAction.phiBox (w ∘ (firstGrid (hS T.A) T.A.mT T.A.k).centre) T.quadA.U (a0 T.A)
            (T.averagedField Yc σ s 𝔟) -
          DirectAction.phiBox w T.quadB.U (a0 T.shift.fine) (T.fieldB Yc σ s 𝔟)‖ ≤
          C * (K + 20) * r ^ 4 * T.ε := by
  have := RetainedUnit.compactSpace_carrier G hGc
  have hβ₁ : ν.β₀ < 1 := by have := ν.β_lt_one; unfold TwoRunNumbers.β₀; linarith
  obtain ⟨c₁, C₁, hc₁, hC₁, Hinc⟩ := exists_abs_artefact_increment_le G hG
    (max 1 ((ν.L - 1) / 2)) (le_max_left _ _) (ν.β_pos.trans ν.β_lt_β₀) hβ₁
  obtain ⟨c₂, hc₂, C₂, hC₂, Hav⟩ := exists_sample_averagedField_le hG ν hGc
  -- all the tests of the increment lemma hold with the number `D (α + ‖𝓗^B‖)`
  set D : ℝ := 1 + 6 * (ν.L : ℝ) ^ 2 + C₂ with hD
  have hD₁ : 1 ≤ D := by rw [hD, add_assoc]; exact le_add_of_nonneg_right (by positivity)
  have hD₂ : 6 * (ν.L : ℝ) ^ 2 ≤ D := by rw [hD]; linarith
  have hD₃ : C₂ ≤ D := by rw [hD]; linarith [sq_nonneg (ν.L : ℝ)]
  have hD₀ : 0 < D := one_pos.trans_le hD₁
  refine ⟨min c₂ (min c₁ 1 / D), by positivity, C₁, hC₁, ?_⟩
  intro T Yc σ s 𝔟 C₃ C₄ hs hreal hmove hρc K r hK hr w hw
  obtain ⟨hρ₂, hρ₁⟩ := le_min_iff.1 hρc
  rw [max_eq_right T.one_le_L_sub_one_div_two, ← T.hS_eq] at Hinc
  have hL : T.A.L = 2 * hS T.A + 1 := L_eq T.A
  have ha := a0_pos T.shift.fine
  have ht := T.spacing_pos
  have hLa : ((2 * hS T.A + 1 : ℕ) : ℝ) * a0 T.shift.fine = a0 T.A := by
    rw [← hL]
    exact IsLocalShift.L_mul_a0_fine
  have hB : 0 ≤ T.normB (T.fieldB Yc σ s 𝔟) := T.normB_nonneg _
  have hα := T.α_nonneg
  set δ := T.α + T.normB (T.fieldB Yc σ s 𝔟) with hδ
  have hδ₀ : 0 ≤ δ := add_nonneg hα hB
  have hDδ : D * δ ≤ min c₁ 1 := (le_div_iff₀' hD₀).1 hρ₁
  have hδD : δ ≤ D * δ := le_mul_of_one_le_left hδ₀ hD₁
  -- the weight cut off near `Z(σ)` and rescaled
  obtain ⟨v, hv, hvZ, hvw⟩ := T.exists_weight_near_zB Yc σ hw
  obtain ⟨e₁, e₂⟩ := phiBox_eq_of_eq_near_zB hs hvw 𝔟
  rw [← e₁, ← e₂, phiBox_sub_eq_artefact_increment hmove hs hvZ]
  set l : ℝ := 20 / (K + 20) with hl
  have hK₂₀ : 0 < K + 20 := by positivity
  have hl₀ : 0 < l := by positivity
  have hv' : IsLocalisedWeight (a0 T.shift.fine) (r * T.spacing) (20 / T.spacing) (l • v) := by
    refine (hv.smul hl₀.le ((div_le_one hK₂₀).2 (by linarith))).mono ha.le ?_
    rw [← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ ht.le
    rw [hl, div_mul_eq_mul_div, div_le_iff₀ hK₂₀]
    linarith
  have hne {p} (hp : (l • v) p ≠ 0) : v p ≠ 0 := right_ne_zero_of_mul hp
  have key := Hinc (by have := T.one_le_n; have := T.n_le; omega) T.quadB.U T.gauge
    (T.fieldB Yc σ s 𝔟) hreal ha (hLa.trans_le (T.A.sp_zero ▸ T.A.sp_mono (Nat.zero_le T.n))) hr
    (hDδ.trans (min_le_left _ _)) (l • v) hv'
    (fun p _ i j z z' _ _ ↦ (T.sample_le_normB _ i j z z').trans
      ((le_add_of_nonneg_left hα).trans hδD))
    (fun p hp i j z hz ↦ by
      refine (hs.hs_plaq_quadB_le (mem_enlargement_of_dinf_le_of_near_zB hvZ (hne hp)
        (hz.trans (by omega))) i j).trans ?_
      gcongr
      exact (le_add_of_nonneg_right hB).trans hδD)
    (fun y _ i j x x' γ _ _ hγ hd ↦ by
      refine (T.gradU_transport_le_normB _ (i, j) x x' γ hγ hd).trans ?_
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul hD₂ (le_add_of_nonneg_left hα) hB hD₀.le) (by positivity))
    (fun y hy i j z hz ↦ by
      rw [hLa]
      exact (Hav T hs hρ₂ hvZ y (hne hy) i j z hz).trans (by gcongr))
  rw [hLa] at key
  -- the artefact is linear in the weight
  have hlin (V : Config N (SequenceAverages.N0 T.A))
      (U : Config N (SequenceAverages.N0 T.shift.fine)) :
      weightedAction ((l • v) ∘ (firstGrid (hS T.A) T.A.mT T.A.k).centre) V -
          weightedAction (l • v) U =
        l * (weightedAction (v ∘ (firstGrid (hS T.A) T.A.mT T.A.k).centre) V -
          weightedAction v U) := by
    rw [mul_sub, ← weightedAction_smul, ← weightedAction_smul]
    rfl
  have hnorm (Z : ℂ) : l * ‖Z‖ = ‖(l : ℂ) * Z‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hl₀.le]
  have hsq : (D * δ) ^ 2 ≤ 1 := pow_le_one₀ (by positivity) (hDδ.trans (min_le_right _ _))
  have hε := T.ε_pos.le
  have hq : 0 ≤ (a0 T.A / T.spacing) ^ ν.β₀ :=
    Real.rpow_nonneg (div_pos (a0_pos T.A) ht).le _
  refine le_of_mul_le_mul_left ?_ hl₀
  rw [hnorm, mul_sub, ← hlin, ← hlin]
  calc _ ≤ C₁ * r ^ 4 * (D * δ) ^ 2 * (a0 T.A / T.spacing) ^ ν.β₀ := key
    _ ≤ C₁ * r ^ 4 * 1 * T.ε := by
        gcongr
        exact T.rpow_β₀_le_ε
    _ ≤ C₁ * r ^ 4 * 20 * T.ε := by
        gcongr
        norm_num
    _ = l * (C₁ * (K + 20) * r ^ 4 * T.ε) := by rw [hl]; field_simp

end TwoRunStep

end CoreLean.WilsonLoop
