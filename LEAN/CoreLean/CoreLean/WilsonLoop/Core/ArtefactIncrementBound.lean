module

public import CoreLean.RetainedUnitCircCompare
public import CoreLean.WilsonLoop.Core.ArtefactBracket
public import CoreLean.WilsonLoop.Core.ArtefactIncrementSums
public import CoreLean.WilsonLoop.Core.CurlAverageTranspose
import CoreLean.WilsonLoop.Core.EnlargeCount
import CoreLean.WilsonLoop.Core.SiteSets

/-!
# The increment of the blocking artefact — curvature pairings and remainders

## Main statements

* `exists_norm_weightedIncrement_sub_le` sums the expansion on one lattice, allowing
  the curvature in its linear term to be replaced by a nearby two-form.
* `norm_pair2_weighted_Q2step_sub_le` compares the two linear terms.
* `exists_abs_artefact_increment_le` bounds the change of the localised artefact.

## Implementation notes

We put the weight on the increment form. The transpose of the transported mean then
averages over the `L²` readers of a fine plaquette. Only supported coarse corners need
the estimate on the difference of the two forms. The weight variation also contributes
at fine corners where every coarse reader has zero weight.

## References

Supplement, `lem:artefact-increment`, `eq:plaquette-increment`, `eq:increment-forms`,
`lem:average-curvature`, `eq:mean-curvature`, `eq:two-form-average`.
-/

@[expose] public section

open Finset Matrix
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

open Blocks WilsonLoop LatticePaths LatticeKappa RegularAverages RelativeAverage
  RetainedUnit BlockPaths BlockHolonomies Transports

variable {N n : ℕ} [NeZero n] {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

namespace WilsonLoop

/-- The weight at the first corner of a two-form in `lem:artefact-increment`. -/
def weightedForm (w : Site n → ℝ) (A : Form2 N n) : Form2 N n :=
  fun μ ν x ↦ (w x : ℂ) • A μ ν x

omit [NeZero n] in
/-- The unit weight leaves the form in `lem:artefact-increment` unchanged. -/
@[simp] theorem weightedForm_one (A : Form2 N n) : weightedForm (fun _ ↦ 1) A = A := by
  funext μ ν x
  simp [weightedForm]

/-- The linear term of `eq:plaquette-increment` is the pairing of the weighted form. -/
theorem pair2_weightedForm (w : Site n → ℝ) (a : ℂ) (A F : Form2 N n) :
    pair2 a (weightedForm w A) F =
      weightedPlaquetteSum w (fun μ ν x ↦ a ^ 4 * ntr (A μ ν x * F μ ν x)) := by
  rw [weightedPlaquetteSum, sum_comm]
  refine sum_congr rfl fun μ _ ↦ ?_
  rw [sum_comm (s := univ (α := Site n))]
  refine sum_congr rfl fun ν _ ↦ ?_
  split_ifs
  · refine sum_congr rfl fun x _ ↦ ?_
    rw [weightedForm, smul_mul_assoc, ntr_smul, mul_left_comm]
  · simp

/-- Local version of `eq:plaquette-increment`. The logarithmic averages need only be
real on the four boundary bonds of the plaquette. -/
theorem exists_norm_actionTerm_expMul_sub_le_of_plaqBond [NeZero N] (hG : G.LieInput) :
    ∃ C : ℝ, 0 < C ∧ ∀ {n : ℕ} [NeZero n] {U : Config N n} {ξ : Form1 N n}
      {a t ρ : ℝ}, 0 < a → a ≤ t → ρ ≤ 1 → ∀ {μ ν : Fin 4} {x : Site n},
      (∀ κ z, PlaqBond μ ν x κ z → U κ z ∈ G.carrier ∧ ξ κ z ∈ G.lie) →
      hs (((plaq U μ ν x : GLN) : Mat) - 1) ≤ ρ * (a / t) ^ 2 →
      IsPlaquetteFormBound U ξ a t ρ μ ν x →
      ‖actionTerm (expMul (a : ℂ) ξ U) μ ν x - actionTerm U μ ν x -
          ((a ^ 4 / 2 * hs (incrementForm (a : ℂ) U ξ μ ν x) ^ 2 : ℝ) : ℂ) -
          (a : ℂ) ^ 4 * ntr (incrementForm (a : ℂ) U ξ μ ν x * curv (a : ℂ) hG U μ ν x)‖ ≤
        C * ρ ^ 3 * (a / t) ^ 5 := by
  classical
  obtain ⟨C, hC, H⟩ := exists_norm_actionTerm_expMul_sub_le hG
  refine ⟨C, hC, ?_⟩
  intro n _ U ξ a t ρ ha hat hρ μ ν x hmem hP hξ
  let W : Config N n := fun κ z ↦ if PlaqBond μ ν x κ z then U κ z else 1
  let Y := cutL μ ν x ξ
  have hW : IsGField G W := by
    intro κ z
    unfold W
    split_ifs with hb
    · exact (hmem κ z hb).1
    · exact G.carrier.one_mem
  have hY : ∀ κ z, Y κ z ∈ G.lie := by
    intro κ z
    change (if PlaqBond μ ν x κ z then ξ κ z else 0) ∈ G.lie
    split_ifs with hb
    · exact (hmem κ z hb).2
    · exact G.zero_mem_lie
  have hw κ z (hb : PlaqBond μ ν x κ z) : W κ z = U κ z := ite_eq_left hb
  have hy κ z (hb : PlaqBond μ ν x κ z) : Y κ z = ξ κ z := cutL_of ξ hb
  have hp := RetainedUnit.plaq_congr hw
  have he : plaq (expMul (a : ℂ) Y W) μ ν x = plaq (expMul (a : ℂ) ξ U) μ ν x :=
    RetainedUnit.plaq_congr fun κ z hb ↦ by rw [expMul, expMul, hw κ z hb, hy κ z hb]
  have hY' : IsPlaquetteFormBound W Y a t ρ μ ν x := by
    rcases hξ with ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩
    constructor <;> simp only [Dfw, hw _ _ (plaqBond_1 μ ν x), hw _ _ (plaqBond_4 μ ν x),
      hy _ _ (plaqBond_1 μ ν x), hy _ _ (plaqBond_2 μ ν x), hy _ _ (plaqBond_3 μ ν x),
      hy _ _ (plaqBond_4 μ ν x)] <;> assumption
  have H' := H hW hY ha hat hρ (hp.symm ▸ hP) hY'
  simpa only [actionTerm, he, hp, curv, incrementForm, D1, Dfw,
    hw _ _ (plaqBond_1 μ ν x), hw _ _ (plaqBond_4 μ ν x), hy _ _ (plaqBond_1 μ ν x),
    hy _ _ (plaqBond_2 μ ν x), hy _ _ (plaqBond_3 μ ν x), hy _ _ (plaqBond_4 μ ν x)] using H'

omit [NeZero n] in
/-- Scale the trace pairing of two two-forms in `lem:artefact-increment`. -/
theorem norm_pow_four_mul_ntr_le [NeZero N] {a t b c : ℝ} (ha : 0 ≤ a) (ht : 0 < t)
    {X Y : Mat} (hx : t ^ 2 * ‖X‖ ≤ b) (hy : t ^ 2 * ‖Y‖ ≤ c) :
    ‖(a : ℂ) ^ 4 * ntr (X * Y)‖ ≤ (a / t) ^ 4 * (b * c) := by
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg ha]
  calc _ ≤ a ^ 4 * (‖X‖ * ‖Y‖) := by gcongr; exact norm_ntr_le_mul _ _
    _ = (a / t) ^ 4 * (t ^ 2 * ‖X‖ * (t ^ 2 * ‖Y‖)) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul hx hy (by positivity)
      ((by positivity : 0 ≤ t ^ 2 * ‖X‖).trans hx)) (by positivity)

/-- The weighted remainders of `eq:plaquette-increment`, including replacement of
the curvature by `F`. On the coarse lattice we use the transported mean for `F`. -/
theorem exists_norm_weightedIncrement_sub_le [NeZero N] (hG : G.LieInput) :
    ∃ C : ℝ, 0 < C ∧ ∀ {n : ℕ} [NeZero n] (w : Site n → ℝ) (S : Finset (Site n))
      (U : Config N n) (ξ : Form1 N n) (F : Form2 N n) {a t s ρ r D : ℝ},
      0 < a → a ≤ t → a / t ≤ r → 0 ≤ ρ → 2 * ρ ≤ 1 → 0 ≤ D →
      (#S : ℝ) ≤ (4 * s / (a / t)) ^ 4 →
      (∀ x, |w x| ≤ 1) → (∀ x ∉ S, w x = 0) →
      (∀ x, w x ≠ 0 → ∀ μ ν, μ < ν →
        (∀ κ z, PlaqBond μ ν x κ z → U κ z ∈ G.carrier ∧ ξ κ z ∈ G.lie) ∧
        hs (((plaq U μ ν x : GLN) : Mat) - 1) ≤ 2 * ρ * (a / t) ^ 2 ∧
        IsPlaquetteFormBound U ξ a t ρ μ ν x ∧
        t ^ 2 * ‖curv (a : ℂ) hG U μ ν x - F μ ν x‖ ≤ D * ρ * r) →
      ‖weightedPlaquetteSum w (actionTerm (expMul (a : ℂ) ξ U) - actionTerm U) -
          2⁻¹ * weightedFormSquare w a (incrementForm (a : ℂ) U ξ) -
          pair2 (a : ℂ) (weightedForm w (incrementForm (a : ℂ) U ξ)) F‖ ≤
        6 * 4 ^ 4 * (C + 4 * D) * s ^ 4 * ρ ^ 2 * r := by
  obtain ⟨C, hC, H⟩ := exists_norm_actionTerm_expMul_sub_le_of_plaqBond hG
  refine ⟨8 * C, by positivity, ?_⟩
  intro n _ w S U ξ F a t s ρ r D ha hat hr hρ hρ₂ hD hc hw hS h
  have ht := ha.trans_le hat
  have hr₀ := (div_pos ha ht).trans_le hr
  have hρ₁ : ρ ≤ 1 := by linarith
  set K := incrementForm (a : ℂ) U ξ
  have he : 2⁻¹ * weightedFormSquare w a K =
      weightedPlaquetteSum w (fun μ ν x ↦ ((a ^ 4 / 2 * hs (K μ ν x) ^ 2 : ℝ) : ℂ)) := by
    simp only [weightedFormSquare, weightedPlaquetteSum, mul_sum]
    refine sum_congr rfl fun x _ ↦ sum_congr rfl fun μ _ ↦ sum_congr rfl fun ν _ ↦ ?_
    split_ifs
    · push_cast
      ring
    · exact mul_zero _
  rw [he, pair2_weightedForm, ← weightedPlaquetteSum_sub, ← weightedPlaquetteSum_sub]
  refine (norm_sum_positive_plaquettes_le S
    (C := (a / t) ^ 4 * ((8 * C + 4 * D) * ρ ^ 2 * r))
    (fun x hx μ ν _ ↦ by simp [hS x hx]) (fun x _ μ ν hμν ↦ ?_)).trans ?_
  · by_cases hx : w x = 0
    · rw [hx, Complex.ofReal_zero, zero_mul, norm_zero]
      positivity
    obtain ⟨hm, hp, hξ, hf⟩ := h x hx μ ν hμν
    have h₁ := H ha hat hρ₂ hm hp (hξ.mono (by linarith))
    have h₂ := norm_pow_four_mul_ntr_le ha.le ht
      (hξ.sq_mul_norm_incrementForm_le ht.le hρ₁) hf
    rw [mul_sub, ntr_sub, mul_sub] at h₂
    simp only [Pi.sub_apply, norm_mul (w x : ℂ), Complex.norm_real, Real.norm_eq_abs]
    refine (mul_le_of_le_one_left (norm_nonneg _) (hw x)).trans ?_
    refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
      ((add_le_add h₁ h₂).trans ?_)
    calc _ = (a / t) ^ 4 * (8 * C * ρ ^ 2 * (ρ * (a / t)) + 4 * D * ρ ^ 2 * r) := by ring
      _ ≤ (a / t) ^ 4 * (8 * C * ρ ^ 2 * r + 4 * D * ρ ^ 2 * r) := by
        gcongr
        exact (mul_le_of_le_one_left (by positivity) hρ₁).trans hr
      _ = _ := by ring
  · refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc
      (by norm_num : (0 : ℝ) ≤ 6)) (by positivity)).trans_eq ?_
    field_simp

open Classical in
/-- The sites within `d` block sides of a supported site in `lem:artefact-increment`.
Counting whole blocks loses only a numerical factor. -/
theorem IsLocalisedWeight.card_near_support_le {a s t Λ : ℝ} {w : Site n → ℝ}
    (hw : IsLocalisedWeight a (s * t) Λ w) (g : CubeGrid n) (ha : 0 < a)
    (hat : g.side * a ≤ t) (hs : 1 ≤ s) (d : ℕ) :
    (#(univ.filter fun z ↦ ∃ p, w p ≠ 0 ∧ dinf z p ≤ d * g.side) : ℝ) ≤
      ((2 * d + 1 : ℝ) * 4 * s / (a / t)) ^ 4 := by
  let D := g.meeting (univ.filter (w · ≠ 0))
  have hL : (0 : ℝ) < g.side := Nat.cast_pos.2 g.side_pos
  have ht := (mul_pos hL ha).trans_le hat
  have hc : (#(Cubes.enlargeIter d D) : ℝ) ≤ (2 * d + 1 : ℝ) ^ 4 * #D := by
    exact_mod_cast Cubes.card_enlargeIter_le_two_mul_add_one d D
  refine (Nat.cast_le.2 (card_le_card (t := g.unionSites (Cubes.enlargeIter d D)) ?_)).trans ?_
  · intro z hz
    obtain ⟨p, hp, hd⟩ := (mem_filter.1 hz).2
    refine CubeGrid.mem_unionSites.2 (Cubes.mem_enlargeIter.2 ⟨g.cubeOf p,
      CubeGrid.mem_meeting_iff_exists_cubeOf_eq.2 ⟨p, by simpa using hp, rfl⟩, ?_⟩)
    refine Cubes.Near.symm (CubeGrid.near_cubeOf_iff_dinf_centre_le.2 ?_)
    exact (dinf_triangle _ p _).trans (by
      rw [add_comm, mul_comm g.side]
      exact add_le_add (g.dinf_centre_cubeOf_le p) hd)
  · rw [g.card_unionSites, Nat.cast_mul, Nat.cast_pow]
    refine (mul_le_mul_of_nonneg_right (hc.trans (mul_le_mul_of_nonneg_left
      (hw.card_meeting_le_step ha hat hs) (by positivity))) (by positivity)).trans_eq ?_
    field_simp

end WilsonLoop

namespace MultiscaleAverages

variable {h m k j : ℕ}

/-- A comparison with every transported reader bounds the difference from the
transpose average over the `L²` readers (`eq:two-form-average`, `lem:artefact-increment`). -/
theorem norm_Q2stepT_sub_le (hj : j < k) {V : Config N (nn h m k j)} (hV : V.IsGaugeField)
    (A : Form2 N (nn h m k (j + 1))) {μ ν : Fin 4} (hμν : μ ≠ ν)
    (z : Site (nn h m k j)) (B : Mat) {b : ℝ}
    (hcomp : ∀ y, z ∈ boxR (up h m k j y) (loD h) (hiD h μ ν) →
      ‖A μ ν y - Ad (uG V (up h m k j y) h z) B‖ ≤ b) :
    ‖Q2stepT hj V A μ ν z - B‖ ≤ b := by
  rw [Q2stepT, ← sum_product', ← Nat.cast_pow]
  refine norm_inv_smul_sum_sub_le (by positivity) (by simp [sq]) fun p hp ↦ ?_
  obtain ⟨hs, ht⟩ := mem_product.1 hp
  set w := z - p.1 • unit _ μ - p.2 • unit _ ν
  set y := blockIndex hj w
  have hu : ((uG V (up h m k j y) h z : GLN) : Mat) ∈ unitaryGroup (Fin N) ℂ :=
    hol_unitary' V hV _
  rw [← SupportCont.opNorm_Ad_unitary hu, Ad_sub, ← Ad_mul, mul_inv_cancel, Ad_one]
  refine hcomp y ?_
  obtain ⟨x, hx⟩ := exists_eq_ofs_blockIndex hj w
  have H := plaqIn_translate (y₀ := up h m k j y) hμν (offP_inM h x)
    (mem_range.1 hs) (mem_range.1 ht)
  have e : w + p.1 • unit _ μ + p.2 • unit _ ν = z := by unfold w; abel
  change w = ofs (up h m k j y) (offP h x) at hx
  rw [← hx, e] at H
  exact H.1

/-- The variation of the weight and the transported form at one reader of a fine
plaquette (`lem:artefact-increment`). Only a supported reader needs a comparison. -/
private theorem norm_weighted_sub_le {X Y : Mat} {u v t ρ C r : ℝ}
    (hr : 0 ≤ r) (hC : 0 ≤ C) (hu : |u| ≤ 1) (hd : |u - v| ≤ 40 * r)
    (hy : t ^ 2 * ‖Y‖ ≤ 4 * ρ) (h : u ≠ 0 → t ^ 2 * ‖X - Y‖ ≤ C * ρ * r) :
    t ^ 2 * ‖(u : ℂ) • X - (v : ℂ) • Y‖ ≤ (C + 160) * ρ * r := by
  have hρ : 0 ≤ ρ := by linarith [(by positivity : 0 ≤ t ^ 2 * ‖Y‖)]
  have he : (u : ℂ) • X - (v : ℂ) • Y =
      (u : ℂ) • (X - Y) + ((u - v : ℝ) : ℂ) • Y := by
    rw [Complex.ofReal_sub, sub_smul, smul_sub]; abel
  rw [he]
  refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (sq_nonneg _)).trans ?_
  rw [mul_add, norm_smul, norm_smul, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, mul_left_comm, mul_left_comm (t ^ 2)]
  refine (add_le_add (b := C * ρ * r) ?_ (mul_le_mul hd hy (by positivity)
    (by positivity))).trans_eq (by ring)
  by_cases h0 : u = 0
  · rw [h0, abs_zero, zero_mul]; positivity
  exact (mul_le_of_le_one_left (by positivity) hu).trans (h h0)

/-- The pairings with the transported mean and with the fine curvature in
`lem:artefact-increment`. In particular no continuity of the fine curvature is required. -/
theorem norm_pair2_weighted_Q2step_sub_le [NeZero N] (hj : j < k)
    {V : Config N (nn h m k j)} (hV : V.IsGaugeField) (hG : G.LieInput)
    {a t s ρ r C : ℝ} (ha : 0 < a) (hat : ((2 * h + 1 : ℕ) : ℝ) * a ≤ t)
    (hs₁ : 1 ≤ s) (hC : 0 ≤ C) (hr : ((2 * h + 1 : ℕ) : ℝ) * a / t ≤ r)
    {w : Site (nn h m k j) → ℝ} (hw : IsLocalisedWeight a (s * t) (20 / t) w)
    (A : Form2 N (nn h m k (j + 1))) (B : Form2 N (nn h m k j))
    (hB : ∀ p, w p ≠ 0 → ∀ z, dinf z p ≤ 2 * (2 * h + 1) → ∀ μ ν, μ < ν →
      t ^ 2 * ‖B μ ν z‖ ≤ 4 * ρ ∧ hs (((plaq V μ ν z : GLN) : Mat) - 1) ≤ ρ * (a / t) ^ 2)
    (hAB : ∀ y, w (up h m k j y) ≠ 0 → ∀ μ ν, μ < ν →
      ∀ z ∈ boxR (up h m k j y) (loD h) (hiD h μ ν),
      t ^ 2 * ‖A μ ν y - Ad (uG V (up h m k j y) h z) (B μ ν z)‖ ≤ C * ρ * r) :
    ‖pair2 ((a : ℂ) * (2 * h + 1 : ℕ)) (weightedForm (w ∘ up h m k j) A)
        (Q2step h m k j V (curv a hG V)) -
      pair2 a (weightedForm w B) (curv a hG V)‖ ≤
      6 * 20 ^ 4 * ((C + 160) * Real.sqrt N) * s ^ 4 * ρ ^ 2 * r := by
  classical
  let g : CubeGrid (nn h m k j) := ⟨2 * h + 1, nn h m k (j + 1), ⟨h, rfl⟩,
    (nn_succ h m k j hj).symm⟩
  let S := univ.filter fun z ↦ ∃ p, w p ≠ 0 ∧ dinf z p ≤ 2 * (2 * h + 1)
  have hc : (#S : ℝ) ≤ (20 * s / (a / t)) ^ 4 := by
    convert hw.card_near_support_le g ha hat hs₁ 2 using 1
    norm_num
  have ht := (mul_pos (by positivity) ha).trans_le hat
  have hr₀ := (div_pos (by positivity) ht).trans_le hr
  set P := weightedForm (w ∘ up h m k j) A
  set Q := weightedForm w B
  have hz (z : Site (nn h m k j)) y {μ ν} (hy : z ∈ boxR (up h m k j y) (loD h) (hiD h μ ν)) :
      dinf z (up h m k j y) ≤ 2 * (2 * h + 1) := by
    refine dinf_le_of_mem_boxR_of_bounds hy fun i ↦ ?_
    simp only [loD, hiD]; split <;> omega
  set b := ((C + 160) * Real.sqrt N) * ρ ^ 2 * r
  have hb : 0 ≤ b := by unfold b; positivity
  rw [← pair2_Q2stepT hj, ← pair2_sub_left]
  let R := Q2stepT hj V P - Q
  change ‖pair2 a R (curv a hG V)‖ ≤ _
  rw [← weightedForm_one R, pair2_weightedForm]
  refine (norm_sum_positive_plaquettes_le S (C := (a / t) ^ 4 * b)
    (fun z hS μ ν hμν ↦ ?_) (fun z hS μ ν hμν ↦ ?_)).trans ?_
  · have hw₀ p (hp : dinf z p ≤ 2 * (2 * h + 1)) : w p = 0 := by
      by_contra hn
      exact hS (mem_filter.2 ⟨mem_univ _, p, hn, hp⟩)
    have h0 : R μ ν z = 0 := norm_le_zero_iff.mp <|
      norm_Q2stepT_sub_le hj hV P hμν.ne z (Q μ ν z) fun y hy ↦ by
        simp [P, Q, weightedForm, hw₀ _ (hz z y hy), hw₀ z (by simp), Ad]
    simp [h0, ntr]
  · obtain ⟨p, hp, hd⟩ := (mem_filter.1 hS).2
    obtain ⟨hK, hF⟩ := hB p hp z hd μ ν hμν
    have hR : t ^ 2 * ‖R μ ν z‖ ≤ (C + 160) * ρ * r := by
      rw [← le_div_iff₀' (by positivity)]
      refine norm_Q2stepT_sub_le hj hV P hμν.ne z (Q μ ν z) fun y hy ↦ ?_
      have hu : ((uG V (up h m k j y) h z : GLN) : Mat) ∈ unitaryGroup (Fin N) ℂ :=
        hol_unitary' V hV _
      rw [le_div_iff₀' (by positivity), show Q μ ν z = (w z : ℂ) • B μ ν z from rfl, Ad_smul]
      refine norm_weighted_sub_le hr₀.le hC (hw.abs_le_one (up h m k j y)) ?_
        (by rw [SupportCont.opNorm_Ad_unitary hu]; exact hK)
        (fun hw' ↦ hAB y hw' μ ν hμν z hy)
      have hdist : (dinf (up h m k j y) z : ℝ) ≤ 2 * ((2 * h + 1 : ℕ) : ℝ) := by
        rw [dinf_comm]; exact_mod_cast hz z y hy
      calc _ ≤ _ := hw.abs_sub_le _ _
        _ ≤ 20 / t * (a * (2 * ((2 * h + 1 : ℕ) : ℝ))) := by gcongr
        _ = 40 * (((2 * h + 1 : ℕ) : ℝ) * a / t) := by ring
        _ ≤ _ := by gcongr
    have hcurv : t ^ 2 * ‖curv (a : ℂ) hG V μ ν z‖ ≤ Real.sqrt N * ρ := by
      refine (mul_le_mul_of_nonneg_left (norm_curv_le_hs _ hG hV μ ν z) (sq_nonneg t)).trans ?_
      rw [Complex.norm_real, Real.norm_of_nonneg ha.le]
      calc _ ≤ t ^ 2 * (a⁻¹ ^ 2 * (Real.sqrt N * (ρ * (a / t) ^ 2))) := by gcongr
        _ = _ := by field_simp
    rw [Complex.ofReal_one, one_mul]
    exact (norm_pow_four_mul_ntr_le ha.le ht hR hcurv).trans_eq (by unfold b; ring)
  · refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc
      (by norm_num : (0 : ℝ) ≤ 6)) (by positivity)).trans_eq ?_
    unfold b
    field_simp

local notation "L" => (2 * h + 1 : ℕ)
local notation "avg" => firstAverage (fun _ ↦ True) (fun W ↦ LogM (W : Mat))

/-- The two local estimates on the logarithmic average used in `lem:artefact-increment`,
from `lem:average-curvature` and Core `prop:regular-averages`(i). The fine lattice
size need only be propositionally equal to the block size times the coarse size. -/
theorem exists_avgM_plaquette_bounds [NeZero N] [CompactSpace G.carrier] (hG : G.LieInput) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ {n l : ℕ} [NeZero n] [NeZero l], n = L * l →
      2 * L + 2 ≤ n → ∀ (V : Config N n), IsGField G V → ∀ (U : Config N l)
      (ι : Site l → Site n), (∀ z i, ι z i = ((L * (z i).val : ℕ) : ZMod n)) →
      (∀ κ z, U κ z = avgM V (ι z) κ h) → ∀ (a : ℝ) (y : Site l) (μ ν : Fin 4)
      {D : ℝ}, 0 ≤ D → D ≤ c →
      PlaqBoundHS V (boxR (ι y) (loD h) (hiD h μ ν)) (D / (L : ℝ) ^ 2) →
      (∀ κ z, PlaqBond μ ν y κ z →
        PlaqBoundHS V (boxR (ι z) (loD h) (hiD h κ κ)) (D / (L : ℝ) ^ 2)) →
      (∀ κ z, PlaqBond μ ν y κ z → U κ z ∈ G.carrier) ∧
      hs (((plaq U μ ν y : GLN) : Mat) - 1) ≤ 2 * D ∧
      ((L : ℝ) * a) ^ 2 * ‖curv (((L : ℝ) * a : ℝ) : ℂ) hG U μ ν y -
        ((L : ℂ) ^ 2)⁻¹ • meanTransport V (ι y) μ ν h L (offP h) (curv a hG V μ ν)‖ ≤
        C * D ^ 2 := by
  obtain ⟨r, hr⟩ := G.exists_isLogRadius
  obtain ⟨c, C, hc, hC, H⟩ := exists_coarse_plaquette_bounds hr hG
  have := hr.pos
  have hN : (0 : ℝ) < N := Nat.cast_pos.2 (NeZero.pos _)
  refine ⟨min c (r / (Real.sqrt N * 4)), C, by positivity, hC, ?_⟩
  intro n l _ _ e hn V hV U ι hι hU a y μ ν D hD hDc hP hb
  subst n
  have hi : ι = scaleSite L := funext fun z ↦ funext (hι z)
  subst ι
  let X : GField G (L * l) := fun κ z ↦ ⟨V κ z, hV κ z⟩
  have hL : (0 : ℝ) < L := by positivity
  have hl : L / 2 = h := by omega
  have hs : Real.sqrt N * (4 * (L : ℝ) ^ 2 * (D / (L : ℝ) ^ 2)) ≤ r := by
    rw [mul_assoc 4, mul_div_cancel₀ _ (by positivity), ← mul_assoc]
    exact (le_div_iff₀' (by positivity)).1 (le_min_iff.mp hDc).2
  have he κ z (hz : PlaqBond μ ν y κ z) : U κ z = (blockAverage G hr L X).toConfig κ z := by
    have hloop := X.avgLoopsAt_of_plaqBoundHS ⟨h, rfl⟩ (by positivity) hs κ z (by
      rw [hl]
      exact (hb κ z hz).mono (Set.union_subset (regB_subset_boxR _ _) (regB_cPlus_subset_boxR _ _))
        le_rfl)
    rw [hU, GField.toConfig, coe_blockAverage_apply,
      Config.blockAverage_eq_avgM ⟨h, rfl⟩ hloop, hl]
    rfl
  refine ⟨fun κ z hz ↦ (he κ z hz).symm ▸ (blockAverage G hr L X).isGField_toConfig κ z, ?_⟩
  have hbound := H ⟨h, rfl⟩ hn X ((L : ℝ) * a) y μ ν hD (le_min_iff.mp hDc).1
    (by rw [hl]; exact hP)
  have he' : (((L : ℝ) * a : ℝ) : ℂ) / L = (a : ℂ) := by
    rw [Complex.ofReal_mul, Complex.ofReal_natCast,
      mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 (by omega))]
  rw [meanCurv, hl, he'] at hbound
  rw [curv, RetainedUnit.plaq_congr he]
  exact hbound

/-- The boxes of the four bonds of a coarse plaquette stay within `3h + 1` of its corner, as the
box of the plaquette does (Supplement, `lem:moved-average`, `lem:average-curvature`). -/
theorem dinf_le_three_mul_add_one_of_plaqBond_boxR (hj : j < k) {μ ν κ : Fin 4}
    {y z : Site (nn h m k (j + 1))} (hμν : μ ≠ ν) (hz : PlaqBond μ ν y κ z) {x}
    (hx : x ∈ boxR (up h m k j z) (loD h) (hiD h κ κ)) :
    dinf x (up h m k j y) ≤ 3 * h + 1 := by
  rcases hz with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact dinf_le_of_mem_boxR_union_cPlus hμν (.inl hx)
  · rw [← cPlus_up hj] at hx
    exact dinf_le_of_mem_boxR_union_cPlus hμν.symm (.inr hx)
  · rw [← cPlus_up hj] at hx
    exact dinf_le_of_mem_boxR_union_cPlus hμν (.inr hx)
  · exact dinf_le_of_mem_boxR_union_cPlus hμν.symm (.inl hx)

/-- The boxes of the four bonds stay in the comparison neighbourhood for
`lem:artefact-increment`. -/
theorem dinf_le_of_plaqBond_boxR (hj : j < k) {μ ν κ : Fin 4} {y z : Site (nn h m k (j + 1))}
    (hμν : μ ≠ ν) (hz : PlaqBond μ ν y κ z) {x}
    (hx : x ∈ boxR (up h m k j z) (loD h) (hiD h κ κ)) :
    dinf x (up h m k j y) ≤ 2 * L :=
  (dinf_le_three_mul_add_one_of_plaqBond_boxR hj hμν hz hx).trans (by omega)

/-- **The first average at one coarse plaquette** `p' = p_{μν}(y)`: the moved-average identity holds
on its four bonds (`lem:moved-average`), its plaquette is at most `2ϱ (a₀/t)²` (Core
`prop:regular-averages`(i)), and its curvature is within `C ϱ² (a₀/t) t⁻²` of the transported mean
`Q^{(2)}(V) F(V)` (`lem:average-curvature`), `a₀ = L a`. The plaquettes of `V` with corners within
`3h + 1` of the corner of `p'` are at most `ϱ (a/t)²`, and `t ‖ξ‖ ≤ ϱ` at the sites there. -/
theorem exists_firstAverage_coarse_bounds [NeZero N] [CompactSpace G.carrier] (hG : G.LieInput)
    (hh : 1 ≤ h) :
    ∃ c C C₂ C₃ : ℝ, 0 < c ∧ 0 < C ∧ ∀ {m k : ℕ}, 1 ≤ m + k →
      ∀ (V : Config N (nn h m (k + 1) 0)), IsGField G V →
      ∀ (ξ : Form1 N (nn h m (k + 1) 0)) {a t ρ : ℝ}, 0 < a → (L : ℝ) * a ≤ t →
      0 ≤ ρ → ρ ≤ c → ∀ (y : Site (nn h m (k + 1) 1)) (μ ν : Fin 4), μ ≠ ν →
      PlaqBoundHS V {z | dinf z (up h m (k + 1) 0 y) ≤ 3 * h + 1} (ρ * (a / t) ^ 2) →
      (∀ κ z, dinf z (up h m (k + 1) 0 y) ≤ 3 * h + 1 → t * ‖ξ κ z‖ ≤ ρ) →
      (∀ κ z, PlaqBond μ ν y κ z →
        MovedAverageAt G V a t ξ κ z C₂ C₃ ∧ avg V κ (Site.cast (nn_succ_succ h m k 0) z)
          ∈ G.carrier) ∧
      hs (((plaq (avg V) μ ν (Site.cast (nn_succ_succ h m k 0) y) : GLN) : Mat) - 1) ≤
        2 * ρ * ((L : ℝ) * a / t) ^ 2 ∧
      t ^ 2 * ‖curv (((L : ℝ) * a : ℝ) : ℂ) hG (avg V) μ ν (Site.cast (nn_succ_succ h m k 0) y) -
        Q2step h m (k + 1) 0 V (curv a hG V) μ ν y‖ ≤ C * ρ ^ 2 * ((L : ℝ) * a / t) := by
  classical
  have hc := movedAverageRadius_pos G G.isClosed_mats h
  obtain ⟨C₂, C₃, _, _, H⟩ := exists_movedAverageAt_of_restrictF G G.isClosed_mats h hh le_rfl
  obtain ⟨c, C, hc', hC, H'⟩ := exists_avgM_plaquette_bounds (h := h) hG
  refine ⟨min c (movedAverageRadius G G.isClosed_mats h / 2), C, C₂, C₃,
    by positivity, hC, ?_⟩
  intro m k hmk V hV ξ a t ρ ha hat hρ hsmall y μ ν hμν hP hξ
  obtain ⟨hρc, hhalf⟩ := by simpa only [le_min_iff] using hsmall
  have hlt : ρ < movedAverageRadius G G.isClosed_mats h := by linarith
  have hn : 4 * h + 4 ≤ nn h m (k + 1) 0 := by
    simpa only [nn, Nat.sub_zero, Nat.add_assoc] using
      four_mul_add_four_le_nn hh hmk (Nat.succ_pos 0)
  have hL : (1 : ℝ) ≤ L := by exact_mod_cast Nat.le_add_left 1 (2 * h)
  have hat' := (le_mul_of_one_le_left ha.le hL).trans hat
  have ht := ha.trans_le hat'
  set q := (L : ℝ) * a / t
  have hq : 0 < q := by unfold q; positivity
  have hq₁ : q ≤ 1 := (div_le_one ht).2 hat
  let f := up h m (k + 1) 0
  have hb κ z (hz : PlaqBond μ ν y κ z) :
      PlaqBoundHS V (boxR (f z) (loD h) (hiD h κ κ)) (ρ * (a / t) ^ 2) :=
    hP.mono (fun _ hx ↦ dinf_le_three_mul_add_one_of_plaqBond_boxR (Nat.succ_pos k) hμν hz hx)
      le_rfl
  have hU κ z : avg V κ (Site.cast (nn_succ_succ h m k 0) z) = avgM V (f z) κ h := by
    rw [firstAverage, Config.cast_apply_cast, Mcfg_LogM]
  have e : ρ * q ^ 2 / (L : ℝ) ^ 2 = ρ * (a / t) ^ 2 := by unfold q; field_simp
  have hpn : 2 * L + 2 ≤ nn h m (k + 1) 0 := by omega
  have hP' : PlaqBoundHS V (boxR (f y) (loD h) (hiD h μ ν)) (ρ * q ^ 2 / (L : ℝ) ^ 2) := by
    rw [e]
    refine hP.mono (fun x hx ↦ dinf_le_of_mem_boxR_of_bounds hx fun σ ↦ ?_) le_rfl
    simp only [loD, hiD]
    split <;> omega
  have hsmall' : ρ * q ^ 2 ≤ c :=
    (mul_le_of_le_one_right hρ (pow_le_one₀ hq.le hq₁)).trans hρc
  have hb' : ∀ κ z, PlaqBond μ ν y κ z →
      PlaqBoundHS V (boxR (f z) (loD h) (hiD h κ κ)) (ρ * q ^ 2 / (L : ℝ) ^ 2) := by
    rw [e]
    exact hb
  let U : Config N (nn h m (k + 1) 1) := fun κ z ↦ avg V κ (Site.cast (nn_succ_succ h m k 0) z)
  have hι : ∀ z i, f z i = ((L * (z i).val : ℕ) : ZMod (nn h m (k + 1) 0)) := fun _ _ ↦ rfl
  obtain ⟨hg, hp, hf⟩ := H' (n := nn h m (k + 1) 0) (l := nn h m (k + 1) 1)
    (nn_succ h m (k + 1) 0 (Nat.succ_pos k)) hpn V hV U f hι hU a y μ ν
    (D := ρ * q ^ 2) (by positivity) hsmall' hP' hb'
  refine ⟨fun κ z hz ↦ ⟨?_, hg κ z hz⟩, by rw [mul_assoc]; exact hp, ?_⟩
  · refine H hmk V hV _ _ (hb κ z hz)
      ((mul_le_of_le_one_right hρ (pow_le_one₀ (by positivity) ((div_le_one ht).2 hat'))).trans
        hlt.le) a t ha ht ξ κ z (lt_of_le_of_lt (norm_restrictF_box_le hρ ?_) hlt) subset_rfl
    intro i x hx
    rw [Pi.smul_apply, Pi.smul_apply, norm_smul, Complex.norm_real, Real.norm_of_nonneg ha.le]
    exact (mul_le_mul_of_nonneg_right hat' (norm_nonneg _)).trans (hξ i x
      (dinf_le_three_mul_add_one_of_plaqBond_boxR (Nat.succ_pos k) hμν hz
        ⟨_, inBox_of_bmp hx.1, (StraightExtension.ofs_rep _ _ _).symm⟩))
  · refine le_of_mul_le_mul_left ?_ (pow_pos hq 2)
    rw [← mul_assoc, ← mul_pow, show q * t = (L : ℝ) * a from div_mul_cancel₀ _ ht.ne']
    refine hf.trans ?_
    calc _ = q ^ 2 * (C * ρ ^ 2 * q ^ 2) := by ring
      _ ≤ _ := by gcongr; exact pow_le_of_le_one hq.le hq₁ two_ne_zero

/-- At one coarse plaquette, the moved-average identity holds on its boundary
and the curvature may be replaced by the transported mean (`lem:artefact-increment`,
`lem:moved-average`, `lem:average-curvature`). -/
theorem exists_increment_coarse_bounds [NeZero N] [CompactSpace G.carrier] (hG : G.LieInput)
    (hh : 1 ≤ h) :
    ∃ c C C₂ C₃ : ℝ, 0 < c ∧ 0 < C ∧ ∀ {m k : ℕ}, 1 ≤ m + k →
      ∀ (V : Config N (nn h m (k + 1) 0)), IsGField G V →
      ∀ (ξ : Form1 N (nn h m (k + 1) 0)) {a t ρ r : ℝ}, 0 < a → (L : ℝ) * a ≤ t →
      0 ≤ ρ → ρ ≤ c → (L : ℝ) * a / t ≤ r →
      ∀ (y : Site (nn h m (k + 1) 1)) (μ ν : Fin 4), μ < ν →
      (∀ κ κ' z, dinf z (up h m (k + 1) 0 y) ≤ 2 * L →
        hs (((plaq V κ κ' z : GLN) : Mat) - 1) ≤ ρ * (a / t) ^ 2) →
      (∀ κ z, dinf z (up h m (k + 1) 0 y) ≤ 2 * L → t * ‖ξ κ z‖ ≤ ρ) →
      (∀ κ z, PlaqBond μ ν y κ z →
        MovedAverageAt G V a t ξ κ z C₂ C₃ ∧ avg V κ (Site.cast (nn_succ_succ h m k 0) z)
          ∈ G.carrier) ∧
      hs (((plaq (avg V) μ ν (Site.cast (nn_succ_succ h m k 0) y) : GLN) : Mat) - 1) ≤
        2 * ρ * ((L : ℝ) * a / t) ^ 2 ∧
      t ^ 2 * ‖curv (((L : ℝ) * a : ℝ) : ℂ) hG (avg V) μ ν (Site.cast (nn_succ_succ h m k 0) y) -
        Q2step h m (k + 1) 0 V (curv a hG V) μ ν y‖ ≤ C * ρ * r := by
  obtain ⟨c, C, C₂, C₃, hc, hC, H⟩ := exists_firstAverage_coarse_bounds (h := h) hG hh
  refine ⟨min c 1, C, C₂, C₃, by positivity, hC, ?_⟩
  intro m k hmk V hV ξ a t ρ r ha hat hρ hρc hr y μ ν hμν hP hξ
  have hLa : 0 ≤ (L : ℝ) * a := by positivity
  have hq : 0 ≤ (L : ℝ) * a / t := div_nonneg hLa (hLa.trans hat)
  have hd {z} (hz : dinf z (up h m (k + 1) 0 y) ≤ 3 * h + 1) :
      dinf z (up h m (k + 1) 0 y) ≤ 2 * L := hz.trans (by omega)
  obtain ⟨h₁, h₂, h₃⟩ := H hmk V hV ξ ha hat hρ (hρc.trans (min_le_left _ _)) y μ ν hμν.ne
    (fun i j x hx ↦ hP i j x (hd hx.1)) fun κ z hz ↦ hξ κ z (hd hz)
  refine ⟨h₁, h₂, h₃.trans ?_⟩
  have hρ₂ : ρ ^ 2 ≤ ρ := pow_le_of_le_one hρ (hρc.trans (min_le_right _ _)) two_ne_zero
  gcongr

/-- Collect the two remainders, the half-square and the pairing
in `lem:artefact-increment`. -/
private theorem norm_increment_le {A B X Y P Q : ℂ} {c d e f t : ℝ}
    (ha : ‖A - 2⁻¹ * X - P‖ ≤ c * t) (hb : ‖B - 2⁻¹ * Y - Q‖ ≤ d * t)
    (hs : ‖X - Y‖ ≤ e * t) (hp : ‖P - Q‖ ≤ f * t) :
    ‖A - B‖ ≤ (c + d + e / 2 + f) * t := by
  rw [show A - B = (A - 2⁻¹ * X - P) - (B - 2⁻¹ * Y - Q) + 2⁻¹ * (X - Y) + (P - Q)
    by ring]
  refine norm_add₃_le.trans ?_
  rw [norm_mul, norm_inv, Complex.norm_ofNat]
  exact (add_le_add (add_le_add ((norm_sub_le _ _).trans (add_le_add ha hb))
    (mul_le_mul_of_nonneg_left hs (by positivity))) hp).trans_eq (by ring)

/-- **The increment of the blocking artefact** (Supplement, `lem:artefact-increment`).
Here `a` is the fine spacing and `t` is any observation scale at least `La`. The weight
may be signed and supported in a cube of side `2st`. Fields are extended off the region
of interest. The tests around supported sites use only bonds within `4L` fine spacings,
including the shifted values and the shortest paths in the Hölder condition. -/
theorem exists_abs_artefact_increment_le [NeZero N] (G : GaugeGroup N)
    [CompactSpace G.carrier] (hG : G.LieInput)
    (h : ℕ) (hh : 1 ≤ h) {β : ℝ} (hβ : 0 < β) (hβ₁ : β < 1) :
    ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ {m k : ℕ}, 1 ≤ m + k →
      ∀ (V : Config N (nn h m (k + 1) 0)), LatticeKappa.IsGField G V →
      ∀ (ξ : Form1 N (nn h m (k + 1) 0)), (∀ κ z, ξ κ z ∈ G.lie) →
      ∀ {a t s ρ : ℝ}, 0 < a → ((2 * h + 1 : ℕ) : ℝ) * a ≤ t → 1 ≤ s → ρ ≤ c →
      ∀ (w : Site (nn h m (k + 1) 0) → ℝ), IsLocalisedWeight a (s * t) (20 / t) w →
      (∀ p, w p ≠ 0 → ∀ κ κ' z z', dinf z p ≤ 2 * (2 * h + 1 : ℕ) + 1 →
        dinf z' p ≤ 2 * (2 * h + 1 : ℕ) →
        t * ‖ξ κ z‖ + t ^ 2 * ‖Dfw (a : ℂ) V κ' (ξ κ) z'‖ ≤ ρ) →
      (∀ p, w p ≠ 0 → ∀ κ κ' z,
        dinf z p ≤ 2 * (2 * h + 1 : ℕ) →
        hs (((plaq V κ κ' z : GLN) : Mat) - 1) ≤ ρ * (a / t) ^ 2) →
      (∀ y, w (up h m (k + 1) 0 y) ≠ 0 → ∀ κ κ' x x'' γ,
        dinf x (up h m (k + 1) 0 y) ≤ 2 * (2 * h + 1 : ℕ) →
        dinf x'' (up h m (k + 1) 0 y) ≤ 2 * (2 * h + 1 : ℕ) → IsShortest x x'' γ →
        a * d1 x x'' ≤ t →
        t ^ 2 * ‖Ad (V.hol γ) (Dfw (a : ℂ) V κ (ξ κ') x'') - Dfw (a : ℂ) V κ (ξ κ') x‖ ≤
          ρ * (a * d1 x x'' / t) ^ β) →
      (∀ y, w (up h m (k + 1) 0 y) ≠ 0 → ∀ κ κ' z,
        dinf z (y.cast (nn_succ_succ h m k 0)) ≤ 1 →
        t * ‖firstMovedField V a ξ κ z‖ +
          t ^ 2 * ‖Dfw ((((2 * h + 1 : ℕ) : ℝ) * a : ℝ) : ℂ) (avg V) κ'
            (firstMovedField V a ξ κ) (y.cast (nn_succ_succ h m k 0))‖ ≤ ρ) →
      ‖(weightedAction (w ∘ (firstGrid h m k).centre) (avg (expMul (a : ℂ) ξ V)) -
          weightedAction w (expMul (a : ℂ) ξ V)) -
        (weightedAction (w ∘ (firstGrid h m k).centre) (avg V) - weightedAction w V)‖ ≤
        C * s ^ 4 * ρ ^ 2 * (((2 * h + 1 : ℕ) : ℝ) * a / t) ^ β := by
  classical
  obtain ⟨c₀, D, C₂, C₃, hc₀, hD, H⟩ := exists_increment_coarse_bounds hG hh
  obtain ⟨c₁, E, hc₁, hE, Hs⟩ := exists_norm_weightedFormSquare_sub_le G hG h hh hβ hβ₁
  obtain ⟨c₂, F, hc₂, hF, Hf⟩ := exists_norm_incrementForm_sub_le G hG h hh hβ hβ₁
  obtain ⟨C, hC, Hr⟩ := exists_norm_weightedIncrement_sub_le hG
  let K := 6 * 4 ^ 4 * (C + 4 * D) + 6 * 4 ^ 4 * C + E / 2 +
    6 * 20 ^ 4 * ((F + 160) * Real.sqrt N)
  have hK : 0 ≤ K := by unfold K; positivity
  refine ⟨min (min c₀ c₁) (min c₂ (1 / 2)), K, by positivity, hK, ?_⟩
  intro m k hmk V hV ξ hξ a t s ρ ha hat hs₁ hsmall w hw hsize hpl hholder hY
  obtain ⟨⟨h₀, h₁⟩, h₂, hhalf⟩ := by simpa only [le_min_iff] using hsmall
  let g := firstGrid h m k
  let b := ((2 * h + 1 : ℕ) : ℝ) * a
  have hb : 0 < b := by unfold b; positivity
  have ht := hb.trans_le hat
  have hat' : a ≤ b := le_mul_of_one_le_left ha.le (by exact_mod_cast Nat.le_add_left 1 (2 * h))
  set r := (b / t) ^ β
  have hr : b / t ≤ r := by
    simpa using Real.rpow_le_rpow_of_exponent_ge (div_pos hb ht) ((div_le_one ht).2 hat) hβ₁.le
  by_cases hρ : 0 ≤ ρ
  case neg =>
    have hneg := lt_of_not_ge hρ
    have hw₀ : w = 0 := funext fun p ↦ by
      by_contra hp
      exact hneg.not_ge (le_trans (by positivity) (hsize p hp 0 0 p p (by simp) (by simp)))
    subst w
    simp only [weightedAction, plaquetteAction, Function.comp_apply, Pi.zero_apply,
      Complex.ofReal_zero, zero_mul, ite_self, sum_const_zero, sub_zero, norm_zero]
    positivity
  have hρ₂ : 2 * ρ ≤ 1 := by linarith
  have hf p hp i j z z' (hz : dinf z p ≤ 2 * (2 * h + 1)) :=
    hsize p hp i j z z' (by omega)
  let f := up h m (k + 1) 0
  have hA y (hy : w (f y) ≠ 0) μ ν hμν := H hmk V hV ξ ha hat hρ h₀ hr y μ ν hμν
    (hpl _ hy) fun i z hz ↦ le_of_add_le_of_nonneg_left (hf _ hy i 0 z z hz hz) (by positivity)
  have hB p hp z (hz : dinf z p ≤ 2 * (2 * h + 1)) μ ν :=
    IsPlaquetteFormBound.of_dinf_le_one (U := V) (X := ξ) (a := a) ht.le (x := z)
      (fun i j u hu ↦ hsize p hp i j u z (by have := dinf_triangle u z p; omega) hz) μ ν
  let W := w ∘ g.centre
  let Y := firstMovedField V a ξ
  let A := incrementForm (b : ℂ) (avg V) Y
  let B := incrementForm (a : ℂ) V ξ
  -- The squares and the two curvature pairings.
  have hs := Hs hmk V hV ξ hξ ha hat hs₁ h₁ w hw hf (fun y ↦ hpl (f y)) hholder hY
  have hp := norm_pair2_weighted_Q2step_sub_le (Nat.succ_pos k) hV.gauge hG ha hat
    hs₁ hF hr hw A B
    (fun p hwp z hz μ ν _ ↦ ⟨(hB p hwp z hz μ ν).sq_mul_norm_incrementForm_le ht.le
      (by linarith), hpl p hwp μ ν z hz⟩)
    (fun y hy μ ν _ ↦ Hf hmk V hV ξ hξ ha hat h₂ y μ ν (hpl _ hy) (hf _ hy)
      (hholder y hy) (fun i j ↦ hY y hy i j _ (by simp)))
  have eb : (b : ℂ) = (a : ℂ) * (2 * h + 1 : ℕ) := by
    unfold b
    rw [Complex.ofReal_mul, Complex.ofReal_natCast, mul_comm]
  rw [← eb] at hp
  -- Sum the two expansions, using the transported curvature in the coarse one.
  have ha' := Hr W (g.meeting (univ.filter (w · ≠ 0))) (avg V) Y
    (Q2step h m (k + 1) 0 V (curv a hG V)) hb hat hr hρ hρ₂ hD.le
    (hw.card_meeting_le_step ha hat hs₁) (fun x ↦ hw.abs_le_one _) (fun _ hx ↦
      IsLocalisedWeight.apply_centre_eq_zero hx) fun y hy μ ν hμν ↦ by
      obtain ⟨hm, hu, hq⟩ := hA y hy μ ν hμν
      exact ⟨fun κ z hz ↦ ⟨(hm κ z hz).2, ((hm κ z hz).1.real hξ).1⟩, hu,
        IsPlaquetteFormBound.of_dinf_le_one ht.le (hY y hy) μ ν, hq⟩
  have hb' := Hr w (univ.filter (w · ≠ 0)) V ξ (curv a hG V) ha (hat'.trans hat)
    ((div_le_div_of_nonneg_right hat' ht.le).trans hr) hρ hρ₂ (le_refl 0) (s := s)
    (by simpa using hw.card_near_support_le g ha hat hs₁ 0)
    hw.abs_le_one (fun x hx ↦ by simpa using hx) fun x hx μ ν _ ↦
      ⟨fun i z _ ↦ ⟨hV i z, hξ i z⟩, (hpl x hx μ ν x (by simp)).trans
        (by gcongr; linarith), hB x hx x (by simp) μ ν, by simp⟩
  rw [artefact_increment_eq (G := G) (t := t) (C₂ := C₂) (C₃ := C₃) _ _ (by
    intro y hy μ ν hμν
    have hm := (hA y hy μ ν hμν).1
    exact ⟨(hm _ _ (plaqBond_1 μ ν y)).1, (hm _ _ (plaqBond_2 μ ν y)).1,
      (hm _ _ (plaqBond_3 μ ν y)).1, (hm _ _ (plaqBond_4 μ ν y)).1⟩)]
  unfold K
  rw [mul_assoc _ (s ^ 4), mul_assoc _ (_ * ρ ^ 2)]
  exact norm_increment_le (by simpa only [mul_assoc] using ha')
    (by simpa only [mul_zero, add_zero, mul_assoc] using hb') (by simpa only [mul_assoc] using hs)
    (by simpa only [mul_assoc] using! hp)

end MultiscaleAverages

end CoreLean
