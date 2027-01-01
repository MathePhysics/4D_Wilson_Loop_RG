module

public import CoreLean.CubicNorms
public import CoreLean.WilsonLoop.Core.ActionTermLocality
public import CoreLean.WilsonLoop.Core.ArtefactIncrement
public import CoreLean.WilsonLoop.Core.LocalisedArtefact

/-!
# The increment of the blocking artefact — weighted plaquette sums

## Main definitions

* `weightedPlaquetteSum` sums a complex quantity over positive plaquettes with a weight at
  the first corner. `weightedFormSquare` uses the squared Hilbert–Schmidt norm times `a⁴`.
* `MultiscaleAverages.firstGrid` indexes the first blocks of run B by the sites of run A.

## Main statements

* `MultiscaleAverages.artefact_increment_eq` writes the difference of the two artefacts as
  the difference of weighted plaquette increments after removing the gauge at the coarse sites.
* `IsLocalisedWeight.norm_weightedFormSquare_sub_le` sums the comparison of transported forms.
* `MultiscaleAverages.exists_norm_weightedFormSquare_sub_le` applies it to `incrementForm`.

## Implementation notes

The coarse lattice sits inside the fine one via the centres. We compare forms only where
the coarse weight is nonzero. A block meeting just the fine support costs only the variation
of the weight times a fine square. With `q = La/t`, the weight varies by at most `10q`,
within the allowance `20q` of the source. We sum over at most `6 L⁴ (4s/q)⁴` pairs using
`card_meeting_le_step`, `card_unionSites` and `norm_sum_positive_plaquettes_le`.

## References

Supplement, `eq:localised-artefact`, `lem:moved-average`, `lem:artefact-increment`,
`eq:plaquette-increment`, `eq:increment-forms`.
-/

@[expose] public section

open Finset Matrix
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

open Blocks WilsonLoop

variable {N n : ℕ} [NeZero n]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

namespace WilsonLoop

/-- The sum over positive plaquettes with weight at the first corner, as in Supplement
`eq:localised-artefact`. The summand has the argument order of `actionTerm`. -/
def weightedPlaquetteSum (w : Site n → ℝ) (F : Fin 4 → Fin 4 → Site n → ℂ) : ℂ :=
  ∑ x, ∑ μ, ∑ ν, if μ < ν then (w x : ℂ) * F μ ν x else 0

/-- Subtraction inside a weighted sum, used for the changes in `lem:artefact-increment`. -/
theorem weightedPlaquetteSum_sub (w : Site n → ℝ) (F H : Fin 4 → Fin 4 → Site n → ℂ) :
    weightedPlaquetteSum w (F - H) = weightedPlaquetteSum w F - weightedPlaquetteSum w H := by
  simp only [weightedPlaquetteSum, Pi.sub_apply, mul_sub, ← sum_sub_distrib]
  refine sum_congr rfl fun x _ ↦ sum_congr rfl fun μ _ ↦ sum_congr rfl fun ν _ ↦ ?_
  split_ifs <;> simp

/-- The action is the weighted sum of its plaquette terms (`eq:localised-artefact`). -/
@[simp] theorem weightedPlaquetteSum_actionTerm (w : Site n → ℝ) (U : Config N n) :
    weightedPlaquetteSum w (actionTerm U) = weightedAction w U := by
  rfl

/-- Replacing the coarse field without changing its supported action terms preserves
the artefact (`eq:localised-artefact`). The fine corrections in the block splitting agree. -/
theorem CubeGrid.weightedAction_sub_congr (g : CubeGrid n) (W : Site g.num → ℝ)
    (w : Site n → ℝ) (A A' : Config N g.num) (B : Config N n)
    (h : ∀ y, W y ≠ 0 → ∀ μ ν, μ < ν → actionTerm A μ ν y = actionTerm A' μ ν y) :
    weightedAction W A - weightedAction w B = weightedAction W A' - weightedAction w B := by
  rw [g.weightedAction_sub_eq_block_sum_add, g.weightedAction_sub_eq_block_sum_add]
  refine congrArg (· + _) <| sum_congr rfl fun y _ ↦ sum_congr rfl fun μ _ ↦
    sum_congr rfl fun ν _ ↦ ?_
  split_ifs with hμν
  · by_cases hy : W y = 0
    · simp [hy]
    · rw [blockBracket, blockBracket, h y hy μ ν hμν]
  · rfl

/-- The artefact increment as two weighted sums for arbitrary backgrounds, allowing
a replacement of the moved coarse field on the support (`lem:artefact-increment`). -/
theorem CubeGrid.artefact_increment_eq (g : CubeGrid n) (W : Site g.num → ℝ)
    (w : Site n → ℝ) (A A' A₀ : Config N g.num) (B B₀ : Config N n)
    (h : ∀ y, W y ≠ 0 → ∀ μ ν, μ < ν → actionTerm A μ ν y = actionTerm A' μ ν y) :
    (weightedAction W A - weightedAction w B) - (weightedAction W A₀ - weightedAction w B₀) =
      weightedPlaquetteSum W (actionTerm A' - actionTerm A₀) -
      weightedPlaquetteSum w (actionTerm B - actionTerm B₀) := by
  rw [g.weightedAction_sub_congr W w A A' B h]
  simp only [weightedPlaquetteSum_sub, weightedPlaquetteSum_actionTerm]
  exact sub_sub_sub_comm _ _ _ _

/-- The square sum of Supplement `lem:artefact-increment`, before multiplication by `1/2`
in `eq:plaquette-increment`. -/
def weightedFormSquare (w : Site n → ℝ) (a : ℝ) (K : Form2 N n) : ℂ :=
  weightedPlaquetteSum w fun μ ν x ↦ ↑(a ^ 4 * hs (K μ ν x) ^ 2)

/-- Assign each fine plaquette to the parallel plaquette at its block centre
(Supplement `lem:artefact-increment`, the squares). Each coarse square occurs `L⁴` times. -/
theorem CubeGrid.weightedFormSquare_sub_eq (g : CubeGrid n) (W : Site g.num → ℝ)
    (w : Site n → ℝ) (a : ℝ) (A : Form2 N g.num) (B : Form2 N n) :
    weightedFormSquare W (g.side * a) A - weightedFormSquare w a B =
      ∑ x, ∑ μ, ∑ ν, if μ < ν then
        ((a ^ 4 * (W (g.cubeOf x) * hs (A μ ν (g.cubeOf x)) ^ 2 -
          w x * hs (B μ ν x) ^ 2) : ℝ) : ℂ) else 0 := by
  have hA : weightedFormSquare W (g.side * a) A =
      ∑ x, ∑ μ, ∑ ν, if μ < ν then
        ((a ^ 4 * (W (g.cubeOf x) * hs (A μ ν (g.cubeOf x)) ^ 2) : ℝ) : ℂ) else 0 := by
    rw [← g.sum_sites_eq_sum]
    refine sum_congr rfl fun y _ ↦ ?_
    rw [sum_comm (s := g.sites y)]
    refine sum_congr rfl fun μ _ ↦ ?_
    rw [sum_comm (s := g.sites y)]
    refine sum_congr rfl fun ν _ ↦ ?_
    split_ifs
    · rw [sum_congr rfl (g := fun _ ↦ ((a ^ 4 * (W y * hs (A μ ν y) ^ 2) : ℝ) : ℂ))
        (fun x hx ↦ by rw [CubeGrid.mem_sites.1 hx]), sum_const, g.card_sites, nsmul_eq_mul]
      push_cast
      ring
    · exact sum_const_zero.symm
  rw [hA, weightedFormSquare, weightedPlaquetteSum]
  simp only [← sum_sub_distrib]
  refine sum_congr rfl fun x _ ↦ sum_congr rfl fun μ _ ↦ sum_congr rfl fun ν _ ↦ ?_
  split_ifs
  · push_cast
    ring
  · exact sub_zero _

omit [NeZero n] in
/-- One weighted pair in Supplement `lem:artefact-increment`. Only a nonzero coarse
weight requires the comparison of the forms. -/
private theorem abs_weighted_hs_sq_sub_le [NeZero N] {G : GaugeGroup N} {A B : Mat}
    {u v t ρ C r : ℝ} (hu : |u| ≤ 1) (huv : |u - v| ≤ 20 * r) (hr : 0 ≤ r) (hC : 0 ≤ C)
    (hB : t ^ 2 * ‖B‖ ≤ 4 * ρ)
    (hAB : u ≠ 0 → t ^ 2 * ‖A‖ ≤ 4 * ρ ∧
      ∃ g ∈ G.carrier, t ^ 2 * ‖A - Ad g B‖ ≤ C * ρ * r) :
    t ^ 4 * |u * hs A ^ 2 - v * hs B ^ 2| ≤ (8 * C + 320) * ρ ^ 2 * r := by
  have hd : t ^ 4 * |u * (hs A ^ 2 - hs B ^ 2)| ≤ 8 * C * ρ ^ 2 * r := by
    by_cases h : u = 0
    · rw [h, zero_mul, abs_zero, mul_zero]
      positivity
    obtain ⟨hA, g, hg, hclose⟩ := hAB h
    rw [abs_mul]
    calc _ ≤ t ^ 4 * (1 * |hs A ^ 2 - hs B ^ 2|) := by gcongr
      _ ≤ 8 * ρ * (C * ρ * r) := by
        rw [one_mul]
        exact sq_mul_abs_hs_sq_sub_hs_sq_le hg hA hB hclose
      _ = _ := by ring
  have hsB := (mul_le_mul_of_nonneg_left (hs_le_opNorm (NeZero.pos N) B)
    (sq_nonneg t)).trans hB
  have hw : t ^ 4 * |(u - v) * hs B ^ 2| ≤ 320 * ρ ^ 2 * r := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg (hs B))]
    calc _ = |u - v| * (t ^ 2 * hs B) ^ 2 := by ring
      _ ≤ 20 * r * (4 * ρ) ^ 2 := mul_le_mul huv
        (pow_le_pow_left₀ (mul_nonneg (sq_nonneg t) (hs_nonneg _)) hsB 2)
        (sq_nonneg _) (by positivity)
      _ = _ := by ring
  rw [show u * hs A ^ 2 - v * hs B ^ 2 =
    u * (hs A ^ 2 - hs B ^ 2) + (u - v) * hs B ^ 2 by ring]
  refine (mul_le_mul_of_nonneg_left (abs_add_le _ _) (by positivity : 0 ≤ t ^ 4)).trans ?_
  rw [mul_add]
  exact (add_le_add hd hw).trans_eq (by ring)

/-- **The squares** in Supplement `lem:artefact-increment`, for arbitrary transported forms.
The weight may have either sign and the supporting cube may have side up to `2 s t`.
Only pairs with at least one supported corner need a fine bound. -/
theorem IsLocalisedWeight.norm_weightedFormSquare_sub_le [NeZero N] {G : GaugeGroup N}
    {g : CubeGrid n} {a t s ρ C β : ℝ} {w : Site n → ℝ}
    (hw : IsLocalisedWeight a (s * t) (20 / t) w) (ha : 0 < a) (hat : g.side * a ≤ t)
    (hs₁ : 1 ≤ s) (hβ : β ≤ 1) (hC : 0 ≤ C) (A : Form2 N g.num) (B : Form2 N n)
    (hB : ∀ y x, x ∈ g.sites y → w (g.centre y) ≠ 0 ∨ w x ≠ 0 →
      ∀ μ ν, μ < ν → t ^ 2 * ‖B μ ν x‖ ≤ 4 * ρ)
    (hAB : ∀ y, w (g.centre y) ≠ 0 → ∀ μ ν, μ < ν → ∀ x ∈ g.sites y,
      t ^ 2 * ‖A μ ν y‖ ≤ 4 * ρ ∧ ∃ u ∈ G.carrier,
        t ^ 2 * ‖A μ ν y - Ad u (B μ ν x)‖ ≤ C * ρ * (g.side * a / t) ^ β) :
    ‖weightedFormSquare (w ∘ g.centre) (g.side * a) A - weightedFormSquare w a B‖ ≤
      6 * 4 ^ 4 * (8 * C + 320) * s ^ 4 * ρ ^ 2 * (g.side * a / t) ^ β := by
  have hL : (0 : ℝ) < g.side := Nat.cast_pos.2 g.side_pos
  have ht := (mul_pos hL ha).trans_le hat
  set q := g.side * a / t
  have hq : 0 < q := div_pos (mul_pos hL ha) ht
  have hqβ : q ≤ q ^ β := by
    simpa using Real.rpow_le_rpow_of_exponent_ge hq ((div_le_one ht).2 hat) hβ
  have hdiff (x : Site n) : |w (g.centre (g.cubeOf x)) - w x| ≤ 20 * q ^ β := by
    calc _ ≤ 20 / t * (g.side * a) / 2 := hw.abs_centre_sub_le ha (by positivity) x
      _ = 10 * q := by unfold q; ring
      _ ≤ 20 * q ^ β := by linarith
  let D := g.meeting (univ.filter (w · ≠ 0))
  let b := (8 * C + 320) * ρ ^ 2 * q ^ β
  have hb : 0 ≤ b := by unfold b; positivity
  have hcount : (#(g.unionSites D) : ℝ) ≤ (4 * s / q) ^ 4 * (g.side : ℝ) ^ 4 := by
    rw [g.card_unionSites, Nat.cast_mul, Nat.cast_pow]
    exact mul_le_mul_of_nonneg_right (hw.card_meeting_le_step ha hat hs₁) (by positivity)
  rw [g.weightedFormSquare_sub_eq]
  refine (norm_sum_positive_plaquettes_le (g.unionSites D) (C := a ^ 4 * (b / t ^ 4))
    (fun x hx μ ν _ ↦ ?_) (fun x _ μ ν hμν ↦ ?_)).trans ?_
  · rw [CubeGrid.mem_unionSites] at hx
    have hwx : w x = 0 := by
      by_contra h
      exact hx (CubeGrid.mem_meeting_iff_exists_cubeOf_eq.2 ⟨x, by simpa using h, rfl⟩)
    simp [hwx, apply_centre_eq_zero hx]
  · rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : 0 ≤ a ^ 4)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [le_div_iff₀ (by positivity : 0 < t ^ 4), mul_comm]
    by_cases hx : w (g.centre (g.cubeOf x)) ≠ 0 ∨ w x ≠ 0
    · exact abs_weighted_hs_sq_sub_le (hw.abs_le_one _) (hdiff x) (by positivity) hC
        (hB _ x (CubeGrid.mem_sites_cubeOf x) hx μ ν hμν)
        (fun hy ↦ hAB _ hy μ ν hμν _ (CubeGrid.mem_sites_cubeOf x))
    push Not at hx
    simpa [hx.1, hx.2] using hb
  · calc _ ≤ 6 * ((4 * s / q) ^ 4 * (g.side : ℝ) ^ 4) * (a ^ 4 * (b / t ^ 4)) := by
            gcongr
      _ = _ := by unfold b q; field_simp

/-- The local size and first difference tests in Supplement `lem:artefact-increment` give
the bounds needed on a plaquette for `eq:plaquette-increment`. -/
theorem IsPlaquetteFormBound.of_dinf_le_one {U : Config N n} {X : Form1 N n}
    {a t ρ : ℝ} (ht : 0 ≤ t) {x : Site n}
    (hX : ∀ κ κ' z, dinf z x ≤ 1 →
      t * ‖X κ z‖ + t ^ 2 * ‖Dfw (a : ℂ) U κ' (X κ) x‖ ≤ ρ) (μ ν : Fin 4) :
    IsPlaquetteFormBound U X a t ρ μ ν x := by
  have hx : dinf x x ≤ 1 := by simp
  have hv (κ z) (hz : dinf z x ≤ 1) : t * ‖X κ z‖ ≤ ρ :=
    (le_add_of_nonneg_right (by positivity)).trans (hX κ μ z hz)
  have hd (κ κ') : t ^ 2 * ‖Dfw (a : ℂ) U κ' (X κ) x‖ ≤ ρ :=
    (le_add_of_nonneg_left (by positivity)).trans (hX κ κ' x hx)
  exact ⟨hv μ _ hx, hv ν _ (dinf_add_unit x μ), hv μ _ (dinf_add_unit x ν), hv ν _ hx,
    hd ν μ, hd μ ν⟩

end WilsonLoop

namespace MultiscaleAverages

open LatticePaths RegularAverages RelativeAverage Transports

variable {h m k : ℕ}

/-- The first grid of Supplement `lem:artefact-increment`, indexing the blocks of
`T^{(-1)}` by the sites of `T^{(0)}` in run A. -/
abbrev firstGrid (h m k : ℕ) : CubeGrid (nn h m (k + 1) 0) :=
  ⟨2 * h + 1, nn h m k 0, ⟨h, rfl⟩, by
    rw [nn_succ h m (k + 1) 0 (Nat.succ_pos k), nn_succ_succ]⟩

local notation "toRunA" => Site.cast (nn_succ_succ h m k 0)
local notation "fineSite" => up h m (k + 1) 0
local notation "avg" => firstAverage (fun _ ↦ True) (fun W ↦ LogM (W : Mat))

/-- The centre in `eq:localised-artefact` is the fine site `Ly`. -/
@[simp] theorem firstGrid_centre_cast (y : Site (nn h m (k + 1) 1)) :
    (firstGrid h m k).centre (toRunA y) = fineSite y := by
  rfl

/-- The fine corners paired with `y` for the squares lie in the box of `eq:increment-forms`. -/
theorem firstGrid_sites_subset_boxR (y : Site (nn h m (k + 1) 1)) (μ ν : Fin 4) :
    ↑((firstGrid h m k).sites (toRunA y)) ⊆ boxR (fineSite y) (loD h) (hiD h μ ν) := by
  intro x hx
  have hd := mem_siteBox.1 (show x ∈ (firstGrid h m k).sites (toRunA y) from hx)
  rw [firstGrid_centre_cast] at hd
  change dinf x (fineSite y) ≤ (2 * h + 1 - 1) / 2 at hd
  refine ⟨fun i ↦ (x i - fineSite y i).valMinAbs, fun i ↦ ?_, ?_⟩
  · have hi : (x i - fineSite y i).valMinAbs.natAbs ≤ (2 * h + 1 - 1) / 2 :=
      dinf_le_iff.1 hd i
    simp only [loD, hiD]
    split <;> omega
  · funext i
    simp [ofs]

/-- The bond identity of Supplement `lem:moved-average` in the gauge notation of
`lem:artefact-increment`, at the spacing `La`. -/
theorem MovedAverageAt.firstAverage_expMul {G : GaugeGroup N}
    {V : Config N (nn h m (k + 1) 0)} {a t C₂ C₃ : ℝ} {ξ : Form1 N (nn h m (k + 1) 0)}
    {μ : Fin 4} {y : Site (nn h m (k + 1) 1)} (H : MovedAverageAt G V a t ξ μ y C₂ C₃) :
    avg (expMul (a : ℂ) ξ V) μ (toRunA y) =
      (expMul ((((2 * h + 1 : ℕ) : ℝ) * a : ℝ) : ℂ) (firstMovedField V a ξ) (avg V)).gauge
        (fun z ↦ siteFactor V ((a : ℂ) • ξ) ((firstGrid h m k).centre z) h) μ (toRunA y) := by
  rw [RetainedSmallField.SignedPerm.expMul_eq_moveC, H.move, Config.gauge, expMul,
    ← Site.cast_add_unit, firstGrid_centre_cast, firstGrid_centre_cast,
    cPlus_up (Nat.succ_pos k), Complex.ofReal_mul, Complex.ofReal_natCast, smul_smul,
    mul_assoc _ (expU _) _]

/-- The site factors in `lem:moved-average` cancel on a plaquette in
`lem:artefact-increment`. Only its four boundary bonds are used. -/
theorem MovedAverageAt.actionTerm_firstAverage_expMul {G : GaugeGroup N}
    {V : Config N (nn h m (k + 1) 0)} {a t C₂ C₃ : ℝ} {ξ : Form1 N (nn h m (k + 1) 0)}
    {μ ν : Fin 4} {y : Site (nn h m (k + 1) 1)} (h₁ : MovedAverageAt G V a t ξ μ y C₂ C₃)
    (h₂ : MovedAverageAt G V a t ξ ν (y + unit _ μ) C₂ C₃)
    (h₃ : MovedAverageAt G V a t ξ μ (y + unit _ ν) C₂ C₃)
    (h₄ : MovedAverageAt G V a t ξ ν y C₂ C₃) :
    actionTerm (avg (expMul (a : ℂ) ξ V)) μ ν (toRunA y) =
      actionTerm (expMul ((((2 * h + 1 : ℕ) : ℝ) * a : ℝ) : ℂ)
        (firstMovedField V a ξ) (avg V)) μ ν (toRunA y) := by
  let v := fun z ↦ siteFactor V ((a : ℂ) • ξ) ((firstGrid h m k).centre z) h
  refine Eq.trans ?_ (actionTerm_gauge _ v μ ν (toRunA y))
  refine actionTerm_congr_of_bonds h₁.firstAverage_expMul ?_ ?_ h₄.firstAverage_expMul
  · rw [← Site.cast_add_unit]
    exact h₂.firstAverage_expMul
  · rw [← Site.cast_add_unit]
    exact h₃.firstAverage_expMul

/-- **The two sums** of Supplement `lem:artefact-increment`. The bonds on the boundary
of each supported coarse plaquette suffice for the moved-average identity. -/
theorem artefact_increment_eq {G : GaugeGroup N} {V : Config N (nn h m (k + 1) 0)}
    {a t C₂ C₃ : ℝ} {ξ : Form1 N (nn h m (k + 1) 0)}
    (W : Site (nn h m k 0) → ℝ) (w : Site (nn h m (k + 1) 0) → ℝ)
    (H : ∀ y, W (toRunA y) ≠ 0 → ∀ μ ν : Fin 4, μ < ν →
      MovedAverageAt G V a t ξ μ y C₂ C₃ ∧
      MovedAverageAt G V a t ξ ν (y + unit _ μ) C₂ C₃ ∧
      MovedAverageAt G V a t ξ μ (y + unit _ ν) C₂ C₃ ∧
      MovedAverageAt G V a t ξ ν y C₂ C₃) :
    (weightedAction W (avg (expMul (a : ℂ) ξ V)) - weightedAction w (expMul (a : ℂ) ξ V)) -
      (weightedAction W (avg V) - weightedAction w V) =
    weightedPlaquetteSum W
      (actionTerm (expMul ((((2 * h + 1 : ℕ) : ℝ) * a : ℝ) : ℂ)
        (firstMovedField V a ξ) (avg V)) - actionTerm (avg V)) -
      weightedPlaquetteSum w (actionTerm (expMul (a : ℂ) ξ V) - actionTerm V) := by
  have hsplit := @CubeGrid.artefact_increment_eq N (nn h m (k + 1) 0) inferInstance
    (firstGrid h m k) W w
    (avg (expMul (a : ℂ) ξ V))
    (expMul ((((2 * h + 1 : ℕ) : ℝ) * a : ℝ) : ℂ) (firstMovedField V a ξ) (avg V))
    (avg V) (expMul (a : ℂ) ξ V) V
  refine hsplit ?_
  intro y
  obtain ⟨y, rfl⟩ := Site.cast_surjective (nn_succ_succ h m k 0) y
  intro hy μ ν hμν
  obtain ⟨h₁, h₂, h₃, h₄⟩ := H y hy μ ν hμν
  exact h₁.actionTerm_firstAverage_expMul h₂ h₃ h₄

/-- **The squares of the two increment forms** (Supplement `lem:artefact-increment`).
Here `a` is the fine spacing, `La ≤ t` and the supporting cube may have side up to `2 s t`.
The size test on the fine field is imposed within `2L` of each supported fine site.
The fine plaquette and Hölder tests are needed only around supported centres. The coarse
size test includes values one site away for the other two bonds of the plaquette. -/
theorem exists_norm_weightedFormSquare_sub_le [NeZero N] (G : GaugeGroup N) (hG : G.LieInput)
    (h : ℕ) (hh : 1 ≤ h) {β : ℝ} (hβ : 0 < β) (hβ₁ : β < 1) :
    ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ {m k : ℕ}, 1 ≤ m + k →
      ∀ (V : Config N (nn h m (k + 1) 0)), LatticeKappa.IsGField G V →
      ∀ (ξ : Form1 N (nn h m (k + 1) 0)), (∀ κ z, ξ κ z ∈ G.lie) →
      ∀ {a t s ρ : ℝ}, 0 < a → ((2 * h + 1 : ℕ) : ℝ) * a ≤ t → 1 ≤ s → ρ ≤ c →
      ∀ (w : Site (nn h m (k + 1) 0) → ℝ), IsLocalisedWeight a (s * t) (20 / t) w →
      (∀ p, w p ≠ 0 → ∀ κ κ' z z', dinf z p ≤ 2 * (2 * h + 1) →
        dinf z' p ≤ 2 * (2 * h + 1) →
        t * ‖ξ κ z‖ + t ^ 2 * ‖Dfw (a : ℂ) V κ' (ξ κ) z'‖ ≤ ρ) →
      (∀ y, w (up h m (k + 1) 0 y) ≠ 0 → ∀ κ κ' z,
        dinf z (up h m (k + 1) 0 y) ≤ 2 * (2 * h + 1) →
        hs (((plaq V κ κ' z : GLN) : Mat) - 1) ≤ ρ * (a / t) ^ 2) →
      (∀ y, w (up h m (k + 1) 0 y) ≠ 0 → ∀ κ κ' x x'' γ,
        dinf x (up h m (k + 1) 0 y) ≤ 2 * (2 * h + 1) →
        dinf x'' (up h m (k + 1) 0 y) ≤ 2 * (2 * h + 1) → IsShortest x x'' γ →
        a * d1 x x'' ≤ t →
        t ^ 2 * ‖Ad (V.hol γ) (Dfw (a : ℂ) V κ (ξ κ') x'') - Dfw (a : ℂ) V κ (ξ κ') x‖ ≤
          ρ * (a * d1 x x'' / t) ^ β) →
      (∀ y, w (up h m (k + 1) 0 y) ≠ 0 → ∀ κ κ' z,
        dinf z (y.cast (nn_succ_succ h m k 0)) ≤ 1 →
        t * ‖firstMovedField V a ξ κ z‖ +
          t ^ 2 * ‖Dfw ((((2 * h + 1 : ℕ) : ℝ) * a : ℝ) : ℂ) (avg V) κ'
            (firstMovedField V a ξ κ) (y.cast (nn_succ_succ h m k 0))‖ ≤ ρ) →
      ‖weightedFormSquare (w ∘ (firstGrid h m k).centre) (((2 * h + 1 : ℕ) : ℝ) * a)
          (incrementForm ((((2 * h + 1 : ℕ) : ℝ) * a : ℝ) : ℂ) (avg V) (firstMovedField V a ξ)) -
        weightedFormSquare w a (incrementForm (a : ℂ) V ξ)‖ ≤
        C * s ^ 4 * ρ ^ 2 * (((2 * h + 1 : ℕ) : ℝ) * a / t) ^ β := by
  obtain ⟨c, C, hc, hC, hforms⟩ := exists_norm_incrementForm_sub_le G hG h hh hβ hβ₁
  refine ⟨min c 1, 6 * 4 ^ 4 * (8 * C + 320), by positivity, by positivity, ?_⟩
  intro m k hmk V hV ξ hξ a t s ρ ha hat hs₁ hρ w hw hsize hplaq hholder hY
  obtain ⟨hρc, hρ₁⟩ := le_min_iff.mp hρ
  have ht : 0 ≤ t := le_trans (by positivity) hat
  have hsum := hw.norm_weightedFormSquare_sub_le (g := firstGrid h m k) (G := G)
    ha hat hs₁ hβ₁.le hC
    (incrementForm ((((2 * h + 1 : ℕ) : ℝ) * a : ℝ) : ℂ) (avg V) (firstMovedField V a ξ))
    (incrementForm (a : ℂ) V ξ) (ρ := ρ)
  refine hsum ?_ ?_
  · intro y x hx hwx μ ν _
    obtain ⟨p, hp, hd⟩ : ∃ p, w p ≠ 0 ∧ dinf x p ≤ h := by
      rcases hwx with hy | hx'
      · refine ⟨_, hy, ?_⟩
        have hxy := mem_siteBox.1 (show x ∈ (firstGrid h m k).sites y from hx)
        change dinf x _ ≤ (2 * h + 1 - 1) / 2 at hxy
        omega
      · exact ⟨x, hx', by simp⟩
    refine (IsPlaquetteFormBound.of_dinf_le_one ht ?_ μ ν).sq_mul_norm_incrementForm_le ht hρ₁
    intro i j z hz
    exact hsize p hp i j z x (by have := dinf_triangle z x p; omega) (by omega)
  · intro y
    obtain ⟨y, rfl⟩ := Site.cast_surjective (nn_succ_succ h m k 0) y
    rw [firstGrid_centre_cast]
    intro hy μ ν _ x hx
    have hA := IsPlaquetteFormBound.of_dinf_le_one ht (hY y hy) μ ν
    have hcmp := hforms hmk V hV ξ hξ ha hat hρc y μ ν (hplaq y hy)
      (hsize _ hy) (hholder y hy) (fun i j ↦ hY y hy i j _ (by simp))
      x (firstGrid_sites_subset_boxR y μ ν hx)
    exact ⟨hA.sq_mul_norm_incrementForm_le ht hρ₁, _, hV.hol_mem _, hcmp⟩

end MultiscaleAverages

end CoreLean
