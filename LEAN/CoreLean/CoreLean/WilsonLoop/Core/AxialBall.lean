module

public import CoreLean.WilsonLoop.Core.BoxTorusExtension
public import CoreLean.WilsonLoop.Core.AverageOrderMoved
public import CoreLean.WilsonLoop.Core.FieldAverageLocality

/-!
# The axial gauge of a ball and the averages in it

A gauge field with small plaquettes in a ball is near `1` on the bonds of the ball after a gauge transformation, and a field near `1` on the fine bonds of the blocks of a bond has its average
near `1` at this bond.

* `exists_gauge_siteBox`: the gauge transformation.
* `exists_norm_fieldAverage_sub_one_le_of_bondCells`: the average.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks LatticePaths MultiscaleAverages AverageHolo

variable {N m : ℕ} [NeZero N] {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- **The axial gauge of a ball**: a gauge field whose plaquettes in the ball of radius `ρ` about `c` are at most `η` has a gauge transform within `6ρ√N η` of `1` on the bonds of the ball. -/
theorem exists_gauge_siteBox [NeZero m] {c : Site m} {ρ : ℕ} (hm : 2 * ρ + 1 < m) (V : GField G m) {η : ℝ}
    (h : ∀ p ∈ plaquettesIn (siteBox c ρ), (plaqDev V p : ℝ) ≤ η) :
    ∃ u : Site m → G.carrier, ∀ μ, ∀ y ∈ siteBox c ρ, y + unit m μ ∈ siteBox c ρ → ‖(((V.gauge u) μ y : GLN) : Mat) - 1‖ ≤ 6 * ρ * (Real.sqrt N * η) := by
  set B := ballBox c ρ hm with hB
  have hU : PlaqBound V.toConfig B.sites (Real.sqrt N * η) := fun μ ν x hμν hx ↦ by
    have hc : plaqCorners x μ ν ⊆ siteBox c ρ := fun w hw ↦ by
      simp only [plaqCorners, mem_insert, mem_singleton] at hw
      rcases hw with rfl | rfl | rfl | rfl
      exacts [mem_siteBox_of_mem_ballBox hm hx.1, mem_siteBox_of_mem_ballBox hm hx.2.1, mem_siteBox_of_mem_ballBox hm hx.2.2.1, mem_siteBox_of_mem_ballBox hm hx.2.2.2]
    refine (norm_plaq_sub_one_le_sqrt_mul_plaqDev V (x, μ, ν)).trans (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _))
    rcases lt_or_gt_of_ne hμν with hlt | hlt
    · exact h _ (mem_plaquettesIn.2 ⟨hlt, hc⟩)
    · rw [← plaqDev_swap]
      exact h _ (mem_plaquettesIn.2 ⟨hlt, plaqCorners_comm x μ ν ▸ hc⟩)
  refine ⟨B.axialGauge V, fun μ y hy hy' => ?_⟩
  have h1 := LatticeBox.norm_axialGauge_smul_val_sub_one_le hU (isBond_ballBox hm hy hy')
  rw [GField.val_pos] at h1
  refine le_trans h1 (le_of_eq ?_)
  rw [hB, ballBox]
  push_cast
  ring

/-- A matrix within `δ ≤ 1/4` of `1` is `e^{iX}` with `‖X‖ ≤ 2δ`. -/
theorem exists_eq_expU_of_norm_sub_one_le {W : GLN} {δ : ℝ} (hδ : δ ≤ 1 / 4) (hW : ‖(W : Mat) - 1‖ ≤ δ) : ∃ X : Mat, W = expU (Complex.I • X) ∧ ‖X‖ ≤ 2 * δ := by
  have hw : ‖(W : Mat) - 1‖ < 1 := by linarith only [hδ, hW]
  refine ⟨-Complex.I • LogM (W : Mat), ?_, ?_⟩
  · apply Units.ext
    rw [expU_val, smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul, exp_LogM hw]
  · have hc : ‖LogM (W : Mat)‖ ≤ ‖(W : Mat) - 1‖ / (1 - ‖(W : Mat) - 1‖) := BakerCampbellHausdorff.norm_log1p_le_div (𝕂 := ℂ) hw
    rw [norm_smul, norm_neg, Complex.norm_I, one_mul]
    refine hc.trans ?_
    rw [div_le_iff₀ (by linarith only [hw])]
    have h0 := norm_nonneg ((W : Mat) - 1)
    calc ‖(W : Mat) - 1‖ ≤ δ := hW
      _ = 2 * δ * (1 / 2) := by ring
      _ ≤ 2 * δ * (1 - ‖(W : Mat) - 1‖) := mul_le_mul_of_nonneg_left (by linarith only [hδ, hW]) (by linarith only [h0, hW])

/-- **The averages of a field near `1`**: there are `δ > 0` and `C ≥ 0`, depending on `L`, `G`, and `r_G` only, such that `‖M^i(U)(b) - 1‖ ≤ Ct` if `L^i‖U - 1‖ ≤ t ≤ δ` on the fine bonds in
and between the blocks of `b`. -/
theorem exists_norm_fieldAverage_sub_one_le_of_bondCells [CompactSpace G.carrier] {r : ℝ} (hr : G.IsLogRadius r) {L : ℕ} (hL : 3 ≤ L) :
    ∃ δ > (0 : ℝ), ∃ C ≥ (0 : ℝ), ∀ S : Scales, S.L = L → 1 ≤ S.mT → ∀ (U : GField G S.size) (i : ℕ) (hi : i ≤ S.k) (b : Fin 4 × Site (S.cellNum i)) (t : ℝ), 0 ≤ t → t ≤ δ →
      (∀ μ, ∀ x ∈ S.bondCells hi b, x + unit _ μ ∈ S.bondCells hi b → (S.L : ℝ) ^ i * ‖((U μ x : GLN) : Mat) - 1‖ ≤ t) →
      ‖((fieldAverage S hr i hi U b.1 b.2 : GLN) : Mat) - 1‖ ≤ C * t := by
  classical
  obtain ⟨δ, hδ, C, hC, H⟩ := exists_norm_Mpow_inBall_moveC_one_sub_one_le (N := N) hr.pos (h := (L - 1) / 2) (by omega)
  refine ⟨min (δ / 2) (1 / 4), by positivity, 2 * C, by positivity, ?_⟩
  intro S hSL hmT U i hi b t ht0 ht hU
  obtain ⟨ht1, ht2⟩ := le_min_iff.1 ht
  have hrad : S.blockRadius = (L - 1) / 2 := by rw [← hSL]; rfl
  have hLi : (1 : ℝ) ≤ (S.L : ℝ) ^ i := one_le_pow₀ (by exact_mod_cast S.L_pos)
  let U' : GField G S.size := fun μ x => if x ∈ S.bondCells hi b ∧ x + unit _ μ ∈ S.bondCells hi b then U μ x else 1
  have hU' : ∀ μ x, ∃ X : Mat, (U' μ x : GLN) = expU (Complex.I • X) ∧ (S.L : ℝ) ^ i * ‖X‖ ≤ 2 * t := fun μ x => by
    by_cases h : x ∈ S.bondCells hi b ∧ x + unit _ μ ∈ S.bondCells hi b
    · have h1 := hU μ x h.1 h.2
      have h2 : ‖((U μ x : GLN) : Mat) - 1‖ ≤ 1 / 4 := by
        have h3 := mul_le_mul_of_nonneg_right hLi (norm_nonneg (((U μ x : GLN) : Mat) - 1))
        linarith only [h1, h3, ht2]
      obtain ⟨X, hX, hX'⟩ := exists_eq_expU_of_norm_sub_one_le h2 le_rfl
      refine ⟨X, (congrArg Subtype.val (ite_eq_left h)).trans hX, ?_⟩
      have h4 := mul_le_mul_of_nonneg_left hX' (zero_le_one.trans hLi)
      linarith only [h1, h4]
    · refine ⟨0, (congrArg Subtype.val (ite_eq_right h)).trans ?_, by rw [norm_zero, mul_zero]; positivity⟩
      apply Units.ext
      rw [expU_val, smul_zero, NormedSpace.exp_zero]
      rfl
  choose X hX hX' using hU'
  have hav : fieldAverage S hr i hi U b.1 b.2 = fieldAverage S hr i hi U' b.1 b.2 :=
    fieldAverage_apply_congr_of_bondCells S hr hi b fun μ x hx hx' => (ite_eq_left (⟨hx, hx'⟩ : x ∈ S.bondCells hi b ∧ x + unit _ μ ∈ S.bondCells hi b)).symm
  rw [hav]
  have e : (U'.cast S.size_eq_nn).toConfig = moveC 1 (Form1.cast S.size_eq_nn X) := by
    funext μ x
    rw [GField.toConfig_cast, Config.cast_apply_eq, moveC, Form1.cast_apply_eq]
    exact (hX μ _).trans (mul_one _).symm
  have h1 := H (m := S.mT) (k := S.k) hmT i hi
  rw [← hrad] at h1
  have hb : ∀ μ x, ((2 * S.blockRadius + 1 : ℕ) : ℝ) ^ i * ‖Form1.cast S.size_eq_nn X μ x‖ ≤ 2 * t := fun μ x => by
    rw [Form1.cast_apply_eq, ← S.L_eq_two_mul_blockRadius_add_one]
    exact hX' μ _
  have h2 := h1 (Form1.cast S.size_eq_nn X) (t := 2 * t) (by linarith only [ht1]) hb b.1 (b.2.cast (Scales.cellNum_eq_nn hi))
  rw [← e, ← toConfig_fieldAverage_cast hr S hi U', GField.toConfig_cast, Config.cast_apply_cast] at h2
  refine h2.trans (le_of_eq (by ring))

end CoreLean.WilsonLoop
