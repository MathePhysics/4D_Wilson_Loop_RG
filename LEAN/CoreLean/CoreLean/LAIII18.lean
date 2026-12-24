module

public import CoreLean.CubeGaugeDef
public import CoreLean.LAIII17

@[expose] public section

/-! # `prop:localised-action`(iii): the counts of the constituents of the third kind

BALABAN_CORE.tex, proof of `prop:localised-action`(iii), "the constituents of the third kind": "The set `□̂₀` consists
of at most `12⁴` cubes of `π_n` […]. The cubes of `𝒢_l` with `□₀ ⊂ Y` have their centres in `Y`, on a lattice of the
spacing `Ma_{l−1}`, so that there are at most `2⁴#(Y)L^{4(n−l+1)}` of them".

With `m = l − 1 ⩽ n`: `□₀ = cell(12Ma_m)` about the corner `cornerPt m k` (`cube0_eq_cell`).

* `card_hat_ball`: the cubes of `π_n` which contain a point within `K·Ma_n` of a point `p` are at most `(2K + 2)⁴`.
* `card_hat_cube0_le`: `#(□̂₀) ⩽ 14⁴` (the core: `12⁴`; the closed cells on the boundary are counted here as well).
* `cornerPt_injective`: distinct indices have distinct corners (`0 ⩽ Ma_m(k + ½) < ℓ_𝕋 = q·Ma_m`).
* `card_cubes_hat_le`: the indices `k` at the scale `m` with `□̂₀ ⊂ Y` are at most `#(Y)(L^{n−m} + 3)⁴`: the points
  `Ma_m·k = cornerPt − ½Ma_m` lie on the lattice of the spacing `Ma_m`, within `Ma_m + ½Ma_n` of a cube of `Y` (a fine
  site within `a₀/2` of the corner lies in `□₀`, and its cube of `π_n` is in `□̂₀ ⊂ Y`); `card_lat_points_le`. (The
  core: `2⁴#(Y)L^{4(n−m)}`.) -/

open Set Finset
open scoped Classical

noncomputable section

namespace CoreLean
namespace RetainedUnit

open Lattices DomainGrid SeqDom SequenceAverages WalkFamilies StepCubes

variable (S : SeqDom) (n mw : ℕ) (hmw' : mw ≤ (oldSeq S n).mM) (hC : WalkLocal.RetainedBaseCells (oldSeq S n) mw)

local notation "TT" => WalkFamilies.walkSeq S n mw hmw' hC

/-- **The cubes of `π_n` near a point** (see the module documentation). -/
theorem card_hat_ball (hmn : S.mM + n ≤ (TT).mT + (TT).k) (hnk : n ≤ S.k) {A : Set (Tor (ellT S.L S.mT))}
    {p : Tor (ellT S.L S.mT)} (K : ℕ)
    (hA : ∀ y ∈ A, dist y p ≤ K * RetainedSmallField.gridSide S (S.L ^ S.mM) n) :
    (hatCells S n mw hmw' hC hmn A).card ≤ (2 * K + 2) ^ 4 := by
  have hs : 0 < RetainedSmallField.gridSide S (S.L ^ S.mM) n := RetainedSmallField.gridSide_pos S S.mM n
  have : NeZero (RetainedSmallField.scaleCells S n) :=
    ⟨by unfold RetainedSmallField.scaleCells; have := S.Lpos; positivity⟩
  have h := card_lat_points_le hs (RetainedSmallField.scale_period S hnk) (hatCells S n mw hmw' hC hmn A) {p}
    (2 * K + 1) fun c hc => by
      obtain ⟨hcL, x, hxA, hxc⟩ := Finset.mem_filter.1 hc
      refine ⟨(lat_piSide_finite (S := TT) hmn).mem_toFinset.1 hcL, p, Finset.mem_singleton_self _, mem_cell.2 ?_⟩
      have h1 : ‖S.ef x - c‖ ≤ RetainedSmallField.gridSide S (S.L ^ S.mM) n / 2 := mem_cell.1 hxc
      have h2 : ‖S.ef x - p‖ ≤ K * RetainedSmallField.gridSide S (S.L ^ S.mM) n := by
        rw [← dist_eq_norm]; exact hA _ hxA
      calc ‖c - p‖ = ‖(S.ef x - p) - (S.ef x - c)‖ := by congr 1; abel
        _ ≤ ‖S.ef x - p‖ + ‖S.ef x - c‖ := norm_sub_le _ _
        _ ≤ (2 * K + 1) * RetainedSmallField.gridSide S (S.L ^ S.mM) n / 2 := by linarith only [h1, h2]
        _ = ((2 * K + 1 : ℕ) : ℝ) * RetainedSmallField.gridSide S (S.L ^ S.mM) n / 2 := by push_cast; ring
  calc (hatCells S n mw hmw' hC hmn A).card ≤ ({p} : Finset (Tor (ellT S.L S.mT))).card * (2 * K + 1 + 1) ^ 4 := h
    _ = (2 * K + 2) ^ 4 := by rw [Finset.card_singleton, one_mul]

/-- `Ma_m ⩽ Ma_n` for `m ⩽ n`. -/
theorem stepSide_le_gridSide {m : ℕ} (hmn : m ≤ n) :
    stepSide S m ≤ RetainedSmallField.gridSide S (S.L ^ S.mM) n := by
  rw [RetainedSmallField.gridSide_eq_stepSide]
  unfold stepSide sp
  have hL1 : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have heta : 0 ≤ eta S.L S.k := by
    have := Lattices.sp_pos (k := S.k) S.Lpos 0; simp only [sp, pow_zero, one_mul] at this; exact this.le
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hL1 hmn) heta) (by positivity)

/-- **`#(□̂₀) ⩽ 14⁴`** (see the module documentation). -/
theorem card_hat_cube0_le (hmn : S.mM + n ≤ (TT).mT + (TT).k) (hnk : n ≤ S.k) {m : ℕ} (hmn' : m ≤ n)
    (k : Fin 4 → Fin (stepQ S m)) :
    (hatCells S n mw hmw' hC hmn (RetainedSmallField.cube0 S m k)).card ≤ 14 ^ 4 := by
  have h := card_hat_ball S n mw hmw' hC hmn hnk (A := RetainedSmallField.cube0 S m k)
    (p := RetainedSmallField.cornerPt S m k) 6 fun y hy => by
    rw [RetainedSmallField.cube0_eq_cell S (hmn'.trans hnk)] at hy
    have h1 : dist y (RetainedSmallField.cornerPt S m k) ≤ 2 * (6 * stepSide S m) / 2 := Metric.mem_closedBall.1 hy
    have h2 := stepSide_le_gridSide S n hmn' (m := m)
    push_cast
    linarith only [h1, h2]
  simpa using h

/-- **Distinct indices have distinct corners.** -/
theorem cornerPt_injective {m : ℕ} (hm : m ≤ S.k) :
    Function.Injective (RetainedSmallField.cornerPt S m) := by
  intro k k' e
  funext ν
  have hν := congrFun e ν
  simp only [RetainedSmallField.cornerPt] at hν
  have hs : 0 < stepSide S m := by
    unfold stepSide
    have hL : (0 : ℝ) < S.L := by exact_mod_cast S.Lpos
    exact mul_pos (pow_pos hL _) (Lattices.sp_pos (k := S.k) S.Lpos m)
  have hP := ellT_eq_stepQ S hm
  have hq : (0 : ℝ) < (stepQ S m : ℝ) := by exact_mod_cast (k ν).pos
  have hp : 0 < ellT S.L S.mT := by rw [hP]; exact mul_pos hq hs
  have hmem : ∀ i : Fin (stepQ S m), stepSide S m * (((i : ℕ) : ℝ) + 1 / 2) ∈ Set.Ico 0 (0 + ellT S.L S.mT) := by
    intro i
    refine ⟨by positivity, ?_⟩
    rw [zero_add, hP]
    have hi : ((i : ℕ) : ℝ) + 1 / 2 < (stepQ S m : ℝ) := by
      have : ((i : ℕ) : ℝ) + 1 ≤ (stepQ S m : ℝ) := by exact_mod_cast i.isLt
      linarith only [this]
    calc stepSide S m * (((i : ℕ) : ℝ) + 1 / 2) < stepSide S m * (stepQ S m : ℝ) :=
          mul_lt_mul_of_pos_left hi hs
      _ = (stepQ S m : ℝ) * stepSide S m := mul_comm _ _
  have := (AddCircle.coe_eq_coe_iff_of_mem_Ico (hp := ⟨hp⟩) (hmem (k ν)) (hmem (k' ν))).1 hν
  have h2 : ((k ν : ℕ) : ℝ) = ((k' ν : ℕ) : ℝ) := by
    have := mul_left_cancel₀ hs.ne' this
    linarith only [this]
  exact Fin.ext (by exact_mod_cast h2)

/-- **The indices `k` at the scale `m` with `□̂₀ ⊂ Y`** (see the module documentation). -/
theorem card_cubes_hat_le (hmn : S.mM + n ≤ (TT).mT + (TT).k) (hnk : n ≤ S.k) {m : ℕ} (hmn' : m ≤ n)
    (Y : Finset (Tor (ellT (TT).L (TT).mT))) :
    (Finset.univ.filter fun k : Fin 4 → Fin (stepQ S m) =>
      hatCells S n mw hmw' hC hmn (RetainedSmallField.cube0 S m k) ⊆ Y).card ≤ Y.card * (S.L ^ (n - m) + 3) ^ 4 := by
  have hm : m ≤ S.k := hmn'.trans hnk
  set a := stepSide S m with ha
  have hL : (0 : ℝ) < S.L := by exact_mod_cast S.Lpos
  have hL1 : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hs : 0 < a := mul_pos (pow_pos hL _) (Lattices.sp_pos (k := S.k) S.Lpos m)
  have hq : 0 < stepQ S m := by unfold stepQ; have := S.Lpos; positivity
  have : NeZero (stepQ S m) := ⟨hq.ne'⟩
  have hP : a * (stepQ S m : ℝ) = ellT S.L S.mT := by rw [ellT_eq_stepQ S hm, mul_comm]
  -- `a₀ ⩽ Ma_m` and `Ma_n = L^{n−m}Ma_m`
  have ha0 : SequenceAverages.a0 S ≤ a := by
    rw [ha, RetainedSmallField.stepSide_eq]
    have h1 : (1 : ℝ) ≤ ((S.L ^ (S.mM + m) : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_pow _ _ S.Lpos
    exact le_mul_of_one_le_left (SequenceAverages.a0_pos S).le h1
  have hsn : RetainedSmallField.gridSide S (S.L ^ S.mM) n = (S.L : ℝ) ^ (n - m) * a := by
    rw [RetainedSmallField.gridSide_eq_stepSide, ha, RetainedSmallField.stepSide_eq, RetainedSmallField.stepSide_eq]
    push_cast
    rw [← mul_assoc, ← pow_add]
    congr 2
    omega
  -- the half shift
  set hv : Tor (ellT S.L S.mT) := fun _ => ((a / 2 : ℝ) : AddCircle (ellT S.L S.mT)) with hvd
  have hvn : ‖hv‖ ≤ a / 2 := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun ν => ?_
    simp only [hvd]
    refine (Lattices.norm_coe_le (p := ellT S.L S.mT) _).trans ?_
    rw [abs_of_nonneg (by positivity)]
  set g : (Fin 4 → Fin (stepQ S m)) → Tor (ellT S.L S.mT) := fun k => RetainedSmallField.cornerPt S m k - hv with hgd
  have hginj : Function.Injective g := fun k k' e => cornerPt_injective S hm (sub_left_injective e)
  set I := Finset.univ.filter fun k : Fin 4 → Fin (stepQ S m) =>
    hatCells S n mw hmw' hC hmn (RetainedSmallField.cube0 S m k) ⊆ Y with hI
  have hcard : (I.image g).card = I.card := Finset.card_image_of_injective _ hginj
  rw [← hcard]
  refine card_lat_points_le hs hP (I.image g) Y (S.L ^ (n - m) + 2) fun z hz => ?_
  obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hz
  have hkY := (Finset.mem_filter.1 hk).2
  constructor
  · -- `cornerPt − ½Ma_m = Ma_m·k` lies on the lattice of the spacing `Ma_m`
    intro ν
    refine ⟨((k ν : ℕ) : ℤ), ?_⟩
    simp only [hgd, hvd, RetainedSmallField.cornerPt, Pi.sub_apply]
    rw [← AddCircle.coe_sub]
    congr 1
    push_cast
    ring
  · -- a fine site near the corner, and its cube of `π_n`, a cube of `Y`
    obtain ⟨y, hy⟩ := GridMaps.exists_fine_near S (RetainedSmallField.cornerPt S m k)
    have hy0 : S.ef y ∈ RetainedSmallField.cube0 S m k := by
      rw [RetainedSmallField.cube0_eq_cell S hm]
      refine Metric.mem_closedBall.2 ?_
      rw [dist_eq_norm, norm_sub_rev]
      have : SequenceAverages.a0 S / 2 ≤ 2 * (6 * a) / 2 := by linarith only [ha0, hs]
      exact hy.trans this
    obtain ⟨c, hcL, hyc⟩ := cells_cover (piSide_pos (S := TT) S.mM n) (S.ef y)
    have hcY : c ∈ Y := hkY (Finset.mem_filter.2 ⟨(lat_piSide_finite (S := TT) hmn).mem_toFinset.2 hcL, y, hy0, hyc⟩)
    refine ⟨c, hcY, mem_cell.2 ?_⟩
    have h1 : ‖S.ef y - c‖ ≤ RetainedSmallField.gridSide S (S.L ^ S.mM) n / 2 := mem_cell.1 hyc
    rw [hsn] at h1
    calc ‖g k - c‖ = ‖(RetainedSmallField.cornerPt S m k - S.ef y) + (S.ef y - c) - hv‖ := by
          simp only [hgd]; congr 1; abel
      _ ≤ ‖RetainedSmallField.cornerPt S m k - S.ef y‖ + ‖S.ef y - c‖ + ‖hv‖ :=
          (norm_sub_le _ _).trans (by gcongr; exact norm_add_le _ _)
      _ ≤ SequenceAverages.a0 S / 2 + (S.L : ℝ) ^ (n - m) * a / 2 + a / 2 := by
          linarith only [hy, h1, hvn]
      _ ≤ ((S.L ^ (n - m) + 2 : ℕ) : ℝ) * a / 2 := by
          push_cast; linarith only [ha0]

end RetainedUnit
end CoreLean
