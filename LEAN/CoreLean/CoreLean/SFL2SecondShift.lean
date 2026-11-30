/-
`thm:small-field`(vi), the second group with `∇^*` in the places of `∇` on the left: the `L²`-norms of the second
differences of `u` on the block of `y` shifted by at most two steps, by `lem:sf-local`(iv) about the centre of the
block (the shifted block and two steps lie in `Q₁`, `sum_blk_le_QF_sh`) for `j ≥ 2`, by the first differences for
`j ≤ 1`, and by `DD_pt` at the centre of the block of the shifted site.
-/
import CoreLean.SFL2Tilde

open Finset Matrix
open scoped Matrix.Norms.L2Operator Classical

noncomputable section

namespace CoreLean
namespace SFBounds

open Lattices SeqDom Blocks SmallFieldBlocks SFBox SFBox.SeqDomBox SmallFieldDecay SmallFieldCoercivity
  SFLocal LocalLaplacian InteriorSchauder

variable (S : SeqDom) {N m : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "NF" => SequenceAverages.N0 S
local notation "RMS" => ((S.R * S.L ^ S.mM : ℕ) : ℝ)
set_option quotPrecheck false in
local notation "jj" => (S.toDomSeq).sc

lemma castS_add' {n : ℕ} (a b : Fin 4 → ℤ) : castS (n := n) (a + b) = castS a + castS b := by
  funext ν; simp [castS]

set_option maxHeartbeats 1600000 in
/-- **The block of `y` shifted by `T` sums into `Q₁`** (`j(y) ≥ 1`), when `T`, `T + e_κ`, `T + e_ν`, and
`T + e_κ + e_ν` have entries of absolute value at most `2`: the lifts `ψ(x) + T` are injective and lie, with the three
steps of `∂_κ∂_ν`, in `Q₁` (`lift_blk`). -/
lemma sum_blk_le_QF_sh {y : Site NF} (hj : 1 ≤ jj y) (F : Site NF → ℝ) (hF : ∀ x, 0 ≤ F x) (κ ν : Fin 4)
    (T : Fin 4 → ℤ) (h0 : ∀ μ, |T μ| ≤ 2) (h1 : ∀ μ, |(T + e4 κ) μ| ≤ 2) (h2 : ∀ μ, |(T + e4 ν) μ| ≤ 2)
    (h3 : ∀ μ, |(T + e4 κ + e4 ν) μ| ≤ 2) :
    ∑ x ∈ Blk S.toDomSeq (jj y) y, F (x + castS T) ≤
      ∑ z ∈ (QF ((S.L : ℝ) ^ jj y)⁻¹ (xbar y) 1).filter (fun z => InQr ((S.L : ℝ) ^ jj y)⁻¹ (xbar y) 1 (z + e4 κ) ∧
        InQr ((S.L : ℝ) ^ jj y)⁻¹ (xbar y) 1 (z + e4 ν) ∧
          InQr ((S.L : ℝ) ^ jj y)⁻¹ (xbar y) 1 (z + e4 κ + e4 ν)), F (castS z) := by
  set ψ : Site NF → (Fin 4 → ℤ) := fun x => (xbar y + fun ν => (x ν - y ν).valMinAbs) + T
  have hε : (0 : ℝ) < ((S.L : ℝ) ^ jj y)⁻¹ := by have := S.Lpos; positivity
  have hcast : ∀ x ∈ Blk S.toDomSeq (jj y) y, castS (n := NF) (ψ x) = x + castS T := fun x hx => by
    simp only [ψ]; rw [castS_add', (lift_blk S hx hj).1]
  have hinj : ∀ x ∈ Blk S.toDomSeq (jj y) y, ∀ x' ∈ Blk S.toDomSeq (jj y) y, ψ x = ψ x' → x = x' :=
    fun x hx x' hx' h => by
      have := congrArg (castS (n := NF)) h
      rw [hcast x hx, hcast x' hx'] at this
      exact add_right_cancel this
  have hsub : (Blk S.toDomSeq (jj y) y).image ψ ⊆
      (QF ((S.L : ℝ) ^ jj y)⁻¹ (xbar y) 1).filter (fun z => InQr ((S.L : ℝ) ^ jj y)⁻¹ (xbar y) 1 (z + e4 κ) ∧
        InQr ((S.L : ℝ) ^ jj y)⁻¹ (xbar y) 1 (z + e4 ν) ∧
          InQr ((S.L : ℝ) ^ jj y)⁻¹ (xbar y) 1 (z + e4 κ + e4 ν)) := by
    intro z hz
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hz
    have hb := (lift_blk S hx hj).2
    have hz0 := hb T h0
    have hκ := hb (T + e4 κ) h1
    have hν := hb (T + e4 ν) h2
    have hκν := hb (T + e4 κ + e4 ν) h3
    refine mem_filter.2 ⟨(mem_QF hε).2 (by simpa only [ψ] using hz0), ?_, ?_, ?_⟩
    · have e : ψ x + e4 κ = (xbar y + fun ν => (x ν - y ν).valMinAbs) + (T + e4 κ) := by simp only [ψ]; abel
      rw [e]; exact hκ
    · have e : ψ x + e4 ν = (xbar y + fun ν => (x ν - y ν).valMinAbs) + (T + e4 ν) := by simp only [ψ]; abel
      rw [e]; exact hν
    · have e : ψ x + e4 κ + e4 ν = (xbar y + fun ν => (x ν - y ν).valMinAbs) + (T + e4 κ + e4 ν) := by
        simp only [ψ]; abel
      rw [e]; exact hκν
  calc ∑ x ∈ Blk S.toDomSeq (jj y) y, F (x + castS T) = ∑ x ∈ Blk S.toDomSeq (jj y) y, F (castS (ψ x)) :=
        sum_congr rfl fun x hx => by rw [hcast x hx]
    _ = ∑ z ∈ (Blk S.toDomSeq (jj y) y).image ψ, F (castS z) := (sum_image (f := fun z => F (castS z)) hinj).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => hF _)

namespace SFBHyp

variable {S} {X : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ} {α₁ : ℝ}
  {ΩD : Set (Site (SequenceAverages.N0 S))} {δ₁ Cs CN : ℝ}
  {u f : Fin m → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ}
  {g : Fin m → Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ}
  {Zu Nu Fu : Fin m → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ}
  {Zc : Site (SequenceAverages.N0 S) → (Fin 4 → ℤ) → (VS N m →L[ℝ] VS N m)} {y' : Site (SequenceAverages.N0 S)}
  {F G : ℝ}
  (H : SFBHyp S X α₁ ΩD δ₁ Cs CN u f g Zu Nu Fu Zc y' F G)
include H

set_option maxHeartbeats 1600000 in
/-- **The second differences on the block of `y` shifted by `T`, `j(y) ≥ 2`** (`lem:sf-local`(iv) about `y` in the fine units,
`g = 0`): `‖∂∂u‖_{2,Δ(y)} ≤ ‖f + 𝓕u‖_{2,Q₂} + (25C_𝒩 + 2¹¹)a⁻²‖u‖_{2,Q_{8+2L}} + 2¹¹a⁻¹‖∂u‖_{2,Q₂}`. -/
theorem box_second_sh [NeZero N] (hg0 : ∀ k μ x, g k μ x = 0) {y : Site NF} (hj : 2 ≤ jj y)
    (T : Fin 4 → Fin 4 → Fin 4 → ℤ)
    (hT : ∀ κ ν, (∀ μ, |T κ ν μ| ≤ 2) ∧ (∀ μ, |(T κ ν + e4 κ) μ| ≤ 2) ∧ (∀ μ, |(T κ ν + e4 ν) μ| ≤ 2) ∧
      (∀ μ, |(T κ ν + e4 κ + e4 ν) μ| ≤ 2)) :
    √(∑ κ : Fin 4, ∑ ν : Fin 4, ∑ x ∈ Blk S.toDomSeq (jj y) y, nsq (fun k => d2 S κ ν u k (x + castS (T κ ν)))) ≤
      √(∑ w ∈ QF ((S.L : ℝ) ^ jj y)⁻¹ (xbar y) 2, nsq fun k => f k (castS w) + Fu k (castS w)) +
        (25 * CN + 2 ^ 11) * (((S.L : ℝ) ^ jj y)⁻¹ ^ 2 *
          √(∑ w ∈ QF ((S.L : ℝ) ^ jj y)⁻¹ (xbar y) (8 + 2 * S.L), nsq fun k => u k (castS w))) +
        2 ^ 11 * (((S.L : ℝ) ^ jj y)⁻¹ * √(∑ μ : Fin 4, ∑ w ∈ (QF ((S.L : ℝ) ^ jj y)⁻¹ (xbar y) 2).filter
          (fun w => InQr ((S.L : ℝ) ^ jj y)⁻¹ (xbar y) 2 (w + e4 μ)),
            nsq fun k => u k (castS w + unit NF μ) - u k (castS w))) := by
  have hN : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N))
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have hL : (0 : ℝ) < S.L := by exact_mod_cast S.Lpos
  set c : ℝ := (S.L : ℝ) ^ jj y with hc_def
  have hc : 0 < c := by positivity
  obtain ⟨Fb, Gb, Hs, -⟩ := H.theta_at hj
  have hg0' : ∀ μ w, (sfData S (jj y) u f g Nu Fu Zc).g μ w = 0 := fun μ w => by
    simp only [sfData, SFBox.liftM, hg0, smul_zero]; rfl
  have h := Hs.sf_local_iv_w hg0'
  have hu : (sfData S (jj y) u f g Nu Fu Zc).u = SFBox.liftM u := rfl
  -- the second differences
  have hdd : ∀ κ ν w, c⁻¹ ^ 4 * ‖dfw c⁻¹ κ (dfw c⁻¹ ν (sfData S (jj y) u f g Nu Fu Zc).u) w‖ ^ 2 =
      N * nsq (fun k => d2 S κ ν u k (castS w)) := by
    intro κ ν w
    have e : dfw c⁻¹ κ (dfw c⁻¹ ν (sfData S (jj y) u f g Nu Fu Zc).u) w =
        (c ^ 2 : ℝ) • SFBox.liftM (N := N) (d2 S κ ν u) w := by
      simp only [dfw, hu, inv_inv, SFBox.liftM, castS_add_e4, d2]
      rw [vecOf_subM, vecOf_subM, vecOf_subM]
      module
    rw [e, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), mul_pow, norm_liftM_sq]
    field_simp
    rfl
  have hLHS : Real.sqrt N * √(∑ κ : Fin 4, ∑ ν : Fin 4, ∑ x ∈ Blk S.toDomSeq (jj y) y,
      nsq (fun k => d2 S κ ν u k (x + castS (T κ ν)))) ≤
      Real.sqrt (∑ κ, ∑ ν, ∑ z ∈ (QF c⁻¹ (xbar y) 1).filter (fun z => InQr c⁻¹ (xbar y) 1 (z + e4 κ) ∧
        InQr c⁻¹ (xbar y) 1 (z + e4 ν) ∧ InQr c⁻¹ (xbar y) 1 (z + e4 κ + e4 ν)),
          c⁻¹ ^ 4 * ‖dfw c⁻¹ κ (dfw c⁻¹ ν (sfData S (jj y) u f g Nu Fu Zc).u) z‖ ^ 2) := by
    rw [← Real.sqrt_mul_self hN.le, ← Real.sqrt_mul (mul_self_nonneg _), Real.mul_self_sqrt hN0]
    refine Real.sqrt_le_sqrt ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun κ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun ν _ => ?_
    simp only [hdd]
    rw [← Finset.mul_sum]
    have hj1 : 1 ≤ jj y := by omega
    have hb := sum_blk_le_QF_sh S (y := y) hj1 (fun x => nsq (fun k => d2 S κ ν u k x))
      (fun x => nsq_nonneg _) κ ν (T κ ν) (hT κ ν).1 (hT κ ν).2.1 (hT κ ν).2.2.1 (hT κ ν).2.2.2
    exact mul_le_mul_of_nonneg_left hb hN0
  -- the source
  have hf : LocalLaplacian.wN (QF c⁻¹ (xbar y) 2) (fun _ => c⁻¹ ^ 4) (fun z => ‖(sfData S (jj y) u f g Nu Fu Zc).f z‖) =
      Real.sqrt N * √(∑ w ∈ QF c⁻¹ (xbar y) 2, nsq fun k => f k (castS w) + Fu k (castS w)) := by
    unfold LocalLaplacian.wN
    have e : ∀ z, c⁻¹ ^ 4 * ‖(sfData S (jj y) u f g Nu Fu Zc).f z‖ ^ 2 =
        N * nsq fun k => f k (castS z) + Fu k (castS z) := by
      intro z
      simp only [sfData]
      rw [show (SFBox.liftM (fun k x => (c ^ 2 : ℝ) • (f k x + Fu k x)) z : VS N m) =
          (c ^ 2 : ℝ) • SFBox.liftM (fun k x => f k x + Fu k x) z by simp only [SFBox.liftM]; rw [vecOf_rsmul'],
        norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), mul_pow, norm_liftM_sq]
      field_simp
      rfl
    simp only [e, ← Finset.mul_sum]
    rw [Real.sqrt_mul hN0]
  -- the values
  have hpu := pn_liftM S (jj y) (QF c⁻¹ (xbar y) (8 + 2 * S.L)) u
  rw [← hu] at hpu
  -- the first differences
  have hdu : Real.sqrt (∑ μ, ∑ z ∈ (QF c⁻¹ (xbar y) 2).filter (fun z => InQr c⁻¹ (xbar y) 2 (z + e4 μ)),
      c⁻¹ ^ 4 * ‖dfw c⁻¹ μ (sfData S (jj y) u f g Nu Fu Zc).u z‖ ^ 2) =
      Real.sqrt N * (c⁻¹ * √(∑ μ : Fin 4, ∑ w ∈ (QF c⁻¹ (xbar y) 2).filter (fun w => InQr c⁻¹ (xbar y) 2 (w + e4 μ)),
        nsq fun k => u k (castS w + unit NF μ) - u k (castS w))) := by
    have e : ∀ μ z, c⁻¹ ^ 4 * ‖dfw c⁻¹ μ (sfData S (jj y) u f g Nu Fu Zc).u z‖ ^ 2 =
        (Real.sqrt N * c⁻¹) ^ 2 * nsq fun k => u k (castS z + unit NF μ) - u k (castS z) := by
      intro μ z
      have e1 : dfw c⁻¹ μ (sfData S (jj y) u f g Nu Fu Zc).u z =
          c • SFBox.liftM (N := N) (fun k x => u k (x + unit NF μ) - u k x) z := by
        simp only [dfw, hu, inv_inv, SFBox.liftM, castS_add_e4]
        rw [vecOf_subM]
      rw [e1, norm_smul, Real.norm_eq_abs, abs_of_pos hc, mul_pow, norm_liftM_sq, mul_pow,
        Real.sq_sqrt hN0]
      field_simp
      rfl
    simp only [e, ← Finset.mul_sum]
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
    ring
  rw [hf, hpu, hdu] at h
  have h2 := hLHS.trans h
  have e : Real.sqrt N * √(∑ w ∈ QF c⁻¹ (xbar y) 2, nsq fun k => f k (castS w) + Fu k (castS w)) +
      (25 * CN + 2 ^ 11) * (Real.sqrt N * c⁻¹ ^ 2 *
        √(∑ w ∈ QF c⁻¹ (xbar y) (8 + 2 * S.L), nsq fun k => u k (castS w))) +
      2 ^ 11 * (Real.sqrt N * (c⁻¹ * √(∑ μ : Fin 4, ∑ w ∈ (QF c⁻¹ (xbar y) 2).filter
        (fun w => InQr c⁻¹ (xbar y) 2 (w + e4 μ)), nsq fun k => u k (castS w + unit NF μ) - u k (castS w)))) =
      Real.sqrt N * (√(∑ w ∈ QF c⁻¹ (xbar y) 2, nsq fun k => f k (castS w) + Fu k (castS w)) +
        (25 * CN + 2 ^ 11) * (c⁻¹ ^ 2 * √(∑ w ∈ QF c⁻¹ (xbar y) (8 + 2 * S.L), nsq fun k => u k (castS w))) +
        2 ^ 11 * (c⁻¹ * √(∑ μ : Fin 4, ∑ w ∈ (QF c⁻¹ (xbar y) 2).filter
          (fun w => InQr c⁻¹ (xbar y) 2 (w + e4 μ)), nsq fun k => u k (castS w + unit NF μ) - u k (castS w)))) := by
    ring
  rw [e] at h2
  exact le_of_mul_le_mul_left h2 hN

set_option maxHeartbeats 1600000 in
/-- **The second differences on the block of `y` shifted by `T`, `j(y) ≥ 2`, by the weighted norms** (`g = 0`):
`‖∂∂u‖_{2,Δ(y)} ≤ 50e^Le^{-φ(y)}‖e^φf‖₂ + K_{2b}a_j^{-1}e^{-φ(y)}(‖∂(e^φu)‖₂ + ‖e^φu‖_w)`. -/
theorem box_second_w_sh [NeZero N] (hg0 : ∀ k μ x, g k μ x = 0) {y : Site NF} (hj : 2 ≤ jj y)
    (T : Fin 4 → Fin 4 → Fin 4 → ℤ)
    (hT : ∀ κ ν, (∀ μ, |T κ ν μ| ≤ 2) ∧ (∀ μ, |(T κ ν + e4 κ) μ| ≤ 2) ∧ (∀ μ, |(T κ ν + e4 ν) μ| ≤ 2) ∧
      (∀ μ, |(T κ ν + e4 κ + e4 ν) μ| ≤ 2)) :
    √(∑ κ : Fin 4, ∑ ν : Fin 4, ∑ x ∈ Blk S.toDomSeq (jj y) y, nsq (fun k => d2 S κ ν u k (x + castS (T κ ν)))) ≤
      50 * Real.exp S.L * Real.exp (-phiY S δ₁ y' y) *
          √(∑ z, Real.exp (2 * phiY S δ₁ y' z) * nsq fun k => f k z) +
        K2b S δ₁ Cs CN * ((S.L : ℝ) ^ jj y)⁻¹ * Real.exp (-phiY S δ₁ y' y) *
          (√(dN S (eF S (phiY S δ₁ y') u)) + √(wN S (eF S (phiY S δ₁ y') u))) := by
  have h0 := H.box_second_sh hg0 hj T hT
  have hf := H.box_f hj
  have hu := theta_u_le S H.hRM8 H.hδ0.le H.hδ H.phi_lip' u hj
  have hdu := H.box_du hj
  have hL := H.L3
  have hCs := H.hCs
  have hCN := H.hCN
  have hCF : 0 ≤ CF S δ₁ := by unfold CF; have := H.c1_nonneg; positivity
  set c : ℝ := (S.L : ℝ) ^ jj y
  have hc : 0 < c := by positivity
  set E := Real.exp (-phiY S δ₁ y' y)
  have hE : 0 < E := Real.exp_pos _
  set M := √(wN S (eF S (phiY S δ₁ y') u))
  set Dd := √(dN S (eF S (phiY S δ₁ y') u))
  set Sf := √(∑ z, Real.exp (2 * phiY S δ₁ y' z) * nsq fun k => f k z)
  have hM : 0 ≤ M := Real.sqrt_nonneg _
  have hD : 0 ≤ Dd := Real.sqrt_nonneg _
  have hS : 0 ≤ Sf := Real.sqrt_nonneg _
  have hK1 : (0 : ℝ) ≤ 25 * CN + 2 ^ 11 := by positivity
  have hci : 0 ≤ c⁻¹ := by positivity
  refine h0.trans ?_
  calc _ ≤ 2 * (25 * Real.exp S.L * E * Sf + 25 * Cs * CF S δ₁ * (S.L : ℝ) ^ 3 * Real.exp S.L * c⁻¹ * E * M) +
        (25 * CN + 2 ^ 11) * (25 * S.L * Real.exp S.L * c⁻¹ * E * M) +
        2 ^ 11 * (c⁻¹ * (75 * Real.exp S.L * E * (Dd + M))) := by gcongr
    _ = 50 * Real.exp S.L * E * Sf + c⁻¹ * E * ((50 * Cs * CF S δ₁ * (S.L : ℝ) ^ 3 * Real.exp S.L +
        (25 * CN + 2 ^ 11) * (25 * S.L * Real.exp S.L)) * M + 2 ^ 11 * (75 * Real.exp S.L) * (Dd + M)) := by ring
    _ ≤ 50 * Real.exp S.L * E * Sf + c⁻¹ * E * (K2b S δ₁ Cs CN * (Dd + M)) := by
        gcongr
        have hA : 0 ≤ 50 * Cs * CF S δ₁ * (S.L : ℝ) ^ 3 * Real.exp S.L + (25 * CN + 2 ^ 11) * (25 * S.L * Real.exp S.L) := by
          positivity
        unfold K2b
        nlinarith [mul_nonneg hA hD]
    _ = _ := by ring


set_option maxHeartbeats 1600000 in
/-- **The second differences on the shifted block of `y`, `j(y) ≤ 1`**: for shifts `t` with `e^{-φ(x+t)} ≤ 4e^{-φ(y)}`
on the block, `‖∂∂u(· + t)‖_{2,Δ(y)} ≤ 96La_j^{-1}e^{-φ(y)}(‖∂(e^φu)‖₂ + ‖e^φu‖_w)`. -/
theorem blk_second_low_sh {y : Site NF} (hj : jj y ≤ 1) (t : Fin 4 → Fin 4 → Site NF)
    (hte : ∀ κ ν, ∀ x ∈ Blk S.toDomSeq (jj y) y,
      Real.exp (-phiY S δ₁ y' (x + t κ ν)) ≤ 4 * Real.exp (-phiY S δ₁ y' y)) :
    √(∑ κ : Fin 4, ∑ ν : Fin 4, ∑ x ∈ Blk S.toDomSeq (jj y) y, nsq (fun k => d2 S κ ν u k (x + t κ ν))) ≤
      96 * S.L * ((S.L : ℝ) ^ jj y)⁻¹ * Real.exp (-phiY S δ₁ y' y) *
        (√(dN S (eF S (phiY S δ₁ y') u)) + √(wN S (eF S (phiY S δ₁ y') u))) := by
  have hL := H.L3
  set c : ℝ := (S.L : ℝ) ^ jj y
  have hc : 0 < c := by positivity
  set E := Real.exp (-phiY S δ₁ y' y)
  have hE0 : 0 < E := Real.exp_pos _
  set v := eF S (phiY S δ₁ y') u
  set A : Fin 4 → Site NF → ℝ := fun μ z => nsq fun k => v k (z + unit NF μ) - v k z
  set B : Site NF → ℝ := fun z => ((S.L : ℝ) ^ (2 * jj z))⁻¹ * nsq fun k => v k z
  have hA0 : ∀ μ z, 0 ≤ A μ z := fun _ _ => nsq_nonneg _
  have hB0 : ∀ z, 0 ≤ B z := fun _ => mul_nonneg (by positivity) (nsq_nonneg _)
  have hdiff : ∀ (z : Site NF) (K : ℝ) (μ : Fin 4), 0 ≤ K → Real.exp (-phiY S δ₁ y' z) ≤ K * E →
      nsq (fun k => u k (z + unit NF μ) - u k z) ≤ (K * E) ^ 2 * (2 * A μ z + 2 * B (z + unit NF μ)) := by
    intro z K μ hK hz
    refine (H.eF_diff_le μ z).trans ?_
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Real.exp_pos _).le hz 2)
      (by have := hA0 μ z; have := hB0 (z + unit NF μ); positivity)
  have hpt : ∀ κ ν, ∀ x ∈ Blk S.toDomSeq (jj y) y, nsq (fun k => d2 S κ ν u k (x + t κ ν)) ≤
      256 * E ^ 2 * (A ν (x + t κ ν + unit NF κ) + B (x + t κ ν + unit NF κ + unit NF ν) + A ν (x + t κ ν) +
        B (x + t κ ν + unit NF ν)) := by
    intro κ ν x hx
    set z := x + t κ ν
    have hx0 : Real.exp (-phiY S δ₁ y' z) ≤ 4 * E := hte κ ν x hx
    have hx1 : Real.exp (-phiY S δ₁ y' (z + unit NF κ)) ≤ 8 * E := by
      have := H.exp_phi_unit z κ; linarith
    have h1 := hdiff (z + unit NF κ) 8 ν (by norm_num) hx1
    have h2 := hdiff z 4 ν (by norm_num) hx0
    have hs := nsq_sub_le2 (fun k => u k (z + unit NF κ + unit NF ν) - u k (z + unit NF κ))
      (fun k => u k (z + unit NF ν) - u k z)
    have e : (fun k => d2 S κ ν u k z) = fun k => (u k (z + unit NF κ + unit NF ν) - u k (z + unit NF κ)) -
        (u k (z + unit NF ν) - u k z) := rfl
    rw [e]
    have := hA0 ν (z + unit NF κ); have := hB0 (z + unit NF κ + unit NF ν); have := hA0 ν z
    have := hB0 (z + unit NF ν)
    nlinarith
  have hshiftA : ∀ (μ : Fin 4) (c' : Site NF), ∑ x, A μ (x + c') = ∑ x, A μ x := fun μ c' =>
    sum_shift_site S (A μ) c'
  have hshiftB : ∀ c' : Site NF, ∑ x, B (x + c') = wN S v := fun c' => sum_shift_site S B c'
  have hdA : ∑ μ : Fin 4, ∑ x, A μ x = dN S v := by simp only [A, dN]; rw [Finset.sum_comm]
  have hsum : ∑ κ : Fin 4, ∑ ν : Fin 4, ∑ x ∈ Blk S.toDomSeq (jj y) y, nsq (fun k => d2 S κ ν u k (x + t κ ν)) ≤
      256 * E ^ 2 * (8 * dN S v + 32 * wN S v) := by
    calc _ ≤ ∑ κ : Fin 4, ∑ ν : Fin 4, ∑ x, 256 * E ^ 2 *
          (A ν (x + t κ ν + unit NF κ) + B (x + t κ ν + unit NF κ + unit NF ν) + A ν (x + t κ ν) +
            B (x + t κ ν + unit NF ν)) := by
          refine Finset.sum_le_sum fun κ _ => Finset.sum_le_sum fun ν _ => ?_
          refine (Finset.sum_le_sum (hpt κ ν)).trans ?_
          exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun x _ _ => by
            have := hA0 ν (x + t κ ν + unit NF κ); have := hB0 (x + t κ ν + unit NF κ + unit NF ν)
            have := hA0 ν (x + t κ ν); have := hB0 (x + t κ ν + unit NF ν); positivity
      _ = 256 * E ^ 2 * (8 * dN S v + 32 * wN S v) := by
          simp only [← Finset.mul_sum, Finset.sum_add_distrib]
          simp only [add_assoc, hshiftA, hshiftB, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          rw [hdA]; push_cast; ring
  have hd0 : 0 ≤ dN S v := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => nsq_nonneg _
  have hw0 : 0 ≤ wN S v := wN_nonneg S v
  have hLc : 1 ≤ S.L * c⁻¹ := by
    have hcL : c ≤ S.L := by
      calc c = (S.L : ℝ) ^ jj y := rfl
        _ ≤ (S.L : ℝ) ^ 1 := pow_le_pow_right₀ (by linarith) hj
        _ = S.L := pow_one _
    rw [← div_eq_mul_inv, le_div_iff₀ hc]; linarith
  refine (Real.sqrt_le_sqrt hsum).trans ?_
  rw [Real.sqrt_le_left (by positivity)]
  have e1 := Real.sq_sqrt hd0
  have e2 := Real.sq_sqrt hw0
  have hsd := Real.sqrt_nonneg (dN S v)
  have hsw := Real.sqrt_nonneg (wN S v)
  have key : 256 * (8 * dN S v + 32 * wN S v) ≤ (96 * (√(dN S v) + √(wN S v))) ^ 2 := by
    nlinarith [e1, e2, mul_nonneg hsd hsw]
  have hLc2 : 1 ≤ (S.L * c⁻¹) ^ 2 := one_le_pow₀ hLc
  calc 256 * E ^ 2 * (8 * dN S v + 32 * wN S v) ≤ E ^ 2 * (96 * (√(dN S v) + √(wN S v))) ^ 2 := by nlinarith
    _ ≤ (S.L * c⁻¹) ^ 2 * (E ^ 2 * (96 * (√(dN S v) + √(wN S v))) ^ 2) := le_mul_of_one_le_left (by positivity) hLc2
    _ = _ := by ring

set_option maxHeartbeats 3200000 in
/-- **The covariant second differences on the shifted block of `y`**: for shifts `t` with `j(y) ≤ j(x + t) + 2` and
`e^{-φ(y'')} ≤ 2e^{-φ(y)}` at the centre `y''` of the block of `x + t`,
`‖∇∇u(· + t)‖_{2,Δ(y)} ≤ 2‖∂∂u(· + t)‖_{2,Δ(y)} + 54L³a_j^{-1}e^{-φ(y)}(‖∂(e^φu)‖₂ + ‖e^φu‖_w)`, by `DD_pt` at the
centre of the block of the shifted site. -/
theorem blk_DD_sh [NeZero N] {y : Site NF} (t : Fin 4 → Fin 4 → Site NF)
    (htj : ∀ κ ν, ∀ x ∈ Blk S.toDomSeq (jj y) y, jj y ≤ jj (x + t κ ν) + 2)
    (htE : ∀ κ ν, ∀ x ∈ Blk S.toDomSeq (jj y) y,
      Real.exp (-phiY S δ₁ y' (bc S.toDomSeq (x + t κ ν))) ≤ 2 * Real.exp (-phiY S δ₁ y' y)) :
    √(∑ κ : Fin 4, ∑ ν : Fin 4, ∑ x ∈ Blk S.toDomSeq (jj y) y,
        nsq (fun k => Dfw 1 (cfgX X) κ (Dfw 1 (cfgX X) ν (u k)) (x + t κ ν))) ≤
      2 * √(∑ κ : Fin 4, ∑ ν : Fin 4, ∑ x ∈ Blk S.toDomSeq (jj y) y, nsq (fun k => d2 S κ ν u k (x + t κ ν))) +
        54 * S.L ^ 3 * ((S.L : ℝ) ^ jj y)⁻¹ * Real.exp (-phiY S δ₁ y' y) *
          (√(dN S (eF S (phiY S δ₁ y') u)) + √(wN S (eF S (phiY S δ₁ y') u))) := by
  have hL := H.L3
  have hL1 : (1 : ℝ) ≤ S.L := by linarith
  set c : ℝ := (S.L : ℝ) ^ jj y
  have hc : 0 < c := by positivity
  set E := Real.exp (-phiY S δ₁ y' y)
  have hE0 : 0 < E := Real.exp_pos _
  set v := eF S (phiY S δ₁ y') u
  set A : Fin 4 → Site NF → ℝ := fun μ z => nsq fun k => v k (z + unit NF μ) - v k z
  set B : Site NF → ℝ := fun z => ((S.L : ℝ) ^ (2 * jj z))⁻¹ * nsq fun k => v k z
  have hA0 : ∀ μ z, 0 ≤ A μ z := fun _ _ => nsq_nonneg _
  have hB0 : ∀ z, 0 ≤ B z := fun _ => mul_nonneg (by positivity) (nsq_nonneg _)
  set q := 2 * S.L ^ 3 * c⁻¹ * E
  have hq0 : 0 ≤ q := by positivity
  have hpt : ∀ κ ν, ∀ x ∈ Blk S.toDomSeq (jj y) y,
      nsq (fun k => Dfw 1 (cfgX X) κ (Dfw 1 (cfgX X) ν (u k)) (x + t κ ν)) ≤
        2 * nsq (fun k => d2 S κ ν u k (x + t κ ν)) +
          8 * q ^ 2 * (A ν (x + t κ ν + unit NF κ) + 4 * B (x + t κ ν + unit NF κ + unit NF ν) +
            A κ (x + t κ ν + unit NF ν) + B (x + t κ ν + unit NF ν)) := by
    intro κ ν x hx
    set z := x + t κ ν
    have h0' := H.DD_pt (bc_mem_detB S z) (mem_blk_bc S z) κ ν
    set a1 := √(A ν (z + unit NF κ))
    set b2 := √(B (z + unit NF κ + unit NF ν))
    set a3 := √(A κ (z + unit NF ν))
    set b4 := √(B (z + unit NF ν))
    have ha1' : 0 ≤ a1 := Real.sqrt_nonneg _
    have hb2' : 0 ≤ b2 := Real.sqrt_nonneg _
    have ha3' : 0 ≤ a3 := Real.sqrt_nonneg _
    have hb4' : 0 ≤ b4 := Real.sqrt_nonneg _
    have hfac : S.L * ((S.L : ℝ) ^ jj (bc S.toDomSeq z))⁻¹ * Real.exp (-phiY S δ₁ y' (bc S.toDomSeq z)) ≤ q := by
      rw [sc_bc]
      have hp : ((S.L : ℝ) ^ jj z)⁻¹ ≤ (S.L : ℝ) ^ 2 * c⁻¹ := by
        rw [← div_eq_mul_inv, le_div_iff₀ hc, inv_mul_le_iff₀ (by positivity), ← pow_add]
        exact pow_le_pow_right₀ hL1 (by have := htj κ ν x hx; omega)
      have hE2 := htE κ ν x hx
      calc S.L * ((S.L : ℝ) ^ jj z)⁻¹ * Real.exp (-phiY S δ₁ y' (bc S.toDomSeq z))
          ≤ S.L * ((S.L : ℝ) ^ 2 * c⁻¹) * (2 * E) := by gcongr
        _ = q := by simp only [q]; ring
    have h : √(nsq fun k => Dfw 1 (cfgX X) κ (Dfw 1 (cfgX X) ν (u k)) z) ≤
        √(nsq fun k => d2 S κ ν u k z) + q * (a1 + 2 * b2 + a3 + b4) := by
      refine h0'.trans ?_
      have hc' : z + unit NF ν + unit NF κ = z + unit NF κ + unit NF ν := add_right_comm _ _ _
      have e : (√(nsq fun k => eF S (phiY S δ₁ y') u k (z + unit NF κ + unit NF ν) -
            eF S (phiY S δ₁ y') u k (z + unit NF κ)) +
          2 * √(((S.L : ℝ) ^ (2 * jj (z + unit NF κ + unit NF ν)))⁻¹ *
            nsq fun k => eF S (phiY S δ₁ y') u k (z + unit NF κ + unit NF ν)) +
          √(nsq fun k => eF S (phiY S δ₁ y') u k (z + unit NF ν + unit NF κ) -
            eF S (phiY S δ₁ y') u k (z + unit NF ν)) +
          √(((S.L : ℝ) ^ (2 * jj (z + unit NF ν)))⁻¹ * nsq fun k => eF S (phiY S δ₁ y') u k (z + unit NF ν))) =
          a1 + 2 * b2 + a3 + b4 := rfl
      rw [e]
      gcongr
    have ha1 := Real.sq_sqrt (hA0 ν (z + unit NF κ))
    have hb2 := Real.sq_sqrt (hB0 (z + unit NF κ + unit NF ν))
    have ha3 := Real.sq_sqrt (hA0 κ (z + unit NF ν))
    have hb4 := Real.sq_sqrt (hB0 (z + unit NF ν))
    have h0 := Real.sqrt_nonneg (nsq fun k => Dfw 1 (cfgX X) κ (Dfw 1 (cfgX X) ν (u k)) z)
    have hd0 := Real.sqrt_nonneg (nsq fun k => d2 S κ ν u k z)
    have hDD := Real.sq_sqrt (nsq_nonneg fun k => Dfw 1 (cfgX X) κ (Dfw 1 (cfgX X) ν (u k)) z)
    have hd2 := Real.sq_sqrt (nsq_nonneg fun k => d2 S κ ν u k z)
    set bb := a1 + 2 * b2 + a3 + b4
    have hbb : bb ^ 2 ≤ 4 * (a1 ^ 2 + 4 * b2 ^ 2 + a3 ^ 2 + b4 ^ 2) := by
      nlinarith [sq_nonneg (a1 - 2 * b2), sq_nonneg (a1 - a3), sq_nonneg (a1 - b4), sq_nonneg (2 * b2 - a3),
        sq_nonneg (2 * b2 - b4), sq_nonneg (a3 - b4)]
    have h2 := pow_le_pow_left₀ h0 h 2
    rw [hDD] at h2
    rw [ha1, hb2, ha3, hb4] at hbb
    calc nsq (fun k => Dfw 1 (cfgX X) κ (Dfw 1 (cfgX X) ν (u k)) z)
        ≤ (√(nsq fun k => d2 S κ ν u k z) + q * bb) ^ 2 := h2
      _ ≤ 2 * (√(nsq fun k => d2 S κ ν u k z)) ^ 2 + 2 * (q ^ 2 * bb ^ 2) := by
          nlinarith [sq_nonneg (√(nsq fun k => d2 S κ ν u k z) - q * bb)]
      _ ≤ _ := by rw [hd2]; nlinarith [sq_nonneg q]
  have hshiftA : ∀ (μ : Fin 4) (c' : Site NF), ∑ x, A μ (x + c') = ∑ x, A μ x := fun μ c' =>
    sum_shift_site S (A μ) c'
  have hshiftB : ∀ c' : Site NF, ∑ x, B (x + c') = wN S v := fun c' => sum_shift_site S B c'
  have hdA : ∑ μ : Fin 4, ∑ x, A μ x = dN S v := by simp only [A, dN]; rw [Finset.sum_comm]
  set Sd := ∑ κ : Fin 4, ∑ ν : Fin 4, ∑ x ∈ Blk S.toDomSeq (jj y) y, nsq (fun k => d2 S κ ν u k (x + t κ ν))
  have hSd : 0 ≤ Sd := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => nsq_nonneg _
  have hrest : ∑ κ : Fin 4, ∑ ν : Fin 4, ∑ x ∈ Blk S.toDomSeq (jj y) y,
      (A ν (x + t κ ν + unit NF κ) + 4 * B (x + t κ ν + unit NF κ + unit NF ν) + A κ (x + t κ ν + unit NF ν) +
        B (x + t κ ν + unit NF ν)) ≤ 8 * dN S v + 80 * wN S v := by
    calc _ ≤ ∑ κ : Fin 4, ∑ ν : Fin 4, ∑ x,
          (A ν (x + t κ ν + unit NF κ) + 4 * B (x + t κ ν + unit NF κ + unit NF ν) + A κ (x + t κ ν + unit NF ν) +
            B (x + t κ ν + unit NF ν)) :=
          Finset.sum_le_sum fun κ _ => Finset.sum_le_sum fun ν _ =>
            sum_le_sum_of_subset_of_nonneg (subset_univ _) fun x _ _ => by
              have := hA0 ν (x + t κ ν + unit NF κ); have := hB0 (x + t κ ν + unit NF κ + unit NF ν)
              have := hA0 κ (x + t κ ν + unit NF ν); have := hB0 (x + t κ ν + unit NF ν); positivity
      _ = 8 * dN S v + 80 * wN S v := by
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
          simp only [add_assoc, hshiftA, hshiftB, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          simp only [← Finset.mul_sum]; rw [hdA]; push_cast; ring
  have hsum : ∑ κ : Fin 4, ∑ ν : Fin 4, ∑ x ∈ Blk S.toDomSeq (jj y) y,
      nsq (fun k => Dfw 1 (cfgX X) κ (Dfw 1 (cfgX X) ν (u k)) (x + t κ ν)) ≤
      2 * Sd + 8 * q ^ 2 * (8 * dN S v + 80 * wN S v) := by
    calc _ ≤ ∑ κ : Fin 4, ∑ ν : Fin 4, ∑ x ∈ Blk S.toDomSeq (jj y) y, (2 * nsq (fun k => d2 S κ ν u k (x + t κ ν)) +
          8 * q ^ 2 * (A ν (x + t κ ν + unit NF κ) + 4 * B (x + t κ ν + unit NF κ + unit NF ν) +
            A κ (x + t κ ν + unit NF ν) + B (x + t κ ν + unit NF ν))) :=
          Finset.sum_le_sum fun κ _ => Finset.sum_le_sum fun ν _ => Finset.sum_le_sum fun x hx => hpt κ ν x hx
      _ = 2 * Sd + 8 * q ^ 2 * ∑ κ : Fin 4, ∑ ν : Fin 4, ∑ x ∈ Blk S.toDomSeq (jj y) y,
          (A ν (x + t κ ν + unit NF κ) + 4 * B (x + t κ ν + unit NF κ + unit NF ν) + A κ (x + t κ ν + unit NF ν) +
            B (x + t κ ν + unit NF ν)) := by
          simp only [Sd, Finset.mul_sum, ← Finset.sum_add_distrib]
      _ ≤ _ := by gcongr
  have hd0 : 0 ≤ dN S v := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => nsq_nonneg _
  have hw0 : 0 ≤ wN S v := wN_nonneg S v
  refine (Real.sqrt_le_sqrt hsum).trans ?_
  rw [Real.sqrt_le_left (by positivity)]
  have e1 := Real.sq_sqrt hd0
  have e2 := Real.sq_sqrt hw0
  have e3 := Real.sq_sqrt hSd
  have hsd := Real.sqrt_nonneg (dN S v)
  have hsw := Real.sqrt_nonneg (wN S v)
  have hss := Real.sqrt_nonneg Sd
  have key : 8 * (8 * dN S v + 80 * wN S v) ≤ (27 * (√(dN S v) + √(wN S v))) ^ 2 := by
    nlinarith [e1, e2, mul_nonneg hsd hsw]
  have hq2 : 8 * q ^ 2 * (8 * dN S v + 80 * wN S v) ≤ (q * (27 * (√(dN S v) + √(wN S v)))) ^ 2 := by
    rw [mul_pow]; nlinarith [sq_nonneg q]
  have hT : 0 ≤ q * (27 * (√(dN S v) + √(wN S v))) := by positivity
  calc 2 * Sd + 8 * q ^ 2 * (8 * dN S v + 80 * wN S v)
      ≤ (2 * √Sd + q * (27 * (√(dN S v) + √(wN S v)))) ^ 2 := by
        nlinarith [mul_nonneg hss hT]
    _ = _ := by simp only [q]; ring


end SFBHyp

/-- The number of the second differences on a shifted block. -/
def KddSh (S : SeqDom) (δ₁ Cs CN : ℝ) : ℝ := 2 * K2b S δ₁ Cs CN + 192 * S.L + 54 * S.L ^ 3

/-- The number `K₂^{L²,b}` of the second group with `∇^*` on the left. -/
def K2Lb (S : SeqDom) (δ₁ Cs CN : ℝ) : ℝ :=
  Real.exp (2 * δ₁) * (6 * (100 * Real.exp S.L + KddSh S δ₁ Cs CN * Cs * S.L) + 69 * S.L ^ 3 * Cs)

/-- The backward shifts `-b₁e_κ - b₂e_ν` of the interchanged second differences. -/
def Tsh (b1 b2 : Bool) : Fin 4 → Fin 4 → Fin 4 → ℤ := fun κ ν =>
  -(if b1 then e4 κ else 0) - (if b2 then e4 ν else 0)

/-- One backward step, or none. -/
def stepv (b : Bool) (μ : Fin 4) : Site NF := if b then unit NF μ else 0

lemma castS_Tsh (b1 b2 : Bool) (κ ν : Fin 4) :
    castS (n := NF) (Tsh b1 b2 κ ν) = -stepv S b1 κ - stepv S b2 ν := by
  cases b1 <;> cases b2 <;> simp [Tsh, stepv, castS_sub, castS_neg, castS_e4, castS_zero']

lemma Tsh_box (b1 b2 : Bool) (κ ν : Fin 4) :
    (∀ μ, |Tsh b1 b2 κ ν μ| ≤ 2) ∧ (∀ μ, |(Tsh b1 b2 κ ν + e4 κ) μ| ≤ 2) ∧ (∀ μ, |(Tsh b1 b2 κ ν + e4 ν) μ| ≤ 2) ∧
      (∀ μ, |(Tsh b1 b2 κ ν + e4 κ + e4 ν) μ| ≤ 2) := by
  have hc : ∀ a μ : Fin 4, e4 a μ = 0 ∨ e4 a μ = 1 := fun a μ => by
    simp only [e4, Pi.single_apply]; split_ifs <;> simp
  refine ⟨fun μ => ?_, fun μ => ?_, fun μ => ?_, fun μ => ?_⟩ <;>
  rcases hc κ μ with h1 | h1 <;> rcases hc ν μ with h2 | h2 <;> cases b1 <;> cases b2 <;>
  simp only [Tsh, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, h1, h2, Bool.false_eq_true, if_true, if_false,
    Pi.zero_apply] <;> norm_num

lemma sc_le_step (hRM1 : 1 ≤ S.R * S.L ^ S.mM) (z : Site NF) (b : Bool) (μ : Fin 4) :
    jj z ≤ jj (z - stepv S b μ) + 1 := by
  cases b
  · simp [stepv]
  · simp only [stepv, if_true]
    have := (S.sc_sub_le hRM1 (z - unit NF μ) μ).2
    rwa [sub_add_cancel] at this

lemma dF_step (hRM1 : 1 ≤ S.R * S.L ^ S.mM) (z : Site NF) (b : Bool) (μ : Fin 4) :
    S.dF z (z - stepv S b μ) ≤ S.L := by
  cases b
  · simp only [stepv, Bool.false_eq_true, if_false, sub_zero, S.dF_self]; positivity
  · simp only [stepv, if_true]; exact (dF_unit_le S hRM1 z μ).2

namespace SFBHyp

variable {S} {X : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ} {α₁ : ℝ}
  {ΩD : Set (Site (SequenceAverages.N0 S))} {δ₁ Cs CN : ℝ}
  {u f : Fin m → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ}
  {g : Fin m → Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ}
  {Zu Nu Fu : Fin m → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ}
  {Zc : Site (SequenceAverages.N0 S) → (Fin 4 → ℤ) → (VS N m →L[ℝ] VS N m)} {y' : Site (SequenceAverages.N0 S)}
  {F G : ℝ}
  (H : SFBHyp S X α₁ ΩD δ₁ Cs CN u f g Zu Nu Fu Zc y' F G)
include H

/-- `e^{-φ(a)} ≤ 2e^{-φ(b)}` for `δ₁d(b, a) ≤ 1/2`, since `φ = δ₁d(·, y')` is `δ₁`-Lipschitz. -/
lemma exp_phi_le (a b : Site NF) {D : ℝ} (hD : S.dF b a ≤ D) (hδD : δ₁ * D ≤ 1 / 2) :
    Real.exp (-phiY S δ₁ y' a) ≤ 2 * Real.exp (-phiY S δ₁ y' b) := by
  have hδ0 := H.hδ0.le
  have ht := S.dF_triangle b a y'
  have hx0 : 0 ≤ δ₁ * D := mul_nonneg hδ0 ((S.dF_nonneg b a).trans hD)
  have h2 : Real.exp (δ₁ * D) ≤ 2 := by
    have := Real.abs_exp_sub_one_le (x := δ₁ * D) (by rw [abs_of_nonneg hx0]; linarith)
    rw [abs_of_nonneg hx0] at this
    linarith [(abs_le.1 this).2]
  have h1 : -phiY S δ₁ y' a ≤ δ₁ * D + -phiY S δ₁ y' b := by
    unfold phiY; nlinarith [mul_le_mul_of_nonneg_left hD hδ0, mul_le_mul_of_nonneg_left ht hδ0]
  calc Real.exp (-phiY S δ₁ y' a) ≤ Real.exp (δ₁ * D + -phiY S δ₁ y' b) := Real.exp_le_exp.2 h1
    _ = Real.exp (δ₁ * D) * Real.exp (-phiY S δ₁ y' b) := Real.exp_add _ _
    _ ≤ 2 * Real.exp (-phiY S δ₁ y' b) := by gcongr

/-- **The hypotheses of the shifted bounds for the backward shifts `Tsh`.** -/
lemma Tsh_hyps {y : Site NF} (hy : y ∈ detB S.toDomSeq) (b1 b2 : Bool) (κ ν : Fin 4) {x : Site NF}
    (hx : x ∈ Blk S.toDomSeq (jj y) y) :
    jj y ≤ jj (x + castS (Tsh b1 b2 κ ν)) + 2 ∧
      Real.exp (-phiY S δ₁ y' (x + castS (Tsh b1 b2 κ ν))) ≤ 4 * Real.exp (-phiY S δ₁ y' y) ∧
      Real.exp (-phiY S δ₁ y' (bc S.toDomSeq (x + castS (Tsh b1 b2 κ ν)))) ≤ 2 * Real.exp (-phiY S δ₁ y' y) := by
  have hRM1 := H.hRM1'
  have hL := H.L3
  have hδ := H.hδ
  have hδ0 := H.hδ0
  have hz : x + castS (Tsh b1 b2 κ ν) = x - stepv S b1 κ - stepv S b2 ν := by
    rw [castS_Tsh]; abel
  rw [hz]
  have hsx := sc_of_mem_blk S hy hx
  have h1 := sc_le_step S hRM1 x b1 κ
  have h2 := sc_le_step S hRM1 (x - stepv S b1 κ) b2 ν
  have hyx : S.dF y x ≤ 2 := by
    rw [S.dF_comm, ← (sc_mem_blk (S := S.toDomSeq) hy hx).2]; exact dF_bc_le S x
  have d1 := dF_step S hRM1 x b1 κ
  have d2' := dF_step S hRM1 (x - stepv S b1 κ) b2 ν
  have t1 := S.dF_triangle y x (x - stepv S b1 κ)
  have t2 := S.dF_triangle y (x - stepv S b1 κ) (x - stepv S b1 κ - stepv S b2 ν)
  have hyz : S.dF y (x - stepv S b1 κ - stepv S b2 ν) ≤ 2 + 2 * S.L := by linarith
  have hbc : S.dF y (bc S.toDomSeq (x - stepv S b1 κ - stepv S b2 ν)) ≤ 4 + 2 * S.L := by
    have := dF_bc_le S (x - stepv S b1 κ - stepv S b2 ν)
    have := S.dF_triangle y (x - stepv S b1 κ - stepv S b2 ν) (bc S.toDomSeq (x - stepv S b1 κ - stepv S b2 ν))
    linarith
  have hδL : δ₁ * (4 + 2 * S.L) ≤ 1 / 2 := by
    have hL0 : (0 : ℝ) < S.L := by linarith
    have : δ₁ * (128 * S.L) ≤ 1 := by
      have := mul_le_mul_of_nonneg_right hδ (by positivity : (0 : ℝ) ≤ 128 * S.L)
      rwa [one_div, inv_mul_cancel₀ (by positivity)] at this
    nlinarith
  refine ⟨by omega, ?_, H.exp_phi_le _ _ hbc hδL⟩
  have := H.exp_phi_le (x - stepv S b1 κ - stepv S b2 ν) y (hyz.trans (by linarith)) hδL
  have hE := Real.exp_pos (-phiY S δ₁ y' y)
  linarith

set_option maxHeartbeats 1600000 in
/-- **(vi), the second differences on the block of `y` shifted by `Tsh b₁ b₂`, in the fine model** (`g = 0`): for
`h` supported in `Δ(y)`, `‖h∇∇u(· + t)‖₂ ≤ ‖h‖_∞(100e^Le^{-φ(y)}‖e^φf‖₂ + K_{dd}^{sh}a_j^{-1}e^{-φ(y)}(‖∂(e^φu)‖₂ +
‖e^φu‖_w))`, `t = -b₁e_κ - b₂e_ν`. -/
theorem l2_second_sh [NeZero N] (hg0 : ∀ k μ x, g k μ x = 0) {y : Site NF} (hy : y ∈ detB S.toDomSeq)
    (b1 b2 : Bool) {h : Site NF → ℝ} {Hh : ℝ} (hHh : 0 ≤ Hh)
    (hhs : ∀ x, x ∉ Blk S.toDomSeq (jj y) y → h x = 0) (hhb : ∀ x, |h x| ≤ Hh) :
    √(∑ x, h x ^ 2 * ∑ κ : Fin 4, ∑ ν : Fin 4,
        nsq fun k => Dfw 1 (cfgX X) κ (Dfw 1 (cfgX X) ν (u k)) (x + castS (Tsh b1 b2 κ ν))) ≤
      Hh * (100 * Real.exp S.L * Real.exp (-phiY S δ₁ y' y) *
          √(∑ z, Real.exp (2 * phiY S δ₁ y' z) * nsq fun k => f k z) +
        KddSh S δ₁ Cs CN * ((S.L : ℝ) ^ jj y)⁻¹ * Real.exp (-phiY S δ₁ y' y) *
          (√(dN S (eF S (phiY S δ₁ y') u)) + √(wN S (eF S (phiY S δ₁ y') u)))) := by
  have hL := H.L3
  set c : ℝ := (S.L : ℝ) ^ jj y
  have hc : 0 < c := by positivity
  set E := Real.exp (-phiY S δ₁ y' y)
  have hE0 : 0 < E := Real.exp_pos _
  set M := √(wN S (eF S (phiY S δ₁ y') u))
  set Dd := √(dN S (eF S (phiY S δ₁ y') u))
  set Sf := √(∑ z, Real.exp (2 * phiY S δ₁ y' z) * nsq fun k => f k z)
  have hM : 0 ≤ M := Real.sqrt_nonneg _
  have hD : 0 ≤ Dd := Real.sqrt_nonneg _
  have hS : 0 ≤ Sf := Real.sqrt_nonneg _
  have hK2 : 0 ≤ K2b S δ₁ Cs CN := by
    unfold K2b; have := H.hCs; have := H.hCN
    have : 0 ≤ CF S δ₁ := by unfold CF; have := H.c1_nonneg; positivity
    positivity
  set t : Fin 4 → Fin 4 → Site NF := fun κ ν => castS (Tsh b1 b2 κ ν)
  have hd2 : √(∑ κ : Fin 4, ∑ ν : Fin 4, ∑ x ∈ Blk S.toDomSeq (jj y) y, nsq (fun k => d2 S κ ν u k (x + t κ ν))) ≤
      50 * Real.exp S.L * E * Sf + (K2b S δ₁ Cs CN + 96 * S.L) * c⁻¹ * E * (Dd + M) := by
    have hq : 0 ≤ c⁻¹ * E * (Dd + M) := by positivity
    rcases le_or_gt (jj y) 1 with hj | hj
    · refine (H.blk_second_low_sh hj t (fun κ ν x hx => (H.Tsh_hyps hy b1 b2 κ ν hx).2.1)).trans ?_
      have : 0 ≤ 50 * Real.exp S.L * E * Sf := by positivity
      nlinarith [mul_nonneg hK2 hq]
    · refine (H.box_second_w_sh hg0 (by omega) (Tsh b1 b2) (fun κ ν => Tsh_box b1 b2 κ ν)).trans ?_
      nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ 96 * S.L) hq]
  have hDD := H.blk_DD_sh t (fun κ ν x hx => (H.Tsh_hyps hy b1 b2 κ ν hx).1)
    (fun κ ν x hx => (H.Tsh_hyps hy b1 b2 κ ν hx).2.2)
  set Fd : Site NF → ℝ := fun x => ∑ κ : Fin 4, ∑ ν : Fin 4,
    nsq fun k => Dfw 1 (cfgX X) κ (Dfw 1 (cfgX X) ν (u k)) (x + t κ ν)
  have hF0 : ∀ x, 0 ≤ Fd x := fun x => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => nsq_nonneg _
  have hswap : ∑ κ : Fin 4, ∑ ν : Fin 4, ∑ x ∈ Blk S.toDomSeq (jj y) y,
      (nsq fun k => Dfw 1 (cfgX X) κ (Dfw 1 (cfgX X) ν (u k)) (x + t κ ν)) = ∑ x ∈ Blk S.toDomSeq (jj y) y, Fd x := by
    symm
    calc ∑ x ∈ Blk S.toDomSeq (jj y) y, Fd x
        = ∑ κ : Fin 4, ∑ x ∈ Blk S.toDomSeq (jj y) y, ∑ ν : Fin 4,
          (nsq fun k => Dfw 1 (cfgX X) κ (Dfw 1 (cfgX X) ν (u k)) (x + t κ ν)) := Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun κ _ => Finset.sum_comm
  have hcut : ∑ x, h x ^ 2 * Fd x ≤ Hh ^ 2 * ∑ x ∈ Blk S.toDomSeq (jj y) y, Fd x := by
    rw [← Finset.sum_subset (subset_univ (Blk S.toDomSeq (jj y) y)) (fun x _ hx => by rw [hhs x hx]; ring),
      Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_right ?_ (hF0 x)
    have := hhb x; rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) this 2
  rw [hswap] at hDD
  calc √(∑ x, h x ^ 2 * Fd x) ≤ √(Hh ^ 2 * ∑ x ∈ Blk S.toDomSeq (jj y) y, Fd x) := Real.sqrt_le_sqrt hcut
    _ = Hh * √(∑ x ∈ Blk S.toDomSeq (jj y) y, Fd x) := by
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hHh]
    _ ≤ Hh * (2 * (50 * Real.exp S.L * E * Sf + (K2b S δ₁ Cs CN + 96 * S.L) * c⁻¹ * E * (Dd + M)) +
        54 * S.L ^ 3 * c⁻¹ * E * (Dd + M)) := by
        refine mul_le_mul_of_nonneg_left (hDD.trans ?_) hHh
        gcongr
    _ = _ := by simp only [KddSh]; ring


lemma hX32' (ν : Fin 4) (z : Site NF) : ‖X ν z‖ ≤ 1 / 32 := by
  have hα32 : α₁ ≤ 1 / 32 := by have := H.hα; have := H.L3; nlinarith
  exact (X_le_one S H.hX H.hα0 ν z).trans hα32

lemma hs_Ad_cfg (μ : Fin 4) (x : Site NF) (Z : Mat) : hs (Ad (cfgX X μ x) Z) ≤ 2 * hs Z := by
  have h : hs (Ad (cfgX X μ x) Z - Z) ≤ 6 * ‖X μ x‖ * hs Z := hs_Ad_exp_sub_le (H.hX32' μ x) Z
  have h2 := hs_add_le (Ad (cfgX X μ x) Z - Z) Z
  rw [sub_add_cancel] at h2
  have hX := H.hX32' μ x
  have hZ := hs_nonneg Z
  have : ‖X μ x‖ * hs Z ≤ 1 / 32 * hs Z := mul_le_mul_of_nonneg_right hX hZ
  linarith

lemma hs_Ad_cfg_inv (μ : Fin 4) (x : Site NF) (Z : Mat) : hs (Ad (cfgX X μ x)⁻¹ Z) ≤ 2 * hs Z :=
  hs_Ad_inv_le (H.hX32' μ x) Z

omit H in
lemma Dfw1_apply (U : Config N NF) (μ : Fin 4) (l : Site NF → Mat) (x : Site NF) :
    Dfw 1 U μ l x = Ad (U μ x) (l (x + unit NF μ)) - l x := by
  simp [Dfw]

omit H in
/-- **`D_κD^*_ν` by `D_κD_ν` at `x - e_ν`**: `D_κD^*_νw(x) = -Ad_{V(x)}D_κD_νw(x - e_ν) + (Ad_{V(x)}Ad_{𝐔_κ(x-e_ν)} -
Ad_{𝐔_κ(x)}Ad_{V(x+e_κ)})D_νw(x + e_κ - e_ν)`, `V(z) = 𝐔(z, z - e_ν)`. -/
lemma fw_bw_eq (U : Config N NF) (κ ν : Fin 4) (w : Site NF → Mat) (x : Site NF) :
    Dfw 1 U κ (Dbw 1 U ν w) x = -Ad (U ν (x - unit NF ν))⁻¹ (Dfw 1 U κ (Dfw 1 U ν w) (x - unit NF ν)) +
      (Ad (U ν (x - unit NF ν))⁻¹ (Ad (U κ (x - unit NF ν)) (Dfw 1 U ν w (x + unit NF κ - unit NF ν))) -
        Ad (U κ x) (Ad (U ν (x + unit NF κ - unit NF ν))⁻¹ (Dfw 1 U ν w (x + unit NF κ - unit NF ν)))) := by
  have hc : x - unit NF ν + unit NF κ = x + unit NF κ - unit NF ν := by abel
  have hc2 : x + unit NF κ - unit NF ν = x + unit NF κ - unit NF ν := rfl
  rw [Dfw1_apply U κ (Dbw 1 U ν w) x, Dbw_eq_Dfw S U ν w (x + unit NF κ), Dbw_eq_Dfw S U ν w x,
    Dfw1_apply U κ (Dfw 1 U ν w) (x - unit NF ν), hc]
  simp only [Ad_neg, Ad_sub]
  abel

lemma nsq_bw_le (κ : Fin 4) (w : Fin m → Site NF → Mat) (x : Site NF) :
    (nsq fun k => Dbw 1 (cfgX X) κ (w k) x) ≤ 4 * nsq fun k => Dfw 1 (cfgX X) κ (w k) (x - unit NF κ) := by
  unfold nsq; rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  show hs2 (Dbw 1 (cfgX X) κ (w k) x) ≤ 4 * hs2 (Dfw 1 (cfgX X) κ (w k) (x - unit NF κ))
  rw [Dbw_eq_Dfw, ← hs_sq, ← hs_sq, SupportCont.hs_neg]
  have h1 := H.hs_Ad_cfg_inv κ (x - unit NF κ) (Dfw 1 (cfgX X) κ (w k) (x - unit NF κ))
  have h0 := hs_nonneg (Ad (cfgX X κ (x - unit NF κ))⁻¹ (Dfw 1 (cfgX X) κ (w k) (x - unit NF κ)))
  nlinarith [pow_le_pow_left₀ h0 h1 2]

lemma nsq_fw_bw_le (κ ν : Fin 4) (w : Fin m → Site NF → Mat) (x : Site NF) :
    (nsq fun k => Dfw 1 (cfgX X) κ (Dbw 1 (cfgX X) ν (w k)) x) ≤
      8 * (nsq fun k => Dfw 1 (cfgX X) κ (Dfw 1 (cfgX X) ν (w k)) (x - unit NF ν)) +
        128 * nsq fun k => Dfw 1 (cfgX X) ν (w k) (x + unit NF κ - unit NF ν) := by
  unfold nsq; rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun k _ => ?_
  show hs2 (Dfw 1 (cfgX X) κ (Dbw 1 (cfgX X) ν (w k)) x) ≤
    8 * hs2 (Dfw 1 (cfgX X) κ (Dfw 1 (cfgX X) ν (w k)) (x - unit NF ν)) +
      128 * hs2 (Dfw 1 (cfgX X) ν (w k) (x + unit NF κ - unit NF ν))
  rw [fw_bw_eq (cfgX X) κ ν (w k) x]
  set a := Dfw 1 (cfgX X) κ (Dfw 1 (cfgX X) ν (w k)) (x - unit NF ν)
  set b := Dfw 1 (cfgX X) ν (w k) (x + unit NF κ - unit NF ν)
  have e1 := H.hs_Ad_cfg_inv ν (x - unit NF ν) a
  have e2 : hs (Ad (cfgX X ν (x - unit NF ν))⁻¹ (Ad (cfgX X κ (x - unit NF ν)) b)) ≤ 4 * hs b := by
    have := H.hs_Ad_cfg_inv ν (x - unit NF ν) (Ad (cfgX X κ (x - unit NF ν)) b)
    have := H.hs_Ad_cfg κ (x - unit NF ν) b
    linarith
  have e3 : hs (Ad (cfgX X κ x) (Ad (cfgX X ν (x + unit NF κ - unit NF ν))⁻¹ b)) ≤ 4 * hs b := by
    have := H.hs_Ad_cfg κ x (Ad (cfgX X ν (x + unit NF κ - unit NF ν))⁻¹ b)
    have := H.hs_Ad_cfg_inv ν (x + unit NF κ - unit NF ν) b
    linarith
  set p1 := Ad (cfgX X ν (x - unit NF ν))⁻¹ a
  set p2 := Ad (cfgX X ν (x - unit NF ν))⁻¹ (Ad (cfgX X κ (x - unit NF ν)) b)
  set p3 := Ad (cfgX X κ x) (Ad (cfgX X ν (x + unit NF κ - unit NF ν))⁻¹ b)
  have hsum : hs (-p1 + (p2 - p3)) ≤ 2 * hs a + 8 * hs b := by
    refine (hs_add_le _ _).trans ?_
    rw [SupportCont.hs_neg, sub_eq_add_neg]
    have h3 := hs_add_le p2 (-p3)
    rw [SupportCont.hs_neg] at h3
    linarith
  rw [← hs_sq, ← hs_sq, ← hs_sq]
  have h0 := hs_nonneg (-p1 + (p2 - p3))
  have ha := hs_nonneg a
  have hb := hs_nonneg b
  nlinarith [pow_le_pow_left₀ h0 hsum 2, sq_nonneg (hs a - 4 * hs b)]

lemma nsq_bw_bw_le (κ ν : Fin 4) (w : Fin m → Site NF → Mat) (x : Site NF) :
    (nsq fun k => Dbw 1 (cfgX X) κ (Dbw 1 (cfgX X) ν (w k)) x) ≤
      32 * (nsq fun k => Dfw 1 (cfgX X) κ (Dfw 1 (cfgX X) ν (w k)) (x - unit NF κ - unit NF ν)) +
        512 * nsq fun k => Dfw 1 (cfgX X) ν (w k) (x - unit NF ν) := by
  have h1 := H.nsq_bw_le κ (fun k => Dbw 1 (cfgX X) ν (w k)) x
  have h2 := H.nsq_fw_bw_le κ ν w (x - unit NF κ)
  have hc : x - unit NF κ + unit NF κ - unit NF ν = x - unit NF ν := by abel
  rw [hc] at h2
  linarith

/-- **First differences at shifted sites**: for shifts `s` with `e^{-φ(x+s)} ≤ 4e^{-φ(y)}` on the block of `y`
and `h` supported in `Δ(y)`, `‖hD_νu(· + s)‖₂ ≤ 23L‖h‖_∞e^{-φ(y)}(‖∂(e^φu)‖₂ + ‖e^φu‖_w)` (all `κ`, `ν`). -/
theorem l2_Dfw_sh [NeZero N] {y : Site NF} (s : Fin 4 → Fin 4 → Site NF)
    (hse : ∀ κ ν, ∀ x ∈ Blk S.toDomSeq (jj y) y,
      Real.exp (-phiY S δ₁ y' (x + s κ ν)) ≤ 4 * Real.exp (-phiY S δ₁ y' y))
    {h : Site NF → ℝ} {Hh : ℝ} (hHh : 0 ≤ Hh)
    (hhs : ∀ x, x ∉ Blk S.toDomSeq (jj y) y → h x = 0) (hhb : ∀ x, |h x| ≤ Hh) :
    √(∑ x, h x ^ 2 * ∑ κ : Fin 4, ∑ ν : Fin 4, nsq fun k => Dfw 1 (cfgX X) ν (u k) (x + s κ ν)) ≤
      23 * S.L * Hh * Real.exp (-phiY S δ₁ y' y) *
        (√(dN S (eF S (phiY S δ₁ y') u)) + √(wN S (eF S (phiY S δ₁ y') u))) := by
  have hL := H.L3
  set E := Real.exp (-phiY S δ₁ y' y)
  have hE0 : 0 < E := Real.exp_pos _
  set ph := phiY S δ₁ y'
  set v := eF S ph u
  set A : Fin 4 → Site NF → ℝ := fun μ z => nsq fun k => v k (z + unit NF μ) - v k z
  set B : Site NF → ℝ := fun z => ((S.L : ℝ) ^ (2 * jj z))⁻¹ * nsq fun k => v k z
  have hA0 : ∀ μ z, 0 ≤ A μ z := fun _ _ => nsq_nonneg _
  have hB0 : ∀ z, 0 ≤ B z := fun _ => mul_nonneg (by positivity) (nsq_nonneg _)
  -- the first difference at a site by the weighted quantities
  have hD : ∀ (z : Site NF) (ν : Fin 4) (K : ℝ), 0 ≤ K → Real.exp (-ph z) ≤ K →
      (nsq fun k => Dfw 1 (cfgX X) ν (u k) z) ≤ K ^ 2 * (2 * A ν z + 2 * (S.L : ℝ) ^ 2 * B (z + unit NF ν)) := by
    intro z ν K hK hz
    have hle := H.eF_Dfw_le ν z
    have hsm : √(nsq fun k => ((Real.exp (ph z) : ℝ) : ℂ) • Dfw 1 (cfgX X) ν (u k) z) =
        Real.exp (ph z) * √(nsq fun k => Dfw 1 (cfgX X) ν (u k) z) := by
      have hsq : (nsq fun k => ((Real.exp (ph z) : ℝ) : ℂ) • Dfw 1 (cfgX X) ν (u k) z) =
          Real.exp (ph z) ^ 2 * nsq fun k => Dfw 1 (cfgX X) ν (u k) z := by
        unfold nsq; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [RegularAverages.hs2_smul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
      rw [hsq, Real.sqrt_mul (by positivity), Real.sqrt_sq (Real.exp_pos _).le]
    rw [hsm] at hle
    have hqB : S.L * ((S.L : ℝ) ^ jj (z + unit NF ν))⁻¹ * √(nsq fun k => v k (z + unit NF ν)) =
        S.L * √(B (z + unit NF ν)) := by
      simp only [B]
      rw [Real.sqrt_mul (by positivity), show ((S.L : ℝ) ^ (2 * jj (z + unit NF ν)))⁻¹ =
        (((S.L : ℝ) ^ jj (z + unit NF ν))⁻¹) ^ 2 by rw [inv_pow, ← pow_mul, mul_comm], Real.sqrt_sq (by positivity)]
      ring
    rw [hqB] at hle
    set a1 := √(A ν z)
    set b1 := √(B (z + unit NF ν))
    have ha1 : 0 ≤ a1 := Real.sqrt_nonneg _
    have hb1 : 0 ≤ b1 := Real.sqrt_nonneg _
    have hE : Real.exp (-ph z) * Real.exp (ph z) = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have h5 : √(nsq fun k => Dfw 1 (cfgX X) ν (u k) z) ≤ K * (a1 + S.L * b1) := by
      calc √(nsq fun k => Dfw 1 (cfgX X) ν (u k) z)
          = Real.exp (-ph z) * (Real.exp (ph z) * √(nsq fun k => Dfw 1 (cfgX X) ν (u k) z)) := by
            rw [← mul_assoc, hE, one_mul]
        _ ≤ Real.exp (-ph z) * (a1 + S.L * b1) := mul_le_mul_of_nonneg_left hle (Real.exp_pos _).le
        _ ≤ K * (a1 + S.L * b1) := mul_le_mul_of_nonneg_right hz (by positivity)
    have h0 := Real.sqrt_nonneg (nsq fun k => Dfw 1 (cfgX X) ν (u k) z)
    have hsq := Real.sq_sqrt (nsq_nonneg fun k => Dfw 1 (cfgX X) ν (u k) z)
    have h6 := pow_le_pow_left₀ h0 h5 2
    rw [hsq] at h6
    have ha2 : a1 ^ 2 = A ν z := Real.sq_sqrt (hA0 ν z)
    have hb2 : b1 ^ 2 = B (z + unit NF ν) := Real.sq_sqrt (hB0 _)
    refine h6.trans ?_
    rw [← ha2, ← hb2]
    nlinarith [sq_nonneg (a1 - S.L * b1), sq_nonneg K]
  -- the pointwise bound
  have hpt : ∀ x, h x ^ 2 * ∑ κ : Fin 4, ∑ ν : Fin 4, (nsq fun k => Dfw 1 (cfgX X) ν (u k) (x + s κ ν)) ≤
      (4 * Hh * E) ^ 2 * ∑ κ : Fin 4, ∑ ν : Fin 4,
        (2 * A ν (x + s κ ν) + 2 * (S.L : ℝ) ^ 2 * B (x + s κ ν + unit NF ν)) := by
    intro x
    by_cases hx : x ∈ Blk S.toDomSeq (jj y) y
    · have hh2 : h x ^ 2 ≤ Hh ^ 2 := by
        have := hhb x; rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) this 2
      have hsum : ∑ κ : Fin 4, ∑ ν : Fin 4, (nsq fun k => Dfw 1 (cfgX X) ν (u k) (x + s κ ν)) ≤
          (4 * E) ^ 2 * ∑ κ : Fin 4, ∑ ν : Fin 4,
            (2 * A ν (x + s κ ν) + 2 * (S.L : ℝ) ^ 2 * B (x + s κ ν + unit NF ν)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun κ _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun ν _ => hD _ ν (4 * E) (by positivity) (hse κ ν x hx)
      have hs0 : 0 ≤ ∑ κ : Fin 4, ∑ ν : Fin 4, (nsq fun k => Dfw 1 (cfgX X) ν (u k) (x + s κ ν)) :=
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => nsq_nonneg _
      calc h x ^ 2 * ∑ κ : Fin 4, ∑ ν : Fin 4, (nsq fun k => Dfw 1 (cfgX X) ν (u k) (x + s κ ν))
          ≤ Hh ^ 2 * ((4 * E) ^ 2 * ∑ κ : Fin 4, ∑ ν : Fin 4,
            (2 * A ν (x + s κ ν) + 2 * (S.L : ℝ) ^ 2 * B (x + s κ ν + unit NF ν))) :=
            mul_le_mul hh2 hsum hs0 (sq_nonneg _)
        _ = _ := by ring
    · rw [hhs x hx]
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul]
      have : 0 ≤ ∑ κ : Fin 4, ∑ ν : Fin 4, (2 * A ν (x + s κ ν) + 2 * (S.L : ℝ) ^ 2 * B (x + s κ ν + unit NF ν)) :=
        Finset.sum_nonneg fun κ _ => Finset.sum_nonneg fun ν _ => by
          have := hA0 ν (x + s κ ν); have := hB0 (x + s κ ν + unit NF ν); positivity
      positivity
  have hshiftA : ∀ (μ : Fin 4) (c' : Site NF), ∑ x, A μ (x + c') = ∑ x, A μ x := fun μ c' =>
    sum_shift_site S (A μ) c'
  have hshiftB : ∀ c' : Site NF, ∑ x, B (x + c') = wN S v := fun c' => sum_shift_site S B c'
  have hdA : ∑ μ : Fin 4, ∑ x, A μ x = dN S v := by simp only [A, dN]; rw [Finset.sum_comm]
  have hsum : ∑ x, h x ^ 2 * ∑ κ : Fin 4, ∑ ν : Fin 4, (nsq fun k => Dfw 1 (cfgX X) ν (u k) (x + s κ ν)) ≤
      (4 * Hh * E) ^ 2 * (8 * dN S v + 32 * (S.L : ℝ) ^ 2 * wN S v) := by
    refine (Finset.sum_le_sum fun x _ => hpt x).trans (le_of_eq ?_)
    rw [← Finset.mul_sum]
    congr 1
    calc ∑ x, ∑ κ : Fin 4, ∑ ν : Fin 4, (2 * A ν (x + s κ ν) + 2 * (S.L : ℝ) ^ 2 * B (x + s κ ν + unit NF ν))
        = ∑ κ : Fin 4, ∑ ν : Fin 4, (2 * ∑ x, A ν (x + s κ ν) + 2 * (S.L : ℝ) ^ 2 * ∑ x, B (x + s κ ν + unit NF ν)) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun κ _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun ν _ => ?_
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ = ∑ κ : Fin 4, ∑ ν : Fin 4, (2 * ∑ x, A ν x + 2 * (S.L : ℝ) ^ 2 * wN S v) := by
          simp only [add_assoc, hshiftA, hshiftB]
      _ = 8 * dN S v + 32 * (S.L : ℝ) ^ 2 * wN S v := by
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul]
          rw [hdA]; push_cast; ring
  have hd0 : 0 ≤ dN S v := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => nsq_nonneg _
  have hw0 : 0 ≤ wN S v := wN_nonneg S v
  refine (Real.sqrt_le_sqrt hsum).trans ?_
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
  have hsd := Real.sqrt_nonneg (dN S v)
  have hsw := Real.sqrt_nonneg (wN S v)
  have key : √(8 * dN S v + 32 * (S.L : ℝ) ^ 2 * wN S v) ≤ 23 / 4 * S.L * (√(dN S v) + √(wN S v)) := by
    rw [Real.sqrt_le_left (by positivity)]
    have e1 := Real.sq_sqrt hd0
    have e2 := Real.sq_sqrt hw0
    have hL2 : (9 : ℝ) ≤ (S.L : ℝ) ^ 2 := by nlinarith
    nlinarith [mul_nonneg hsd hsw, mul_nonneg hd0 (by linarith : (0 : ℝ) ≤ (S.L : ℝ) ^ 2 - 9),
      mul_nonneg (mul_nonneg hsd hsw) (by positivity : (0 : ℝ) ≤ (S.L : ℝ) ^ 2),
      mul_nonneg hw0 (by positivity : (0 : ℝ) ≤ (S.L : ℝ) ^ 2)]
  calc 4 * Hh * E * √(8 * dN S v + 32 * (S.L : ℝ) ^ 2 * wN S v)
      ≤ 4 * Hh * E * (23 / 4 * S.L * (√(dN S v) + √(wN S v))) :=
        mul_le_mul_of_nonneg_left key (by positivity)
    _ = _ := by ring


omit H in
lemma sqrt_lin_le {X Y a b A B : ℝ} (hX : 0 ≤ X) (hY : 0 ≤ Y) (ha : 0 ≤ a) (hb : 0 ≤ b) (hA0 : 0 ≤ A) (hB0 : 0 ≤ B)
    (hA : a ≤ A ^ 2) (hB : b ≤ B ^ 2) : √(a * X + b * Y) ≤ A * √X + B * √Y := by
  rw [Real.sqrt_le_left (by positivity)]
  have e1 := Real.sq_sqrt hX
  have e2 := Real.sq_sqrt hY
  have h1 := Real.sqrt_nonneg X
  have h2 := Real.sqrt_nonneg Y
  nlinarith [mul_nonneg (mul_nonneg hA0 h1) (mul_nonneg hB0 h2), mul_le_mul_of_nonneg_right hA hX,
    mul_le_mul_of_nonneg_right hB hY]

/-- The exponential at `x + e_κ - e_ν` and at `x - e_ν` on the block of `y`. -/
lemma exp_shift_hyps {y : Site NF} (hy : y ∈ detB S.toDomSeq) (κ ν : Fin 4) {x : Site NF}
    (hx : x ∈ Blk S.toDomSeq (jj y) y) :
    Real.exp (-phiY S δ₁ y' (x + (unit NF κ - unit NF ν))) ≤ 4 * Real.exp (-phiY S δ₁ y' y) ∧
      Real.exp (-phiY S δ₁ y' (x + -unit NF ν)) ≤ 4 * Real.exp (-phiY S δ₁ y' y) := by
  have hRM1 := H.hRM1'
  have hL := H.L3
  have hδ := H.hδ
  have hδ0 := H.hδ0
  have hyx : S.dF y x ≤ 2 := by
    rw [S.dF_comm, ← (sc_mem_blk (S := S.toDomSeq) hy hx).2]; exact dF_bc_le S x
  have hδL : δ₁ * (2 + 2 * S.L) ≤ 1 / 2 := by
    have hL0 : (0 : ℝ) < S.L := by linarith
    have : δ₁ * (128 * S.L) ≤ 1 := by
      have := mul_le_mul_of_nonneg_right hδ (by positivity : (0 : ℝ) ≤ 128 * S.L)
      rwa [one_div, inv_mul_cancel₀ (by positivity)] at this
    nlinarith
  have hE := Real.exp_pos (-phiY S δ₁ y' y)
  constructor
  · have d1 := (dF_unit_le S hRM1 x κ).1
    have d2' := (dF_unit_le S hRM1 (x + unit NF κ) ν).2
    have t1 := S.dF_triangle y x (x + unit NF κ)
    have t2 := S.dF_triangle y (x + unit NF κ) (x + unit NF κ - unit NF ν)
    have e : x + (unit NF κ - unit NF ν) = x + unit NF κ - unit NF ν := by abel
    rw [e]
    have := H.exp_phi_le (x + unit NF κ - unit NF ν) y (D := 2 + 2 * S.L) (by linarith) hδL
    linarith
  · have d1 := (dF_unit_le S hRM1 x ν).2
    have t1 := S.dF_triangle y x (x - unit NF ν)
    rw [← sub_eq_add_neg]
    have := H.exp_phi_le (x - unit NF ν) y (D := 2 + 2 * S.L) (by linarith) hδL
    linarith

set_option maxHeartbeats 1600000 in
/-- **(vi), `‖h∇^*∇u‖₂`, `‖h∇∇^*u‖₂`, `‖h∇^*∇^*u‖₂`, in the fine model** (`g = 0`): for `h` supported in `Δ(y)`,
with `R₂ = ‖h‖_∞(100e^Le^{-φ(y)}‖e^φf‖₂ + K_{dd}^{sh}a_j^{-1}e^{-φ(y)}(‖∂(e^φu)‖₂ + ‖e^φu‖_w))` and
`R₁ = 23L‖h‖_∞e^{-φ(y)}(‖∂(e^φu)‖₂ + ‖e^φu‖_w)`, the three norms are at most `2R₂`, `3R₂ + 12R₁`, `6R₂ + 23R₁`
(`nsq_bw_le`, `nsq_fw_bw_le`, `nsq_bw_bw_le`, `l2_second_sh`, `l2_Dfw_sh`). -/
theorem l2_second_bw [NeZero N] (hg0 : ∀ k μ x, g k μ x = 0) {y : Site NF} (hy : y ∈ detB S.toDomSeq)
    {h : Site NF → ℝ} {Hh : ℝ} (hHh : 0 ≤ Hh)
    (hhs : ∀ x, x ∉ Blk S.toDomSeq (jj y) y → h x = 0) (hhb : ∀ x, |h x| ≤ Hh) :
    (√(∑ x, h x ^ 2 * ∑ κ : Fin 4, ∑ ν : Fin 4, nsq fun k => Dbw 1 (cfgX X) κ (Dfw 1 (cfgX X) ν (u k)) x) ≤
      2 * (Hh * (100 * Real.exp S.L * Real.exp (-phiY S δ₁ y' y) *
          √(∑ z, Real.exp (2 * phiY S δ₁ y' z) * nsq fun k => f k z) +
        KddSh S δ₁ Cs CN * ((S.L : ℝ) ^ jj y)⁻¹ * Real.exp (-phiY S δ₁ y' y) *
          (√(dN S (eF S (phiY S δ₁ y') u)) + √(wN S (eF S (phiY S δ₁ y') u)))))) ∧
    (√(∑ x, h x ^ 2 * ∑ κ : Fin 4, ∑ ν : Fin 4, nsq fun k => Dfw 1 (cfgX X) κ (Dbw 1 (cfgX X) ν (u k)) x) ≤
      3 * (Hh * (100 * Real.exp S.L * Real.exp (-phiY S δ₁ y' y) *
          √(∑ z, Real.exp (2 * phiY S δ₁ y' z) * nsq fun k => f k z) +
        KddSh S δ₁ Cs CN * ((S.L : ℝ) ^ jj y)⁻¹ * Real.exp (-phiY S δ₁ y' y) *
          (√(dN S (eF S (phiY S δ₁ y') u)) + √(wN S (eF S (phiY S δ₁ y') u))))) +
      12 * (23 * S.L * Hh * Real.exp (-phiY S δ₁ y' y) *
        (√(dN S (eF S (phiY S δ₁ y') u)) + √(wN S (eF S (phiY S δ₁ y') u))))) ∧
    (√(∑ x, h x ^ 2 * ∑ κ : Fin 4, ∑ ν : Fin 4, nsq fun k => Dbw 1 (cfgX X) κ (Dbw 1 (cfgX X) ν (u k)) x) ≤
      6 * (Hh * (100 * Real.exp S.L * Real.exp (-phiY S δ₁ y' y) *
          √(∑ z, Real.exp (2 * phiY S δ₁ y' z) * nsq fun k => f k z) +
        KddSh S δ₁ Cs CN * ((S.L : ℝ) ^ jj y)⁻¹ * Real.exp (-phiY S δ₁ y' y) *
          (√(dN S (eF S (phiY S δ₁ y') u)) + √(wN S (eF S (phiY S δ₁ y') u))))) +
      23 * (23 * S.L * Hh * Real.exp (-phiY S δ₁ y' y) *
        (√(dN S (eF S (phiY S δ₁ y') u)) + √(wN S (eF S (phiY S δ₁ y') u))))) := by
  have hw : ∀ x, 0 ≤ h x ^ 2 := fun x => sq_nonneg _
  set DDs : Bool → Bool → Site NF → ℝ := fun b1 b2 x => ∑ κ : Fin 4, ∑ ν : Fin 4,
    nsq fun k => Dfw 1 (cfgX X) κ (Dfw 1 (cfgX X) ν (u k)) (x + castS (Tsh b1 b2 κ ν))
  have hDDs0 : ∀ b1 b2 x, 0 ≤ DDs b1 b2 x := fun _ _ _ =>
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => nsq_nonneg _
  have hc : ∀ b1 b2 κ ν x, x + castS (n := NF) (Tsh b1 b2 κ ν) = x - stepv S b1 κ - stepv S b2 ν := fun b1 b2 κ ν x => by
    rw [castS_Tsh]; abel
  have hR2 := fun b1 b2 => H.l2_second_sh hg0 hy b1 b2 hHh hhs hhb
  set Ds1 : Site NF → ℝ := fun x => ∑ κ : Fin 4, ∑ ν : Fin 4,
    nsq fun k => Dfw 1 (cfgX X) ν (u k) (x + (unit NF κ - unit NF ν))
  set Ds2 : Site NF → ℝ := fun x => ∑ κ : Fin 4, ∑ ν : Fin 4, nsq fun k => Dfw 1 (cfgX X) ν (u k) (x + -unit NF ν)
  have hR1a := H.l2_Dfw_sh (fun κ ν => unit NF κ - unit NF ν) (fun κ ν x hx => (H.exp_shift_hyps hy κ ν hx).1)
    hHh hhs hhb
  have hR1b := H.l2_Dfw_sh (fun κ ν => -unit NF ν) (fun κ ν x hx => (H.exp_shift_hyps hy κ ν hx).2) hHh hhs hhb
  have hX0 : ∀ (P : Site NF → ℝ), (∀ x, 0 ≤ P x) → 0 ≤ ∑ x, h x ^ 2 * P x := fun P hP =>
    Finset.sum_nonneg fun x _ => mul_nonneg (hw x) (hP x)
  have hDs10 : ∀ x, 0 ≤ Ds1 x := fun _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => nsq_nonneg _
  have hDs20 : ∀ x, 0 ≤ Ds2 x := fun _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => nsq_nonneg _
  refine ⟨?_, ?_, ?_⟩
  · -- `D^*_κD_ν`
    have hpt : ∀ x, h x ^ 2 * ∑ κ : Fin 4, ∑ ν : Fin 4,
        (nsq fun k => Dbw 1 (cfgX X) κ (Dfw 1 (cfgX X) ν (u k)) x) ≤ 4 * (h x ^ 2 * DDs true false x) := by
      intro x
      rw [show 4 * (h x ^ 2 * DDs true false x) = h x ^ 2 * (4 * DDs true false x) by ring]
      refine mul_le_mul_of_nonneg_left ?_ (hw x)
      simp only [DDs, Finset.mul_sum]
      refine Finset.sum_le_sum fun κ _ => Finset.sum_le_sum fun ν _ => ?_
      rw [hc]; simp only [stepv, if_true, Bool.false_eq_true, if_false, sub_zero]
      exact H.nsq_bw_le κ (fun k => Dfw 1 (cfgX X) ν (u k)) x
    have hs : ∑ x, h x ^ 2 * ∑ κ : Fin 4, ∑ ν : Fin 4,
        (nsq fun k => Dbw 1 (cfgX X) κ (Dfw 1 (cfgX X) ν (u k)) x) ≤ 4 * ∑ x, h x ^ 2 * DDs true false x := by
      rw [Finset.mul_sum]; exact Finset.sum_le_sum fun x _ => hpt x
    refine (Real.sqrt_le_sqrt hs).trans ?_
    rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    exact mul_le_mul_of_nonneg_left (hR2 true false) (by norm_num)
  · -- `D_κD^*_ν`
    have hpt : ∀ x, h x ^ 2 * ∑ κ : Fin 4, ∑ ν : Fin 4,
        (nsq fun k => Dfw 1 (cfgX X) κ (Dbw 1 (cfgX X) ν (u k)) x) ≤
          8 * (h x ^ 2 * DDs false true x) + 128 * (h x ^ 2 * Ds1 x) := by
      intro x
      rw [show 8 * (h x ^ 2 * DDs false true x) + 128 * (h x ^ 2 * Ds1 x) =
        h x ^ 2 * (8 * DDs false true x + 128 * Ds1 x) by ring]
      refine mul_le_mul_of_nonneg_left ?_ (hw x)
      simp only [DDs, Ds1, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun κ _ => Finset.sum_le_sum fun ν _ => ?_
      rw [hc]; simp only [stepv, if_true, Bool.false_eq_true, if_false, sub_zero, neg_zero, zero_sub]
      have e : x + (unit NF κ - unit NF ν) = x + unit NF κ - unit NF ν := by abel
      rw [e]
      exact H.nsq_fw_bw_le κ ν u x
    have hs : ∑ x, h x ^ 2 * ∑ κ : Fin 4, ∑ ν : Fin 4,
        (nsq fun k => Dfw 1 (cfgX X) κ (Dbw 1 (cfgX X) ν (u k)) x) ≤
          8 * ∑ x, h x ^ 2 * DDs false true x + 128 * ∑ x, h x ^ 2 * Ds1 x := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]; exact Finset.sum_le_sum fun x _ => hpt x
    refine (Real.sqrt_le_sqrt hs).trans ?_
    refine (sqrt_lin_le (hX0 _ (hDDs0 false true)) (hX0 _ hDs10) (by norm_num) (by norm_num) (by norm_num : (0 : ℝ) ≤ 3)
      (by norm_num : (0 : ℝ) ≤ 12) (by norm_num) (by norm_num)).trans ?_
    gcongr
    exact hR2 false true
  · -- `D^*_κD^*_ν`
    have hpt : ∀ x, h x ^ 2 * ∑ κ : Fin 4, ∑ ν : Fin 4,
        (nsq fun k => Dbw 1 (cfgX X) κ (Dbw 1 (cfgX X) ν (u k)) x) ≤
          32 * (h x ^ 2 * DDs true true x) + 512 * (h x ^ 2 * Ds2 x) := by
      intro x
      rw [show 32 * (h x ^ 2 * DDs true true x) + 512 * (h x ^ 2 * Ds2 x) =
        h x ^ 2 * (32 * DDs true true x + 512 * Ds2 x) by ring]
      refine mul_le_mul_of_nonneg_left ?_ (hw x)
      simp only [DDs, Ds2, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun κ _ => Finset.sum_le_sum fun ν _ => ?_
      rw [hc]; simp only [stepv, if_true]
      rw [← sub_eq_add_neg]
      exact H.nsq_bw_bw_le κ ν u x
    have hs : ∑ x, h x ^ 2 * ∑ κ : Fin 4, ∑ ν : Fin 4,
        (nsq fun k => Dbw 1 (cfgX X) κ (Dbw 1 (cfgX X) ν (u k)) x) ≤
          32 * ∑ x, h x ^ 2 * DDs true true x + 512 * ∑ x, h x ^ 2 * Ds2 x := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]; exact Finset.sum_le_sum fun x _ => hpt x
    refine (Real.sqrt_le_sqrt hs).trans ?_
    refine (sqrt_lin_le (hX0 _ (hDDs0 true true)) (hX0 _ hDs20) (by norm_num) (by norm_num) (by norm_num : (0 : ℝ) ≤ 6)
      (by norm_num : (0 : ℝ) ≤ 23) (by norm_num) (by norm_num)).trans ?_
    gcongr
    exact hR2 true true


lemma hs_Ad_sub1 (μ : Fin 4) (x : Site NF) (Z : Mat) :
    hs (Ad (cfgX X μ x) Z - Z) ≤ 6 * α₁ * S.L * ((S.L : ℝ) ^ jj (x + unit NF μ))⁻¹ * hs Z := by
  have hα32 : α₁ ≤ 1 / 32 := by have := H.hα; have := H.L3; nlinarith
  have := hE_of_reg S H.hX H.hα0 hα32 x μ Z
  simpa only [toDomSeq_L] using this

lemma hs_Ad_inv_sub1 (μ : Fin 4) (x : Site NF) (Z : Mat) :
    hs (Ad (cfgX X μ x)⁻¹ Z - Z) ≤ 12 * α₁ * S.L * ((S.L : ℝ) ^ jj (x + unit NF μ))⁻¹ * hs Z := by
  have e : Ad (cfgX X μ x)⁻¹ Z - Z = Ad (cfgX X μ x)⁻¹ (-(Ad (cfgX X μ x) Z - Z)) := by
    rw [Ad_neg, Ad_sub, Ad_inv_Ad]; abel
  rw [e]
  refine (H.hs_Ad_cfg_inv μ x _).trans ?_
  rw [SupportCont.hs_neg]
  have := H.hs_Ad_sub1 μ x Z
  linarith

/-- **The plaquette bracket of `D_κD^*_ν`**: `|(Ad_{V(x)}Ad_{𝐔_κ(x-e_ν)} - Ad_{𝐔_κ(x)}Ad_{V(x+e_κ)})w| ≤
54α₁Lρ|w|` when `a^{-1} ≤ ρ` at `x`, `x - e_ν + e_κ`, and `x + e_κ`, each link being `1 + O(α₁La^{-1})`
(`hE_of_reg`). -/
lemma hs_bracket_le (κ ν : Fin 4) (x : Site NF) (w : Mat) {ρ : ℝ}
    (h1 : ((S.L : ℝ) ^ jj x)⁻¹ ≤ ρ) (h2 : ((S.L : ℝ) ^ jj (x - unit NF ν + unit NF κ))⁻¹ ≤ ρ)
    (h3 : ((S.L : ℝ) ^ jj (x + unit NF κ))⁻¹ ≤ ρ) :
    hs (Ad (cfgX X ν (x - unit NF ν))⁻¹ (Ad (cfgX X κ (x - unit NF ν)) w) -
      Ad (cfgX X κ x) (Ad (cfgX X ν (x + unit NF κ - unit NF ν))⁻¹ w)) ≤ 54 * α₁ * S.L * ρ * hs w := by
  have hα0 := H.hα0
  have hL := H.L3
  set p := Ad (cfgX X κ (x - unit NF ν)) w
  set q := Ad (cfgX X ν (x + unit NF κ - unit NF ν))⁻¹ w
  have e : Ad (cfgX X ν (x - unit NF ν))⁻¹ p - Ad (cfgX X κ x) q =
      ((Ad (cfgX X ν (x - unit NF ν))⁻¹ p - p) + (p - w)) - ((Ad (cfgX X κ x) q - q) + (q - w)) := by abel
  rw [e]
  have hp : hs p ≤ 2 * hs w := H.hs_Ad_cfg κ (x - unit NF ν) w
  have hq : hs q ≤ 2 * hs w := H.hs_Ad_cfg_inv ν (x + unit NF κ - unit NF ν) w
  have b1 := H.hs_Ad_inv_sub1 ν (x - unit NF ν) p
  rw [sub_add_cancel] at b1
  have b2 := H.hs_Ad_sub1 κ (x - unit NF ν) w
  have b3 := H.hs_Ad_sub1 κ x q
  have b4 := H.hs_Ad_inv_sub1 ν (x + unit NF κ - unit NF ν) w
  rw [sub_add_cancel] at b4
  have hw := hs_nonneg w
  have hαL : 0 ≤ α₁ * S.L := by positivity
  have hp0 := hs_nonneg p
  have hq0 := hs_nonneg q
  have hρ : 0 ≤ ρ := (by positivity : (0 : ℝ) ≤ ((S.L : ℝ) ^ jj x)⁻¹).trans h1
  have c1 : 12 * α₁ * S.L * ((S.L : ℝ) ^ jj x)⁻¹ * hs p ≤ 24 * α₁ * S.L * ρ * hs w := by
    calc 12 * α₁ * S.L * ((S.L : ℝ) ^ jj x)⁻¹ * hs p ≤ 12 * α₁ * S.L * ρ * (2 * hs w) := by gcongr
      _ = _ := by ring
  have c2 : 6 * α₁ * S.L * ((S.L : ℝ) ^ jj (x - unit NF ν + unit NF κ))⁻¹ * hs w ≤ 6 * α₁ * S.L * ρ * hs w := by
    gcongr
  have c3 : 6 * α₁ * S.L * ((S.L : ℝ) ^ jj (x + unit NF κ))⁻¹ * hs q ≤ 12 * α₁ * S.L * ρ * hs w := by
    calc 6 * α₁ * S.L * ((S.L : ℝ) ^ jj (x + unit NF κ))⁻¹ * hs q ≤ 6 * α₁ * S.L * ρ * (2 * hs w) := by gcongr
      _ = _ := by ring
  have c4 : 12 * α₁ * S.L * ((S.L : ℝ) ^ jj (x + unit NF κ))⁻¹ * hs w ≤ 12 * α₁ * S.L * ρ * hs w := by gcongr
  have t1 := hs_add_le (Ad (cfgX X ν (x - unit NF ν))⁻¹ p - p) (p - w)
  have t2 := hs_add_le (Ad (cfgX X κ x) q - q) (q - w)
  have t3 := hs_add_le ((Ad (cfgX X ν (x - unit NF ν))⁻¹ p - p) + (p - w)) (-((Ad (cfgX X κ x) q - q) + (q - w)))
  rw [← sub_eq_add_neg, SupportCont.hs_neg] at t3
  linarith

lemma nsq_fw_bw_le' (κ ν : Fin 4) (w : Fin m → Site NF → Mat) (x : Site NF) {ρ : ℝ}
    (h1 : ((S.L : ℝ) ^ jj x)⁻¹ ≤ ρ) (h2 : ((S.L : ℝ) ^ jj (x - unit NF ν + unit NF κ))⁻¹ ≤ ρ)
    (h3 : ((S.L : ℝ) ^ jj (x + unit NF κ))⁻¹ ≤ ρ) :
    (nsq fun k => Dfw 1 (cfgX X) κ (Dbw 1 (cfgX X) ν (w k)) x) ≤
      8 * (nsq fun k => Dfw 1 (cfgX X) κ (Dfw 1 (cfgX X) ν (w k)) (x - unit NF ν)) +
        2 * (54 * α₁ * S.L * ρ) ^ 2 * nsq fun k => Dfw 1 (cfgX X) ν (w k) (x + unit NF κ - unit NF ν) := by
  unfold nsq; rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun k _ => ?_
  show hs2 (Dfw 1 (cfgX X) κ (Dbw 1 (cfgX X) ν (w k)) x) ≤
    8 * hs2 (Dfw 1 (cfgX X) κ (Dfw 1 (cfgX X) ν (w k)) (x - unit NF ν)) +
      2 * (54 * α₁ * S.L * ρ) ^ 2 * hs2 (Dfw 1 (cfgX X) ν (w k) (x + unit NF κ - unit NF ν))
  rw [fw_bw_eq (cfgX X) κ ν (w k) x]
  set a := Dfw 1 (cfgX X) κ (Dfw 1 (cfgX X) ν (w k)) (x - unit NF ν)
  set b := Dfw 1 (cfgX X) ν (w k) (x + unit NF κ - unit NF ν)
  set p1 := Ad (cfgX X ν (x - unit NF ν))⁻¹ a
  set P := Ad (cfgX X ν (x - unit NF ν))⁻¹ (Ad (cfgX X κ (x - unit NF ν)) b) -
    Ad (cfgX X κ x) (Ad (cfgX X ν (x + unit NF κ - unit NF ν))⁻¹ b)
  have e1 : hs p1 ≤ 2 * hs a := H.hs_Ad_cfg_inv ν (x - unit NF ν) a
  have e2 : hs P ≤ 54 * α₁ * S.L * ρ * hs b := H.hs_bracket_le κ ν x b h1 h2 h3
  have hsum : hs (-p1 + P) ≤ 2 * hs a + 54 * α₁ * S.L * ρ * hs b := by
    refine (hs_add_le _ _).trans ?_
    rw [SupportCont.hs_neg]
    linarith
  rw [← hs_sq, ← hs_sq, ← hs_sq]
  have h0 := hs_nonneg (-p1 + P)
  have ha := hs_nonneg a
  have hb := hs_nonneg b
  set K := 54 * α₁ * S.L * ρ
  nlinarith [pow_le_pow_left₀ h0 hsum 2, sq_nonneg (2 * hs a - K * hs b)]

lemma nsq_bw_bw_le' (κ ν : Fin 4) (w : Fin m → Site NF → Mat) (x : Site NF) {ρ : ℝ}
    (h1 : ((S.L : ℝ) ^ jj (x - unit NF κ))⁻¹ ≤ ρ) (h2 : ((S.L : ℝ) ^ jj (x - unit NF ν))⁻¹ ≤ ρ)
    (h3 : ((S.L : ℝ) ^ jj x)⁻¹ ≤ ρ) :
    (nsq fun k => Dbw 1 (cfgX X) κ (Dbw 1 (cfgX X) ν (w k)) x) ≤
      32 * (nsq fun k => Dfw 1 (cfgX X) κ (Dfw 1 (cfgX X) ν (w k)) (x - unit NF κ - unit NF ν)) +
        8 * (54 * α₁ * S.L * ρ) ^ 2 * nsq fun k => Dfw 1 (cfgX X) ν (w k) (x - unit NF ν) := by
  have hb := H.nsq_bw_le κ (fun k => Dbw 1 (cfgX X) ν (w k)) x
  have h2' : ((S.L : ℝ) ^ jj (x - unit NF κ - unit NF ν + unit NF κ))⁻¹ ≤ ρ := by
    rw [show x - unit NF κ - unit NF ν + unit NF κ = x - unit NF ν by abel]; exact h2
  have h3' : ((S.L : ℝ) ^ jj (x - unit NF κ + unit NF κ))⁻¹ ≤ ρ := by rw [sub_add_cancel]; exact h3
  have hf := H.nsq_fw_bw_le' κ ν w (x - unit NF κ) h1 h2' h3'
  have hc : x - unit NF κ + unit NF κ - unit NF ν = x - unit NF ν := by abel
  rw [hc] at hf
  linarith


set_option maxHeartbeats 3200000 in
/-- **(vi), the second group with `∇^*` on the left, in the fine model** (`g = 0`): for `f` supported in `Δ(y')`
and `h` supported in `Δ(y)`, `‖h∇^*∇u‖₂`, `‖h∇∇^*u‖₂`, `‖h∇^*∇^*u‖₂ ≤ ‖h‖_∞K₂^{L²,b}e^{-(7/8)δ₁d(y, y')}‖f‖₂`.
The commutator term of `D_κD^*_ν` (`hs_bracket_le`) carries the factor `α₁La_j^{-1}` which, with the first
differences at the shifted sites (`l2_Dfw_sh`, of the order `a_{j'}`), gives the scale `a_j^{-1}a_{j'}`
(`scale_shift1`). -/
theorem l2_second_bw_f [NeZero N] (hg0 : ∀ k μ x, g k μ x = 0) {y : Site NF} (hy : y ∈ detB S.toDomSeq)
    (hfs' : ∀ k x, x ∉ Blk S.toDomSeq (jj y') y' → f k x = 0)
    {h : Site NF → ℝ} {Hh : ℝ} (hHh : 0 ≤ Hh)
    (hhs : ∀ x, x ∉ Blk S.toDomSeq (jj y) y → h x = 0) (hhb : ∀ x, |h x| ≤ Hh) :
    (√(∑ x, h x ^ 2 * ∑ κ : Fin 4, ∑ ν : Fin 4, nsq fun k => Dbw 1 (cfgX X) κ (Dfw 1 (cfgX X) ν (u k)) x) ≤
      Hh * (K2Lb S δ₁ Cs CN * Real.exp (-(7 / 8 * δ₁ * S.dF y y')) * √(∑ x, nsq fun k => f k x))) ∧
    (√(∑ x, h x ^ 2 * ∑ κ : Fin 4, ∑ ν : Fin 4, nsq fun k => Dfw 1 (cfgX X) κ (Dbw 1 (cfgX X) ν (u k)) x) ≤
      Hh * (K2Lb S δ₁ Cs CN * Real.exp (-(7 / 8 * δ₁ * S.dF y y')) * √(∑ x, nsq fun k => f k x))) ∧
    (√(∑ x, h x ^ 2 * ∑ κ : Fin 4, ∑ ν : Fin 4, nsq fun k => Dbw 1 (cfgX X) κ (Dbw 1 (cfgX X) ν (u k)) x) ≤
      Hh * (K2Lb S δ₁ Cs CN * Real.exp (-(7 / 8 * δ₁ * S.dF y y')) * √(∑ x, nsq fun k => f k x))) := by
  have hδ := H.hδ0
  have hL := H.L3
  have hL1 : (1 : ℝ) ≤ S.L := by linarith
  have hCs := H.hCs
  have hα0 := H.hα0
  have hα := H.hα
  have hRM1 := H.hRM1'
  set c : ℝ := (S.L : ℝ) ^ jj y
  have hc : 0 < c := by positivity
  set E := Real.exp (-phiY S δ₁ y' y)
  have hE0 : 0 < E := Real.exp_pos _
  have hEd : E = Real.exp (-(δ₁ * S.dF y y')) := rfl
  set E7 := Real.exp (-(7 / 8 * δ₁ * S.dF y y'))
  have hE7 : E ≤ E7 := by rw [hEd]; exact Real.exp_le_exp.2 (by have := S.dF_nonneg y y'; nlinarith)
  set Lf := √(∑ x, nsq fun k => f k x)
  have hLf : 0 ≤ Lf := Real.sqrt_nonneg _
  set M := √(wN S (eF S (phiY S δ₁ y') u))
  set Dd := √(dN S (eF S (phiY S δ₁ y') u))
  set Sf := √(∑ z, Real.exp (2 * phiY S δ₁ y' z) * nsq fun k => f k z)
  have hM0 : 0 ≤ M := Real.sqrt_nonneg _
  have hD0 : 0 ≤ Dd := Real.sqrt_nonneg _
  -- the source term and the weighted norms
  have hSf : Sf ≤ Real.exp (2 * δ₁) * Lf := by
    have hle : ∑ z, Real.exp (2 * phiY S δ₁ y' z) * nsq (fun k => f k z) ≤
        Real.exp (2 * δ₁) ^ 2 * ∑ z, nsq fun k => f k z := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun z _ => ?_
      by_cases hz : z ∈ Blk S.toDomSeq (jj y') y'
      · have hφ := phi_le_blk S hδ.le H.hy' hz
        refine mul_le_mul_of_nonneg_right ?_ (nsq_nonneg _)
        rw [← Real.exp_nat_mul]; push_cast
        exact Real.exp_le_exp.2 (by linarith)
      · have : (fun k => f k z) = fun _ => 0 := funext fun k => hfs' k z hz
        rw [this]; simp [nsq, hs2, ntr]
    refine (Real.sqrt_le_sqrt hle).trans (le_of_eq ?_)
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Real.exp_pos _).le]
  have hMD : Dd + M ≤ Cs * Real.exp (2 * δ₁) * ((S.L : ℝ) ^ jj y' * Lf) := by
    have h1 := H.H1 _ H.phi_lip'
    have hf := fN_le_l2 S hδ.le H.hy' hfs'
    have hg := gN_le_l2 S hδ.le H.hy' (g := g) (fun k μ x _ => hg0 k μ x)
    have hg2 : ∑ x, ∑ μ : Fin 4, (nsq fun k => g k μ x) = 0 := by
      simp only [hg0]; simp [nsq, hs2, ntr]
    rw [hg2, Real.sqrt_zero, mul_zero] at hg
    have hgN : √(gN S (phiY S δ₁ y') g) = 0 := le_antisymm hg (Real.sqrt_nonneg _)
    rw [hgN, add_zero] at h1
    calc Dd + M = M + Dd := add_comm _ _
      _ ≤ Cs * √(fN S (phiY S δ₁ y') f) := h1
      _ ≤ Cs * ((S.L : ℝ) ^ jj y' * Real.exp (2 * δ₁) * Lf) := by gcongr
      _ = _ := by ring
  have hss : c⁻¹ * (S.L : ℝ) ^ jj y' * E ≤ S.L * E7 := by rw [hEd]; exact scale_shift1 S hδ H.hRMs y y'
  have hKs : 0 ≤ KddSh S δ₁ Cs CN := by
    unfold KddSh K2b; have := H.hCN
    have : 0 ≤ CF S δ₁ := by unfold CF; have := H.c1_nonneg; positivity
    positivity
  -- `R₂` and `La_j^{-1}R₁`
  set R2 := Hh * (100 * Real.exp S.L * E * Sf + KddSh S δ₁ Cs CN * c⁻¹ * E * (Dd + M))
  set R1 := 23 * S.L * Hh * E * (Dd + M)
  have hR2 : R2 ≤ Hh * (Real.exp (2 * δ₁) * (100 * Real.exp S.L + KddSh S δ₁ Cs CN * Cs * S.L) * E7 * Lf) := by
    refine mul_le_mul_of_nonneg_left ?_ hHh
    calc 100 * Real.exp S.L * E * Sf + KddSh S δ₁ Cs CN * c⁻¹ * E * (Dd + M)
        ≤ 100 * Real.exp S.L * E7 * (Real.exp (2 * δ₁) * Lf) +
          KddSh S δ₁ Cs CN * Cs * Real.exp (2 * δ₁) * Lf * (c⁻¹ * (S.L : ℝ) ^ jj y' * E) := by
          have e : KddSh S δ₁ Cs CN * c⁻¹ * E * (Cs * Real.exp (2 * δ₁) * ((S.L : ℝ) ^ jj y' * Lf)) =
              KddSh S δ₁ Cs CN * Cs * Real.exp (2 * δ₁) * Lf * (c⁻¹ * (S.L : ℝ) ^ jj y' * E) := by ring
          rw [← e]
          gcongr
      _ ≤ 100 * Real.exp S.L * E7 * (Real.exp (2 * δ₁) * Lf) +
          KddSh S δ₁ Cs CN * Cs * Real.exp (2 * δ₁) * Lf * (S.L * E7) := by
          gcongr
      _ = _ := by ring
  have hR1 : S.L * c⁻¹ * R1 ≤ Hh * (23 * (S.L : ℝ) ^ 3 * Cs * Real.exp (2 * δ₁) * E7 * Lf) := by
    calc S.L * c⁻¹ * R1 = 23 * S.L ^ 2 * Hh * c⁻¹ * E * (Dd + M) := by simp only [R1]; ring
      _ ≤ 23 * S.L ^ 2 * Hh * c⁻¹ * E * (Cs * Real.exp (2 * δ₁) * ((S.L : ℝ) ^ jj y' * Lf)) := by gcongr
      _ = 23 * S.L ^ 2 * Hh * Cs * Real.exp (2 * δ₁) * Lf * (c⁻¹ * (S.L : ℝ) ^ jj y' * E) := by ring
      _ ≤ 23 * S.L ^ 2 * Hh * Cs * Real.exp (2 * δ₁) * Lf * (S.L * E7) := by gcongr
      _ = _ := by ring
  have hR2' : 0 ≤ Real.exp (2 * δ₁) * (100 * Real.exp S.L + KddSh S δ₁ Cs CN * Cs * S.L) := by positivity
  have hfin : ∀ (A B : ℝ), 0 ≤ A → 0 ≤ B → A ≤ 6 → B ≤ 3 →
      A * (Hh * (Real.exp (2 * δ₁) * (100 * Real.exp S.L + KddSh S δ₁ Cs CN * Cs * S.L) * E7 * Lf)) +
        B * (Hh * (23 * (S.L : ℝ) ^ 3 * Cs * Real.exp (2 * δ₁) * E7 * Lf)) ≤
      Hh * (K2Lb S δ₁ Cs CN * E7 * Lf) := by
    intro A B hA hB hA6 hB3
    have h1 : 0 ≤ Hh * (Real.exp (2 * δ₁) * (100 * Real.exp S.L + KddSh S δ₁ Cs CN * Cs * S.L) * E7 * Lf) := by
      positivity
    have h2 : 0 ≤ Hh * (23 * (S.L : ℝ) ^ 3 * Cs * Real.exp (2 * δ₁) * E7 * Lf) := by positivity
    calc A * (Hh * (Real.exp (2 * δ₁) * (100 * Real.exp S.L + KddSh S δ₁ Cs CN * Cs * S.L) * E7 * Lf)) +
          B * (Hh * (23 * (S.L : ℝ) ^ 3 * Cs * Real.exp (2 * δ₁) * E7 * Lf))
        ≤ 6 * (Hh * (Real.exp (2 * δ₁) * (100 * Real.exp S.L + KddSh S δ₁ Cs CN * Cs * S.L) * E7 * Lf)) +
          3 * (Hh * (23 * (S.L : ℝ) ^ 3 * Cs * Real.exp (2 * δ₁) * E7 * Lf)) := by gcongr
      _ = _ := by simp only [K2Lb]; ring
  -- the scales on the block
  have hpw : ∀ n : ℕ, jj y ≤ n + 2 → ((S.L : ℝ) ^ n)⁻¹ ≤ (S.L : ℝ) ^ 2 * c⁻¹ := fun n hn => by
    rw [← div_eq_mul_inv, le_div_iff₀ hc, inv_mul_le_iff₀ (by positivity), ← pow_add]
    exact pow_le_pow_right₀ hL1 (by omega)
  have hK : 54 * α₁ * S.L * ((S.L : ℝ) ^ 2 * c⁻¹) ≤ S.L * c⁻¹ := by
    have : 54 * α₁ * (S.L : ℝ) ^ 2 ≤ 1 := by nlinarith
    calc 54 * α₁ * S.L * ((S.L : ℝ) ^ 2 * c⁻¹) = (54 * α₁ * (S.L : ℝ) ^ 2) * (S.L * c⁻¹) := by ring
      _ ≤ 1 * (S.L * c⁻¹) := by gcongr
      _ = _ := one_mul _
  have hK0 : 0 ≤ 54 * α₁ * S.L * ((S.L : ℝ) ^ 2 * c⁻¹) := by positivity
  have hw : ∀ x, 0 ≤ h x ^ 2 := fun x => sq_nonneg _
  have hX0 : ∀ (P : Site NF → ℝ), (∀ x, 0 ≤ P x) → 0 ≤ ∑ x, h x ^ 2 * P x := fun P hP =>
    Finset.sum_nonneg fun x _ => mul_nonneg (hw x) (hP x)
  set DDs : Bool → Bool → Site NF → ℝ := fun b1 b2 x => ∑ κ : Fin 4, ∑ ν : Fin 4,
    nsq fun k => Dfw 1 (cfgX X) κ (Dfw 1 (cfgX X) ν (u k)) (x + castS (Tsh b1 b2 κ ν))
  have hDDs0 : ∀ b1 b2 x, 0 ≤ DDs b1 b2 x := fun _ _ _ =>
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => nsq_nonneg _
  have hc' : ∀ b1 b2 κ ν x, x + castS (n := NF) (Tsh b1 b2 κ ν) = x - stepv S b1 κ - stepv S b2 ν :=
    fun b1 b2 κ ν x => by rw [castS_Tsh]; abel
  have hR2b := fun b1 b2 => H.l2_second_sh hg0 hy b1 b2 hHh hhs hhb
  set Ds1 : Site NF → ℝ := fun x => ∑ κ : Fin 4, ∑ ν : Fin 4,
    nsq fun k => Dfw 1 (cfgX X) ν (u k) (x + (unit NF κ - unit NF ν))
  set Ds2 : Site NF → ℝ := fun x => ∑ κ : Fin 4, ∑ ν : Fin 4, nsq fun k => Dfw 1 (cfgX X) ν (u k) (x + -unit NF ν)
  have hR1a := H.l2_Dfw_sh (fun κ ν => unit NF κ - unit NF ν) (fun κ ν x hx => (H.exp_shift_hyps hy κ ν hx).1)
    hHh hhs hhb
  have hR1b := H.l2_Dfw_sh (fun κ ν => -unit NF ν) (fun κ ν x hx => (H.exp_shift_hyps hy κ ν hx).2) hHh hhs hhb
  have hDs10 : ∀ x, 0 ≤ Ds1 x := fun _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => nsq_nonneg _
  have hDs20 : ∀ x, 0 ≤ Ds2 x := fun _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => nsq_nonneg _
  have hLc0 : 0 ≤ S.L * c⁻¹ := by positivity
  refine ⟨?_, ?_, ?_⟩
  · refine ((H.l2_second_bw hg0 hy hHh hhs hhb).1.trans ?_)
    have := hfin 2 0 (by norm_num) le_rfl (by norm_num) (by norm_num)
    have h2 : 2 * R2 ≤ 2 * (Hh * (Real.exp (2 * δ₁) * (100 * Real.exp S.L + KddSh S δ₁ Cs CN * Cs * S.L) * E7 * Lf)) :=
      by gcongr
    linarith
  · -- `D_κD^*_ν`
    have hpt : ∀ x, h x ^ 2 * ∑ κ : Fin 4, ∑ ν : Fin 4,
        (nsq fun k => Dfw 1 (cfgX X) κ (Dbw 1 (cfgX X) ν (u k)) x) ≤
          8 * (h x ^ 2 * DDs false true x) + (2 * (S.L * c⁻¹) ^ 2) * (h x ^ 2 * Ds1 x) := by
      intro x
      by_cases hx : x ∈ Blk S.toDomSeq (jj y) y
      · rw [show 8 * (h x ^ 2 * DDs false true x) + (2 * (S.L * c⁻¹) ^ 2) * (h x ^ 2 * Ds1 x) =
          h x ^ 2 * (8 * DDs false true x + (2 * (S.L * c⁻¹) ^ 2) * Ds1 x) by ring]
        refine mul_le_mul_of_nonneg_left ?_ (hw x)
        simp only [DDs, Ds1, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun κ _ => Finset.sum_le_sum fun ν _ => ?_
        rw [hc']; simp only [stepv, Bool.false_eq_true, if_false, sub_zero, if_true]
        have e : x + (unit NF κ - unit NF ν) = x + unit NF κ - unit NF ν := by abel
        rw [e]
        have hsx := sc_of_mem_blk S hy hx
        have s1 := sc_le_step S hRM1 x true ν
        simp only [stepv, if_true] at s1
        have s2 := (S.sc_sub_le hRM1 (x - unit NF ν) κ).1
        have s3 := (S.sc_sub_le hRM1 x κ).1
        have hb := H.nsq_fw_bw_le' κ ν u x (hpw _ (by omega)) (hpw _ (by omega)) (hpw _ (by omega))
        refine hb.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right ?_ (nsq_nonneg _)))
        have := pow_le_pow_left₀ hK0 hK 2
        linarith
      · rw [hhs x hx]; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, mul_zero,
          add_zero, le_refl]
    have hs : ∑ x, h x ^ 2 * ∑ κ : Fin 4, ∑ ν : Fin 4,
        (nsq fun k => Dfw 1 (cfgX X) κ (Dbw 1 (cfgX X) ν (u k)) x) ≤
          8 * ∑ x, h x ^ 2 * DDs false true x + (2 * (S.L * c⁻¹) ^ 2) * ∑ x, h x ^ 2 * Ds1 x := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]; exact Finset.sum_le_sum fun x _ => hpt x
    refine (Real.sqrt_le_sqrt hs).trans ?_
    refine (sqrt_lin_le (hX0 _ (hDDs0 false true)) (hX0 _ hDs10) (by norm_num) (by positivity)
      (by norm_num : (0 : ℝ) ≤ 3) (by positivity : (0 : ℝ) ≤ 2 * (S.L * c⁻¹)) (by norm_num)
      (by nlinarith [sq_nonneg (S.L * c⁻¹)])).trans ?_
    have h1 : 3 * √(∑ x, h x ^ 2 * DDs false true x) ≤ 3 * R2 := by gcongr; exact hR2b false true
    have h2 : 2 * (S.L * c⁻¹) * √(∑ x, h x ^ 2 * Ds1 x) ≤ 2 * (S.L * c⁻¹ * R1) := by
      rw [mul_assoc]; gcongr
    have h3 := hfin 3 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have h4 : 3 * R2 ≤ 3 * (Hh * (Real.exp (2 * δ₁) * (100 * Real.exp S.L + KddSh S δ₁ Cs CN * Cs * S.L) * E7 * Lf)) :=
      by gcongr
    have h5 : 2 * (S.L * c⁻¹ * R1) ≤ 2 * (Hh * (23 * (S.L : ℝ) ^ 3 * Cs * Real.exp (2 * δ₁) * E7 * Lf)) := by gcongr
    linarith
  · -- `D^*_κD^*_ν`
    have hpt : ∀ x, h x ^ 2 * ∑ κ : Fin 4, ∑ ν : Fin 4,
        (nsq fun k => Dbw 1 (cfgX X) κ (Dbw 1 (cfgX X) ν (u k)) x) ≤
          32 * (h x ^ 2 * DDs true true x) + (8 * (S.L * c⁻¹) ^ 2) * (h x ^ 2 * Ds2 x) := by
      intro x
      by_cases hx : x ∈ Blk S.toDomSeq (jj y) y
      · rw [show 32 * (h x ^ 2 * DDs true true x) + (8 * (S.L * c⁻¹) ^ 2) * (h x ^ 2 * Ds2 x) =
          h x ^ 2 * (32 * DDs true true x + (8 * (S.L * c⁻¹) ^ 2) * Ds2 x) by ring]
        refine mul_le_mul_of_nonneg_left ?_ (hw x)
        simp only [DDs, Ds2, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun κ _ => Finset.sum_le_sum fun ν _ => ?_
        rw [hc']; simp only [stepv, if_true]
        rw [← sub_eq_add_neg]
        have hsx := sc_of_mem_blk S hy hx
        have s1 := sc_le_step S hRM1 x true κ
        have s2 := sc_le_step S hRM1 x true ν
        simp only [stepv, if_true] at s1 s2
        have hb := H.nsq_bw_bw_le' κ ν u x (hpw _ (by omega)) (hpw _ (by omega)) (hpw _ (by omega))
        refine hb.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right ?_ (nsq_nonneg _)))
        have := pow_le_pow_left₀ hK0 hK 2
        linarith
      · rw [hhs x hx]; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, mul_zero,
          add_zero, le_refl]
    have hs : ∑ x, h x ^ 2 * ∑ κ : Fin 4, ∑ ν : Fin 4,
        (nsq fun k => Dbw 1 (cfgX X) κ (Dbw 1 (cfgX X) ν (u k)) x) ≤
          32 * ∑ x, h x ^ 2 * DDs true true x + (8 * (S.L * c⁻¹) ^ 2) * ∑ x, h x ^ 2 * Ds2 x := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]; exact Finset.sum_le_sum fun x _ => hpt x
    refine (Real.sqrt_le_sqrt hs).trans ?_
    refine (sqrt_lin_le (hX0 _ (hDDs0 true true)) (hX0 _ hDs20) (by norm_num) (by positivity)
      (by norm_num : (0 : ℝ) ≤ 6) (by positivity : (0 : ℝ) ≤ 3 * (S.L * c⁻¹)) (by norm_num)
      (by nlinarith [sq_nonneg (S.L * c⁻¹)])).trans ?_
    have h1 : 6 * √(∑ x, h x ^ 2 * DDs true true x) ≤ 6 * R2 := by gcongr; exact hR2b true true
    have h2 : 3 * (S.L * c⁻¹) * √(∑ x, h x ^ 2 * Ds2 x) ≤ 3 * (S.L * c⁻¹ * R1) := by
      rw [mul_assoc]; gcongr
    have h3 := hfin 6 3 (by norm_num) (by norm_num) le_rfl le_rfl
    have h4 : 6 * R2 ≤ 6 * (Hh * (Real.exp (2 * δ₁) * (100 * Real.exp S.L + KddSh S δ₁ Cs CN * Cs * S.L) * E7 * Lf)) :=
      by gcongr
    have h5 : 3 * (S.L * c⁻¹ * R1) ≤ 3 * (Hh * (23 * (S.L : ℝ) ^ 3 * Cs * Real.exp (2 * δ₁) * E7 * Lf)) := by gcongr
    linarith

end SFBHyp

end SFBounds
end CoreLean

end
