/-
`thm:small-field`(vi), the second group, in the fine model: the `L²`-norm of the second differences of `u` on a
block, by `lem:sf-local`(iv) about the centre of the block for the scales `j ≥ 2` and by the first differences for
`j ≤ 1` (proof of `prop:sf-bounds`, "The bounds (vi) in `L²`").

* `SFLocal.SFHyp.wN_Nu_le`: `‖𝒩u‖_{2,Q₂} ≤ 25C_𝒩‖u‖_{2,Q_{8+2L}}`, from the pointwise bound of `𝒩u` on `Q₈`;
* `SFLocal.SFHyp.sf_local_iv_w`: `lem:sf-local`(iv) with this bound of `𝒩u` in the place of the hypothesis on `Q₂`;
* `lift_blk`, `sum_blk_le_QF`: the block of `y` lifts into the box `Q₁` about `y` with room for two steps;
* `SFBHyp.box_second`: the second differences on the block of `y`, `j(y) ≥ 2`, in the fine units.
-/
import CoreLean.SFVectorHolder

open Finset Matrix
open scoped Matrix.Norms.L2Operator Classical

noncomputable section

namespace CoreLean
namespace SFLocal

open LocalLaplacian InteriorSchauder

variable {N m : ℕ}

/-- `‖f‖_{2,T}` in the two notations. -/
lemma pn_two_eq_wN (ε : ℝ) (T : Finset (Fin 4 → ℤ)) (f : (Fin 4 → ℤ) → ℝ) :
    pn ε T 2 f = wN T (fun _ => ε ^ 4) f := by
  unfold pn wN
  rw [Real.sqrt_eq_rpow]
  congr 1
  refine sum_congr rfl fun n _ => ?_
  rw [Real.rpow_two]

namespace SFHyp

variable {ε : ℝ} {n₀ : Fin 4 → ℤ} {A : Fin 4 → (Fin 4 → ℤ) → Matrix (Fin N) (Fin N) ℂ} {L α₁ : ℝ}
  {D : SFData N m} {CN Fb Gb : ℝ}
variable (S : SFHyp ε n₀ A L α₁ D CN Fb Gb)
include S

/-- **`‖𝒩u‖_{2,Q₂} ≤ 25C_𝒩‖u‖_{2,Q_{8+2L}}`**, from the pointwise bound of `𝒩u` on `Q₈` and `|Q₂| ≤ 5⁴ε⁻⁴`. -/
lemma wN_Nu_le : wN (QF ε n₀ 2) (fun _ => ε ^ 4) (fun n => ‖D.Nu n‖) ≤
    25 * CN * pn ε (QF ε n₀ (8 + 2 * L)) 2 (fun n => ‖D.u n‖) := by
  have H := S.field
  set P := pn ε (QF ε n₀ (8 + 2 * L)) 2 (fun n => ‖D.u n‖)
  have hP : 0 ≤ P := pn_nonneg fun n _ => norm_nonneg _
  have hCN := S.hCN
  have hpt : ∀ n ∈ QF ε n₀ 2, ε ^ 4 * ‖D.Nu n‖ ^ 2 ≤ ε ^ 4 * (CN * P) ^ 2 := fun n hn => by
    have h := S.hN1 n (inQr_mono (by norm_num) ((mem_QF H.hε).1 hn))
    gcongr
  have hcard := card_QF_le (n₀ := n₀) H.hε (by linarith [H.hε3]) (s := 2) (by norm_num)
  unfold wN
  rw [Real.sqrt_le_left (by positivity)]
  calc ∑ n ∈ QF ε n₀ 2, ε ^ 4 * ‖D.Nu n‖ ^ 2 ≤ ∑ n ∈ QF ε n₀ 2, ε ^ 4 * (CN * P) ^ 2 := sum_le_sum hpt
    _ = (ε ^ 4 * ((QF ε n₀ 2).card : ℝ)) * (CN * P) ^ 2 := by rw [sum_const, nsmul_eq_mul]; ring
    _ ≤ (2 * 2 + 1) ^ 4 * (CN * P) ^ 2 := by gcongr
    _ = (25 * CN * P) ^ 2 := by ring

/-- **`lem:sf-local`(iv)** with the bound `wN_Nu_le` of `𝒩u` on `Q₂`: for `g = 0`,
`‖∂∂u‖_{2,Q₁} ≤ ‖f‖_{2,Q₂} + (25C_𝒩 + 2¹¹)‖u‖_{2,Q_{8+2L}} + 2¹¹‖∂u‖_{2,Q₂}`. -/
theorem sf_local_iv_w (hg0 : ∀ μ n, D.g μ n = 0) :
    Real.sqrt (∑ κ, ∑ ν, ∑ z ∈ (QF ε n₀ 1).filter (fun z => InQr ε n₀ 1 (z + e4 κ) ∧ InQr ε n₀ 1 (z + e4 ν) ∧
        InQr ε n₀ 1 (z + e4 κ + e4 ν)), ε ^ 4 * ‖dfw ε κ (dfw ε ν D.u) z‖ ^ 2) ≤
      wN (QF ε n₀ 2) (fun _ => ε ^ 4) (fun z => ‖D.f z‖) +
        (25 * CN + 2 ^ 11) * pn ε (QF ε n₀ (8 + 2 * L)) 2 (fun n => ‖D.u n‖) +
          2 ^ 11 * Real.sqrt (∑ μ, ∑ z ∈ (QF ε n₀ 2).filter (fun z => InQr ε n₀ 2 (z + e4 μ)),
            ε ^ 4 * ‖dfw ε μ D.u z‖ ^ 2) := by
  have H := S.field
  have h0 := S.center (n₀ := n₀) 0 le_rfl
  have hw : ∀ z : Fin 4 → ℤ, 0 ≤ (fun _ => ε ^ 4) z := fun _ => by positivity
  have hs := local_second (toLData ε A D) H.hε H.hε3 (r := 1) (R := 2) (by norm_num) (by norm_num) hg0
    (S.eqnL h0 (by norm_num)) (S.locNormL h0 (by norm_num)) (H.gLip_of D (S.sub8 h0 (by norm_num)))
  rw [show (1 : ℝ) + 1 = 2 by norm_num] at hs
  have hh : wN (QF ε n₀ 2) (fun _ => ε ^ 4) (fun n => ‖(toLData ε A D).h n‖) ≤
      wN (QF ε n₀ 2) (fun _ => ε ^ 4) (fun z => ‖D.f z‖) + wN (QF ε n₀ 2) (fun _ => ε ^ 4) (fun n => ‖D.Nu n‖) := by
    refine (wN_mono hw (fun n _ => norm_nonneg _) fun n _ => ?_).trans (wN_add hw _ _)
    show ‖D.f n + ∑ μ, Kb ε A μ n (D.g μ (n - e4 μ)) + D.Nu n‖ ≤ ‖D.f n‖ + ‖D.Nu n‖
    simp only [hg0, map_zero, sum_const_zero, add_zero]
    exact norm_add_le _ _
  have hsub : wN (QF ε n₀ 2) (fun _ => ε ^ 4) (fun n => ‖D.u n‖) ≤
      pn ε (QF ε n₀ (8 + 2 * L)) 2 (fun n => ‖D.u n‖) := by
    rw [pn_two_eq_wN]
    exact wN_subset (fun k hk => (mem_QF H.hε).2 (inQr_mono (by linarith [H.hL]) ((mem_QF H.hε).1 hk))) _
  have hN := S.wN_Nu_le
  have hs' : Real.sqrt (∑ κ, ∑ ν, ∑ z ∈ (QF ε n₀ 1).filter (fun z => InQr ε n₀ 1 (z + e4 κ) ∧
      InQr ε n₀ 1 (z + e4 ν) ∧ InQr ε n₀ 1 (z + e4 κ + e4 ν)), ε ^ 4 * ‖dfw ε κ (dfw ε ν D.u) z‖ ^ 2) ≤
      wN (QF ε n₀ 2) (fun _ => ε ^ 4) (fun n => ‖(toLData ε A D).h n‖) +
        2 ^ 11 * (wN (QF ε n₀ 2) (fun _ => ε ^ 4) (fun n => ‖D.u n‖) +
          Real.sqrt (∑ μ, ∑ z ∈ (QF ε n₀ 2).filter (fun z => InQr ε n₀ 2 (z + e4 μ)),
            ε ^ 4 * ‖dfw ε μ D.u z‖ ^ 2)) := hs
  refine hs'.trans ?_
  linarith

end SFHyp

end SFLocal

namespace SFBounds

open Lattices SeqDom Blocks SmallFieldBlocks SFBox SFBox.SeqDomBox SmallFieldDecay SmallFieldCoercivity
  SFLocal LocalLaplacian InteriorSchauder

variable (S : SeqDom) {N m : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
set_option hygiene false in
local notation "NF" => SequenceAverages.N0 S
set_option hygiene false in
local notation "RMS" => ((S.R * S.L ^ S.mM : ℕ) : ℝ)
set_option quotPrecheck false in
set_option hygiene false in
local notation "jj" => (S.toDomSeq).sc

/-- The second difference `∂_κ∂_νu` at the spacing `1`. -/
def d2 (κ ν : Fin 4) (u : Fin m → Site NF → Mat) : Fin m → Site NF → Mat := fun k x =>
  (u k (x + unit NF κ + unit NF ν) - u k (x + unit NF κ)) - (u k (x + unit NF ν) - u k x)

lemma abs_e4_le (κ μ : Fin 4) : |e4 κ μ| ≤ 1 := by
  by_cases h : μ = κ
  · subst h; simp
  · simp [h]

/-- **The block of `y` lifts into `Q₁` about `y` with room for two steps** (`j(y) ≥ 1`): the lift
`ψ(x) = ȳ + (x - y)` (the representatives of the least absolute values) satisfies `ψ(x) mod N₀ = x`, and
`ψ(x) + t ∈ Q₁` for `|t|_∞ ≤ 2`, since `|x - y|_∞ ≤ (a_j - 1)/2` and `a_j ≥ 3`. -/
lemma lift_blk {y x : Site NF} (hx : x ∈ Blk S.toDomSeq (jj y) y) (hj : 1 ≤ jj y) :
    castS (n := NF) (xbar y + fun ν => (x ν - y ν).valMinAbs) = x ∧
    ∀ t : Fin 4 → ℤ, (∀ μ, |t μ| ≤ 2) →
      InQr ((S.L : ℝ) ^ jj y)⁻¹ (xbar y) 1 ((xbar y + fun ν => (x ν - y ν).valMinAbs) + t) := by
  constructor
  · funext ν; simp only [castS, Pi.add_apply, Int.cast_add, ZMod.coe_valMinAbs]
    rw [show ((xbar y ν : ℤ) : ZMod NF) = y ν by simp [xbar]]; ring
  · intro t ht μ
    have hL0 : (0 : ℝ) < (S.L : ℝ) ^ jj y := by have := S.Lpos; positivity
    have hcd : ((x μ - y μ).valMinAbs.natAbs : ℤ) ≤ (half S.L (jj y) : ℤ) := by
      have := cd_le_of_mem (S := S.toDomSeq) hx μ
      simp only [toDomSeq_L] at this
      unfold cd at this; exact_mod_cast this
    have hh : 2 * half S.L (jj y) + 1 = S.L ^ jj y := two_half_add_one S.L_odd _
    have h3 : 3 ≤ S.L ^ jj y := le_trans S.three_le_L (Nat.le_self_pow (by omega) _)
    have hint : |(x μ - y μ).valMinAbs + t μ| ≤ ((S.L ^ jj y : ℕ) : ℤ) := by
      have h1 : |(x μ - y μ).valMinAbs| ≤ (half S.L (jj y) : ℤ) := by rw [Int.abs_eq_natAbs]; exact hcd
      have h2 := ht μ
      have h4 : ((half S.L (jj y) : ℕ) : ℤ) + 2 ≤ ((S.L ^ jj y : ℕ) : ℤ) := by omega
      calc |(x μ - y μ).valMinAbs + t μ| ≤ |(x μ - y μ).valMinAbs| + |t μ| := abs_add_le _ _
        _ ≤ _ := by linarith
    unfold tc
    have hoff : (((xbar y + fun ν => (x ν - y ν).valMinAbs) + t) μ - xbar y μ : ℤ) =
        (x μ - y μ).valMinAbs + t μ := by simp only [Pi.add_apply]; ring
    rw [hoff, abs_mul, abs_of_pos (inv_pos.2 hL0), inv_mul_le_iff₀ hL0, mul_one, ← Int.cast_abs]
    exact_mod_cast hint

set_option maxHeartbeats 1600000 in
/-- **The sum over the block of `y` is at most the sum over the lifts in `Q₁`** at which the second difference
`∂_κ∂_ν` is formed (`j(y) ≥ 1`). -/
lemma sum_blk_le_QF {y : Site NF} (hj : 1 ≤ jj y) (F : Site NF → ℝ) (hF : ∀ x, 0 ≤ F x) (κ ν : Fin 4) :
    ∑ x ∈ Blk S.toDomSeq (jj y) y, F x ≤
      ∑ z ∈ (QF ((S.L : ℝ) ^ jj y)⁻¹ (xbar y) 1).filter (fun z => InQr ((S.L : ℝ) ^ jj y)⁻¹ (xbar y) 1 (z + e4 κ) ∧
        InQr ((S.L : ℝ) ^ jj y)⁻¹ (xbar y) 1 (z + e4 ν) ∧
          InQr ((S.L : ℝ) ^ jj y)⁻¹ (xbar y) 1 (z + e4 κ + e4 ν)), F (castS z) := by
  set ψ : Site NF → (Fin 4 → ℤ) := fun x => xbar y + fun ν => (x ν - y ν).valMinAbs
  have hε : (0 : ℝ) < ((S.L : ℝ) ^ jj y)⁻¹ := by have := S.Lpos; positivity
  have hinj : ∀ x ∈ Blk S.toDomSeq (jj y) y, ∀ x' ∈ Blk S.toDomSeq (jj y) y, ψ x = ψ x' → x = x' :=
    fun x hx x' hx' h => by
      rw [← (lift_blk S hx hj).1, ← (lift_blk S hx' hj).1]
      exact congrArg (castS (n := NF)) h
  have hsub : (Blk S.toDomSeq (jj y) y).image ψ ⊆
      (QF ((S.L : ℝ) ^ jj y)⁻¹ (xbar y) 1).filter (fun z => InQr ((S.L : ℝ) ^ jj y)⁻¹ (xbar y) 1 (z + e4 κ) ∧
        InQr ((S.L : ℝ) ^ jj y)⁻¹ (xbar y) 1 (z + e4 ν) ∧
          InQr ((S.L : ℝ) ^ jj y)⁻¹ (xbar y) 1 (z + e4 κ + e4 ν)) := by
    intro z hz
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hz
    have hb := (lift_blk S hx hj).2
    have h0 : InQr ((S.L : ℝ) ^ jj y)⁻¹ (xbar y) 1 (ψ x) := by
      have := hb 0 (fun μ => by simp); simpa using this
    have hκ := hb (e4 κ) (fun μ => (abs_e4_le κ μ).trans (by norm_num))
    have hν := hb (e4 ν) (fun μ => (abs_e4_le ν μ).trans (by norm_num))
    have hκν := hb (e4 κ + e4 ν) (fun μ => by
      simp only [Pi.add_apply]
      exact (abs_add_le _ _).trans (by linarith [abs_e4_le κ μ, abs_e4_le ν μ]))
    rw [← add_assoc] at hκν
    exact mem_filter.2 ⟨(mem_QF hε).2 h0, hκ, hν, hκν⟩
  calc ∑ x ∈ Blk S.toDomSeq (jj y) y, F x = ∑ x ∈ Blk S.toDomSeq (jj y) y, F (castS (ψ x)) :=
        sum_congr rfl fun x hx => by rw [(lift_blk S hx hj).1]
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
/-- **The second differences on the block of `y`, `j(y) ≥ 2`** (`lem:sf-local`(iv) about `y` in the fine units,
`g = 0`): `‖∂∂u‖_{2,Δ(y)} ≤ ‖f + 𝓕u‖_{2,Q₂} + (25C_𝒩 + 2¹¹)a⁻²‖u‖_{2,Q_{8+2L}} + 2¹¹a⁻¹‖∂u‖_{2,Q₂}`. -/
theorem box_second [NeZero N] (hg0 : ∀ k μ x, g k μ x = 0) {y : Site NF} (hj : 2 ≤ jj y) :
    √(∑ κ : Fin 4, ∑ ν : Fin 4, ∑ x ∈ Blk S.toDomSeq (jj y) y, nsq (fun k => d2 S κ ν u k x)) ≤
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
      nsq (fun k => d2 S κ ν u k x)) ≤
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
    exact mul_le_mul_of_nonneg_left (sum_blk_le_QF S (by omega) _ (fun x => nsq_nonneg _) κ ν) hN0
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

end SFBHyp


/-- The multiplicity of the covering of the torus by a box `Q_ρ`, `ρ ≤ 8 + 2L`, about a site: at most `5` per
coordinate. -/
lemma mult_le_five (x : Site NF) {ρ : ℝ} (hρ : ρ ≤ 8 + 2 * S.L) :
    2 * ⌈ρ / ((S.L : ℝ) ^ jj x)⁻¹⌉₊ / NF + 1 ≤ 5 := by
  set j := jj x
  set c : ℝ := (S.L : ℝ) ^ j
  have hL3 : (3 : ℝ) ≤ S.L := by exact_mod_cast S.three_le_L
  have hc : 0 < c := by positivity
  have hNF : NF = 2 * S.L ^ (S.mT + S.k) := SequenceAverages.N0_eq S
  have hjk : j ≤ S.k := (S.toDomSeq).sc_le x
  have hceil : ⌈ρ / c⁻¹⌉₊ ≤ (8 + 2 * S.L) * S.L ^ j := by
    refine (Nat.ceil_mono (div_le_div_of_nonneg_right hρ (inv_pos.2 hc).le)).trans ?_
    rw [div_inv_eq_mul, Nat.ceil_le]; push_cast; rfl
  have hpow : S.L ^ (j + 1) ≤ S.L ^ (S.mT + S.k) :=
    Nat.pow_le_pow_right S.Lpos (by have := S.one_le_mT; omega)
  have hL3n : 3 ≤ S.L := S.three_le_L
  have hlt : 2 * ⌈ρ / c⁻¹⌉₊ < 5 * NF := by
    rw [hNF]
    have h1 : 2 * ⌈ρ / c⁻¹⌉₊ ≤ 2 * ((8 + 2 * S.L) * S.L ^ j) := by omega
    have h2 : S.L ^ (j + 1) = S.L * S.L ^ j := by ring
    have h3 : 1 ≤ S.L ^ j := Nat.one_le_pow _ _ S.Lpos
    nlinarith
  have : 2 * ⌈ρ / c⁻¹⌉₊ / NF < 5 := (Nat.div_lt_iff_lt_mul (Nat.pos_of_ne_zero (NeZero.ne _))).2 hlt
  omega

/-- **A sum over the lifts in `Q_ρ`**, `ρ ≤ 8 + 2L`, about a site is at most `5⁴` times the sum over the torus. -/
lemma sum_Q_le (x : Site NF) {ρ : ℝ} (hρ : ρ ≤ 8 + 2 * S.L) (G : Site NF → ℝ) (hG : ∀ z, 0 ≤ G z) :
    ∑ w ∈ QF ((S.L : ℝ) ^ jj x)⁻¹ (xbar x) ρ, G (castS w) ≤ 625 * ∑ z, G z := by
  have hc : (0 : ℝ) < (S.L : ℝ) ^ jj x := by have := S.Lpos; positivity
  have hs := sum_QF_le hc x G hG (ρ := ρ)
  have hm := mult_le_five S x hρ
  have hm4 : (((2 * ⌈ρ / ((S.L : ℝ) ^ jj x)⁻¹⌉₊ / NF + 1) ^ 4 : ℕ) : ℝ) ≤ 625 := by
    have : (2 * ⌈ρ / ((S.L : ℝ) ^ jj x)⁻¹⌉₊ / NF + 1) ^ 4 ≤ 5 ^ 4 := Nat.pow_le_pow_left hm 4
    exact_mod_cast this
  refine hs.trans ?_
  exact mul_le_mul hm4 (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun z _ _ => hG z)
    (sum_nonneg fun z _ => hG z) (by norm_num)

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

/-- **The plain first difference by the weighted norms**:
`|∂_μu(x)|² ≤ e^{-2φ(x)}(2|∂_μ(e^φu)(x)|² + 2a_{j(x+e_μ)}^{-2}|(e^φu)(x + e_μ)|²)`. -/
lemma eF_diff_le (μ : Fin 4) (x : Site NF) :
    nsq (fun k => u k (x + unit NF μ) - u k x) ≤ Real.exp (-phiY S δ₁ y' x) ^ 2 *
      (2 * nsq (fun k => eF S (phiY S δ₁ y') u k (x + unit NF μ) - eF S (phiY S δ₁ y') u k x) +
        2 * (((S.L : ℝ) ^ (2 * jj (x + unit NF μ)))⁻¹ *
          nsq (fun k => eF S (phiY S δ₁ y') u k (x + unit NF μ)))) := by
  have hδ := H.hδ0.le
  have hL3 := H.L3
  set ph := phiY S δ₁ y'
  set s := ph x - ph (x + unit NF μ)
  set q := ((S.L : ℝ) ^ jj (x + unit NF μ))⁻¹
  have hq0 : 0 ≤ q := by positivity
  have hsb := phi_bond_inc S hδ y' x μ
  have hδL : δ₁ * S.L ≤ 1 / 128 := by
    have := H.hδ
    calc δ₁ * S.L ≤ 1 / (128 * S.L) * S.L := mul_le_mul_of_nonneg_right this (by linarith)
      _ = 1 / 128 := by field_simp
  have hsq : |s| ≤ q / 128 := by
    have e : δ₁ * (S.L * q) = (δ₁ * S.L) * q := by ring
    have h2 : (δ₁ * S.L) * q ≤ 1 / 128 * q := mul_le_mul_of_nonneg_right hδL hq0
    have : |s| ≤ δ₁ * (S.L * q) := hsb
    linarith
  have hq1 : q ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))
  have hs1 : |s| ≤ 1 := by linarith
  have hr1 : |Real.exp s - 1| ≤ q := (Real.abs_exp_sub_one_le hs1).trans (by linarith)
  set v := eF S ph u
  have hdec : ∀ k, ((Real.exp (ph x) : ℝ) : ℂ) • (u k (x + unit NF μ) - u k x) =
      (v k (x + unit NF μ) - v k x) + (((Real.exp s - 1 : ℝ)) : ℂ) • v k (x + unit NF μ) := by
    intro k
    simp only [v, eF]
    have he : Real.exp (ph x) = Real.exp s * Real.exp (ph (x + unit NF μ)) := by
      rw [← Real.exp_add]; congr 1; simp only [s]; ring
    rw [he]; push_cast; module
  have hk : ∀ k, hs2 (((Real.exp (ph x) : ℝ) : ℂ) • (u k (x + unit NF μ) - u k x)) ≤
      2 * hs2 (v k (x + unit NF μ) - v k x) + 2 * (q ^ 2 * hs2 (v k (x + unit NF μ))) := by
    intro k
    rw [hdec k]
    have h1 := hs_add_le (v k (x + unit NF μ) - v k x) ((((Real.exp s - 1 : ℝ)) : ℂ) • v k (x + unit NF μ))
    rw [RegularAverages.hs_smul, Complex.norm_real, Real.norm_eq_abs] at h1
    have hb0 := hs_nonneg (v k (x + unit NF μ))
    have ha0 := hs_nonneg (v k (x + unit NF μ) - v k x)
    have h2 : hs ((v k (x + unit NF μ) - v k x) + (((Real.exp s - 1 : ℝ)) : ℂ) • v k (x + unit NF μ)) ≤
        hs (v k (x + unit NF μ) - v k x) + q * hs (v k (x + unit NF μ)) :=
      h1.trans (by gcongr)
    have h3 := hs_nonneg ((v k (x + unit NF μ) - v k x) + (((Real.exp s - 1 : ℝ)) : ℂ) • v k (x + unit NF μ))
    rw [← hs_sq, ← hs_sq, ← hs_sq]
    have h4 := pow_le_pow_left₀ h3 h2 2
    nlinarith [sq_nonneg (hs (v k (x + unit NF μ) - v k x) - q * hs (v k (x + unit NF μ)))]
  have hsm : (nsq fun k => ((Real.exp (ph x) : ℝ) : ℂ) • (u k (x + unit NF μ) - u k x)) =
      Real.exp (ph x) ^ 2 * nsq fun k => u k (x + unit NF μ) - u k x := by
    unfold nsq; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [RegularAverages.hs2_smul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  have hsum : (nsq fun k => ((Real.exp (ph x) : ℝ) : ℂ) • (u k (x + unit NF μ) - u k x)) ≤
      2 * nsq (fun k => v k (x + unit NF μ) - v k x) + 2 * (q ^ 2 * nsq (fun k => v k (x + unit NF μ))) := by
    unfold nsq
    calc ∑ k, hs2 (((Real.exp (ph x) : ℝ) : ℂ) • (u k (x + unit NF μ) - u k x))
        ≤ ∑ k, (2 * hs2 (v k (x + unit NF μ) - v k x) + 2 * (q ^ 2 * hs2 (v k (x + unit NF μ)))) :=
          Finset.sum_le_sum fun k _ => hk k
      _ = _ := by simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hsm] at hsum
  have hq2 : q ^ 2 = ((S.L : ℝ) ^ (2 * jj (x + unit NF μ)))⁻¹ := by
    simp only [q]; rw [inv_pow, ← pow_mul, mul_comm]
  rw [hq2] at hsum
  have hE : Real.exp (-ph x) ^ 2 * Real.exp (ph x) ^ 2 = 1 := by
    rw [← mul_pow, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_pow]
  calc nsq (fun k => u k (x + unit NF μ) - u k x)
      = Real.exp (-ph x) ^ 2 * (Real.exp (ph x) ^ 2 * nsq fun k => u k (x + unit NF μ) - u k x) := by
        rw [← mul_assoc, hE, one_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left hsum (by positivity)

set_option maxHeartbeats 1600000 in
/-- **The first differences on `Q₂` about `y`** (`j(y) ≥ 2`) by the weighted norms:
`‖∂u‖_{2,Q₂} ≤ 75e^Le^{-φ(y)}(‖∂(e^φu)‖₂ + ‖e^φu‖_w)`. -/
theorem box_du {y : Site NF} (hj : 2 ≤ jj y) :
    √(∑ μ : Fin 4, ∑ w ∈ (QF ((S.L : ℝ) ^ jj y)⁻¹ (xbar y) 2).filter
        (fun w => InQr ((S.L : ℝ) ^ jj y)⁻¹ (xbar y) 2 (w + e4 μ)),
          nsq fun k => u k (castS w + unit NF μ) - u k (castS w)) ≤
      75 * Real.exp S.L * Real.exp (-phiY S δ₁ y' y) *
        (√(dN S (eF S (phiY S δ₁ y') u)) + √(wN S (eF S (phiY S δ₁ y') u))) := by
  set c : ℝ := (S.L : ℝ) ^ jj y
  have hc : 0 < c := by have := S.Lpos; positivity
  set E := Real.exp (-phiY S δ₁ y' y)
  set v := eF S (phiY S δ₁ y') u
  have hL := H.L3
  set G : Site NF → ℝ := fun z => ∑ μ : Fin 4, (2 * nsq (fun k => v k (z + unit NF μ) - v k z) +
    2 * (((S.L : ℝ) ^ (2 * jj (z + unit NF μ)))⁻¹ * nsq (fun k => v k (z + unit NF μ))))
  have hG0 : ∀ z, 0 ≤ G z := fun z => sum_nonneg fun μ _ => by
    have := nsq_nonneg (fun k => v k (z + unit NF μ) - v k z)
    have := nsq_nonneg (fun k => v k (z + unit NF μ)); positivity
  have hpt : ∀ w ∈ QF c⁻¹ (xbar y) 2, ∑ μ : Fin 4, (nsq fun k => u k (castS w + unit NF μ) - u k (castS w)) ≤
      (Real.exp S.L * E) ^ 2 * G (castS w) := by
    intro w hw
    have hw' : InQr c⁻¹ (xbar y) (8 + 2 * S.L) w := inQr_mono (by linarith) ((mem_QF (inv_pos.2 hc)).1 hw)
    have hE := H.exp_phi_box hj hw'
    have hE2 : Real.exp (-phiY S δ₁ y' (castS w)) ^ 2 ≤ (Real.exp S.L * E) ^ 2 :=
      pow_le_pow_left₀ (Real.exp_pos _).le hE 2
    simp only [G, Finset.mul_sum]
    refine Finset.sum_le_sum fun μ _ => (H.eF_diff_le μ (castS w)).trans ?_
    have := nsq_nonneg (fun k => v k (castS w + unit NF μ) - v k (castS w))
    have := nsq_nonneg (fun k => v k (castS w + unit NF μ))
    exact mul_le_mul_of_nonneg_right hE2 (by positivity)
  have hsumG : ∑ z, G z = 2 * dN S v + 8 * wN S v := by
    have h1 : ∑ z, ∑ μ : Fin 4, 2 * nsq (fun k => v k (z + unit NF μ) - v k z) = 2 * dN S v := by
      simp only [dN, Finset.mul_sum]
    have hsh : ∀ μ : Fin 4, ∑ z, ((S.L : ℝ) ^ (2 * jj (z + unit NF μ)))⁻¹ * nsq (fun k => v k (z + unit NF μ)) =
        wN S v := fun μ => sum_shift_site S (fun z => ((S.L : ℝ) ^ (2 * jj z))⁻¹ * nsq (fun k => v k z)) (unit NF μ)
    have h2 : ∑ z, ∑ μ : Fin 4, 2 * (((S.L : ℝ) ^ (2 * jj (z + unit NF μ)))⁻¹ * nsq (fun k => v k (z + unit NF μ))) =
        8 * wN S v := by
      rw [Finset.sum_comm]
      simp only [← Finset.mul_sum, hsh, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    simp only [G, Finset.sum_add_distrib]
    rw [h1, h2]
  have hfilt : ∑ μ : Fin 4, ∑ w ∈ (QF c⁻¹ (xbar y) 2).filter (fun w => InQr c⁻¹ (xbar y) 2 (w + e4 μ)),
      (nsq fun k => u k (castS w + unit NF μ) - u k (castS w)) ≤
      ∑ w ∈ QF c⁻¹ (xbar y) 2, ∑ μ : Fin 4, (nsq fun k => u k (castS w + unit NF μ) - u k (castS w)) := by
    rw [Finset.sum_comm]
    exact Finset.sum_le_sum fun μ _ =>
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun w _ _ => nsq_nonneg _
  have htot : ∑ μ : Fin 4, ∑ w ∈ (QF c⁻¹ (xbar y) 2).filter (fun w => InQr c⁻¹ (xbar y) 2 (w + e4 μ)),
      (nsq fun k => u k (castS w + unit NF μ) - u k (castS w)) ≤
      (Real.exp S.L * E) ^ 2 * (625 * (2 * dN S v + 8 * wN S v)) := by
    calc _ ≤ _ := hfilt
      _ ≤ ∑ w ∈ QF c⁻¹ (xbar y) 2, (Real.exp S.L * E) ^ 2 * G (castS w) := Finset.sum_le_sum hpt
      _ = (Real.exp S.L * E) ^ 2 * ∑ w ∈ QF c⁻¹ (xbar y) 2, G (castS w) := by rw [Finset.mul_sum]
      _ ≤ (Real.exp S.L * E) ^ 2 * (625 * ∑ z, G z) :=
          mul_le_mul_of_nonneg_left (sum_Q_le S y (by linarith) G hG0) (by positivity)
      _ = _ := by rw [hsumG]
  have hd0 : 0 ≤ dN S v := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => nsq_nonneg _
  have hw0 : 0 ≤ wN S v := wN_nonneg S v
  refine (Real.sqrt_le_sqrt htot).trans ?_
  rw [Real.sqrt_le_left (by positivity)]
  have e1 := Real.sq_sqrt hd0
  have e2 := Real.sq_sqrt hw0
  have hsd := Real.sqrt_nonneg (dN S v)
  have hsw := Real.sqrt_nonneg (wN S v)
  have hEL : 0 ≤ Real.exp S.L * E := by positivity
  have key : 625 * (2 * dN S v + 8 * wN S v) ≤ (75 * (√(dN S v) + √(wN S v))) ^ 2 := by
    nlinarith [e1, e2, mul_nonneg hsd hsw]
  calc (Real.exp S.L * E) ^ 2 * (625 * (2 * dN S v + 8 * wN S v))
      ≤ (Real.exp S.L * E) ^ 2 * (75 * (√(dN S v) + √(wN S v))) ^ 2 := by gcongr
    _ = _ := by ring

end SFBHyp


/-- The number `K_{2b}` of the second differences on a block. -/
def K2b (S : SeqDom) (δ₁ Cs CN : ℝ) : ℝ :=
  50 * Cs * CF S δ₁ * (S.L : ℝ) ^ 3 * Real.exp S.L + (25 * CN + 2 ^ 11) * (25 * S.L * Real.exp S.L) +
    2 ^ 11 * (75 * Real.exp S.L)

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
/-- **The data `f + 𝓕u` on `Q₂` about `y`** (`j(y) ≥ 2`): `‖f + 𝓕u‖_{2,Q₂} ≤ 2(25e^Le^{-φ(y)}‖e^φf‖₂ +
25C_*C_𝓕L³e^La_j^{-1}e^{-φ(y)}‖e^φu‖_w)`, by `eq:sf-far-term` and `|Q₂| ≤ 5⁴a_j⁴`. -/
theorem box_f [NeZero N] {y : Site NF} (hj : 2 ≤ jj y) :
    √(∑ w ∈ QF ((S.L : ℝ) ^ jj y)⁻¹ (xbar y) 2, nsq fun k => f k (castS w) + Fu k (castS w)) ≤
      2 * (25 * Real.exp S.L * Real.exp (-phiY S δ₁ y' y) *
          √(∑ z, Real.exp (2 * phiY S δ₁ y' z) * nsq fun k => f k z) +
        25 * Cs * CF S δ₁ * (S.L : ℝ) ^ 3 * Real.exp S.L * ((S.L : ℝ) ^ jj y)⁻¹ * Real.exp (-phiY S δ₁ y' y) *
          √(wN S (eF S (phiY S δ₁ y') u))) := by
  set c : ℝ := (S.L : ℝ) ^ jj y with hc_def
  have hL := H.L3
  have hc : 0 < c := by positivity
  set E := Real.exp (-phiY S δ₁ y' y)
  set M := √(wN S (eF S (phiY S δ₁ y') u))
  have hM : 0 ≤ M := Real.sqrt_nonneg _
  have hCs := H.hCs
  have hCF : 0 ≤ CF S δ₁ := by unfold CF; have := H.c1_nonneg; positivity
  set Q := QF c⁻¹ (xbar y) 2
  have hbox : ∀ w ∈ Q, InQr c⁻¹ (xbar y) (8 + 2 * S.L) w := fun w hw =>
    inQr_mono (by linarith) ((mem_QF (inv_pos.2 hc)).1 hw)
  -- the splitting
  have hsplit : ∀ w, (nsq fun k => f k (castS w) + Fu k (castS w)) ≤
      2 * nsq (fun k => f k (castS w)) + 2 * nsq (fun k => Fu k (castS w)) := fun w => by
    have h := nsq_add_le (fun k => f k (castS w)) (fun k => Fu k (castS w))
    have ha := Real.sq_sqrt (nsq_nonneg fun k => f k (castS w))
    have hb := Real.sq_sqrt (nsq_nonneg fun k => Fu k (castS w))
    have hab := Real.sq_sqrt (nsq_nonneg fun k => f k (castS w) + Fu k (castS w))
    have h0 := Real.sqrt_nonneg (nsq fun k => f k (castS w) + Fu k (castS w))
    have h4 := pow_le_pow_left₀ h0 h 2
    nlinarith [sq_nonneg (√(nsq fun k => f k (castS w)) - √(nsq fun k => Fu k (castS w))),
      Real.sqrt_nonneg (nsq fun k => f k (castS w)), Real.sqrt_nonneg (nsq fun k => Fu k (castS w))]
  -- the source
  have hfQ : ∑ w ∈ Q, nsq (fun k => f k (castS w)) ≤
      (Real.exp S.L * E) ^ 2 * (625 * ∑ z, Real.exp (2 * phiY S δ₁ y' z) * nsq fun k => f k z) := by
    have hpt : ∀ w ∈ Q, nsq (fun k => f k (castS w)) ≤
        (Real.exp S.L * E) ^ 2 * (Real.exp (2 * phiY S δ₁ y' (castS w)) * nsq fun k => f k (castS w)) := by
      intro w hw
      have hE := H.exp_phi_box hj (hbox w hw)
      have h0 := nsq_nonneg fun k => f k (castS w)
      have e : Real.exp (-phiY S δ₁ y' (castS w)) ^ 2 * Real.exp (2 * phiY S δ₁ y' (castS w)) = 1 := by
        rw [← Real.exp_nat_mul, ← Real.exp_add]
        rw [show ((2 : ℕ) : ℝ) * -phiY S δ₁ y' (castS w) + 2 * phiY S δ₁ y' (castS w) = 0 by push_cast; ring,
          Real.exp_zero]
      calc nsq (fun k => f k (castS w))
          = Real.exp (-phiY S δ₁ y' (castS w)) ^ 2 *
            (Real.exp (2 * phiY S δ₁ y' (castS w)) * nsq fun k => f k (castS w)) := by
            rw [← mul_assoc, e, one_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Real.exp_pos _).le hE 2) (by positivity)
    calc ∑ w ∈ Q, nsq (fun k => f k (castS w))
        ≤ ∑ w ∈ Q, (Real.exp S.L * E) ^ 2 *
          (Real.exp (2 * phiY S δ₁ y' (castS w)) * nsq fun k => f k (castS w)) := Finset.sum_le_sum hpt
      _ = (Real.exp S.L * E) ^ 2 * ∑ w ∈ Q,
          (Real.exp (2 * phiY S δ₁ y' (castS w)) * nsq fun k => f k (castS w)) := by rw [Finset.mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left (sum_Q_le S y (by linarith)
          (fun z => Real.exp (2 * phiY S δ₁ y' z) * nsq fun k => f k z)
          (fun z => mul_nonneg (Real.exp_pos _).le (nsq_nonneg _))) (by positivity)
  -- the far term
  set qF := Cs * CF S δ₁ * (S.L : ℝ) ^ 3 * c⁻¹ ^ 3 * (Real.exp S.L * E) * M
  have hqF : 0 ≤ qF := by positivity
  have hFpt : ∀ w ∈ Q, √(nsq fun k => Fu k (castS w)) ≤ qF := by
    intro w hw
    have h1 := H.hFu (castS w)
    have h2 : ∑ x', ((S.L : ℝ) ^ (4 * jj x'))⁻¹ * Real.exp (-(2 * δ₁ * S.dF (castS w) x')) *
        Real.sqrt (nsq fun k => u k x') ≤
        CF S δ₁ * ((S.L : ℝ) ^ jj (castS w))⁻¹ * Real.exp (-phiY S δ₁ y' (castS w)) * M :=
      far_sum S H.hδ0 H.hRM1 H.hRMs H.phi_lip' u (castS w)
    have hsc := H.sc_box_ge (by linarith) (hbox w hw)
    have hE := H.exp_phi_box hj (hbox w hw)
    have hp : ((S.L : ℝ) ^ jj (castS w))⁻¹ ≤ S.L * c⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ hc, inv_mul_le_iff₀ (by positivity), ← pow_succ]
      exact pow_le_pow_right₀ (by linarith) (by omega)
    have hp2 : ((S.L : ℝ) ^ (2 * jj (castS w)))⁻¹ ≤ (S.L * c⁻¹) ^ 2 := by
      rw [show ((S.L : ℝ) ^ (2 * jj (castS w)))⁻¹ = ((S.L : ℝ) ^ jj (castS w))⁻¹ ^ 2 by
        rw [inv_pow, ← pow_mul, mul_comm]]
      exact pow_le_pow_left₀ (by positivity) hp 2
    have hsum0 : 0 ≤ ∑ x', ((S.L : ℝ) ^ (4 * jj x'))⁻¹ * Real.exp (-(2 * δ₁ * S.dF (castS w) x')) *
        Real.sqrt (nsq fun k => u k x') := Finset.sum_nonneg fun _ _ => by positivity
    refine h1.trans ?_
    calc Cs * ((S.L : ℝ) ^ (2 * jj (castS w)))⁻¹ * ∑ x', ((S.L : ℝ) ^ (4 * jj x'))⁻¹ *
          Real.exp (-(2 * δ₁ * S.dF (castS w) x')) * Real.sqrt (nsq fun k => u k x')
        ≤ Cs * (S.L * c⁻¹) ^ 2 * (CF S δ₁ * ((S.L : ℝ) ^ jj (castS w))⁻¹ *
          Real.exp (-phiY S δ₁ y' (castS w)) * M) := by gcongr
      _ ≤ Cs * (S.L * c⁻¹) ^ 2 * (CF S δ₁ * (S.L * c⁻¹) * (Real.exp S.L * E) * M) := by gcongr
      _ = qF := by simp only [qF]; ring
  have hFQ : ∑ w ∈ Q, nsq (fun k => Fu k (castS w)) ≤ 625 * c ^ 4 * qF ^ 2 := by
    have hcard := card_QF_le (n₀ := xbar y) (inv_pos.2 hc)
      (inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))) (s := 2) (by norm_num)
    have hpt : ∀ w ∈ Q, nsq (fun k => Fu k (castS w)) ≤ qF ^ 2 := fun w hw => by
      rw [← Real.sq_sqrt (nsq_nonneg (fun k => Fu k (castS w)))]
      exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (hFpt w hw) 2
    have hQc : (Q.card : ℝ) ≤ 625 * c ^ 4 := by
      have e : c ^ 4 * c⁻¹ ^ 4 = 1 := by field_simp
      have h5 : c ^ 4 * (c⁻¹ ^ 4 * (Q.card : ℝ)) ≤ c ^ 4 * (2 * 2 + 1) ^ 4 :=
        mul_le_mul_of_nonneg_left hcard (by positivity)
      rw [← mul_assoc, e, one_mul] at h5
      linarith
    calc ∑ w ∈ Q, nsq (fun k => Fu k (castS w)) ≤ ∑ w ∈ Q, qF ^ 2 := Finset.sum_le_sum hpt
      _ = (Q.card : ℝ) * qF ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 625 * c ^ 4 * qF ^ 2 := by gcongr
  -- the assembly
  set Xf := ∑ w ∈ Q, nsq (fun k => f k (castS w))
  set Yf := ∑ w ∈ Q, nsq (fun k => Fu k (castS w))
  set Sf := ∑ z, Real.exp (2 * phiY S δ₁ y' z) * nsq fun k => f k z
  have hX0 : 0 ≤ Xf := Finset.sum_nonneg fun _ _ => nsq_nonneg _
  have hY0 : 0 ≤ Yf := Finset.sum_nonneg fun _ _ => nsq_nonneg _
  have hS0 : 0 ≤ Sf := Finset.sum_nonneg fun _ _ => mul_nonneg (Real.exp_pos _).le (nsq_nonneg _)
  have h1 : ∑ w ∈ Q, (nsq fun k => f k (castS w) + Fu k (castS w)) ≤ 2 * Xf + 2 * Yf := by
    calc _ ≤ ∑ w ∈ Q, (2 * nsq (fun k => f k (castS w)) + 2 * nsq (fun k => Fu k (castS w))) :=
          Finset.sum_le_sum fun w _ => hsplit w
      _ = 2 * Xf + 2 * Yf := by simp only [Finset.sum_add_distrib, ← Finset.mul_sum]; rfl
  have h2 : √(2 * Xf + 2 * Yf) ≤ 2 * (√Xf + √Yf) := by
    rw [Real.sqrt_le_left (by positivity)]
    have e1 := Real.sq_sqrt hX0
    have e2 := Real.sq_sqrt hY0
    nlinarith [mul_nonneg (Real.sqrt_nonneg Xf) (Real.sqrt_nonneg Yf)]
  have h3 : √Xf ≤ 25 * Real.exp S.L * E * √Sf := by
    refine (Real.sqrt_le_sqrt hfQ).trans (le_of_eq ?_)
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity), Real.sqrt_mul (by norm_num),
      show (625 : ℝ) = 25 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    ring
  have h4 : √Yf ≤ 25 * Cs * CF S δ₁ * (S.L : ℝ) ^ 3 * Real.exp S.L * c⁻¹ * E * M := by
    refine (Real.sqrt_le_sqrt hFQ).trans (le_of_eq ?_)
    rw [show 625 * c ^ 4 * qF ^ 2 = (25 * c ^ 2 * qF) ^ 2 by ring, Real.sqrt_sq (by positivity)]
    simp only [qF]
    field_simp
  calc √(∑ w ∈ Q, nsq fun k => f k (castS w) + Fu k (castS w)) ≤ √(2 * Xf + 2 * Yf) := Real.sqrt_le_sqrt h1
    _ ≤ 2 * (√Xf + √Yf) := h2
    _ ≤ _ := by gcongr

set_option maxHeartbeats 1600000 in
/-- **The second differences on the block of `y`, `j(y) ≥ 2`, by the weighted norms** (`g = 0`):
`‖∂∂u‖_{2,Δ(y)} ≤ 50e^Le^{-φ(y)}‖e^φf‖₂ + K_{2b}a_j^{-1}e^{-φ(y)}(‖∂(e^φu)‖₂ + ‖e^φu‖_w)`. -/
theorem box_second_w [NeZero N] (hg0 : ∀ k μ x, g k μ x = 0) {y : Site NF} (hj : 2 ≤ jj y) :
    √(∑ κ : Fin 4, ∑ ν : Fin 4, ∑ x ∈ Blk S.toDomSeq (jj y) y, nsq (fun k => d2 S κ ν u k x)) ≤
      50 * Real.exp S.L * Real.exp (-phiY S δ₁ y' y) *
          √(∑ z, Real.exp (2 * phiY S δ₁ y' z) * nsq fun k => f k z) +
        K2b S δ₁ Cs CN * ((S.L : ℝ) ^ jj y)⁻¹ * Real.exp (-phiY S δ₁ y' y) *
          (√(dN S (eF S (phiY S δ₁ y') u)) + √(wN S (eF S (phiY S δ₁ y') u))) := by
  have h0 := H.box_second hg0 hj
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

end SFBHyp


/-- `|a - b|² ≤ 2|a|² + 2|b|²`. -/
lemma nsq_sub_le2 (a b : Fin m → Mat) : nsq (fun k => a k - b k) ≤ 2 * nsq a + 2 * nsq b := by
  unfold nsq
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun k _ => ?_
  have h := hs_add_le (a k) ((-1 : ℂ) • b k)
  rw [RegularAverages.hs_smul, norm_neg, norm_one, one_mul, neg_one_smul, ← sub_eq_add_neg] at h
  rw [← hs_sq, ← hs_sq, ← hs_sq]
  have h0 := hs_nonneg (a k - b k)
  have h4 := pow_le_pow_left₀ h0 h 2
  nlinarith [sq_nonneg (hs (a k) - hs (b k))]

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

/-- `e^{-φ(x)} ≤ 2e^{-φ(y)}` on the block of `y`. -/
lemma exp_blk {y x : Site NF} (hy : y ∈ detB S.toDomSeq) (hx : x ∈ Blk S.toDomSeq (jj y) y) :
    Real.exp (-phiY S δ₁ y' x) ≤ 2 * Real.exp (-phiY S δ₁ y' y) := by
  have h := phi_ge_blk S H.hδ0.le hy hx (y' := y')
  have hy0 : phiY S δ₁ y' y = δ₁ * S.dF y y' := rfl
  have hL := H.L3
  have hδ := H.hδ
  have hδ0 := H.hδ0
  have hδs : 2 * δ₁ ≤ 1 / 2 := by
    have : 1 / (128 * (S.L : ℝ)) ≤ 1 / 4 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    linarith
  have h2 : Real.exp (2 * δ₁) ≤ 2 := by
    have := Real.abs_exp_sub_one_le (x := 2 * δ₁) (by rw [abs_of_pos (by positivity)]; linarith)
    rw [abs_of_pos (by positivity : (0 : ℝ) < 2 * δ₁)] at this
    linarith [(abs_le.1 this).2]
  calc Real.exp (-phiY S δ₁ y' x) ≤ Real.exp (2 * δ₁ + -phiY S δ₁ y' y) := Real.exp_le_exp.2 (by linarith)
    _ = Real.exp (2 * δ₁) * Real.exp (-phiY S δ₁ y' y) := Real.exp_add _ _
    _ ≤ 2 * Real.exp (-phiY S δ₁ y' y) := by gcongr

/-- `|∂_μu(z)| ≤ 2e^{-φ(z)}(|∂_μ(e^φu)(z)| + a_{j(z+e_μ)}^{-1}|(e^φu)(z + e_μ)|)`. -/
lemma sqrt_diff_le (μ : Fin 4) (z : Site NF) :
    √(nsq fun k => u k (z + unit NF μ) - u k z) ≤ 2 * Real.exp (-phiY S δ₁ y' z) *
      (√(nsq fun k => eF S (phiY S δ₁ y') u k (z + unit NF μ) - eF S (phiY S δ₁ y') u k z) +
        √(((S.L : ℝ) ^ (2 * jj (z + unit NF μ)))⁻¹ * nsq fun k => eF S (phiY S δ₁ y') u k (z + unit NF μ))) := by
  have h := H.eF_diff_le μ z
  set a := nsq fun k => eF S (phiY S δ₁ y') u k (z + unit NF μ) - eF S (phiY S δ₁ y') u k z
  set b := ((S.L : ℝ) ^ (2 * jj (z + unit NF μ)))⁻¹ * nsq fun k => eF S (phiY S δ₁ y') u k (z + unit NF μ)
  have ha : 0 ≤ a := nsq_nonneg _
  have hb : 0 ≤ b := mul_nonneg (by positivity) (nsq_nonneg _)
  rw [Real.sqrt_le_left (by positivity)]
  refine h.trans ?_
  have e1 := Real.sq_sqrt ha
  have e2 := Real.sq_sqrt hb
  have hE := (Real.exp_pos (-phiY S δ₁ y' z)).le
  have key : 2 * a + 2 * b ≤ (2 * (√a + √b)) ^ 2 := by
    nlinarith [mul_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b)]
  calc Real.exp (-phiY S δ₁ y' z) ^ 2 * (2 * a + 2 * b) ≤ Real.exp (-phiY S δ₁ y' z) ^ 2 * (2 * (√a + √b)) ^ 2 := by
        gcongr
    _ = _ := by ring

/-- `|D_{𝐔,μ}u(z)| ≤ e^{-φ(z)}(|∂_μ(e^φu)(z)| + La_{j(z+e_μ)}^{-1}|(e^φu)(z + e_μ)|)`. -/
lemma sqrt_Dfw_le [NeZero N] (μ : Fin 4) (z : Site NF) :
    √(nsq fun k => Dfw 1 (cfgX X) μ (u k) z) ≤ Real.exp (-phiY S δ₁ y' z) *
      (√(nsq fun k => eF S (phiY S δ₁ y') u k (z + unit NF μ) - eF S (phiY S δ₁ y') u k z) +
        S.L * √(((S.L : ℝ) ^ (2 * jj (z + unit NF μ)))⁻¹ * nsq fun k => eF S (phiY S δ₁ y') u k (z + unit NF μ))) := by
  have h := H.eF_Dfw_le μ z
  have hsm : √(nsq fun k => ((Real.exp (phiY S δ₁ y' z) : ℝ) : ℂ) • Dfw 1 (cfgX X) μ (u k) z) =
      Real.exp (phiY S δ₁ y' z) * √(nsq fun k => Dfw 1 (cfgX X) μ (u k) z) := by
    have hsq : (nsq fun k => ((Real.exp (phiY S δ₁ y' z) : ℝ) : ℂ) • Dfw 1 (cfgX X) μ (u k) z) =
        Real.exp (phiY S δ₁ y' z) ^ 2 * nsq fun k => Dfw 1 (cfgX X) μ (u k) z := by
      unfold nsq; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [RegularAverages.hs2_smul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    rw [hsq, Real.sqrt_mul (by positivity), Real.sqrt_sq (Real.exp_pos _).le]
  have hB : ((S.L : ℝ) ^ jj (z + unit NF μ))⁻¹ * √(nsq fun k => eF S (phiY S δ₁ y') u k (z + unit NF μ)) =
      √(((S.L : ℝ) ^ (2 * jj (z + unit NF μ)))⁻¹ * nsq fun k => eF S (phiY S δ₁ y') u k (z + unit NF μ)) := by
    rw [Real.sqrt_mul (by positivity), show ((S.L : ℝ) ^ (2 * jj (z + unit NF μ)))⁻¹ =
      (((S.L : ℝ) ^ jj (z + unit NF μ))⁻¹) ^ 2 by rw [inv_pow, ← pow_mul, mul_comm], Real.sqrt_sq (by positivity)]
  rw [hsm] at h
  have hE : Real.exp (-phiY S δ₁ y' z) * Real.exp (phiY S δ₁ y' z) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  calc √(nsq fun k => Dfw 1 (cfgX X) μ (u k) z)
      = Real.exp (-phiY S δ₁ y' z) * (Real.exp (phiY S δ₁ y' z) * √(nsq fun k => Dfw 1 (cfgX X) μ (u k) z)) := by
        rw [← mul_assoc, hE, one_mul]
    _ ≤ Real.exp (-phiY S δ₁ y' z) * (√(nsq fun k => eF S (phiY S δ₁ y') u k (z + unit NF μ) -
          eF S (phiY S δ₁ y') u k z) + S.L * ((S.L : ℝ) ^ jj (z + unit NF μ))⁻¹ *
          √(nsq fun k => eF S (phiY S δ₁ y') u k (z + unit NF μ))) :=
        mul_le_mul_of_nonneg_left h (Real.exp_pos _).le
    _ = _ := by rw [mul_assoc (S.L : ℝ), hB]

/-- `|u(z)| = e^{-φ(z)}a_{j(z)}(a_{j(z)}^{-2}|(e^φu)(z)|²)^{1/2}`. -/
lemma sqrt_val_eq (z : Site NF) :
    √(nsq fun k => u k z) = Real.exp (-phiY S δ₁ y' z) * (S.L : ℝ) ^ jj z *
      √(((S.L : ℝ) ^ (2 * jj z))⁻¹ * nsq fun k => eF S (phiY S δ₁ y') u k z) := by
  have hL : (0 : ℝ) < S.L := by exact_mod_cast S.Lpos
  rw [nsq_eF, Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
    show ((S.L : ℝ) ^ (2 * jj z))⁻¹ = (((S.L : ℝ) ^ jj z)⁻¹) ^ 2 by rw [inv_pow, ← pow_mul, mul_comm],
    Real.sqrt_sq (by positivity), show Real.exp (2 * phiY S δ₁ y' z) = Real.exp (phiY S δ₁ y' z) ^ 2 by
      rw [← Real.exp_nat_mul]; push_cast; ring_nf, Real.sqrt_sq (Real.exp_pos _).le]
  have hE : Real.exp (-phiY S δ₁ y' z) * Real.exp (phiY S δ₁ y' z) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  field_simp
  rw [mul_assoc, hE, mul_one]

end SFBHyp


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
/-- **The second differences on the block of `y`, `j(y) ≤ 1`**: each is a difference of two first differences
at sites within two steps of the block, so `‖∂∂u‖_{2,Δ(y)} ≤ 48La_j^{-1}e^{-φ(y)}(‖∂(e^φu)‖₂ + ‖e^φu‖_w)`. -/
theorem blk_second_low {y : Site NF} (hy : y ∈ detB S.toDomSeq) (hj : jj y ≤ 1) :
    √(∑ κ : Fin 4, ∑ ν : Fin 4, ∑ x ∈ Blk S.toDomSeq (jj y) y, nsq (fun k => d2 S κ ν u k x)) ≤
      48 * S.L * ((S.L : ℝ) ^ jj y)⁻¹ * Real.exp (-phiY S δ₁ y' y) *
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
  -- the first differences at a site with `e^{-φ} ≤ KE`
  have hdiff : ∀ (z : Site NF) (K : ℝ) (μ : Fin 4), 0 ≤ K → Real.exp (-phiY S δ₁ y' z) ≤ K * E →
      nsq (fun k => u k (z + unit NF μ) - u k z) ≤ (K * E) ^ 2 * (2 * A μ z + 2 * B (z + unit NF μ)) := by
    intro z K μ hK hz
    refine (H.eF_diff_le μ z).trans ?_
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Real.exp_pos _).le hz 2)
      (by have := hA0 μ z; have := hB0 (z + unit NF μ); positivity)
  -- the pointwise bound
  have hpt : ∀ κ ν, ∀ x ∈ Blk S.toDomSeq (jj y) y, nsq (fun k => d2 S κ ν u k x) ≤
      64 * E ^ 2 * (A ν (x + unit NF κ) + B (x + unit NF κ + unit NF ν) + A ν x + B (x + unit NF ν)) := by
    intro κ ν x hx
    have hx0 := H.exp_blk hy hx
    have hx1 : Real.exp (-phiY S δ₁ y' (x + unit NF κ)) ≤ 4 * E := by
      have := H.exp_phi_unit x κ; linarith
    have h1 := hdiff (x + unit NF κ) 4 ν (by norm_num) hx1
    have h2 := hdiff x 2 ν (by norm_num) hx0
    have hs := nsq_sub_le2 (fun k => u k (x + unit NF κ + unit NF ν) - u k (x + unit NF κ))
      (fun k => u k (x + unit NF ν) - u k x)
    have e : (fun k => d2 S κ ν u k x) = fun k => (u k (x + unit NF κ + unit NF ν) - u k (x + unit NF κ)) -
        (u k (x + unit NF ν) - u k x) := rfl
    rw [e]
    have := hA0 ν (x + unit NF κ); have := hB0 (x + unit NF κ + unit NF ν); have := hA0 ν x
    have := hB0 (x + unit NF ν)
    nlinarith
  -- the sums
  have hshiftA : ∀ (μ : Fin 4) (c' : Site NF), ∑ x, A μ (x + c') = ∑ x, A μ x := fun μ c' =>
    sum_shift_site S (A μ) c'
  have hshiftB : ∀ c' : Site NF, ∑ x, B (x + c') = wN S v := fun c' => sum_shift_site S B c'
  have hdA : ∑ μ : Fin 4, ∑ x, A μ x = dN S v := by simp only [A, dN]; rw [Finset.sum_comm]
  have hsum : ∑ κ : Fin 4, ∑ ν : Fin 4, ∑ x ∈ Blk S.toDomSeq (jj y) y, nsq (fun k => d2 S κ ν u k x) ≤
      64 * E ^ 2 * (8 * dN S v + 32 * wN S v) := by
    calc _ ≤ ∑ κ : Fin 4, ∑ ν : Fin 4, ∑ x, 64 * E ^ 2 *
          (A ν (x + unit NF κ) + B (x + unit NF κ + unit NF ν) + A ν x + B (x + unit NF ν)) := by
          refine Finset.sum_le_sum fun κ _ => Finset.sum_le_sum fun ν _ => ?_
          refine (Finset.sum_le_sum (hpt κ ν)).trans ?_
          exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun x _ _ => by
            have := hA0 ν (x + unit NF κ); have := hB0 (x + unit NF κ + unit NF ν); have := hA0 ν x
            have := hB0 (x + unit NF ν); positivity
      _ = 64 * E ^ 2 * (8 * dN S v + 32 * wN S v) := by
          simp only [← Finset.mul_sum, Finset.sum_add_distrib]
          have e1 : ∀ κ ν : Fin 4, ∑ x, B (x + unit NF κ + unit NF ν) = wN S v := fun κ ν => by
            simp only [add_assoc]; exact hshiftB _
          simp only [hshiftA, hshiftB, e1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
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
  have key : 64 * (8 * dN S v + 32 * wN S v) ≤ (48 * (√(dN S v) + √(wN S v))) ^ 2 := by
    nlinarith [e1, e2, mul_nonneg hsd hsw]
  have hLc2 : 1 ≤ (S.L * c⁻¹) ^ 2 := one_le_pow₀ hLc
  calc 64 * E ^ 2 * (8 * dN S v + 32 * wN S v) ≤ E ^ 2 * (48 * (√(dN S v) + √(wN S v))) ^ 2 := by nlinarith
    _ ≤ (S.L * c⁻¹) ^ 2 * (E ^ 2 * (48 * (√(dN S v) + √(wN S v))) ^ 2) := le_mul_of_one_le_left (by positivity) hLc2
    _ = _ := by ring

set_option maxHeartbeats 3200000 in
/-- **The covariant second differences at a site of the block of `y`**: with `v = e^φu`, `A_μ = |∂_μv|²` and
`B = a_{j(·)}^{-2}|v|²`, `|D_{𝐔,κ}D_{𝐔,ν}u(x)| ≤ |∂_κ∂_νu(x)| + La_j^{-1}e^{-φ(y)}(A_ν(x + e_κ)^{1/2} +
2B(x + e_κ + e_ν)^{1/2} + A_κ(x + e_ν)^{1/2} + B(x + e_ν)^{1/2})`, by `D_{𝐔,μ} = ∂_μ + (Ad_{𝐔(·,·+e_μ)} - 1)`,
`eq:adjoint-lipschitz`, and the bounds of `A'` and `∂A'`. -/
theorem DD_pt [NeZero N] {y x : Site NF} (hy : y ∈ detB S.toDomSeq) (hx : x ∈ Blk S.toDomSeq (jj y) y)
    (κ ν : Fin 4) :
    √(nsq fun k => Dfw 1 (cfgX X) κ (Dfw 1 (cfgX X) ν (u k)) x) ≤ √(nsq fun k => d2 S κ ν u k x) +
      S.L * ((S.L : ℝ) ^ jj y)⁻¹ * Real.exp (-phiY S δ₁ y' y) *
        (√(nsq fun k => eF S (phiY S δ₁ y') u k (x + unit NF κ + unit NF ν) -
            eF S (phiY S δ₁ y') u k (x + unit NF κ)) +
          2 * √(((S.L : ℝ) ^ (2 * jj (x + unit NF κ + unit NF ν)))⁻¹ *
            nsq fun k => eF S (phiY S δ₁ y') u k (x + unit NF κ + unit NF ν)) +
          √(nsq fun k => eF S (phiY S δ₁ y') u k (x + unit NF ν + unit NF κ) -
            eF S (phiY S δ₁ y') u k (x + unit NF ν)) +
          √(((S.L : ℝ) ^ (2 * jj (x + unit NF ν)))⁻¹ * nsq fun k => eF S (phiY S δ₁ y') u k (x + unit NF ν))) := by
  have hL := H.L3
  have hL1 : (1 : ℝ) ≤ S.L := by linarith
  have hα0 := H.hα0
  have hα := H.hα
  have hα32 : α₁ ≤ 1 / 32 := by nlinarith
  have hRM1 : 1 ≤ S.R * S.L ^ S.mM := H.hRM1'
  set c : ℝ := (S.L : ℝ) ^ jj y with hc_def
  have hc : 0 < c := by positivity
  set E := Real.exp (-phiY S δ₁ y' y)
  have hE0 : 0 < E := Real.exp_pos _
  set v := eF S (phiY S δ₁ y') u
  set U := cfgX (N := N) X
  -- scales
  have hsx := sc_of_mem_blk S hy hx
  have hs1 := S.sc_sub_le hRM1 x κ
  have hs2 := S.sc_sub_le hRM1 x ν
  have hs3 := S.sc_sub_le hRM1 (x + unit NF κ) ν
  have hpow : ∀ n : ℕ, jj y ≤ n + 2 → ((S.L : ℝ) ^ n)⁻¹ ≤ (S.L : ℝ) ^ 2 * c⁻¹ := fun n hn => by
    rw [← div_eq_mul_inv, le_div_iff₀ hc, inv_mul_le_iff₀ (by positivity), ← pow_add]
    exact pow_le_pow_right₀ hL1 (by omega)
  have hpow1 : ∀ n : ℕ, jj y ≤ n + 1 → ((S.L : ℝ) ^ n)⁻¹ ≤ S.L * c⁻¹ := fun n hn => by
    rw [← div_eq_mul_inv, le_div_iff₀ hc, inv_mul_le_iff₀ (by positivity), ← pow_succ]
    exact pow_le_pow_right₀ hL1 (by omega)
  -- the exponentials
  have hx0 := H.exp_blk hy hx
  have hxκ : Real.exp (-phiY S δ₁ y' (x + unit NF κ)) ≤ 4 * E := by have := H.exp_phi_unit x κ; linarith
  have hxν : Real.exp (-phiY S δ₁ y' (x + unit NF ν)) ≤ 4 * E := by have := H.exp_phi_unit x ν; linarith
  -- the decomposition
  set T3 : Fin m → Mat := fun k => Ad (U κ x) (Dfw 1 U ν (u k) (x + unit NF κ)) - Dfw 1 U ν (u k) (x + unit NF κ)
  set Zκ : Fin m → Mat := fun k => u k (x + unit NF ν + unit NF κ) - u k (x + unit NF ν)
  set T1 : Fin m → Mat := fun k => Ad (U ν (x + unit NF κ)) (Zκ k) - Zκ k
  set T2 : Fin m → Mat := fun k => Ad (U ν (x + unit NF κ)) (u k (x + unit NF ν)) - Ad (U ν x) (u k (x + unit NF ν))
  have hcomm : x + unit NF ν + unit NF κ = x + unit NF κ + unit NF ν := add_right_comm _ _ _
  have hdec : (fun k => Dfw 1 U κ (Dfw 1 U ν (u k)) x) = fun k => ((d2 S κ ν u k x + T3 k) + T1 k) + T2 k := by
    funext k
    simp only [T3, T1, T2, Zκ, d2, Dfw, inv_one, one_smul, Ad_sub, hcomm]
    abel
  rw [hdec]
  refine (sqrt_nsq_add_le _ _).trans ?_
  refine (add_le_add (sqrt_nsq_add_le _ _) le_rfl).trans ?_
  refine (add_le_add (add_le_add (sqrt_nsq_add_le _ _) le_rfl) le_rfl).trans ?_
  -- the bound of `T3`
  have hT3 : √(nsq T3) ≤ S.L * c⁻¹ * E *
      (√(nsq fun k => v k (x + unit NF κ + unit NF ν) - v k (x + unit NF κ)) +
        √(((S.L : ℝ) ^ (2 * jj (x + unit NF κ + unit NF ν)))⁻¹ * nsq fun k => v k (x + unit NF κ + unit NF ν))) := by
    have h := sqrt_nsq_map_le (T := fun Z => Ad (U κ x) Z - Z)
      (by positivity : (0 : ℝ) ≤ 6 * α₁ * S.L * ((S.L : ℝ) ^ jj (x + unit NF κ))⁻¹)
      (fun Z => by have := hE_of_reg S H.hX hα0 hα32 x κ Z; simpa only [toDomSeq_L] using this)
      (fun k => Dfw 1 U ν (u k) (x + unit NF κ))
    have hD := H.sqrt_Dfw_le ν (x + unit NF κ)
    have hp := hpow1 (jj (x + unit NF κ)) (by omega)
    set a1 := √(nsq fun k => v k (x + unit NF κ + unit NF ν) - v k (x + unit NF κ))
    set b1 := √(((S.L : ℝ) ^ (2 * jj (x + unit NF κ + unit NF ν)))⁻¹ * nsq fun k => v k (x + unit NF κ + unit NF ν))
    have ha1 : 0 ≤ a1 := Real.sqrt_nonneg _
    have hb1 : 0 ≤ b1 := Real.sqrt_nonneg _
    have hc1 : 6 * α₁ * S.L * ((S.L : ℝ) ^ jj (x + unit NF κ))⁻¹ ≤ 6 * α₁ * S.L * (S.L * c⁻¹) := by gcongr
    refine h.trans ?_
    calc 6 * α₁ * S.L * ((S.L : ℝ) ^ jj (x + unit NF κ))⁻¹ * √(nsq fun k => Dfw 1 U ν (u k) (x + unit NF κ))
        ≤ 6 * α₁ * S.L * (S.L * c⁻¹) * (4 * E * (a1 + S.L * b1)) := by
          refine mul_le_mul hc1 (hD.trans ?_) (Real.sqrt_nonneg _) (by positivity)
          exact mul_le_mul_of_nonneg_right hxκ (by positivity)
      _ = 24 * (α₁ * S.L ^ 2) * c⁻¹ * E * a1 + 24 * (α₁ * S.L ^ 2) * S.L * c⁻¹ * E * b1 := by ring
      _ ≤ S.L * c⁻¹ * E * a1 + S.L * c⁻¹ * E * b1 := by
          have h1 : 24 * (α₁ * S.L ^ 2) ≤ S.L := by nlinarith
          have h2 : 24 * (α₁ * S.L ^ 2) * S.L ≤ S.L := by nlinarith
          have hq : 0 ≤ c⁻¹ * E := by positivity
          nlinarith [mul_nonneg hq ha1, mul_nonneg hq hb1]
      _ = _ := by ring
  -- the bound of `T1`
  have hT1 : √(nsq T1) ≤ S.L * c⁻¹ * E *
      (√(nsq fun k => v k (x + unit NF ν + unit NF κ) - v k (x + unit NF ν)) +
        √(((S.L : ℝ) ^ (2 * jj (x + unit NF ν + unit NF κ)))⁻¹ * nsq fun k => v k (x + unit NF ν + unit NF κ))) := by
    have h := sqrt_nsq_map_le (T := fun Z => Ad (U ν (x + unit NF κ)) Z - Z)
      (by positivity : (0 : ℝ) ≤ 6 * α₁ * S.L * ((S.L : ℝ) ^ jj (x + unit NF κ + unit NF ν))⁻¹)
      (fun Z => by
        have := hE_of_reg S H.hX hα0 hα32 (x + unit NF κ) ν Z; simpa only [toDomSeq_L] using this) Zκ
    have hdz : √(nsq Zκ) ≤ 2 * Real.exp (-phiY S δ₁ y' (x + unit NF ν)) *
        (√(nsq fun k => v k (x + unit NF ν + unit NF κ) - v k (x + unit NF ν)) +
          √(((S.L : ℝ) ^ (2 * jj (x + unit NF ν + unit NF κ)))⁻¹ * nsq fun k => v k (x + unit NF ν + unit NF κ))) :=
      H.sqrt_diff_le κ (x + unit NF ν)
    have hp := hpow (jj (x + unit NF κ + unit NF ν)) (by omega)
    set a1 := √(nsq fun k => v k (x + unit NF ν + unit NF κ) - v k (x + unit NF ν))
    set b1 := √(((S.L : ℝ) ^ (2 * jj (x + unit NF ν + unit NF κ)))⁻¹ * nsq fun k => v k (x + unit NF ν + unit NF κ))
    have ha1 : 0 ≤ a1 := Real.sqrt_nonneg _
    have hb1 : 0 ≤ b1 := Real.sqrt_nonneg _
    have hc1 : 6 * α₁ * S.L * ((S.L : ℝ) ^ jj (x + unit NF κ + unit NF ν))⁻¹ ≤
        6 * α₁ * S.L * ((S.L : ℝ) ^ 2 * c⁻¹) := by gcongr
    have hstep : 6 * α₁ * S.L * ((S.L : ℝ) ^ jj (x + unit NF κ + unit NF ν))⁻¹ * √(nsq Zκ)
        ≤ 6 * α₁ * S.L * ((S.L : ℝ) ^ 2 * c⁻¹) * (2 * (4 * E) * (a1 + b1)) := by
      refine mul_le_mul hc1 (hdz.trans ?_) (Real.sqrt_nonneg _) (by positivity)
      gcongr
    have h1 : 48 * (α₁ * S.L ^ 2) * S.L ≤ S.L := by nlinarith
    have hq : 0 ≤ c⁻¹ * E * (a1 + b1) := by positivity
    have e : 6 * α₁ * S.L * ((S.L : ℝ) ^ 2 * c⁻¹) * (2 * (4 * E) * (a1 + b1)) =
        48 * (α₁ * S.L ^ 2) * S.L * (c⁻¹ * E * (a1 + b1)) := by ring
    have hfin : 48 * (α₁ * S.L ^ 2) * S.L * (c⁻¹ * E * (a1 + b1)) ≤ S.L * (c⁻¹ * E * (a1 + b1)) :=
      mul_le_mul_of_nonneg_right h1 hq
    calc √(nsq T1) ≤ 6 * α₁ * S.L * ((S.L : ℝ) ^ jj (x + unit NF κ + unit NF ν))⁻¹ * √(nsq Zκ) := h
      _ ≤ _ := hstep
      _ = _ := e
      _ ≤ _ := hfin
      _ = _ := by ring
  -- the bound of `T2`
  have hT2 : √(nsq T2) ≤ S.L * c⁻¹ * E *
      √(((S.L : ℝ) ^ (2 * jj (x + unit NF ν)))⁻¹ * nsq fun k => v k (x + unit NF ν)) := by
    have hX32 : ∀ z, ‖X ν z‖ ≤ 1 / 32 := fun z => (X_le_one S H.hX hα0 ν z).trans hα32
    set i := min (jj x) (jj (x + unit NF κ))
    have hxi : S.ef x ∈ S.Ω i := (S.toDomSeq).Ω_anti (min_le_left _ _) (S.ef_mem_sc x)
    have hxi' : S.ef (x + unit NF κ) ∈ S.Ω i := (S.toDomSeq).Ω_anti (min_le_right _ _) (S.ef_mem_sc _)
    have hdX := H.hX.hdA i x ν κ hxi hxi'
    have hi : jj y ≤ i + 1 := by simp only [i]; omega
    have hpi : ((S.L : ℝ) ^ (2 * i))⁻¹ ≤ (S.L : ℝ) ^ 2 * c⁻¹ ^ 2 := by
      rw [show ((S.L : ℝ) ^ (2 * i))⁻¹ = (((S.L : ℝ) ^ i)⁻¹) ^ 2 by rw [inv_pow, ← pow_mul, mul_comm]]
      calc (((S.L : ℝ) ^ i)⁻¹) ^ 2 ≤ (S.L * c⁻¹) ^ 2 := pow_le_pow_left₀ (by positivity) (hpow1 i hi) 2
        _ = _ := by ring
    have h := sqrt_nsq_map_le (T := fun Z => Ad (U ν (x + unit NF κ)) Z - Ad (U ν x) Z)
      (by positivity : (0 : ℝ) ≤ 8 * ‖X ν (x + unit NF κ) - X ν x‖)
      (fun Z => hs_Ad_exp_sub_Ad_exp_le (hX32 x) (hX32 (x + unit NF κ)) Z) (fun k => u k (x + unit NF ν))
    have hval := H.sqrt_val_eq (x + unit NF ν)
    set b1 := √(((S.L : ℝ) ^ (2 * jj (x + unit NF ν)))⁻¹ * nsq fun k => v k (x + unit NF ν))
    have hb1 : 0 ≤ b1 := Real.sqrt_nonneg _
    have hpv : (S.L : ℝ) ^ jj (x + unit NF ν) ≤ S.L * c := by
      rw [hc_def, ← pow_succ']; exact pow_le_pow_right₀ hL1 (by omega)
    refine h.trans ?_
    rw [hval]
    calc 8 * ‖X ν (x + unit NF κ) - X ν x‖ * (Real.exp (-phiY S δ₁ y' (x + unit NF ν)) *
          (S.L : ℝ) ^ jj (x + unit NF ν) * b1)
        ≤ 8 * (α₁ * ((S.L : ℝ) ^ 2 * c⁻¹ ^ 2)) * (4 * E * (S.L * c) * b1) := by
          gcongr
          exact hdX.trans (mul_le_mul_of_nonneg_left hpi hα0)
      _ = 32 * (α₁ * S.L ^ 2) * S.L * c⁻¹ * E * b1 := by field_simp; ring
      _ ≤ S.L * c⁻¹ * E * b1 := by
          have h1 : 32 * (α₁ * S.L ^ 2) * S.L ≤ S.L := by nlinarith
          have hq : 0 ≤ c⁻¹ * E * b1 := by positivity
          nlinarith [mul_nonneg hq (by linarith : (0 : ℝ) ≤ S.L - 32 * (α₁ * S.L ^ 2) * S.L)]
  calc √(nsq fun k => d2 S κ ν u k x) + √(nsq T3) + √(nsq T1) + √(nsq T2)
      ≤ √(nsq fun k => d2 S κ ν u k x) + S.L * c⁻¹ * E *
          (√(nsq fun k => v k (x + unit NF κ + unit NF ν) - v k (x + unit NF κ)) +
            √(((S.L : ℝ) ^ (2 * jj (x + unit NF κ + unit NF ν)))⁻¹ * nsq fun k => v k (x + unit NF κ + unit NF ν))) +
        S.L * c⁻¹ * E * (√(nsq fun k => v k (x + unit NF ν + unit NF κ) - v k (x + unit NF ν)) +
            √(((S.L : ℝ) ^ (2 * jj (x + unit NF ν + unit NF κ)))⁻¹ * nsq fun k => v k (x + unit NF ν + unit NF κ))) +
        S.L * c⁻¹ * E * √(((S.L : ℝ) ^ (2 * jj (x + unit NF ν)))⁻¹ * nsq fun k => v k (x + unit NF ν)) := by
        gcongr
    _ = _ := by rw [hcomm]; ring

end SFBHyp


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

set_option maxHeartbeats 3200000 in
/-- **The covariant second differences on the block of `y`**:
`‖∇∇u‖_{2,Δ(y)} ≤ 2‖∂∂u‖_{2,Δ(y)} + 27La_j^{-1}e^{-φ(y)}(‖∂(e^φu)‖₂ + ‖e^φu‖_w)`. -/
theorem blk_DD [NeZero N] {y : Site NF} (hy : y ∈ detB S.toDomSeq) :
    √(∑ κ : Fin 4, ∑ ν : Fin 4, ∑ x ∈ Blk S.toDomSeq (jj y) y,
        nsq (fun k => Dfw 1 (cfgX X) κ (Dfw 1 (cfgX X) ν (u k)) x)) ≤
      2 * √(∑ κ : Fin 4, ∑ ν : Fin 4, ∑ x ∈ Blk S.toDomSeq (jj y) y, nsq (fun k => d2 S κ ν u k x)) +
        27 * S.L * ((S.L : ℝ) ^ jj y)⁻¹ * Real.exp (-phiY S δ₁ y' y) *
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
  set q := S.L * c⁻¹ * E
  have hq0 : 0 ≤ q := by positivity
  -- the pointwise bound
  have hpt : ∀ κ ν, ∀ x ∈ Blk S.toDomSeq (jj y) y,
      nsq (fun k => Dfw 1 (cfgX X) κ (Dfw 1 (cfgX X) ν (u k)) x) ≤
        2 * nsq (fun k => d2 S κ ν u k x) +
          8 * q ^ 2 * (A ν (x + unit NF κ) + 4 * B (x + unit NF κ + unit NF ν) + A κ (x + unit NF ν) +
            B (x + unit NF ν)) := by
    intro κ ν x hx
    have h := H.DD_pt hy hx κ ν
    have hc' : x + unit NF ν + unit NF κ = x + unit NF κ + unit NF ν := add_right_comm _ _ _
    set a1 := √(A ν (x + unit NF κ))
    set b2 := √(B (x + unit NF κ + unit NF ν))
    set a3 := √(A κ (x + unit NF ν))
    set b4 := √(B (x + unit NF ν))
    have e1 : √(nsq fun k => v k (x + unit NF κ + unit NF ν) - v k (x + unit NF κ)) = a1 := rfl
    have e3 : √(nsq fun k => v k (x + unit NF ν + unit NF κ) - v k (x + unit NF ν)) = a3 := rfl
    have e2 : √(((S.L : ℝ) ^ (2 * jj (x + unit NF κ + unit NF ν)))⁻¹ *
        nsq fun k => v k (x + unit NF κ + unit NF ν)) = b2 := rfl
    have e4 : √(((S.L : ℝ) ^ (2 * jj (x + unit NF ν)))⁻¹ * nsq fun k => v k (x + unit NF ν)) = b4 := rfl
    have ha1 := Real.sq_sqrt (hA0 ν (x + unit NF κ))
    have hb2 := Real.sq_sqrt (hB0 (x + unit NF κ + unit NF ν))
    have ha3 := Real.sq_sqrt (hA0 κ (x + unit NF ν))
    have hb4 := Real.sq_sqrt (hB0 (x + unit NF ν))
    have h0 := Real.sqrt_nonneg (nsq fun k => Dfw 1 (cfgX X) κ (Dfw 1 (cfgX X) ν (u k)) x)
    have hd0 := Real.sqrt_nonneg (nsq fun k => d2 S κ ν u k x)
    have hDD := Real.sq_sqrt (nsq_nonneg fun k => Dfw 1 (cfgX X) κ (Dfw 1 (cfgX X) ν (u k)) x)
    have hd2 := Real.sq_sqrt (nsq_nonneg fun k => d2 S κ ν u k x)
    set bb := a1 + 2 * b2 + a3 + b4
    have hbb : bb ^ 2 ≤ 4 * (a1 ^ 2 + 4 * b2 ^ 2 + a3 ^ 2 + b4 ^ 2) := by
      nlinarith [sq_nonneg (a1 - 2 * b2), sq_nonneg (a1 - a3), sq_nonneg (a1 - b4), sq_nonneg (2 * b2 - a3),
        sq_nonneg (2 * b2 - b4), sq_nonneg (a3 - b4)]
    have h2 := pow_le_pow_left₀ h0 h 2
    rw [hDD] at h2
    rw [ha1, hb2, ha3, hb4] at hbb
    calc nsq (fun k => Dfw 1 (cfgX X) κ (Dfw 1 (cfgX X) ν (u k)) x)
        ≤ (√(nsq fun k => d2 S κ ν u k x) + q * bb) ^ 2 := h2
      _ ≤ 2 * (√(nsq fun k => d2 S κ ν u k x)) ^ 2 + 2 * (q ^ 2 * bb ^ 2) := by
          nlinarith [sq_nonneg (√(nsq fun k => d2 S κ ν u k x) - q * bb)]
      _ ≤ _ := by rw [hd2]; nlinarith [sq_nonneg q]
  -- the sums
  have hshiftA : ∀ (μ : Fin 4) (c' : Site NF), ∑ x, A μ (x + c') = ∑ x, A μ x := fun μ c' =>
    sum_shift_site S (A μ) c'
  have hshiftB : ∀ c' : Site NF, ∑ x, B (x + c') = wN S v := fun c' => sum_shift_site S B c'
  have hdA : ∑ μ : Fin 4, ∑ x, A μ x = dN S v := by simp only [A, dN]; rw [Finset.sum_comm]
  set Sd := ∑ κ : Fin 4, ∑ ν : Fin 4, ∑ x ∈ Blk S.toDomSeq (jj y) y, nsq (fun k => d2 S κ ν u k x)
  have hSd : 0 ≤ Sd := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => nsq_nonneg _
  have hrest : ∑ κ : Fin 4, ∑ ν : Fin 4, ∑ x ∈ Blk S.toDomSeq (jj y) y,
      (A ν (x + unit NF κ) + 4 * B (x + unit NF κ + unit NF ν) + A κ (x + unit NF ν) + B (x + unit NF ν)) ≤
      8 * dN S v + 80 * wN S v := by
    calc _ ≤ ∑ κ : Fin 4, ∑ ν : Fin 4, ∑ x,
          (A ν (x + unit NF κ) + 4 * B (x + unit NF κ + unit NF ν) + A κ (x + unit NF ν) + B (x + unit NF ν)) :=
          Finset.sum_le_sum fun κ _ => Finset.sum_le_sum fun ν _ =>
            sum_le_sum_of_subset_of_nonneg (subset_univ _) fun x _ _ => by
              have := hA0 ν (x + unit NF κ); have := hB0 (x + unit NF κ + unit NF ν)
              have := hA0 κ (x + unit NF ν); have := hB0 (x + unit NF ν); positivity
      _ = 8 * dN S v + 80 * wN S v := by
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
          have e1 : ∀ κ ν : Fin 4, ∑ x, B (x + unit NF κ + unit NF ν) = wN S v := fun κ ν => by
            simp only [add_assoc]; exact hshiftB _
          simp only [hshiftA, hshiftB, e1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          simp only [← Finset.mul_sum]; rw [hdA]; push_cast; ring
  have hsum : ∑ κ : Fin 4, ∑ ν : Fin 4, ∑ x ∈ Blk S.toDomSeq (jj y) y,
      nsq (fun k => Dfw 1 (cfgX X) κ (Dfw 1 (cfgX X) ν (u k)) x) ≤
      2 * Sd + 8 * q ^ 2 * (8 * dN S v + 80 * wN S v) := by
    calc _ ≤ ∑ κ : Fin 4, ∑ ν : Fin 4, ∑ x ∈ Blk S.toDomSeq (jj y) y, (2 * nsq (fun k => d2 S κ ν u k x) +
          8 * q ^ 2 * (A ν (x + unit NF κ) + 4 * B (x + unit NF κ + unit NF ν) + A κ (x + unit NF ν) +
            B (x + unit NF ν))) :=
          Finset.sum_le_sum fun κ _ => Finset.sum_le_sum fun ν _ => Finset.sum_le_sum fun x hx => hpt κ ν x hx
      _ = 2 * Sd + 8 * q ^ 2 * ∑ κ : Fin 4, ∑ ν : Fin 4, ∑ x ∈ Blk S.toDomSeq (jj y) y,
          (A ν (x + unit NF κ) + 4 * B (x + unit NF κ + unit NF ν) + A κ (x + unit NF ν) + B (x + unit NF ν)) := by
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

/-- The number of the second differences on a block. -/
def Kdd (S : SeqDom) (δ₁ Cs CN : ℝ) : ℝ := 2 * K2b S δ₁ Cs CN + 123 * S.L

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
/-- **(vi), the second group, `‖h∇∇u‖₂`, in the fine model** (`g = 0`): for `h` supported in `Δ(y)`,
`‖h∇∇u‖₂ ≤ ‖h‖_∞(100e^Le^{-φ(y)}‖e^φf‖₂ + K_{dd}a_j^{-1}e^{-φ(y)}(‖∂(e^φu)‖₂ + ‖e^φu‖_w))`. -/
theorem l2_second [NeZero N] (hg0 : ∀ k μ x, g k μ x = 0) {y : Site NF} (hy : y ∈ detB S.toDomSeq)
    {h : Site NF → ℝ} {Hh : ℝ} (hHh : 0 ≤ Hh)
    (hhs : ∀ x, x ∉ Blk S.toDomSeq (jj y) y → h x = 0) (hhb : ∀ x, |h x| ≤ Hh) :
    √(∑ x, h x ^ 2 * ∑ κ : Fin 4, ∑ ν : Fin 4, nsq fun k => Dfw 1 (cfgX X) κ (Dfw 1 (cfgX X) ν (u k)) x) ≤
      Hh * (100 * Real.exp S.L * Real.exp (-phiY S δ₁ y' y) *
          √(∑ z, Real.exp (2 * phiY S δ₁ y' z) * nsq fun k => f k z) +
        Kdd S δ₁ Cs CN * ((S.L : ℝ) ^ jj y)⁻¹ * Real.exp (-phiY S δ₁ y' y) *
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
  -- the plain second differences, both cases
  have hd2 : √(∑ κ : Fin 4, ∑ ν : Fin 4, ∑ x ∈ Blk S.toDomSeq (jj y) y, nsq (fun k => d2 S κ ν u k x)) ≤
      50 * Real.exp S.L * E * Sf + (K2b S δ₁ Cs CN + 48 * S.L) * c⁻¹ * E * (Dd + M) := by
    have hq : 0 ≤ c⁻¹ * E * (Dd + M) := by positivity
    rcases le_or_gt (jj y) 1 with hj | hj
    · refine (H.blk_second_low hy hj).trans ?_
      have : 0 ≤ 50 * Real.exp S.L * E * Sf := by positivity
      nlinarith [mul_nonneg hK2 hq]
    · refine (H.box_second_w hg0 (by omega)).trans ?_
      nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ 48 * S.L) hq]
  have hDD := H.blk_DD hy
  -- the cut-off
  set Fd : Site NF → ℝ := fun x => ∑ κ : Fin 4, ∑ ν : Fin 4,
    nsq fun k => Dfw 1 (cfgX X) κ (Dfw 1 (cfgX X) ν (u k)) x
  have hF0 : ∀ x, 0 ≤ Fd x := fun x => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => nsq_nonneg _
  have hswap : ∑ κ : Fin 4, ∑ ν : Fin 4, ∑ x ∈ Blk S.toDomSeq (jj y) y,
      (nsq fun k => Dfw 1 (cfgX X) κ (Dfw 1 (cfgX X) ν (u k)) x) = ∑ x ∈ Blk S.toDomSeq (jj y) y, Fd x := by
    symm
    calc ∑ x ∈ Blk S.toDomSeq (jj y) y, Fd x
        = ∑ κ : Fin 4, ∑ x ∈ Blk S.toDomSeq (jj y) y, ∑ ν : Fin 4,
          (nsq fun k => Dfw 1 (cfgX X) κ (Dfw 1 (cfgX X) ν (u k)) x) := Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun κ _ => Finset.sum_comm
  have hcut : ∑ x, h x ^ 2 * Fd x ≤ Hh ^ 2 * ∑ x ∈ Blk S.toDomSeq (jj y) y, Fd x := by
    rw [← Finset.sum_subset (subset_univ (Blk S.toDomSeq (jj y) y)) (fun x _ hx => by rw [hhs x hx]; ring),
      Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_right ?_ (hF0 x)
    have := hhb x; rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) this 2
  rw [hswap] at hDD
  have hB0 : 0 ≤ ∑ x ∈ Blk S.toDomSeq (jj y) y, Fd x := Finset.sum_nonneg fun x _ => hF0 x
  calc √(∑ x, h x ^ 2 * Fd x) ≤ √(Hh ^ 2 * ∑ x ∈ Blk S.toDomSeq (jj y) y, Fd x) := Real.sqrt_le_sqrt hcut
    _ = Hh * √(∑ x ∈ Blk S.toDomSeq (jj y) y, Fd x) := by
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hHh]
    _ ≤ Hh * (2 * (50 * Real.exp S.L * E * Sf + (K2b S δ₁ Cs CN + 48 * S.L) * c⁻¹ * E * (Dd + M)) +
        27 * S.L * c⁻¹ * E * (Dd + M)) := by
        refine mul_le_mul_of_nonneg_left (hDD.trans ?_) hHh
        gcongr
    _ = _ := by simp only [Kdd]; ring

end SFBHyp


/-- **The scale shift for `a_{j'}`**: `a_j^{-1}a_{j'}e^{-δd(y, y')} ≤ Le^{-(7/8)δd(y, y')}` for `RM ≥ 32 log L/δ`. -/
lemma scale_shift1 {δ : ℝ} (hδ : 0 < δ) (hRMs : 32 * Real.log S.L / δ ≤ RMS) (y y' : Site NF) :
    ((S.L : ℝ) ^ jj y)⁻¹ * (S.L : ℝ) ^ jj y' * Real.exp (-(δ * S.dF y y')) ≤
      S.L * Real.exp (-(7 / 8 * δ * S.dF y y')) := by
  have hL0 : (0 : ℝ) < S.L := by exact_mod_cast S.Lpos
  have hP := pow_sc_le S y' y
  rw [S.dF_comm y' y] at hP
  set d := S.dF y y'
  have hd0 : 0 ≤ d := S.dF_nonneg _ _
  have hRM : (0 : ℝ) < RMS := by
    have : 0 < S.R * S.L ^ S.mM := Nat.mul_pos (by have := S.one_le_R; omega) (pow_pos S.Lpos _)
    exact_mod_cast this
  have hlog : Real.log S.L / RMS ≤ δ / 32 := by
    rw [div_le_iff₀ hRM]; rw [div_le_iff₀ hδ] at hRMs; nlinarith
  set t := Real.log S.L / RMS * d
  have ht : t ≤ δ / 32 * d := mul_le_mul_of_nonneg_right hlog hd0
  have hpy : (0 : ℝ) < (S.L : ℝ) ^ jj y := by positivity
  have he : Real.exp t * Real.exp (-(δ * d)) ≤ Real.exp (-(7 / 8 * δ * d)) := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by nlinarith)
  calc ((S.L : ℝ) ^ jj y)⁻¹ * (S.L : ℝ) ^ jj y' * Real.exp (-(δ * d))
      ≤ ((S.L : ℝ) ^ jj y)⁻¹ * ((S.L : ℝ) ^ jj y * S.L * Real.exp t) * Real.exp (-(δ * d)) := by gcongr
    _ = S.L * (Real.exp t * Real.exp (-(δ * d))) := by field_simp
    _ ≤ S.L * Real.exp (-(7 / 8 * δ * d)) := by gcongr

/-- The number `K₂^{L²}` of `‖h∇∇u‖₂`. -/
def K2L (S : SeqDom) (δ₁ Cs CN : ℝ) : ℝ := Real.exp (2 * δ₁) * (100 * Real.exp S.L + Kdd S δ₁ Cs CN * Cs * S.L)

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
/-- **(vi), the second group, `‖h∇∇u‖₂ ≤ K₂^{L²}‖h‖_∞e^{-(7/8)δ₁d(y, y')}‖f‖₂`**, in the fine model, for `g = 0`,
`f` supported in `Δ(y')` and `h` supported in `Δ(y)`. -/
theorem l2_second_f [NeZero N] (hg0 : ∀ k μ x, g k μ x = 0) {y : Site NF} (hy : y ∈ detB S.toDomSeq)
    (hfs' : ∀ k x, x ∉ Blk S.toDomSeq (jj y') y' → f k x = 0)
    {h : Site NF → ℝ} {Hh : ℝ} (hHh : 0 ≤ Hh)
    (hhs : ∀ x, x ∉ Blk S.toDomSeq (jj y) y → h x = 0) (hhb : ∀ x, |h x| ≤ Hh) :
    √(∑ x, h x ^ 2 * ∑ κ : Fin 4, ∑ ν : Fin 4, nsq fun k => Dfw 1 (cfgX X) κ (Dfw 1 (cfgX X) ν (u k)) x) ≤
      Hh * (K2L S δ₁ Cs CN * Real.exp (-(7 / 8 * δ₁ * S.dF y y')) * √(∑ x, nsq fun k => f k x)) := by
  have h0 := H.l2_second hg0 hy hHh hhs hhb
  have hδ := H.hδ0
  have hL := H.L3
  have hCs := H.hCs
  set c : ℝ := (S.L : ℝ) ^ jj y
  have hc : 0 < c := by positivity
  set E := Real.exp (-phiY S δ₁ y' y)
  have hEd : E = Real.exp (-(δ₁ * S.dF y y')) := rfl
  set E7 := Real.exp (-(7 / 8 * δ₁ * S.dF y y'))
  have hE7 : E ≤ E7 := by rw [hEd]; exact Real.exp_le_exp.2 (by have := S.dF_nonneg y y'; nlinarith)
  set Lf := √(∑ x, nsq fun k => f k x)
  have hLf : 0 ≤ Lf := Real.sqrt_nonneg _
  -- the source term
  have hSf : √(∑ z, Real.exp (2 * phiY S δ₁ y' z) * nsq fun k => f k z) ≤ Real.exp (2 * δ₁) * Lf := by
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
  -- the weighted norms
  have hM : √(dN S (eF S (phiY S δ₁ y') u)) + √(wN S (eF S (phiY S δ₁ y') u)) ≤
      Cs * Real.exp (2 * δ₁) * ((S.L : ℝ) ^ jj y' * Lf) := by
    have h1 := H.H1 _ H.phi_lip'
    have hf := fN_le_l2 S hδ.le H.hy' hfs'
    have hg := gN_le_l2 S hδ.le H.hy' (g := g) (fun k μ x _ => hg0 k μ x)
    have hg2 : ∑ x, ∑ μ : Fin 4, (nsq fun k => g k μ x) = 0 := by
      simp only [hg0]; simp [nsq, hs2, ntr]
    rw [hg2, Real.sqrt_zero, mul_zero] at hg
    have hgN : √(gN S (phiY S δ₁ y') g) = 0 := le_antisymm hg (Real.sqrt_nonneg _)
    rw [hgN, add_zero] at h1
    calc √(dN S (eF S (phiY S δ₁ y') u)) + √(wN S (eF S (phiY S δ₁ y') u))
        = √(wN S (eF S (phiY S δ₁ y') u)) + √(dN S (eF S (phiY S δ₁ y') u)) := add_comm _ _
      _ ≤ Cs * √(fN S (phiY S δ₁ y') f) := h1
      _ ≤ Cs * ((S.L : ℝ) ^ jj y' * Real.exp (2 * δ₁) * Lf) := by gcongr
      _ = _ := by ring
  have hss := scale_shift1 S hδ H.hRMs y y'
  have hK : 0 ≤ Kdd S δ₁ Cs CN := by
    unfold Kdd K2b; have := H.hCN
    have : 0 ≤ CF S δ₁ := by unfold CF; have := H.c1_nonneg; positivity
    positivity
  refine h0.trans (mul_le_mul_of_nonneg_left ?_ hHh)
  calc 100 * Real.exp S.L * E * √(∑ z, Real.exp (2 * phiY S δ₁ y' z) * nsq fun k => f k z) +
        Kdd S δ₁ Cs CN * c⁻¹ * E * (√(dN S (eF S (phiY S δ₁ y') u)) + √(wN S (eF S (phiY S δ₁ y') u)))
      ≤ 100 * Real.exp S.L * E7 * (Real.exp (2 * δ₁) * Lf) +
        Kdd S δ₁ Cs CN * Cs * Real.exp (2 * δ₁) * Lf * (c⁻¹ * (S.L : ℝ) ^ jj y' * E) := by
        have e : Kdd S δ₁ Cs CN * c⁻¹ * E * (Cs * Real.exp (2 * δ₁) * ((S.L : ℝ) ^ jj y' * Lf)) =
            Kdd S δ₁ Cs CN * Cs * Real.exp (2 * δ₁) * Lf * (c⁻¹ * (S.L : ℝ) ^ jj y' * E) := by ring
        rw [← e]
        gcongr
    _ ≤ 100 * Real.exp S.L * E7 * (Real.exp (2 * δ₁) * Lf) +
        Kdd S δ₁ Cs CN * Cs * Real.exp (2 * δ₁) * Lf * (S.L * E7) := by
        refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (by positivity))
        rw [hEd]; exact hss
    _ = _ := by simp only [K2L]; ring

end SFBHyp


section SecondL2Torus

open PartitionUnity RegularAverages AxialStraightLattice BoxGeometry ConcretePairing SequenceOperators CompressedInverse

lemma Dfw_one_smul (U : Config N NF) (μ : Fin 4) (c : ℂ) (w : Site NF → Mat) :
    Dfw 1 U μ (c • w) = c • Dfw 1 U μ w := by
  funext z; simp only [Dfw, Pi.smul_apply, Ad_smul, inv_one, one_smul, smul_sub]

set_option maxHeartbeats 1600000 in
/-- **`thm:small-field`(vi), the second group, `‖h∇∇G'λ‖₂`, on the torus**: for `λ` supported in `Δ(y')` and `h`
supported in `Δ(y)` with `|h| ≤ ‖h‖_∞`, `‖h∇∇G'λ‖₂ ≤ ‖h‖_∞K₂^{L²}e^{-(7/8)δd(y, y')}‖λ‖₂`, the differences at the
spacing `a₀` (`C_* = 4NL⁴ + 72L`, `C_𝒩 = 4NL⁴`). -/
theorem Gp_l2_second_torus (h₀ : ℕ) (hh₀ : 1 ≤ h₀) [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput) :
    ∃ c : ℝ, 0 < c ∧ ∀ S : SeqDom, SequenceAverages.hS S = h₀ → ∀ (hRM : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
      (hn : ∀ l, 4 * SequenceAverages.hS S + 4 ≤ MultiscaleAverages.nn (SequenceAverages.hS S) S.mT S.k l)
      (hGG : G.carrier ≤ G.complexified)
      {X : Fin 4 → Site NF → Matrix (Fin N) (Fin N) ℂ} {α₁ η δ : ℝ}
      (H : ScalarHyp S X α₁ (Wf S (cfgX X)) η Set.univ δ)
      (hRMb : (S.toContSeq).r1 (1 / 2) (1 / 32 * δ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
      (hRMs4 : 32 * Real.log S.L / (1 / 4 * δ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
      (hsmallT : CTd S N δ α₁ η * (S.toContSeq).c1 (1 / 2) (1 / 32 * δ) ≤ ((9 / 32) ^ 4 / (864 + 4 * N)) ^ 2 / 4)
      (hXc : ∀ μ x, X μ x ∈ G.lieC) (hαc : α₁ * S.L < c)
      {y y' : Site NF} (hy : y ∈ detB S.toDomSeq) (hy' : y' ∈ detB S.toDomSeq)
      {h : Site NF → ℝ} {Hh : ℝ} (hHh : 0 ≤ Hh)
      (hhs : ∀ x, x ∉ Blk S.toDomSeq (jj y) y → h x = 0) (hhb : ∀ x, |h x| ≤ Hh)
      {lam : Site NF → Matrix (Fin N) (Fin N) ℂ} (hls : ∀ x, x ∉ Blk S.toDomSeq (jj y') y' → lam x = 0),
      √(∑ x, h x ^ 2 * ∑ κ : Fin 4, ∑ ν : Fin 4, hs2 (Dfw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) κ
          (Dfw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) ν (SequenceOperators.Gp S hG (fun _ => True)
            (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 Set.univ lam)) x)) ≤
        Hh * (K2L S δ (Csc S N) (4 * N * (S.L : ℝ) ^ 4) * Real.exp (-(7 / 8 * δ * S.dF y y')) *
          √(∑ x, hs2 (lam x))) := by
  obtain ⟨c, hc, hB⟩ := ops_bridge_torus h₀ hh₀ G hGc hG
  refine ⟨c, hc, fun S hSL hRM hn hGG X α₁ η δ H hRMb hRMs4 hsmallT hXc hαc y y' hy hy' h Hh hHh hhs hhb lam hls => ?_⟩
  subst hSL
  have ha : ((SequenceAverages.a0 S : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne'
  obtain ⟨hGp, -, -⟩ := hB S rfl hRM hn hGG H hRMb hRMs4 hsmallT hXc hαc ha
  have hUc := cfgX_mem_Gc S hXc
  have hsuppΔ : ∀ x, (S.L : ℝ) ^ jj y' ≤ (dinf x y' : ℝ) → x ∉ Blk S.toDomSeq (jj y') y' :=
    fun x hx hm => absurd (dinf_lt_of_blk S hm) (not_lt.2 hx)
  have Hb1 := H.sfbHyp hy' (f := lam) (g := 0) (F := √(∑ x, hs2 (lam x))) (G := 0) (Real.sqrt_nonneg _) le_rfl
    (fun x hx => hls x (hsuppΔ x hx)) (fun μ x _ => rfl)
    (fun x => by
      rw [hs]; exact Real.sqrt_le_sqrt (Finset.single_le_sum (f := fun x => hs2 (lam x)) (fun _ _ => hs2_nonneg _)
        (Finset.mem_univ x)))
    (fun μ x => by simp [hs, hs2, ntr])
  have b := Hb1.l2_second_f (fun k μ x => rfl) hy (fun k x hx => hls x hx) hHh hhs hhb
  simp only [nsq_one, map_zero, add_zero] at b
  set u1 := Gp' S.toDomSeq (cfgX X) (Wf S (cfgX X)) Set.univ lam
  have hπx : ∀ (g : Site NF → Mat) x, SequenceOperators.piF0 hG Set.univ g x = piProj hG (g x) := fun g x => by
    simp [SequenceOperators.piF0]
  have hproj2 : ∀ Z : Mat, hs2 (piProj hG Z) ≤ hs2 Z := fun Z => by
    rw [← hs_sq, ← hs_sq]; exact pow_le_pow_left₀ (hs_nonneg _) (hs_proj_le hG Z) 2
  have hDp : ∀ (w : Site NF → Mat) (μ : Fin 4), Dfw 1 (cfgX X) μ (SequenceOperators.piF0 hG Set.univ w) =
      SequenceOperators.piF0 hG Set.univ (Dfw 1 (cfgX X) μ w) := fun w μ => by
    funext z; rw [Dfw_comm_pi S hG (cfgX X) hUc μ w z, hπx]
  have e : SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1
      Set.univ lam = (((SequenceAverages.a0 S : ℝ) : ℂ) ^ 2) • SequenceOperators.piF0 hG Set.univ u1 := by
    rw [hGp]; rfl
  have e5 : ∀ κ ν x, Dfw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) κ
      (Dfw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) ν (SequenceOperators.Gp S hG (fun _ => True)
        (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 Set.univ lam)) x =
      piProj hG (Dfw 1 (cfgX X) κ (Dfw 1 (cfgX X) ν u1) x) := by
    intro κ ν x
    rw [e]
    simp only [Dfw_scale (((SequenceAverages.a0 S : ℝ) : ℂ)), Dfw_one_smul, hDp, Pi.smul_apply, smul_smul]
    rw [hπx]
    have h1 : (((SequenceAverages.a0 S : ℝ) : ℂ))⁻¹ * ((((SequenceAverages.a0 S : ℝ) : ℂ))⁻¹ *
        ((SequenceAverages.a0 S : ℝ) : ℂ) ^ 2) = 1 := by field_simp
    rw [h1, one_smul]
  refine le_trans (Real.sqrt_le_sqrt (Finset.sum_le_sum fun x _ => ?_)) b
  simp only [e5]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun κ _ => Finset.sum_le_sum fun ν _ => hproj2 _) (sq_nonneg _)

set_option maxHeartbeats 1600000 in
/-- **`‖h∇∇GJ‖₂` at the concrete operator `G`** from `VecHyp`: for `J` supported in `Δ(y')` and `h` supported in
`Δ(y)`, `‖h∇∇GJ‖₂ ≤ ‖h‖_∞K₂^{L²}e^{-(7/8)δ₁d(y, y')}‖J‖₂`, the differences at the spacing `a₀`. -/
theorem Gs_l2_second_of [NeZero N] {G : GaugeGroup N} {hG : G.LieInput} {X : Fin 4 → Site NF → Mat}
    {α₁ η δ0 δ₁ c CN : ℝ} (V : VecHyp S hG X (Wf S (cfgX X)) (QOpc S X) α₁ η δ0 δ₁ c CN)
    (hU : IsUnit (ckern (piF1 hG Set.univ) (TU S hG X (Wf S (cfgX X)) (QOpc S X))))
    (ha : ((SequenceAverages.a0 S : ℝ) : ℂ) ≠ 0)
    (hGs : Gs S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 Set.univ ha =
      ((((SequenceAverages.a0 S : ℝ) : ℂ)) ^ 2) • cinv (piF1 hG Set.univ) (TU S hG X (Wf S (cfgX X)) (QOpc S X)))
    {y y' : Site NF} (hy : y ∈ detB S.toDomSeq) (hy' : y' ∈ detB S.toDomSeq) {J : Fin 4 → Site NF → Mat}
    (hJs : ∀ k x, x ∉ Blk S.toDomSeq (jj y') y' → J k x = 0)
    {h : Site NF → ℝ} {Hh : ℝ} (hHh : 0 ≤ Hh)
    (hhs : ∀ x, x ∉ Blk S.toDomSeq (jj y) y → h x = 0) (hhb : ∀ x, |h x| ≤ Hh) :
    √(∑ x, h x ^ 2 * ∑ κ : Fin 4, ∑ ν : Fin 4, nsq fun k => Dfw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) κ
        (Dfw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) ν
          (Gs S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 Set.univ ha
            (J + DsU S X 0) k)) x) ≤
      Hh * (K2L S δ₁ (CsV S N δ0 α₁ c) CN * Real.exp (-(7 / 8 * δ₁ * S.dF y y')) *
        √(∑ x, nsq fun k => J k x)) := by
  have hsuppΔ : ∀ x, (S.L : ℝ) ^ jj y' ≤ (dinf x y' : ℝ) → x ∉ Blk S.toDomSeq (jj y') y' :=
    fun x hx hm => absurd (dinf_lt_of_blk S hm) (not_lt.2 hx)
  have hK0 : 0 ≤ K2L S δ₁ (CsV S N δ0 α₁ c) CN := by
    unfold K2L Kdd K2b
    have := V.CsV_ge_one; have := V.hCN
    have : 0 ≤ CF S δ₁ := by
      unfold CF; have : 0 ≤ (S.toContSeq).c1 (1 / 2) δ₁ := by unfold Summation.ContSeq.c1; positivity
      positivity
    positivity
  have hPJ : √(∑ x, nsq fun k => piProj hG (J k x)) ≤ √(∑ x, nsq fun k => J k x) :=
    Real.sqrt_le_sqrt (Finset.sum_le_sum fun x _ => V.nsq_proj_le _)
  have key := Gs_decay S hG X _ ha hGs J 0
    (fun v => √(∑ x, h x ^ 2 * ∑ κ : Fin 4, ∑ ν : Fin 4, nsq fun k => Dfw 1 (cfgX X) κ (Dfw 1 (cfgX X) ν (v k)) x) ≤
      Hh * (K2L S δ₁ (CsV S N δ0 α₁ c) CN * Real.exp (-(7 / 8 * δ₁ * S.dF y y')) * √(∑ x, nsq fun k => J k x)))
    ⟨hU, fun v hv hT => by
      have Hb := V.sfbHyp hy' (F := √(∑ x, nsq fun k => J k x)) (Real.sqrt_nonneg _) le_rfl
        (fun k x hx => hJs k x (hsuppΔ x hx)) (fun μ k x _ => rfl)
        (fun x => by
          rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => nsq_nonneg _)]
          exact Finset.single_le_sum (f := fun x => nsq fun k => J k x) (fun _ _ => nsq_nonneg _) (Finset.mem_univ x))
        (fun μ x => by simp [nsq, hs2, ntr]) hv hT
      refine (Hb.l2_second_f (fun k μ x => V.proj_zero') hy
        (fun k x hx => by rw [hJs k x hx, V.proj_zero']) hHh hhs hhb).trans ?_
      gcongr⟩
  beta_reduce at key
  set Gv := Gs S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 Set.univ ha
    (J + DsU S X 0)
  have e : ∀ κ ν x k, Dfw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) κ
      (Dfw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) ν (Gv k)) x =
      Dfw 1 (cfgX X) κ (Dfw 1 (cfgX X) ν ((((((SequenceAverages.a0 S : ℝ) : ℂ)) ^ 2)⁻¹ • Gv) k)) x := by
    intro κ ν x k
    rw [show ((((((SequenceAverages.a0 S : ℝ) : ℂ)) ^ 2)⁻¹ • Gv) k) =
      (((((SequenceAverages.a0 S : ℝ) : ℂ)) ^ 2)⁻¹ • Gv k) from rfl]
    simp only [Dfw_scale (((SequenceAverages.a0 S : ℝ) : ℂ)), Dfw_one_smul, Pi.smul_apply, smul_smul]
    congr 1; field_simp
  simp only [e]
  exact key

end SecondL2Torus



end SFBounds
end CoreLean

end
