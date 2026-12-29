module

public import CoreLean.WilsonLoop.Core.RealUnitAverage
public import CoreLean.WilsonLoop.Core.StepSetting
public import CoreLean.WilsonLoop.Core.UnitFormLieLocal

/-!
# Square sums of the coordinates of a step

Core (`BALABAN_CORE.tex`), `lem:unit-average-bond` and `prop:unit-linearising`: the bounds of `C`, `hD̃`, and `hC̃^{(2)}` at a bond `c` of the block lattice read a form on the two
blocks of `c` only. A bond of the unit lattice lies in the blocks of at most eight bonds `c`, so that the bounds sum to
`∑_b |(C B)(b)|² ≤ C ∑_b |B(b)|²` and `∑_b |(hD̃(X))(b)|, ∑_b |(hC̃^{(2)}(X))(b)| ≤ C ∑_b |X(b)|²`.

* `sum_blockNorm_sq_le`: the sum over the bonds of the block lattice.
* `IsCoordinateSetting.sum_norm_unitProj_sq_le`, `sum_norm_unitH_unitD_le`, `sum_norm_unitH_unitC2_le`: the three bounds.
* `IsRealCoordinateSetting.unitH_unitC2_mem_lie`: `hC̃^{(2)}` preserves `𝔤`.
-/

@[expose] public section

open Finset Filter Topology
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

variable {N L m : ℕ} [NeZero (L * m)] [NeZero m]

/-- The square of the supremum norm of a form is at most the sum of the squares of its values. -/
theorem norm_sq_le_sum_norm_sq {n : ℕ} [NeZero n] (Y : Form1 N n) : ‖Y‖ ^ 2 ≤ ∑ b : Fin 4 × Site n, ‖Y b.1 b.2‖ ^ 2 := by
  have h0 : 0 ≤ ∑ b : Fin 4 × Site n, ‖Y b.1 b.2‖ ^ 2 := sum_nonneg fun _ _ ↦ sq_nonneg _
  have h1 : ∀ σ w, ‖Y σ w‖ ≤ √(∑ b : Fin 4 × Site n, ‖Y b.1 b.2‖ ^ 2) := fun σ w ↦ by
    refine Real.le_sqrt_of_sq_le ?_
    rw [Fintype.sum_prod_type]
    have h3 : ‖Y σ w‖ ^ 2 ≤ ∑ x, ‖Y σ x‖ ^ 2 := single_le_sum (f := fun x ↦ ‖Y σ x‖ ^ 2) (fun _ _ ↦ sq_nonneg _) (mem_univ w)
    exact h3.trans (single_le_sum (f := fun τ ↦ ∑ x, ‖Y τ x‖ ^ 2) (fun _ _ ↦ sum_nonneg fun _ _ ↦ sq_nonneg _) (mem_univ σ))
  have h2 : ‖Y‖ ≤ √(∑ b : Fin 4 × Site n, ‖Y b.1 b.2‖ ^ 2) :=
    (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun σ ↦ (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 (h1 σ)
  exact (pow_le_pow_left₀ (norm_nonneg Y) h2 2).trans_eq (Real.sq_sqrt h0)

open Classical in
/-- A site lies in the two blocks of at most eight bonds of the block lattice. -/
theorem card_filter_blockPair_le (hL : Odd L) (w : Site (L * m)) : (univ.filter fun c : Fin 4 × Site m ↦ blockPair L c.1 c.2 w).card ≤ 8 := by
  let p : Site m := fun σ ↦ blockIdx L m (w σ)
  let f : Fin 4 × Bool → Fin 4 × Site m := fun x ↦ (x.1, if x.2 then p - unit m x.1 else p)
  have h : (univ.filter fun c : Fin 4 × Site m ↦ blockPair L c.1 c.2 w) ⊆ univ.image f := fun c hc ↦ by
    rcases blockIdx_of_blockPair hL (mem_filter.1 hc).2 with h | h
    · exact mem_image.2 ⟨(c.1, false), mem_univ _, Prod.ext rfl (funext h)⟩
    · refine mem_image.2 ⟨(c.1, true), mem_univ _, Prod.ext rfl ?_⟩
      have h' : p = c.2 + unit m c.1 := funext h
      simp [f, h']
  exact (card_le_card h).trans (card_image_le.trans (by simp))

open Form1 in
/-- **The sum of the squares of the norms on the blocks**. -/
theorem sum_blockNorm_sq_le (hL : Odd L) (cs : Finset (Fin 4 × Site m)) (Y : Form1 N (L * m)) :
    ∑ c ∈ cs, blockNorm L c Y ^ 2 ≤ 8 * ∑ b : Fin 4 × Site (L * m), ‖Y b.1 b.2‖ ^ 2 := by
  classical
  calc ∑ c ∈ cs, blockNorm L c Y ^ 2 ≤ ∑ c, blockNorm L c Y ^ 2 := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ ↦ sq_nonneg _
    _ ≤ ∑ c : Fin 4 × Site m, ∑ b : Fin 4 × Site (L * m), if blockPair L c.1 c.2 b.2 then ‖Y b.1 b.2‖ ^ 2 else 0 := by
        refine sum_le_sum fun c _ ↦ (norm_sq_le_sum_norm_sq (Form1.restrictOn (blockPair L c.1 c.2) Y)).trans (sum_le_sum fun b _ ↦ ?_)
        by_cases hb : (b.1, b.2) ∈ Form1.bondsIn (blockPair L c.1 c.2)
        · rw [restrictOn_apply_of_mem Y hb, ite_eq_left hb.1]
        · rw [restrictOn_apply_of_notMem Y hb, norm_zero, zero_pow two_ne_zero]
          split_ifs <;> positivity
    _ = ∑ b : Fin 4 × Site (L * m), ((univ.filter fun c : Fin 4 × Site m ↦ blockPair L c.1 c.2 b.2).card : ℝ) * ‖Y b.1 b.2‖ ^ 2 := by
        rw [sum_comm]
        exact sum_congr rfl fun b _ ↦ by rw [← sum_filter, sum_const, nsmul_eq_mul]
    _ ≤ ∑ b : Fin 4 × Site (L * m), 8 * ‖Y b.1 b.2‖ ^ 2 := by
        gcongr with b
        exact_mod_cast card_filter_blockPair_le hL b.2
    _ = _ := (mul_sum _ _ _).symm

variable [NeZero N] {G : GaugeGroup N} {r : ℝ} {S : CoordinateSets L m} {F V : Config N (L * m)}

omit [NeZero N] in
/-- **The sum of `hμ` over the bonds**, with a power `p ≥ 1`. -/
theorem IsCoordinateSetting.sum_norm_unitH_pow_le (hS : IsCoordinateSetting G r S F V) (hr : G.IsLogRadius r) (hL : Odd L) (hm : 2 ≤ m) {p : ℕ} (hp : p ≠ 0) (μ : Form1 N m) :
    ∑ b : Fin 4 × Site (L * m), ‖unitH r L V S.coarse μ b.1 b.2‖ ^ p ≤ (2 * (L : ℝ) ^ 3) ^ p * ∑ c ∈ S.coarse, ‖μ c.1 c.2‖ ^ p := by
  classical
  calc ∑ b : Fin 4 × Site (L * m), ‖unitH r L V S.coarse μ b.1 b.2‖ ^ p
      = ∑ b ∈ S.coarse.image (unitCentralBond L), ‖unitH r L V S.coarse μ b.1 b.2‖ ^ p := by
        refine (sum_subset (subset_univ _) fun b _ hb ↦ ?_).symm
        rw [unitH_apply_of_forall_ne (fun c hc he ↦ hb (mem_image.2 ⟨c, hc, he⟩)), norm_zero, zero_pow hp]
    _ = ∑ c ∈ S.coarse, ‖unitH r L V S.coarse μ (unitCentralBond L c).1 (unitCentralBond L c).2‖ ^ p := sum_image fun _ _ _ _ h ↦ unitCentralBond_injective hL h
    _ ≤ ∑ c ∈ S.coarse, (2 * (L : ℝ) ^ 3) ^ p * ‖μ c.1 c.2‖ ^ p := by
        refine sum_le_sum fun c hc ↦ ?_
        obtain ⟨u, A, h⟩ := hS.near c hc
        rw [unitH_apply_unitCentralBond hL hc, ← mul_pow]
        gcongr
        exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right (norm_inverse_unitQc_le hr hL hm h unitNearRadius_le_two_mul) (norm_nonneg _))
    _ = _ := (mul_sum _ _ _).symm

omit [NeZero N] in
/-- **The square sum of `C B`**. -/
theorem IsCoordinateSetting.sum_norm_unitProj_sq_le (hS : IsCoordinateSetting G r S F V) (hr : G.IsLogRadius r) (hL : Odd L) (hm : 2 ≤ m) (B : Form1 N (L * m)) :
    ∑ b : Fin 4 × Site (L * m), ‖unitProj r L V S.coarse B b.1 b.2‖ ^ 2 ≤ (2 + 2 * ((2 * (L : ℝ) ^ 3) ^ 2 * (8 / unitRadius r L ^ 2))) * ∑ b : Fin 4 × Site (L * m), ‖B b.1 b.2‖ ^ 2 := by
  have h0 := unitRadius_pos hr.pos hL.pos
  have h1 : ∑ c ∈ S.coarse, ‖((L : ℂ) • unitQ r L V B) c.1 c.2‖ ^ 2 ≤ (8 / unitRadius r L ^ 2) * ∑ b : Fin 4 × Site (L * m), ‖B b.1 b.2‖ ^ 2 := by
    calc ∑ c ∈ S.coarse, ‖((L : ℂ) • unitQ r L V B) c.1 c.2‖ ^ 2 ≤ ∑ c ∈ S.coarse, (1 / unitRadius r L ^ 2) * blockNorm L c B ^ 2 := by
          refine sum_le_sum fun c hc ↦ ?_
          obtain ⟨u, A, h⟩ := hS.near c hc
          calc ‖((L : ℂ) • unitQ r L V B) c.1 c.2‖ ^ 2 ≤ (blockNorm L c B / unitRadius r L) ^ 2 := by gcongr; exact WilsonLoop.norm_unitQ_apply_le hr hL hm h B
            _ = _ := by rw [div_pow]; ring
      _ = (1 / unitRadius r L ^ 2) * ∑ c ∈ S.coarse, blockNorm L c B ^ 2 := (mul_sum _ _ _).symm
      _ ≤ (1 / unitRadius r L ^ 2) * (8 * ∑ b : Fin 4 × Site (L * m), ‖B b.1 b.2‖ ^ 2) := by gcongr; exact sum_blockNorm_sq_le hL _ B
      _ = _ := by ring
  calc ∑ b : Fin 4 × Site (L * m), ‖unitProj r L V S.coarse B b.1 b.2‖ ^ 2
      ≤ ∑ b : Fin 4 × Site (L * m), (2 * ‖B b.1 b.2‖ ^ 2 + 2 * ‖unitH r L V S.coarse ((L : ℂ) • unitQ r L V B) b.1 b.2‖ ^ 2) := by
        refine sum_le_sum fun b _ ↦ ?_
        rw [unitProj_apply, Pi.sub_apply, Pi.sub_apply]
        have h2 := norm_sub_le (B b.1 b.2) (unitH r L V S.coarse ((L : ℂ) • unitQ r L V B) b.1 b.2)
        have h3 := pow_le_pow_left₀ (norm_nonneg _) h2 2
        have h4 := sq_nonneg (‖B b.1 b.2‖ - ‖unitH r L V S.coarse ((L : ℂ) • unitQ r L V B) b.1 b.2‖)
        linarith only [h3, h4]
    _ = 2 * ∑ b : Fin 4 × Site (L * m), ‖B b.1 b.2‖ ^ 2 + 2 * ∑ b : Fin 4 × Site (L * m), ‖unitH r L V S.coarse ((L : ℂ) • unitQ r L V B) b.1 b.2‖ ^ 2 := by
        rw [sum_add_distrib, mul_sum, mul_sum]
    _ ≤ 2 * ∑ b : Fin 4 × Site (L * m), ‖B b.1 b.2‖ ^ 2 + 2 * ((2 * (L : ℝ) ^ 3) ^ 2 * ((8 / unitRadius r L ^ 2) * ∑ b : Fin 4 × Site (L * m), ‖B b.1 b.2‖ ^ 2)) := by
        gcongr
        exact (hS.sum_norm_unitH_pow_le hr hL hm two_ne_zero _).trans (by gcongr)
    _ = _ := by ring

omit [NeZero N] in
/-- A field on the block lattice with a quadratic bound on the blocks. -/
theorem IsCoordinateSetting.sum_norm_unitH_le_of_sq (hS : IsCoordinateSetting G r S F V) (hr : G.IsLogRadius r) (hL : Odd L) (hm : 2 ≤ m) {μ : Form1 N m} {X : Form1 N (L * m)} {K : ℝ} (hK : 0 ≤ K)
    (hμ : ∀ c ∈ S.coarse, ‖μ c.1 c.2‖ ≤ K * blockNorm L c X ^ 2) :
    ∑ b : Fin 4 × Site (L * m), ‖unitH r L V S.coarse μ b.1 b.2‖ ≤ 2 * (L : ℝ) ^ 3 * (K * 8) * ∑ b : Fin 4 × Site (L * m), ‖X b.1 b.2‖ ^ 2 := by
  have h := hS.sum_norm_unitH_pow_le hr hL hm one_ne_zero μ
  simp only [pow_one] at h
  calc _ ≤ 2 * (L : ℝ) ^ 3 * ∑ c ∈ S.coarse, ‖μ c.1 c.2‖ := h
    _ ≤ 2 * (L : ℝ) ^ 3 * ∑ c ∈ S.coarse, K * blockNorm L c X ^ 2 := by gcongr with c hc; exact hμ c hc
    _ = 2 * (L : ℝ) ^ 3 * (K * ∑ c ∈ S.coarse, blockNorm L c X ^ 2) := by rw [← mul_sum]
    _ ≤ 2 * (L : ℝ) ^ 3 * (K * (8 * ∑ b : Fin 4 × Site (L * m), ‖X b.1 b.2‖ ^ 2)) := by gcongr; exact sum_blockNorm_sq_le hL _ X
    _ = _ := by ring

/-- **The sum of `hD̃(X)`** for `‖X‖_∞ ≤ a₇`. -/
theorem IsCoordinateSetting.sum_norm_unitH_unitD_le (hS : IsCoordinateSetting G r S F V) (hr : G.IsLogRadius r) (hL : Odd L) (hm : 2 ≤ m) {X : Form1 N (L * m)} (hX : ‖X‖ ≤ unitFixedRadius r L) :
    ∑ b : Fin 4 × Site (L * m), ‖unitH r L V S.coarse (unitD r L V X) b.1 b.2‖ ≤ 2 * (L : ℝ) ^ 3 * (unitConst r L * 8) * ∑ b : Fin 4 × Site (L * m), ‖X b.1 b.2‖ ^ 2 :=
  hS.sum_norm_unitH_le_of_sq hr hL hm (unitConst_pos hr.pos hL.pos).le fun c hc ↦
    let ⟨_, _, h⟩ := hS.near c hc
    WilsonLoop.norm_unitD_apply_le hr hL hm h ((blockNorm_le_norm c X).trans hX)

/-- **The sum of `hC̃^{(2)}(X)`**. -/
theorem IsCoordinateSetting.sum_norm_unitH_unitC2_le (hS : IsCoordinateSetting G r S F V) (hr : G.IsLogRadius r) (hL : Odd L) (hm : 2 ≤ m) (X : Form1 N (L * m)) :
    ∑ b : Fin 4 × Site (L * m), ‖unitH r L V S.coarse (unitC2 r L V X) b.1 b.2‖ ≤ 2 * (L : ℝ) ^ 3 * (8 / unitRadius r L ^ 2 * 8) * ∑ b : Fin 4 × Site (L * m), ‖X b.1 b.2‖ ^ 2 :=
  hS.sum_norm_unitH_le_of_sq hr hL hm (by have := unitRadius_pos hr.pos hL.pos; positivity) fun c hc ↦
    let ⟨_, _, h⟩ := hS.near c hc
    (WilsonLoop.norm_unitC2_apply_le hr hL hm h X).trans_eq (by ring)

omit [NeZero m] [NeZero N] in
/-- **`hC̃^{(2)}` preserves `𝔤`** in a real setting. -/
theorem IsRealCoordinateSetting.unitH_unitC2_mem_lie [CompactSpace G.carrier] (hS : IsRealCoordinateSetting G r S F V) (hG : G.LieInput) (hr : G.IsLogRadius r) (hL : Odd L) (hm : 2 ≤ m) {X : Form1 N (L * m)}
    (hX : ∀ σ w, X σ w ∈ G.lie) (σ : Fin 4) (w : Site (L * m)) : unitH r L V S.coarse (unitC2 r L V X) σ w ∈ G.lie := by
  refine (hS.isRealUnitAverage hG hr hL hm).unitH_apply_mem_lie hG (fun c hc ↦ ?_) σ w
  obtain ⟨u, A, h⟩ := hS.near c hc
  have h0 := unitRadius_pos hr.pos hL.pos
  have h1 : Tendsto (fun t : ℝ ↦ ‖(t : ℂ)‖ * blockNorm L c X) (𝓝 0) (𝓝 0) :=
    ((Complex.continuous_ofReal.norm).mul continuous_const).tendsto' 0 0 (by simp)
  have h2 := RetainedUnit.secondPart_mem_of_eventually_ofReal_smul (S := GaugeGroup.lieSubmodule hG) hG.isClosed_lie (fun B ↦ unitC r L V B c.1 c.2) X (by
    filter_upwards [h1.eventually (gt_mem_nhds h0)] with t ht
    exact WilsonLoop.unitC_apply_mem_lie hG hr hL hm h (hS.valuedIn_lie hr hL hc h) (fun σ w _ _ ↦ (GaugeGroup.lieSubmodule hG).smul_mem t (hX σ w)) (by rwa [blockNorm_smul]))
  have h3 : unitC2 r L V X c.1 c.2 = RetainedUnit.secondPart (fun B ↦ unitC r L V B c.1 c.2) X := by
    rw [unitC2, iteratedFDeriv_two_apply]
    rfl
  rw [h3]
  exact h2

end CoreLean.WilsonLoop

end
