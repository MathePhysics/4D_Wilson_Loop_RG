module

public import CoreLean.WilsonLoop.Core.StraightLiftBounds
import CoreLean.WilsonLoop.Core.StraightLiftConfig
import CoreLean.WilsonLoop.Core.TwoLatticeProducts
import CoreLean.WilsonLoop.ForMathlib.Algebra.GroupWithZero.Units.Basic
import CoreLean.WilsonLoop.Lattice.ConfigHol

/-!
# Locality and estimates for the lift of one-forms

## Main statements

* `straightLift_gauge` transfers the cube-gauge calculations to the original field.
* `straightLift_mem_supportedOn` gives support on the blocks of the retained sites.
* `straightLift_apply_congr` and `straightLift_eq_top_of_support` give range and torus agreement.
* `exists_norm_lift_defect_le` bounds the remainder in the second difference.
* `exists_norm_straightLiftT_le` bounds the transpose on the three-spacing neighbourhood.

## Implementation notes

The two boxes read by a term of the product meet at a fine site. Their first ends are
at most one coarse step apart in each coordinate, including for transverse terms.
We compare the transports before adding the error of the relative average.
A single-bond test and the volume ratio give the transpose estimate.

## References

Supplement, `lem:form-lift`(ii), (iv), `eq:lift-defect`, `lem:average-square` and
Core, `prop:relative-average`(v).
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator Matrix
open Finset
noncomputable section
namespace CoreLean.MultiscaleAverages
open RelativeAverage BlockPaths LatticePaths AxialReference ConcretePairing AverageHolo
  RegularAverages RetainedUnit BlockHolonomies LatticeKappa Blocks
variable {N h m k j : ℕ}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => nn h m k j
local notation "Coarse" => nn h m k (j + 1)
local notation "Lc" => ((2 * h + 1 : ℕ) : ℂ)
local notation "Ln" => (2 * h + 1)
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

section

variable (V : Config N (nn h m k j)) (hj : j < k) (D : Site (nn h m k (j + 1)) → Prop)
  {X Y : Form1 N (nn h m k (j + 1))}

/-- On the retained bonds conjugation commutes even with the total inverse
(Supplement, `lem:form-lift`(i), Core, `prop:relative-average`(ii)). -/
theorem faceInv_gauge (u : Site Fine → GLN) (μ : Fin 4) (y : Site Coarse)
    (hn : 4 * h + 4 ≤ Fine) (hu : ∀ z, IsU (u z))
    (hg : GoodAt V (up h m k j y) h) (hg' : GoodAt V (cPlus (up h m k j y) μ h) h)
    (hl : LoopsGood V (up h m k j y) μ h) (W : Mat) :
    faceInv (V.gauge u) μ y hj (Ad (u (up h m k j y)) W) =
      Ad (u (up h m k j y)) (faceInv V μ y hj W) := by
  let g := u (up h m k j y)
  let a : (Mat →L[ℂ] Mat)ˣ :=
    ⟨AdL g, AdL g⁻¹, ContinuousLinearMap.ext fun Z ↦ by
      change Ad g (Ad g⁻¹ Z) = Z
      rw [← Ad_mul, mul_inv_cancel, Ad_one],
      ContinuousLinearMap.ext fun Z ↦ Ad_inv_Ad g Z⟩
  have e : Lc • faceN (V.gauge u) μ y hj = ↑a * (Lc • faceN V μ y hj) * ↑a⁻¹ := by
    refine ContinuousLinearMap.ext fun Z ↦ ?_
    change Lc • faceN (V.gauge u) μ y hj Z =
      Ad g (Lc • faceN V μ y hj (Ad g⁻¹ Z))
    rw [Ad_smul, ← faceN_gauge V u μ y hj hn hu hg hg' hl, ← Ad_mul,
      mul_inv_cancel, Ad_one]
  rw [faceInv, e, Ring.inverse_units_conj, faceInv]
  change Lc • Ad g ((Ring.inverse (Lc • faceN V μ y hj)) (Ad g⁻¹ (Ad g W))) = Ad g (Lc • _)
  rw [Ad_inv_Ad, Ad_smul]
  rfl

/-- Covariance of the lift needs charts only at the retained bonds
(Supplement, `lem:form-lift`(ii), `lem:average-square`). -/
theorem straightLift_gauge (u : Site Fine → GLN) (hn : 4 * h + 4 ≤ Fine)
    (hu : ∀ z, IsU (u z))
    (hreg : ∀ μ y, (μ, y) ∈ Form1.bondsIn D → GoodAt V (up h m k j y) h ∧
      GoodAt V (cPlus (up h m k j y) μ h) h ∧ LoopsGood V (up h m k j y) μ h)
    (X : Form1 N Coarse) :
    straightLift (V.gauge u) hj D (AdF1 (u ∘ up h m k j) X) =
      AdF1 u (straightLift V hj D X) := by
  let v := u ∘ up h m k j
  let F (U : Config N Fine) (Y : Form1 N Coarse) : Form1 N Coarse :=
    fun κ y ↦ faceInv U κ y hj
      (Form1.restrictOn D (Qstep h m k j U (straightStepT U Y) - Y) κ y)
  have he : F (V.gauge u) (AdF1 v X) = AdF1 v (F V X) := by
    funext μ y
    dsimp only [F, v, AdF1, Function.comp_apply]
    by_cases hy : (μ, y) ∈ Form1.bondsIn D
    · obtain ⟨hg, hg', hl⟩ := hreg μ y hy
      have hb (z) (Z : Mat) : ‖Ad (u z) Z‖ ≤ 2 * ‖Z‖ := by
        rw [SupportCont.opNorm_Ad_unitary (hu z)]
        exact le_mul_of_one_le_left (norm_nonneg _) one_le_two
      rw [Form1.restrictOn_apply_of_mem _ hy, Form1.restrictOn_apply_of_mem _ hy,
        Pi.sub_apply, Pi.sub_apply, Pi.sub_apply, Pi.sub_apply,
        straightStepT_gauge V u X, Qstep_apply, Qstep_apply,
        ← faceInv_gauge V hj u μ y hn hu hg hg' hl, Ad_sub]
      exact congrArg (faceInv _ _ _ _) (congrArg (· - Ad (v y) (X μ y))
        (Qlin_gauge u hg hg' hl (hb _) (hb _) (straightStepT V X)))
    · rw [Form1.restrictOn_apply_of_notMem _ hy, Form1.restrictOn_apply_of_notMem _ hy,
        map_zero, map_zero]
      simp [Ad]
  funext ν s
  rw [straightLift_apply]
  change _ - Form1.cutOff _ (straightStepT (V.gauge u) (F (V.gauge u) (AdF1 v X))) ν s =
    Ad (u s) (straightLift V hj D X ν s)
  rw [he, straightStepT_gauge, straightStepT_gauge, straightLift_apply, Ad_sub]
  by_cases hs : CrossesBlock hj ν s
  · rw [Form1.cutOff_apply_of_mem hs, Form1.cutOff_apply_of_mem hs]
    rfl
  · simp [Form1.cutOff_apply_of_notMem hs, AdF1, Ad]

/-- Both fine ends belong to blocks over the coarse support
(Supplement, `lem:form-lift`(ii)). -/
theorem straightStepT_mem_supportedOn (hX : X ∈ Form1.supportedOn D) :
    straightStepT V X ∈ Form1.supportedOn (fun s ↦ D (blockIndex hj s)) := by
  refine Form1.mem_supportedOn_iff_forall.2 fun ν s hs ↦ ?_
  rw [straightStepT_apply V ν hj, sum_eq_zero, smul_zero]
  intro t ht
  rw [Form1.mem_supportedOn_iff_forall.mp hX, map_zero]
  intro hD
  have hb := boxBond_blockIndex_sub hj ν s (mem_range.mp ht)
  have hd {z} (hz : InBoxB (up h m k j (blockIndex hj (s - t • unit _ ν))) h ν z) :
      D (blockIndex hj z) := by
    rcases blockIndex_of_inBoxB hj hz with e | e <;> rw [e]
    · exact hD.1
    · exact hD.2
  exact hs ⟨hd hb.1, hd hb.2⟩

/-- The correction preserves the sharp block support (Supplement, `lem:form-lift`(ii)). -/
theorem straightLift_mem_supportedOn (hX : X ∈ Form1.supportedOn D) :
    straightLift V hj D X ∈ Form1.supportedOn (fun s ↦ D (blockIndex hj s)) := by
  refine Form1.mem_supportedOn_iff_forall.2 fun ν s hs ↦ ?_
  rw [straightLift_apply, Form1.mem_supportedOn_iff_forall.mp
    (straightStepT_mem_supportedOn V hj D hX) ν s hs]
  by_cases hc : CrossesBlock hj ν s
  · rw [Form1.cutOff_apply_of_mem hc, zero_sub, neg_eq_zero]
    refine Form1.mem_supportedOn_iff_forall.mp (straightStepT_mem_supportedOn V hj D
      (Form1.mem_supportedOn_iff_forall.mpr ?_)) ν s hs
    intro κ y hy
    rw [Form1.restrictOn_apply_of_notMem _ hy, map_zero]
  · rw [Form1.cutOff_apply_of_notMem hc, sub_zero]

include hj in
/-- When the two boxes share a site, the first ends differ by at most one coarse step
in each coordinate (Supplement, `eq:lift-defect`). -/
theorem dinf_le_one_of_inBoxB {μ ν : Fin 4} {y w : Site Coarse} {s : Site Fine}
    (hy : InBoxB (up h m k j y) h μ s) (hw : InBoxB (up h m k j w) h ν s) :
    dinf w y ≤ 1 := by
  rcases blockIndex_of_inBoxB hj hy with a | a <;>
    rcases blockIndex_of_inBoxB hj hw with b | b <;> rw [a] at b
  · rw [b, dinf_self]
    omega
  · rw [b, dinf_comm]
    exact dinf_add_unit _ _
  · rw [← b]
    exact dinf_add_unit _ _
  · rw [eq_sub_of_add_eq b.symm]
    refine dinf_le_iff.mpr fun i ↦ ?_
    rw [Pi.sub_apply, Pi.add_apply, sub_right_comm, add_sub_cancel_left]
    simp only [unit, Pi.single_apply]
    split_ifs
    · simp [cd_zero]
    · simpa using cd_intCast_le (N := Coarse) (1 : ℤ)
    · simpa using cd_intCast_le (N := Coarse) (-1 : ℤ)
    · simp [cd_zero]

include hj in
/-- The straight transpose reads only from the lines through the tested bond
(Supplement, `lem:average-square`). -/
theorem straightStepT_apply_congr (ν : Fin 4) (s : Site Fine)
    (he : ∀ w, BoxBond (up h m k j w) h ν ν s → X ν w = Y ν w) :
    straightStepT V X ν s = straightStepT V Y ν s :=
  straightStepT_congr hj he (fun _ _ _ _ _ _ ↦ rfl)

include hj in
/-- The product in Supplement `eq:lift-defect` has first-end range one. -/
theorem Qstep_straightStepT_apply_congr (μ : Fin 4) (y : Site Coarse)
    (he : ∀ ν w, dinf w y ≤ 1 → X ν w = Y ν w) :
    Qstep h m k j V (straightStepT V X) μ y = Qstep h m k j V (straightStepT V Y) μ y := by
  rw [Qstep_apply, Qstep_apply]
  exact Qlin_box' V (four_mul_add_two_le_nn h m k j hj) fun ν s hs ↦
    straightStepT_apply_congr V hj ν s fun w hw ↦ he ν w (dinf_le_one_of_inBoxB hj hs.1 hw.1)

/-- Sharp first-end range of the corrected lift (Supplement, `lem:form-lift`(ii)). -/
theorem straightLift_apply_congr (hn : 4 * h + 4 ≤ Fine) (ν : Fin 4) (s : Site Fine)
    (he : ∀ μ w, dinf w (blockIndex hj s) ≤ 1 → X μ w = Y μ w) :
    straightLift V hj D X ν s = straightLift V hj D Y ν s := by
  have hT : straightStepT V X ν s = straightStepT V Y ν s := by
    apply straightStepT_apply_congr V hj
    intro w hw
    apply he
    rcases blockIndex_of_inBoxB hj hw.1 with e | e
    · rw [e, dinf_self]
      omega
    · rw [e, dinf_comm]
      exact dinf_add_unit _ _
  rw [straightLift_apply, straightLift_apply, hT]
  apply congrArg (straightStepT V Y ν s - ·)
  by_cases hc : CrossesBlock hj ν s
  · rw [Form1.cutOff_apply_of_mem hc, Form1.cutOff_apply_of_mem hc,
      straightStepT_of_crossing V hj hn hc, straightStepT_of_crossing V hj hn hc]
    by_cases hd : (ν, blockIndex hj s) ∈ Form1.bondsIn D
    · rw [Form1.restrictOn_apply_of_mem _ hd, Form1.restrictOn_apply_of_mem _ hd,
        Pi.sub_apply, Pi.sub_apply, Pi.sub_apply, Pi.sub_apply,
        Qstep_straightStepT_apply_congr V hj ν _ he, he ν _ (by simp)]
    · rw [Form1.restrictOn_apply_of_notMem _ hd, Form1.restrictOn_apply_of_notMem _ hd]
  · rw [Form1.cutOff_apply_of_notMem hc, Form1.cutOff_apply_of_notMem hc]

/-- The range `3a₀` in fine units (Supplement, `lem:form-lift`(ii), (iv)). -/
theorem straightLift_apply_congr_of_dinf (hn : 4 * h + 4 ≤ Fine) (ν : Fin 4) (s : Site Fine)
    (he : ∀ μ w, dinf s (up h m k j w) ≤ 3 * Ln → X μ w = Y μ w) :
    straightLift V hj D X ν s = straightLift V hj D Y ν s := by
  refine straightLift_apply_congr V hj D hn ν s fun μ w hw ↦ he μ w ?_
  have e := dinf_triangle s (up h m k j (blockIndex hj s)) (up h m k j w)
  rw [WilsonLoop.dinf_up_up hj, dinf_comm (blockIndex hj s)] at e
  have := WilsonLoop.dinf_up_blockIndex_le hj s
  have := Nat.mul_le_mul_left Ln hw
  omega

/-- Torus agreement for forms supported more than two steps from the complement
(Supplement, `lem:form-lift`(iv)). -/
theorem straightLift_eq_top_of_support
    (hX : ∀ ν w, X ν w ≠ 0 → ∀ z, dinf z w ≤ 2 → D z) :
    straightLift V hj D X = straightLift V hj ⊤ X := by
  refine straightLift_eq_top V hj D X (Form1.restrictOn_eq_self fun μ y hy ↦ ?_)
  have hz (ν w) (hw : dinf w y ≤ 1) : X ν w = 0 := by
    by_contra h
    rw [dinf_comm] at hw
    apply hy
    exact ⟨hX ν w h y (by omega), hX ν w h _ ((dinf_triangle _ y _).trans
      (Nat.add_le_add (dinf_add_unit _ _) hw))⟩
  have e := Qstep_straightStepT_apply_congr V hj (Y := 0) μ y hz
  rw [Pi.sub_apply, Pi.sub_apply, e, map_zero, map_zero, hz μ y (by simp)]
  exact sub_zero _

end

open WilsonLoop

/-- The line bond belongs to the two-block box, including its second end
(Core, `eq:straight-average`). -/
theorem boxBond_line (hj : j < k) (μ : Fin 4) (y : Site Coarse) (x : Pts h)
    {t : ℕ} (ht : t < Ln) :
    BoxBond (up h m k j y) h μ μ (ofs (up h m k j y) (offP h x) + t • unit _ μ) := by
  have e := boxBond_blockIndex_sub hj μ
    (ofs (up h m k j y) (offP h x) + t • unit _ μ) ht
  rwa [add_sub_cancel_right, blockIndex_ofs] at e

/-- The two transport errors in the straight part of Supplement `eq:lift-defect`.
The outer and inner fields may differ, for a unitary extension of the outer field. -/
theorem norm_straightStep_straightStepT_sub_le (hj : j < k) (W V : Config N Fine)
    (X : Form1 N Coarse) (μ : Fin 4) (y : Site Coarse) {α M : ℝ}
    (hα : 0 ≤ α) (ha : 2 ^ 10 * Lr h * α ≤ 1)
    (hW : W.IsGaugeField)
    (hA : ∀ ρ z, BoxBond (up h m k j y) h μ ρ z →
      ∃ A : Mat, W ρ z = expU (Complex.I • A) ∧ ‖A‖ ≤ α)
    (hV : ∀ s, BoxBond (up h m k j y) h μ μ s → ∀ w, BoxBond (up h m k j w) h μ μ s →
      ∀ ρ z, BoxBond (up h m k j w) h μ ρ z →
        IsU (V ρ z) ∧ ∃ A : Mat, V ρ z = expU (Complex.I • A) ∧ ‖A‖ ≤ α)
    (hX : ∀ w, dinf w y ≤ 1 → ‖X μ w‖ ≤ M) :
    ‖straightStep W (straightStepT V X) μ y - Qstep h m k j 1 (straightStepT 1 X) μ y‖ ≤
      32 * Lr h * α * M := by
  have back (s) (hs : BoxBond (up h m k j y) h μ μ s) :
      ‖straightStepT V X μ s - straightStepT 1 X μ s‖ ≤ 16 * Lr h * α * M := by
    rw [straightStepT_apply V μ hj, straightStepT_one, QstepT_one_apply hj,
      ← smul_sub, ← sum_sub_distrib]
    refine norm_inv_smul_sum_le (Nat.succ_pos _) (card_range _) fun t ht ↦ ?_
    have hb := boxBond_blockIndex_sub hj μ s (mem_range.mp ht)
    have hv := hV s hs _ hb
    refine (norm_lineBack_sub_le V hj μ _ hα ha (fun ρ z hz ↦ (hv ρ z hz).1)
      (fun ρ z hz ↦ (hv ρ z hz).2) (mem_range.mp ht) _).trans ?_
    exact mul_le_mul_of_nonneg_left (hX _ (dinf_le_one_of_inBoxB hj hs.1 hb.1))
      (by have := Lr_pos h; positivity)
  rw [← straightStep_one, straightStep_apply, straightStep_apply, ← smul_sub,
    norm_smul, norm_inv, Complex.norm_natCast, inv_mul_le_iff₀ (Lr_pos h)]
  simp only [Q0L, _root_.smul_apply, _root_.sum_apply, ContinuousLinearMap.comp_apply,
    AdL_apply, evalL_apply, ← Nat.cast_pow, Config.hol_one, Ad_one]
  rw [← smul_sub, ← sum_sub_distrib]
  refine norm_inv_smul_sum_le (by positivity) (by simp [Pts]) fun x _ ↦ ?_
  rw [← smul_sub, ← sum_sub_distrib]
  refine norm_inv_smul_sum_le (card_ords_pos _) card_univ fun Γ _ ↦ ?_
  rw [← sum_sub_distrib]
  refine (norm_sum_le_of_le _ (n := fun _ ↦ 32 * Lr h * α * M) fun t ht ↦ ?_).trans_eq
    (by rw [sum_const, card_range, nsmul_eq_mul])
  have hs := boxBond_line hj μ y x (mem_range.mp ht)
  have hu := hol_isU hW (pathGb (up h m k j y) μ h x Γ t)
  have hb := norm_hol_pathGb_sub_one_le W μ y hj hα ha hA x Γ (mem_range.mp ht)
  have hT := norm_straightStepT_apply_le V hj μ _ (X := X)
    (fun w hw ρ z hz ↦ (hV _ hs w hw ρ z hz).1)
    (fun w hw ↦ hX w (dinf_le_one_of_inBoxB hj hs.1 hw.1))
  apply (norm_sub_le_norm_sub_add_norm_sub _
    (straightStepT V X μ (ofs (up h m k j y) (offP h x) + t • unit _ μ)) _).trans
  have he := (norm_Ad_sub_le_of_isU hu _).trans
    (mul_le_mul (mul_le_mul_of_nonneg_left hb zero_le_two) hT (norm_nonneg _)
      (by have := Lr_pos h; positivity))
  linarith only [he, back _ hs]

/-- The error in the second-difference formula of Supplement `eq:lift-defect`.
The parameter `α` includes the fine to reference spacing ratio. Only the boxes
of bonds reading the test box need to be in the cube gauge. -/
theorem exists_norm_lift_defect_le (N h : ℕ) :
    ∃ c C₁ : ℝ, 0 < c ∧ 0 ≤ C₁ ∧ ∀ {m k j : ℕ}, j < k → 4 * h + 4 ≤ nn h m k j →
      ∀ (V : Config N (nn h m k j)) (X : Form1 N (nn h m k (j + 1)))
        (μ : Fin 4) (y : Site (nn h m k (j + 1))) {α ω M : ℝ},
      0 ≤ α → 0 ≤ ω → ω ≤ c → 2 ^ 10 * Lr h * α ≤ 1 →
      (∀ ν s, BoxBond (up h m k j y) h μ ν s → ∀ w, BoxBond (up h m k j w) h ν ν s →
        ∀ ρ z, BoxBond (up h m k j w) h ν ρ z →
          IsU (V ρ z) ∧ ∃ A : Matrix (Fin N) (Fin N) ℂ, V ρ z = expU (Complex.I • A) ∧ ‖A‖ ≤ α) →
      (∀ ρ ν z, PlaqIn (boxR (up h m k j y) (loD h) (hiD h μ μ)) ρ ν z →
        hs ((plaq V ρ ν z : Matrix (Fin N) (Fin N) ℂ) - 1) ≤ ω) →
      (∀ ν w, dinf w y ≤ 2 → ‖X ν w‖ ≤ M) →
      ‖Qstep h m k j V (straightStepT V X) μ y - X μ y -
        ((((2 * h + 1 : ℕ) : ℂ) ^ 2 - 1) / (6 * ((2 * h + 1 : ℕ) : ℂ) ^ 2)) •
          ((X μ (y + unit _ μ) - X μ y) + (X μ (y - unit _ μ) - X μ y))‖ ≤
        (64 * Lr h * α + 2 * C₁ * ω) * M := by
  classical
  obtain ⟨c, C, _, _, _, hc, hC, -, -, -, H⟩ := relative_average_box_uniform (N := N) h
  have hL := Lr_pos h
  refine ⟨c, C / Lr h, hc, by positivity, ?_⟩
  intro m k j hj hn V X μ y α ω M hα hω hωc ha hv hp hX
  have hs := boxBond_line hj μ y 0 (Nat.zero_lt_succ (2 * h) : 0 < 2 * h + 1)
  have hU := hv μ _ hs y hs
  obtain ⟨W, he, hW, hP⟩ := exists_config_eq_on_boxBond (by omega) IsU.one
    (fun ρ z hz ↦ (hU ρ z hz).1) hp
  have hA (ρ z) (hz : BoxBond (up h m k j y) h μ ρ z) :
      ∃ A : Matrix (Fin N) (Fin N) ℂ, W ρ z = expU (Complex.I • A) ∧ ‖A‖ ≤ α := by
    rw [← he ρ z hz]
    exact (hU ρ z hz).2
  have hM := (norm_nonneg _).trans (hX μ y (by simp))
  have hB (ν s) (hs : BoxBond (up h m k j y) h μ ν s) : ‖straightStepT V X ν s‖ ≤ M :=
    norm_straightStepT_apply_le V hj ν s (fun w hw ρ z hz ↦ (hv ν s hs w hw ρ z hz).1)
      (fun w hw ↦ hX ν w ((dinf_le_one_of_inBoxB hj hs.1 hw.1).trans one_le_two))
  have hE := (H μ W hW hn (up h m k j y) ω 0 hω le_rfl hωc hc.le hP 0
    (fun _ _ _ ↦ by simp) (straightStepT V X)).1
  rw [RelativeAverage.moveC_zero, add_zero] at hE
  have hE' := hE.trans (mul_le_mul_of_nonneg_left (norm_restrictF_box_le hM hB) (by positivity))
  rw [sub_sub, ← Qstep_straightStepT_one_apply hj]
  have hst := norm_straightStep_straightStepT_sub_le hj W V X μ y hα ha hW hA (hv μ)
    (fun w hw ↦ hX μ w (hw.trans one_le_two))
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    ((add_le_add (b := (Lr h)⁻¹ * (C * ω * M)) ?_ hst).trans ?_)
  · rw [Qstep_apply, Qlin_congr (by omega) he (B' := straightStepT V X) (fun _ _ _ ↦ rfl),
      straightStep_apply]
    have hL' : ((2 * h + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    rw [← inv_smul_smul₀ hL' (Qlin W _ _ _ _), ← smul_sub, norm_smul, norm_inv,
      Complex.norm_natCast]
    exact mul_le_mul_of_nonneg_left hE' (by positivity)
  · have e : (Lr h)⁻¹ * (C * ω * M) = C / Lr h * ω * M := by ring
    rw [e]
    have := mul_nonneg (mul_nonneg (div_nonneg hC hL.le) hω) hM
    have := mul_nonneg (mul_nonneg hL.le hα) hM
    linarith

/-- Transfer a local one-bond estimate to the transpose at the volume ratio
of Supplement `lem:form-lift`(ii). -/
theorem norm_stepTranspose_le_of_range (T : Form1 N Coarse →ₗ[ℂ] Form1 N Fine)
    (μ : Fin 4) (y : Site Coarse) {C M : ℝ} (hC : 0 ≤ C) (hM : 0 ≤ M)
    (hT : ∀ (Z : Mat) ν s, ‖T (single1 μ y Z) ν s‖ ≤ C * ‖Z‖)
    (hz : ∀ (Z : Mat) ν s, ¬dinf s (up h m k j y) ≤ 3 * Ln → T (single1 μ y Z) ν s = 0)
    (g : Form1 N Fine) (hg : ∀ ν s, dinf s (up h m k j y) ≤ 3 * Ln → ‖g ν s‖ ≤ M) :
    ‖stepTranspose Lc⁻¹ T g μ y‖ ≤ N * (4 * 7 ^ 4 * C * M) := by
  classical
  let cells := Cubes.enlargeIter (3 * Ln) {up h m k j y}
  have hc : (#cells : ℝ) ≤ (7 * Lr h) ^ 4 := by
    have e : #cells ≤ (7 * Ln) ^ 4 := by
      refine (Cubes.card_enlargeIter_le_two_mul_add_one _ _).trans ?_
      rw [card_singleton, mul_one]
      exact Nat.pow_le_pow_left (by omega) _
    exact_mod_cast e
  have hmem {s : Site Fine} : s ∈ cells ↔ dinf s (up h m k j y) ≤ 3 * Ln := by
    rw [Cubes.mem_enlargeIter]
    simp only [mem_singleton, exists_eq_left]
    exact Cubes.near_comm
  refine (norm_stepTranspose_apply_le (r := Lc⁻¹) (T := T) (S := cells) hC hT
    (fun Z ν s hs ↦ hz Z ν s (mt hmem.mpr hs)) (fun ν s hs ↦ hg ν s (hmem.mp hs))).trans ?_
  rw [norm_inv, Complex.norm_natCast]
  have := Lr_pos h
  calc
    _ ≤ N * ((Lr h)⁻¹ ^ 4 * (4 * ((7 * Lr h) ^ 4 * (C * M)))) := by gcongr
    _ = _ := by field_simp

/-- The local transpose bound of Supplement `lem:form-lift`(ii), (iv).
Only the retained bonds one coarse step away require the face and plaquette bounds. -/
theorem exists_norm_straightLiftT_le (N h : ℕ) :
    ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ {m k j : ℕ} (hj : j < k), 4 * h + 4 ≤ nn h m k j →
      ∀ (V : Config N (nn h m k j)) (D : Site (nn h m k (j + 1)) → Prop)
        (g : Form1 N (nn h m k j)) (μ : Fin 4) (y : Site (nn h m k (j + 1))) {M : ℝ},
      V.IsGaugeField →
      (∀ ν w, (ν, w) ∈ Form1.bondsIn D → dinf y w ≤ 1 →
        ‖((2 * h + 1 : ℕ) : ℂ) • faceN V ν w hj - 1‖ ≤ 1 / 8 ∧
        ∀ ρ σ z, PlaqIn (boxR (up h m k j w) (loD h) (hiD h ν ν)) ρ σ z →
          hs ((plaq V ρ σ z : Matrix (Fin N) (Fin N) ℂ) - 1) ≤ c) →
      (∀ ν s, dinf s (up h m k j y) ≤ 3 * (2 * h + 1) → ‖g ν s‖ ≤ M) →
      ‖straightLiftT V hj D g μ y‖ ≤ C * M := by
  classical
  obtain ⟨c, _, C, _, _, hc, -, hC, -, -, H⟩ := relative_average_box_uniform (N := N) h
  have hL : 1 ≤ Lr h := by exact_mod_cast Nat.succ_pos (2 * h)
  let B := 1 + 2 * Lr h * (C + 1)
  have hB : 0 ≤ B := by unfold B; positivity
  refine ⟨c, N * (4 * 7 ^ 4 * B), hc, by positivity, ?_⟩
  intro m k j hj hn V D g μ y M hV hlocal hg
  have hM := (norm_nonneg _).trans (hg μ (up h m k j y) (by simp))
  rw [mul_assoc (N : ℝ)]
  refine norm_stepTranspose_le_of_range (straightLift V hj D) μ y hB hM ?_ ?_ g hg
  · intro Z ν s
    let X := single1 μ y Z
    have hT (ρ z) : ‖straightStepT V X ρ z‖ ≤ ‖Z‖ :=
      norm_straightStepT_apply_le V hj ρ z (fun _ _ σ b _ ↦ hV σ b)
        (fun w _ ↦ norm_single1_apply_le μ y Z ρ w)
    rw [straightLift_apply]
    unfold B
    rw [add_mul, one_mul, mul_assoc (2 * Lr h)]
    refine (norm_sub_le _ _).trans (add_le_add (hT ν s) ?_)
    by_cases hs : CrossesBlock hj ν s
    · rw [Form1.cutOff_apply_of_mem hs]
      refine norm_straightStepT_apply_le V hj ν s (fun _ _ σ z _ ↦ hV σ z) ?_
      intro w _
      by_cases hw : (ν, w) ∈ Form1.bondsIn D
      · rw [Form1.restrictOn_apply_of_mem _ hw, Pi.sub_apply, Pi.sub_apply]
        by_cases hd : dinf y w ≤ 1
        · obtain ⟨hN, hP⟩ := hlocal ν w hw hd
          have he := (H ν V hV hn (up h m k j w) c 0 hc.le le_rfl le_rfl hc.le hP 0
            (fun _ _ _ ↦ by simp) (straightStepT V X)).2.1
          rw [RelativeAverage.moveC_zero, norm_smul, Complex.norm_natCast] at he
          have hq := (le_mul_of_one_le_left (norm_nonneg _) hL).trans
            (he.trans (mul_le_mul_of_nonneg_left
              (norm_restrictF_box_le (norm_nonneg Z) (fun ρ z _ ↦ hT ρ z)) hC))
          refine (norm_faceInv_le V ν w hN _).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
          rw [add_mul, one_mul]
          exact norm_sub_le_of_le hq (norm_single1_apply_le μ y Z ν w)
        · have hz (ρ z) (hz : dinf z w ≤ 1) : single1 μ y Z ρ z = 0 :=
            (single1_apply μ y Z ρ z).trans (ite_eq_right fun ⟨_, e⟩ ↦ hd (e ▸ hz))
          rw [Qstep_straightStepT_apply_congr V hj (X := X) (Y := 0) ν w hz,
            hz ν w (by simp), map_zero, map_zero, Pi.zero_apply, Pi.zero_apply, sub_zero,
            map_zero, norm_zero]
          positivity
      · rw [Form1.restrictOn_apply_of_notMem _ hw, map_zero, norm_zero]
        positivity
    · rw [Form1.cutOff_apply_of_notMem hs, norm_zero]
      positivity
  · intro Z ν s hs
    rw [straightLift_apply_congr_of_dinf V hj D (Y := 0) hn ν s, map_zero]
    · rfl
    exact fun ρ z hz ↦ (single1_apply μ y Z ρ z).trans
      (ite_eq_right fun ⟨_, e⟩ ↦ hs (e ▸ hz))

end CoreLean.MultiscaleAverages
