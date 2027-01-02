module

public import CoreLean.WilsonLoop.Core.StraightLiftPerturbation

/-!
# Locality of the corrected straight lift

The torus lift of Supplement `lem:form-lift`(iv) reads the gauge field only near the coarse bonds
which carry its argument. By duality the value of the transposed lift at a coarse bond reads the
gauge field only near this bond. So the estimates of the transposed lift at a gauge field near `1`
apply in a gauge which is adapted to one site.

## Main statements

* `straightStepT_congr`: the straight transpose at one fine bond.
* `Qstep_straightStepT_congr`: the product `P = Q₁ 𝒯` at one coarse bond.
* `straightLift_congr_config`: the lift, with any cut, of a form carried near one site.
* `stepTranspose_apply_congr`: a value of a transpose reads the images of the forms carried by one
  bond.
* `straightLiftT_congr_config_of_dinf`: the transposed lift, with the radius `9h + 3`.
* `straightLiftT_congr_config`: the same with the radius `5L`.
* `stepTranspose_apply_congr_form`, `straightLiftT_congr_form`: the values of a transpose and of the
  transposed lift read their argument near the bond only.

## Implementation notes

A site of the box of a coarse bond is within `3h + 1` of its first end. The correction term
of the lift passes through three such boxes. This gives the radius `9h + 3 < 5L`.

The statements do not ask that the gauge field is near `1` or that the face blocks are invertible:
the inverse `faceInv` is a function of the block, and the blocks at the two gauge fields are equal.

## References

Supplement `lem:form-lift`(ii), (iv), `eq:lift-defect`, `lem:change-of-base`(iii).
Core `prop:relative-average`(i).
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator Matrix
open Finset

noncomputable section

namespace CoreLean.MultiscaleAverages

open RelativeAverage LatticePaths ConcretePairing RetainedUnit LatticeKappa Blocks

variable {N h m k j : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => nn h m k j
local notation "Coarse" => nn h m k (j + 1)

/-! ### The straight transpose and the product -/

/-- **Locality of the straight transpose** (Supplement `lem:form-lift`(ii)): its value at a fine
bond reads the form at the coarse bonds whose boxes contain this bond, and the gauge field on
those boxes at which the form does not vanish. -/
theorem straightStepT_congr (hj : j < k) {V V' : Config N Fine} {Z Z' : Form1 N Coarse}
    {μ : Fin 4} {s : Site Fine}
    (hZ : ∀ y, BoxBond (up h m k j y) h μ μ s → Z μ y = Z' μ y)
    (hV : ∀ y, BoxBond (up h m k j y) h μ μ s → Z μ y ≠ 0 →
      ∀ ν z, BoxBond (up h m k j y) h μ ν z → V ν z = V' ν z) :
    straightStepT V Z μ s = straightStepT V' Z' μ s := by
  rw [straightStepT_apply V μ hj, straightStepT_apply V' μ hj]
  congr 1
  refine sum_congr rfl fun t ht ↦ ?_
  have hb := boxBond_blockIndex_sub hj μ s (mem_range.1 ht)
  rw [← hZ _ hb]
  by_cases h₀ : Z μ (blockIndex hj (s - t • unit _ μ)) = 0
  · rw [h₀, map_zero, map_zero]
  · rw [lineBack_congr hj (mem_range.1 ht).le (hV _ hb h₀)]

/-- The two ends of a bond of the box of a coarse bond, within `r` of a site if the first end of
the coarse bond is within `r - (3h + 1)` of it. -/
theorem dinf_le_of_boxBond_up {μ ν : Fin 4} {y : Site Coarse} {z c : Site Fine} {r ρ : ℕ}
    (hy : dinf (up h m k j y) c ≤ r) (hr : r + (3 * h + 1) ≤ ρ)
    (hz : BoxBond (up h m k j y) h μ ν z) : dinf z c ≤ ρ ∧ dinf (z + unit _ ν) c ≤ ρ := by
  have h₁ := dinf_le_of_inBoxB_up hz.1
  have h₂ := dinf_le_of_inBoxB_up hz.2
  have h₃ := dinf_triangle z (up h m k j y) c
  have h₄ := dinf_triangle (z + unit _ ν) (up h m k j y) c
  omega

/-- Agreement on the bonds of a ball gives agreement on the boxes well inside it. -/
theorem eq_of_boxBond_up {V V' : Config N Fine} {c : Site Fine} {ρ r : ℕ}
    (hV : WilsonLoop.EqOnBondsIn (WilsonLoop.siteBox c ρ) V V') {μ ν : Fin 4} {y : Site Coarse}
    {z : Site Fine} (hy : dinf (up h m k j y) c ≤ r) (hr : r + (3 * h + 1) ≤ ρ)
    (hz : BoxBond (up h m k j y) h μ ν z) : V ν z = V' ν z :=
  hV (ν, z) (WilsonLoop.mem_bondsIn.2 ((dinf_le_of_boxBond_up hy hr hz).imp
    WilsonLoop.mem_siteBox.2 WilsonLoop.mem_siteBox.2))

section Lift

variable {V V' : Config N (nn h m k j)} {c : Site (nn h m k j)} {r : ℕ}
  {X : Form1 N (nn h m k (j + 1))}

/-- The straight transposes of a form carried within `r` of a site agree everywhere if the gauge
fields agree on the ball of radius `r + 3h + 1` (Supplement `lem:form-lift`(ii)). -/
theorem straightStepT_congr_config (hj : j < k)
    (hX : ∀ ν y, X ν y ≠ 0 → dinf (up h m k j y) c ≤ r)
    (hV : WilsonLoop.EqOnBondsIn (WilsonLoop.siteBox c (r + (3 * h + 1))) V V') :
    straightStepT V X = straightStepT V' X :=
  funext fun μ ↦ funext fun _ ↦ straightStepT_congr hj (fun _ _ ↦ rfl) fun y _ hy _ _ hz ↦
    eq_of_boxBond_up hV (hX μ y hy) le_rfl hz

/-- The product `P = Q₁ 𝒯` moves a form by at most `2(3h + 1)` (Supplement `eq:lift-defect`). -/
theorem dinf_le_of_Qstep_straightStepT_ne_zero (hj : j < k)
    (hX : ∀ ν y, X ν y ≠ 0 → dinf (up h m k j y) c ≤ r) {μ : Fin 4} {y : Site Coarse}
    (hy : Qstep h m k j V (straightStepT V X) μ y ≠ 0) :
    dinf (up h m k j y) c ≤ r + 2 * (3 * h + 1) := by
  contrapose! hy
  refine Qstep_apply_eq_zero hj V fun ν z hz ↦ straightStepT_apply_eq_zero V hj fun w hw ↦ ?_
  by_contra h₀
  have h₁ := (dinf_le_of_boxBond_up (hX ν w h₀) le_rfl hw).1
  have h₂ := dinf_le_of_inBoxB_up hz.1
  have h₃ := dinf_triangle (up h m k j y) z c
  rw [dinf_comm] at h₂
  omega

/-- The defect `(P - 1)X` of the straight transpose is carried within `2(3h + 1)` of the form
(Supplement `eq:lift-defect`). -/
theorem dinf_le_of_defect_ne_zero (hj : j < k)
    (hX : ∀ ν y, X ν y ≠ 0 → dinf (up h m k j y) c ≤ r) {μ : Fin 4} {y : Site Coarse}
    (hy : (Qstep h m k j V (straightStepT V X) - X) μ y ≠ 0) :
    dinf (up h m k j y) c ≤ r + 2 * (3 * h + 1) := by
  by_cases h₀ : X μ y = 0
  · exact dinf_le_of_Qstep_straightStepT_ne_zero hj hX (by simpa [h₀] using hy)
  · exact (hX μ y h₀).trans (Nat.le_add_right _ _)

/-- The products `P = Q₁ 𝒯` at two gauge fields agree at a coarse bond if the gauge fields agree
near the argument and on the box of the bond (Supplement `eq:lift-defect`). -/
theorem Qstep_straightStepT_congr (hj : j < k)
    (hX : ∀ ν y, X ν y ≠ 0 → dinf (up h m k j y) c ≤ r)
    (hV : WilsonLoop.EqOnBondsIn (WilsonLoop.siteBox c (r + (3 * h + 1))) V V')
    {μ : Fin 4} {y : Site Coarse}
    (hy : ∀ ν z, BoxBond (up h m k j y) h μ ν z → V ν z = V' ν z) :
    Qstep h m k j V (straightStepT V X) μ y = Qstep h m k j V' (straightStepT V' X) μ y := by
  rw [Qstep_apply, Qstep_apply, straightStepT_congr_config hj hX hV]
  exact Qlin_congr (four_mul_add_two_le_nn h m k j hj) hy fun _ _ _ ↦ rfl

/-! ### The lift -/

/-- **Locality of the lift in the gauge field** (Supplement `lem:form-lift`(ii), (iv)), for every
cut `D`: the lifts of a form carried within `r` of a site agree everywhere if the gauge fields agree
on the ball of radius `r + 9h + 3`. -/
theorem straightLift_congr_config (hj : j < k) (hn : 4 * h + 4 ≤ Fine)
    {D : Site Coarse → Prop}
    (hX : ∀ ν y, X ν y ≠ 0 → dinf (up h m k j y) c ≤ r)
    (hV : WilsonLoop.EqOnBondsIn (WilsonLoop.siteBox c (r + (9 * h + 3))) V V') :
    straightLift V hj D X = straightLift V' hj D X := by
  have hV₁ : WilsonLoop.EqOnBondsIn (WilsonLoop.siteBox c (r + (3 * h + 1))) V V' :=
    hV.mono fun z hz ↦ WilsonLoop.mem_siteBox.2 ((WilsonLoop.mem_siteBox.1 hz).trans (by omega))
  have hbox {ν : Fin 4} {w : Site Coarse} (hw : dinf (up h m k j w) c ≤ r + 2 * (3 * h + 1))
      (κ : Fin 4) (z : Site Fine) (hz : BoxBond (up h m k j w) h ν κ z) : V κ z = V' κ z :=
    eq_of_boxBond_up hV hw (by omega) hz
  have hfar {W : Config N Fine} {ν : Fin 4} {w : Site Coarse}
      (hw : ¬dinf (up h m k j w) c ≤ r + 2 * (3 * h + 1)) :
      Form1.restrictOn D (Qstep h m k j W (straightStepT W X) - X) ν w = 0 := by
    by_cases hb : (ν, w) ∈ Form1.bondsIn D
    · rw [Form1.restrictOn_apply_of_mem _ hb]
      exact not_imp_comm.1 (dinf_le_of_defect_ne_zero hj hX) hw
    · exact Form1.restrictOn_apply_of_notMem _ hb
  have hnear {ν : Fin 4} {w : Site Coarse} (hw : dinf (up h m k j w) c ≤ r + 2 * (3 * h + 1)) :
      Form1.restrictOn D (Qstep h m k j V (straightStepT V X) - X) ν w =
        Form1.restrictOn D (Qstep h m k j V' (straightStepT V' X) - X) ν w := by
    by_cases hb : (ν, w) ∈ Form1.bondsIn D
    · rw [Form1.restrictOn_apply_of_mem _ hb, Form1.restrictOn_apply_of_mem _ hb, Pi.sub_apply,
        Pi.sub_apply, Pi.sub_apply, Pi.sub_apply, Qstep_straightStepT_congr hj hX hV₁ (hbox hw)]
    · rw [Form1.restrictOn_apply_of_notMem _ hb, Form1.restrictOn_apply_of_notMem _ hb]
  have hcorr : faceInvForm V hj
        (Form1.restrictOn D (Qstep h m k j V (straightStepT V X) - X)) =
      faceInvForm V' hj (Form1.restrictOn D (Qstep h m k j V' (straightStepT V' X) - X)) := by
    funext ν w
    rw [faceInvForm_apply, faceInvForm_apply]
    by_cases hw : dinf (up h m k j w) c ≤ r + 2 * (3 * h + 1)
    · rw [faceInv, faceInv, faceN_congr V ν w hj hn (hbox hw), hnear hw]
    · rw [hfar hw, hfar hw, map_zero, map_zero]
  have hT : straightStepT V (faceInvForm V hj
        (Form1.restrictOn D (Qstep h m k j V (straightStepT V X) - X))) =
      straightStepT V' (faceInvForm V hj
        (Form1.restrictOn D (Qstep h m k j V (straightStepT V X) - X))) := by
    refine straightStepT_congr_config (c := c) (r := r + 2 * (3 * h + 1)) hj (fun ν w hw ↦ ?_)
      (by convert hV using 2; ring)
    by_contra h₀
    exact hw (by rw [faceInvForm_apply, hfar h₀, map_zero])
  simp only [straightLift_eq_comp, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.id_apply,
    ContinuousLinearMap.coe_coe]
  rw [hT, hcorr, straightStepT_congr_config hj hX hV₁]

end Lift

/-! ### The transpose -/

/-- The value of a transpose at a bond reads the images of the forms carried by this bond only
(Supplement `lem:average-square`, the single-bond test). -/
theorem stepTranspose_apply_congr {n n' : ℕ} [NeZero n] [NeZero n'] (r : ℂ)
    {T T' : Form1 N n →ₗ[ℂ] Form1 N n'} {μ : Fin 4} {s : Site n}
    (hT : ∀ X, T (single1 μ s X) = T' (single1 μ s X)) (Z : Form1 N n') :
    stepTranspose r T Z μ s = stepTranspose r T' Z μ s := by
  refine sub_eq_zero.1 (ntr_star_mul_self_eq_zero_iff.1 ?_)
  rw [mul_sub, ntr_sub, ntr_mul_stepTranspose, ntr_mul_stepTranspose, hT, sub_self]

/-- **Locality of the transposed lift in the gauge field** (Supplement `lem:form-lift`(ii), (iv),
`lem:change-of-base`(iii)): its value at a coarse bond reads the gauge field on the bonds within
`9h + 3` of the first end only, for every cut `D`. -/
theorem straightLiftT_congr_config_of_dinf (hj : j < k) (hn : 4 * h + 4 ≤ Fine)
    {D : Site Coarse → Prop} {U V : Config N Fine} {g : Form1 N Fine} (y : Site Coarse)
    (hUV : WilsonLoop.EqOnBondsIn (WilsonLoop.siteBox (up h m k j y) (9 * h + 3)) U V)
    (μ : Fin 4) : straightLiftT U hj D g μ y = straightLiftT V hj D g μ y := by
  refine stepTranspose_apply_congr _ (fun X ↦ ?_) g
  refine straightLift_congr_config (c := up h m k j y) (r := 0) hj hn (fun ν w hw ↦ ?_)
    (by rwa [zero_add])
  obtain rfl : w = y := by
    by_contra hne
    exact hw ((single1_apply ..).trans (ite_eq_right fun e ↦ hne e.2))
  exact (dinf_self _).le

/-- **Locality of the transposed lift in the gauge field**, in the radius `5L` of the local gauges
of Supplement `lem:change-of-base`(iii): if two gauge fields agree on the bonds within `5L` of the
first end of a coarse bond, the transposed lifts agree at this bond. -/
theorem straightLiftT_congr_config (hj : j < k) (hn : 4 * h + 4 ≤ Fine)
    {D : Site Coarse → Prop} {U V : Config N Fine} {g : Form1 N Fine} (y : Site Coarse)
    (hUV : WilsonLoop.EqOnBondsIn (WilsonLoop.siteBox (up h m k j y) (5 * (2 * h + 1))) U V)
    (μ : Fin 4) : straightLiftT U hj D g μ y = straightLiftT V hj D g μ y :=
  straightLiftT_congr_config_of_dinf hj hn y (hUV.mono fun _ hz ↦
    WilsonLoop.mem_siteBox.2 ((WilsonLoop.mem_siteBox.1 hz).trans (by omega))) μ

/-- The value of a transpose at a bond reads its argument only at the bonds at which the image of a
form carried by this bond does not vanish (Supplement `lem:average-square`, the single-bond
test). -/
theorem stepTranspose_apply_congr_form {n n' : ℕ} [NeZero n] [NeZero n'] (r : ℂ)
    {T : Form1 N n →ₗ[ℂ] Form1 N n'} {μ : Fin 4} {s : Site n} {Z Z' : Form1 N n'}
    (hZ : ∀ X κ y, T (single1 μ s X) κ y ≠ 0 → Z κ y = Z' κ y) :
    stepTranspose r T Z μ s = stepTranspose r T Z' μ s := by
  refine sub_eq_zero.1 (ntr_star_mul_self_eq_zero_iff.1 ?_)
  rw [mul_sub, ntr_sub, ntr_mul_stepTranspose, ntr_mul_stepTranspose, sub_eq_zero]
  refine congrArg _ (Finset.sum_congr rfl fun κ _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_)
  by_cases h₀ : T (single1 μ s (star (stepTranspose r T Z μ s - stepTranspose r T Z' μ s))) κ y = 0
  · rw [h₀, zero_mul, zero_mul]
  · rw [hZ _ κ y h₀]

/-- **The range of the transposed lift** (Supplement `lem:form-lift`(ii), (iv)): its value at a
coarse bond reads the fine form within `9h + 3` of the first end only, for every cut `D`. -/
theorem straightLiftT_congr_form (hj : j < k) (V : Config N (nn h m k j))
    {D : Site (nn h m k (j + 1)) → Prop} {g g' : Form1 N (nn h m k j)} (y : Site (nn h m k (j + 1)))
    (hg : ∀ κ b, dinf b (up h m k j y) ≤ 9 * h + 3 → g κ b = g' κ b) (μ : Fin 4) :
    straightLiftT V hj D g μ y = straightLiftT V hj D g' μ y := by
  refine stepTranspose_apply_congr_form _ fun X κ b hb ↦ hg κ b ?_
  contrapose! hb
  refine straightLift_apply_eq_zero V hj fun ν z hz ↦ ?_
  rw [single1_apply]
  refine ite_eq_right ?_
  rintro ⟨-, rfl⟩
  exact absurd hz hb.not_ge

end CoreLean.MultiscaleAverages
