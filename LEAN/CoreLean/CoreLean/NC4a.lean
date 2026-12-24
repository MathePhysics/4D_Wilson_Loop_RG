module

public import CoreLean.NC3

@[expose] public section

/-! # `lem:near-cancellation`, Step 4 (part 1): the staircase bounds

Proof of `lem:near-cancellation`, Step 4: "The bonds `⟨x + w, x + w + e_ν⟩` with `w` on a staircase path from `0` to
`n` are bonds of `Q`, `Q` being convex, and summing the first and the second differences of
`eq:near-cancellation-data` along the path gives `‖Δ(c)‖ ≤ |n|₁h²α`, `‖Δ(c) − ℓ(c)‖ ≤ |n|₁²h^{2+β}α`,
`ℓ(c) ≔ Σ_κ n_κ(B(⟨x + e_κ, x + e_κ + e_ν⟩) − Y₀)`, each first difference along the path differing from the one at `x`
in the same direction by at most the distance from `x` times `h^{2+β}α`."

* `staircase`: a function whose unit steps inside the rectangle between `x` and `x + w` are at most `a` changes by at
  most `|w|₁a` from `x` to `x + w` (induction on `|w|₁`, one step in a coordinate in which `w` does not vanish).
* `ext_inCube`: the points whose coordinates lie between `x_k` and `x_k + n_k`, or equal `x_k + 1`, are first ends of
  bonds of `Q` of the direction `ν`, when `x ∈ Q₂` (`R ≥ 2`) and `⟨x + n, x + n + e_ν⟩` is a bond of `Q`.
* `delta_bound`, `diff_sub_bound`, `delta_ell_bound`: the two bounds of the core (with `B_z(y, ν)`, `D_κ(y) =
  B_z(y + e_κ, ν) − B_z(y, ν)`).
* `Rect`, `nn_step_pos`, `nn_step_neg`, `staircase`, `Ext`, `ext_inCube`, `delta_bound`, `diff_sub_bound`,
  `delta_ell_bound`. -/

open Metric
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedNear

open VanishingMoments

/-- The rectangle between `x` and `x + w`. -/
def Rect (x w y : Z4) : Prop := ∀ k, min (x k) (x k + w k) ≤ y k ∧ y k ≤ max (x k) (x k + w k)

lemma ev_apply (k j : Fin 4) : ev k j = if j = k then 1 else 0 := by
  simp only [ev, Pi.single_apply]

lemma nn_step_pos {w : Z4} {k : Fin 4} (hk : 0 < w k) : nn (w - ev k) + 1 = nn w := by
  unfold nn
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ k), ← Finset.sum_erase_add _ _ (Finset.mem_univ k)]
  have h1 : ∑ j ∈ Finset.univ.erase k, ((w - ev k) j).natAbs = ∑ j ∈ Finset.univ.erase k, (w j).natAbs :=
    Finset.sum_congr rfl fun j hj => by
      rw [Pi.sub_apply, ev_apply, ite_eq_right (Finset.ne_of_mem_erase hj), sub_zero]
  rw [h1, Pi.sub_apply, ev_apply, ite_eq_left rfl]
  omega

lemma nn_step_neg {w : Z4} {k : Fin 4} (hk : w k < 0) : nn (w + ev k) + 1 = nn w := by
  unfold nn
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ k), ← Finset.sum_erase_add _ _ (Finset.mem_univ k)]
  have h1 : ∑ j ∈ Finset.univ.erase k, ((w + ev k) j).natAbs = ∑ j ∈ Finset.univ.erase k, (w j).natAbs :=
    Finset.sum_congr rfl fun j hj => by
      rw [Pi.add_apply, ev_apply, ite_eq_right (Finset.ne_of_mem_erase hj), add_zero]
  rw [h1, Pi.add_apply, ev_apply, ite_eq_left rfl]
  omega

lemma nn_eq_zero {w : Z4} (h : nn w = 0) : w = 0 := by
  funext j
  have := (Finset.sum_eq_zero_iff.1 h) j (Finset.mem_univ j)
  simpa using this

/-- **The staircase**: unit steps of at most `a` inside the rectangle give `‖f(x + w) − f(x)‖ ≤ |w|₁a`. -/
theorem staircase {E : Type*} [SeminormedAddCommGroup E] (f : Z4 → E) {a : ℝ} :
    ∀ (m : ℕ) (x w : Z4), nn w = m →
      (∀ y k, Rect x w y → Rect x w (y + ev k) → ‖f (y + ev k) - f y‖ ≤ a) →
      ‖f (x + w) - f x‖ ≤ m * a := by
  intro m
  induction m with
  | zero =>
    intro x w hw _
    rw [nn_eq_zero hw, add_zero, sub_self, norm_zero, Nat.cast_zero, zero_mul]
  | succ m ih =>
    intro x w hw hstep
    obtain ⟨k, hk⟩ : ∃ k, w k ≠ 0 := by
      by_contra hc
      push Not at hc
      have : w = 0 := funext hc
      rw [this] at hw
      simp [nn] at hw
    rcases lt_or_gt_of_ne hk with hneg | hpos
    · -- a step in the negative direction
      set w' := w + ev k with hw'
      have hn' : nn w' = m := by have := nn_step_neg hneg; rw [← hw'] at this; omega
      have hsub : ∀ y, Rect x w' y → Rect x w y := fun y hy j => by
        have h1 := hy j
        rw [hw', Pi.add_apply, ev_apply] at h1
        split_ifs at h1 with hj
        · subst hj; constructor <;> omega
        · simpa using h1
      have hih := ih x w' hn' fun y j hy hy' => hstep y j (hsub y hy) (hsub _ hy')
      have hx1 : Rect x w (x + w) := fun j => by constructor <;> simp
      have hx2 : Rect x w (x + w + ev k) := fun j => by
        rw [Pi.add_apply, Pi.add_apply, ev_apply]
        split_ifs with hj
        · subst hj; constructor <;> omega
        · simp
      have hs := hstep (x + w) k hx1 hx2
      have e : x + w + ev k = x + w' := by rw [hw', add_assoc]
      rw [e] at hs
      have htri := norm_sub_le_norm_sub_add_norm_sub (f (x + w)) (f (x + w')) (f x)
      rw [norm_sub_rev (f (x + w)) (f (x + w'))] at htri
      push_cast
      linarith only [htri, hs, hih]
    · -- a step in the positive direction
      set w' := w - ev k with hw'
      have hn' : nn w' = m := by have := nn_step_pos hpos; rw [← hw'] at this; omega
      have hsub : ∀ y, Rect x w' y → Rect x w y := fun y hy j => by
        have h1 := hy j
        rw [hw', Pi.sub_apply, ev_apply] at h1
        split_ifs at h1 with hj
        · subst hj; constructor <;> omega
        · simpa using h1
      have hih := ih x w' hn' fun y j hy hy' => hstep y j (hsub y hy) (hsub _ hy')
      have hx1 : Rect x w (x + w') := fun j => by
        rw [hw', Pi.add_apply, Pi.sub_apply, ev_apply]
        split_ifs with hj
        · subst hj; constructor <;> omega
        · simp
      have hx2 : Rect x w (x + w' + ev k) := by
        have e : x + w' + ev k = x + w := by rw [hw', add_assoc, sub_add_cancel]
        rw [e]; exact fun j => by constructor <;> simp
      have hs := hstep (x + w') k hx1 hx2
      have e : x + w' + ev k = x + w := by rw [hw', add_assoc, sub_add_cancel]
      rw [e] at hs
      have htri := norm_sub_le_norm_sub_add_norm_sub (f (x + w)) (f (x + w')) (f x)
      push_cast
      linarith only [htri, hs, hih]


/-- The extended rectangle: coordinates between `x_k` and `x_k + n_k`, or `x_k + 1`. -/
def Ext (x n y : Z4) : Prop := ∀ k, min (x k) (x k + n k) ≤ y k ∧ y k ≤ max (x k + 1) (x k + n k)

lemma rect_ext {x n y : Z4} (h : Rect x n y) : Ext x n y := fun k => by
  have := h k; constructor <;> omega

variable {N : ℕ} {G : GaugeGroup N} {hG : G.LieInput} {q : P} {R : ℝ} {Ed : Type*}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- The points of the extended rectangle are first ends of bonds of `Q` of the direction `ν`. -/
theorem ext_inCube (hR : 2 ≤ R) {x n : Z4} {ν : Fin 4} (hx : lpt x ∈ cube q R)
    (hn : InCube q (4 * R) (x + n, ν)) {y : Z4} (hy : Ext x n y) : InCube q (4 * R) (y, ν) := by
  have key : ∀ k, |(y k : ℝ) - q k| ≤ 4 * R ∧ (k = ν → |(y k : ℝ) + 1 - q k| ≤ 4 * R) := fun k => by
    have h1 := hx k
    have h2 := hn.1 k
    have h3 := hn.2 k
    simp only [lpt_apply, Pi.add_apply, Int.cast_add] at h1 h2 h3
    obtain ⟨hlo, hhi⟩ := hy k
    have hlo' : (x k : ℝ) ≤ y k ∨ (x k : ℝ) + n k ≤ y k := by
      rcases min_le_iff.1 hlo with h | h
      · exact Or.inl (by exact_mod_cast h)
      · exact Or.inr (by exact_mod_cast h)
    have hhi' : (y k : ℝ) ≤ x k + 1 ∨ (y k : ℝ) ≤ x k + n k := by
      rcases le_max_iff.1 hhi with h | h
      · exact Or.inl (by exact_mod_cast h)
      · exact Or.inr (by exact_mod_cast h)
    rw [abs_le] at h1 h2
    refine ⟨abs_le.2 ⟨?_, ?_⟩, fun hk => abs_le.2 ⟨?_, ?_⟩⟩
    · rcases hlo' with h | h <;> linarith only [h, h1, h2, hR]
    · rcases hhi' with h | h <;> linarith only [h, h1, h2, hR]
    · rcases hlo' with h | h <;> linarith only [h, h1, h2, hR]
    · subst hk
      rw [ev_apply, ite_eq_left rfl, abs_le] at h3
      push_cast at h3
      rcases hhi' with h | h <;> linarith only [h, h1, h3, hR]
  refine ⟨fun k => by rw [lpt_apply]; exact (key k).1, fun k => ?_⟩
  rw [lpt_apply, Pi.add_apply, ev_apply]
  split_ifs with hk
  · push_cast; exact (key k).2 hk
  · simpa using (key k).1

/-- The shifted points of the steps lie in the extended rectangle. -/
lemma ext_shift {x n y z : Z4} {k : Fin 4} (hy : Rect 0 n y) (hyk : Rect 0 n (y + ev k)) (hz : Rect x y z) :
    Ext x n (z + ev k) := fun j => by
  have h1 := hy j
  have h2 := hyk j
  have h3 := hz j
  simp only [Pi.add_apply, Pi.zero_apply, zero_add, ev_apply] at h1 h2 h3 ⊢
  split_ifs at h2 ⊢ <;> constructor <;> omega

lemma ext_shift2 {x n y z : Z4} {k j : Fin 4} (hy : Rect 0 n y) (hyk : Rect 0 n (y + ev k)) (hz : Rect x y z)
    (hzj : Rect x y (z + ev j)) : Ext x n (z + ev j + ev k) := fun i => by
  have h1 := hy i
  have h2 := hyk i
  have h3 := hz i
  have h4 := hzj i
  simp only [Pi.add_apply, Pi.zero_apply, zero_add, ev_apply] at h1 h2 h3 h4 ⊢
  split_ifs at h2 h4 ⊢ <;> constructor <;> omega

lemma rect_mono {x n y z : Z4} (hy : Rect 0 n y) (hz : Rect x y z) : Rect x n z := fun i => by
  have h1 := hy i
  have h3 := hz i
  simp only [Pi.zero_apply, zero_add] at h1
  constructor <;> omega

lemma rect_n1_le {n y : Z4} (hy : Rect 0 n y) : n1 y ≤ n1 n := by
  refine Finset.sum_le_sum fun i _ => ?_
  have h := hy i
  simp only [Pi.zero_apply, zero_add] at h
  have : |y i| ≤ |n i| := by
    rcases le_total 0 (n i) with hn | hn
    · rw [abs_of_nonneg hn, abs_le]; constructor <;> omega
    · rw [abs_of_nonpos hn, abs_le]; constructor <;> omega
  exact_mod_cast this

variable (Γ : NCGraph q R Ed)

/-- **`‖Δ(c)‖ ≤ |n|₁h²α`**. -/
theorem delta_bound (hR : 2 ≤ R) {h α β : ℝ} {B : V hG Ed} (hB : DataBounds Γ h α β B) {x n : Z4} {ν : Fin 4}
    (hx : lpt x ∈ cube q R) (hn : InCube q (4 * R) (x + n, ν)) :
    ‖Bz Γ B (x + n) ν - Bz Γ B x ν‖ ≤ n1 n * (h ^ 2 * α) := by
  have h := staircase (fun y => Bz Γ B y ν) (a := h ^ 2 * α) (nn n) x n rfl fun y k hy hyk =>
    hB.diff1 y ν k (ext_inCube hR hx hn (rect_ext hy)) (ext_inCube hR hx hn (rect_ext hyk))
  rwa [nn_cast] at h

/-- The first difference of `B` in the direction `κ`, at the bonds of the direction `ν`. -/
def Dk (B : V hG Ed) (ν κ : Fin 4) (y : Z4) : Mat := Bz Γ B (y + ev κ) ν - Bz Γ B y ν

/-- **The first differences along the path**: `‖D_κ(x + y) − D_κ(x)‖ ≤ |y|₁h^{2+β}α`. -/
theorem diff_sub_bound (hR : 2 ≤ R) {h α β : ℝ} {B : V hG Ed} (hB : DataBounds Γ h α β B) {x n : Z4} {ν : Fin 4}
    (hx : lpt x ∈ cube q R) (hn : InCube q (4 * R) (x + n, ν)) {y : Z4} {κ : Fin 4} (hy : Rect 0 n y)
    (hyk : Rect 0 n (y + ev κ)) :
    ‖Dk Γ B ν κ (x + y) - Dk Γ B ν κ x‖ ≤ n1 y * (h ^ (2 + β) * α) := by
  have h := staircase (Dk Γ B ν κ) (a := h ^ (2 + β) * α) (nn y) x y rfl fun z j hz hzj => by
    have hd := hB.diff2 z ν κ j (ext_inCube hR hx hn (rect_ext (rect_mono hy hz)))
      (ext_inCube hR hx hn (ext_shift hy hyk hz)) (ext_inCube hR hx hn (rect_ext (rect_mono hy hzj)))
      (by rw [add_assoc, add_comm (ev κ), ← add_assoc]; exact ext_inCube hR hx hn (ext_shift2 hy hyk hz hzj))
    have e : Dk Γ B ν κ (z + ev j) - Dk Γ B ν κ z =
        Bz Γ B (z + ev κ + ev j) ν - Bz Γ B (z + ev κ) ν - Bz Γ B (z + ev j) ν + Bz Γ B z ν := by
      simp only [Dk]
      rw [add_right_comm z (ev j) (ev κ)]
      abel
    rw [e]; exact hd
  rwa [nn_cast] at h

/-- The sum `Σ_κ w_κD_κ(x)`. -/
def ellSum (B : V hG Ed) (ν : Fin 4) (x w : Z4) : Mat := ∑ κ, ((w κ : ℤ) : ℂ) • Dk Γ B ν κ x

lemma ellSum_step (B : V hG Ed) (ν : Fin 4) (x y : Z4) (j : Fin 4) :
    ellSum Γ B ν x (y + ev j) = ellSum Γ B ν x y + Dk Γ B ν j x := by
  unfold ellSum
  have e : ∀ κ, (((y + ev j) κ : ℤ) : ℂ) • Dk Γ B ν κ x =
      ((y κ : ℤ) : ℂ) • Dk Γ B ν κ x + (if κ = j then Dk Γ B ν κ x else 0) := fun κ => by
    rw [Pi.add_apply, ev_apply]
    split_ifs with h
    · push_cast; rw [add_smul, one_smul]
    · push_cast; rw [add_zero, add_zero]
  rw [Finset.sum_congr rfl fun κ _ => e κ, Finset.sum_add_distrib]
  congr 1
  simp

/-- **`‖Δ(c) − ℓ(c)‖ ≤ |n|₁²h^{2+β}α`**, `ℓ(c) = Σ_κ n_κD_κ(x)`. -/
theorem delta_ell_bound (hR : 2 ≤ R) {h α β : ℝ} {B : V hG Ed} (hB : DataBounds Γ h α β B) {x n : Z4}
    {ν : Fin 4} (hx : lpt x ∈ cube q R) (hn : InCube q (4 * R) (x + n, ν)) (hβα : 0 ≤ h ^ (2 + β) * α) :
    ‖Bz Γ B (x + n) ν - Bz Γ B x ν - ellSum Γ B ν x n‖ ≤ n1 n ^ 2 * (h ^ (2 + β) * α) := by
  have h := staircase (fun w => Bz Γ B (x + w) ν - ellSum Γ B ν x w) (a := n1 n * (h ^ (2 + β) * α)) (nn n) 0 n
    rfl fun y j hy hyj => by
      have hstep : (Bz Γ B (x + (y + ev j)) ν - ellSum Γ B ν x (y + ev j)) - (Bz Γ B (x + y) ν - ellSum Γ B ν x y) =
          Dk Γ B ν j (x + y) - Dk Γ B ν j x := by
        simp only [ellSum_step, Dk, ← add_assoc]
        abel
      rw [hstep]
      exact (diff_sub_bound Γ hR hB hx hn hy hyj).trans (mul_le_mul_of_nonneg_right (rect_n1_le hy) hβα)
  have e0 : ellSum Γ B ν x 0 = 0 := by simp [ellSum]
  simp only [zero_add, add_zero, e0, sub_zero, nn_cast] at h
  rw [sub_right_comm]
  refine h.trans_eq ?_
  rw [pow_two, mul_assoc]

end RetainedNear
end CoreLean

end
