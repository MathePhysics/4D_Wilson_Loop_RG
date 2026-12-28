module

public import CoreLean.WilsonLoop.ForMathlib.Data.ZMod.Basic
public import Mathlib.Algebra.BigOperators.Pi
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.Linarith

/-!
# The mixed chessboard inequality on a product of even cycles

[FV] `lem:sparse`, citing [I] l. 1532. Each cell carries a label, for example an observable
transported from one reference cell. The labels already account for changes of orientation.

* `Chessboard.reflect` and `Chessboard.fold` implement the two copies across a cut.
* `Chessboard.le_prod_rpow` needs only the Cauchy–Schwarz inequalities for those copies.
  Normalising the values directly dispenses with linearity and allows zero diagonal entries.

Among maximisers take one with the fewest unequal neighbouring pairs. A cut through any
such pair strictly decreases their total number across the two copies.
-/

@[expose] public section

open Finset Filter Topology

noncomputable section

/-- The distance of a reflected cell from the cut, counting from zero ([FV] `lem:sparse`). -/
theorem ZMod.val_neg_sub_one {n : ℕ} [NeZero n] (x : ZMod n) :
    (-x - 1).val = n - 1 - x.val := by
  have := x.val_lt
  rw [show -x - 1 = ((n - 1 - x.val : ℕ) : ZMod n) by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), ZMod.natCast_self,
      ZMod.natCast_zmod_val]
    simp [sub_eq_add_neg, add_comm], ZMod.val_natCast_of_lt (by omega)]

namespace Chessboard

variable {ι α : Type*} {n : ι → ℕ}

/-- Cells indexed by their lower vertices in the product of cycles ([FV] `lem:sparse`). -/
abbrev Cell (n : ι → ℕ) := (i : ι) → ZMod (n i)

variable [DecidableEq ι] (i : ι) (b : ZMod (n i))

/-- Reflection in coordinate `i`. Take `b = 2a` for sites and `b = 2a - 1` for cells
meeting the plane at `a` ([FV] `lem:sparse`). -/
def reflect : Equiv.Perm (Cell n) :=
  Function.Involutive.toPerm (fun x : Cell n ↦ Function.update x i (b - x i))
    (by intro x; simp)

@[simp] theorem reflect_apply (x : Cell n) (j : ι) :
    reflect i b x j = Function.update x i (b - x i) j := rfl

@[simp] theorem reflect_reflect (x : Cell n) : reflect i b (reflect i b x) = x := by
  change Function.update (Function.update x i _) i (b - Function.update x i (b - x i) i) = x
  simp

/-- Reflection reverses the normal step and preserves tangential steps ([FV] `lem:sparse`). -/
theorem reflect_add_single (j : ι) (x : Cell n) :
    reflect i b (x + Pi.single j 1) =
      if j = i then reflect i b x - Pi.single j 1 else reflect i b x + Pi.single j 1 := by
  split_ifs with h
  · subst j
    funext k
    by_cases hk : k = i
    · subst k; simp [sub_add_eq_sub_sub]
    · simp [hk]
  · funext k
    by_cases hk : k = i
    · subst k; simp [Pi.single_eq_of_ne (Ne.symm h)]
    · simp [hk]

variable (a : ZMod (n i))

/-- Copy the labels on the positive (`true`) or negative (`false`) side across the cut at `a`.
Precompose the labelling with this map ([FV] `lem:sparse`). -/
def fold (s : Bool) (x : Cell n) : Cell n :=
  if (x i - a).val < n i / 2 then
    if s then x else reflect i (2 * a - 1) x
  else if s then reflect i (2 * a - 1) x else x

variable [Fintype ι] [∀ i, NeZero (n i)]

/-- The two copies together use each label twice ([FV] `lem:sparse`). -/
theorem prod_fold_mul_prod_fold {M : Type*} [CommMonoid M] (w : Cell n → M) :
    (∏ x, w (fold i a true x)) * (∏ x, w (fold i a false x)) = (∏ x, w x) ^ 2 := by
  rw [sq]
  conv_rhs => rhs; rw [← Equiv.prod_comp (reflect i (2 * a - 1)) w]
  rw [← prod_mul_distrib, ← prod_mul_distrib]
  exact prod_congr rfl fun x _ ↦ by unfold fold; split <;> simp [mul_comm]

omit [Fintype ι] in
private theorem same_side (hn : Even (n i)) (x : Cell n) (j : ι)
    (hne : reflect i (2 * a - 1) x ≠ x + Pi.single j 1) :
    ((x i - a).val < n i / 2) ↔ ((x + Pi.single j 1 : Cell n) i - a).val < n i / 2 := by
  by_cases h : j = i
  swap
  · simp [Pi.single_eq_of_ne (Ne.symm h)]
  subst j
  let t := x i + 1 - a
  have ht : -t ≠ t := by
    intro he
    apply hne
    funext k
    by_cases hk : k = i
    · subst k
      simp
      unfold t at he
      linear_combination he
    · simp [hk]
  rw [ne_eq, ZMod.neg_eq_self_iff, not_or] at ht
  have hp := ZMod.val_pos.mpr ht.1
  obtain ⟨m, hm⟩ := hn
  rw [Pi.add_apply, Pi.single_eq_same, show x i - a = t - 1 by unfold t; abel,
    ZMod.val_sub_one_of_ne_zero ht.1]
  change _ ↔ t.val < _
  omega

section Neighbours

variable [DecidableEq α] (f : Cell n → α)

private def cost (x y : Cell n) : ℕ := if f x = f y then 0 else 1

private def variation : ℕ := ∑ j, ∑ x, cost f x (x + Pi.single j 1)

private theorem variation_comp_reflect :
    variation (f ∘ reflect i b) = variation f := by
  refine sum_congr rfl fun j _ ↦ ?_
  by_cases h : j = i
  · subst j
    refine Eq.trans ?_ (Equiv.sum_comp ((reflect i b).trans (Equiv.subRight (Pi.single i 1)))
      (fun x ↦ cost f x (x + Pi.single i 1)))
    exact sum_congr rfl fun x _ ↦ by simp [cost, reflect_add_single, eq_comm]
  · refine Eq.trans ?_ (Equiv.sum_comp (reflect i b) (fun x ↦ cost f x (x + Pi.single j 1)))
    exact sum_congr rfl fun x _ ↦ by simp [cost, reflect_add_single, h]

omit [Fintype ι] in
private theorem fold_reflect (hn : Even (n i)) (x : Cell n) (s : Bool) :
    fold i a s (reflect i (2 * a - 1) x) = fold i a s x := by
  have h : (reflect i (2 * a - 1) x i - a).val = n i - 1 - (x i - a).val := by
    rw [← ZMod.val_neg_sub_one]
    congr 1
    simp
    ring
  have := (x i - a).val_lt
  obtain ⟨m, hm⟩ := hn
  unfold fold
  rw [h, reflect_reflect]
  split_ifs <;> first | rfl | omega

private theorem variation_fold_lt (hn : Even (n i)) (u : Cell n)
    (hu : f u ≠ f (reflect i (2 * a - 1) u))
    (he : reflect i (2 * a - 1) u = u + Pi.single i 1) :
    variation (f ∘ fold i a true) + variation (f ∘ fold i a false) <
      variation f + variation f := by
  let r := reflect i (2 * a - 1)
  conv_rhs => rhs; rw [← variation_comp_reflect i (2 * a - 1) f]
  unfold variation
  rw [← sum_add_distrib, ← sum_add_distrib]
  have h (j : ι) (x : Cell n) :
      cost (f ∘ fold i a true) x (x + Pi.single j 1) +
        cost (f ∘ fold i a false) x (x + Pi.single j 1) ≤
      cost f x (x + Pi.single j 1) + cost (f ∘ r) x (x + Pi.single j 1) := by
    by_cases e : r x = x + Pi.single j 1
    · rw [← e]
      simp [cost, r, fold_reflect i a hn]
    · have hs := same_side i a hn x j e
      unfold cost
      simp only [Function.comp_apply, fold, ← hs, r]
      split <;> simp [add_comm]
  apply sum_lt_sum
  · intro j _
    rw [← sum_add_distrib, ← sum_add_distrib]
    exact sum_le_sum fun x _ ↦ h j x
  · refine ⟨i, mem_univ _, ?_⟩
    rw [← sum_add_distrib, ← sum_add_distrib]
    refine sum_lt_sum (fun x _ ↦ h i x) ⟨u, mem_univ _, ?_⟩
    rw [← he]
    simp [cost, fold_reflect i a hn, hu]

end Neighbours

variable (hn : ∀ i, Even (n i)) (φ : (Cell n → α) → ℝ)
  (hφ : ∀ f, 0 ≤ φ f)
  (hcs : ∀ f i a, φ f ^ 2 ≤ φ (f ∘ fold i a true) * φ (f ∘ fold i a false))

omit [Fintype ι] in
include hn hφ hcs in
/-- Among all labellings from a nonempty finite alphabet a constant labelling maximises
a nonnegative functional satisfying reflection Cauchy–Schwarz ([FV] `lem:sparse`). -/
theorem exists_max_const [Finite ι] [Finite α] [Nonempty α] :
    ∃ c, ∀ f, φ f ≤ φ (fun _ ↦ c) := by
  classical
  let := Fintype.ofFinite ι
  let := Fintype.ofFinite α
  obtain ⟨g, -, hg⟩ := exists_max_image univ φ univ_nonempty
  obtain ⟨f, hf, hmin⟩ := exists_min_image (univ.filter fun f ↦ φ f = φ g)
    variation ⟨g, by simp⟩
  have hmax (p) := (hg p (mem_univ _)).trans_eq (mem_filter.mp hf).2.symm
  have hstep (i : ι) (x : Cell n) : f (x + Pi.single i 1) = f x := by
    let a := x i + 1
    have he : reflect i (2 * a - 1) x = x + Pi.single i 1 := by
      funext j
      by_cases h : j = i
      · subst j; simp [a]; ring
      · simp [h]
    by_contra h
    rw [← he] at h
    have hlt := variation_fold_lt i a f (hn i) x (Ne.symm h) he
    have hm (p q : Cell n → α) (hpq : φ f ^ 2 ≤ φ p * φ q) :
        variation f ≤ variation p := by
      refine hmin p (mem_filter.mpr ⟨mem_univ _, ?_⟩)
      refine Eq.trans (le_antisymm (hmax p) ?_) (mem_filter.mp hf).2
      rcases (hφ f).eq_or_lt with h0 | h0
      · exact h0 ▸ hφ p
      apply le_of_mul_le_mul_right _ h0
      exact (sq (φ f)).ge.trans (hpq.trans (mul_le_mul_of_nonneg_left (hmax q) (hφ p)))
    have hc := hcs f i a
    exact (not_lt_of_ge (add_le_add (hm _ _ hc) (hm _ _ (hc.trans_eq (mul_comm _ _))))) hlt
  have hshift (y : Cell n) : ∀ x, f (x + y) = f x := by
    induction y using Pi.single_induction with
    | zero => simp
    | add u v hu hv => intro x; rw [← add_assoc, hv, hu]
    | single i z =>
      rw [← ZMod.natCast_zmod_val z]
      induction z.val with
      | zero => simp
      | succ k ih => intro x; rw [Nat.cast_succ, Pi.single_add, ← add_assoc, hstep, ih]
  refine ⟨f 0, fun p ↦ (hmax p).trans_eq (congrArg φ ?_)⟩
  exact funext fun x ↦ by simpa using hshift x 0

include hn hφ hcs in
/-- **Mixed chessboard estimate** ([FV] `lem:sparse`, [I] l. 1532). Use the norm of the
mixed expectation for `φ`. Reflection positivity supplies `hcs` and makes the fully reflected
expectations nonnegative. No nonvanishing or multilinearity hypothesis is needed. -/
theorem le_prod_rpow (f : Cell n → α) :
    φ f ≤ ∏ x, φ (fun _ ↦ f x) ^ (Fintype.card (Cell n) : ℝ)⁻¹ := by
  let r (x : Cell n) := φ (fun _ ↦ f x) ^ (Fintype.card (Cell n) : ℝ)⁻¹
  have hc : Continuous (fun ε : ℝ ↦ ∏ x, (r x + ε)) := by fun_prop
  have ht := hc.continuousAt.tendsto (x := 0) |>.mono_left
    (nhdsWithin_le_nhds (s := Set.Ioi 0))
  simp only [add_zero] at ht
  refine ge_of_tendsto ht ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  let w (x) := r x + ε
  have hr (x) : 0 ≤ r x := Real.rpow_nonneg (hφ _) _
  have hw (x) : 0 < w x := add_pos_of_nonneg_of_pos (hr x) hε
  let ψ (p : Cell n → Cell n) := φ (f ∘ p) / ∏ x, w (p x)
  have hp (p : Cell n → Cell n) : 0 < ∏ x, w (p x) := prod_pos fun _ _ ↦ hw _
  have hs (p : Cell n → Cell n) (j : ι) (a : ZMod (n j)) :
      ψ p ^ 2 ≤ ψ (p ∘ fold j a true) * ψ (p ∘ fold j a false) := by
    unfold ψ
    rw [div_pow, div_mul_div_comm]
    simp only [Function.comp_apply]
    rw [prod_fold_mul_prod_fold j a (fun x ↦ w (p x))]
    exact div_le_div_of_nonneg_right (hcs (f ∘ p) j a) (sq_nonneg _)
  obtain ⟨c, h⟩ := exists_max_const hn ψ (fun p ↦ div_nonneg (hφ _) (hp p).le) hs
  apply (div_le_one (hp id)).mp
  refine (h id).trans ((div_le_one (hp _)).mpr ?_)
  change φ (fun _ ↦ f c) ≤ ∏ _ : Cell n, w c
  rw [prod_const, card_univ]
  have he : r c ^ Fintype.card (Cell n) = φ (fun _ ↦ f c) :=
    Real.rpow_inv_natCast_pow (hφ _) Fintype.card_ne_zero
  exact he.ge.trans (pow_le_pow_left₀ (hr _) (le_add_of_nonneg_right (show 0 < ε from hε).le) _)

end Chessboard
