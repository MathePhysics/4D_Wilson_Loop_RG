module

public import CoreLean.BlockPartition
public import CoreLean.WilsonLoop.Core.CubeBoxCard
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Lower bounds of a form on the translates of a cube

The last step of the lower bound of the kernels (K5) in the proof of `prop:lumped-real` (Core, `BALABAN_CORE.tex`): "Integrating the local bounds over translates and dividing by the cube volume preserves the squared norm. Each matrix entry acquires the relative volume of intersection of two
cubes displaced by `b_- - b'_-`."

* `lostShare`: the share of a set `Q` of sites which a displacement moves out of `Q`.
* `lostShare_box_le`: for a cube of side `T` this share is at most `Σ_μ |d_μ| / T`.
* `sum_sub_le_of_translates`: a lower bound of a form at the restrictions of a function to the translates of `Q` gives the bound at the function, up to `ε‖f‖²`, `ε` a bound of the sums of the kernel over its rows and columns with the weight `lostShare`.
-/

@[expose] public section

open Finset

noncomputable section

namespace CoreLean.WilsonLoop

variable {Γ : Type*} [AddCommGroup Γ] [Fintype Γ] [DecidableEq Γ]

/-- **The share of `Q` which the displacement `d` moves out of `Q`**: one minus the relative volume of the intersection of `Q` and `Q - d` (Core, the proof of `prop:lumped-real`, the kernels (K5)). -/
def lostShare (Q : Finset Γ) (d : Γ) : ℝ := #{q ∈ Q | q + d ∉ Q} / #Q

omit [Fintype Γ] in
theorem lostShare_nonneg (Q : Finset Γ) (d : Γ) : 0 ≤ lostShare Q d := by
  unfold lostShare
  positivity

/-- The number of the translates of `Q` which contain two points. -/
theorem card_translates_mem_mem {Q : Finset Γ} (hQ : Q.Nonempty) (x y : Γ) : (#{s | x - s ∈ Q ∧ y - s ∈ Q} : ℝ) = #Q * (1 - lostShare Q (y - x)) := by
  have h₀ : (#Q : ℝ) ≠ 0 := by exact_mod_cast hQ.card_pos.ne'
  have h₁ : #{s | x - s ∈ Q ∧ y - s ∈ Q} = #{q ∈ Q | q + (y - x) ∈ Q} := by
    refine card_nbij' (fun s ↦ x - s) (fun q ↦ x - q) (fun s hs ↦ ?_) (fun q hq ↦ ?_) (fun s _ ↦ sub_sub_cancel x s) fun q _ ↦ sub_sub_cancel x q
    · obtain ⟨-, h, h'⟩ := mem_filter.1 hs
      exact mem_filter.2 ⟨h, by rwa [show x - s + (y - x) = y - s by abel]⟩
    · obtain ⟨h, h'⟩ := mem_filter.1 hq
      exact mem_filter.2 ⟨mem_univ _, by rwa [sub_sub_cancel], by rwa [show y - (x - q) = q + (y - x) by abel]⟩
  have h₂ := card_filter_add_card_filter_not (s := Q) fun q ↦ q + (y - x) ∈ Q
  rw [h₁, lostShare, mul_sub, mul_one, mul_div_cancel₀ _ h₀, ← h₂]
  push_cast
  ring

/-- The points of an arc of length `T` which a rotation by `e` moves out of the arc are at most `|e|` in number. -/
theorem Cubes.card_arc_lost_le {m : ℕ} [NeZero m] (T : ℕ) (e : ZMod m) : #{a ∈ Cubes.arc (0 : ZMod m) T | a + e ∉ Cubes.arc (0 : ZMod m) T} ≤ Blocks.cd e := by
  have hm : 0 < m := NeZero.pos m
  have he := ZMod.val_lt e
  have hinj {s : Finset (ZMod m)} : Set.InjOn (ZMod.val : ZMod m → ℕ) s := fun a _ b _ h => ZMod.val_injective m h
  have hval (a : ZMod m) : (a + e).val = a.val + e.val ∨ (a + e).val + m = a.val + e.val := by
    rw [ZMod.val_add]
    have ha := ZMod.val_lt a
    rcases lt_or_ge (a.val + e.val) m with h | h
    · exact Or.inl (Nat.mod_eq_of_lt h)
    · refine Or.inr ?_
      rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega)]
      omega
  have h1 : #{a ∈ Cubes.arc (0 : ZMod m) T | a + e ∉ Cubes.arc (0 : ZMod m) T} ≤ e.val := by
    refine (card_le_card_of_injOn ZMod.val (t := Ico (T - e.val) T) (fun a ha => ?_) hinj).trans (by rw [Nat.card_Ico]; omega)
    obtain ⟨h, h'⟩ := mem_filter.1 ha
    rw [Cubes.mem_arc, sub_zero] at h h'
    have := hval a
    have := ZMod.val_lt a
    exact mem_coe.2 (mem_Ico.2 (by omega))
  have h2 : #{a ∈ Cubes.arc (0 : ZMod m) T | a + e ∉ Cubes.arc (0 : ZMod m) T} ≤ m - e.val := by
    refine (card_le_card_of_injOn ZMod.val (t := range (m - e.val)) (fun a ha => ?_) hinj).trans (by rw [card_range])
    obtain ⟨h, h'⟩ := mem_filter.1 ha
    rw [Cubes.mem_arc, sub_zero] at h h'
    have := hval a
    have := ZMod.val_lt (a + e)
    exact mem_coe.2 (mem_range.2 (by omega))
  rw [Blocks.cd, ZMod.valMinAbs_natAbs_eq_min]
  exact le_min h1 h2

/-- **The share which leaves a cube of side `T`** (Core, the proof of `prop:lumped-real`, the kernels (K5)): it is at most `Σ_μ |d_μ| / T`. -/
theorem lostShare_box_le {m : ℕ} [NeZero m] {T : ℕ} (hT : 0 < T) (hTm : T ≤ m) (d : Fin 4 → ZMod m) :
    lostShare (Cubes.box 0 fun _ ↦ T) d ≤ (∑ μ, (Blocks.cd (d μ) : ℝ)) / T := by
  have hT' : (0 : ℝ) < T := by exact_mod_cast hT
  have hc (μ : Fin 4) : #(Cubes.arc ((0 : Fin 4 → ZMod m) μ) T) = T := by rw [Cubes.card_arc, min_eq_left hTm]
  have hQ : #(Cubes.box (0 : Fin 4 → ZMod m) fun _ ↦ T) = T ^ 4 := by
    rw [Cubes.box_eq_piFinset, Fintype.card_piFinset, prod_congr rfl fun μ _ => hc μ, prod_const, card_univ, Fintype.card_fin]
  have h1 (μ : Fin 4) : #{q ∈ Cubes.box (0 : Fin 4 → ZMod m) fun _ ↦ T | q μ + d μ ∉ Cubes.arc (0 : ZMod m) T} ≤ Blocks.cd (d μ) * T ^ 3 := by
    obtain ⟨t, ht⟩ : ∃ t, t = {a ∈ Cubes.arc (0 : ZMod m) T | a + d μ ∉ Cubes.arc (0 : ZMod m) T} := ⟨_, rfl⟩
    have h2 : {q ∈ Cubes.box (0 : Fin 4 → ZMod m) fun _ ↦ T | q μ + d μ ∉ Cubes.arc (0 : ZMod m) T} = Fintype.piFinset (Function.update (fun ν ↦ Cubes.arc ((0 : Fin 4 → ZMod m) ν) T) μ t) := by
      rw [Fintype.piFinset_update_eq_filter_piFinset_mem _ _ (by rw [ht]; exact filter_subset _ _), ← Cubes.box_eq_piFinset]
      refine filter_congr fun q hq => ?_
      rw [ht, mem_filter]
      exact ⟨fun h => ⟨Cubes.mem_box.1 hq μ, h⟩, fun h => h.2⟩
    rw [h2, Fintype.card_piFinset, ← mul_prod_erase _ _ (mem_univ μ), Function.update_self]
    refine Nat.mul_le_mul (ht ▸ Cubes.card_arc_lost_le T (d μ)) (le_of_eq ?_)
    rw [prod_congr rfl fun ν hν => by rw [Function.update_of_ne (ne_of_mem_erase hν), hc ν], prod_const, card_erase_of_mem (mem_univ μ), card_univ, Fintype.card_fin]
  have h3 : #{q ∈ Cubes.box (0 : Fin 4 → ZMod m) fun _ ↦ T | q + d ∉ Cubes.box (0 : Fin 4 → ZMod m) fun _ ↦ T} ≤ ∑ μ, Blocks.cd (d μ) * T ^ 3 := by
    refine (card_le_card fun q hq => ?_).trans (card_biUnion_le.trans (sum_le_sum fun μ _ => h1 μ))
    obtain ⟨h, h'⟩ := mem_filter.1 hq
    rw [Cubes.mem_box, not_forall] at h'
    obtain ⟨μ, hμ⟩ := h'
    exact mem_biUnion.2 ⟨μ, mem_univ _, mem_filter.2 ⟨h, hμ⟩⟩
  rw [lostShare, hQ, div_le_div_iff₀ (by positivity) hT']
  have h4 : (#{q ∈ Cubes.box (0 : Fin 4 → ZMod m) fun _ ↦ T | q + d ∉ Cubes.box (0 : Fin 4 → ZMod m) fun _ ↦ T} : ℝ) ≤ (∑ μ, (Blocks.cd (d μ) : ℝ)) * T ^ 3 := by
    rw [sum_mul]
    exact_mod_cast h3
  push_cast
  calc _ ≤ (∑ μ, (Blocks.cd (d μ) : ℝ)) * T ^ 3 * T := mul_le_mul_of_nonneg_right h4 hT'.le
    _ = _ := by ring

variable {β E : Type*} [Fintype β] [SeminormedAddCommGroup E]

/-- **From the translates of a cube to a function** (Core, the proof of `prop:lumped-real`, the kernels (K5)). Let `B(b, b'; y, y')` be a pairing on `β`, whose indices have the base points `x(b)`, with `B = 0` for `y = 0` and for `y' = 0`, and `|B(b, b'; y, y')| ≤ κ(b, b') ‖y‖ ‖y'‖`. If the form of `B` at the restriction
of `f` to each translate of `Q` is at least the sum of a function `g`, `g(0) = 0`, of its values, and the sums of `κ(b, b')` over the rows and the columns with the weight `lostShare Q (x(b') - x(b))` are at most `ε`, then the form at `f` is at least `Σ_b g(f(b)) - ε Σ_b ‖f(b)‖²`. -/
theorem sum_sub_le_of_translates {Q : Finset Γ} (hQ : Q.Nonempty) (x : β → Γ) (B : β → β → E → E → ℝ) (hB₁ : ∀ b b' y, B b b' 0 y = 0) (hB₂ : ∀ b b' y, B b b' y 0 = 0)
    {κ : β → β → ℝ} (hκ₀ : ∀ b b', 0 ≤ κ b b') (hκ : ∀ b b' y y', |B b b' y y'| ≤ κ b b' * (‖y‖ * ‖y'‖)) (g : E → ℝ) (hg : g 0 = 0) {ε : ℝ} (f : β → E)
    (hloc : ∀ s : Γ, ∑ b, g (if x b - s ∈ Q then f b else 0) ≤ ∑ b, ∑ b', B b b' (if x b - s ∈ Q then f b else 0) (if x b' - s ∈ Q then f b' else 0))
    (hrow : ∀ b, ∑ b', κ b b' * lostShare Q (x b' - x b) ≤ ε) (hcol : ∀ b', ∑ b, κ b b' * lostShare Q (x b' - x b) ≤ ε) :
    ∑ b, g (f b) - ε * ∑ b, ‖f b‖ ^ 2 ≤ ∑ b, ∑ b', B b b' (f b) (f b') := by
  have h₀ : (0 : ℝ) < #Q := by exact_mod_cast hQ.card_pos
  -- the sum of the local bounds over the translates
  have hsum := sum_le_sum fun s (_ : s ∈ (univ : Finset Γ)) ↦ hloc s
  have hl : ∑ s, ∑ b, g (if x b - s ∈ Q then f b else 0) = #Q * ∑ b, g (f b) := by
    rw [sum_comm, mul_sum]
    refine sum_congr rfl fun b _ ↦ ?_
    have hc : #{s | x b - s ∈ Q} = #Q := card_nbij' (fun s ↦ x b - s) (fun q ↦ x b - q) (fun s hs ↦ (mem_filter.1 hs).2) (fun q hq ↦ mem_filter.2 ⟨mem_univ _, by rwa [sub_sub_cancel]⟩) (fun s _ ↦ sub_sub_cancel _ s) fun q _ ↦ sub_sub_cancel _ q
    calc _ = ∑ s, if x b - s ∈ Q then g (f b) else 0 := sum_congr rfl fun s _ ↦ by split_ifs <;> simp [hg]
      _ = _ := by rw [← sum_filter, sum_const, hc, nsmul_eq_mul]
  have hr : ∑ s, ∑ b, ∑ b', B b b' (if x b - s ∈ Q then f b else 0) (if x b' - s ∈ Q then f b' else 0) = #Q * ∑ b, ∑ b', (1 - lostShare Q (x b' - x b)) * B b b' (f b) (f b') := by
    rw [sum_comm, mul_sum]
    refine sum_congr rfl fun b _ ↦ ?_
    rw [sum_comm, mul_sum]
    refine sum_congr rfl fun b' _ ↦ ?_
    rw [← mul_assoc, ← card_translates_mem_mem hQ, ← nsmul_eq_mul, ← sum_const, sum_filter]
    refine sum_congr rfl fun s _ ↦ ?_
    by_cases h : x b - s ∈ Q <;> by_cases h' : x b' - s ∈ Q <;> simp [h, h', hB₁, hB₂]
  rw [hl, hr] at hsum
  replace hsum := le_of_mul_le_mul_left hsum h₀
  -- the error, by Schur's test
  have hterm (b b') : -(lostShare Q (x b' - x b) * B b b' (f b) (f b')) ≤ κ b b' * lostShare Q (x b' - x b) * (‖f b‖ ^ 2 / 2) + κ b b' * lostShare Q (x b' - x b) * (‖f b'‖ ^ 2 / 2) := by
    have h₁ : -B b b' (f b) (f b') ≤ κ b b' * ((‖f b‖ ^ 2 + ‖f b'‖ ^ 2) / 2) :=
      ((neg_le_abs _).trans (hκ b b' _ _)).trans (mul_le_mul_of_nonneg_left (by linarith only [two_mul_le_add_sq ‖f b‖ ‖f b'‖]) (hκ₀ b b'))
    have h₂ := mul_le_mul_of_nonneg_left h₁ (lostShare_nonneg Q (x b' - x b))
    linarith only [h₂]
  have h₁ : ∑ b, ∑ b', κ b b' * lostShare Q (x b' - x b) * (‖f b‖ ^ 2 / 2) ≤ ε * ∑ b, ‖f b‖ ^ 2 / 2 := by
    rw [mul_sum]
    exact sum_le_sum fun b _ ↦ (sum_mul _ _ _).symm.trans_le (mul_le_mul_of_nonneg_right (hrow b) (by positivity))
  have h₂ : ∑ b, ∑ b', κ b b' * lostShare Q (x b' - x b) * (‖f b'‖ ^ 2 / 2) ≤ ε * ∑ b, ‖f b‖ ^ 2 / 2 := by
    rw [sum_comm, mul_sum]
    exact sum_le_sum fun b' _ ↦ (sum_mul _ _ _).symm.trans_le (mul_le_mul_of_nonneg_right (hcol b') (by positivity))
  have h₃ := sum_le_sum fun b (_ : b ∈ (univ : Finset β)) ↦ sum_le_sum fun b' (_ : b' ∈ (univ : Finset β)) ↦ hterm b b'
  simp only [sum_add_distrib, sum_neg_distrib] at h₃
  simp only [sub_mul, one_mul, sum_sub_distrib] at hsum
  rw [← sum_div] at h₁ h₂
  linarith only [hsum, h₁, h₂, h₃]

end CoreLean.WilsonLoop

end
