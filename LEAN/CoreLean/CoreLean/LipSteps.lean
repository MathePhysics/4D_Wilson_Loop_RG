/-
A real function on the torus whose differences along the bonds are at most `m` is `m`-Lipschitz for the `ℓ¹`-distance
`d₁` (used for the partition of unity `h_□` in `lem:walk-units`(ii), where `|h(x) - h(x')| ≤ m_h|x - x'|₁`).

* `cd_step`: a non-zero residue `a` has `cd(a - 1) + 1 = cd a` or `cd(a + 1) + 1 = cd a`;
* `lip_of_steps`: `|f(x) - f(x')| ≤ m·d₁(x, x')`, by induction on `d₁(x, x')`, one step towards `x'` at a time.
-/
module

public import CoreLean.ShortestPaths

@[expose] public section

noncomputable section

namespace CoreLean
namespace LipSteps

open Blocks

variable {n : ℕ} [NeZero n]

/-- A non-zero residue has a neighbour closer to `0` by one. -/
lemma cd_step {a : ZMod n} (ha : a ≠ 0) : cd (a - 1) + 1 = cd a ∨ cd (a + 1) + 1 = cd a := by
  have hn : (0 : ℤ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  set t := a.valMinAbs with ht
  have hat : a = (t : ZMod n) := (ZMod.coe_valMinAbs a).symm
  have hb := ZMod.valMinAbs_mem_Ioc a
  rw [← ht] at hb
  obtain ⟨hb1, hb2⟩ := hb
  have ht0 : t ≠ 0 := by
    intro h0; apply ha; rw [hat, h0]; simp
  have hcd : cd a = t.natAbs := by unfold cd; rw [← ht]
  rcases lt_or_gt_of_ne ht0 with hneg | hpos
  · right
    have e : a + 1 = ((t + 1 : ℤ) : ZMod n) := by rw [hat]; push_cast; ring
    rw [e, hcd]
    unfold cd
    rw [valMinAbs_intCast (by omega) (by omega)]
    omega
  · left
    have e : a - 1 = ((t - 1 : ℤ) : ZMod n) := by rw [hat]; push_cast; ring
    rw [e, hcd]
    unfold cd
    rw [valMinAbs_intCast (by omega) (by omega)]
    omega

lemma unit_apply_self (μ : Fin 4) : unit n μ μ = 1 := by simp [unit]

lemma unit_apply_ne {μ ν : Fin 4} (h : ν ≠ μ) : unit n μ ν = 0 := by simp [unit, Pi.single_apply, h]

/-- `d₁` after a step of `x` in the direction `ν`: only the `ν`-th term changes. -/
lemma d1_step (x x' : Site n) (ν : Fin 4) (c : ZMod n) (hc : c = 1 ∨ c = -1) :
    d1 (x + c • unit n ν) x' + cd (x ν - x' ν) = d1 x x' + cd (x ν + c - x' ν) := by
  unfold d1
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ν), ← Finset.add_sum_erase _ _ (Finset.mem_univ ν)]
  have hrest : ∑ ν' ∈ Finset.univ.erase ν, cd ((x + c • unit n ν) ν' - x' ν') =
      ∑ ν' ∈ Finset.univ.erase ν, cd (x ν' - x' ν') := by
    refine Finset.sum_congr rfl fun ν' hν' => ?_
    have hne : ν' ≠ ν := Finset.ne_of_mem_erase hν'
    simp [unit_apply_ne hne]
  rw [hrest]
  have hν : (x + c • unit n ν) ν = x ν + c := by simp [unit_apply_self]
  rw [hν]
  ring

/-- **A function with bond differences at most `m` is `m`-Lipschitz for `d₁`.** -/
theorem lip_of_steps (f : Site n → ℝ) {m : ℝ} (hm : ∀ z μ, |f (z + unit n μ) - f z| ≤ m) :
    ∀ x x', |f x - f x'| ≤ m * d1 x x' := by
  have key : ∀ k : ℕ, ∀ x x' : Site n, d1 x x' = k → |f x - f x'| ≤ m * k := by
    intro k
    induction k with
    | zero =>
      intro x x' hk
      have hxx : x = x' := by
        funext ν
        have h0 : cd (x ν - x' ν) = 0 := Nat.eq_zero_of_le_zero (hk ▸ cd_le_d1 x x' ν)
        exact sub_eq_zero.1 (cd_eq_zero h0)
      subst hxx
      simp
    | succ k ih =>
      intro x x' hk
      obtain ⟨ν, hν⟩ : ∃ ν, x ν - x' ν ≠ 0 := by
        by_contra hc
        push_neg at hc
        have : d1 x x' = 0 := by
          unfold d1
          refine Finset.sum_eq_zero fun ν _ => ?_
          rw [hc ν, cd_zero]
        omega
      rcases cd_step hν with h1 | h1
      · -- the step `x - e_ν`
        obtain ⟨p, hp⟩ : ∃ p, p = x + (-1 : ZMod n) • unit n ν := ⟨_, rfl⟩
        have hd := d1_step x x' ν (-1) (Or.inr rfl)
        rw [← hp] at hd
        have hpk : d1 p x' = k := by
          have e : x ν + -1 - x' ν = x ν - x' ν - 1 := by ring
          rw [e] at hd
          omega
        have hxp : x = p + unit n ν := by
          rw [hp]; funext ν'; simp
        have hs1 : |f x - f p| ≤ m := by rw [hxp]; exact hm p ν
        have hs2 := ih p x' hpk
        calc |f x - f x'| ≤ |f x - f p| + |f p - f x'| := abs_sub_le _ _ _
          _ ≤ m + m * k := add_le_add hs1 hs2
          _ = m * ((k + 1 : ℕ) : ℝ) := by push_cast; ring
      · -- the step `x + e_ν`
        obtain ⟨p, hp⟩ : ∃ p, p = x + (1 : ZMod n) • unit n ν := ⟨_, rfl⟩
        have hd := d1_step x x' ν 1 (Or.inl rfl)
        rw [← hp] at hd
        have hpk : d1 p x' = k := by
          have e : x ν + 1 - x' ν = x ν - x' ν + 1 := by ring
          rw [e] at hd
          omega
        have hpx : p = x + unit n ν := by rw [hp, one_smul]
        have hs1 : |f x - f p| ≤ m := by rw [abs_sub_comm, hpx]; exact hm x ν
        have hs2 := ih p x' hpk
        calc |f x - f x'| ≤ |f x - f p| + |f p - f x'| := abs_sub_le _ _ _
          _ ≤ m + m * k := add_le_add hs1 hs2
          _ = m * ((k + 1 : ℕ) : ℝ) := by push_cast; ring
  exact fun x x' => key _ x x' rfl

end LipSteps
end CoreLean

end
