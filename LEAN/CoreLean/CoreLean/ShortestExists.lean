/-
Every two sites of the torus are joined by a shortest path: a path of bonds of the `ℓ¹`-length `d₁(x, x')` (used to read
a modulus of continuity off a Hölder norm, whose supremum runs over the shortest paths).

* `exists_shortest`: by induction on `d₁(x, x')`, one step towards `x'` at a time (`cd_step`, `d1_step`).
-/
module

public import CoreLean.LipSteps

@[expose] public section

noncomputable section

namespace CoreLean
namespace Transports

open Blocks

variable {n : ℕ} [NeZero n]

/-- **Every two sites are joined by a shortest path.** -/
theorem exists_shortest (x x' : Site n) : ∃ γ : List (Bond n), IsShortest x x' γ := by
  have key : ∀ k : ℕ, ∀ x : Site n, d1 x x' = k → ∃ γ : List (Bond n), IsShortest x x' γ := by
    intro k
    induction k with
    | zero =>
      intro x hk
      have hxx : x = x' := by
        funext ν
        have h0 : cd (x ν - x' ν) = 0 := Nat.eq_zero_of_le_zero (hk ▸ cd_le_d1 x x' ν)
        exact sub_eq_zero.1 (cd_eq_zero h0)
      subst hxx
      exact ⟨[], trivial, rfl, by simp [hk]⟩
    | succ k ih =>
      intro x hk
      obtain ⟨ν, hν⟩ : ∃ ν, x ν - x' ν ≠ 0 := by
        by_contra hc
        push_neg at hc
        have : d1 x x' = 0 := by
          unfold d1
          refine Finset.sum_eq_zero fun ν _ => ?_
          rw [hc ν, cd_zero]
        omega
      rcases LipSteps.cd_step hν with h1 | h1
      · -- the step `x - e_ν`
        obtain ⟨p, hp⟩ : ∃ p, p = x + (-1 : ZMod n) • unit n ν := ⟨_, rfl⟩
        have hd := LipSteps.d1_step x x' ν (-1) (Or.inr rfl)
        rw [← hp] at hd
        have hpk : d1 p x' = k := by
          have e : x ν + -1 - x' ν = x ν - x' ν - 1 := by ring
          rw [e] at hd
          omega
        obtain ⟨γ', hγ'⟩ := ih p hpk
        have hb : (⟨x, ν, false⟩ : Bond n).plus = p := by
          simp only [Bond.plus, Bool.false_eq_true, if_false, hp]
          funext μ; simp [sub_eq_add_neg]
        refine ⟨⟨x, ν, false⟩ :: γ', ⟨rfl, hb ▸ hγ'.1⟩, ?_, ?_⟩
        · show pend (⟨x, ν, false⟩ : Bond n).plus γ' = x'
          rw [hb]; exact hγ'.2.1
        · simp only [List.length_cons, hγ'.2.2, hpk, hk]
      · -- the step `x + e_ν`
        obtain ⟨p, hp⟩ : ∃ p, p = x + (1 : ZMod n) • unit n ν := ⟨_, rfl⟩
        have hd := LipSteps.d1_step x x' ν 1 (Or.inl rfl)
        rw [← hp] at hd
        have hpk : d1 p x' = k := by
          have e : x ν + 1 - x' ν = x ν - x' ν + 1 := by ring
          rw [e] at hd
          omega
        obtain ⟨γ', hγ'⟩ := ih p hpk
        have hb : (⟨x, ν, true⟩ : Bond n).plus = p := by
          simp only [Bond.plus, if_true, hp, one_smul]
        refine ⟨⟨x, ν, true⟩ :: γ', ⟨rfl, hb ▸ hγ'.1⟩, ?_, ?_⟩
        · show pend (⟨x, ν, true⟩ : Bond n).plus γ' = x'
          rw [hb]; exact hγ'.2.1
        · simp only [List.length_cons, hγ'.2.2, hpk, hk]
  exact key _ x rfl

end Transports
end CoreLean

end
